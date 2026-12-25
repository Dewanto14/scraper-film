const express = require("express");
const cors = require("cors");
const { Readable } = require("stream");

const app = express();
app.use(cors());

const BASE_URL = "https://flixhqz.net";
const SFLIX_API_URL = "https://api.wecollege.net";
const SFLIX_ORIGIN = "https://sflixs.one";
const SFLIX_SERVERS = [
  "miami", "boise", "nashville", "chicago", "vegas", "reno", "oakland",
  "seattle", "phoenix", "atlanta", "portland", "austin", "dallas",
  "munich", "berlin", "paris", "delhi", "cancun",
];
const UA =
  "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36";

// Unpacker standar Dean Edwards eval(function(p,a,c,k,e,d)...)
function unpackDeanEdwards(packed) {
  const match = packed.match(
    /eval\(function\(p,a,c,k,e,[dr]\)\{[\s\S]*?\}\('([\s\S]*?)',\s*(\d+),\s*(\d+),\s*'([\s\S]*?)'\.split\('\|'\)/
  );
  if (!match) return "";

  let [, p, a, c, k] = match;
  a = parseInt(a, 10);
  c = parseInt(c, 10);
  const dict = k.split("|");

  const toBase = (num, base) => {
    const chars = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    if (num === 0) return "0";
    let res = "";
    while (num > 0) {
      res = chars[num % base] + res;
      num = Math.floor(num / base);
    }
    return res;
  };

  while (c--) {
    if (dict[c]) {
      const token = toBase(c, a);
      p = p.replace(new RegExp(`\\b${token}\\b`, "g"), dict[c]);
    }
  }
  return p;
}

// Ambil judul & tahun resmi dari TMDB
async function getTmdbInfo(tmdbId, type) {
  const apiKey = process.env.TMDB_API_KEY;
  if (!apiKey) throw new Error("TMDB_API_KEY belum diset di Environment Variables");

  const res = await fetch(
    `https://api.themoviedb.org/3/${type}/${tmdbId}?api_key=${apiKey}&language=en-US&append_to_response=external_ids`
  );
  if (!res.ok) throw new Error(`TMDB API error: ${res.status}`);

  const data = await res.json();
  const title = data.title || data.name || "";
  const dateStr = data.release_date || data.first_air_date || "";
  const year = dateStr ? dateStr.split("-")[0] : "";
  const imdbId = data.imdb_id || data.external_ids?.imdb_id || "";
  const totalSeasons = data.number_of_seasons || undefined;

  if (!title) throw new Error("Judul tidak ditemukan di TMDB");
  return { tmdbId, title, year, imdbId, totalSeasons };
}

const SFLIX_K_TABLE = [
  1116352408, 1899447441, 3049323471, 3921009573,
  961987163, 1508970993, 2453635748, 2870763221,
  3624381080, 310598401, 607225278, 1426881987,
  1925078388, 2162078206, 2614888103, 3248222580,
];
const SFLIX_MAGIC_BYTES = [109, 118, 109, 49];
const sflixSeedCache = new Map();

function sflixMix32(value) {
  value >>>= 0;
  value ^= value >>> 16;
  value = Math.imul(value, 2246822507) >>> 0;
  value ^= value >>> 13;
  value = Math.imul(value, 3266489909) >>> 0;
  return (value ^ (value >>> 16)) >>> 0;
}

function sflixRotl32(value, shift) {
  value >>>= 0;
  shift &= 31;
  return shift === 0 ? value >>> 0 : ((value << shift) | (value >>> (32 - shift))) >>> 0;
}

function sflixIsOdd(value) {
  return ((value * (value + 1)) & 1) === 1;
}

function sflixIsEven(value) {
  return ((value * (value + 1)) & 1) === 0;
}

function initSflixPrng(seedString, mediaId) {
  if (sflixIsOdd(seedString.length)) {
    const S = Array(256);
    for (let i = 0; i < 256; i++) S[i] = i;

    let index = 0;
    for (let i = 0; i < 256; i++) {
      index = (index + S[i] + seedString.charCodeAt(i % seedString.length)) & 255;
      const tmp = S[i];
      S[i] = S[index];
      S[index] = tmp;
    }

    let acc = 1732584193;
    for (let i = 0; i < seedString.length; i++) {
      acc = sflixRotl32((acc ^ Math.imul(seedString.charCodeAt(i), SFLIX_K_TABLE[i & 15])) >>> 0, 5);
    }
    return { S, acc: sflixMix32(acc) };
  }

  const S = Array(61);
  let fnv = 2166136261;
  for (let i = 0; i < seedString.length; i++) {
    fnv = Math.imul(fnv ^ seedString.charCodeAt(i), 16777619) >>> 0;
  }

  let seed = sflixMix32(sflixMix32(fnv) ^ sflixMix32((Number(mediaId) >>> 0) ^ 2654435769)) >>> 0;
  for (let i = 0; i < 8; i++) {
    if (sflixIsEven(i)) {
      const idx = seed % 61;
      seed = sflixRotl32((seed + 2654435769) >>> 0, 7 + (i & 7));
      S[idx] = (seed ^ sflixMix32(seed)) >>> 0;
      seed = sflixMix32((seed + idx) >>> 0);
    } else {
      S[i] = SFLIX_K_TABLE[i & 15];
    }
  }
  return { S, acc: sflixMix32(2779096485 ^ seed) >>> 0 };
}

function nextSflixPrng(state, counter) {
  const idx = state.acc % 61;
  const mask = 0 - Number(idx in state.S);
  const value = state.S[idx] >>> 0;
  const mixed = (value ^ (Math.imul(2654435769, counter + 1) >>> 0)) >>> 0;
  let word = (((state.acc ^ mixed) >>> 0) | ((state.acc & mixed & mask) >>> 0)) >>> 0;
  word = (sflixRotl32((word + state.acc) >>> 0, idx & 31) ^ sflixRotl32(state.acc, Math.imul(idx, 7) & 31)) >>> 0;
  const acc = sflixMix32((word + 2654435769) >>> 0);
  state.S[idx] = acc >>> 0;
  state.acc = acc;
  return acc >>> 0;
}

function decryptSflixPayload(payloadBase64, seedString, mediaId) {
  const padded = payloadBase64.trim().replace(/-/g, "+").replace(/_/g, "/")
    .padEnd(4 * Math.ceil(payloadBase64.trim().length / 4), "=");
  const bytes = new Uint8Array(Buffer.from(padded, "base64"));
  const state = initSflixPrng(seedString, mediaId);
  let counter = 0;

  for (let i = 0; i < bytes.length;) {
    const word = nextSflixPrng(state, counter++);
    bytes[i++] ^= word & 255;
    if (i < bytes.length) bytes[i++] ^= (word >>> 8) & 255;
    if (i < bytes.length) bytes[i++] ^= (word >>> 16) & 255;
    if (i < bytes.length) bytes[i++] ^= (word >>> 24) & 255;
  }

  for (let i = 0; i < SFLIX_MAGIC_BYTES.length; i++) {
    if (bytes[i] !== SFLIX_MAGIC_BYTES[i]) {
      throw new Error("Sflix decrypt gagal: seed tidak cocok atau payload rusak");
    }
  }
  return Buffer.from(bytes.subarray(SFLIX_MAGIC_BYTES.length)).toString("utf8");
}

async function getSflixSeed(mediaId, forceRefresh = false) {
  const key = String(mediaId);
  const now = Date.now();
  const cached = sflixSeedCache.get(key);
  if (!forceRefresh && cached && cached.expiresAt - 5000 > now) return cached.seed;

  const res = await fetch(`${SFLIX_API_URL}/seed?mediaId=${encodeURIComponent(key)}`, {
    headers: { "User-Agent": UA, Origin: SFLIX_ORIGIN, Referer: SFLIX_ORIGIN + "/" },
  });
  if (!res.ok) throw new Error(`Sflix seed error: ${res.status}`);

  const data = await res.json();
  const ttlMs = data.ttlMs ?? data.ttl ?? 30000;
  sflixSeedCache.set(key, { seed: data.seed, expiresAt: now + ttlMs });
  return data.seed;
}

async function fetchSflixServer(server, info, type, season = 1, episode = 1) {
  const run = async (forceRefresh = false) => {
    const seed = await getSflixSeed(info.tmdbId, forceRefresh);
    const params = new URLSearchParams({
      title: encodeURIComponent(info.title),
      mediaType: type === "movie" ? "movie" : "tv",
      year: info.year || "",
      episodeId: String(episode),
      seasonId: String(season),
      tmdbId: String(info.tmdbId),
      imdbId: info.imdbId || "",
      seed,
    });
    if (info.totalSeasons) params.set("totalSeasons", String(info.totalSeasons));

    const res = await fetch(`${SFLIX_API_URL}/${server}/sources?${params.toString()}`, {
      headers: { "User-Agent": UA, Origin: SFLIX_ORIGIN, Referer: SFLIX_ORIGIN + "/" },
    });
    if (!res.ok) {
      const error = new Error(`Sflix ${server} HTTP ${res.status}`);
      error.status = res.status;
      throw error;
    }

    const encryptedText = await res.text();
    const decryptedJson = decryptSflixPayload(encryptedText, seed, info.tmdbId);
    return JSON.parse(decryptedJson);
  };

  try {
    return await run(false);
  } catch (err) {
    if (err.status === 401) {
      sflixSeedCache.delete(String(info.tmdbId));
      return await run(true);
    }
    throw err;
  }
}

async function resolveFromSflix(info, type, season = 1, episode = 1) {
  for (const server of SFLIX_SERVERS) {
    try {
      const data = await fetchSflixServer(server, info, type, season, episode);
      const sources = Array.isArray(data.sources) ? data.sources : [];
      const playable = sources.find((source) => source && (source.url || source.file || source.src));
      if (!playable) continue;

      return {
        provider: "sflix",
        server,
        m3u8: playable.url || playable.file || playable.src,
        headers: { Origin: SFLIX_ORIGIN, Referer: SFLIX_ORIGIN + "/" },
        sources,
        subtitles: Array.isArray(data.subtitles) ? data.subtitles : [],
        ...(data.thumbnail ? { thumbnail: data.thumbnail } : {}),
      };
    } catch {}
  }
  return null;
}

// 1. Smart Search di flixhqz.net (support /watch-movie/ & /watch-series/)
async function searchFlixhqz(title, year, type) {
  const cleanFull = title.replace(/[:\-'".,!?]/g, " ").replace(/\s+/g, " ").trim();
  const words = cleanFull.split(" ");
  const keywordCandidates = [
    cleanFull,
    words.slice(0, 3).join(" "),
    words.slice(0, 2).join(" "),
  ].filter((v, i, a) => v && a.indexOf(v) === i);

  const regex =
    type === "movie"
      ? /href="((?:https?:\/\/[^"]+)?\/watch-movie\/[^"]+)"/gi
      : /href="((?:https?:\/\/[^"]+)?\/watch-(?:series|tv)\/[^"]+)"/gi;

  const slugTarget = cleanFull.toLowerCase().replace(/\s+/g, "-");

  for (const kw of keywordCandidates) {
    const searchUrl = `${BASE_URL}/search?keyword=${encodeURIComponent(kw)}`;
    const res = await fetch(searchUrl, {
      headers: {
        "User-Agent": UA,
        Referer: BASE_URL + "/",
        Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
      },
    });
    if (!res.ok) continue;

    const html = await res.text();
    const links = [];
    let m;
    while ((m = regex.exec(html)) !== null) {
      const full = m[1].startsWith("http") ? m[1] : `${BASE_URL}${m[1]}`;
      if (!links.includes(full)) links.push(full);
    }

    if (links.length) {
      const best =
        links.find((u) => u.includes(slugTarget) && year && u.includes(year)) ||
        links.find((u) => u.includes(slugTarget)) ||
        (year && links.find((u) => u.includes(year))) ||
        links[0];
      return best;
    }
  }

  // Fallback langsung ke slug umum jika search gagal
  if (type === "movie" && year) {
    return `${BASE_URL}/watch-movie/${slugTarget}-${year}-online-subtitrat/`;
  }
  if (type === "tv" && year) {
    return `${BASE_URL}/watch-series/${slugTarget}-${year}-watch-online/`;
  }

  throw new Error(`Tidak ada hasil ${type} untuk "${title}" di flixhqz.net`);
}

// Helper: ubah /watch-series/{slug}/ menjadi /episode/{slug}/s01-e01/
function buildEpisodeUrl(watchUrl, season, episode) {
  const s = String(season).padStart(2, "0");
  const e = String(episode).padStart(2, "0");
  const cleanUrl = watchUrl.replace(/\/+$/, "");
  const epBase = cleanUrl.replace("/watch-series/", "/episode/");
  return `${epBase}/s${s}-e${e}/`;
}

// 2. Ambil daftar server dari POST /ajax/ajax.php
async function getServersFromWatchPage(watchUrl, season = null, episode = null) {
  const pageRes = await fetch(watchUrl, {
    headers: {
      "User-Agent": UA,
      Referer: BASE_URL + "/",
      Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    },
  });
  const html = await pageRes.text();

  const tokenPatterns = [
    /const\s+token\s*=\s*['"]([^'"]+)['"]/i,
    /let\s+token\s*=\s*['"]([^'"]+)['"]/i,
    /var\s+token\s*=\s*['"]([^'"]+)['"]/i,
    /playersToken\s*[:=]\s*['"]([^'"]+)['"]/i,
    /data-players(?:-[a-z]+)?=["']([^"']+)["']/i,
    /data-token=["']([^"']+)["']/i,
  ];

  let token = null;
  for (const re of tokenPatterns) {
    const match = html.match(re);
    if (match && match[1]) {
      token = match[1];
      break;
    }
  }
  if (!token) throw new Error(`Token players tidak ditemukan di ${watchUrl}`);

  const fd = new FormData();
  fd.append("players", token);
  if (season !== null) fd.append("season", String(season));
  if (episode !== null) fd.append("episode", String(episode));

  const ajaxRes = await fetch(`${BASE_URL}/ajax/ajax.php`, {
    method: "POST",
    headers: {
      "User-Agent": UA,
      Referer: watchUrl,
      Origin: BASE_URL,
      "X-Requested-With": "XMLHttpRequest",
      Accept: "application/json, text/javascript, */*; q=0.01",
    },
    body: fd,
  });

  const text = await ajaxRes.text();
  try {
    const json = JSON.parse(text);
    return Array.isArray(json) ? json : json ? [json] : [];
  } catch {
    throw new Error(`Response ajax.php bukan JSON (status ${ajaxRes.status})`);
  }
}

// 3. Ambil subtitle dari URL sub.info / subget
async function fetchSubtitlesFromParam(embedUrl) {
  try {
    const u = new URL(embedUrl);
    const subUrl = u.searchParams.get("sub.info") || u.searchParams.get("subget");
    if (!subUrl) return [];

    const res = await fetch(subUrl, { headers: { "User-Agent": UA } });
    if (!res.ok) return [];
    const data = await res.json();
    return Array.isArray(data) ? data : [];
  } catch {
    return [];
  }
}

// 4. Ekstrak link .m3u8 dari halaman embed
async function extractStreamFromEmbed(embedUrl, referer) {
  const res = await fetch(embedUrl, {
    headers: {
      "User-Agent": UA,
      Referer: referer,
      Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    },
    redirect: "follow",
  });
  const html = await res.text();
  const normalized = html.replace(/\\\//g, "/");

  let m3u8Match = normalized.match(/https?:\/\/[^"'\s<>]+\.m3u8[^"'\s<>]*/i);

  if (!m3u8Match) {
    const packedBlocks = html.match(/eval\(function\(p,a,c,k,e,[dr]\)[\s\S]*?\)\s*\)/gi) || [];
    for (const block of packedBlocks) {
      const unpacked = unpackDeanEdwards(block).replace(/\\\//g, "/");
      const found = unpacked.match(/https?:\/\/[^"'\s<>]+\.m3u8[^"'\s<>]*/i);
      if (found) {
        m3u8Match = found;
        break;
      }
    }
  }

  let origin = BASE_URL;
  try {
    origin = new URL(embedUrl).origin;
  } catch {}

  const subtitles = await fetchSubtitlesFromParam(embedUrl);

  return {
    embedUrl,
    headers: {
      Origin: origin,
      Referer: origin + "/",
    },
    m3u8: m3u8Match ? m3u8Match[0] : null,
    subtitles,
  };
}

// Pilih server terbaik yang menghasilkan .m3u8
async function resolveBestStream(servers, watchUrl) {
  let bestResult = null;
  for (const s of servers) {
    const link = s?.link || s?.url || s?.embed || s?.src;
    if (!link || !/^https?:\/\//i.test(link)) continue;
    if (link.includes("videasy.net")) continue;

    try {
      const result = await extractStreamFromEmbed(link, watchUrl);
      if (result.m3u8) {
        bestResult = { server: s.name, ...result };
        break;
      }
      if (!bestResult) bestResult = { server: s.name, ...result };
    } catch {}
  }
  return bestResult;
}

// Proteksi SSRF: blokir localhost & IP privat, izinkan CDN video
function isSafeProxyUrl(rawUrl) {
  try {
    const parsed = new URL(rawUrl);
    if (parsed.protocol !== "https:" && parsed.protocol !== "http:") return false;

    const host = parsed.hostname.toLowerCase();
    if (
      host === "localhost" ||
      host === "127.0.0.1" ||
      host === "::1" ||
      host.endsWith(".local") ||
      /^(10\.|192\.168\.|169\.254\.|172\.(1[6-9]|2\d|3[0-1])\.)/.test(host)
    ) {
      return false;
    }

    return true;
  } catch {
    return false;
  }
}

// Proxy HLS (.m3u8 & .ts) dengan Streaming Pipe + Range Header
app.get("/proxy", async (req, res) => {
  try {
    const targetUrl = req.query.url;
    const referer = req.query.referer || "https://kaembed.net/";

    if (!targetUrl || !isSafeProxyUrl(targetUrl)) {
      return res.status(403).send("URL tidak diizinkan oleh proxy");
    }

    const safeReferer = isSafeProxyUrl(referer) ? referer : "https://kaembed.net/";
    const origin = new URL(safeReferer).origin;

    const headers = {
      "User-Agent": UA,
      Referer: safeReferer,
      Origin: origin,
    };
    if (req.headers.range) {
      headers.Range = req.headers.range;
    }

    const upstream = await fetch(targetUrl, {
      headers,
      redirect: "follow",
    });

    if (!upstream.ok && upstream.status !== 206) {
      return res.status(upstream.status).send(`Upstream error: ${upstream.status}`);
    }

    const contentType = upstream.headers.get("content-type") || "application/octet-stream";
    res.setHeader("Access-Control-Allow-Origin", "*");
    res.setHeader("Content-Type", contentType);

    if (upstream.headers.get("content-range")) {
      res.setHeader("Content-Range", upstream.headers.get("content-range"));
    }
    if (upstream.headers.get("accept-ranges")) {
      res.setHeader("Accept-Ranges", upstream.headers.get("accept-ranges"));
    }

    res.status(upstream.status);

    if (targetUrl.includes(".m3u8") || contentType.includes("mpegurl")) {
      const text = await upstream.text();
      const base = new URL(upstream.url || targetUrl);
      const rewritten = text
        .split("\n")
        .map((line) => {
          const trimmed = line.trim();
          if (!trimmed || trimmed.startsWith("#")) return line;
          const absUrl = trimmed.startsWith("http")
            ? trimmed
            : new URL(trimmed, base).toString();
          return `/proxy?url=${encodeURIComponent(absUrl)}&referer=${encodeURIComponent(safeReferer)}`;
        })
        .join("\n");
      return res.send(rewritten);
    }

    if (upstream.body) {
      Readable.fromWeb(upstream.body).pipe(res);
    } else {
      const arrayBuffer = await upstream.arrayBuffer();
      res.send(Buffer.from(arrayBuffer));
    }
  } catch (err) {
    res.status(500).send(`Proxy error: ${err.message}`);
  }
});

// Health check
app.get("/", (req, res) => {
  res.json({
    api: "NOCTIS Custom FlixHQz Scraper API",
    baseUrl: BASE_URL,
    endpoints: {
      movie: "/movie/{tmdb_id}",
      tv: "/tv/{tmdb_id}/{season}/{episode}",
      proxy: "/proxy?url={m3u8_url}&referer={referer}",
    },
  });
});

// Endpoint Movie: GET /movie/:tmdbId
app.get("/movie/:tmdbId", async (req, res) => {
  try {
    const info = await getTmdbInfo(req.params.tmdbId, "movie");
    const sflixResult = await resolveFromSflix(info, "movie");

    let flixhqzResult = null;
    let watchUrl = null;
    let servers = [];
    if (!sflixResult) {
      watchUrl = await searchFlixhqz(info.title, info.year, "movie");
      servers = await getServersFromWatchPage(watchUrl);
      flixhqzResult = await resolveBestStream(servers, watchUrl);
    }

    res.json({
      title: info.title,
      year: info.year,
      ...(watchUrl ? { watchUrl } : {}),
      ...(sflixResult || flixhqzResult || {}),
      ...(servers.length ? { servers } : {}),
    });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

// Endpoint TV Series: GET /tv/:tmdbId/:season/:episode
app.get("/tv/:tmdbId/:season/:episode", async (req, res) => {
  try {
    const { tmdbId, season, episode } = req.params;
    const seasonNumber = Number(season);
    const episodeNumber = Number(episode);
    const info = await getTmdbInfo(tmdbId, "tv");
    const sflixResult = await resolveFromSflix(info, "tv", seasonNumber, episodeNumber);

    let flixhqzResult = null;
    let watchUrl = null;
    let episodeUrl = null;
    let servers = [];
    if (!sflixResult) {
      watchUrl = await searchFlixhqz(info.title, info.year, "tv");
      episodeUrl = buildEpisodeUrl(watchUrl, seasonNumber, episodeNumber);
      servers = await getServersFromWatchPage(episodeUrl, seasonNumber, episodeNumber);
      flixhqzResult = await resolveBestStream(servers, episodeUrl);
    }

    res.json({
      title: info.title,
      year: info.year,
      season: seasonNumber,
      episode: episodeNumber,
      ...(watchUrl ? { watchUrl } : {}),
      ...(episodeUrl ? { episodeUrl } : {}),
      ...(sflixResult || flixhqzResult || {}),
      ...(servers.length ? { servers } : {}),
    });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

if (process.env.VERCEL !== "1") {
  const PORT = process.env.PORT || 3001;
  app.listen(PORT, () => console.log(`NOCTIS FlixHQz API jalan di http://localhost:${PORT}`));
}

module.exports = app;

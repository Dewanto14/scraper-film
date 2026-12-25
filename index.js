const express = require("express");
const cors = require("cors");
const { Readable } = require("stream");

const app = express();
app.use(cors());

const FLIXHQZ_URL = "https://flixhqz.net";
const SFLIX_API_URL = "https://api.wecollege.net";
const SFLIX_ORIGIN = "https://www.vidy.st";
const WYZIE_SUBS_URL = "https://sub.wyzie.io";
const UA =
  "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36";

const SFLIX_HEADERS = {
  "User-Agent": UA,
  Accept: "*/*",
  "Accept-Language": "en-US,en;q=0.9,id;q=0.8",
  Origin: SFLIX_ORIGIN,
  Referer: SFLIX_ORIGIN + "/",
  "Sec-Fetch-Dest": "empty",
  "Sec-Fetch-Mode": "cors",
  "Sec-Fetch-Site": "cross-site",
};

// Daftar server utama Sflix yang dicoba berurutan
const SFLIX_SERVERS = [
  "miami",
  "boise",
  "nashville",
  "chicago",
  "vegas",
  "reno",
  "oakland",
  "seattle",
];

// Cache seed Sflix (berlaku ~30 detik per mediaId)
const seedCache = new Map();

// Konstanta dekripsi Sflix (wecollege.net)
const K_TBL = [
  1116352408, 1899447441, 3049323471, 3921009573,
  961987163, 1508970993, 2453635748, 2870763221,
  3624381080, 310598401, 607225278, 1426881987,
  1925078388, 2162078206, 2614888103, 3248222580,
];
const MAGIC_BYTES = [109, 118, 109, 49]; // "mvm1"
const isEvenProd = (n) => ((n * (n + 1)) & 1) === 0;
const isOddProd = (n) => ((n * (n + 1)) & 1) === 1;

function mix32(e) {
  e >>>= 0;
  e ^= e >>> 16;
  e = Math.imul(e, 2246822507) >>> 0;
  e ^= e >>> 13;
  e = Math.imul(e, 3266489909) >>> 0;
  return (e ^ (e >>> 16)) >>> 0;
}

function rotl32(e, t) {
  e >>>= 0;
  t &= 31;
  return t === 0 ? e >>> 0 : ((e << t) | (e >>> (32 - t))) >>> 0;
}

function base64UrlToBytes(b64) {
  const padded = b64
    .replace(/-/g, "+")
    .replace(/_/g, "/")
    .padEnd(4 * Math.ceil(b64.length / 4), "=");
  return new Uint8Array(Buffer.from(padded, "base64"));
}

function initPrngState(seedStr, mediaId) {
  if (isOddProd(seedStr.length)) {
    const S = Array(256);
    for (let i = 0; i < 256; i++) S[i] = i;
    let a = 0;
    for (let i = 0; i < 256; i++) {
      a = (a + S[i] + seedStr.charCodeAt(i % seedStr.length)) & 255;
      const tmp = S[i];
      S[i] = S[a];
      S[a] = tmp;
    }
    let acc = 1732584193;
    for (let i = 0; i < seedStr.length; i++) {
      acc = rotl32((acc ^ Math.imul(seedStr.charCodeAt(i), K_TBL[i & 15])) >>> 0, 5);
    }
    return { S, acc: mix32(acc) };
  }

  const S = Array(61);
  let fnv = 2166136261;
  for (let i = 0; i < seedStr.length; i++) {
    fnv = Math.imul(fnv ^ seedStr.charCodeAt(i), 16777619) >>> 0;
  }
  let s = mix32(mix32(fnv) ^ mix32((Number(mediaId) >>> 0) ^ 2654435769)) >>> 0;
  for (let i = 0; i < 8; i++) {
    if (isEvenProd(i)) {
      const idx = s % 61;
      s = rotl32((s + 2654435769) >>> 0, 7 + (i & 7));
      S[idx] = (s ^ mix32(s)) >>> 0;
      s = mix32((s + idx) >>> 0);
    } else {
      S[i] = K_TBL[i & 15];
    }
  }
  return { S, acc: mix32(2779096485 ^ s) >>> 0 };
}

function nextPrngWord(state, counter) {
  const S = state.S;
  let acc = state.acc;
  const idx = acc % 61;
  const mask = 0 - Number(idx in S);
  const val = S[idx] >>> 0;
  const mixed = (val ^ (Math.imul(2654435769, counter + 1) >>> 0)) >>> 0;
  let l = (((acc ^ mixed) >>> 0) | ((acc & mixed & mask) >>> 0)) >>> 0;
  l = (rotl32((l + acc) >>> 0, idx & 31) ^ rotl32(acc, Math.imul(idx, 7) & 31)) >>> 0;
  acc = mix32((l + 2654435769) >>> 0);
  S[idx] = acc >>> 0;
  state.acc = acc;
  return acc >>> 0;
}

function decryptSflixPayload(payloadB64, seedStr, mediaId) {
  const bytes = base64UrlToBytes(payloadB64.trim());
  const state = initPrngState(seedStr, mediaId);
  const keystream = new Uint8Array(bytes.length);
  let counter = 0;

  for (let i = 0; i < bytes.length; ) {
    const word = nextPrngWord(state, counter++);
    keystream[i++] = word & 255;
    if (i < bytes.length) keystream[i++] = (word >>> 8) & 255;
    if (i < bytes.length) keystream[i++] = (word >>> 16) & 255;
    if (i < bytes.length) keystream[i++] = (word >>> 24) & 255;
  }

  for (let i = 0; i < bytes.length; i++) {
    bytes[i] ^= keystream[i];
  }
  for (let i = 0; i < MAGIC_BYTES.length; i++) {
    if (bytes[i] !== MAGIC_BYTES[i]) {
      throw new Error("Sflix decrypt failed: bad seed or tampered payload");
    }
  }
  return Buffer.from(bytes.subarray(MAGIC_BYTES.length)).toString("utf8");
}

async function getSflixSeed(mediaId, forceRefresh = false) {
  const key = String(mediaId);
  const now = Date.now();
  const cached = seedCache.get(key);
  if (!forceRefresh && cached && cached.expiresAt - 5000 > now) {
    return cached.seed;
  }

  const res = await fetch(`${SFLIX_API_URL}/seed?mediaId=${encodeURIComponent(key)}`, {
    headers: SFLIX_HEADERS,
    signal: AbortSignal.timeout(5000),
  });
  if (!res.ok) throw new Error(`Sflix seed error: ${res.status}`);

  const data = await res.json();
  const ttlMs = data.ttlMs ?? data.ttl ?? 30000;
  seedCache.set(key, { seed: data.seed, expiresAt: now + ttlMs });
  return data.seed;
}

async function fetchSflixServer(server, info, type, season = 1, episode = 1) {
  const run = async (forceRefresh = false) => {
    const seed = await getSflixSeed(info.tmdbId, forceRefresh);
    const params = new URLSearchParams({
      title: info.title,
      mediaType: type === "movie" ? "movie" : "tv",
      year: info.year || "",
      episodeId: String(episode),
      seasonId: String(season),
      tmdbId: String(info.tmdbId),
      imdbId: info.imdbId || "",
      seed,
    });
    if (info.totalSeasons) {
      params.set("totalSeasons", String(info.totalSeasons));
    }
    if (server === "munich") {
      params.set("language", "german");
    }

    const url = `${SFLIX_API_URL}/${server}/sources?${params.toString()}`;
    const res = await fetch(url, {
      headers: SFLIX_HEADERS,
      signal: AbortSignal.timeout(5000),
    });
    if (!res.ok) {
      const err = new Error(`Sflix ${server} HTTP ${res.status}`);
      err.status = res.status;
      throw err;
    }

    const encryptedText = await res.text();
    const decryptedJson = decryptSflixPayload(encryptedText, seed, info.tmdbId);
    return JSON.parse(decryptedJson);
  };

  try {
    return await run(false);
  } catch (err) {
    if (err.status === 401) {
      seedCache.delete(String(info.tmdbId));
      return await run(true);
    }
    throw err;
  }
}

async function resolveFromSflix(info, type, season = 1, episode = 1) {
  const sflixErrors = [];
  for (const server of SFLIX_SERVERS) {
    try {
      const data = await fetchSflixServer(server, info, type, season, episode);
      let sources = Array.isArray(data.sources) ? data.sources : [];
      if (server === "austin") {
        sources = sources.filter((s) => s && s.quality === "English");
      } else if (server === "delhi") {
        sources = sources.filter((s) => s && s.quality === "Hindi");
      }

      const firstPlayable = sources.find((s) => s && (s.url || s.file || s.src));
      if (firstPlayable) {
        const m3u8 = firstPlayable.url || firstPlayable.file || firstPlayable.src;
        return {
          provider: "sflix",
          server,
          m3u8,
          headers: {
            Origin: SFLIX_ORIGIN,
            Referer: SFLIX_ORIGIN + "/",
          },
          sources,
          subtitles: Array.isArray(data.subtitles) ? data.subtitles : [],
          ...(data.thumbnail ? { thumbnail: data.thumbnail } : {}),
        };
      }
      sflixErrors.push(`${server}: no playable source`);
    } catch (err) {
      sflixErrors.push(`${server}: ${err.message}`);
    }
  }
  console.error("Sflix failed:", sflixErrors);
  return { m3u8: null, sflixErrors };
}

// ======================= WYZIE SUBS & MERGER =======================

async function fetchWyzieSubtitles(info, type, season = null, episode = null) {
  const apiKey = process.env.WYZIE_API_KEY;
  if (!apiKey) {
    return { subs: [], debug: "WYZIE_API_KEY tidak terbaca di process.env" };
  }

  const tryFetch = async (id) => {
    const params = new URLSearchParams({
      id: String(id),
      key: apiKey,
    });
    if (type === "tv" && season && episode) {
      params.set("season", String(season));
      params.set("episode", String(episode));
    }
    const url = `${WYZIE_SUBS_URL}/search?${params.toString()}`;
    const res = await fetch(url, {
      headers: { "User-Agent": UA, Accept: "application/json" },
      signal: AbortSignal.timeout(7000),
    });
    const text = await res.text();
    if (!res.ok) {
      return { ok: false, status: res.status, body: text.slice(0, 200), data: [] };
    }
    try {
      const data = JSON.parse(text);
      return { ok: true, status: res.status, count: Array.isArray(data) ? data.length : 0, data: Array.isArray(data) ? data : [] };
    } catch {
      return { ok: false, status: res.status, body: "Bukan JSON: " + text.slice(0, 150), data: [] };
    }
  };

  try {
    let r = await tryFetch(info.tmdbId);
    let usedId = `tmdb:${info.tmdbId}`;
    if (!r.data.length && info.imdbId) {
      r = await tryFetch(info.imdbId);
      usedId = `imdb:${info.imdbId}`;
    }

    const subs = r.data
      .filter((s) => s && (s.url || s.file))
      .map((s) => ({
        file: s.url || s.file,
        label: s.display || s.language || s.lang || "Subtitle",
        kind: "captions",
        source: "wyzie",
        format: s.format || (String(s.url || s.file).includes(".srt") ? "srt" : "vtt"),
      }));

    return { subs, debug: { usedId, ...r, data: undefined } };
  } catch (err) {
    return { subs: [], debug: { error: err.message } };
  }
}

function mergeSubtitles(sflixSubs = [], flixhqzSubs = [], wyzieSubs = []) {
  const seen = new Set();
  const tagged = [
    ...(Array.isArray(sflixSubs) ? sflixSubs.map((s) => ({ ...s, source: s.source || "sflix" })) : []),
    ...(Array.isArray(flixhqzSubs) ? flixhqzSubs.map((s) => ({ ...s, source: s.source || "flixhqz" })) : []),
    ...(Array.isArray(wyzieSubs) ? wyzieSubs : []),
  ];

  const merged = [];
  for (const sub of tagged) {
    const file = sub?.file || sub?.url;
    if (!file || seen.has(file)) continue;
    seen.add(file);
    merged.push({
      file,
      label: sub.label || sub.lang || "Unknown",
      kind: sub.kind || "captions",
      source: sub.source,
      ...(sub.default ? { default: true } : {}),
      ...(sub.format ? { format: sub.format } : {}),
    });
  }

  // Prioritaskan Indonesian & English di paling atas
  const rank = (label = "") => {
    const l = label.toLowerCase();
    if (l.includes("indonesia") || l.includes("[ind]")) return 0;
    if (l.includes("english") || l.includes("[eng]")) return 1;
    return 2;
  };
  return merged.sort((a, b) => rank(a.label) - rank(b.label));
}

// ======================= TMDB HELPER =======================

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

// ======================= FALLBACK: FLIXHQZ.NET / VIDMOLY =======================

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
    const searchUrl = `${FLIXHQZ_URL}/search?keyword=${encodeURIComponent(kw)}`;
    const res = await fetch(searchUrl, {
      headers: {
        "User-Agent": UA,
        Referer: FLIXHQZ_URL + "/",
        Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
      },
      signal: AbortSignal.timeout(4000),
    });
    if (!res.ok) continue;

    const html = await res.text();
    const links = [];
    let m;
    while ((m = regex.exec(html)) !== null) {
      const full = m[1].startsWith("http") ? m[1] : `${FLIXHQZ_URL}${m[1]}`;
      if (!links.includes(full)) links.push(full);
    }

    if (links.length) {
      return (
        links.find((u) => u.includes(slugTarget) && year && u.includes(year)) ||
        links.find((u) => u.includes(slugTarget)) ||
        (year && links.find((u) => u.includes(year))) ||
        links[0]
      );
    }
  }

  if (type === "movie" && year) {
    return `${FLIXHQZ_URL}/watch-movie/${slugTarget}-${year}-online-subtitrat/`;
  }
  if (type === "tv" && year) {
    return `${FLIXHQZ_URL}/watch-series/${slugTarget}-${year}-watch-online/`;
  }

  throw new Error(`Tidak ada hasil ${type} untuk "${title}" di flixhqz.net`);
}

function buildEpisodeUrl(watchUrl, season, episode) {
  const s = String(season).padStart(2, "0");
  const e = String(episode).padStart(2, "0");
  const cleanUrl = watchUrl.replace(/\/+$/, "");
  const epBase = cleanUrl.replace("/watch-series/", "/episode/");
  return `${epBase}/s${s}-e${e}/`;
}

async function getServersFromWatchPage(watchUrl, season = null, episode = null) {
  const pageRes = await fetch(watchUrl, {
    headers: {
      "User-Agent": UA,
      Referer: FLIXHQZ_URL + "/",
      Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    },
    signal: AbortSignal.timeout(4000),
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

  const ajaxRes = await fetch(`${FLIXHQZ_URL}/ajax/ajax.php`, {
    method: "POST",
    headers: {
      "User-Agent": UA,
      Referer: watchUrl,
      Origin: FLIXHQZ_URL,
      "X-Requested-With": "XMLHttpRequest",
      Accept: "application/json, text/javascript, */*; q=0.01",
    },
    body: fd,
    signal: AbortSignal.timeout(4000),
  });

  const text = await ajaxRes.text();
  try {
    const json = JSON.parse(text);
    return Array.isArray(json) ? json : json ? [json] : [];
  } catch {
    throw new Error(`Response ajax.php bukan JSON (status ${ajaxRes.status})`);
  }
}

async function fetchSubtitlesFromParam(embedUrl) {
  try {
    const u = new URL(embedUrl);
    const subUrl = u.searchParams.get("sub.info") || u.searchParams.get("subget");
    if (!subUrl) return [];
    const res = await fetch(subUrl, {
      headers: { "User-Agent": UA },
      signal: AbortSignal.timeout(4000),
    });
    if (!res.ok) return [];
    const data = await res.json();
    return Array.isArray(data) ? data : [];
  } catch {
    return [];
  }
}

async function extractStreamFromEmbed(embedUrl, referer) {
  const res = await fetch(embedUrl, {
    headers: {
      "User-Agent": UA,
      Referer: referer,
      Accept: "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    },
    redirect: "follow",
    signal: AbortSignal.timeout(4000),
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

  let origin = FLIXHQZ_URL;
  try {
    origin = new URL(embedUrl).origin;
  } catch {}

  const subtitles = await fetchSubtitlesFromParam(embedUrl);
  return {
    provider: "flixhqz",
    embedUrl,
    headers: { Origin: origin, Referer: origin + "/" },
    m3u8: m3u8Match ? m3u8Match[0] : null,
    subtitles,
  };
}

async function resolveFromFlixhqz(info, type, season = null, episode = null) {
  const watchUrl = await searchFlixhqz(info.title, info.year, type);
  const targetUrl =
    type === "tv" ? buildEpisodeUrl(watchUrl, season, episode) : watchUrl;
  const servers = await getServersFromWatchPage(targetUrl, season, episode);

  let bestResult = null;
  for (const s of servers) {
    const link = s?.link || s?.url || s?.embed || s?.src;
    if (!link || !/^https?:\/\//i.test(link)) continue;
    if (link.includes("videasy.net")) continue;
    try {
      const result = await extractStreamFromEmbed(link, targetUrl);
      if (result.m3u8) {
        bestResult = { server: s.name, ...result };
        break;
      }
      if (!bestResult) bestResult = { server: s.name, ...result };
    } catch {}
  }

  return {
    ...(bestResult || { provider: "flixhqz", m3u8: null, subtitles: [] }),
    watchUrl,
    ...(type === "tv" ? { episodeUrl: targetUrl } : {}),
    servers,
  };
}

// ======================= PROXY HLS STREAMING =======================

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

function rewriteM3u8(playlist, baseUrl, referer, proxyOrigin) {
  const toProxy = (target) => {
    try {
      const absolute = new URL(target, baseUrl).href;
      if (!isSafeProxyUrl(absolute)) return target;
      return `${proxyOrigin}/proxy?url=${encodeURIComponent(absolute)}&referer=${encodeURIComponent(referer)}`;
    } catch {
      return target;
    }
  };

  return playlist
    .split("\n")
    .map((line) => {
      const trimmed = line.trim();
      if (!trimmed) return line;
      if (trimmed.startsWith("#")) {
        return line.replace(/URI="([^"]+)"/gi, (_m, uri) => `URI="${toProxy(uri)}"`);
      }
      return toProxy(trimmed);
    })
    .join("\n");
}

app.get("/proxy", async (req, res) => {
  const targetUrl = String(req.query.url || "");
  const referer = String(req.query.referer || SFLIX_ORIGIN + "/");

  if (!targetUrl || !isSafeProxyUrl(targetUrl)) {
    return res.status(400).json({ error: "URL proxy tidak valid atau diblokir" });
  }

  let origin = SFLIX_ORIGIN;
  try {
    origin = new URL(referer).origin;
  } catch {}

  const headers = {
    "User-Agent": UA,
    Referer: referer,
    Origin: origin,
    Accept: "*/*",
  };
  if (req.headers.range) {
    headers.Range = req.headers.range;
  }

  try {
    const upstream = await fetch(targetUrl, {
      headers,
      redirect: "follow",
    });

    if (!upstream.ok && upstream.status !== 206) {
      return res.status(upstream.status).json({
        error: `Upstream error: ${upstream.status}`,
      });
    }

    const contentType = upstream.headers.get("content-type") || "";
    const isPlaylist =
      /mpegurl/i.test(contentType) || /\.m3u8?(\?|$)/i.test(targetUrl);

    if (isPlaylist) {
      const text = await upstream.text();
      const proto = req.headers["x-forwarded-proto"] || req.protocol || "https";
      const host = req.headers["x-forwarded-host"] || req.get("host");
      const proxyOrigin = `${proto}://${host}`;
      const rewritten = rewriteM3u8(text, upstream.url || targetUrl, referer, proxyOrigin);

      res.setHeader("Content-Type", "application/vnd.apple.mpegurl; charset=utf-8");
      res.setHeader("Cache-Control", "no-store");
      res.setHeader("Access-Control-Allow-Origin", "*");
      return res.send(rewritten);
    }

    res.status(upstream.status);
    res.setHeader("Content-Type", contentType || "application/octet-stream");
    res.setHeader("Cache-Control", "public, max-age=3600");
    res.setHeader("Access-Control-Allow-Origin", "*");
    const contentLength = upstream.headers.get("content-length");
    if (contentLength) res.setHeader("Content-Length", contentLength);
    const contentRange = upstream.headers.get("content-range");
    if (contentRange) res.setHeader("Content-Range", contentRange);
    const acceptRanges = upstream.headers.get("accept-ranges");
    if (acceptRanges) res.setHeader("Accept-Ranges", acceptRanges);

    if (!upstream.body) return res.end();
    return Readable.fromWeb(upstream.body).pipe(res);
  } catch (err) {
    return res.status(502).json({
      error: "Gagal melakukan proxy stream",
      detail: err?.message || String(err),
    });
  }
});

// ======================= ROUTES =======================

app.get("/", (_req, res) => {
  res.json({
    ok: true,
    service: "NOCTIS scraper-film API",
    providers: ["sflix", "flixhqz"],
    subtitleSources: ["sflix", "flixhqz", "wyzie"],
    endpoints: {
      movie: "/movie/:tmdbId",
      tv: "/tv/:tmdbId/:season/:episode",
      proxy: "/proxy?url=...&referer=...",
    },
  });
});

app.get("/movie/:tmdbId", async (req, res) => {
  const { tmdbId } = req.params;
  if (!/^\d+$/.test(tmdbId)) {
    return res.status(400).json({ error: "tmdbId harus berupa angka" });
  }

  try {
    const info = await getTmdbInfo(tmdbId, "movie");

      // Jalankan Sflix + FlixHQz + Wyzie Subs secara paralel
    const [sflix, fallback, wyzieRes] = await Promise.all([
      resolveFromSflix(info, "movie", 1, 1),
      resolveFromFlixhqz(info, "movie").catch(() => null),
      fetchWyzieSubtitles(info, "movie"),
    ]);

    const subtitles = mergeSubtitles(
      sflix?.subtitles,
      fallback?.subtitles,
      Array.isArray(wyzieRes) ? wyzieRes : wyzieRes?.subs || []
    );

    // 1. Primary: Sflix
    if (sflix?.m3u8) {
      return res.json({
        title: info.title,
        year: info.year,
        ...sflix,
        subtitles,
      });
    }

    // 2. Fallback: Flixhqz / Vidmoly
    return res.json({
      title: info.title,
      year: info.year,
      sflixErrors: sflix?.sflixErrors || [],
      ...(fallback || { provider: "flixhqz", m3u8: null }),
      subtitles,
    });
  } catch (err) {
    return res.status(500).json({
      title: null,
      m3u8: null,
      error: err?.message || "Gagal mengambil stream movie",
    });
  }
});

app.get("/tv/:tmdbId/:season/:episode", async (req, res) => {
  const { tmdbId, season, episode } = req.params;
  const s = Number(season);
  const e = Number(episode);

  if (!/^\d+$/.test(tmdbId) || !Number.isInteger(s) || s < 1 || !Number.isInteger(e) || e < 1) {
    return res.status(400).json({ error: "Parameter tmdbId/season/episode tidak valid" });
  }

  try {
    const info = await getTmdbInfo(tmdbId, "tv");

    // Jalankan Sflix + FlixHQz + Wyzie Subs secara paralel
    const [sflix, fallback, wyzieRes] = await Promise.all([
      resolveFromSflix(info, "tv", s, e),
      resolveFromFlixhqz(info, "tv", s, e).catch(() => null),
      fetchWyzieSubtitles(info, "tv", s, e),
    ]);

    const subtitles = mergeSubtitles(
      sflix?.subtitles,
      fallback?.subtitles,
      Array.isArray(wyzieRes) ? wyzieRes : wyzieRes?.subs || []
    );

    // 1. Primary: Sflix
    if (sflix?.m3u8) {
      return res.json({
        title: info.title,
        year: info.year,
        season: s,
        episode: e,
        ...sflix,
        subtitles,
      });
    }

    // 2. Fallback: Flixhqz / Vidmoly
    return res.json({
      title: info.title,
      year: info.year,
      season: s,
      episode: e,
      sflixErrors: sflix?.sflixErrors || [],
      ...(fallback || { provider: "flixhqz", m3u8: null }),
      subtitles,
    });
  } catch (err) {
    return res.status(500).json({
      title: null,
      m3u8: null,
      error: err?.message || "Gagal mengambil stream TV series",
    });
  }
});

// Untuk dijalankan lokal
if (require.main === module) {
  const PORT = process.env.PORT || 3000;
  app.listen(PORT, () => console.log(`Scraper API jalan di http://localhost:${PORT}`));
}

// Export untuk Vercel Serverless
module.exports = app;

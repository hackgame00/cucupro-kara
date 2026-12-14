"""
KTV Android TV — Live PC Preview Server (Port 8899).
Runs the EXACT same `assets/tv.html` (TV Screen) and `assets/phone.html` (Phone Song-Picker)
that will be packaged inside `KTV_AndroidTV.apk`!

- TV Screen   : http://127.0.0.1:8899/tv
- Phone Picker: http://<LAN_IP>:8899/phone  (scan QR shown on TV screen!)
"""

import base64
from collections import OrderedDict
import io
import json
import os
import re
import socket
import sys
import threading
import time
import urllib.parse
import urllib.request
import webbrowser
from typing import Any, Dict, List

import qrcode
from flask import Flask, Response, jsonify, request, send_from_directory
from flask_cors import CORS

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
ASSETS_DIR = os.path.join(BASE_DIR, "assets")
DATA_FILE = os.path.join(BASE_DIR, "ktv_data.json")

app = Flask(__name__, static_folder=ASSETS_DIR, static_url_path="/assets")
CORS(app)

# =============================================================================
# PERSISTENT FAVORITES & HISTORY LIBRARY
# =============================================================================
def _load_library() -> Dict[str, List[Dict[str, Any]]]:
    if os.path.exists(DATA_FILE):
        try:
            with open(DATA_FILE, "r", encoding="utf-8") as f:
                d = json.load(f)
            return {
                "favorites": list(d.get("favorites", []))[:100],
                "history": list(d.get("history", []))[:40],
            }
        except Exception:
            pass
    return {"favorites": [], "history": []}


def _save_library():
    tmp = DATA_FILE + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(ktv_library, f, ensure_ascii=False, indent=2)
        os.replace(tmp, DATA_FILE)
    except Exception:
        pass


ktv_library: Dict[str, List[Dict[str, Any]]] = _load_library()
broken_ids = set()

# =============================================================================
# KTV QUEUE & PLAYBACK STATE (shared between TV & all connected phones)
# =============================================================================
state_lock = threading.Lock()
ktv_state: Dict[str, Any] = {
    "version": 1,
    "now_playing": None,   # {"id", "title", "channel", "duration", "thumb", "uid", "requester"}
    "queue": [],           # list of song dicts
    "paused": False,
    "volume": 85,          # 0..100
    "show_qr": True,
    "scoring_enabled": True,
    "view_mode": "home",   # "home" | "player"
    "marquee_msg": "",     # VIP on-screen greeting banner from phone
    "marquee_seq": 0,
    "last_event": "",
    "command_seq": 0,
    "last_command": "",    # "replay" | "next" | "seek_forward" | ""
    "seek_delta": 0,
    "reaction_seq": 0,
    "last_reaction": None, # {"type": "clap|heart|fire|firework", "sender": str}
    "favorites_ids": [s.get("id", "") for s in ktv_library["favorites"] if s.get("id")],
    "connected_phones": 0,
}
active_phones: Dict[str, float] = {}  # client_ip -> last_seen_ts


def _song_meta(data: Dict[str, Any]) -> Dict[str, str]:
    return {
        "id": str(data.get("id", "")),
        "title": str(data.get("title", "Bài hát Karaoke")),
        "channel": str(data.get("channel", "YouTube")),
        "duration": str(data.get("duration", "")),
        "quality": str(data.get("quality", "")),
        "thumb": str(data.get("thumb", "")),
    }


def _record_history_locked(song: Dict[str, Any]):
    sid = song.get("id", "")
    if not sid:
        return
    clean = _song_meta(song)
    ktv_library["history"] = [h for h in ktv_library["history"] if h.get("id") != sid]
    ktv_library["history"].insert(0, clean)
    ktv_library["history"] = ktv_library["history"][:40]
    _save_library()


def clean_song_title(title: str) -> str:
    """Strip Karaoke tags/brackets/tone labels to extract clean core song name."""
    s = str(title or "")
    s = s.split("|")[0]
    s = re.sub(r"\[[^\]]*\]|\([^)]*\)", " ", s)
    noise = [
        "karaoke", "beat chuẩn", "beat chuan", "beat gốc", "beat goc",
        "tone nam", "tone nữ", "tone nu", "tone thấp", "tone thap",
        "tone cao", "phối mới", "phoi moi", "nhạc sống", "nhac song",
        "song ca", "full hd", "1080p", "2160p", "4k", "hd",
        "official", "version", "mv", "lyrics", "lyric", "beat", "vip", "pro",
    ]
    for w in noise:
        s = re.sub(r"(?i)\b" + re.escape(w) + r"\b", " ", s)
    s = re.sub(r"[-–_/]+", " ", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s or title.strip()

# Category catalog cache so switching genres on TV/Phone is instant
CATALOG_QUERIES: Dict[str, str] = {
    "hot": "karaoke nhạc trẻ hot nhất hiện nay beat chuẩn",
    "bolero": "karaoke bolero trữ tình hay nhất beat chuẩn",
    "nhactre": "karaoke nhạc trẻ việt nam mới nhất beat chuẩn",
    "songca": "karaoke song ca nam nữ hay nhất beat chuẩn",
    "remix": "karaoke remix nhạc sống sôi động beat chuẩn",
    "acoustic": "karaoke acoustic guitar phòng trà beat chuẩn",
    "nhacdo": "karaoke nhạc đỏ cách mạng hào hùng beat chuẩn",
    # Music listening mode (non-karaoke original songs / MVs / remixes)
    "music_hot": "nhạc trẻ việt nam hot nhất hiện nay official mv",
    "music_bolero": "nhạc bolero trữ tình hay nhất ca sĩ hát",
    "music_nhactre": "nhạc trẻ việt nam mới nhất hay nhất official audio",
    "music_songca": "song ca nhạc trữ tình bolero hay nhất",
    "music_remix": "nhạc trẻ remix nonstop sôi động hay nhất",
    "music_acoustic": "nhạc acoustic chill phòng trà nhẹ nhàng",
    "music_nhacdo": "nhạc đỏ cách mạng hào hùng ca sĩ hát",
}
catalog_cache: Dict[str, Dict[str, Any]] = {}
catalog_lock = threading.Lock()


def get_lan_ip() -> str:
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(0.5)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return "127.0.0.1"


def make_qr_data_url(url: str) -> str:
    img = qrcode.make(url)
    buf = io.BytesIO()
    img.save(buf, format="PNG")
    return "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode("ascii")


def _parse_duration_sec(dur: str) -> int:
    if not dur:
        return 0
    parts = [p for p in dur.strip().split(":") if p.isdigit()]
    if len(parts) == 2:
        return int(parts[0]) * 60 + int(parts[1])
    if len(parts) == 3:
        return int(parts[0]) * 3600 + int(parts[1]) * 60 + int(parts[2])
    return 0


def _parse_views(txt: str) -> int:
    if not txt:
        return 0
    t = txt.lower().replace("\xa0", " ").strip()
    m = re.search(r"([\d.,]+)\s*(tr|triệu|m|n|nghìn|k|tỷ|b)?", t)
    if not m:
        return 0
    num_s = m.group(1)
    unit = m.group(2) or ""
    # Handle Vietnamese decimal comma when unit present (e.g., "1,2 tr")
    if unit:
        num_s = num_s.replace(",", ".")
        try:
            val = float(num_s)
        except ValueError:
            return 0
        mult = {"tỷ": 1_000_000_000, "b": 1_000_000_000, "tr": 1_000_000, "triệu": 1_000_000, "m": 1_000_000, "n": 1_000, "nghìn": 1_000, "k": 1_000}.get(unit, 1)
        return int(val * mult)
    digits = re.sub(r"\D", "", num_s)
    return int(digits) if digits else 0


cursor_lock = threading.Lock()
_cursor_seq = 0
_search_cursors: "OrderedDict[str, Dict[str, Any]]" = OrderedDict()


def _save_cursor(token: str, api_key: str, client_ver: str, want_medley: bool, auto_karaoke: bool = True) -> str:
    global _cursor_seq
    if not token or not api_key:
        return ""
    with cursor_lock:
        _cursor_seq += 1
        cid = f"c_{_cursor_seq}"
        _search_cursors[cid] = {
            "token": token,
            "api_key": api_key,
            "client_ver": client_ver or "2.20250101.00.00",
            "want_medley": want_medley,
            "auto_karaoke": auto_karaoke,
        }
        while len(_search_cursors) > 32:
            _search_cursors.popitem(last=False)
        return cid


def _collect_scored_videos(data: Any, want_medley: bool, max_scan: int, limit: int, auto_karaoke: bool = True) -> tuple:
    import math
    candidates: List[Dict[str, Any]] = []
    seen = set()
    cont_tokens: List[str] = []
    fallback_tokens: List[str] = []

    def walk(obj):
        if isinstance(obj, dict):
            if "continuationItemRenderer" in obj:
                cir = obj["continuationItemRenderer"]
                if isinstance(cir, dict):
                    ep = cir.get("continuationEndpoint", {})
                    cc = ep.get("continuationCommand", {}) if isinstance(ep, dict) else {}
                    tok = cc.get("token", "") if isinstance(cc, dict) else ""
                    if tok:
                        cont_tokens.append(tok)
            if "continuationCommand" in obj and len(fallback_tokens) < 4:
                tok = obj["continuationCommand"].get("token", "")
                if tok:
                    fallback_tokens.append(tok)
            if "videoRenderer" in obj:
                if len(candidates) >= max_scan:
                    return
                vr = obj["videoRenderer"]
                vid = vr.get("videoId")
                if vid and vid not in seen:
                    seen.add(vid)
                    title_runs = vr.get("title", {}).get("runs", [])
                    title = "".join(r.get("text", "") for r in title_runs) or "Karaoke"
                    ch_runs = vr.get("ownerText", {}).get("runs", [])
                    channel = "".join(r.get("text", "") for r in ch_runs) or "YouTube"
                    dur = vr.get("lengthText", {}).get("simpleText", "")
                    view_txt = vr.get("shortViewCountText", {}).get("simpleText", "") or vr.get("viewCountText", {}).get("simpleText", "")
                    badges = [
                        b.get("metadataBadgeRenderer", {}).get("label", "").upper()
                        for b in vr.get("badges", [])
                        if isinstance(b, dict)
                    ]

                    tl = title.lower()
                    score = max(0.0, 14.0 - len(candidates) * 0.5)
                    quality = ""

                    if "4K" in badges or "4k" in tl or "2160p" in tl:
                        score += 36
                        quality = "4K"
                    elif "HD" in badges or "full hd" in tl or "1080p" in tl or "hd" in tl:
                        score += 22
                        quality = "HD"

                    if auto_karaoke:
                        if "karaoke" in tl:
                            score += 20
                        if any(k in tl for k in ("beat chuẩn", "beat chuan", "beat gốc", "beat goc", "nhạc chuẩn", "âm thanh chuẩn", "studio", "master", "vip", "pro")):
                            score += 22
                            if not quality:
                                quality = "BEAT CHUẨN"
                        elif "beat" in tl:
                            score += 10
                        if any(k in tl for k in ("official mv", "official video", "official music video", "vevo")):
                            score -= 18
                    else:
                        if any(k in tl for k in ("official mv", "official video", "official music video", "official audio", "vevo", "lyric", "lyrics", "remix", "nonstop", "acoustic", "live")):
                            score += 20
                            if not quality and ("official" in tl or "mv" in tl):
                                quality = "MV GỐC"
                        if "karaoke" in tl or "beat chuẩn" in tl or "beat gốc" in tl:
                            score -= 35

                    views = _parse_views(view_txt)
                    if views > 0:
                        score += min(22.0, math.log10(views + 1) * 3.4)

                    sec = _parse_duration_sec(dur)
                    if 0 < sec < 90:
                        score -= 45
                    elif sec > 900 and not want_medley:
                        score -= 35

                    if any(k in tl for k in ("reaction", "livestream", "nhạc chuông", "shorts", "cover guitar")):
                        score -= 30

                    candidates.append({
                        "score": score,
                        "id": vid,
                        "title": title,
                        "channel": channel,
                        "duration": dur,
                        "quality": quality,
                        "thumb": f"https://i.ytimg.com/vi/{vid}/mqdefault.jpg",
                    })
                return
            for v in obj.values():
                walk(v)
        elif isinstance(obj, list):
            for item in obj:
                walk(item)

    walk(data)
    candidates.sort(key=lambda x: x["score"], reverse=True)
    items = [{k: v for k, v in item.items() if k != "score"} for item in candidates[:limit]]
    tok = cont_tokens[0] if cont_tokens else (fallback_tokens[0] if fallback_tokens else "")
    return items, tok


def search_youtube_page(query: str, auto_karaoke: bool = True, limit: int = 26) -> Dict[str, Any]:
    """
    Fast, dependency-free YouTube search using ytInitialData + pagination cursor support.
    """
    q = query.strip()
    if not q:
        return {"results": [], "next_cursor": ""}

    vid_match = re.search(r"(?:v=|youtu\.be/|shorts/)([A-Za-z0-9_-]{11})", q)
    if vid_match:
        vid = vid_match.group(1)
        return {
            "results": [{
                "id": vid,
                "title": f"Video YouTube ({vid})",
                "channel": "YouTube Link",
                "duration": "",
                "quality": "HD",
                "thumb": f"https://i.ytimg.com/vi/{vid}/hqdefault.jpg",
            }],
            "next_cursor": "",
        }

    q_lower = q.lower()
    want_medley = any(k in q_lower for k in ("liên khúc", "lien khuc", "medley", "lk ", "nonstop"))
    if auto_karaoke and "karaoke" not in q_lower and "beat" not in q_lower:
        q = f"{q} karaoke beat chuẩn"

    url = "https://www.youtube.com/results?search_query=" + urllib.parse.quote(q)
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
            "Accept-Language": "vi-VN,vi;q=0.9,en;q=0.8",
            "Cookie": "CONSENT=YES+cb.20210328-17-p0.en+FX+417; SOCS=CAESEwgDEgk0ODE3Nzk3MjQaAmVuIAEaBgiA_LyaBg",
        },
    )
    with urllib.request.urlopen(req, timeout=8) as resp:
        html = resp.read().decode("utf-8", errors="ignore")

    key_m = re.search(r'"INNERTUBE_API_KEY"\s*:\s*"([^"]+)"', html)
    ver_m = re.search(r'"INNERTUBE_CLIENT_VERSION"\s*:\s*"([^"]+)"', html)
    api_key = key_m.group(1) if key_m else ""
    client_ver = ver_m.group(1) if ver_m else "2.20250101.00.00"

    m = re.search(r"var ytInitialData\s*=\s*(\{.*?\});</script>", html, re.S)
    if not m:
        m = re.search(r"ytInitialData\"\s*\]\s*=\s*(\{.*?\});", html, re.S)
    if not m:
        return {"results": [], "next_cursor": ""}

    data = json.loads(m.group(1))
    max_scan = max(limit * 2, 48)
    items, cont_tok = _collect_scored_videos(data, want_medley, max_scan, limit, auto_karaoke=auto_karaoke)
    next_cursor = _save_cursor(cont_tok, api_key, client_ver, want_medley, auto_karaoke=auto_karaoke)
    return {"results": items, "next_cursor": next_cursor}


def search_youtube_karaoke(query: str, auto_karaoke: bool = True, limit: int = 26) -> List[Dict[str, str]]:
    return search_youtube_page(query, auto_karaoke=auto_karaoke, limit=limit)["results"]


def search_youtube_more(cursor_id: str, limit: int = 24) -> Dict[str, Any]:
    if not cursor_id:
        return {"results": [], "next_cursor": ""}
    with cursor_lock:
        info = _search_cursors.get(cursor_id)
    if not info:
        return {"results": [], "next_cursor": ""}

    api_url = f"https://www.youtube.com/youtubei/v1/search?key={urllib.parse.quote(info['api_key'])}"
    payload = json.dumps({
        "context": {
            "client": {
                "clientName": "WEB",
                "clientVersion": info["client_ver"],
                "hl": "vi",
                "gl": "VN",
            }
        },
        "continuation": info["token"],
    }).encode("utf-8")
    req = urllib.request.Request(
        api_url,
        data=payload,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
            "Accept-Language": "vi-VN,vi;q=0.9,en;q=0.8",
        },
    )
    with urllib.request.urlopen(req, timeout=8) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="ignore"))

    max_scan = max(limit * 2, 44)
    ak = info.get("auto_karaoke", True)
    items, cont_tok = _collect_scored_videos(data, info["want_medley"], max_scan, limit, auto_karaoke=ak)
    next_cursor = _save_cursor(cont_tok, info["api_key"], info["client_ver"], info["want_medley"], auto_karaoke=ak)
    return {"results": items, "next_cursor": next_cursor}


# =============================================================================
# ROUTES
# =============================================================================
@app.route("/")
def root():
    return send_from_directory(ASSETS_DIR, "tv.html")


@app.route("/tv")
def tv_page():
    return send_from_directory(ASSETS_DIR, "tv.html")


@app.route("/phone")
def phone_page():
    return send_from_directory(ASSETS_DIR, "phone.html")


@app.route("/manifest.json")
def web_manifest():
    return jsonify({
        "name": "CuCuPro KaRa",
        "short_name": "CuCuPro KaRa",
        "start_url": "/phone",
        "display": "standalone",
        "background_color": "#070810",
        "theme_color": "#0b0e1c",
        "icons": [
            {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
            {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
        ],
    })


@app.route("/apple-touch-icon.png")
def apple_touch_icon():
    return send_from_directory(ASSETS_DIR, "apple-touch-icon.png", mimetype="image/png")


@app.route("/icon-192.png")
def icon_192():
    return send_from_directory(ASSETS_DIR, "icon-192.png", mimetype="image/png")


@app.route("/icon-512.png")
def icon_512():
    return send_from_directory(ASSETS_DIR, "icon-512.png", mimetype="image/png")


@app.route("/favicon.ico")
def favicon_ico():
    return send_from_directory(ASSETS_DIR, "icon-192.png", mimetype="image/png")


@app.route("/health", methods=["GET"])
def health_check():
    return jsonify({"ok": True, "service": "CuCuPro KaRa"})


@app.route("/api/info", methods=["GET"])
def api_info():
    ip = get_lan_ip()
    host = (request.headers.get("X-Forwarded-Host") or request.host or "").split(",")[0].strip()
    proto = (request.headers.get("X-Forwarded-Proto") or request.scheme or "http").split(",")[0].strip()
    host_no_port = host.split(":")[0].lower()
    if host and host_no_port not in ("127.0.0.1", "localhost", "0.0.0.0"):
        phone_url = f"{proto}://{host}/phone"
    else:
        port = int(os.environ.get("PORT", "8899"))
        phone_url = f"http://{ip}:{port}/phone"
    return jsonify({
        "lan_ip": ip,
        "phone_url": phone_url,
        "qr_data_url": make_qr_data_url(phone_url),
    })


@app.route("/api/state", methods=["GET"])
def api_state():
    now_ts = time.time()
    cid = request.args.get("cid", "").strip()
    xff = (request.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
    client_key = cid or xff or request.remote_addr or ""
    role = request.args.get("role", "")
    with state_lock:
        if role == "phone" and client_key:
            active_phones[client_key] = now_ts
        # Expire phones inactive for > 12s
        stale = [k for k, ts in active_phones.items() if now_ts - ts > 12.0]
        for k in stale:
            del active_phones[k]
        ktv_state["connected_phones"] = len(active_phones)
        return jsonify(dict(ktv_state))


@app.route("/api/featured", methods=["GET"])
def api_featured():
    cat = request.args.get("cat", "hot").strip().lower()
    if cat not in CATALOG_QUERIES:
        cat = "hot"
    now = time.time()
    with catalog_lock:
        cached = catalog_cache.get(cat)
        if cached and (now - cached["ts"] < 1800) and cached["results"]:
            return jsonify({"ok": True, "cat": cat, "results": cached["results"], "next_cursor": cached.get("next_cursor", "")})
    try:
        is_music_cat = cat.startswith("music_")
        page = search_youtube_page(CATALOG_QUERIES[cat], auto_karaoke=(not is_music_cat), limit=24)
        with catalog_lock:
            catalog_cache[cat] = {"ts": now, "results": page["results"], "next_cursor": page["next_cursor"]}
        return jsonify({"ok": True, "cat": cat, "results": page["results"], "next_cursor": page["next_cursor"]})
    except Exception as e:
        return jsonify({"ok": False, "cat": cat, "message": str(e), "results": [], "next_cursor": ""}), 500


@app.route("/api/search", methods=["GET"])
def api_search():
    q = request.args.get("q", "").strip()
    auto_k = request.args.get("karaoke", "1") != "0"
    if not q:
        return jsonify({"ok": True, "results": [], "next_cursor": ""})
    try:
        page = search_youtube_page(q, auto_karaoke=auto_k, limit=26)
        return jsonify({"ok": True, "results": page["results"], "next_cursor": page["next_cursor"]})
    except Exception as e:
        return jsonify({"ok": False, "message": f"Lỗi tìm kiếm YouTube: {e}", "results": [], "next_cursor": ""}), 500


@app.route("/api/search_more", methods=["GET"])
def api_search_more():
    cursor_id = request.args.get("cursor", "").strip()
    if not cursor_id:
        return jsonify({"ok": True, "results": [], "next_cursor": ""})
    try:
        page = search_youtube_more(cursor_id, limit=24)
        return jsonify({"ok": True, "results": page["results"], "next_cursor": page["next_cursor"]})
    except Exception as e:
        return jsonify({"ok": False, "message": f"Lỗi tải thêm: {e}", "results": [], "next_cursor": ""}), 500


@app.route("/api/library", methods=["GET"])
def api_library():
    with state_lock:
        return jsonify({
            "ok": True,
            "favorites": list(ktv_library["favorites"]),
            "history": list(ktv_library["history"]),
        })


@app.route("/api/favorites/toggle", methods=["POST"])
def api_favorites_toggle():
    data = request.get_json(force=True) or {}
    sid = str(data.get("id", "")).strip()
    if not sid:
        return jsonify({"ok": False, "message": "Thiếu ID bài hát."}), 400
    with state_lock:
        exists = any(f.get("id") == sid for f in ktv_library["favorites"])
        if exists:
            ktv_library["favorites"] = [f for f in ktv_library["favorites"] if f.get("id") != sid]
            favorited = False
            ktv_state["last_event"] = f"💔 Đã bỏ khỏi Tủ Nhạc: {data.get('title', '')}"
        else:
            meta = _song_meta(data)
            ktv_library["favorites"].insert(0, meta)
            ktv_library["favorites"] = ktv_library["favorites"][:100]
            favorited = True
            ktv_state["last_event"] = f"❤️ Đã lưu vào Tủ Nhạc: {meta['title']}"
        ktv_state["favorites_ids"] = [f.get("id", "") for f in ktv_library["favorites"] if f.get("id")]
        _save_library()
        ktv_state["version"] += 1
        return jsonify({
            "ok": True,
            "favorited": favorited,
            "favorites": list(ktv_library["favorites"]),
            "state": dict(ktv_state),
        })


@app.route("/api/alt_versions", methods=["GET"])
def api_alt_versions():
    raw_title = request.args.get("title", "").strip()
    exclude_id = request.args.get("exclude_id", "").strip()
    if not raw_title:
        return jsonify({"ok": True, "clean_title": "", "results": []})
    clean = clean_song_title(raw_title)
    try:
        items = search_youtube_karaoke(f"{clean} karaoke tone nam tone nữ", auto_karaoke=False, limit=14)
        filtered = [s for s in items if s.get("id") != exclude_id][:12]
        return jsonify({"ok": True, "clean_title": clean, "results": filtered})
    except Exception as e:
        return jsonify({"ok": False, "clean_title": clean, "message": str(e), "results": []}), 500


@app.route("/api/react", methods=["POST"])
def api_react():
    data = request.get_json(force=True) or {}
    rtype = str(data.get("type", "clap")).strip()
    if rtype not in ("clap", "spark", "cheers", "heart", "fire", "firework"):
        rtype = "clap"
    sender = str(data.get("sender", "")).strip()[:24]
    with state_lock:
        ktv_state["reaction_seq"] += 1
        ktv_state["last_reaction"] = {"type": rtype, "sender": sender}
        ktv_state["version"] += 1
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/queue/add", methods=["POST"])
def api_queue_add():
    data = request.get_json(force=True) or {}
    priority = bool(data.get("priority", False))
    requester = str(data.get("requester", "")).strip()[:24]
    song = {
        "uid": f"{int(time.time()*1000)}_{len(ktv_state['queue'])}",
        "id": data.get("id", ""),
        "title": data.get("title", "Bài hát Karaoke"),
        "channel": data.get("channel", "YouTube"),
        "duration": data.get("duration", ""),
        "quality": data.get("quality", ""),
        "thumb": data.get("thumb", ""),
        "requester": requester,
    }
    if not song["id"]:
        return jsonify({"ok": False, "message": "Thiếu ID video YouTube."}), 400

    tag = f" ({requester})" if requester else ""
    with state_lock:
        if ktv_state["now_playing"] is None:
            ktv_state["now_playing"] = song
            ktv_state["paused"] = False
            ktv_state["view_mode"] = "player"
            ktv_state["last_event"] = f"🎤 Đang phát ngay{tag}: {song['title']}"
            _record_history_locked(song)
        elif priority:
            ktv_state["queue"].insert(0, song)
            ktv_state["last_event"] = f"⚡ Ưu tiên kế tiếp{tag}: {song['title']}"
        else:
            ktv_state["queue"].append(song)
            ktv_state["last_event"] = f"➕ Đã chọn{tag}: {song['title']}"
        ktv_state["version"] += 1
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/queue/play_direct", methods=["POST"])
def api_queue_play_direct():
    data = request.get_json(force=True) or {}
    requester = str(data.get("requester", "")).strip()[:24]
    song = {
        "uid": f"{int(time.time()*1000)}_direct",
        "id": data.get("id", ""),
        "title": data.get("title", "Bài hát Karaoke"),
        "channel": data.get("channel", "YouTube"),
        "duration": data.get("duration", ""),
        "quality": data.get("quality", ""),
        "thumb": data.get("thumb", ""),
        "requester": requester,
    }
    if not song["id"]:
        return jsonify({"ok": False, "message": "Thiếu ID video YouTube."}), 400
    with state_lock:
        if not requester and ktv_state["now_playing"]:
            song["requester"] = ktv_state["now_playing"].get("requester", "")
        ktv_state["now_playing"] = song
        ktv_state["paused"] = False
        ktv_state["view_mode"] = "player"
        ktv_state["command_seq"] += 1
        ktv_state["last_command"] = "next"
        ktv_state["last_event"] = f"🔄 Đổi bản hát: {song['title']}"
        _record_history_locked(song)
        ktv_state["version"] += 1
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/queue/prioritize", methods=["POST"])
def api_queue_prioritize():
    uid = (request.get_json(force=True) or {}).get("uid", "")
    with state_lock:
        for i, s in enumerate(ktv_state["queue"]):
            if s["uid"] == uid:
                item = ktv_state["queue"].pop(i)
                ktv_state["queue"].insert(0, item)
                ktv_state["last_event"] = f"⚡ Đưa lên đầu hàng chờ: {item['title']}"
                ktv_state["version"] += 1
                break
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/queue/remove", methods=["POST"])
def api_queue_remove():
    uid = (request.get_json(force=True) or {}).get("uid", "")
    with state_lock:
        ktv_state["queue"] = [s for s in ktv_state["queue"] if s["uid"] != uid]
        ktv_state["version"] += 1
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/queue/play_now", methods=["POST"])
def api_queue_play_now():
    uid = (request.get_json(force=True) or {}).get("uid", "")
    with state_lock:
        for i, s in enumerate(ktv_state["queue"]):
            if s["uid"] == uid:
                item = ktv_state["queue"].pop(i)
                ktv_state["now_playing"] = item
                ktv_state["paused"] = False
                ktv_state["view_mode"] = "player"
                ktv_state["command_seq"] += 1
                ktv_state["last_command"] = "next"
                ktv_state["last_event"] = f"🎤 Chuyển hát ngay: {item['title']}"
                _record_history_locked(item)
                ktv_state["version"] += 1
                break
        return jsonify({"ok": True, "state": dict(ktv_state)})


@app.route("/api/control", methods=["POST"])
def api_control():
    data = request.get_json(force=True) or {}
    action = data.get("action", "")
    # For replace_broken, perform network search outside state_lock if needed
    replacement_song = None
    broken_cur_title = ""
    if action == "replace_broken":
        with state_lock:
            cur = ktv_state["now_playing"]
            if cur:
                broken_ids.add(cur.get("id", ""))
                broken_cur_title = cur.get("title", "")
        if broken_cur_title:
            try:
                clean = clean_song_title(broken_cur_title)
                alts = search_youtube_karaoke(f"{clean} karaoke", auto_karaoke=False, limit=10)
                for a in alts:
                    if a.get("id") and a["id"] not in broken_ids:
                        replacement_song = a
                        break
            except Exception:
                replacement_song = None

    with state_lock:
        if action == "next":
            if ktv_state["queue"]:
                nxt = ktv_state["queue"].pop(0)
                ktv_state["now_playing"] = nxt
                ktv_state["paused"] = False
                ktv_state["view_mode"] = "player"
                ktv_state["last_event"] = f"⏭ Qua bài: {nxt['title']}"
                _record_history_locked(nxt)
            else:
                ktv_state["now_playing"] = None
                ktv_state["view_mode"] = "home"
                ktv_state["last_event"] = "Đã hết danh sách bài hát chờ."
            ktv_state["command_seq"] += 1
            ktv_state["last_command"] = "next"
        elif action == "replace_broken":
            if replacement_song is not None:
                req_name = ktv_state["now_playing"].get("requester", "") if ktv_state["now_playing"] else ""
                new_song = {
                    **replacement_song,
                    "uid": f"{int(time.time()*1000)}_alt",
                    "requester": req_name,
                }
                ktv_state["now_playing"] = new_song
                ktv_state["paused"] = False
                ktv_state["view_mode"] = "player"
                ktv_state["command_seq"] += 1
                ktv_state["last_command"] = "next"
                ktv_state["last_event"] = f"🔄 Video lỗi — tự đổi sang bản khác: {new_song['title']}"
                _record_history_locked(new_song)
            elif ktv_state["queue"]:
                nxt = ktv_state["queue"].pop(0)
                ktv_state["now_playing"] = nxt
                ktv_state["paused"] = False
                ktv_state["view_mode"] = "player"
                ktv_state["command_seq"] += 1
                ktv_state["last_command"] = "next"
                ktv_state["last_event"] = f"⏭ Video lỗi — chuyển bài kế tiếp: {nxt['title']}"
                _record_history_locked(nxt)
            else:
                ktv_state["now_playing"] = None
                ktv_state["view_mode"] = "home"
                ktv_state["command_seq"] += 1
                ktv_state["last_command"] = "next"
                ktv_state["last_event"] = "⚠️ Video bị chặn và chưa có bản thay thế."
        elif action == "seek_forward":
            delta = int(data.get("value", 15))
            ktv_state["seek_delta"] = delta
            ktv_state["command_seq"] += 1
            ktv_state["last_command"] = "seek_forward"
            ktv_state["last_event"] = f"⏩ Tua nhanh +{delta}s qua intro"
        elif action == "replay":
            ktv_state["paused"] = False
            ktv_state["view_mode"] = "player"
            ktv_state["command_seq"] += 1
            ktv_state["last_command"] = "replay"
            ktv_state["last_event"] = "⏮ Hát lại từ đầu"
        elif action == "toggle_pause":
            ktv_state["paused"] = not ktv_state["paused"]
            ktv_state["last_event"] = "⏸ Tạm dừng" if ktv_state["paused"] else "▶ Tiếp tục hát"
        elif action == "volume":
            ktv_state["volume"] = max(0, min(100, int(data.get("value", 85))))
        elif action == "toggle_qr":
            ktv_state["show_qr"] = not ktv_state["show_qr"]
        elif action == "toggle_scoring":
            ktv_state["scoring_enabled"] = not ktv_state["scoring_enabled"]
            ktv_state["last_event"] = "🏆 Đã BẬT chấm điểm KTV" if ktv_state["scoring_enabled"] else "🏆 Đã TẮT chấm điểm KTV"
        elif action == "set_view":
            mode = data.get("value", "home")
            if mode in ("home", "player"):
                if mode == "player" and not ktv_state["now_playing"]:
                    mode = "home"
                ktv_state["view_mode"] = mode
        elif action == "shuffle_queue":
            import random
            if len(ktv_state["queue"]) > 1:
                random.shuffle(ktv_state["queue"])
                ktv_state["last_event"] = "🔀 Đã trộn ngẫu nhiên danh sách chờ"
        elif action == "marquee":
            msg = str(data.get("text", "")).strip()[:120]
            ktv_state["marquee_msg"] = msg
            ktv_state["marquee_seq"] += 1
            if msg:
                ktv_state["last_event"] = f"💬 Lời nhắn lên TV: {msg}"
        elif action == "clear_queue":
            ktv_state["queue"] = []
            ktv_state["last_event"] = "🗑️ Đã xóa danh sách chờ"
        ktv_state["version"] += 1
        return jsonify({"ok": True, "state": dict(ktv_state)})


def open_tv_later():
    time.sleep(1.0)
    webbrowser.open("http://127.0.0.1:8899/tv")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "8899"))
    ip = get_lan_ip()
    is_cloud = bool(os.environ.get("RENDER") or os.environ.get("PORT"))
    print("============================================================")
    print("  CuCuPro KaRa — WEB & SMART TV SERVER")
    print(f"  - Man hinh TV        : http://127.0.0.1:{port}/tv")
    print(f"  - Dien thoai chon bai: http://{ip}:{port}/phone")
    print("  Ho tro nhieu dien thoai (5-20 may) cung quet QR chon bai!")
    print("============================================================")
    if not is_cloud and "--no-browser" not in sys.argv:
        threading.Thread(target=open_tv_later, daemon=True).start()
    try:
        from waitress import serve
        serve(app, host="0.0.0.0", port=port, threads=16, _quiet=True)
    except ImportError:
        app.run(host="0.0.0.0", port=port, debug=False, threaded=True)

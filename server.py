import os
import re
import time
import json
import secrets
import sqlite3
import shutil
import threading
import urllib.request
import urllib.error
from datetime import datetime
try:
    import requests as _requests
    _TG_SESSION = _requests.Session()
except Exception:
    _requests = None
    _TG_SESSION = None
from flask import Flask, request, jsonify, send_from_directory, Response

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(BASE_DIR, "triveni_ppc.db"))
BACKUP_DIR = os.path.join(BASE_DIR, "backups")
ALLOWED_PATHS = {"ppc/state", "ppc_v8/state", "ppc_v7/state", "ppc_v6/state", "allshops/state"}
MAX_BACKUPS = 14
OTP_TTL_SECONDS = 600  # 10 minutes

_last_backup_date = None


def get_conn():
    return sqlite3.connect(DB_PATH, timeout=15)


def init_db():
    os.makedirs(BACKUP_DIR, exist_ok=True)
    with get_conn() as conn:
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS docs (
                path TEXT PRIMARY KEY,
                data TEXT NOT NULL,
                version INTEGER NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS otps (
                login_id TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                expires_at INTEGER NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.commit()


def create_daily_backup():
    global _last_backup_date
    today = datetime.now().strftime("%Y-%m-%d")
    if _last_backup_date == today:
        return
    if not os.path.exists(DB_PATH):
        return
    backup_file = os.path.join(BACKUP_DIR, f"triveni_ppc_{today}.db")
    if os.path.exists(backup_file):
        _last_backup_date = today
        return
    try:
        shutil.copy2(DB_PATH, backup_file)
        _last_backup_date = today
        files = sorted(
            [f for f in os.listdir(BACKUP_DIR) if f.startswith("triveni_ppc_") and f.endswith(".db")]
        )
        while len(files) > MAX_BACKUPS:
            os.remove(os.path.join(BACKUP_DIR, files.pop(0)))
    except Exception:
        pass


def get_doc(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute(
            "SELECT data, version, updated_at FROM docs WHERE path = ?", (path,)
        ).fetchone()
        if row:
            return json.loads(row[0]), row[1], row[2]
    return None, 0, None


def get_version(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        return row[0] if row else 0


def save_doc(path, payload):
    now_str = datetime.now().isoformat(timespec="seconds")
    raw_json = json.dumps(payload, separators=(",", ":"))
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        new_ver = (row[0] + 1) if row else 1
        conn.execute(
            "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
            (path, raw_json, new_ver, now_str),
        )
        conn.commit()
    create_daily_backup()
    return new_ver, now_str


def clean_phone(val):
    return re.sub(r"[^0-9]", "", str(val or ""))


@app.after_request
def add_headers(response):
    if request.path.startswith("/api/"):
        response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return response


@app.route("/")
def index():
    return send_from_directory(BASE_DIR, "index.html")


@app.route("/manifest.json")
def manifest_file():
    return send_from_directory(BASE_DIR, "manifest.json", mimetype="application/manifest+json")


@app.route("/sw.js")
def sw_file():
    resp = send_from_directory(BASE_DIR, "sw.js", mimetype="application/javascript")
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/icon.png")
def icon_file():
    if os.path.exists(os.path.join(BASE_DIR, "icon.png")):
        return send_from_directory(BASE_DIR, "icon.png", mimetype="image/png")
    return "", 404


@app.route("/api/health", methods=["GET"])
def api_health():
    _, current_v, updated_at = get_doc("ppc/state")
    backup_count = len(os.listdir(BACKUP_DIR)) if os.path.exists(BACKUP_DIR) else 0
    return jsonify({
        "status": "ok",
        "version": current_v,
        "updated_at": updated_at,
        "backups": backup_count
    })


@app.route("/api/data", methods=["GET"])
def api_data():
    client_v = request.args.get("v", -1, type=int)
    current_v = get_version("ppc/state")
    if current_v == 0:
        return jsonify({"v": 0, "docs": {}})
    if client_v == current_v:
        return jsonify({"v": current_v})
    data, current_v, _ = get_doc("ppc/state")
    return jsonify({"v": current_v, "docs": {"ppc/state": data}})


@app.route("/api/doc", methods=["PUT"])
def api_doc():
    path = request.args.get("path", "ppc/state").strip()
    if path not in ALLOWED_PATHS:
        return jsonify({"error": "Invalid document path"}), 400
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Invalid JSON payload"}), 400
    new_ver, updated_at = save_doc("ppc/state", payload)
    return jsonify({"v": new_ver, "updated_at": updated_at, "ok": True})


@app.route("/api/otp/request", methods=["POST"])
def api_otp_request():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    name = str(body.get("name", "")).strip().lower()
    mobile = clean_phone(body.get("mobile", ""))

    if not login_id or not name or len(mobile) < 10:
        return jsonify({"error": "Enter User ID, Full Name, and 10-digit Mobile No."}), 400

    data, _, _ = get_doc("ppc/state")
    users = (data or {}).get("users", [])
    user = next((u for u in users if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user:
        return jsonify({"error": "No member found with that User ID."}), 404

    saved_mobile = clean_phone(user.get("mobile", ""))
    if not saved_mobile:
        return jsonify({"error": "No mobile number saved on this account. Ask Admin to add it."}), 400

    if str(user.get("name", "")).strip().lower() != name or saved_mobile[-10:] != mobile[-10:]:
        return jsonify({"error": "Name or Mobile Number does not match our records."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = datetime.now().strftime("%H:%M:%S")

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO otps (login_id, name, mobile, code, expires_at, created_at) VALUES (?, ?, ?, ?, ?, ?)",
            (login_id, user.get("name", ""), saved_mobile[-10:], otp_code, expires_at, now_str),
        )
        conn.commit()

    # Auto-send OTP ONLY to the user's private Telegram chat (never to a group)
    tg_sent = False
    tg_err = ""
    token, _ = _get_telegram_config()
    target_chat = str(user.get("telegramChatId", "")).strip()
    if token and not _is_private_chat_id(target_chat):
        found_cid = _lookup_private_chat_id(token, login_id)
        if found_cid:
            target_chat = found_cid
            user["telegramChatId"] = found_cid
            save_doc("ppc/state", data)
    if token and _is_private_chat_id(target_chat):
        msg = (
            f"Triveni Almirah PPC — Private Password Reset OTP\n\n"
            f"Member: {user.get('name', '')} ({login_id})\n"
            f"OTP: {otp_code}\n"
            f"Valid for 10 minutes. Do not share this code."
        )
        _send_telegram_async(token, target_chat, msg)
        tg_sent = True
    elif not _is_private_chat_id(target_chat):
        tg_err = "Private Telegram chat not linked. Open @TriveniUnit5Bot and tap Start first."

    return jsonify({
        "ok": True,
        "expiresInSec": OTP_TTL_SECONDS,
        "telegramSent": tg_sent,
        "telegramError": tg_err
    })


@app.route("/api/otp/pending", methods=["GET"])
def api_otp_pending():
    now_ts = int(time.time())
    with get_conn() as conn:
        conn.execute("DELETE FROM otps WHERE expires_at <= ?", (now_ts,))
        rows = conn.execute(
            "SELECT login_id, name, mobile, code, expires_at, created_at FROM otps ORDER BY expires_at DESC"
        ).fetchall()
        conn.commit()
    items = [
        {
            "loginId": r[0],
            "name": r[1],
            "mobile": r[2],
            "code": r[3],
            "expiresInSec": max(0, r[4] - now_ts),
            "createdAt": r[5],
        }
        for r in rows
    ]
    return jsonify({"otps": items})


@app.route("/api/otp/verify", methods=["POST"])
def api_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    otp = str(body.get("otp", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()

    if not login_id or len(otp) != 6 or len(new_pin) < 4:
        return jsonify({"error": "Enter User ID, 6-digit OTP, and 4+ char new password."}), 400

    now_ts = int(time.time())
    with get_conn() as conn:
        row = conn.execute(
            "SELECT code, expires_at FROM otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Request a new OTP."}), 400
        if now_ts > row[1]:
            conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Please request a new OTP."}), 400
        if row[0] != otp:
            return jsonify({"error": "Incorrect OTP. Please check Telegram and try again."}), 400
        conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
        conn.commit()

    data, _, _ = get_doc("ppc/state")
    if not data or not isinstance(data.get("users"), list):
        return jsonify({"error": "Database not initialized."}), 500

    updated = False
    for u in data["users"]:
        if str(u.get("loginId", "")).strip().lower() == login_id:
            u["pin"] = new_pin
            updated = True
            break

    if not updated:
        return jsonify({"error": "User not found."}), 404

    audit = data.get("audit", [])
    audit.insert(0, {
        "id": f"otp_{now_ts}",
        "at": datetime.now().strftime("%d/%m/%Y, %H:%M:%S"),
        "by": f"{login_id} (Telegram OTP)",
        "action": "Password Reset (OTP)",
        "shop": "Account",
        "ref": login_id,
        "detail": "Password reset via 6-digit Telegram OTP"
    })
    data["audit"] = audit[:350]
    save_doc("ppc/state", data)
    return jsonify({"ok": True})




def _get_telegram_config():
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    default_chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("telegram"), dict):
        tg = data["telegram"]
        if not token:
            token = str(tg.get("botToken", "")).strip()
        if not default_chat:
            default_chat = str(tg.get("defaultChatId", "")).strip()
    return token, default_chat


def _send_telegram_message(token, chat_id, text, timeout=6):
    url = f"https://api.telegram.org/bot{token}/sendMessage"
    data = {"chat_id": str(chat_id).strip(), "text": text}
    if _TG_SESSION is not None:
        try:
            resp = _TG_SESSION.post(url, json=data, timeout=timeout)
            try:
                body = resp.json()
            except Exception:
                body = {}
            if resp.ok and body.get("ok"):
                return True, None
            return False, body.get("description") or f"HTTP {resp.status_code}"
        except Exception as e:
            return False, str(e)
    payload = json.dumps(data).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            if body.get("ok"):
                return True, None
            return False, body.get("description", "Telegram API error")
    except urllib.error.HTTPError as e:
        try:
            err_body = json.loads(e.read().decode("utf-8"))
            return False, err_body.get("description", f"HTTP {e.code}")
        except Exception:
            return False, f"HTTP {e.code}"
    except Exception as e:
        return False, str(e)


def _is_private_chat_id(chat_id):
    s = str(chat_id or "").strip()
    return bool(re.fullmatch(r"[1-9][0-9]{4,19}", s))


def _lookup_private_chat_id(token, login_id):
    if not token or not login_id:
        return ""
    lid = str(login_id).strip().lower()
    url = f"https://api.telegram.org/bot{token}/getUpdates?limit=50"
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.get(url, timeout=5)
            body = resp.json() if resp.ok else {}
        else:
            with urllib.request.urlopen(url, timeout=5) as resp:
                body = json.loads(resp.read().decode("utf-8"))
        if not body.get("ok"):
            return ""
        for upd in reversed(body.get("result", [])):
            msg = upd.get("message") or {}
            chat = msg.get("chat") or {}
            if chat.get("type") != "private":
                continue
            txt = str(msg.get("text", "")).strip().lower()
            if txt == f"/start {lid}" or txt == lid:
                cid = str(chat.get("id", "")).strip()
                if _is_private_chat_id(cid):
                    return cid
    except Exception:
        pass
    return ""


def _send_telegram_async(token, chat_id, text):
    def _worker():
        _send_telegram_message(token, chat_id, text, timeout=8)
    threading.Thread(target=_worker, daemon=True).start()


@app.route("/api/telegram/send", methods=["POST"])
def api_telegram_send():
    body = request.get_json(silent=True) or {}
    text = str(body.get("text", "")).strip()
    private_only = bool(body.get("privateOnly", False))
    login_id = str(body.get("loginId", "")).strip().lower()
    if not text:
        return jsonify({"error": "Message text is required."}), 400
    token, default_chat = _get_telegram_config()
    if not token:
        return jsonify({"error": "Telegram Bot Token not configured in Admin Control."}), 400
    chat_id = str(body.get("chatId", "")).strip()
    if private_only:
        if not _is_private_chat_id(chat_id) and login_id:
            found_cid = _lookup_private_chat_id(token, login_id)
            if found_cid:
                chat_id = found_cid
                data, _, _ = get_doc("ppc/state")
                if isinstance(data, dict) and isinstance(data.get("users"), list):
                    for u in data["users"]:
                        if str(u.get("loginId", "")).strip().lower() == login_id:
                            u["telegramChatId"] = found_cid
                            save_doc("ppc/state", data)
                            break
        if not _is_private_chat_id(chat_id):
            return jsonify({"error": "Member has not linked their private Telegram chat yet. Ask them to open @TriveniUnit5Bot and tap Start."}), 400
    else:
        chat_id = chat_id or default_chat
        if not chat_id:
            return jsonify({"error": "No Telegram Chat ID provided."}), 400
    _send_telegram_async(token, chat_id, text)
    return jsonify({"ok": True, "queued": True, "chatId": chat_id})


@app.route("/api/telegram/test", methods=["POST"])
def api_telegram_test():
    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    chat_id = str(body.get("chatId", "")).strip()
    if not token or not chat_id:
        cfg_token, cfg_chat = _get_telegram_config()
        token = token or cfg_token
        chat_id = chat_id or cfg_chat
    if not token or not chat_id:
        return jsonify({"error": "Enter both Bot Token and Chat ID to test."}), 400
    ok, err = _send_telegram_message(
        token,
        chat_id,
        "Triveni Almirah PPC — Telegram Bot is connected and working!"
    )
    if not ok:
        return jsonify({"error": err or "Telegram test failed."}), 502
    return jsonify({"ok": True})


@app.route("/api/backup", methods=["GET"])
def api_backup():
    data, current_v, _ = get_doc("ppc/state")
    if data is None:
        return jsonify({"error": "No data yet"}), 404
    today = datetime.now().strftime("%Y-%m-%d")
    return Response(
        json.dumps(data, indent=2),
        mimetype="application/json",
        headers={"Content-Disposition": f"attachment; filename=triveni-ppc-backup-{today}-v{current_v}.json"},
    )


init_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)

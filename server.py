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
from datetime import datetime, timedelta
try:
    import requests as _requests
    _TG_SESSION = _requests.Session()
except Exception:
    _requests = None
    _TG_SESSION = None
from flask import Flask, request, jsonify, send_from_directory, Response, session
from werkzeug.security import generate_password_hash, check_password_hash

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(BASE_DIR, "triveni_ppc.db"))
BACKUP_DIR = os.path.join(BASE_DIR, "backups")
SECRET_FILE = os.path.join(BASE_DIR, ".secret_key")
ALLOWED_PATHS = {"ppc/state", "ppc_v8/state", "ppc_v7/state", "ppc_v6/state", "allshops/state"}
MAX_BACKUPS = 14
OTP_TTL_SECONDS = 600  # 10 minutes

_last_backup_date = None


def _load_secret_key():
    env_key = os.environ.get("SECRET_KEY", "").strip()
    if env_key:
        return env_key
    try:
        if os.path.exists(SECRET_FILE):
            with open(SECRET_FILE, "r", encoding="utf-8") as f:
                k = f.read().strip()
                if k:
                    return k
        k = secrets.token_hex(32)
        with open(SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(k)
        return k
    except Exception:
        return "triveni-ppc-fallback-secret-key-change-me"


app.secret_key = _load_secret_key()
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)

DEFAULT_USERS = [
    {"id": "u_admin", "loginId": "admin",    "name": "System Admin",   "pin": "0000", "role": "admin",      "shop": "all", "shift": "AB", "responsibility": "Full Control, Modify & Delete",   "blocked": False, "pending": False},
    {"id": "u_mgr",   "loginId": "manager",  "name": "Plant Manager",  "pin": "9999", "role": "manager",    "shop": "all", "shift": "AB", "responsibility": "Targets, Members & Verification", "blocked": False, "pending": False},
    {"id": "u_inc",   "loginId": "incharge", "name": "Plant Incharge", "pin": "8888", "role": "incharge",   "shop": "all", "shift": "AB", "responsibility": "Daily Shop Submissions",          "blocked": False, "pending": False},
    {"id": "u_sup1",  "loginId": "sup1",     "name": "Manoj Sharma",   "pin": "1001", "role": "supervisor", "shop": "mc",  "shift": "A",  "responsibility": "Machine Shop Flow View",          "blocked": False, "pending": False},
    {"id": "u_sup2",  "loginId": "sup2",     "name": "Pardeep Verma",  "pin": "1002", "role": "supervisor", "shop": "fab", "shift": "A",  "responsibility": "Fabrication Flow View",           "blocked": False, "pending": False},
    {"id": "u_sup3",  "loginId": "sup3",     "name": "Rahul Singh",    "pin": "1003", "role": "supervisor", "shop": "nc",  "shift": "B",  "responsibility": "Powder Coating Flow View",        "blocked": False, "pending": False},
    {"id": "u_sup4",  "loginId": "sup4",     "name": "Sandeep Kumar",  "pin": "1004", "role": "supervisor", "shop": "fit", "shift": "B",  "responsibility": "Fitting Flow View",               "blocked": False, "pending": False},
]

DEFAULT_ROLES = [
    {"key": "admin",      "name": "Admin",          "level": 1, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "manageMembers": True,  "modifyDelete": True,  "viewReports": True}},
    {"key": "manager",    "name": "Manager",        "level": 2, "system": True, "perms": {"submitReports": False, "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "manageMembers": True,  "modifyDelete": False, "viewReports": True}},
    {"key": "incharge",   "name": "Plant Incharge", "level": 3, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": False, "assignTargets": False, "manageMembers": False, "modifyDelete": False, "viewReports": True}},
    {"key": "supervisor", "name": "Supervisor",     "level": 4, "system": True, "perms": {"submitReports": False, "registerLots": False, "verifyReports": False, "assignTargets": False, "manageMembers": False, "modifyDelete": False, "viewReports": True}},
]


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
        conn.execute("""
            CREATE TABLE IF NOT EXISTS tg_links (
                login_id TEXT PRIMARY KEY,
                chat_id TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS reg_otps (
                login_id TEXT PRIMARY KEY,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                verified INTEGER NOT NULL DEFAULT 0,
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


def get_or_init_state():
    data, ver, upd = get_doc("ppc/state")
    if isinstance(data, dict):
        if not isinstance(data.get("users"), list) or not data["users"]:
            data["users"] = json.loads(json.dumps(DEFAULT_USERS))
        if not isinstance(data.get("roles"), list) or not data["roles"]:
            data["roles"] = json.loads(json.dumps(DEFAULT_ROLES))
        return data, ver, upd
    fresh = {
        "users": json.loads(json.dumps(DEFAULT_USERS)),
        "roles": json.loads(json.dumps(DEFAULT_ROLES)),
        "features": {
            "strictOverProductionBlock": True,
            "enableExtraProductionSection": True,
            "requireVerifiedForDownstream": False,
            "enablePowderColorShades": True,
            "enableBufferOpeningStock": True,
            "strict10CharLotFormat": True,
            "enableCustomShopNotes": True,
        },
        "customFields": [],
        "targets": [],
        "lots": [],
        "submissions": [],
        "extraProductions": [],
        "bufferStock": {},
        "audit": [],
        "notifications": [],
        "loginLogs": [],
        "telegram": {"botToken": "", "defaultChatId": ""},
    }
    for u in fresh["users"]:
        if u.get("pin"):
            u["pinHash"] = generate_password_hash(str(u["pin"]))
            u["pin"] = ""
    ver, upd = save_doc("ppc/state", fresh)
    return fresh, ver, upd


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


def save_tg_link(login_id, chat_id):
    lid = str(login_id or "").strip().lower()
    cid = str(chat_id or "").strip()
    if not lid or not _is_private_chat_id(cid):
        return
    now_str = datetime.now().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO tg_links (login_id, chat_id, updated_at) VALUES (?, ?, ?)",
            (lid, cid, now_str),
        )
        conn.commit()


def get_tg_link(login_id):
    lid = str(login_id or "").strip().lower()
    if not lid:
        return ""
    with get_conn() as conn:
        row = conn.execute("SELECT chat_id FROM tg_links WHERE login_id = ?", (lid,)).fetchone()
        return str(row[0]).strip() if row else ""


def _verify_user_pin(user, pin_plain):
    pin_str = str(pin_plain or "").strip()
    if not pin_str:
        return False
    pin_hash = str(user.get("pinHash", "")).strip()
    if pin_hash:
        try:
            if check_password_hash(pin_hash, pin_str):
                return True
        except Exception:
            pass
    legacy_pin = str(user.get("pin", "")).strip()
    if legacy_pin and legacy_pin == pin_str:
        # Seamless upgrade to hashed password
        user["pinHash"] = generate_password_hash(pin_str)
        user["pin"] = ""
        return True
    return False


def _set_user_pin(user, new_pin_plain):
    user["pinHash"] = generate_password_hash(str(new_pin_plain).strip())
    user["pin"] = ""


def _sanitize_user(u):
    out = dict(u)
    out.pop("pinHash", None)
    out["pin"] = ""
    return out


def _sanitize_state(data):
    if not isinstance(data, dict):
        return data
    out = dict(data)
    if isinstance(out.get("users"), list):
        out["users"] = [_sanitize_user(u) for u in out["users"]]
    if isinstance(out.get("telegram"), dict):
        tg = dict(out["telegram"])
        has_tok = bool(str(tg.get("botToken", "")).strip() or os.environ.get("TELEGRAM_BOT_TOKEN", "").strip())
        tg["configured"] = has_tok
        tg["botToken"] = ""
        out["telegram"] = tg
    return out


def _get_current_user(data):
    uid = session.get("user_id")
    if not uid or not isinstance(data, dict):
        return None
    for u in data.get("users", []):
        if u.get("id") == uid and not u.get("blocked") and not u.get("pending"):
            return u
    return None


def _user_has_perm(data, user, perm_key):
    if not user:
        return False
    if user.get("role") == "admin":
        return True
    roles = data.get("roles") or DEFAULT_ROLES
    role_obj = next((r for r in roles if r.get("key") == user.get("role")), None)
    if not role_obj:
        role_obj = next((r for r in DEFAULT_ROLES if r.get("key") == user.get("role")), None)
    return bool(role_obj and isinstance(role_obj.get("perms"), dict) and role_obj["perms"].get(perm_key))


def _preserve_secrets_on_put(existing, incoming, actor):
    """Preserve password hashes & telegram botToken when frontend sends sanitized/empty values."""
    if not isinstance(existing, dict):
        return incoming
    ex_users = {u.get("id"): u for u in (existing.get("users") or []) if isinstance(u, dict)}
    ex_users_by_lid = {str(u.get("loginId", "")).lower(): u for u in (existing.get("users") or []) if isinstance(u, dict)}

    new_users = []
    for u in (incoming.get("users") or []):
        if not isinstance(u, dict):
            continue
        u_copy = dict(u)
        prev = ex_users.get(u_copy.get("id")) or ex_users_by_lid.get(str(u_copy.get("loginId", "")).lower())
        raw_pin = str(u_copy.get("pin", "")).strip()
        if raw_pin:
            _set_user_pin(u_copy, raw_pin)
        elif prev:
            if prev.get("pinHash"):
                u_copy["pinHash"] = prev["pinHash"]
                u_copy["pin"] = ""
            elif prev.get("pin"):
                _set_user_pin(u_copy, prev["pin"])
        new_users.append(u_copy)
    incoming["users"] = new_users

    # Preserve Telegram botToken if incoming is blank (unless Admin explicitly clears via /api/telegram/config)
    ex_tg = existing.get("telegram") if isinstance(existing.get("telegram"), dict) else {}
    in_tg = incoming.get("telegram") if isinstance(incoming.get("telegram"), dict) else {}
    if actor and actor.get("role") != "admin":
        incoming["telegram"] = ex_tg
    else:
        if not str(in_tg.get("botToken", "")).strip() and ex_tg.get("botToken"):
            in_tg["botToken"] = ex_tg["botToken"]
        in_tg.pop("configured", None)
        incoming["telegram"] = in_tg

    # Non-admins cannot alter role hierarchy
    if actor and actor.get("role") != "admin" and isinstance(existing.get("roles"), list):
        incoming["roles"] = existing["roles"]

    return incoming


def _merge_concurrent_lists(existing, incoming, list_keys):
    """If another device saved while this client was editing, preserve items added by the other device."""
    for key in list_keys:
        ex_list = existing.get(key)
        in_list = incoming.get(key)
        if not isinstance(ex_list, list) or not isinstance(in_list, list):
            continue
        in_ids = {item.get("id") for item in in_list if isinstance(item, dict) and item.get("id")}
        extras = [item for item in ex_list if isinstance(item, dict) and item.get("id") and item.get("id") not in in_ids]
        if extras:
            incoming[key] = extras + in_list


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


@app.route("/api/public/roles", methods=["GET"])
def api_public_roles():
    data, _, _ = get_or_init_state()
    roles = data.get("roles") or DEFAULT_ROLES
    return jsonify({"roles": roles})


@app.route("/api/telegram/check-link", methods=["GET"])
def api_telegram_check_link():
    login_id = re.sub(r"\s+", "", str(request.args.get("loginId", "")).strip().lower())
    if not login_id:
        return jsonify({"linked": False})
    cid = get_tg_link(login_id)
    if not _is_private_chat_id(cid):
        tok, _ = _get_telegram_config()
        if tok:
            cid = _lookup_private_chat_id(tok, login_id)
            if cid:
                save_tg_link(login_id, cid)
    return jsonify({"linked": bool(_is_private_chat_id(cid))})


# ---------------- SERVER-SIDE AUTHENTICATION ----------------

@app.route("/api/auth/me", methods=["GET"])
def api_auth_me():
    data, current_v, _ = get_or_init_state()
    u = _get_current_user(data)
    if not u:
        return jsonify({"authenticated": False, "user": None, "v": current_v})
    return jsonify({"authenticated": True, "user": _sanitize_user(u), "v": current_v})


@app.route("/api/auth/login", methods=["POST"])
def api_auth_login():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    pin = str(body.get("pin", "")).strip()
    device = str(body.get("device", "Web")).strip()[:30]
    if not login_id or not pin:
        return jsonify({"error": "Enter User ID and Password."}), 400

    data, _, _ = get_or_init_state()
    user = next((u for u in data.get("users", []) if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user or not _verify_user_pin(user, pin):
        return jsonify({"error": "Invalid User ID or Password."}), 401
    if user.get("pending"):
        return jsonify({"error": "Account is pending Admin/Manager approval."}), 403
    if user.get("blocked"):
        return jsonify({"error": "Account disabled."}), 403

    now_str = datetime.now().strftime("%d/%m/%Y, %H:%M:%S")
    user["lastLogin"] = now_str
    logs = data.get("loginLogs") if isinstance(data.get("loginLogs"), list) else []
    logs.insert(0, {
        "id": f"lg_{int(time.time()*1000)}",
        "userId": user.get("id"),
        "loginId": user.get("loginId"),
        "name": user.get("name"),
        "role": user.get("role"),
        "at": now_str,
        "date": datetime.now().strftime("%Y-%m-%d"),
        "device": device or "Web",
    })
    data["loginLogs"] = logs[:100]
    new_v, _ = save_doc("ppc/state", data)

    session.permanent = True
    session["user_id"] = user.get("id")
    session["role"] = user.get("role")
    return jsonify({"ok": True, "user": _sanitize_user(user), "v": new_v})


@app.route("/api/auth/logout", methods=["POST"])
def api_auth_logout():
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/auth/reg-otp/send", methods=["POST"])
def api_reg_otp_send():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    if not login_id or len(mobile) < 10:
        return jsonify({"error": "Enter valid User ID and 10-digit Mobile No."}), 400

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    token, _ = _get_telegram_config()
    chat_id = get_tg_link(login_id)
    if token and not _is_private_chat_id(chat_id):
        chat_id = _lookup_private_chat_id(token, login_id)
        if chat_id:
            save_tg_link(login_id, chat_id)

    if token and not _is_private_chat_id(chat_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = datetime.now().strftime("%H:%M:%S")
    mob10 = mobile[-10:]

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO reg_otps (login_id, mobile, code, verified, expires_at, created_at) VALUES (?, ?, ?, 0, ?, ?)",
            (login_id, mob10, otp_code, expires_at, now_str),
        )
        conn.commit()

    if token and _is_private_chat_id(chat_id):
        msg = (
            f"Triveni Almirah PPC — Registration OTP\n\n"
            f"Name: {name or login_id}\n"
            f"User ID: {login_id}\n"
            f"Mobile: +91 {mob10}\n"
            f"OTP: {otp_code}\n\n"
            f"Valid for 10 minutes. Enter this code in the app to verify your mobile number."
        )
        _send_telegram_async(token, chat_id, msg)

    return jsonify({"ok": True, "expiresInSec": OTP_TTL_SECONDS})


@app.route("/api/auth/reg-otp/verify", methods=["POST"])
def api_reg_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    mobile = clean_phone(body.get("mobile", ""))
    otp = str(body.get("otp", "")).strip()
    if not login_id or len(mobile) < 10 or len(otp) != 6:
        return jsonify({"error": "Enter the 6-digit OTP sent to Telegram."}), 400

    now_ts = int(time.time())
    mob10 = mobile[-10:]
    with get_conn() as conn:
        row = conn.execute(
            "SELECT mobile, code, expires_at FROM reg_otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Tap Send OTP first."}), 400
        if now_ts > row[2]:
            conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Tap Resend OTP."}), 400
        if row[0] != mob10:
            return jsonify({"error": "Mobile number changed. Tap Resend OTP."}), 400
        if row[1] != otp:
            return jsonify({"error": "Incorrect OTP. Please check Telegram and try again."}), 400
        conn.execute("UPDATE reg_otps SET verified = 1 WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "verified": True})


@app.route("/api/auth/register", methods=["POST"])
def api_auth_register():
    body = request.get_json(silent=True) or {}
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    pin = str(body.get("pin", "")).strip()
    shop = str(body.get("shop", "all")).strip() or "all"
    role = str(body.get("role", "supervisor")).strip().lower() or "supervisor"
    tg_id = str(body.get("telegramChatId", "")).strip()
    if not _is_private_chat_id(tg_id):
        tg_id = get_tg_link(login_id)
        if not tg_id:
            tok, _ = _get_telegram_config()
            if tok:
                tg_id = _lookup_private_chat_id(tok, login_id)
                if tg_id:
                    save_tg_link(login_id, tg_id)

    if not name or len(mobile) < 10 or not login_id:
        return jsonify({"error": "Enter Full Name, 10-digit Mobile No., and User ID."}), 400
    tok_cfg, _ = _get_telegram_config()
    if tok_cfg and not _is_private_chat_id(tg_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start before registering."}), 400
    if not body.get("joinedGroup"):
        return jsonify({"error": "Please join the Plant Telegram Group first."}), 400
    if tok_cfg:
        now_ts = int(time.time())
        with get_conn() as conn:
            otp_row = conn.execute(
                "SELECT mobile, verified, expires_at FROM reg_otps WHERE login_id = ?", (login_id,)
            ).fetchone()
        if not otp_row or otp_row[1] != 1 or otp_row[0] != mobile[-10:] or now_ts > otp_row[2]:
            return jsonify({"error": "Verify your mobile number with Telegram OTP first."}), 400
    if len(pin) < 4:
        return jsonify({"error": "Password must be at least 4 characters."}), 400
    if role == "admin":
        role = "supervisor"

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    new_user = {
        "id": f"id_{int(time.time()*1000)}_{secrets.token_hex(2)}",
        "loginId": login_id,
        "name": name,
        "mobile": mobile,
        "telegramChatId": tg_id,
        "role": role,
        "shop": shop,
        "shift": "AB",
        "responsibility": f"Self-Registered ({role})",
        "blocked": False,
        "pending": True,
    }
    _set_user_pin(new_user, pin)
    data.setdefault("users", []).append(new_user)

    now_str = datetime.now().strftime("%d/%m/%Y, %H:%M:%S")
    data.setdefault("audit", []).insert(0, {
        "id": f"aud_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{name} ({role})",
        "action": "Self-Registered",
        "shop": "Members",
        "ref": login_id,
        "detail": f"{name} · Mob {mobile} (Pending Approval)",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_{int(time.time()*1000)}",
        "type": "member_reg",
        "title": "Approve Member Registration",
        "detail": f"{name} ({role.upper()}) · ID: {login_id} · Mob: {mobile}",
        "roles": ["admin", "manager"],
        "by": name,
        "byId": new_user["id"],
        "at": datetime.now().strftime("%H:%M"),
        "date": datetime.now().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    data["notifications"] = data["notifications"][:60]
    save_doc("ppc/state", data)
    with get_conn() as conn:
        conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "loginId": login_id})


@app.route("/api/auth/change-password", methods=["POST"])
def api_auth_change_password():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401

    body = request.get_json(silent=True) or {}
    target_id = str(body.get("targetUserId", "")).strip() or actor.get("id")
    old_pin = str(body.get("oldPin", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()
    if len(new_pin) < 4:
        return jsonify({"error": "New password must be at least 4 characters."}), 400

    is_self = (target_id == actor.get("id"))
    if not is_self and actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can reset another member's password."}), 403

    target = next((u for u in data.get("users", []) if u.get("id") == target_id), None)
    if not target:
        return jsonify({"error": "Member not found."}), 404

    if is_self and not _verify_user_pin(target, old_pin):
        return jsonify({"error": "Current password is incorrect."}), 400

    _set_user_pin(target, new_pin)
    data.setdefault("audit", []).insert(0, {
        "id": f"pwd_{int(time.time()*1000)}",
        "at": datetime.now().strftime("%d/%m/%Y, %H:%M:%S"),
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Password Changed" if is_self else "Admin Reset Password",
        "shop": "Account",
        "ref": target.get("name"),
        "detail": "Password updated securely",
    })
    data["audit"] = data["audit"][:350]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


# ---------------- DATA & ATOMIC SUBMISSION ENDPOINTS ----------------

@app.route("/api/data", methods=["GET"])
def api_data():
    client_v = request.args.get("v", -1, type=int)
    data, current_v, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        # Unauthenticated clients only receive non-sensitive role list for registration dropdown
        public_doc = {
            "roles": data.get("roles", DEFAULT_ROLES),
            "users": [],
            "lots": [],
            "targets": [],
            "submissions": [],
            "extraProductions": [],
            "bufferStock": {},
            "notifications": [],
            "loginLogs": [],
            "telegram": {"configured": False, "defaultChatId": ""},
        }
        return jsonify({"v": 0, "authenticated": False, "docs": {"ppc/state": public_doc}})
    if client_v == current_v:
        return jsonify({"v": current_v, "authenticated": True})
    return jsonify({"v": current_v, "authenticated": True, "docs": {"ppc/state": _sanitize_state(data)}})


@app.route("/api/doc", methods=["PUT"])
def api_doc():
    path = request.args.get("path", "ppc/state").strip()
    if path not in ALLOWED_PATHS:
        return jsonify({"error": "Invalid document path"}), 400
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Invalid JSON payload"}), 400

    existing, current_v, _ = get_or_init_state()
    actor = _get_current_user(existing)
    if not actor:
        return jsonify({"error": "Authentication required. Please sign in again."}), 401

    base_v = request.args.get("base_v", type=int)
    force_replace = request.args.get("force", "0") == "1"

    payload = _preserve_secrets_on_put(existing, payload, actor)

    # Conflict-free merge: if another device saved newer records, keep both!
    if base_v is not None and base_v < current_v and not force_replace:
        _merge_concurrent_lists(
            existing,
            payload,
            ["submissions", "extraProductions", "lots", "targets", "notifications", "loginLogs", "audit"],
        )

    new_ver, updated_at = save_doc("ppc/state", payload)
    return jsonify({"v": new_ver, "updated_at": updated_at, "ok": True})


@app.route("/api/submissions", methods=["POST"])
def api_create_submission():
    """Conflict-free atomic endpoint for shop report submissions (also used by offline queue)."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "submitReports"):
        return jsonify({"error": "Your role does not have permission to submit shop reports."}), 403

    body = request.get_json(silent=True) or {}
    sub = body.get("submission")
    if not isinstance(sub, dict) or not sub.get("id") or not sub.get("shop") or not sub.get("model"):
        return jsonify({"error": "Invalid submission payload."}), 400

    subs = data.setdefault("submissions", [])
    # Deduplicate by id (safe for offline queue retries!)
    if not any(s.get("id") == sub.get("id") for s in subs if isinstance(s, dict)):
        sub["submittedBy"] = actor.get("name", sub.get("submittedBy", ""))
        subs.insert(0, sub)

        audit_item = body.get("audit")
        if isinstance(audit_item, dict):
            data.setdefault("audit", []).insert(0, audit_item)
            data["audit"] = data["audit"][:350]

        notif_item = body.get("notification")
        if isinstance(notif_item, dict):
            data.setdefault("notifications", []).insert(0, notif_item)
            data["notifications"] = data["notifications"][:60]

        new_v, _ = save_doc("ppc/state", data)
        return jsonify({"ok": True, "v": new_v, "id": sub["id"]})
    return jsonify({"ok": True, "v": get_version("ppc/state"), "id": sub["id"], "duplicate": True})


@app.route("/api/submissions/<sub_id>/verify", methods=["POST"])
def api_verify_submission(sub_id):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "verifyReports"):
        return jsonify({"error": "Your role does not have permission to verify reports."}), 403

    target = next((s for s in data.get("submissions", []) if s.get("id") == sub_id), None)
    if not target:
        return jsonify({"error": "Submission not found."}), 404
    if target.get("verified"):
        return jsonify({"ok": True, "v": get_version("ppc/state")})

    now_str = datetime.now().strftime("%d/%m/%Y, %H:%M:%S")
    target["verified"] = True
    target["verifiedBy"] = actor.get("name", "")
    target["verifiedAt"] = now_str
    data.setdefault("audit", []).insert(0, {
        "id": f"ver_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Verified",
        "shop": target.get("shopName", target.get("shop", "")),
        "ref": target.get("lotNo") if target.get("lotNo") not in ("", "—", None) else target.get("model", ""),
        "detail": f"B:{target.get('bodyQty',0)}/D:{target.get('doorQty',0)}",
    })
    data["audit"] = data["audit"][:350]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


# ---------------- OTP RESET ENDPOINTS ----------------

@app.route("/api/otp/request", methods=["POST"])
def api_otp_request():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    name = str(body.get("name", "")).strip().lower()
    mobile = clean_phone(body.get("mobile", ""))

    if not login_id or not name or len(mobile) < 10:
        return jsonify({"error": "Enter User ID, Full Name, and 10-digit Mobile No."}), 400

    data, _, _ = get_or_init_state()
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
    if not _is_private_chat_id(target_chat):
        found_cid = get_tg_link(login_id) or (_lookup_private_chat_id(token, login_id) if token else "")
        if found_cid:
            target_chat = found_cid
            user["telegramChatId"] = found_cid
            save_tg_link(login_id, found_cid)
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
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "manageMembers"):
        return jsonify({"error": "Permission denied."}), 403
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

    data, _, _ = get_or_init_state()
    updated = False
    for u in data["users"]:
        if str(u.get("loginId", "")).strip().lower() == login_id:
            _set_user_pin(u, new_pin)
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


# ---------------- TELEGRAM BOT & WEBHOOK ----------------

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


@app.route("/api/telegram/webhook", methods=["POST"])
def api_telegram_webhook():
    """Instant Telegram Webhook: links a member's private chat_id as soon as they tap Start."""
    upd = request.get_json(silent=True) or {}
    msg = upd.get("message") or {}
    chat = msg.get("chat") or {}
    if chat.get("type") != "private":
        return jsonify({"ok": True})
    cid = str(chat.get("id", "")).strip()
    txt = str(msg.get("text", "")).strip()
    if not _is_private_chat_id(cid) or not txt:
        return jsonify({"ok": True})

    token, _ = _get_telegram_config()
    low = txt.lower().strip()
    lid = ""
    if low.startswith("/start "):
        lid = low.split(" ", 1)[1].strip()
    elif not low.startswith("/"):
        lid = low

    if lid:
        save_tg_link(lid, cid)
        data, _, _ = get_or_init_state()
        matched_user = None
        for u in data.get("users", []):
            if str(u.get("loginId", "")).strip().lower() == lid:
                u["telegramChatId"] = cid
                matched_user = u
                save_doc("ppc/state", data)
                break
        if token:
            if matched_user:
                _send_telegram_async(
                    token,
                    cid,
                    f"✅ Linked! Hello {matched_user.get('name', lid)}, you will receive approvals & OTPs here.",
                )
            else:
                _send_telegram_async(
                    token,
                    cid,
                    f"✅ Chat linked for User ID '{lid}'. Now submit your registration in the app to receive your approval message here.",
                )
        return jsonify({"ok": True, "linked": lid})

    if token and low == "/start":
        _send_telegram_async(
            token,
            cid,
            "Welcome to Triveni Almirah PPC Bot! Reply with your exact App User ID (e.g. rahul01) to link your private chat for approvals & OTPs.",
        )
    return jsonify({"ok": True})


@app.route("/api/telegram/set-webhook", methods=["POST"])
def api_telegram_set_webhook():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can configure Telegram Webhook."}), 403
    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    if not token:
        token, _ = _get_telegram_config()
    if not token:
        return jsonify({"error": "Save Bot Token first."}), 400
    host = request.host_url.rstrip("/")
    if host.startswith("http://"):
        host = "https://" + host[len("http://"):]
    webhook_url = f"{host}/api/telegram/webhook"
    url = f"https://api.telegram.org/bot{token}/setWebhook"
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.post(url, json={"url": webhook_url}, timeout=8)
            res = resp.json() if resp.ok else {"ok": False, "description": f"HTTP {resp.status_code}"}
        else:
            req = urllib.request.Request(
                url,
                data=json.dumps({"url": webhook_url}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=8) as r:
                res = json.loads(r.read().decode("utf-8"))
        if res.get("ok"):
            return jsonify({"ok": True, "webhookUrl": webhook_url})
        return jsonify({"error": res.get("description", "Failed to set webhook.")}), 502
    except Exception as e:
        return jsonify({"error": str(e)}), 502


@app.route("/api/telegram/send", methods=["POST"])
def api_telegram_send():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "manageMembers"):
        return jsonify({"error": "Permission denied."}), 403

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
            found_cid = get_tg_link(login_id) or _lookup_private_chat_id(token, login_id)
            if found_cid:
                chat_id = found_cid
                save_tg_link(login_id, found_cid)
                for u in data.get("users", []):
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
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can test Telegram Bot."}), 403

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
    data, current_v, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can download full database backup."}), 403
    today = datetime.now().strftime("%Y-%m-%d")
    return Response(
        json.dumps(_sanitize_state(data), indent=2),
        mimetype="application/json",
        headers={"Content-Disposition": f"attachment; filename=triveni-ppc-backup-{today}-v{current_v}.json"},
    )


init_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)

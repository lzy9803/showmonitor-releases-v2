#!/usr/bin/env python3
"""
Show Monitor - live online/offline monitoring for show-network devices.

Runs on the show laptop, checks every device by ping or TCP port, and serves a
dashboard in the browser (also viewable from phones on the same network).

Pure Python standard library - no pip installs needed. Python 3.8+.

    python show_monitor.py                  # start, open browser
    python show_monitor.py --port 9000      # different port
    python show_monitor.py --local-only     # only this laptop can open the dashboard
    python show_monitor.py --allow-remote-edit   # let phones/other PCs edit devices too
"""

import argparse
import base64
import csv
import ctypes
import hashlib
import hmac
import io
import ipaddress
import json
import math
import os
import platform
import re
import shutil
import signal
import socket
import struct
import subprocess
import sys
import threading
import time
import uuid
import webbrowser
import ssl
import urllib.error
import urllib.request
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
from html import escape as html_escape
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qsl

APP_NAME = "Show Monitor"
APP_VERSION = "2.1.3"

IS_WINDOWS = platform.system() == "Windows"
IS_MAC = platform.system() == "Darwin"
# True for the old one-file .exe (PyInstaller with the program inside). The company .exe (tools/exe/launcher.py) only runs
# show_monitor.py next to it (SHOWMON_LAUNCHER): that's a normal script that keeps updating itself.
FROZEN = getattr(sys, "frozen", False) and not os.environ.get("SHOWMON_LAUNCHER")

# Where user data lives (next to the script / exe) and where bundled files live
BASE_DIR = os.path.dirname(sys.executable if FROZEN else os.path.abspath(__file__))
RES_DIR = getattr(sys, "_MEIPASS", BASE_DIR)
CONFIG_PATH = os.path.join(BASE_DIR, "devices.json")
LOG_DIR = os.path.join(BASE_DIR, "logs")
DASHBOARD_FILE = "dashboard.html"  # optional override; the dashboard is built into this file

# The dashboard page, built in (gzip + base64) so the program works as a single file.
DASHBOARD_B64 = (
    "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"
    "42U3xUubnGDThHTWjUZcqbIKY8ZpamrPVA9vEOJIYCw87DVUK0MNVY4/4AupN6DJlxqZEJ6cvX7qI30zWtYfVgKV/kshZ2V+rnPR"
    "MfUl2xSzCcABUPRewyhBaAASNhHa0B0hwLWsKpj/8173EkJ+1uFMZraUBMrbeYigFLwFGfQb0hGZZMq2479QwrtiseKLJZMd3Mz8"
    "kckVXn5SzWcZ62ax4Te+eANxVhk3/mXtesZNeZCGtWvfKsPG4JJU8PGKaWU1Or9lPg2tcO2RrfHRzWsMaFkM93fWHTSzIsHYLqe9"
    "2VbYDAbVRNJ2q8dEPlU5Yw35r4CtxDtDxpvHdqSu4KhH9aasGXUFvxmeJOOndZtJUkPX00lJfLy84PUuumMkND1pVOSc9a6lN/DJ"
    "j+kKSVuvYMO7aUAATUFH05yAymCAmTKhj0Fl1faT+EMcvUG0y8sBIXCbuCPEDnAtsf94JVmElsVvcfMhg8dUMiBKvMCJ6EJ4kQES"
    "LsgvTXc3MhhdYLvsHVYwEvwJP99J9vCUOy1c9M4m8YCYLlzlA9HgqCGpB2/iRjbY+rwcTHx8dgz6AtnmuWRI+dAbLsKouM/DoHfz"
    "KWMD7c3q2sNH64+/ePJle/P51lK3dyqqmxI0ue7P4Kwcn4n6QmQ4554ArkmJcntNgsqf4giI50N79aHEC63Y26ZC7G0FhMPS+1Ey"
    "D+SnaB4xs3T64dHLYCByekRVDKXQ7nY9mcEwpsKuq+PWayBxLiIxUwyupSdzCJbFJH4BxRP6r6p4v+FbkmSoRcUHTw+Nnd1eMp2R"
    "fYgDQfDai3RqD/XnxpxJcGQ6OADPemAWKGOhqiBtRIxcMkJkRxNx2cPfFCQgae1f47S+iGlAELXsz3/37/l0GabPk9HUPTrrSwIi"
    "2kRJCvlIsL8SkIT7WMMrkWGnUq2lmUqkDQEF05KK+qSA7g2SeQMB2lAlseffhdQ6seS5dsRKA5XWfaKrPFoNSuvYZpogBXNBsk8k"
    "+Qp9drhkHJTFHG1Y/bfUajrrupXZPBtSh2b28b7Z1RrkkLnLQpr0mwNTY6q4VhzmyOS7jRmZdTTUJCy4wkDixcjMiE78lvdy9HhF"
    "Ph4zmHJimRjxF085mLu7GFTwHF8m54gjOz29FsBoPWb6hyHwuR+1o0DvMt7Kza+JPVR9PIJTEa4i/hPVZekgjnykxZwyGxKzatbI"
    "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"
    "AXuHi+kV3gKx0JRi3OFsQcSX6eiyo6jW7f03ihGhmkC92xQC203tpLaRb/vd72RatT5/F2TKyG+rDARmotWHpnny6vjNa+/dTyEU"
    "AhRN1JB1t32Ng0bdkPh0x0ja6RoiX7SdYXR/7/Xu3k7taVCCEJhaO+Bu+sNTuWZa9HxA9CEsjf0bnTwdyQ768adQVMALtVilhtjN"
    "4+OdvePd/b1aWLTbUjiK1KuL7qkhADemMcZWcry/H73ef7udq4OfJKZv/LPFkbjvlj0HYXMCwnKg9q/2j0nwl+mVG5eWev726A+q"
    "yL3RcIZxzX8j1i4qWLotMjqJN1tvt3f3Eeh4P3qzc7xzeJRpJZ1gd+fbk2hr2N75ZndrJ9o5PNw/zPVRfZTec/20P96DcOpqh/tv"
    "j3f3XkZbrzb3Xu74M+/4Cek7NSRy1e4dHW8+f70js3T0ev9dZouJgrGdfhzLtYoP91+84I5k/IXNrd/L5+ZRpobhSLeft1GF+S3e"
    "o97sQ+yoNUJuVqdDvaPkK/kz95HbSAeH+y8PN99ER8f7Bwc7226b6GfWegnjPEeUKSxDwooebR3u7Pj7Zp6dkwBFDLhkui6oSDaJ"
    "V0/OzIs6VUaWKkyYUPaMvdh9ubf5Wvq09Wpn6/fRi83d1+gk2Z26tyz+eqTciK6E4R5TonKw+fbI2yNaCnDOSc8rdHSweZhdU8m0"
    "5ZV5s7m7hwO2ubeVLYk5GSLsS2bxCwcqF6LbFEKmGkKz7N/q5Kf3nqk2nWBs473t53/g+Pd2jt/tH/4+ws2Y2/7cpCxzdLz7+nW0"
    "v2cLZ7pNbx5v15O5e6/Nf+2qQGO7x0c7r1/YzZ8f+oT8oT+Xx5uHPJ6At+ZJ+SAoa0As9TmmRGh67d3m4RuefLARBMG8RdD0yRbq"
    "TtlDoCliZEVIuyM7Cd/UUlZHLmqFO8JePU6EoUiBa+YZBd+fvKsE965Gdqpta4Q3jONKMkqauAIC2xTVj97BxKLAUIMY8FuRRCYF"
    "zgne0RdNTdfqXDUTCC/Eo6s+smX6JpWiJa9r9pE0numdDIeSZr+zJV4qTl8iYt9ETOnqvxJL3PrV1to6GSbXXfF5lHSepgmBXeMN"
    "pAKxKyCLJOwKBkhvyli05+jsDYbm9dU8oeKHYOiGOQYG4ScnPv3R1kJP09r+hsAffIw/j6ikDSrmE7wTxNVTlWshCILqGZ9OSR/q"
    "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"
    "GdI4CgA="
)

# Where new versions come from: GitHub "owner/repo" and / or web addresses (a folder holding latest.json + show_monitor.py),
# comma-separated, tried in order. Filled in by make_release.py from release.json. Empty (the working copy) = never updates itself.
UPDATE_REPO = "lzy9803/showmonitor-releases-v2"
UPDATE_API = os.environ.get("SHOWMON_UPDATE_API", "https://api.github.com")
BACKUP_DIR = os.path.join(BASE_DIR, "backup")
PORT_BUSY_EXIT = 3        # exit code for "port already in use" (an update is not rolled back for that)
UPDATE_STATUS = {"at": None, "text": ""}
# The Show Monitor Agents, signed, built in by make_release.py so agents can update themselves from here.
AGENT_BUNDLE = (
    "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"
    "ncvla7VVkCbzp9kcUDeH//q/TmiLkPCXAAA="
)
SIGNING_KEY_PATH = os.path.join(os.path.expanduser("~"), ".showmonitor", "agent_signing_key.json")

HISTORY_LEN = 60          # checks kept per device for the sparkline / loss %
MAX_SCAN_HOSTS = 1024     # biggest range the network scan accepts (a /22)
MAX_BULK = 500            # most devices accepted in one "Add multiple"
MAX_EVENTS = 2000         # events kept in memory
DEFAULT_SETTINGS = {
    "interval": 2.0,       # seconds between check rounds
    "timeout_ms": 1000,    # per-check timeout
    "fail_threshold": 3,   # consecutive failures before a device is marked OFFLINE
    "warn_latency_ms": 50, # latency above this shows as "slow"
    "watch_new": True,     # auto-detect: scan + identify the network in the background
    "watch_minutes": 5,    # how often
    "problems_first": False,  # keep your order (False) or float problems to the top (True)
    "hot_c": 85,           # PC stats: warn when a CPU / GPU is this hot (deg C)
    "busy_pct": 95,        # PC stats: warn when the CPU stays this busy for 30 s
}
POWER_METHODS = ("none", "pjlink", "wol", "command", "http")
POWER_GRACE = {"pjlink": 90, "wol": 240, "command": 90, "http": 90, "none": 60}  # seconds to start up
POWER_OFF_GRACE = float(os.environ.get("SHOWMON_POWER_OFF_GRACE") or 90)  # s after our own switch off: a projector
                                                                           # still saying "On" isn't "switched on elsewhere"
GROUP_COLORS = ["#4C8DFF", "#A78BFA", "#2DD4BF", "#FB923C", "#FACC15", "#38BDF8",
                "#A3E635", "#818CF8", "#22D3EE", "#FDBA74", "#94A3B8"]
CHECK_TYPES = ("ping", "tcp", "pjlink", "command", "http")
SIGNAL_CHECKS = ("pjlink", "command", "http")
SIGNAL_MIN_GAP = 1.5       # min seconds between sessions to the same device (protects control ports at fast intervals)
SIGNAL_THRESHOLD = 2       # consecutive "no signal" reads before alarming (input switching blips)


# --------------------------------------------------------------------------- #
#  Checks
# --------------------------------------------------------------------------- #

_TIME_RE = re.compile(r"([=<])\s*([\d.,]+)\s*ms", re.IGNORECASE)


_TTL_RE = re.compile(r"ttl[=:]\s*(\d+)", re.IGNORECASE)


def ping_once(host, timeout_ms, want_ttl=False):
    """Ping a host once. Returns latency in ms, or None if no reply.
    With want_ttl=True returns (latency, ttl) - TTL hints at the OS (128 Windows, 64 phones/Mac/Linux)."""
    if IS_WINDOWS:
        cmd = ["ping", "-n", "1", "-w", str(int(timeout_ms)), host]
    elif IS_MAC:
        cmd = ["ping", "-c", "1", "-W", str(int(timeout_ms)), host]
    else:
        cmd = ["ping", "-c", "1", "-W", str(max(1, int(round(timeout_ms / 1000.0)))), host]

    kwargs = {}
    if IS_WINDOWS:
        kwargs["creationflags"] = 0x08000000  # CREATE_NO_WINDOW - no console flashing

    started = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=timeout_ms / 1000.0 + 3,
            **kwargs
        )
    except (subprocess.TimeoutExpired, OSError):
        return (None, None) if want_ttl else None
    elapsed = (time.perf_counter() - started) * 1000.0
    out = proc.stdout or ""

    # Windows returns exit code 0 even for "Destination host unreachable",
    # so the reliable success marker is "TTL=" (present in every language).
    if IS_WINDOWS:
        ok = "TTL=" in out.upper()
    else:
        ok = proc.returncode == 0
    if not ok:
        return (None, None) if want_ttl else None

    value = elapsed
    match = _TIME_RE.search(out)  # "time=12ms", "time<1ms", "时间<1ms", "time=0.42 ms"
    if match:
        try:
            value = float(match.group(2).replace(",", "."))
            if match.group(1) == "<":
                value = min(value, 1.0) * 0.5
        except ValueError:
            value = elapsed
    if want_ttl:
        ttl_m = _TTL_RE.search(out)
        return value, (int(ttl_m.group(1)) if ttl_m else None)
    return value


class _TcpInfoV0(ctypes.Structure):          # Windows TCP_INFO_v0 (mstcpip.h), for SIO_TCP_INFO
    _fields_ = [("State", ctypes.c_int), ("Mss", ctypes.c_ulong), ("ConnectionTimeMs", ctypes.c_ulonglong),
                ("TimestampsEnabled", ctypes.c_ubyte), ("RttUs", ctypes.c_ulong), ("MinRttUs", ctypes.c_ulong),
                ("BytesInFlight", ctypes.c_ulong), ("Cwnd", ctypes.c_ulong), ("SndWnd", ctypes.c_ulong), ("RcvWnd", ctypes.c_ulong),
                ("RcvBuf", ctypes.c_ulong), ("BytesOut", ctypes.c_ulonglong), ("BytesIn", ctypes.c_ulonglong),
                ("BytesReordered", ctypes.c_ulong), ("BytesRetrans", ctypes.c_ulong), ("FastRetrans", ctypes.c_ulong),
                ("DupAcksIn", ctypes.c_ulong), ("TimeoutEpisodes", ctypes.c_ulong), ("SynRetrans", ctypes.c_ubyte)]


_WS2 = []


def kernel_rtt_ms(sock):
    """The connection's round trip as the operating system measured it (SYN -> SYN-ACK), in ms, or None.
    A Python timer around connect() also counts the wait for this program's next turn: on the busy Osaka Pi (camera
    pictures, audio meters) that added 12-20 ms to every projector that really answered in < 1 ms (16 Oct 2026)."""
    try:
        if IS_WINDOWS:
            if not _WS2:
                ws2 = ctypes.WinDLL("ws2_32")
                ws2.WSAIoctl.argtypes = [ctypes.c_size_t, ctypes.c_ulong, ctypes.c_void_p, ctypes.c_ulong, ctypes.c_void_p,
                                         ctypes.c_ulong, ctypes.POINTER(ctypes.c_ulong), ctypes.c_void_p, ctypes.c_void_p]
                _WS2.append(ws2)
            version, info, got = ctypes.c_ulong(0), _TcpInfoV0(), ctypes.c_ulong(0)
            if _WS2[0].WSAIoctl(sock.fileno(), 0xD8000027, ctypes.byref(version), ctypes.sizeof(version),     # SIO_TCP_INFO
                                ctypes.byref(info), ctypes.sizeof(info), ctypes.byref(got), None, None) == 0:
                return info.RttUs / 1000.0
        elif hasattr(socket, "TCP_INFO"):     # Linux: struct tcp_info, tcpi_rtt (microseconds) at byte 68
            raw = sock.getsockopt(socket.IPPROTO_TCP, socket.TCP_INFO, 104)
            if len(raw) >= 72:
                return struct.unpack_from("I", raw, 68)[0] / 1000.0
    except (OSError, ValueError, AttributeError, struct.error):
        pass
    return None


def connect_ms(sock, elapsed_ms):
    """Connect time to report: the system's own round trip when it has one (never more than the timer saw), else the timer."""
    rtt = kernel_rtt_ms(sock)
    return elapsed_ms if rtt is None else min(rtt, elapsed_ms)


def tcp_once(host, port, timeout_ms):
    """Open a TCP connection. Returns connect time in ms, or None on failure."""
    started = time.perf_counter()
    try:
        with socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0) as sock:
            return connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    except (OSError, ValueError):
        return None


# --------------------------------------------------------------------------- #
#  Signal checks: PJLink (projectors/displays), control commands, web APIs
# --------------------------------------------------------------------------- #

PJLINK_PORT = 4352
PJLINK_INPUT_TYPES = {"1": "RGB", "2": "Video", "3": "Digital", "4": "Storage", "5": "Network", "6": "Internal"}
PJLINK_POWER = {"0": "Standby", "1": "On", "2": "Cooling down", "3": "Warming up"}
PJLINK_ERRORS = ["Fan", "Lamp", "Temperature", "Cover open", "Filter", "Other"]


class PJLinkAuthError(Exception):
    pass


class _LineSock(object):
    """Read CR- or LF-terminated lines from a socket."""

    def __init__(self, sock):
        self.sock, self.buf = sock, b""

    def readline(self):
        while True:
            cut = [i for i in (self.buf.find(b"\r"), self.buf.find(b"\n")) if i >= 0]
            if cut:
                idx = min(cut)
                line, self.buf = self.buf[:idx], self.buf[idx + 1:]
                line = line.decode("utf-8", "replace").strip()
                if line:
                    return line
                continue
            chunk = self.sock.recv(1024)
            if not chunk:
                line, self.buf = self.buf.decode("utf-8", "replace").strip(), b""
                if line:
                    return line
                raise ConnectionError("connection closed")
            self.buf += chunk
            if len(self.buf) > 8192:
                raise ConnectionError("reply too long")


def pjlink_check(host, port, password, timeout_ms, cache):
    """One PJLink session (class 1 + 2). Reachable -> latency; signal from IRES (class 2)."""
    timeout = timeout_ms / 1000.0
    started = time.perf_counter()
    try:
        sock = socket.create_connection((host, int(port or PJLINK_PORT)), timeout=timeout)
    except (OSError, ValueError):
        return {"latency": None}
    latency = connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    raw, info = [], {}
    sock.settimeout(max(timeout, 2.5))  # projectors can be slow to answer
    ls = _LineSock(sock)
    state = {"prefix": ""}

    def ask(cmd):
        sock.sendall((state["prefix"] + cmd + "\r").encode("ascii", "replace"))
        state["prefix"] = ""
        reply = ls.readline()
        raw.append("%s  ->  %s" % (cmd, reply))
        if reply.upper().startswith("PJLINK ERRA"):
            raise PJLinkAuthError()
        if "=" in reply:
            value = reply.split("=", 1)[1].strip()
            return None if value.upper().startswith("ERR") else value
        return None

    try:
        greet = ls.readline()
        raw.append("greeting  ->  " + greet)
        parts = greet.split()
        if not parts or parts[0].upper() != "PJLINK":
            return {"latency": latency, "signal_ok": None, "signal_text": "Not PJLink",
                    "info": {"error": "This port answered, but it isn't PJLink."}, "raw": raw}
        if parts[1:2] == ["ERRA"]:
            raise PJLinkAuthError()
        if parts[1:2] == ["1"]:
            if not password:
                return {"latency": latency, "signal_ok": None, "signal_text": "Password needed",
                        "info": {"error": "PJLink password needed - add it in the device settings."}, "raw": raw}
            state["prefix"] = hashlib.md5(((parts[2] if len(parts) > 2 else "") + password).encode("utf-8")).hexdigest()
        if "class" not in cache:
            cache["class"] = ask("%1CLSS ?") or "1"
            cache["name"] = ask("%1NAME ?") or ""
            cache["maker"] = ask("%1INF1 ?") or ""
            cache["model"] = ask("%1INF2 ?") or ""
        cls2 = cache["class"].strip().startswith("2")
        info.update({"class": cache["class"], "maker": cache.get("maker", ""), "model": cache.get("model", ""),
                     "pj_name": cache.get("name", "")})
        power = ask("%1POWR ?")
        info["power"] = PJLINK_POWER.get(power or "", "Unknown")
        resolution = None
        if power == "1":
            code = ask("%2INPT ?" if cls2 else "%1INPT ?")
            if code:
                info["input"] = code
                info["input_type"] = PJLINK_INPUT_TYPES.get(code[:1], "Input")
                names = cache.setdefault("input_names", {})
                if cls2 and code not in names:
                    names[code] = ask("%2INNM ?" + code) or ""
                info["input_name"] = names.get(code, "")
                info["input_label"] = info["input_name"] or "%s %s" % (info["input_type"], code[1:])
            if cls2:
                resolution = ask("%2IRES ?")
                info["resolution"] = resolution or ""
            mute = ask("%1AVMT ?") or ""
            info["video_muted"] = mute in ("11", "31")
            info["audio_muted"] = mute in ("21", "31")
        errs = ask("%1ERST ?") or ""
        info["errors"] = []
        for i, ch in enumerate(errs[:6]):
            if ch in "12":
                info["errors"].append("%s %s" % (PJLINK_ERRORS[i], "warning" if ch == "1" else "error"))
        if time.time() - cache.get("lamp_at", 0) > 60:
            lamp = ask("%1LAMP ?") or ""
            cache["lamp_at"] = time.time()
            try:
                cache["lamp_hours"] = int(lamp.split()[0])
            except (ValueError, IndexError):
                cache["lamp_hours"] = None
        info["lamp_hours"] = cache.get("lamp_hours")
        if time.time() - cache.get("inputs_at", 0) > 600:
            listing = ask("%2INST ?" if cls2 else "%1INST ?") or ""
            cache["inputs"] = [c for c in listing.upper().split() if re.fullmatch(r"[1-9][1-9A-Z]", c)][:24]
            cache["inputs_at"] = time.time()
            if cls2:
                names = cache.setdefault("input_names", {})
                for c in cache["inputs"]:
                    if c not in names:
                        names[c] = ask("%2INNM ?" + c) or ""
        names = cache.get("input_names", {})
        info["inputs"] = [{"code": c, "label": names.get(c) or "%s %s" % (PJLINK_INPUT_TYPES.get(c[:1], "Input"), c[1:])}
                          for c in cache.get("inputs", [])]
        if power != "1":
            sig_ok, sig_text = None, info["power"]
        elif cls2 and resolution is not None:
            if resolution == "-":
                sig_ok, sig_text = False, "No signal"
            elif resolution == "*":
                sig_ok, sig_text = True, "Signal (unknown format)"
            else:
                sig_ok, sig_text = True, resolution
        elif cls2:
            sig_ok, sig_text = None, "Signal unknown"
        else:
            sig_ok, sig_text = None, "Input only (PJLink class 1 can't report signal)"
        return {"latency": latency, "signal_ok": sig_ok, "signal_text": sig_text, "info": info, "raw": raw}
    except PJLinkAuthError:
        cache.pop("class", None)
        return {"latency": latency, "signal_ok": None, "signal_text": "Wrong password",
                "info": {"error": "PJLink password was rejected."}, "raw": raw}
    except (OSError, ConnectionError, ValueError, IndexError):
        return {"latency": latency, "signal_ok": None, "signal_text": "No PJLink reply",
                "info": {"error": "Connected, but the projector didn't answer PJLink commands."}, "raw": raw}
    finally:
        try:
            sock.close()
        except OSError:
            pass


_ESC_RE = re.compile(r"\\(x[0-9a-fA-F]{2}|r|n|t|\\)")


def decode_escapes(text):
    """'GET STATUS\\r\\n' style escapes -> real characters (\\r \\n \\t \\xHH \\\\)."""
    def sub(m):
        t = m.group(1)
        return {"r": "\r", "n": "\n", "t": "\t", "\\": "\\"}.get(t) or chr(int(t[1:], 16))
    return _ESC_RE.sub(sub, text or "")


def match_reply(expect, text):
    """(ok, shown_text). 'expect' is plain text or a regular expression; a (group) is shown."""
    if not expect:
        lines = text.strip().splitlines()
        return True, (lines[0][:120] if lines else "")
    try:
        m = re.search(expect, text, re.I | re.M)
    except re.error:
        found = expect.lower() in text.lower()
        return found, (expect if found else "")
    if not m:
        return False, ""
    shown = m.group(1) if m.groups() and m.group(1) is not None else m.group(0)
    return True, shown.strip()[:120]


def command_check(host, port, command, expect, timeout_ms):
    """Send a control command over TCP and check the reply."""
    started = time.perf_counter()
    try:
        sock = socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError, TypeError):
        return {"latency": None}
    latency = connect_ms(sock, (time.perf_counter() - started) * 1000.0)
    data = b""
    try:
        payload = decode_escapes(command)
        if payload:
            sock.sendall(payload.encode("latin-1", "replace"))
        sock.settimeout(0.25)
        deadline = time.time() + max(1.5, timeout_ms / 1000.0)
        while time.time() < deadline and len(data) < 65536:
            try:
                chunk = sock.recv(4096)
            except socket.timeout:
                if data and not expect:
                    break
                continue
            if not chunk:
                break
            data += chunk
            if expect and match_reply(expect, data.decode("utf-8", "replace"))[0]:
                break
    except OSError:
        pass
    finally:
        try:
            sock.close()
        except OSError:
            pass
    text = data.decode("utf-8", "replace")
    ok, shown = match_reply(expect, text)
    if not ok:
        shown = "Reply didn't match" if data else "No reply"
    return {"latency": latency, "signal_ok": ok, "signal_text": shown,
            "info": {"reply": text.strip()[:300]}, "raw": [text[:2000] or "(no reply)"]}


_HTTP_OPENER = urllib.request.build_opener(
    urllib.request.ProxyHandler({}),                       # show networks: never use a proxy
    urllib.request.HTTPSHandler(context=ssl._create_unverified_context()))  # device certs are self-signed


def http_check(host, port, path, expect, timeout_ms):
    """Fetch a URL from the device's web API and check the reply."""
    path = (path or "/").strip()
    if path.lower().startswith(("http://", "https://")):
        url = path
    else:
        url = "http://%s%s%s" % (host, (":%d" % int(port)) if port else "", path if path.startswith("/") else "/" + path)
    started = time.perf_counter()
    try:
        resp = _HTTP_OPENER.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}),
                                 timeout=max(1.5, timeout_ms / 1000.0))
        code, body = resp.getcode(), resp.read(262144)
    except urllib.error.HTTPError as exc:
        code = exc.code
        try:
            body = exc.read(65536)
        except Exception:
            body = b""
    except (urllib.error.URLError, OSError, ValueError):
        return {"latency": None}
    latency = (time.perf_counter() - started) * 1000.0
    text = body.decode("utf-8", "replace")
    if expect:
        ok, shown = match_reply(expect, text)
        if not ok:
            shown = "HTTP %d, reply didn't match" % code
    else:
        ok, shown = 200 <= code < 400, "HTTP %d" % code
    return {"latency": latency, "signal_ok": ok, "signal_text": shown,
            "info": {"reply": text.strip()[:300], "http": code}, "raw": ["%s -> HTTP %d" % (url, code), text[:2000]]}


def pjlink_command(host, port, password, command, timeout_ms=3000):
    """Send one PJLink command (e.g. '%1POWR 1'). Returns (ok, message)."""
    try:
        sock = socket.create_connection((host, int(port or PJLINK_PORT)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError):
        return False, "No answer on the PJLink port"
    try:
        sock.settimeout(max(3.0, timeout_ms / 1000.0))
        ls = _LineSock(sock)
        greet = ls.readline()
        parts = greet.split()
        if not parts or parts[0].upper() != "PJLINK":
            return False, "That port isn't PJLink"
        prefix = ""
        if parts[1:2] == ["1"]:
            if not password:
                return False, "PJLink password needed"
            prefix = hashlib.md5(((parts[2] if len(parts) > 2 else "") + password).encode("utf-8")).hexdigest()
        sock.sendall((prefix + command + "\r").encode("ascii", "replace"))
        reply = ls.readline()
        if reply.upper().startswith("PJLINK ERRA"):
            return False, "PJLink password was rejected"
        value = reply.split("=", 1)[1].strip().upper() if "=" in reply else reply
        meanings = {"OK": "OK", "ERR1": "command not supported", "ERR2": "bad parameter",
                    "ERR3": "projector busy (warming up / cooling down) - try again in a moment", "ERR4": "projector reports a failure"}
        return value == "OK", meanings.get(value, reply)
    except (OSError, ConnectionError, IndexError) as exc:
        return False, "PJLink error: %s" % exc
    finally:
        try:
            sock.close()
        except OSError:
            pass


def wake_on_lan(mac):
    """Send a Wake-on-LAN magic packet out of every network card (broadcast)."""
    digits = re.sub(r"[^0-9A-Fa-f]", "", mac or "")
    if len(digits) != 12:
        return False, "Wake-on-LAN needs the device's MAC address (set it in the device settings)"
    packet = b"\xff" * 6 + bytes.fromhex(digits) * 16
    sent = 0
    targets = []
    for n in local_networks():
        if n.get("kind") == "virtual":
            continue
        try:
            targets.append((n["ip"], str(ipaddress.IPv4Network(n["cidr"]).broadcast_address)))
        except ValueError:
            pass
    targets.append(("", "255.255.255.255"))
    for src, bcast in targets:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind((src, 0))
            for port in (9, 7):
                for dest in {bcast, "255.255.255.255"}:
                    s.sendto(packet, (dest, port))
                    sent += 1
            s.close()
        except OSError:
            continue
    if not sent:
        return False, "Couldn't send the Wake-on-LAN packet"
    return True, "Wake-on-LAN sent to %s (needs Wake-on-LAN enabled in its BIOS / network card)" % ":".join(
        digits[i:i + 2] for i in range(0, 12, 2)).upper()


SHUTDOWN_HELP = {
    53: "can't reach that PC's file sharing (Windows error 53). On that PC: set the network to Private and turn on "
        "File and printer sharing (or allow 'File and Printer Sharing' + 'Remote Shutdown' in its firewall).",
    67: "the PC's network name wasn't found (error 67). Check the IP and that File and printer sharing is on.",
    5: "access denied (error 5). Enter an admin username + password of THAT PC in its power settings. For a local "
       "(non-domain) account, also run the LocalAccountTokenFilterPolicy command from the README on that PC once.",
    1326: "wrong username or password for that PC (error 1326).",
    1219: "Windows already has a connection to that PC with a different login (error 1219). Run 'net use * /delete' "
          "on this laptop, then try again.",
    1115: "that PC is already shutting down.",
    1190: "a shutdown is already scheduled on that PC.",
    1722: "the PC's remote-control service (RPC) isn't reachable (error 1722). Allow 'Remote Shutdown' in its firewall.",
}


def _win_error(text):
    m = re.search(r"\((\d+)\)\s*\.?\s*$", text or "") or re.search(r"(?:error|错误)\s*(\d+)", text or "", re.I)
    return int(m.group(1)) if m else None


def linux_shutdown(host, username="", password=""):
    """Show Monitor on a Raspberry Pi / Linux: shut a Windows PC down with Samba's 'net rpc shutdown'."""
    import shutil
    exe = shutil.which("net")
    if not exe:
        return False, "Remote shutdown from Linux needs Samba tools: sudo apt install samba-common-bin"
    if not username:
        return False, "From a Raspberry Pi / Linux, remote shutdown needs the Windows admin user and password of that PC (device settings)"
    if tcp_once(host, 445, 1500) is None:
        return False, ("port 445 on %s is closed, so Windows remote shutdown can't get in. %s"
                       % (host, SHUTDOWN_HELP[53].split("). ", 1)[-1]))
    user, domain = username, None
    if "\\" in username:
        domain, user = username.split("\\", 1)
    cmd = [exe, "rpc", "shutdown", "-I", host, "-U", user, "-f", "-t", "0", "-C", "Show Monitor"]
    if domain:
        cmd += ["-W", domain]
    env = dict(os.environ, PASSWD=password or "")   # password via the environment, not the process list
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
                              timeout=25, env=env, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, "Shutdown failed: %s" % exc
    out = (proc.stdout or "").strip()
    if proc.returncode == 0 and "fail" not in out.lower():
        return True, "Shutdown sent"
    if "LOGON_FAILURE" in out:
        return False, "login to %s failed: wrong Windows username or password" % host
    if "ACCESS_DENIED" in out:
        return False, SHUTDOWN_HELP.get(5) or "access denied - needs an admin account of that PC"
    return False, (out.splitlines()[-1] if out else "Shutdown refused")[:200] + " - needs an admin account of that PC and remote shutdown allowed"


def windows_shutdown(host, username="", password=""):
    """Remote shutdown of a Windows PC. Checks the way in first (port 445), optionally logs in with an
    admin account of that PC, and explains failures in plain words."""
    if not IS_WINDOWS:
        return linux_shutdown(host, username, password)
    if tcp_once(host, 445, 1500) is None:
        return False, ("port 445 on %s is closed, so Windows remote shutdown can't get in. %s"
                       % (host, SHUTDOWN_HELP[53].split("). ", 1)[-1]))
    unc = "\\\\" + host
    flags = {"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT, "text": True, "errors": "replace",
             "timeout": 20, "creationflags": 0x08000000}
    logged_in = False
    try:
        if username:
            user = username if ("\\" in username or "@" in username) else "%s\\%s" % (host, username)
            proc = subprocess.run(["net", "use", unc + "\\IPC$", password or "", "/user:" + user, "/persistent:no"], **flags)
            if proc.returncode != 0:
                code = _win_error(proc.stdout)
                return False, "login to %s failed: %s" % (host, SHUTDOWN_HELP.get(code) or (proc.stdout or "").strip()[:200])
            logged_in = True
        proc = subprocess.run(["shutdown", "/s", "/f", "/t", "0", "/m", unc], **flags)
        out = (proc.stdout or "").strip()
        if proc.returncode == 0:
            return True, "Shutdown sent"
        code = _win_error(out)
        return False, SHUTDOWN_HELP.get(code) or ((out or "Shutdown refused")[:200] +
                                                 " - needs an admin account of that PC and remote shutdown allowed")
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, "Shutdown failed: %s" % exc
    finally:
        if logged_in:
            try:
                subprocess.run(["net", "use", unc + "\\IPC$", "/delete", "/y"], **flags)
            except (OSError, subprocess.TimeoutExpired):
                pass


def tcp_send(host, port, command, timeout_ms=3000):
    if not port:
        return False, "Set the port for the power commands"
    try:
        sock = socket.create_connection((host, int(port)), timeout=timeout_ms / 1000.0)
    except (OSError, ValueError):
        return False, "No answer on port %s" % port
    reply = b""
    try:
        sock.sendall(decode_escapes(command).encode("latin-1", "replace"))
        sock.settimeout(0.6)
        try:
            reply = sock.recv(2048)
        except socket.timeout:
            pass
    except OSError as exc:
        return False, "Send failed: %s" % exc
    finally:
        try:
            sock.close()
        except OSError:
            pass
    text = reply.decode("utf-8", "replace").strip()
    return True, ("sent, device replied: " + text[:80]) if text else "sent"


def http_request(host, port, target, timeout_ms=4000):
    method, url = "GET", (target or "").strip()
    if url.upper().startswith(("POST ", "PUT ")):
        method, url = url.split(" ", 1)
        method, url = method.upper(), url.strip()
    if not url.lower().startswith(("http://", "https://")):
        url = "http://%s%s%s" % (host, (":%d" % int(port)) if port else "", url if url.startswith("/") else "/" + url)
    try:
        req = urllib.request.Request(url, method=method, data=b"" if method != "GET" else None,
                                     headers={"User-Agent": "ShowMonitor"})
        code = _HTTP_OPENER.open(req, timeout=timeout_ms / 1000.0).getcode()
    except urllib.error.HTTPError as exc:
        return False, "HTTP %d from %s" % (exc.code, url)
    except (urllib.error.URLError, OSError, ValueError) as exc:
        return False, "No answer from %s (%s)" % (url, exc)
    return 200 <= code < 400, "HTTP %d" % code


def run_power_action(dev, on):
    method = dev.get("power_method") or "none"
    host = dev["host"]
    word = "on" if on else "off"
    if method == "pjlink":
        port = dev.get("port") if dev.get("check") == "pjlink" and dev.get("port") else PJLINK_PORT
        ok, msg = pjlink_command(host, port, dev.get("password", ""), "%1POWR " + ("1" if on else "0"))
        return ok, ("power on sent (PJLink) - warming up" if on else "standby sent (PJLink)") if ok else msg
    if method == "wol":
        return wake_on_lan(dev.get("mac", "")) if on else windows_shutdown(host, dev.get("shutdown_user", ""),
                                                                           dev.get("shutdown_password", ""))
    if method == "command":
        cmd = dev.get("power_on" if on else "power_off") or ""
        if not cmd:
            return False, "No power-%s command set" % word
        return tcp_send(host, dev.get("power_port") or dev.get("port"), cmd)
    if method == "http":
        target = dev.get("power_on" if on else "power_off") or ""
        if not target:
            return False, "No power-%s URL set" % word
        return http_request(host, dev.get("power_port") or (dev.get("port") if dev.get("check") == "http" else None), target)
    return True, "marked as switched %s" % word



# --------------------------------------------------------------------------- #
#  Cameras (PTZ view): one connection per camera, shared by every viewer
# --------------------------------------------------------------------------- #

CAM_MODES = ("none", "snapshot", "mjpeg", "ffmpeg", "ndi")
_SOI, _EOI = b"\xff\xd8", b"\xff\xd9"


def find_ffmpeg():
    import shutil
    for cand in (os.path.join(BASE_DIR, "ffmpeg.exe"), os.path.join(BASE_DIR, "ffmpeg", "bin", "ffmpeg.exe"),
                 os.path.join(BASE_DIR, "ffmpeg")):
        if os.path.isfile(cand):
            return cand
    return shutil.which("ffmpeg") or ""


def public_device(dev):
    """A device without its saved passwords (for sending to a browser)."""
    out = dict(dev)
    for key in ("password", "shutdown_password", "cam_password", "snmp_community", "matrix_password"):
        out["has_" + key] = bool(out.pop(key, ""))
    return out


_FFMPEG_CACHE = {"at": 0.0, "ok": False}


def ffmpeg_available():
    if time.time() - _FFMPEG_CACHE["at"] > 30:
        _FFMPEG_CACHE["ok"], _FFMPEG_CACHE["at"] = bool(find_ffmpeg()), time.time()
    return _FFMPEG_CACHE["ok"]


def camera_url(dev):
    """The camera URL with {ip} filled in; a bare path like /snapshot.jpg means http://<device IP>/snapshot.jpg."""
    url = (dev.get("cam_url") or "").strip().replace("{ip}", dev.get("host", "")).replace("{host}", dev.get("host", ""))
    if not url:
        return ""
    if "://" in url:
        return url
    return "http://%s%s" % (dev["host"], url if url.startswith("/") else "/" + url)


def redact(text, password=""):
    """Never show camera logins in errors (ffmpeg likes to print the whole rtsp://user:pass@ URL)."""
    text = re.sub(r"(://)[^/@\s]+@", r"\1***@", text or "")
    if password and len(password) >= 3:
        text = text.replace(password, "***")
    return text


def _cam_opener(url, user, password):
    handlers = [urllib.request.ProxyHandler({}), urllib.request.HTTPSHandler(context=ssl._create_unverified_context())]
    if user:
        mgr = urllib.request.HTTPPasswordMgrWithDefaultRealm()
        mgr.add_password(None, url, user, password or "")
        handlers += [urllib.request.HTTPBasicAuthHandler(mgr), urllib.request.HTTPDigestAuthHandler(mgr)]
    return urllib.request.build_opener(*handlers)


def _jpeg_end(buf, start):
    """Index just past the JPEG that starts at buf[start], or -1 if it isn't all here yet.
    Header blocks are skipped by their length, so a thumbnail inside the EXIF block can't cut the picture short."""
    i, n = start + 2, len(buf)
    while True:
        if i + 4 > n:
            return -1
        if buf[i] != 0xFF:
            break                      # unusual file: fall back to a plain end-marker search
        marker = buf[i + 1]
        if marker == 0xFF:
            i += 1
            continue
        if marker == 0xD9:
            return i + 2
        if 0xD0 <= marker <= 0xD7 or marker == 0x01:
            i += 2
            continue
        i += 2 + ((buf[i + 2] << 8) | buf[i + 3])
        if marker == 0xDA:             # start of the picture data; the end marker can't hide in there
            break
    end = buf.find(_EOI, min(i, n))
    return -1 if end < 0 else end + 2


def jpeg_frames(read, stop):
    """Pull whole JPEG pictures out of a byte stream (MJPEG multipart, or ffmpeg's raw mjpeg output)."""
    buf = b""
    while not stop():
        chunk = read(65536)
        if not chunk:
            break
        buf += chunk
        while True:
            start = buf.find(_SOI)
            if start < 0:
                buf = buf[-1:]
                break
            if start:
                buf = buf[start:]
            end = _jpeg_end(buf, 0)
            if end < 0:
                if len(buf) > 16 * 1024 * 1024:
                    buf = b""
                break
            yield buf[:end]
            buf = buf[end:]


def jpeg_size(jpg):
    """(width, height) from a JPEG header, or None."""
    i, n = 2, len(jpg)
    while i + 9 < n and jpg[i] == 0xFF:
        marker = jpg[i + 1]
        if marker in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7, 0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
            return (jpg[i + 7] << 8) | jpg[i + 8], (jpg[i + 5] << 8) | jpg[i + 6]
        if marker == 0xFF:
            i += 1
            continue
        i += 2 + ((jpg[i + 2] << 8) | jpg[i + 3])
    return None


def ffmpeg_hint(text, stalled=None, password=""):
    text = redact(text, password)          # ffmpeg can print the login: hide it
    low = text.lower()
    if "401" in low or "unauthorized" in low:
        msg = "camera rejected the login - check the camera username/password"
    elif "404" in low or "not found" in low:
        msg = "camera says that stream doesn't exist - check the path in the URL"
    elif "refused" in low:
        msg = "camera refused the connection - check the port (RTSP is usually 554) and that RTSP is on in the camera"
    elif "timed out" in low or "timeout" in low or (stalled and stalled[0]):
        msg = "camera didn't send any video for 15 s - check the IP, port and stream path"
    elif stalled:
        msg = "the video froze for 10 s - restarting"
    elif "invalid data" in low or "unknown format" in low:
        msg = "that URL isn't a video stream ffmpeg understands"
    elif "no route" in low or "unreachable" in low:
        msg = "can't reach the camera (no route) - is the laptop on the camera's network?"
    else:
        msg = "no picture from the stream - check the URL"
    detail = text.strip()[-140:]
    return msg + (" (ffmpeg: %s)" % detail if detail else "")



# --------------------------------------------------------------------------- #
#  NDI: uses the free NDI runtime (comes with NDI Tools). Frames are taken from
#  NDI's low-bandwidth preview stream and turned into JPEG by ffmpeg.
# --------------------------------------------------------------------------- #

class _NdiSource(ctypes.Structure):
    _fields_ = [("p_ndi_name", ctypes.c_char_p), ("p_url_address", ctypes.c_char_p)]


class _NdiFindCreate(ctypes.Structure):
    _fields_ = [("show_local_sources", ctypes.c_bool), ("p_groups", ctypes.c_char_p), ("p_extra_ips", ctypes.c_char_p)]


class _NdiRecvCreate(ctypes.Structure):
    _fields_ = [("source_to_connect_to", _NdiSource), ("color_format", ctypes.c_int), ("bandwidth", ctypes.c_int),
                ("allow_video_fields", ctypes.c_bool), ("p_ndi_recv_name", ctypes.c_char_p)]


class _NdiVideoFrame(ctypes.Structure):
    _fields_ = [("xres", ctypes.c_int), ("yres", ctypes.c_int), ("FourCC", ctypes.c_uint32),
                ("frame_rate_N", ctypes.c_int), ("frame_rate_D", ctypes.c_int), ("picture_aspect_ratio", ctypes.c_float),
                ("frame_format_type", ctypes.c_int), ("timecode", ctypes.c_int64), ("p_data", ctypes.c_void_p),
                ("line_stride_in_bytes", ctypes.c_int), ("p_metadata", ctypes.c_char_p), ("timestamp", ctypes.c_int64)]


def _fourcc(code):
    return code[0] | (code[1] << 8) | (code[2] << 16) | (code[3] << 24)


NDI_PIX = {_fourcc(b"BGRA"): ("bgra", 4), _fourcc(b"BGRX"): ("bgr0", 4), _fourcc(b"RGBA"): ("rgba", 4),
           _fourcc(b"RGBX"): ("rgb0", 4), _fourcc(b"UYVY"): ("uyvy422", 2)}
NDI_HELP = "install NDI Tools (free, from ndi.video) on this laptop, then restart Show Monitor"


class Ndi(object):
    lock = threading.Lock()
    lib, error, version, tried_at = None, "", "", 0.0
    finder, finder_ips, want_ips = None, "", set()

    @classmethod
    def _candidates(cls):
        out = []
        if IS_WINDOWS:
            dll = "Processing.NDI.Lib.x64.dll" if sys.maxsize > 2 ** 32 else "Processing.NDI.Lib.x86.dll"
            out.append(os.path.join(BASE_DIR, dll))
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5", "NDI_RUNTIME_DIR_V4"):
                if os.environ.get(var):
                    out.append(os.path.join(os.environ[var], dll))
            pf = os.environ.get("ProgramFiles", r"C:\Program Files")
            for sub in (r"NDI\NDI 6 Runtime\v6", r"NDI\NDI 6 Tools\Runtime", r"NDI\NDI 5 Runtime\v5", r"NDI\NDI 5 Tools\Runtime",
                        r"NDI\NDI 6 SDK\Bin\x64", r"NDI\NDI 5 SDK\Bin\x64"):
                out.append(os.path.join(pf, sub, dll))
            out.append(dll)
        elif sys.platform == "darwin":
            out += [os.path.join(BASE_DIR, "libndi.dylib"), "/usr/local/lib/libndi.dylib",
                    "/Library/NDI SDK for Apple/lib/macOS/libndi.dylib", "libndi.dylib"]
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
                if os.environ.get(var):
                    out.insert(1, os.path.join(os.environ[var], "libndi.dylib"))
        else:
            for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
                if os.environ.get(var):
                    out += [os.path.join(os.environ[var], n) for n in ("libndi.so.6", "libndi.so.5", "libndi.so")]
            out += [os.path.join(BASE_DIR, "libndi.so.6"), os.path.join(BASE_DIR, "libndi.so"), "libndi.so.6", "libndi.so.5", "libndi.so"]
        return out

    @classmethod
    def load(cls):
        """The NDI library, or None (cls.error says why). Retries every 30 s, so installing NDI Tools later works."""
        with cls.lock:
            if cls.lib is not None or time.time() - cls.tried_at < 30:
                return cls.lib
            cls.tried_at = time.time()
            lib, last = None, ""
            for cand in cls._candidates():
                if os.path.isabs(cand) and not os.path.isfile(cand):
                    continue
                try:
                    lib = ctypes.CDLL(cand)
                    break
                except OSError as exc:
                    last = str(exc)
            if lib is None:
                cls.error = ("NDI runtime found but it won't load (%s) - reinstall NDI Tools" % last[:120]) if last and any(
                    os.path.isfile(c) for c in cls._candidates() if os.path.isabs(c)) else "NDI runtime not found - " + NDI_HELP
                return None
            try:
                c, vp = ctypes, ctypes.c_void_p
                lib.NDIlib_initialize.restype = c.c_bool
                lib.NDIlib_version.restype = c.c_char_p
                lib.NDIlib_find_create_v2.argtypes = [c.POINTER(_NdiFindCreate)]
                lib.NDIlib_find_create_v2.restype = vp
                lib.NDIlib_find_wait_for_sources.argtypes = [vp, c.c_uint32]
                lib.NDIlib_find_wait_for_sources.restype = c.c_bool
                lib.NDIlib_find_get_current_sources.argtypes = [vp, c.POINTER(c.c_uint32)]
                lib.NDIlib_find_get_current_sources.restype = c.POINTER(_NdiSource)
                lib.NDIlib_find_destroy.argtypes = [vp]
                lib.NDIlib_recv_create_v3.argtypes = [c.POINTER(_NdiRecvCreate)]
                lib.NDIlib_recv_create_v3.restype = vp
                lib.NDIlib_recv_destroy.argtypes = [vp]
                lib.NDIlib_recv_capture_v2.argtypes = [vp, c.POINTER(_NdiVideoFrame), vp, vp, c.c_uint32]
                lib.NDIlib_recv_capture_v2.restype = c.c_int
                lib.NDIlib_recv_free_video_v2.argtypes = [vp, c.POINTER(_NdiVideoFrame)]
                if not lib.NDIlib_initialize():
                    cls.error = "this CPU can't run NDI"
                    return None
                cls.version = (lib.NDIlib_version() or b"").decode("utf-8", "replace")
            except (AttributeError, OSError) as exc:
                cls.error = "NDI runtime is too old or damaged (%s) - %s" % (exc, NDI_HELP)
                return None
            cls.lib, cls.error = lib, ""
            return lib

    @classmethod
    def sources(cls, extra_ips="", wait_ms=0):
        """[{"name": "PC (vMix - Output 1)", "url": "192.168.1.20:5961", "ip": "192.168.1.20"}, ...]"""
        lib = cls.load()
        if lib is None:
            return None
        with cls.lock:
            # NDI normally finds sources by itself (mDNS). The IPs of NDI devices are also asked directly,
            # which finds them even when the network blocks mDNS or they're on another subnet.
            for ip in (extra_ips or "").split(","):
                ip = ip.strip()
                if ip and re.match(r"^[\w.:-]+$", ip):
                    cls.want_ips.add(ip)
            extra_ips = ",".join(sorted(cls.want_ips))
            if cls.finder is None or extra_ips != cls.finder_ips:
                if cls.finder:
                    lib.NDIlib_find_destroy(cls.finder)
                cfg = _NdiFindCreate(True, None, extra_ips.encode() if extra_ips else None)
                cls.finder, cls.finder_ips = lib.NDIlib_find_create_v2(ctypes.byref(cfg)), extra_ips
                wait_ms = max(wait_ms, 2500)    # a new finder needs a moment to hear the network
            finder = cls.finder
        if not finder:
            cls.error = "couldn't start NDI discovery"
            return None
        if wait_ms:
            end = time.time() + wait_ms / 1000.0
            while time.time() < end:
                lib.NDIlib_find_wait_for_sources(finder, 300)
        with cls.lock:
            count = ctypes.c_uint32(0)
            arr = lib.NDIlib_find_get_current_sources(finder, ctypes.byref(count))
            out = []
            for i in range(count.value):
                name = (arr[i].p_ndi_name or b"").decode("utf-8", "replace")
                url = (arr[i].p_url_address or b"").decode("utf-8", "replace")
                if name and name not in [o["name"] for o in out]:   # same source can be heard twice (two networks)
                    out.append({"name": name, "url": url, "ip": url.rsplit(":", 1)[0] if url else ""})
        return sorted(out, key=lambda x: x["name"].lower())

    @classmethod
    def resolve(cls, name, host, extra_ips=""):
        """Pick the NDI source: by name (exact, then partial), or - with no name - the one at the device's IP."""
        for attempt in range(3):
            found = cls.sources(extra_ips, wait_ms=0 if attempt == 0 else 1500)
            if found is None:
                raise ValueError(cls.error)
            want = (name or "").strip().lower()
            if want:
                hits = [s for s in found if s["name"].lower() == want] or [s for s in found if want in s["name"].lower()]
            else:
                hits = [s for s in found if s["ip"] == host]
            if hits:
                return hits[0]
        names = ", ".join(s["name"] for s in found[:6]) or "none"
        if want:
            raise ValueError("NDI source \"%s\" not found on the network (found: %s)" % (name, names))
        raise ValueError("no NDI source at %s (found: %s) - pick one with Find NDI sources" % (host, names))


class CameraFeed(object):
    KEYS = ("host", "cam_mode", "cam_url", "cam_user", "cam_password", "cam_fps")

    def __init__(self, dev):
        self.dev = dict(dev)
        self.cond = threading.Condition()
        self.frame, self.frame_at, self.new_at, self.seq = None, 0.0, 0.0, 0
        self.times = deque(maxlen=80)
        self.error, self.fps, self.fails = "", 0.0, 0
        self.last_view = 0.0
        self.thread, self.proc, self.resp = None, None, None
        self.closed, self.label = False, ""

    def key(self):
        return tuple(self.dev.get(k) for k in self.KEYS)

    def touch(self):
        self.last_view = time.time()
        with self.cond:
            if not self.closed and (self.thread is None or not self.thread.is_alive()):
                self.thread = threading.Thread(target=self._run, name="camera", daemon=True)
                self.thread.start()

    def idle(self):
        return self.closed or time.time() - self.last_view > 12

    def stop_upstream(self):
        for thing in (self.proc, self.resp):
            try:
                if thing is self.proc and thing:
                    thing.kill()
                elif thing:
                    thing.close()
            except Exception:
                pass

    def close(self):
        self.closed = True
        self.stop_upstream()
        with self.cond:
            self.cond.notify_all()

    def _set(self, jpg):
        with self.cond:
            now = time.time()
            if jpg == self.frame:          # same picture again (ffmpeg repeats frames for slow cameras)
                self.frame_at = now
                return
            self.times.append(now)
            while len(self.times) > 2 and now - self.times[0] > 3:
                self.times.popleft()
            span = self.times[-1] - self.times[0]
            self.fps = round((len(self.times) - 1) / span, 1) if span > 0.5 else 0.0
            self.frame, self.frame_at, self.new_at, self.error, self.fails = jpg, now, now, "", 0
            self.seq += 1
            self.cond.notify_all()

    def _nap(self, seconds):
        end = time.time() + seconds
        while time.time() < end and not self.idle():
            time.sleep(0.1)

    def _run(self):
        dev = self.dev
        mode, url = dev.get("cam_mode"), camera_url(dev)
        user, pw = dev.get("cam_user", ""), dev.get("cam_password", "")
        fps = max(1, min(25, int(dev.get("cam_fps") or 5)))
        headers = {"User-Agent": "ShowMonitor"}
        while not self.idle():
            try:
                if not url and mode != "ndi":
                    raise ValueError("no camera URL set")
                if mode == "snapshot":
                    started = time.time()
                    data = _cam_opener(url, user, pw).open(urllib.request.Request(url, headers=headers), timeout=5).read(16 * 1024 * 1024)
                    pos = data.find(_SOI)
                    if pos < 0:
                        raise ValueError("the camera didn't send a JPEG picture - check the snapshot URL")
                    self._set(data[pos:])
                    time.sleep(max(0.0, 1.0 / fps - (time.time() - started)))
                elif mode == "mjpeg":
                    self.resp = _cam_opener(url, user, pw).open(urllib.request.Request(url, headers=headers), timeout=8)
                    read = getattr(self.resp, "read1", self.resp.read)
                    due = 0.0
                    for jpg in jpeg_frames(read, self.idle):
                        now = time.time()
                        if now >= due:                     # keep to the frame rate set for this camera
                            due = max(due + 1.0 / fps, now - 1.0 / fps)
                            self._set(jpg)
                    self.resp.close()
                    if not self.idle():
                        raise ValueError("the camera stopped the MJPEG stream")
                elif mode == "ffmpeg":
                    exe = find_ffmpeg()
                    if not exe:
                        raise ValueError("ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)")
                    src = _url_login(url, user, pw)
                    cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-fflags", "nobuffer", "-flags", "low_delay"]
                    if src.lower().startswith("rtsp"):
                        cmd += ["-rtsp_transport", "tcp"]
                    # wall-clock timestamps: live sources (esp. MJPEG over HTTP) often carry none, which breaks -r pacing
                    cmd += ["-i", src, "-an", "-vf", "setpts=(RTCTIME-RTCSTART)/(TB*1000000),scale='min(1280,iw)':-2",
                            "-r", str(fps), "-q:v", "6", "-flush_packets", "1", "-f", "mjpeg", "pipe:1"]
                    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
                    self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
                    errors = deque(maxlen=20)

                    def drain(pipe=self.proc.stderr):
                        for line in iter(pipe.readline, b""):
                            errors.append(line.decode("utf-8", "replace").strip())
                    threading.Thread(target=drain, daemon=True).start()
                    started, stalled = time.time(), []

                    def watchdog(proc=self.proc):   # ffmpeg can wait forever on a dead camera: give it 15 s
                        while proc.poll() is None:
                            time.sleep(1)
                            first = self.frame_at < started
                            if self.idle() or time.time() - (started if first else self.frame_at) > (15 if first else 10):
                                stalled.append(first)
                                proc.kill()
                                return
                    threading.Thread(target=watchdog, daemon=True).start()
                    for jpg in jpeg_frames(self.proc.stdout.read1, self.idle):
                        self._set(jpg)
                    self.stop_upstream()
                    if not self.idle():
                        raise ValueError(ffmpeg_hint(" ".join(errors), stalled, pw))
                elif mode == "ndi":
                    self._run_ndi(fps)
                else:
                    raise ValueError("camera view isn't set up")
            except urllib.error.HTTPError as exc:
                self._fail("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password" if exc.code in (401, 403) else
                                                          " - check the URL" if exc.code == 404 else ""))
            except urllib.error.URLError as exc:
                reason = getattr(exc, "reason", exc)
                if isinstance(reason, socket.timeout) or "timed out" in str(reason):
                    self._fail("camera didn't answer (timed out) - is it on and is the IP right?")
                elif "refused" in str(reason).lower():
                    self._fail("camera refused the connection - wrong port, or its web server is off")
                else:
                    self._fail("can't reach the camera: %s" % reason)
            except socket.timeout:
                self._fail("camera didn't answer (timed out) - is it on and is the IP right?")
            except Exception as exc:
                self._fail(str(exc))
        self.stop_upstream()

    def _run_ndi(self, fps):
        exe = find_ffmpeg()
        if not exe:
            raise ValueError("ffmpeg not found - NDI pictures need ffmpeg.exe next to show_monitor.py (see README)")
        lib = Ndi.load()
        if lib is None:
            raise ValueError(Ndi.error)
        src = Ndi.resolve(self.dev.get("cam_url", "").replace("{ip}", self.dev.get("host", "")), self.dev.get("host", ""),
                          self.dev.get("host", ""))
        cfg = _NdiRecvCreate(_NdiSource(src["name"].encode("utf-8"), src["url"].encode() if src["url"] else None),
                             0, 0, False, b"Show Monitor")   # BGRX/BGRA, lowest bandwidth (preview stream), no fields
        self.label = "NDI: %s (%s)" % (src["name"], src["ip"] or "?")
        recv = lib.NDIlib_recv_create_v3(ctypes.byref(cfg))
        if not recv:
            raise ValueError("couldn't open the NDI source \"%s\"" % src["name"])
        enc, enc_key, started, last_video, next_due = None, None, time.time(), 0.0, 0.0
        kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
        try:
            while not self.idle():
                frame = _NdiVideoFrame()
                kind = lib.NDIlib_recv_capture_v2(recv, ctypes.byref(frame), None, None, 500)
                if kind == 1:   # video
                    try:
                        last_video = time.time()
                        if last_video < next_due:
                            continue
                        next_due = max(next_due + 1.0 / fps, last_video - 1.0 / fps)
                        pix = NDI_PIX.get(frame.FourCC)
                        w, h, stride = frame.xres, frame.yres, frame.line_stride_in_bytes
                        if not pix or w <= 0 or h <= 0 or not frame.p_data:
                            continue
                        row = w * pix[1]
                        raw = ctypes.string_at(frame.p_data, stride * h)
                    finally:
                        lib.NDIlib_recv_free_video_v2(recv, ctypes.byref(frame))
                    if stride != row:
                        raw = b"".join(raw[i * stride:i * stride + row] for i in range(h))
                    if enc is None or enc.poll() is not None or enc_key != (w, h, pix[0]):
                        if enc:
                            self._kill(enc)
                        enc_key = (w, h, pix[0])
                        enc = subprocess.Popen([exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-f", "rawvideo",
                                                "-pix_fmt", pix[0], "-s", "%dx%d" % (w, h), "-i", "pipe:0", "-an",
                                                "-vf", "scale='min(1280,iw)':-2", "-q:v", "6", "-flush_packets", "1",
                                                "-f", "mjpeg", "pipe:1"],
                                               stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, **kwargs)
                        self.proc = enc
                        threading.Thread(target=self._read_jpegs, args=(enc,), daemon=True).start()
                    try:
                        enc.stdin.write(raw)
                        enc.stdin.flush()
                    except (BrokenPipeError, OSError):
                        enc = None
                elif kind == 4:
                    raise ValueError("lost the NDI connection to \"%s\"" % src["name"])
                if time.time() - (last_video or started) > (15 if not last_video else 10):
                    raise ValueError("no video from NDI source \"%s\" for %d s" % (src["name"], 15 if not last_video else 10))
        finally:
            if enc:
                self._kill(enc)
            lib.NDIlib_recv_destroy(recv)

    def _read_jpegs(self, proc):
        for jpg in jpeg_frames(proc.stdout.read1, lambda: False):
            self._set(jpg)

    @staticmethod
    def _kill(proc):
        try:
            proc.kill()
        except Exception:
            pass

    def _fail(self, msg):
        with self.cond:
            self.error = redact(msg)[:240]    # user:pass@ in URLs is hidden; ffmpeg output is cleaned in ffmpeg_hint
            self.fails += 1
            self.cond.notify_all()
        self._nap(min(10, 2 * self.fails))


# --------------------------------------------------------------------------- #
#  Live video: the camera's own H.264, copied (not decoded / re-encoded) into small MP4 fragments for the
#  browser's Media Source Extensions. Full resolution and frame rate, ~0.3 s behind, ~1-2 % of one core.
#  One ffmpeg per camera and quality, shared by every screen watching.
# --------------------------------------------------------------------------- #

LIVE_IDLE_STOP = 12                     # s after the last viewer left
LIVE_MAX_BYTES = 24 * 1024 * 1024       # keyframe-group cache cap (a camera with very long keyframe gaps)


def _mp4_boxes(buf):
    """Complete top-level boxes at the start of buf: [(type, bytes)], rest."""
    out, pos = [], 0
    while len(buf) - pos >= 8:
        size = struct.unpack(">I", buf[pos:pos + 4])[0]
        kind = buf[pos + 4:pos + 8].decode("latin-1")
        if size == 1:
            if len(buf) - pos < 16:
                break
            size = struct.unpack(">Q", buf[pos + 8:pos + 16])[0]
        if size < 8 or len(buf) - pos < size:
            break
        out.append((kind, buf[pos:pos + size]))
        pos += size
    return out, buf[pos:]


def _mp4_child(box, kind, start=8):
    """First child box of `kind` inside box bytes."""
    pos = start
    while pos + 8 <= len(box):
        size = struct.unpack(">I", box[pos:pos + 4])[0]
        if box[pos + 4:pos + 8].decode("latin-1") == kind:
            return box[pos:pos + size]
        if size < 8:
            break
        pos += size
    return None


def _moof_is_key(moof):
    """Does this fragment start with a keyframe (sync sample)?"""
    traf = _mp4_child(moof, "traf")
    if not traf:
        return False
    tfhd, trun = _mp4_child(traf, "tfhd"), _mp4_child(traf, "trun")
    default = first = None
    if tfhd:
        flags = struct.unpack(">I", tfhd[8:12])[0] & 0xFFFFFF
        pos = 16                                   # after version/flags + track_ID
        for bit, n in ((0x1, 8), (0x2, 4), (0x8, 4), (0x10, 4)):
            if flags & bit:
                pos += n
        if flags & 0x20:
            default = struct.unpack(">I", tfhd[pos:pos + 4])[0]
    if trun:
        flags = struct.unpack(">I", trun[8:12])[0] & 0xFFFFFF
        pos = 16                                   # after version/flags + sample_count
        if flags & 0x1:
            pos += 4
        if flags & 0x4:
            first = struct.unpack(">I", trun[pos:pos + 4])[0]
        elif flags & 0x400:
            pos += (4 if flags & 0x100 else 0) + (4 if flags & 0x200 else 0)
            first = struct.unpack(">I", trun[pos:pos + 4])[0]
    sample_flags = first if first is not None else default
    if sample_flags is None:
        return False
    return not (sample_flags >> 16) & 1            # sample_is_non_sync_sample == 0


def _mp4_codec(moov):
    """'avc1.64002a' style codec string (H.264), 'hvc1' (H.265) or '' (something else)."""
    i = moov.find(b"avcC")
    if i >= 0 and len(moov) > i + 8:
        return "avc1.%02x%02x%02x" % (moov[i + 5], moov[i + 6], moov[i + 7])
    if moov.find(b"hvcC") >= 0:
        return "hvc1"
    return ""


def _mp4_size(moov):
    """'1920x1080' from the video track header."""
    i = moov.find(b"tkhd")
    if i < 4:
        return ""
    size = struct.unpack(">I", moov[i - 4:i])[0]
    box = moov[i - 4:i - 4 + size]
    if len(box) < 84:
        return ""
    w, h = struct.unpack(">II", box[-8:])
    return "%dx%d" % (w >> 16, h >> 16) if w and h else ""


def _url_login(url, user, password):
    """Put the camera login into the URL for ffmpeg (only ever on this computer)."""
    if user and "://" in url and "@" not in url.split("://", 1)[1].split("/", 1)[0]:
        from urllib.parse import quote
        scheme, rest = url.split("://", 1)
        url = "%s://%s:%s@%s" % (scheme, quote(user, safe=""), quote(password or "", safe=""), rest)
    return url


def live_source(dev, quality):
    """The stream for live HD (Camera URL) or SD (Sub stream URL, when there is one)."""
    if quality == "sd" and dev.get("cam_url_sd"):
        return camera_url(dict(dev, cam_url=dev["cam_url_sd"]))
    return camera_url(dev)


class LiveFeed(object):
    def __init__(self, dev, quality):
        self.dev, self.quality = dict(dev), quality
        self.cond = threading.Condition()
        self.init, self.codec, self.size = None, "", ""
        self.frags, self.frag_bytes = [], 0      # [(seq, bytes)] from the last keyframe on
        self.seq, self.bytes, self.error = 0, 0, ""
        self.closed, self.unsupported, self.viewers = False, False, 0
        self.started = self.last_view = self.last_data = time.time()
        self.proc, self.src = None, None
        threading.Thread(target=self._run, name="live", daemon=True).start()

    def _run(self):
        exe = find_ffmpeg()
        if not exe:
            return self._end("ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)")
        url = live_source(self.dev, self.quality)
        if not url:
            return self._end("no camera URL set")
        src, pw = _url_login(url, self.dev.get("cam_user", ""), self.dev.get("cam_password", "")), self.dev.get("cam_password", "")
        cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-fflags", "nobuffer", "-flags", "low_delay",
               "-probesize", "500000", "-analyzeduration", "1000000"]
        if src.lower().startswith("rtsp"):
            cmd += ["-rtsp_transport", "tcp"]
        cmd += ["-i", src, "-map", "0:v:0", "-an", "-c:v", "copy", "-f", "mp4",
                "-movflags", "frag_keyframe+empty_moov+default_base_moof", "-frag_duration", "100000", "pipe:1"]
        kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
        try:
            proc = self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, **kwargs)
        except OSError as exc:
            return self._end("couldn't start ffmpeg (%s)" % exc)
        errors, stalled = deque(maxlen=20), []

        def drain(pipe=proc.stderr):
            for line in iter(pipe.readline, b""):
                errors.append(line.decode("utf-8", "replace").strip())
        drainer = threading.Thread(target=drain, daemon=True)
        drainer.start()

        def watchdog():     # a dead camera can leave ffmpeg waiting forever: 15 s for the start, then 10 s of silence
            while proc.poll() is None and not self.closed:
                time.sleep(0.5)
                first = self.init is None
                if time.time() - (self.started if first else self.last_data) > (15 if first else 10):
                    stalled.append(first)
                    self._kill()
                    return
        threading.Thread(target=watchdog, daemon=True).start()
        buf, pending = b"", []
        read = getattr(proc.stdout, "read1", proc.stdout.read)
        try:
            while not self.closed:
                chunk = read(65536)
                if not chunk:
                    break
                buf += chunk
                boxes, buf = _mp4_boxes(buf)
                for kind, data in boxes:
                    if kind in ("ftyp", "moov"):
                        pending.append(data)
                        if kind == "moov":
                            codec = _mp4_codec(data)
                            with self.cond:
                                self.init, self.codec, self.size = b"".join(pending), codec, _mp4_size(data)
                                self.last_data = time.time()
                                if not codec.startswith("avc1"):
                                    self.unsupported = True
                                    self.error = ("the camera sends H.265 video: live view needs H.264 (set the camera to H.264, "
                                                  "or use Pictures)" if codec == "hvc1" else
                                                  "that stream isn't H.264 video: live view needs H.264 (use Pictures)")
                                self.cond.notify_all()
                            pending = []
                            if self.unsupported:
                                return self._end("")
                    elif kind == "moof":
                        pending = [data]
                    elif kind == "mdat" and pending and self.init is not None:
                        frag, key = pending[0] + data, _moof_is_key(pending[0])
                        pending = []
                        with self.cond:
                            self.seq += 1
                            self.bytes += len(frag)
                            self.last_data = time.time()
                            if key:
                                self.frags, self.frag_bytes = [], 0
                            self.frags.append((self.seq, frag))
                            self.frag_bytes += len(frag)
                            while self.frag_bytes > LIVE_MAX_BYTES and len(self.frags) > 1:
                                self.frag_bytes -= len(self.frags.pop(0)[1])
                            self.cond.notify_all()
        except (OSError, ValueError):
            pass
        self._kill()
        drainer.join(2)
        if self.closed:
            return self._end("")
        hint = ffmpeg_hint(" ".join(errors), stalled, pw) if errors or stalled else "no picture from the stream"
        self._end(hint.replace("no picture from the stream", "the camera stream stopped" if self.init is not None else "no video from the stream"))

    def _kill(self):
        try:
            if self.proc and self.proc.poll() is None:
                self.proc.kill()
        except OSError:
            pass

    def _end(self, msg):
        with self.cond:
            if msg and not self.error:
                self.error = redact(msg, self.dev.get("cam_password", ""))[:240]
            self.closed = True
            self.cond.notify_all()

    def stop(self):
        self.closed = True
        self._kill()
        with self.cond:
            self.cond.notify_all()


class LiveHub(object):
    KEYS = ("host", "cam_mode", "cam_url", "cam_url_sd", "cam_user", "cam_password")

    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.feeds = {}
        self.refused = {}       # (id, quality) -> (settings, message, until): streams that aren't H.264
        threading.Thread(target=self._janitor, name="live-janitor", daemon=True).start()

    def feed(self, dev_id, quality):
        """(feed, None) or (None, (HTTP status, message))."""
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            dev = dict(dev) if dev else None
        if not dev or dev.get("cam_mode") != "ffmpeg":
            return None, (404, "Live video needs a camera set to \"RTSP / video stream\" in its settings.")
        if quality == "sd" and not dev.get("cam_url_sd"):
            quality = "hd"
        key, settings = (dev_id, quality), tuple(dev.get(k) for k in self.KEYS)
        with self.lock:
            bad = self.refused.get(key)
            if bad and bad[0] == settings and time.time() < bad[2]:
                return None, (415, bad[1])
            f = self.feeds.get(key)
            if f is None or f.closed or f.src != settings:
                if f:
                    f.stop()
                f = self.feeds[key] = LiveFeed(dev, quality)
                f.src = settings
            f.last_view = time.time()
        return f, None

    def refuse(self, dev_id, quality, f):
        with self.lock:
            self.refused[(dev_id, quality)] = (f.src, f.error, time.time() + 300)

    def watching(self, dev_id):
        with self.lock:
            return sum(f.viewers for k, f in self.feeds.items() if k[0] == dev_id and not f.closed)

    def _janitor(self):
        while True:
            time.sleep(2)
            try:
                with self.lock:
                    for key, f in list(self.feeds.items()):
                        if f.closed or (f.viewers <= 0 and time.time() - f.last_view > LIVE_IDLE_STOP):
                            f.stop()
                            del self.feeds[key]
            except Exception:
                pass


def live_probe(dev, quality, timeout=16):
    """Test camera: can this stream be played live (H.264), and how big is it?"""
    f = LiveFeed(dev, quality)
    try:
        with f.cond:
            f.cond.wait_for(lambda: (f.init is not None and f.seq > 0) or f.closed, timeout)
        if f.unsupported or f.init is None:
            return {"q": quality, "ok": False, "error": f.error or "no video after %d s" % timeout, "codec": f.codec}
        return {"q": quality, "ok": True, "codec": f.codec, "size": f.size}
    finally:
        f.stop()


class CameraHub(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.feeds = {}
        threading.Thread(target=self._janitor, name="camera-janitor", daemon=True).start()

    def feed(self, dev_id, quality="hd"):
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            dev = dict(dev) if dev else None
        if not dev or (dev.get("cam_mode") or "none") == "none":
            return None
        if dev.get("cam_mode") == "ffmpeg" and dev.get("cam_url_sd"):
            # with a sub stream, every picture comes from it (cards, wall, multiview, big-view Pictures, /stream):
            # decoding the main stream is the heavy part (Osaka's Pi 4 hit 55 % CPU / 83 C on a 4K main stream).
            # The main stream is then only used for Live HD, which is copied, not decoded.
            dev = dict(dev, cam_url=dev["cam_url_sd"])
        with self.lock:
            f = self.feeds.get(dev_id)
            if f is None or f.closed or f.key() != tuple(dev.get(k) for k in CameraFeed.KEYS):
                if f:
                    f.close()
                f = CameraFeed(dev)
                self.feeds[dev_id] = f
        f.touch()
        return f

    def status(self, dev_id):
        f = self.feeds.get(dev_id)
        if not f or f.closed:
            return {"live": False, "error": "", "fps": 0, "size": ""}
        size = jpeg_size(f.frame) if f.frame else None
        return {"live": bool(f.frame_at and time.time() - f.frame_at < 6), "error": f.error,
                "fps": f.fps if f.frame_at and time.time() - f.frame_at < 6 else 0,
                "size": "%dx%d" % size if size else "", "viewing": not f.idle(), "source": f.label}

    def _janitor(self):
        while True:
            time.sleep(5)
            with self.lock:
                for dev_id, f in list(self.feeds.items()):
                    if f.idle() and time.time() - f.last_view > 60:
                        f.close()
                        del self.feeds[dev_id]
                    elif f.idle():
                        f.stop_upstream()


def camera_grab(dev, timeout=None):
    """'Test camera' in the device form: grab one picture with these (unsaved) settings."""
    timeout = timeout or (18 if dev.get("cam_mode") in ("ffmpeg", "ndi") else 10)
    feed = CameraFeed(dev)
    started = time.time()
    feed.touch()
    try:
        with feed.cond:
            while feed.frame is None and not feed.error and time.time() - started < timeout:
                feed.cond.wait(0.5)
                feed.last_view = time.time()
        if feed.frame is None:
            return False, feed.error or "no picture after %d s - check the URL" % timeout, None
        return True, feed.label, feed.frame
    finally:
        feed.close()


def photo_grab(dev, timeout=20, light=False):
    """📷 One sharp picture for a slot message, light on the computer (Boss 21 Oct 2026: the Osaka Pi also runs Companion).
    RTSP / ffmpeg cameras: ffmpeg decodes only key frames of the main stream (-skip_frame nokey) and stops after the first,
    2 decoder threads, at the lowest CPU priority (nice 19 / below normal). The live-view pipeline that camera_grab uses
    decodes every frame (and several at once) until a picture comes out. Other modes (snapshot / MJPEG / NDI) cost little:
    the normal grab. light = the sub stream (Sub stream URL; the main one when there is none): smaller, almost no CPU.
    -> (ok, label or why, jpg)."""
    if dev.get("cam_mode") != "ffmpeg":
        return camera_grab(dev)
    exe = find_ffmpeg()
    if not exe:
        return False, "ffmpeg not found - put ffmpeg.exe next to show_monitor.py (see README)", None
    if not str(dev.get("cam_url") or "").strip():
        return False, "no camera address set", None
    pw = dev.get("cam_password") or ""
    sub = bool(light and dev.get("cam_url_sd"))
    src = live_source(dev, "sd" if sub else "hd")
    cmd = [exe, "-hide_banner", "-loglevel", "error", "-nostdin", "-threads", "2", "-skip_frame", "nokey"]
    if src.lower().startswith("rtsp"):
        cmd += ["-rtsp_transport", "tcp"]
    cmd += ["-i", src, "-an", "-frames:v", "1", "-vf", "scale='min(1920,iw)':-2", "-q:v", "3", "-f", "image2", "-c:v", "mjpeg", "pipe:1"]
    if IS_WINDOWS:
        kwargs = {"creationflags": 0x08000000 | 0x00004000}        # no window, BELOW_NORMAL_PRIORITY_CLASS
    else:
        kwargs = {"preexec_fn": lambda: os.nice(19)}               # the lowest priority: Companion and the checks come first
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout, **kwargs)
    except subprocess.TimeoutExpired:
        return False, "no picture after %d s - check the camera" % timeout, None
    if r.stdout[:2] == b"\xff\xd8":
        return True, "key frame from the %s stream" % ("sub" if sub else "main"), r.stdout
    return False, ffmpeg_hint(r.stderr.decode("utf-8", "replace"), None, pw) or "no picture from the camera", None


# --------------------------------------------------------------------------- #
#  PTZ control: VISCA (over IP / TCP / UDP), PTZOptics-style HTTP, Panasonic AW, ONVIF
# --------------------------------------------------------------------------- #

PTZ_PROTOCOLS = ("none", "visca_ip", "visca_tcp", "visca_udp", "http_cgi", "panasonic", "onvif")
PTZ_DEFAULT_PORT = {"visca_ip": 52381, "visca_tcp": 5678, "visca_udp": 1259, "http_cgi": 80, "panasonic": 80, "onvif": 80}
PTZ_LEASE = 1.5          # a move stops by itself when the screen holding the joystick goes quiet this long
PTZ_MAX_PRESET = 254
VISCA_ERRORS = {0x01: "message length error", 0x02: "the camera didn't understand the command",
                0x03: "camera busy (command buffer full)", 0x04: "command cancelled", 0x05: "no free command socket",
                0x41: "the camera can't do that right now (powered down, or in its menu?)"}


class PtzError(Exception):
    pass


def ptz_port(dev):
    return int(dev.get("ptz_port") or PTZ_DEFAULT_PORT.get(dev.get("ptz_proto"), 80))


def _visca_split(data):
    msgs, cur = [], bytearray()
    for b in data:
        cur.append(b)
        if b == 0xFF:
            msgs.append(bytes(cur))
            cur = bytearray()
    return msgs


class ViscaPtz(object):
    """VISCA camera, address 1. Sends raw VISCA bytes over one of three IP transports."""

    def __init__(self, dev):
        self.host, self.port, self.proto = dev["host"], ptz_port(dev), dev["ptz_proto"]
        self.sock, self.seq, self.focus_manual = None, 0, None
        self.lock = threading.Lock()

    def close(self):
        with self.lock:
            self._drop()

    def _drop(self):
        if self.sock is not None:
            try:
                self.sock.close()
            except OSError:
                pass
        self.sock = None

    def _connect(self):
        if self.sock is not None:
            return
        try:
            if self.proto == "visca_tcp":
                self.sock = socket.create_connection((self.host, self.port), timeout=2.0)
            else:
                self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                self.sock.connect((self.host, self.port))
        except socket.timeout:
            self._drop()
            raise PtzError("camera didn't answer on port %d - is it on, and is the IP right?" % self.port)
        except OSError:
            self._drop()
            raise PtzError("camera refused the connection on port %d - check the PTZ protocol and port" % self.port)
        self.sock.settimeout(1.0)
        if self.proto == "visca_ip":       # Sony VISCA over IP: reset, then number the commands from 0
            self.seq = 0
            self._send_ip(0x0200, b"\x01")
            self.seq = 0
            try:
                self._recv_ip(want_control=True)
            except (socket.timeout, PtzError):
                pass        # some cameras don't answer the reset; the first real command shows if it's there

    def _send_ip(self, kind, payload):
        self.sock.send(struct.pack(">HHI", kind, len(payload), self.seq) + payload)
        self.seq = (self.seq + 1) & 0xFFFFFFFF

    def _recv_ip(self, want_control=False):
        """One VISCA over IP reply -> its VISCA messages (or [] for a control reply)."""
        data = self.sock.recv(2048)
        if len(data) < 8:
            return []
        kind = struct.unpack(">H", data[:2])[0]
        body = data[8:]
        if kind == 0x0201:
            if body[:2] == b"\x0f\x01":
                raise PtzError("sequence")
            return []
        return [] if want_control else _visca_split(body)

    def _recv(self):
        if self.proto == "visca_ip":
            return self._recv_ip()
        data = self.sock.recv(2048)
        if not data:
            raise OSError("closed")
        return _visca_split(data)

    def exchange(self, payload, inquiry=False):
        """Send one VISCA command; wait for the ACK (or the answer to an inquiry)."""
        with self.lock:
            for attempt in (1, 2):
                try:
                    self._connect()
                    if self.proto == "visca_ip":
                        self._send_ip(0x0110 if inquiry else 0x0100, payload)
                    else:
                        self.sock.send(payload)
                    deadline = time.time() + 1.5
                    while time.time() < deadline:
                        for msg in self._recv():
                            if len(msg) >= 3 and msg[1] & 0xF0 == 0x60:
                                raise PtzError("camera said: %s" % VISCA_ERRORS.get(msg[2], "error %02X" % msg[2]))
                            if inquiry and len(msg) > 3 and msg[1] & 0xF0 == 0x50:
                                return msg
                            if not inquiry and len(msg) >= 3 and msg[1] & 0xF0 in (0x40, 0x50):
                                return msg
                    raise socket.timeout()
                except PtzError as exc:
                    if str(exc) == "sequence":
                        self._drop()
                        if attempt == 1:
                            continue
                        raise PtzError("the camera keeps rejecting the VISCA sequence numbers - try VISCA over TCP or UDP without header")
                    raise
                except socket.timeout:
                    self._drop()
                    raise PtzError("no reply from the camera on %s port %d - check the PTZ protocol and port"
                                   % ("TCP" if self.proto == "visca_tcp" else "UDP", self.port))
                except OSError:
                    self._drop()
                    if attempt == 2:
                        raise PtzError("lost the connection to the camera on port %d" % self.port if self.proto == "visca_tcp" else
                                       "nothing answers on UDP port %d - check the PTZ protocol and port" % self.port)
        raise PtzError("no reply from the camera")

    def move(self, pan, tilt):
        ps = max(1, min(24, int(round(abs(pan) * 24))))
        ts = max(1, min(20, int(round(abs(tilt) * 20))))
        x = 1 if pan < 0 else 2 if pan > 0 else 3
        y = 1 if tilt > 0 else 2 if tilt < 0 else 3
        self.exchange(bytes([0x81, 0x01, 0x06, 0x01, ps, ts, x, y, 0xFF]))

    def zoom(self, z):
        p = max(0, min(7, int(round(abs(z) * 7))))
        self.exchange(bytes([0x81, 0x01, 0x04, 0x07, (0x20 | p) if z > 0 else (0x30 | p) if z < 0 else 0x00, 0xFF]))

    def focus(self, f):
        if f and self.focus_manual is not True:
            self.exchange(bytes([0x81, 0x01, 0x04, 0x38, 0x03, 0xFF]))
            self.focus_manual = True
        self.exchange(bytes([0x81, 0x01, 0x04, 0x08, 0x02 if f > 0 else 0x03 if f < 0 else 0x00, 0xFF]))

    def focus_auto(self):
        self.exchange(bytes([0x81, 0x01, 0x04, 0x38, 0x02, 0xFF]))
        self.focus_manual = False

    def preset(self, n, store=False):
        self.exchange(bytes([0x81, 0x01, 0x04, 0x3F, 0x01 if store else 0x02, n, 0xFF]))

    def home(self):
        self.exchange(bytes([0x81, 0x01, 0x06, 0x04, 0xFF]))

    def test(self):
        msg = self.exchange(bytes([0x81, 0x09, 0x00, 0x02, 0xFF]), inquiry=True)
        if len(msg) >= 7:
            vendor, model = (msg[2] << 8) | msg[3], (msg[4] << 8) | msg[5]
            name = {0x0001: "Sony", 0x0020: "Sony"}.get(vendor, "vendor %04X" % vendor)
            return "VISCA camera answered (%s, model %04X)" % (name, model)
        return "VISCA camera answered"


class HttpCgiPtz(object):
    """PTZOptics-style /cgi-bin/ptzctrl.cgi (PTZOptics, HuddleCam and many OEM PTZ cameras)."""

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")

    def close(self):
        pass

    def get(self, query):
        url = "http://%s%s/cgi-bin/ptzctrl.cgi?%s" % (self.host, "" if self.port == 80 else ":%d" % self.port, query)
        try:
            with _cam_opener(url, self.user, self.password).open(
                    urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=2.5) as r:
                r.read(512)
        except urllib.error.HTTPError as exc:
            raise PtzError("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password"
                                                          if exc.code in (401, 403) else " - this camera may not use this HTTP control"))
        except (urllib.error.URLError, OSError) as exc:
            raise PtzError("camera didn't answer on port %d (%s)" % (self.port, getattr(exc, "reason", exc)))

    def move(self, pan, tilt):
        if not pan and not tilt:
            return self.get("ptzcmd&ptzstop&0&0")
        word = ("up" if tilt > 0 else "down" if tilt < 0 else "") + ("left" if pan < 0 else "right" if pan > 0 else "")
        word = {"upleft": "leftup", "upright": "rightup", "downleft": "leftdown", "downright": "rightdown"}.get(word, word)
        self.get("ptzcmd&%s&%d&%d" % (word, max(1, min(24, int(round(abs(pan) * 24)))),
                                      max(1, min(20, int(round(abs(tilt) * 20))))))

    def zoom(self, z):
        self.get("ptzcmd&zoomstop&0" if not z else "ptzcmd&%s&%d" % ("zoomin" if z > 0 else "zoomout",
                                                                     max(1, min(7, int(round(abs(z) * 7))))))

    def focus(self, f):
        self.get("ptzcmd&focusstop&0" if not f else "ptzcmd&%s&5" % ("focusout" if f > 0 else "focusin"))

    def focus_auto(self):
        raise PtzError("auto focus isn't available over this HTTP control - use the camera's remote or VISCA")

    def preset(self, n, store=False):
        self.get("ptzcmd&%s&%d" % ("posset" if store else "poscall", n))

    def home(self):
        self.get("ptzcmd&home&10&10")

    def test(self):
        self.get("ptzcmd&ptzstop&0&0")
        return "camera accepted an HTTP PTZ command (stop)"


class PanasonicPtz(object):
    """Panasonic AW-series PTZ: /cgi-bin/aw_ptz?cmd=#...&res=1"""

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")
        self.last = 0.0
        self.lock = threading.Lock()

    def close(self):
        pass

    def get(self, cmd, cgi="aw_ptz"):
        from urllib.parse import quote
        url = "http://%s%s/cgi-bin/%s?cmd=%s&res=1" % (self.host, "" if self.port == 80 else ":%d" % self.port, cgi, quote(cmd))
        with self.lock:
            wait = 0.13 - (time.time() - self.last)     # these cameras want 130 ms between commands
            if wait > 0:
                time.sleep(wait)
            try:
                with _cam_opener(url, self.user, self.password).open(
                        urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=2.5) as r:
                    reply = r.read(256).decode("latin-1", "replace").strip()
            except urllib.error.HTTPError as exc:
                raise PtzError("camera answered HTTP %d%s" % (exc.code, " - check the camera username/password" if exc.code in (401, 403) else ""))
            except (urllib.error.URLError, OSError) as exc:
                raise PtzError("camera didn't answer on port %d (%s)" % (self.port, getattr(exc, "reason", exc)))
            finally:
                self.last = time.time()
        if re.match(r"^(?:E[123]|eR\d)", reply):
            raise PtzError("camera said %s: %s" % (reply, {"E1": "command not supported", "E2": "busy", "E3": "value out of range"}
                                                   .get(reply[:2], "error (in standby?)")))
        return reply

    def move(self, pan, tilt):
        p = 50 + int(round(pan * 49))
        t = 50 + int(round(tilt * 49))
        self.get("#PTS%02d%02d" % (p, t))

    def zoom(self, z):
        self.get("#Z%02d" % (50 + int(round(z * 49))))

    def focus(self, f):
        self.get("#F%02d" % (50 + 25 * f))

    def focus_auto(self):
        self.get("OAF:1", "aw_cam")

    def preset(self, n, store=False):
        if not 1 <= n <= 100:
            raise PtzError("Panasonic presets are numbered 1-100")
        self.get("#%s%02d" % ("M" if store else "R", n - 1))

    def home(self):
        self.get("#APC80008000")

    def test(self):
        reply = self.get("QID", "aw_cam")
        return "Panasonic camera answered: %s" % (reply.replace("OID:", "") or "OK")


class OnvifPtz(object):
    """ONVIF PTZ service (SOAP with a WS-Security digest login)."""
    ENV = ('<?xml version="1.0" encoding="UTF-8"?><s:Envelope xmlns:s="http://www.w3.org/2003/05/soap-envelope" '
           'xmlns:tds="http://www.onvif.org/ver10/device/wsdl" xmlns:trt="http://www.onvif.org/ver10/media/wsdl" '
           'xmlns:tptz="http://www.onvif.org/ver20/ptz/wsdl" xmlns:tt="http://www.onvif.org/ver10/schema">'
           '<s:Header>%s</s:Header><s:Body>%s</s:Body></s:Envelope>')

    def __init__(self, dev):
        self.host, self.port = dev["host"], ptz_port(dev)
        self.user, self.password = dev.get("cam_user", ""), dev.get("cam_password", "")
        self.base = "http://%s%s" % (self.host, "" if self.port == 80 else ":%d" % self.port)
        self.ptz_url = self.media_url = self.profile = None
        self.offset, self.info = 0.0, ""
        self.vel = [0.0, 0.0, 0.0]
        self.lock = threading.Lock()

    def close(self):
        pass

    def _security(self):
        if not self.user:
            return ""
        from xml.sax.saxutils import escape
        nonce = os.urandom(16)
        created = time.strftime("%Y-%m-%dT%H:%M:%S.000Z", time.gmtime(time.time() + self.offset))
        digest = base64.b64encode(hashlib.sha1(nonce + created.encode() + self.password.encode("utf-8")).digest()).decode()
        return ('<Security s:mustUnderstand="1" xmlns="http://docs.oasis-open.org/wss/2004/01/oasis-200401-wss-wssecurity-secext-1.0.xsd">'
                '<UsernameToken><Username>%s</Username><Password Type="http://docs.oasis-open.org/wss/2004/01/'
                'oasis-200401-wss-username-token-profile-1.0#PasswordDigest">%s</Password><Nonce EncodingType="http://docs.oasis-open.org/'
                'wss/2004/01/oasis-200401-wss-soap-message-security-1.0#Base64Binary">%s</Nonce><Created xmlns="http://docs.oasis-open.org/'
                'wss/2004/01/oasis-200401-wss-wssecurity-utility-1.0.xsd">%s</Created></UsernameToken></Security>'
                % (escape(self.user), digest, base64.b64encode(nonce).decode(), created))

    def soap(self, url, body, auth=True):
        import xml.etree.ElementTree as ET
        data = (self.ENV % (self._security() if auth else "", body)).encode("utf-8")
        req = urllib.request.Request(url, data=data, headers={"Content-Type": "application/soap+xml; charset=utf-8",
                                                               "User-Agent": "ShowMonitor"})
        try:
            with _cam_opener(url, self.user, self.password).open(req, timeout=3) as r:
                text = r.read(256 * 1024)
        except urllib.error.HTTPError as exc:
            text = exc.read(64 * 1024) if exc.code in (400, 500) else b""
            reason = " ".join(t.strip() for t in re.findall(r"<[^>]*Text[^>]*>([^<]+)<", text.decode("utf-8", "replace"))[:2] if t.strip())
            if exc.code in (401, 403) or re.search(r"(?i)not ?authori|sender not auth", reason):
                raise PtzError("camera rejected the ONVIF login - check the camera username/password (and that ONVIF users are set up in the camera)")
            raise PtzError("camera said: %s" % (reason or "HTTP %d" % exc.code))
        except (urllib.error.URLError, OSError) as exc:
            raise PtzError("no ONVIF answer on port %d (%s) - is ONVIF switched on in the camera?" % (self.port, getattr(exc, "reason", exc)))
        try:
            return ET.fromstring(text)
        except ET.ParseError:
            raise PtzError("the camera's ONVIF reply didn't make sense")

    @staticmethod
    def _local(tag):
        return tag.rsplit("}", 1)[-1]

    def _find(self, root, name):
        for el in root.iter():
            if self._local(el.tag) == name:
                return el
        return None

    def _fix_url(self, url):
        """Cameras often report an XAddr with another IP (NAT / VPN): keep its path, use the address we reach it on."""
        p = urlparse(url or "")
        return self.base + (p.path or "/onvif/device_service") if p.path else None

    def setup(self):
        if self.profile:
            return
        dev_url = self.base + "/onvif/device_service"
        try:
            root = self.soap(dev_url, "<tds:GetSystemDateAndTime/>", auth=False)
            utc = self._find(root, "UTCDateTime")
            if utc is not None:
                v = {self._local(e.tag): int(e.text) for e in utc.iter() if e.text and e.text.strip().isdigit()}
                cam = datetime(v["Year"], v["Month"], v["Day"], v["Hour"], v["Minute"], v["Second"])
                self.offset = (cam - datetime(*time.gmtime()[:6])).total_seconds()
        except (PtzError, KeyError, ValueError):
            pass
        root = self.soap(dev_url, "<tds:GetCapabilities><tds:Category>All</tds:Category></tds:GetCapabilities>")
        for el in root.iter():
            name = self._local(el.tag)
            if name in ("PTZ", "Media"):
                x = next((c for c in el if self._local(c.tag) == "XAddr"), None)
                if x is not None and x.text:
                    if name == "PTZ":
                        self.ptz_url = self._fix_url(x.text.strip())
                    else:
                        self.media_url = self._fix_url(x.text.strip())
        if not self.ptz_url:
            raise PtzError("this camera doesn't offer ONVIF PTZ control")
        root = self.soap(self.media_url or dev_url, "<trt:GetProfiles/>")
        profiles = [el for el in root.iter() if self._local(el.tag) == "Profiles"]
        best = next((p for p in profiles if any(self._local(c.tag) == "PTZConfiguration" for c in p)), profiles[0] if profiles else None)
        if best is None or not best.get("token"):
            raise PtzError("the camera has no ONVIF media profile to control")
        self.profile = best.get("token")

    def call(self, body):
        from xml.sax.saxutils import escape
        with self.lock:
            self.setup()
            self.soap(self.ptz_url, body % {"p": escape(self.profile)})

    def _send_vel(self):
        pan, tilt, zoom = self.vel
        if not pan and not tilt and not zoom:
            self.call("<tptz:Stop><tptz:ProfileToken>%(p)s</tptz:ProfileToken><tptz:PanTilt>true</tptz:PanTilt>"
                      "<tptz:Zoom>true</tptz:Zoom></tptz:Stop>")
        else:
            self.call('<tptz:ContinuousMove><tptz:ProfileToken>%%(p)s</tptz:ProfileToken><tptz:Velocity>'
                      '<tt:PanTilt x="%.2f" y="%.2f"/><tt:Zoom x="%.2f"/></tptz:Velocity></tptz:ContinuousMove>' % (pan, tilt, zoom))

    def move(self, pan, tilt):
        self.vel[0], self.vel[1] = pan, tilt
        self._send_vel()

    def zoom(self, z):
        self.vel[2] = z
        self._send_vel()

    def focus(self, f):
        if f:
            raise PtzError("focus isn't controlled over ONVIF here - leave the camera on auto focus")

    def focus_auto(self):
        raise PtzError("focus isn't controlled over ONVIF here - leave the camera on auto focus")

    def preset(self, n, store=False):
        self.call("<tptz:%s><tptz:ProfileToken>%%(p)s</tptz:ProfileToken><tptz:PresetToken>%d</tptz:PresetToken></tptz:%s>"
                  % ("SetPreset" if store else "GotoPreset", n, "SetPreset" if store else "GotoPreset"))

    def home(self):
        self.call("<tptz:GotoHomePosition><tptz:ProfileToken>%(p)s</tptz:ProfileToken></tptz:GotoHomePosition>")

    def test(self):
        with self.lock:
            self.setup()      # first: it reads the camera's clock, which the login depends on
            root = self.soap(self.base + "/onvif/device_service", "<tds:GetDeviceInformation/>")
            info = " ".join(filter(None, [(self._find(root, k).text or "").strip() if self._find(root, k) is not None else ""
                                          for k in ("Manufacturer", "Model")]))
        return "ONVIF camera answered%s, PTZ profile %s" % ((": " + info) if info else "", self.profile)


PTZ_DRIVERS = {"visca_ip": ViscaPtz, "visca_tcp": ViscaPtz, "visca_udp": ViscaPtz, "http_cgi": HttpCgiPtz,
               "panasonic": PanasonicPtz, "onvif": OnvifPtz}


def _q(value, step=0.05):
    """Joystick values -1..1 rounded to 5 % steps, so tiny wiggles don't flood the camera with commands."""
    try:
        v = max(-1.0, min(1.0, float(value or 0)))
    except (TypeError, ValueError):
        v = 0.0
    v = round(v / step) * step
    return 0.0 if abs(v) < 0.08 else round(v, 2)


class PtzControl(object):
    """One camera: remembers what it's doing so only changes are sent, and stops moves whose lease ran out."""
    KEYS = ("host", "ptz_proto", "ptz_port", "cam_user", "cam_password")

    def __init__(self, dev):
        self.dev = dict(dev)
        self.driver = PTZ_DRIVERS[dev["ptz_proto"]](dev)
        self.lock = threading.Lock()
        self.pan = self.tilt = self.zoom = 0.0
        self.focus = 0
        self.lease = 0.0
        self.last_stop_try = 0.0

    def key(self):
        return tuple(self.dev.get(k) for k in self.KEYS)

    def moving(self):
        return bool(self.pan or self.tilt or self.zoom or self.focus)

    def drive(self, pan, tilt, zoom, focus):
        with self.lock:
            self.lease = time.time() + PTZ_LEASE
            if (pan, tilt) != (self.pan, self.tilt):
                self.driver.move(pan, tilt)
                self.pan, self.tilt = pan, tilt
            if zoom != self.zoom:
                self.driver.zoom(zoom)
                self.zoom = zoom
            if focus != self.focus:
                self.driver.focus(focus)
                self.focus = focus

    def stop(self):
        """Stop everything - always sent, even if we think the camera is already still."""
        with self.lock:
            self.last_stop_try = time.time()
            errors = []
            for name, fn in (("pan/tilt", lambda: self.driver.move(0, 0)), ("zoom", lambda: self.driver.zoom(0)),
                             ("focus", lambda: self.driver.focus(0))):
                if name == "focus" and not self.focus:
                    continue
                try:
                    fn()
                    if name == "pan/tilt":
                        self.pan = self.tilt = 0.0
                    elif name == "zoom":
                        self.zoom = 0.0
                    else:
                        self.focus = 0
                except PtzError as exc:
                    errors.append(str(exc))
            if errors:
                raise PtzError(errors[0])


class PtzHub(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.ctl = {}
        threading.Thread(target=self._watchdog, name="ptz-watchdog", daemon=True).start()

    def get(self, dev_id):
        with self.monitor.lock:
            dev = self.monitor._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        if (dev.get("ptz_proto") or "none") == "none":
            raise ValidationError("PTZ control isn't set up for this camera (edit the device, Camera view section).")
        with self.lock:
            c = self.ctl.get(dev_id)
            if c is None or c.key() != tuple(dev.get(k) for k in PtzControl.KEYS):
                if c:
                    c.driver.close()
                c = self.ctl[dev_id] = PtzControl(dev)
            c.dev = dev
        return c

    def command(self, dev_id, data):
        """-> (ok, message). Actions: drive {pan, tilt, zoom, focus}, stop, preset {num, store}, home, focus_auto."""
        c = self.get(dev_id)
        action = str(data.get("action") or "")
        try:
            if action == "drive":
                f = data.get("focus") or 0
                c.drive(_q(data.get("pan")), _q(data.get("tilt")), _q(data.get("zoom")),
                        (1 if f > 0 else -1 if f < 0 else 0) if isinstance(f, (int, float)) else 0)
                return True, ""
            if action == "stop":
                c.stop()
                return True, "stopped"
            if action == "preset":
                try:
                    n = int(data.get("num"))
                except (TypeError, ValueError):
                    raise ValidationError("Unknown preset.")
                if not 0 <= n <= PTZ_MAX_PRESET:
                    raise ValidationError("Preset numbers go from 0 to %d." % PTZ_MAX_PRESET)
                store = bool(data.get("store"))
                label = next((p["label"] for p in c.dev.get("ptz_presets") or [] if p["num"] == n), "")
                name = "preset %d%s" % (n, (" (%s)" % label) if label else "")
                failed = None
                with c.lock:
                    if c.moving():
                        try:
                            c.driver.move(0, 0)
                            c.driver.zoom(0)
                            c.pan = c.tilt = c.zoom = 0.0
                        except PtzError:
                            pass
                    try:
                        c.driver.preset(n, store)
                    except PtzError as exc:
                        failed = exc
                if failed is not None:          # log it after letting go of the camera's lock (monitor lock never under another lock)
                    if store:
                        with self.monitor.lock:
                            self.monitor.add_event("INFO", c.dev, "PTZ: couldn't store %s - %s" % (name, failed))
                    raise failed
                if store:
                    with self.monitor.lock:
                        self.monitor.add_event("INFO", c.dev, "PTZ: current position stored as %s" % name)
                    return True, "Stored as %s" % name
                return True, "Going to %s" % name
            if action == "home":
                with c.lock:
                    c.driver.home()
                return True, "Going home"
            if action == "focus_auto":
                with c.lock:
                    c.driver.focus_auto()
                    c.focus = 0
                return True, "Auto focus on"
            raise ValidationError("Unknown PTZ action.")
        except PtzError as exc:
            return False, str(exc)
        except (ValidationError, KeyError):
            raise
        except Exception as exc:       # odd reply from the camera: report it, never break the request
            return False, "unexpected answer from the camera (%s)" % exc

    def forget(self, dev_id):
        with self.lock:
            c = self.ctl.pop(dev_id, None)
        if c:
            c.driver.close()

    def _watchdog(self):
        while True:
            time.sleep(0.2)
            with self.lock:
                ctls = list(self.ctl.values())
            now = time.time()
            for c in ctls:
                if c.moving() and now > c.lease and now - c.last_stop_try > 1.0:
                    try:
                        c.stop()       # the screen holding the joystick went quiet (closed, Wi-Fi dropped...)
                    except Exception:
                        pass           # tried again in a second; this thread must never die


def ptz_test(dev):
    """'Test PTZ' in the device form: ask the camera who it is (doesn't move it)."""
    if (dev.get("ptz_proto") or "none") == "none":
        raise ValidationError("Pick how to control the camera first.")
    drv = PTZ_DRIVERS[dev["ptz_proto"]](dev)
    started = time.time()
    try:
        return {"ok": True, "message": drv.test(), "ms": int((time.time() - started) * 1000)}
    except PtzError as exc:
        return {"ok": False, "message": str(exc)}
    except Exception as exc:       # odd reply from the camera: report it, never break the request
        return {"ok": False, "message": "unexpected answer from the camera (%s)" % exc}
    finally:
        drv.close()


# --------------------------------------------------------------------------- #
#  Audio levels: meters read from the mixer (Behringer X32 / Midas M32 over OSC)
# --------------------------------------------------------------------------- #

AUDIO_SOURCES = ("none", "x32")
X32_PORT = 10023
DAY_NAMES = ("mon", "tue", "wed", "thu", "fri", "sat", "sun")
# where each point lives in the X32 meter blocks: /meters/0 = 32 ch, 8 aux in, 8 FX returns, 16 buses, 6 matrices;
# /meters/2 = 16 buses, 6 matrices, main L, main R, mono
X32_POINTS = {"ch": (32, "m0", 0, "/ch/%02d/config/name", "Ch %d"),
              "aux": (8, "m0", 32, "/auxin/%02d/config/name", "Aux in %d"),
              "fx": (8, "m0", 40, "/fxrtn/%02d/config/name", "FX return %d"),
              "bus": (16, "m0", 48, "/bus/%02d/config/name", "Bus %d"),
              "mtx": (6, "m0", 64, "/mtx/%02d/config/name", "Matrix %d")}
X32_MAIN = {"main": ("Main L/R", "/main/st/config/name"), "mainl": ("Main L", "/main/st/config/name"),
            "mainr": ("Main R", "/main/st/config/name"), "mono": ("Mono", "/main/m/config/name")}


def audio_point_keys():
    keys = []
    for kind, (count, _b, _o, _p, _d) in X32_POINTS.items():
        keys += ["%s%d" % (kind, i) for i in range(1, count + 1)]
    return keys + list(X32_MAIN)


def parse_audio_points(raw):
    """'ch1 Main Audio L' per line (or a list of {key, label}) -> [{key, label}]."""
    if isinstance(raw, str):
        items = []
        for line in re.split(r"[\n;|]", raw):
            if not line.strip():
                continue
            m = re.match(r"^\s*(ch|aux|fx|bus|mtx|matrix|mainl|mainr|main|mono)\s*(\d{0,2})(?:\s*[:=,.)\-]\s*|\s+|$)(.*?)\s*$", line, re.I)
            if not m:
                raise ValidationError("Audio lines start with what to watch: ch1, bus3, mtx1, main... (not \"%s\")" % line.strip()[:30])
            kind, label = m.group(1).lower().replace("matrix", "mtx"), m.group(3)
            side = re.match(r"^([LR])(?:\s+(.*))?$", label, re.I) if kind == "main" else None
            if side:                                   # "main L" / "main R" = one side of the main bus
                kind, label = "main" + side.group(1).lower(), side.group(2) or ""
            items.append({"key": kind + m.group(2).lstrip("0"), "label": label})
        raw = items
    valid, out, seen = set(audio_point_keys()), [], set()
    for item in (raw or [])[:32]:
        if not isinstance(item, dict):
            continue
        key = str(item.get("key") or "").lower().strip()
        if key not in valid:
            raise ValidationError("Unknown audio point \"%s\" (use ch1-32, aux1-8, fx1-8, bus1-16, mtx1-6, main, mainl, mainr, mono)." % key)
        if key in seen:
            continue
        seen.add(key)
        out.append({"key": key, "label": str(item.get("label") or "").strip()[:30]})
    return out


def parse_audio_hours(text):
    """'09:30-17:30' or 'Tue-Sun 09:30-17:30', several separated by ; -> [(days, start_min, end_min)]."""
    rules = []
    for part in re.split(r"[;\n]+", text or ""):
        part = part.strip()
        if not part:
            continue
        m = re.fullmatch(r"(?:([A-Za-z]{3})[a-z]*(?:\s*-\s*([A-Za-z]{3})[a-z]*)?\s+)?(\d{1,2})[:.](\d{2})\s*-\s*(\d{1,2})[:.](\d{2})", part)
        days = set(range(7))
        if m and m.group(1):
            try:
                d1 = DAY_NAMES.index(m.group(1).lower())
                d2 = DAY_NAMES.index(m.group(2).lower()) if m.group(2) else d1
            except ValueError:
                m = None
            else:
                days = set((d1 + i) % 7 for i in range((d2 - d1) % 7 + 1))
        if not m or int(m.group(3)) > 23 or int(m.group(5)) > 24 or int(m.group(4)) > 59 or int(m.group(6)) > 59:
            raise ValidationError("Alarm hours look like 09:30-17:30 or Tue-Sun 09:30-17:30 (several separated by ;).")
        rules.append((days, int(m.group(3)) * 60 + int(m.group(4)), int(m.group(5)) * 60 + int(m.group(6))))
    return rules


SELF_POWER_GRACE = 300      # s after a "Should be on" window opens before an off self-powered device is a problem (boot time)


def self_power_may_be_off(dev, now=None):
    """A device that switches on / off by itself (a timer, the venue: Boss 21 Oct 2026, Osaka's media servers) may be off now:
    no "Should be on" window, outside it, or in its first 5 minutes."""
    if not dev.get("self_power"):
        return False
    hours = str(dev.get("on_hours") or "").strip()
    if not hours:
        return True
    now = now or datetime.now()
    return not audio_hours_now(hours, now) or not audio_hours_now(hours, now - timedelta(seconds=SELF_POWER_GRACE))


def normalize_link(text):
    """Another Show Monitor's address as typed ("192.168.60.151", "192.168.60.151:8765", "http://…") -> "http://host:port/"."""
    t = str(text or "").strip()
    if not t:
        raise ValidationError("Type the other Show Monitor's address, e.g. 192.168.60.151:8765")
    if "://" not in t:
        t = "http://" + t
    u = urlparse(t)
    host = u.hostname or ""
    if u.scheme not in ("http", "https") or not re.fullmatch(r"[A-Za-z0-9.\-]{1,253}|[0-9A-Fa-f:]{2,39}", host):
        raise ValidationError("That isn't an address: type it like 192.168.60.151:8765 (or http://name:8765).")
    try:
        port = u.port or (443 if u.scheme == "https" else 8765)
    except ValueError:
        raise ValidationError("The port after the ':' must be a number (Show Monitor uses 8765).")
    return "%s://%s:%d/" % (u.scheme, "[%s]" % host if ":" in host else host, port)


def clean_connections(items):
    """Other Show Monitors this computer connects to (machine level, like updates): [{name, url, last}] <= 20, newest first."""
    out, seen = [], set()
    for x in (items or [])[:40]:
        if not isinstance(x, dict):
            continue
        try:
            url = normalize_link(x.get("url"))
        except ValidationError:
            continue
        if url in seen:
            continue
        seen.add(url)
        try:
            last = float(x.get("last") or 0)
        except (TypeError, ValueError):
            last = 0.0
        out.append({"name": str(x.get("name") or "").strip()[:60] or urlparse(url).hostname, "url": url, "last": last})
    return sorted(out, key=lambda c: -c["last"])[:20]


def probe_link(url, timeout=4.0):
    """Does a Show Monitor answer there? -> {ok, show_name, version, devices, problems} or {ok: False, error}."""
    try:
        req = urllib.request.Request(url + "api/state", headers={"User-Agent": "ShowMonitor/" + APP_VERSION})
        data = json.loads(urllib.request.urlopen(req, timeout=timeout).read())
        devs = data.get("devices") or []
        return {"ok": True, "show_name": str(data.get("show_name") or ""), "version": str(data.get("version") or ""), "devices": len(devs),
                "problems": len([d for d in devs if d.get("state") in ("down", "nosignal")])}
    except (ValueError, KeyError, AttributeError):
        return {"ok": False, "error": "something answers there, but it isn't a Show Monitor"}
    except Exception as exc:
        why = str(getattr(exc, "reason", "") or exc)
        return {"ok": False, "error": "no answer (%s) - is the VPN on and the address right?" % why[:80]}


def audio_hours_now(text, now=None):
    try:
        rules = parse_audio_hours(text)
    except ValidationError:
        return True
    if not rules:
        return True
    now = now or datetime.now()
    wd, mins = now.weekday(), now.hour * 60 + now.minute
    for days, start, end in rules:
        if start <= end:
            if wd in days and start <= mins < end:
                return True
        elif (wd in days and mins >= start) or ((wd - 1) % 7 in days and mins < end):   # over midnight
            return True
    return False


def _osc(addr, *args):
    pad = lambda b: b + b"\0" * (4 - len(b) % 4)
    tags = "," + "".join("s" if isinstance(a, str) else "i" for a in args)
    out = pad(addr.encode()) + pad(tags.encode())
    for a in args:
        out += pad(a.encode()) if isinstance(a, str) else struct.pack(">i", a)
    return out


def _osc_parse(data):
    """-> (address, [args]) for the string / int / float / blob messages an X32 sends."""
    def text(i):
        end = data.index(b"\0", i)
        return data[i:end].decode("latin-1"), (end + 4) & ~3
    addr, i = text(0)
    tags, i = text(i) if i < len(data) else (",", i)
    args = []
    for t in tags[1:]:
        if t == "s":
            v, i = text(i)
        elif t == "i":
            v, i = struct.unpack(">i", data[i:i + 4])[0], i + 4
        elif t == "f":
            v, i = struct.unpack(">f", data[i:i + 4])[0], i + 4
        elif t == "b":
            n = struct.unpack(">i", data[i:i + 4])[0]
            v, i = data[i + 4:i + 4 + n], (i + 4 + n + 3) & ~3
        else:
            break
        args.append(v)
    return addr, args


class X32Meters(object):
    """Keeps the meters of one X32 / M32 coming in (the desk stops sending them 10 s after each request)."""

    def __init__(self, host, port=X32_PORT):
        self.host, self.port = host, int(port or X32_PORT)
        self.blocks, self.frame_at, self.names, self.error = {}, 0.0, {}, ""
        self.model, self.last_use = "", time.time()
        self.closed = False
        self.name_paths = {}
        for kind, (count, _b, _o, path, _d) in X32_POINTS.items():
            for i in range(1, count + 1):
                self.name_paths[path % i] = [kind + str(i)]
        self.name_paths["/main/st/config/name"] = ["main", "mainl", "mainr"]
        self.name_paths["/main/m/config/name"] = ["mono"]
        threading.Thread(target=self._run, name="x32-meters", daemon=True).start()

    def close(self):
        self.closed = True

    def live(self):
        return time.time() - self.frame_at < 5

    def db(self, key):
        """Current level in dBFS (-128 = nothing), or None if no meters are coming in."""
        if not self.live():
            return None
        if key in X32_MAIN:
            m2 = self.blocks.get("m2") or ()
            vals = {"mainl": m2[22:23], "mainr": m2[23:24], "main": m2[22:24], "mono": m2[24:25]}[key]
        else:
            kind, n = re.match(r"([a-z]+)(\d+)", key).groups()
            _c, block, offset, _p, _d = X32_POINTS[kind]
            vals = (self.blocks.get(block) or ())[offset + int(n) - 1:offset + int(n)]
        if not vals:
            return None
        v = max(vals)
        return max(-128.0, min(10.0, 20 * math.log10(v))) if v > 4e-7 else -128.0

    def name(self, key):
        n = self.names.get(key, "")
        if n and key in ("mainl", "mainr"):
            return n + (" L" if key == "mainl" else " R")
        return n

    def default_name(self, key):
        if key in X32_MAIN:
            return X32_MAIN[key][0]
        kind, n = re.match(r"([a-z]+)(\d+)", key).groups()
        return X32_POINTS[kind][4] % int(n)

    def _run(self):
        sock, next_sub, next_names = None, 0.0, 0.0
        while not self.closed:
            try:
                if sock is None:
                    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    sock.connect((self.host, self.port))
                    sock.settimeout(0.5)
                    sock.send(_osc("/info"))
                now = time.time()
                if now >= next_sub:
                    sock.send(_osc("/meters", "/meters/0"))
                    sock.send(_osc("/meters", "/meters/2"))
                    next_sub = now + 8
                    if not self.live() and self.frame_at == 0 and now - self.last_use > 3:
                        self.error = "no answer from a mixer at %s (UDP %d) - is that the X32 / M32's IP? For a Dante box, set Mixer IP to the desk" % (self.host, self.port)
                if now >= next_names:      # names: a few at a time (a burst loses replies), missing ones asked again
                    missing = [pth for pth, keys in self.name_paths.items() if keys[0] not in self.names]
                    queue = list(self.name_paths) if now - getattr(self, "_names_full", 0) > 60 else missing
                    if queue is self.name_paths or len(queue) == len(self.name_paths):
                        self._names_full = now
                    self._name_queue = queue
                    next_names = now + (5 if missing else 60)
                for path in getattr(self, "_name_queue", [])[:8]:
                    sock.send(_osc(path))
                self._name_queue = getattr(self, "_name_queue", [])[8:]
                self._handle(sock.recv(8192))
            except socket.timeout:
                if self.frame_at and not self.live():
                    self.error = "the mixer stopped sending meters"
            except (OSError, ValueError, struct.error, IndexError):
                self.error = "no answer from a mixer at %s (UDP %d) - is that the X32 / M32's IP? For a Dante box, set Mixer IP to the desk" % (self.host, self.port)
                if sock is not None:
                    try:
                        sock.close()
                    except OSError:
                        pass
                sock, next_sub, next_names = None, 0.0, 0.0
                time.sleep(2)
        if sock is not None:
            try:
                sock.close()
            except OSError:
                pass

    def _handle(self, data):
        addr, args = _osc_parse(data)
        if addr in ("/meters/0", "/meters/2") and args and isinstance(args[0], bytes) and len(args[0]) >= 4:
            blob = args[0]
            n = struct.unpack("<i", blob[:4])[0]
            if 0 < n <= (len(blob) - 4) // 4:
                self.blocks["m0" if addr == "/meters/0" else "m2"] = struct.unpack("<%df" % n, blob[4:4 + 4 * n])
                self.frame_at, self.error = time.time(), ""
        elif addr in self.name_paths and args and isinstance(args[0], str):
            for key in self.name_paths[addr]:
                self.names[key] = args[0].strip()
        elif addr == "/info" and len(args) >= 3:
            self.model = "%s %s" % (args[2], args[3] if len(args) > 3 else "")


class AudioHub(object):
    """Reads the meters of every mixer in the device list and turns them into NO AUDIO / too loud states."""

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.readers = {}
        self.quiet_since, self.loud_since = {}, {}
        threading.Thread(target=self._loop, name="audio", daemon=True).start()

    def reader(self, host, port, create=True):
        key = (host, int(port or X32_PORT))
        with self.lock:
            r = self.readers.get(key)
            if (r is None or r.closed) and create:
                r = self.readers[key] = X32Meters(host, key[1])
            if r is not None:
                r.last_use = time.time() if create else r.last_use
        return r

    def points(self, dev, rdr):
        out = []
        for p in dev.get("audio_points") or []:
            db = rdr.db(p["key"]) if rdr else None
            out.append({"key": p["key"], "name": p.get("label") or (rdr.name(p["key"]) if rdr else "") or
                        (rdr.default_name(p["key"]) if rdr else p["key"]), "db": None if db is None else round(db, 1)})
        return out

    def _loop(self):
        while True:
            time.sleep(0.5)
            try:
                self.tick()
            except Exception as exc:          # this thread must never die
                safe_print("audio: %s" % exc)

    def tick(self):
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and (d.get("audio_src") or "none") != "none"]
        used = set()
        for d in devs:
            rdr = self.reader(d.get("audio_host") or d["host"], d.get("audio_port"))
            used.add((rdr.host, rdr.port))
            self.evaluate(d, rdr)
        with self.lock:
            for key, r in list(self.readers.items()):
                if key not in used and time.time() - r.last_use > 30:     # e.g. a "Find channels" from the device form
                    r.close()
                    del self.readers[key]

    def evaluate(self, d, rdr):
        now, t = time.time(), now_ts()
        silence_db, silence_s = d.get("audio_silence_db", -60), d.get("audio_silence_s", 10)
        loud_db, loud_s = d.get("audio_loud_db"), d.get("audio_loud_s", 3)
        points, silent, loud = self.points(d, rdr), [], []
        for p in points:
            k = (d["id"], p["key"])
            p["state"] = "ok"
            if p["db"] is None:
                self.quiet_since.pop(k, None)
                self.loud_since.pop(k, None)
                p["state"] = "na"
                continue
            if p["db"] < silence_db:
                self.quiet_since.setdefault(k, now)
            else:
                self.quiet_since.pop(k, None)
            if loud_db is not None and p["db"] > loud_db:
                self.loud_since.setdefault(k, now)
            else:
                self.loud_since.pop(k, None)
            if k in self.quiet_since and now - self.quiet_since[k] >= silence_s:
                p["state"] = "silent"
                silent.append(p["name"])
            elif k in self.loud_since and now - self.loud_since[k] >= loud_s:
                p["state"] = "loud"
                loud.append(p["name"])
        hours = audio_hours_now(d.get("audio_hours"))
        armed = hours and d.get("power_expect") != "off"
        if not rdr.live():
            new, text = "na", rdr.error or "waiting for meters from the mixer..."
        elif silent and armed:
            new, text = "silent", "NO AUDIO: " + ", ".join(silent)
        elif loud and armed:
            new, text = "loud", "too loud: " + ", ".join(loud)
        else:
            new, text = "ok", "" if armed else ("audio alarms off outside " + d.get("audio_hours") if not hours else "audio alarms off (switched off)")
        with self.m.lock:
            rt = self.m.runtime.get(d["id"])
            real = self.m._find(d["id"])
            if rt is None or real is None:
                return
            rt.aud_points, rt.aud_live, rt.aud_text, rt.aud_armed = points, rdr.live(), text, armed
            rt.aud_model = rdr.model.strip()
            old = rt.aud_state
            if new == old:
                return
            if new == "silent":
                rt.aud_acked = self.m._ack_kept(real["id"], "aud")
                self.m.add_event("NOSIG", real, "%s (below %g dB for %d s)" % (text, silence_db, silence_s))
            elif old == "silent":
                self.m.add_event("SIGOK", real, "audio back (after %s)" % fmt_duration(t - (rt.aud_since or t)))
            if new == "loud":
                self.m.add_event("INFO", real, "%s (above %g dB for %d s)" % (text, loud_db, loud_s))
            if new == "na" and old in ("ok", "silent", "loud"):
                self.m.add_event("INFO", real, "audio meters stopped - %s" % text)
            rt.aud_state, rt.aud_since = new, t

    def scan(self, host, port):
        """'Find channels' in the device form: every point on the desk with its name and level."""
        rdr = self.reader(host, port)
        deadline, want = time.time() + 7, len(audio_point_keys())
        while time.time() < deadline and not (rdr.live() and len(rdr.names) >= want):
            time.sleep(0.1)
        if not rdr.live():
            return {"ok": False, "error": rdr.error or "no meters from %s - is that the X32 / M32's IP, and is it on?" % host}
        pts = []
        for key in audio_point_keys():
            if key in ("mainl", "mainr"):
                continue
            db = rdr.db(key)
            pts.append({"key": key, "name": rdr.name(key), "default": rdr.default_name(key), "db": None if db is None else round(db, 1)})
        return {"ok": True, "model": rdr.model.strip(), "points": pts}


# --------------------------------------------------------------------------- #
#  PC stats: CPU / GPU / RAM / temperatures from the Show Monitor Agent on each computer
# --------------------------------------------------------------------------- #

AGENT_PORT = 8770
SM_PORT = [8765]          # our own port, told to agents so they can fetch updates from us


def short_gpu(name):
    n = re.sub(r"\((?:R|TM)\)|NVIDIA |GeForce |Laptop GPU|Graphics|AMD |Radeon\(TM\) ", "", name or "", flags=re.I)
    return re.sub(r"\s+", " ", n).strip() or "GPU"


WATCH_GRACE = 30        # a program / screen must be missing this long before the card says so (restarts, input switching)


def proc_key(name):
    """'Resolume Arena.exe' / 'arena' -> comparable form (lower case, no .exe)."""
    n = str(name or "").strip().lower()
    return n[:-4] if n.endswith(".exe") else n


class StatsHub(object):
    """Looks for a Show Monitor Agent on every device in the list (once a minute) and reads the ones it finds every 10 s."""
    POLL, PROBE = 10, 60

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.due, self.found, self.fails, self.busy, self.busy_since = {}, {}, {}, set(), {}
        self.watch_since = {}
        self.pool = ThreadPoolExecutor(max_workers=8)
        threading.Thread(target=self._loop, name="pc-stats", daemon=True).start()

    def _loop(self):
        while True:
            time.sleep(1)
            try:
                now = time.time()
                with self.m.lock:
                    devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and d.get("stats", "auto") != "off"]
                for d in devs:
                    with self.lock:
                        if d["id"] in self.busy or self.due.get(d["id"], 0) > now:
                            continue
                        self.busy.add(d["id"])
                    self.pool.submit(self._check, d)
            except Exception as exc:          # this thread must never die
                safe_print("pc stats: %s" % exc)

    def fetch(self, host, port, timeout=6):
        url = "http://%s:%d/stats" % (host, port)
        req = urllib.request.Request(url, headers={"User-Agent": "ShowMonitor", "X-Show-Monitor-Port": str(SM_PORT[0])})
        with _HTTP_OPENER.open(req, timeout=timeout) as r:
            data = json.loads(r.read(512 * 1024).decode("utf-8", "replace"))
        if not isinstance(data, dict) or data.get("agent") != "ShowMonitorAgent":
            raise ValueError("not a Show Monitor Agent")
        cpu = data.get("cpu")
        if data.get("temps_from") == "board sensor" and isinstance(cpu, dict) and cpu.get("temp") is not None:
            # Windows agents up to 1.2 sent the ACPI thermal zone as the CPU temperature: a board sensor, often a fixed
            # value (27.9 C at idle and at 89 % load on the office laptop). Show it as the board, not the CPU (no HOT on it).
            data["board_temp"], cpu["temp"], data["temps_from"] = cpu["temp"], None, ""
        return data

    def _check(self, d):
        dev_id, port = d["id"], int(d.get("stats_port") or AGENT_PORT)
        try:
            if not self.found.get(dev_id):     # not known yet: is anything listening on the agent port at all?
                try:
                    socket.create_connection((d["host"], port), timeout=0.8).close()
                except OSError:
                    self.due[dev_id] = time.time() + self.PROBE
                    return
            data = self.fetch(d["host"], port)
            self.found[dev_id], self.fails[dev_id] = True, 0
            self.due[dev_id] = time.time() + self.POLL
            self.apply(dev_id, data)
        except Exception:
            self.fails[dev_id] = self.fails.get(dev_id, 0) + 1
            if self.fails[dev_id] >= 3:
                self.found[dev_id] = False     # back to looking once a minute; the card says the agent stopped answering
            self.due[dev_id] = time.time() + (self.POLL if self.found.get(dev_id) else self.PROBE)
        finally:
            with self.lock:
                self.busy.discard(dev_id)

    def apply(self, dev_id, data):
        now = time.time()
        with self.m.lock:
            dev, rt = self.m._find(dev_id), self.m.runtime.get(dev_id)
            if dev is None or rt is None:
                return
            hot_c, busy_pct = self.m.settings.get("hot_c", 85), self.m.settings.get("busy_pct", 95)
            cpu, ram = data.get("cpu") or {}, data.get("ram") or {}
            gpus = [g for g in data.get("gpus") or [] if isinstance(g, dict)]
            problems = []
            temps = [("CPU", cpu.get("temp"))] + [(short_gpu(g.get("name")) if len(gpus) > 1 else "GPU", g.get("temp")) for g in gpus]
            was_hot = "running hot" in (rt.stats_warn or "")
            limit = hot_c - 5 if was_hot else hot_c      # once hot, stay "hot" until 5 °C below the limit (no on / off flapping at 84-85)
            hot = ["%s %.0f °C" % (n, t) for n, t in temps if isinstance(t, (int, float)) and t >= limit]
            if hot:
                problems.append("running hot: " + ", ".join(hot))
            use = cpu.get("usage")
            if isinstance(use, (int, float)) and use >= (busy_pct - 10 if "CPU at" in (rt.stats_warn or "") else busy_pct):
                self.busy_since.setdefault(dev_id, now)
                if now - self.busy_since[dev_id] >= 30:
                    problems.append("CPU at %.0f %% for %s" % (use, fmt_duration(now - self.busy_since[dev_id])))
            else:
                self.busy_since.pop(dev_id, None)
            if isinstance(ram.get("usage"), (int, float)) and ram["usage"] >= 95:
                problems.append("RAM %.0f %% full" % ram["usage"])
            for disk in data.get("disks") or []:
                if disk.get("total_gb") and disk.get("free_gb") is not None and disk["free_gb"] < max(2.0, disk["total_gb"] * 0.05):
                    problems.append("disk %s almost full (%.0f GB free)" % (disk.get("name", ""), disk["free_gb"]))
            text = "; ".join(problems)
            old = rt.stats_warn
            rt.stats, rt.stats_at, rt.stats_warn = data, now, text
            self.watch(dev, rt, data, now)
            if text and not old:
                self.m.add_event("INFO", dev, "PC " + text)
            elif old and not text:
                t = cpu.get("temp")
                self.m.add_event("INFO", dev, "PC back to normal (CPU %s%s)" % ("%.0f %%" % use if isinstance(use, (int, float)) else "?",
                                                                               ", %.0f °C" % t if isinstance(t, (int, float)) else ""))

    def watch(self, dev, rt, data, now):
        """Programs that must be running and screens that must be connected (when the agent reports them)."""
        want_procs, want_screens = dev.get("watch_procs") or [], int(dev.get("watch_displays") or 0)
        if not want_procs and not want_screens:
            rt.watch_state, rt.watch_items, rt.watch_text = "na", [], ""
            return
        running = set(proc_key(p) for p in data.get("procs") or []) if isinstance(data.get("procs"), list) else None
        screens = data.get("displays") if isinstance(data.get("displays"), list) else None
        items, stopped, short = [], [], ""
        for p in want_procs:
            ok = None if running is None else proc_key(p) in running
            items.append({"kind": "program", "name": p, "ok": ok})
            if ok is False:
                stopped.append(p)
        if want_screens:
            have = None if screens is None else len(screens)
            items.append({"kind": "screens", "name": "Screens", "ok": None if have is None else have >= want_screens,
                          "have": have, "want": want_screens, "list": [("%s (%s)" % (x.get("name"), x.get("port"))) for x in screens or []]})
            if have is not None and have < want_screens:
                short = "%d of %d screen%s connected" % (have, want_screens, "" if want_screens == 1 else "s")
        rt.watch_items = items
        if running is None and screens is None:
            rt.watch_state, rt.watch_text = "na", "update the Show Monitor Agent on this PC to watch programs and screens"
            return
        bad = bool(stopped or short)
        armed = dev.get("power_expect") != "off" and not (rt.power_grace_until and now_ts() < rt.power_grace_until)
        if bad and armed:
            self.watch_since.setdefault(dev["id"], now)
        else:
            self.watch_since.pop(dev["id"], None)
        new = "bad" if bad and armed and now - self.watch_since.get(dev["id"], now) >= WATCH_GRACE else "ok"
        parts = (["PROGRAM STOPPED: " + ", ".join(stopped)] if stopped else []) + (["SCREEN MISSING: " + short] if short else [])
        text = "; ".join(parts)
        if new == "bad" and rt.watch_state != "bad":
            rt.watch_since = now_ts()
            self.m.add_event("NOSIG", dev, text)
        elif new == "ok" and rt.watch_state == "bad":
            self.m.add_event("SIGOK", dev, "programs and screens OK again (after %s)" % fmt_duration(now_ts() - (rt.watch_since or now_ts())))
        elif new == "bad" and text != rt.watch_text:
            self.m.add_event("INFO", dev, "still not right: " + text)
        rt.watch_state = new
        rt.watch_text = text if new == "bad" else ("" if not bad else text + " (checking...)")

    def probe_now(self, host, port):
        """'Check now' in the device form."""
        try:
            data = self.fetch(host, int(port or AGENT_PORT), timeout=8)
        except (OSError, ValueError) as exc:
            return {"ok": False, "error": "no Show Monitor Agent answering on %s port %s (%s). Install it on that computer: see README, PC stats."
                    % (host, port or AGENT_PORT, getattr(exc, "reason", exc))}
        return {"ok": True, "stats": data}


# --------------------------------------------------------------------------- #
#  Network switches over SNMP v2c (read-only): ports, speed, errors, PoE, which device is on which port
# --------------------------------------------------------------------------- #

SNMP_PORT = 161
OID_SYS = {"descr": "1.3.6.1.2.1.1.1.0", "uptime": "1.3.6.1.2.1.1.3.0", "name": "1.3.6.1.2.1.1.5.0"}
OID_IF = {"descr": "1.3.6.1.2.1.2.2.1.2", "type": "1.3.6.1.2.1.2.2.1.3", "admin": "1.3.6.1.2.1.2.2.1.7", "oper": "1.3.6.1.2.1.2.2.1.8",
          "in_err": "1.3.6.1.2.1.2.2.1.14", "out_err": "1.3.6.1.2.1.2.2.1.20", "name": "1.3.6.1.2.1.31.1.1.1.1",
          "in_oct": "1.3.6.1.2.1.31.1.1.1.6", "out_oct": "1.3.6.1.2.1.31.1.1.1.10", "speed": "1.3.6.1.2.1.31.1.1.1.15",
          "alias": "1.3.6.1.2.1.31.1.1.1.18"}
OID_POE = "1.3.6.1.2.1.105.1.1.1.6"          # pethPsePortDetectionStatus.<group>.<port>
OID_BRIDGE_PORT = "1.3.6.1.2.1.17.1.4.1.2"   # dot1dBasePortIfIndex.<bridge port> -> ifIndex
OID_FDB = "1.3.6.1.2.1.17.4.3.1.2"           # dot1dTpFdbPort.<mac 6 numbers> -> bridge port
OID_QFDB = "1.3.6.1.2.1.17.7.1.2.2.1.2"      # dot1qTpFdbPort.<vlan>.<mac 6 numbers> -> bridge port
ETHER_TYPES = (6, 62, 69, 117)               # ethernetCsmacd, fastEther, fastEtherFX, gigabitEthernet
POE_STATES = {1: "off", 2: "searching", 3: "on", 4: "fault", 5: "test", 6: "fault"}


class SnmpError(Exception):
    pass


def _ber_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _ber(tag, payload):
    return bytes([tag]) + _ber_len(len(payload)) + payload


def _ber_int(v):
    return _ber(0x02, int(v).to_bytes(max(1, (int(v).bit_length() + 8) // 8), "big", signed=True))


def _ber_oid(oid):
    arcs = [int(x) for x in oid.strip(".").split(".")]
    out = bytearray([40 * arcs[0] + arcs[1]])
    for a in arcs[2:]:
        chunk = [a & 0x7F]
        a >>= 7
        while a:
            chunk.append(0x80 | (a & 0x7F))
            a >>= 7
        out += bytes(reversed(chunk))
    return _ber(0x06, bytes(out))


def _ber_read(data, i):
    """-> (tag, value bytes, next index)"""
    tag = data[i]
    n = data[i + 1]
    i += 2
    if n & 0x80:
        k = n & 0x7F
        n = int.from_bytes(data[i:i + k], "big")
        i += k
    return tag, data[i:i + n], i + n


def _oid_str(b):
    arcs = [b[0] // 40, b[0] % 40]
    v = 0
    for x in b[1:]:
        v = (v << 7) | (x & 0x7F)
        if not x & 0x80:
            arcs.append(v)
            v = 0
    return ".".join(str(a) for a in arcs)


def _snmp_value(tag, v):
    if tag == 0x02:
        return int.from_bytes(v, "big", signed=True)
    if tag in (0x41, 0x42, 0x43, 0x46):          # Counter32, Gauge32, TimeTicks, Counter64
        return int.from_bytes(v, "big")
    if tag == 0x04:
        return v
    if tag == 0x06:
        return _oid_str(v)
    if tag == 0x40:
        return ".".join(str(x) for x in v)
    return None                                    # NULL, noSuchObject, noSuchInstance, endOfMibView


def snmp_message(community, pdu_tag, request_id, varbind_oids, non_rep=0, max_rep=0):
    vbs = b"".join(_ber(0x30, _ber_oid(o) + b"\x05\x00") for o in varbind_oids)
    pdu = _ber(pdu_tag, _ber_int(request_id) + _ber_int(non_rep) + _ber_int(max_rep) + _ber(0x30, vbs))
    return _ber(0x30, _ber_int(1) + _ber(0x04, community.encode("latin-1", "replace")) + pdu)


def snmp_parse(data):
    """-> (request_id, error_status, [(oid, tag, value)])"""
    _t, msg, _ = _ber_read(data, 0)
    i = 0
    _t, _ver, i = _ber_read(msg, i)
    _t, _comm, i = _ber_read(msg, i)
    _pt, pdu, _ = _ber_read(msg, i)
    j = 0
    _t, rid, j = _ber_read(pdu, j)
    _t, err, j = _ber_read(pdu, j)
    _t, _idx, j = _ber_read(pdu, j)
    _t, vbl, j = _ber_read(pdu, j)
    out, k = [], 0
    while k < len(vbl):
        _t, vb, k = _ber_read(vbl, k)
        _t, oid, m = _ber_read(vb, 0)
        tag, val, _ = _ber_read(vb, m)
        out.append((_oid_str(oid), tag, _snmp_value(tag, val)))
    return int.from_bytes(rid, "big", signed=True), int.from_bytes(err, "big"), out


class SnmpClient(object):
    """SNMP v2c, read-only: get + bulk walk."""

    def __init__(self, host, community="public", port=SNMP_PORT, timeout=2.0, retries=1):
        self.host, self.community, self.port = host, community or "public", int(port or SNMP_PORT)
        self.timeout, self.retries, self.rid = timeout, retries, int(time.time()) & 0x7FFF

    def _ask(self, tag, oids, max_rep=0):
        self.rid = (self.rid + 1) & 0x7FFFFFFF
        msg = snmp_message(self.community, tag, self.rid, oids, 0, max_rep)
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.settimeout(self.timeout)
        try:
            for _attempt in range(self.retries + 1):
                try:
                    sock.sendto(msg, (self.host, self.port))
                    while True:
                        data, _a = sock.recvfrom(65535)
                        rid, err, vbs = snmp_parse(data)
                        if rid == self.rid:
                            if err:
                                raise SnmpError("the switch answered with SNMP error %d" % err)
                            return vbs
                except socket.timeout:
                    continue
                except ConnectionResetError:
                    raise SnmpError("nothing answers SNMP on %s port %d (switched off in the switch?)" % (self.host, self.port))
        finally:
            sock.close()
        raise SnmpError("no SNMP answer from %s - is SNMP on in the switch, and is the community right?" % self.host)

    def get(self, oids):
        return {o: v for o, t, v in self._ask(0xA0, list(oids)) if t not in (0x80, 0x81, 0x82)}

    def walk(self, base, limit=4000):
        out, cur = {}, base
        while len(out) < limit:
            vbs = self._ask(0xA5, [cur], max_rep=25)
            if not vbs:
                break
            for oid, tag, val in vbs:
                if tag == 0x82 or not oid.startswith(base + "."):
                    return out
                out[oid[len(base) + 1:]] = val
                cur = oid
            if cur == vbs[-1][0] and len(vbs) < 25:
                break
        return out


def _text(v):
    return v.decode("utf-8", "replace").strip("\x00 ").strip() if isinstance(v, bytes) else ("" if v is None else str(v))


def switch_poll(client, want_fdb=True):
    """One read of a switch -> {sys, ports {ifIndex: {...}}, fdb {mac: ifIndex}, at}."""
    sysv = client.get(OID_SYS.values())
    sysinfo = {k: _text(sysv.get(o)) if k != "uptime" else sysv.get(o) for k, o in OID_SYS.items()}
    cols = {k: client.walk(o) for k, o in OID_IF.items()}
    ports = {}
    for idx, t in cols["type"].items():
        if t not in ETHER_TYPES or "." in idx:
            continue
        ports[int(idx)] = {"index": int(idx), "name": _text(cols["name"].get(idx)) or _text(cols["descr"].get(idx)) or "port %s" % idx,
                           "alias": _text(cols["alias"].get(idx)), "oper": {1: "up", 2: "down"}.get(cols["oper"].get(idx), "other"),
                           "admin": {1: "up", 2: "off"}.get(cols["admin"].get(idx), "?"), "speed": cols["speed"].get(idx) or 0,
                           "in_err": cols["in_err"].get(idx), "out_err": cols["out_err"].get(idx),
                           "in_oct": cols["in_oct"].get(idx), "out_oct": cols["out_oct"].get(idx), "poe": None}
    try:                                           # PoE: <group>.<port> -> the n-th physical port of that unit
        poe = client.walk(OID_POE)
    except SnmpError:
        poe = {}
    order = sorted(ports)
    for key, val in poe.items():
        try:
            _g, p = (int(x) for x in key.split(".")[:2])
        except ValueError:
            continue
        if 1 <= p <= len(order):
            ports[order[p - 1]]["poe"] = POE_STATES.get(val, "?")
    fdb = {}
    if want_fdb:
        try:
            bridge = {int(k): v for k, v in client.walk(OID_BRIDGE_PORT).items() if "." not in k}
            raw = client.walk(OID_QFDB) or {}
            items = [(k.split(".")[1:], v) for k, v in raw.items()] if raw else [(k.split("."), v) for k, v in client.walk(OID_FDB).items()]
            for arcs, bport in items:
                if len(arcs) == 6 and bport in bridge:
                    fdb[":".join("%02X" % int(a) for a in arcs)] = bridge[bport]
        except (SnmpError, ValueError):
            pass
    return {"sys": sysinfo, "ports": ports, "fdb": fdb, "at": time.time()}


def snmp_test(dev):
    """'Test SNMP' in the device form."""
    try:
        c = SnmpClient(dev["host"], dev.get("snmp_community") or "public", dev.get("snmp_port"), timeout=2.5)
        r = switch_poll(c, want_fdb=True)
    except (SnmpError, OSError, ValueError, IndexError) as exc:
        return {"ok": False, "message": str(exc) if isinstance(exc, SnmpError) else "the answer didn't make sense (%s)" % exc}
    p = r["ports"].values()
    return {"ok": True, "message": "%s: %d ports (%d up), %d MAC addresses seen%s" % (
        r["sys"]["name"] or dev["host"], len(r["ports"]), sum(1 for x in p if x["oper"] == "up"), len(r["fdb"]),
        ", PoE" if any(x["poe"] for x in p) else ""), "descr": r["sys"]["descr"][:200]}


def fmt_bps(bps):
    if bps is None:
        return ""
    for unit, n in (("Gb/s", 1e9), ("Mb/s", 1e6), ("kb/s", 1e3)):
        if bps >= n:
            return "%.1f %s" % (bps / n, unit)
    return "%d b/s" % bps


class SwitchHub(object):
    """Reads every switch with SNMP on (ports every 15 s, address table every 2 min) and works out who is on which port."""
    POLL, FDB_EVERY = 15, 120

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.data, self.prev, self.next, self.fdb_at, self.busy = {}, {}, {}, {}, set()
        self.port_of = {}                # device id -> (switch id, ifIndex)
        self.err_hist = {}               # (switch id, ifIndex) -> deque of (t, total errors)
        self.err_logged, self.oper_seen, self.arp, self.arp_at = {}, {}, {}, 0.0
        self.pool = ThreadPoolExecutor(max_workers=4)
        threading.Thread(target=self._loop, name="switches", daemon=True).start()

    def _loop(self):
        while True:
            time.sleep(1)
            try:
                now = time.time()
                with self.m.lock:
                    sws = [dict(d) for d in self.m.devices if d.get("enabled", True) and d.get("snmp", "off") != "off"]
                for d in sws:
                    with self.lock:
                        if d["id"] in self.busy or self.next.get(d["id"], 0) > now:
                            continue
                        self.busy.add(d["id"])
                    self.pool.submit(self._poll, d)
                if now - self.arp_at > 60:
                    self.arp_at = now
                    try:
                        self.arp = {ip: mac.upper() for ip, mac in read_arp_table().items()}
                    except Exception:
                        pass
                self._map()
            except Exception as exc:        # this thread must never die
                safe_print("switches: %s" % exc)

    def _poll(self, d):
        sid = d["id"]
        try:
            want_fdb = time.time() - self.fdb_at.get(sid, 0) > self.FDB_EVERY
            c = SnmpClient(d["host"], d.get("snmp_community") or "public", d.get("snmp_port"))
            r = switch_poll(c, want_fdb)
            old = self.data.get(sid)
            if not want_fdb and old:
                r["fdb"] = old.get("fdb", {})
            else:
                self.fdb_at[sid] = time.time()
            if old and old.get("ports"):
                dt = max(1.0, r["at"] - old["at"])
                for idx, p in r["ports"].items():
                    o = old["ports"].get(idx)
                    if o:
                        for k, ok in (("in_bps", "in_oct"), ("out_bps", "out_oct")):
                            if p[ok] is not None and o.get(ok) is not None and p[ok] >= o[ok]:
                                p[k] = (p[ok] - o[ok]) * 8 / dt
            r["error"] = ""
            self.data[sid] = r
            self._events(d, r)
        except Exception as exc:
            msg = str(exc) if isinstance(exc, SnmpError) else "couldn't read the switch (%s)" % exc
            old = self.data.get(sid) or {"ports": {}, "fdb": {}, "sys": {}, "at": 0}
            old["error"] = msg
            self.data[sid] = old
        finally:
            self.next[sid] = time.time() + self.POLL
            with self.lock:
                self.busy.discard(sid)

    def _map(self):
        """device -> the switch port its MAC is learned on (the edge port: the one with the fewest MACs behind it)."""
        counts = {}
        for sid, r in self.data.items():
            for mac, idx in (r.get("fdb") or {}).items():
                counts[(sid, idx)] = counts.get((sid, idx), 0) + 1
        with self.m.lock:
            devs = [(d["id"], (d.get("mac") or self.arp.get(d["host"], "")).upper()) for d in self.m.devices]
        out = {}
        for did, mac in devs:          # keep the last known port: a link that goes down drops the MAC from the switch's table
            old = self.port_of.get(did)
            if old and old[1] in ((self.data.get(old[0]) or {}).get("ports") or {}):
                out[did] = old
            if not mac:
                continue
            best = None
            for sid, r in self.data.items():
                idx = (r.get("fdb") or {}).get(mac)
                if idx is not None and (best is None or counts[(sid, idx)] < counts[best]):
                    best = (sid, idx)
            if best:
                out[did] = best
        self.port_of = out

    def devices_on(self, sid, idx):
        return [did for did, where in self.port_of.items() if where == (sid, idx)]

    def _events(self, sw, r):
        now = time.time()
        counts = {}
        for idx in (r.get("fdb") or {}).values():
            counts[idx] = counts.get(idx, 0) + 1
        with self.m.lock:
            names = {d["id"]: d["name"] for d in self.m.devices}
        for idx, p in r["ports"].items():
            key = (sw["id"], idx)
            ours = [names[d] for d in self.devices_on(sw["id"], idx) if d in names]
            uplink = counts.get(idx, 0) >= 4
            who = (" (" + ", ".join(ours[:3]) + ")") if ours else (" (uplink)" if uplink else "")
            before = self.oper_seen.get(key)
            self.oper_seen[key] = p["oper"]
            if before and before != p["oper"] and (ours or uplink) and p["oper"] in ("up", "down"):
                with self.m.lock:
                    real = self.m._find(sw["id"])
                    if real:
                        self.m.add_event("INFO", real, "port %s %s%s" % (p["name"], "DOWN" if p["oper"] == "down" else "up again", who))
            if p["in_err"] is None and p["out_err"] is None:
                continue
            total = (p["in_err"] or 0) + (p["out_err"] or 0)
            hist = self.err_hist.setdefault(key, deque(maxlen=40))
            hist.append((now, total))
            recent = [v for t, v in hist if now - t <= 300]           # errors added within the last 5 minutes
            rise = total - min(recent) if recent else 0
            p["err_rise"] = rise if rise > 0 else 0
            if rise >= 10 and now - self.err_logged.get(key, 0) > 1800 and (ours or uplink):
                self.err_logged[key] = now
                with self.m.lock:
                    real = self.m._find(sw["id"])
                    if real:
                        self.m.add_event("INFO", real, "port %s%s: errors rising (+%d in 5 min) - check the cable / connector" % (p["name"], who, rise))

    # ----- for the dashboard -----
    def summary(self, sid):
        r = self.data.get(sid)
        if not r:
            return {"live": False, "error": "", "ports": []}
        ports = sorted(r["ports"].values(), key=lambda p: p["index"])
        return {"live": bool(r.get("at")) and time.time() - r["at"] < 60 and not r.get("error"), "error": r.get("error", ""),
                "name": r["sys"].get("name", ""), "descr": r["sys"].get("descr", "")[:160],
                "total": len(ports), "up": sum(1 for p in ports if p["oper"] == "up"),
                "poe_on": sum(1 for p in ports if p["poe"] == "on"), "poe_fault": sum(1 for p in ports if p["poe"] == "fault"),
                "err_ports": sum(1 for p in ports if p.get("err_rise")),
                "strip": [{"n": p["name"], "s": p["oper"], "poe": p["poe"], "e": bool(p.get("err_rise")), "i": p["index"]} for p in ports]}

    def detail(self, sid):
        r = self.data.get(sid)
        if not r:
            return None
        with self.m.lock:
            names = {d["id"]: (d["name"], d["host"]) for d in self.m.devices}
        counts = {}
        for idx in (r.get("fdb") or {}).values():
            counts[idx] = counts.get(idx, 0) + 1
        out = []
        for p in sorted(r["ports"].values(), key=lambda p: p["index"]):
            out.append({"index": p["index"], "name": p["name"], "alias": p["alias"], "oper": p["oper"], "admin": p["admin"],
                        "speed": p["speed"], "poe": p["poe"], "in": fmt_bps(p.get("in_bps")), "out": fmt_bps(p.get("out_bps")),
                        "err_rise": p.get("err_rise", 0), "errors": (p["in_err"] or 0) + (p["out_err"] or 0), "macs": counts.get(p["index"], 0),
                        "devices": [{"id": did, "name": names[did][0], "host": names[did][1]} for did in self.devices_on(sid, p["index"]) if did in names]})
        return dict(self.summary(sid), ports=out, uptime=r["sys"].get("uptime"))

    def where(self, did):
        """For a normal device card: which switch / port it's on."""
        loc = self.port_of.get(did)
        if not loc:
            return None
        sid, idx = loc
        r = self.data.get(sid) or {}
        p = (r.get("ports") or {}).get(idx)
        if not p:
            return None
        with self.m.lock:
            sw = self.m._find(sid)
        return {"switch_id": sid, "switch": (sw or {}).get("name") or r["sys"].get("name", ""), "port": p["name"], "oper": p["oper"],
                "speed": p["speed"], "poe": p["poe"], "err_rise": p.get("err_rise", 0),
                "stale": not r.get("at") or time.time() - r["at"] > 60 or bool(r.get("error"))}


def pjlink_probe(ip, timeout_ms=600):
    """For the network scan: does this IP speak PJLink? -> {} / {"pjlink": True, "name": ...}"""
    try:
        sock = socket.create_connection((ip, PJLINK_PORT), timeout=timeout_ms / 1000.0)
    except OSError:
        return {}
    try:
        sock.settimeout(1.0)
        greet = _LineSock(sock).readline()
    except (OSError, ConnectionError):
        return {}
    finally:
        try:
            sock.close()
        except OSError:
            pass
    if not greet.upper().startswith("PJLINK"):
        return {}
    found = {"pjlink": True, "name": ""}
    if greet.split()[1:2] == ["0"]:
        res = pjlink_check(ip, PJLINK_PORT, "", 1500, {})
        info = res.get("info") or {}
        label = " ".join(x for x in (info.get("maker", ""), info.get("model", "")) if x).strip()
        found["name"] = info.get("pj_name") or label
    return found


# --------------------------------------------------------------------------- #
#  Monitor state
# --------------------------------------------------------------------------- #

def now_ts():
    return time.time()


def safe_print(*args):
    """print() that never crashes on consoles that can't show some characters."""
    text = " ".join(str(a) for a in args)
    try:
        print(text, flush=True)
    except (UnicodeEncodeError, OSError, ValueError):
        try:
            enc = getattr(sys.stdout, "encoding", None) or "ascii"
            print(text.encode(enc, "replace").decode(enc, "replace"), flush=True)
        except Exception:
            pass


def fmt_ts(ts):
    return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")


def fmt_duration(seconds):
    seconds = int(max(0, seconds))
    h, rem = divmod(seconds, 3600)
    m, s = divmod(rem, 60)
    if h:
        return "%dh %02dm %02ds" % (h, m, s)
    if m:
        return "%dm %02ds" % (m, s)
    return "%ds" % s


# Home-screen app icons (phone: Share > Add to Home Screen)
ICONS_B64 = {
    180: (
        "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"
        "FsPBan/9PynJZohwCND2AAAAAElFTkSuQmCC"
    ),
    192: (
        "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"
        "QmCC"
    ),
    512: (
        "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"
    ),
}


def web_manifest(show_name):
    return json.dumps({
        "name": show_name or APP_NAME, "short_name": "Show Monitor", "start_url": "/", "scope": "/",
        "display": "standalone", "orientation": "any", "background_color": "#0A0D12", "theme_color": "#0A0D12",
        "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
                  {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"}],
    })


def load_dashboard():
    """Return (html_bytes, source). A dashboard.html next to the program wins (for
    customising); otherwise the built-in copy is used, so a missing/blocked file
    can never stop the dashboard from opening."""
    seen = []
    for folder in (BASE_DIR, RES_DIR, os.path.dirname(os.path.abspath(sys.argv[0] or ".")), os.getcwd()):
        path = os.path.join(folder, DASHBOARD_FILE)
        if path in seen:
            continue
        seen.append(path)
        try:
            with open(path, "rb") as fh:
                data = fh.read()
            if b"/api/state" in data:  # sanity check it's really our page
                return data, path
        except OSError:
            continue
    if DASHBOARD_B64:
        import base64
        import gzip
        return gzip.decompress(base64.b64decode(DASHBOARD_B64)), "built-in"
    return None, "missing (looked in: %s)" % "; ".join(seen)


class ValidationError(Exception):
    pass


def clean_device(data, existing=None):
    """Validate and normalise a device dict coming from the UI / CSV."""
    dev = dict(existing or {})
    if "name" in data or not existing:
        name = str(data.get("name") or "").strip()
        if not name:
            raise ValidationError("Device name is required.")
        dev["name"] = name[:80]
    if "host" in data or not existing:
        host = str(data.get("host") or "").strip()
        if not host or " " in host or len(host) > 253:
            raise ValidationError("Enter a valid IP address or hostname.")
        dev["host"] = host
    if "group" in data or not existing:
        dev["group"] = (str(data.get("group") or "").strip() or "Other")[:40]
    if "check" in data or not existing:
        check = str(data.get("check") or "ping").strip().lower()
        if check not in CHECK_TYPES:
            raise ValidationError("Unknown check type: %s" % check)
        dev["check"] = check
    if "port" in data or not existing:
        port = data.get("port")
        if port in (None, ""):
            dev["port"] = None
        else:
            try:
                port = int(port)
            except (TypeError, ValueError):
                raise ValidationError("Port must be a number.")
            if not 1 <= port <= 65535:
                raise ValidationError("Port must be between 1 and 65535.")
            dev["port"] = port
    if dev.get("check") in ("tcp", "command") and not dev.get("port"):
        raise ValidationError("This check needs a port number.")
    for key, limit in (("command", 300), ("expect", 200), ("path", 300)):
        if key in data or not existing:
            dev[key] = str(data.get(key) or "")[:limit]
        dev.setdefault(key, "")
    if data.get("clear_password"):
        dev["password"] = ""
    elif data.get("password") not in (None, ""):
        dev["password"] = str(data.get("password"))[:64]
    dev.setdefault("password", "")
    if "signal_alarm" in data or not existing:
        dev["signal_alarm"] = bool(data.get("signal_alarm", True))
    if dev.get("check") == "command" and not (dev.get("command") or dev.get("expect")):
        raise ValidationError("Enter the command to send and/or the reply to expect.")
    # --- power control ---
    if "mac" in data or not existing:
        raw_mac = str(data.get("mac") or "").strip()
        mac = re.sub(r"[^0-9A-Fa-f]", "", raw_mac)
        if raw_mac and (len(mac) != 12 or re.search(r"[^0-9A-Fa-f:.\- ]", raw_mac)):
            raise ValidationError("MAC address should look like AA:BB:CC:DD:EE:FF.")
        dev["mac"] = ":".join(mac[i:i + 2] for i in range(0, 12, 2)).upper() if mac else ""
    dev.setdefault("mac", "")
    if "power_method" in data or not existing:
        method = str(data.get("power_method") or "").strip().lower()
        if not method:
            method = "pjlink" if dev.get("check") == "pjlink" else "none"
        if method not in POWER_METHODS:
            raise ValidationError("Unknown power method: %s" % method)
        dev["power_method"] = method
    dev.setdefault("power_method", "none")
    for key in ("power_on", "power_off"):
        if key in data or not existing:
            dev[key] = str(data.get(key) or "")[:300]
        dev.setdefault(key, "")
    if "power_port" in data or not existing:
        pp = data.get("power_port")
        if pp in (None, ""):
            dev["power_port"] = None
        else:
            try:
                pp = int(pp)
            except (TypeError, ValueError):
                raise ValidationError("Power port must be a number.")
            if not 1 <= pp <= 65535:
                raise ValidationError("Power port must be between 1 and 65535.")
            dev["power_port"] = pp
    dev.setdefault("power_port", None)
    if "power_expect" in data or not existing:
        dev["power_expect"] = "off" if str(data.get("power_expect") or "").lower() == "off" else "on"
    dev.setdefault("power_expect", "on")
    # spare / backup gear (Boss 21 Oct 2026): no alarm while it's away; it joins its group again when it answers
    if "spare" in data or not existing:
        dev["spare"] = bool(data.get("spare"))
    dev.setdefault("spare", False)
    # --- control buttons (inputs / routes / presets) ---
    if "buttons" in data or not existing:
        buttons = []
        for b in (data.get("buttons") or [])[:24]:
            if not isinstance(b, dict):
                continue
            label = str(b.get("label") or "").strip()[:30]
            command = str(b.get("command") or "")[:300]
            if label and command:
                buttons.append({"label": label, "command": command})
        dev["buttons"] = buttons
    dev.setdefault("buttons", [])
    if "buttons_via" in data or not existing:
        via = str(data.get("buttons_via") or "tcp").lower()
        dev["buttons_via"] = via if via in ("tcp", "http") else "tcp"
    dev.setdefault("buttons_via", "tcp")
    if "buttons_port" in data or not existing:
        bp = data.get("buttons_port")
        if bp in (None, ""):
            dev["buttons_port"] = None
        else:
            try:
                bp = int(bp)
            except (TypeError, ValueError):
                raise ValidationError("Button port must be a number.")
            if not 1 <= bp <= 65535:
                raise ValidationError("Button port must be between 1 and 65535.")
            dev["buttons_port"] = bp
    dev.setdefault("buttons_port", None)
    # --- Windows login for remote shutdown (an admin account of THAT PC) ---
    if "shutdown_user" in data or not existing:
        dev["shutdown_user"] = str(data.get("shutdown_user") or "").strip()[:80]
    dev.setdefault("shutdown_user", "")
    if data.get("clear_shutdown_password"):
        dev["shutdown_password"] = ""
    elif data.get("shutdown_password") not in (None, ""):
        dev["shutdown_password"] = str(data.get("shutdown_password"))[:128]
    dev.setdefault("shutdown_password", "")
    # --- camera view ---
    if "cam_mode" in data or not existing:
        mode = str(data.get("cam_mode") or "none").lower()
        if mode not in CAM_MODES:
            raise ValidationError("Unknown camera source: %s" % mode)
        dev["cam_mode"] = mode
    dev.setdefault("cam_mode", "none")
    if "cam_url" in data or not existing:
        dev["cam_url"] = str(data.get("cam_url") or "").strip()[:500]
    dev.setdefault("cam_url", "")
    if "cam_url_sd" in data or not existing:       # the camera's light sub stream: live SD + small pictures (optional)
        dev["cam_url_sd"] = str(data.get("cam_url_sd") or "").strip()[:500]
    dev.setdefault("cam_url_sd", "")
    if "cam_user" in data or not existing:
        dev["cam_user"] = str(data.get("cam_user") or "").strip()[:80]
    dev.setdefault("cam_user", "")
    if data.get("clear_cam_password"):
        dev["cam_password"] = ""
    elif data.get("cam_password") not in (None, ""):
        dev["cam_password"] = str(data.get("cam_password"))[:128]
    dev.setdefault("cam_password", "")
    if "cam_fps" in data or not existing:
        try:
            dev["cam_fps"] = max(1, min(25, int(data.get("cam_fps") or 5)))
        except (TypeError, ValueError):
            dev["cam_fps"] = 5
    dev.setdefault("cam_fps", 5)
    m = re.match(r"^([a-zA-Z][\w+.-]*://)([^/@]+)@(.*)$", dev["cam_url"])
    if m:   # user:password@ inside the URL -> keep them in the login fields so viewers never see them
        from urllib.parse import unquote
        user, _, pw = m.group(2).partition(":")
        dev["cam_url"] = m.group(1) + m.group(3)
        dev["cam_user"] = unquote(user)[:80]
        if pw:
            dev["cam_password"] = unquote(pw)[:128]
    m = re.match(r"^([a-zA-Z][\w+.-]*://)([^/@]+)@(.*)$", dev["cam_url_sd"])
    if m:   # same for the sub stream (the camera has one login)
        from urllib.parse import unquote
        user, _, pw = m.group(2).partition(":")
        dev["cam_url_sd"] = m.group(1) + m.group(3)
        if not dev["cam_user"]:
            dev["cam_user"] = unquote(user)[:80]
            if pw:
                dev["cam_password"] = unquote(pw)[:128]
    if dev["cam_mode"] not in ("none", "ndi") and not dev["cam_url"]:
        raise ValidationError("Enter the camera's snapshot / stream URL (or set the camera source to None).")
    # --- PTZ control (uses the camera username / password above for HTTP and ONVIF) ---
    if "ptz_proto" in data or not existing:
        proto = str(data.get("ptz_proto") or "none").lower()
        if proto not in PTZ_PROTOCOLS:
            raise ValidationError("Unknown PTZ control: %s" % proto)
        dev["ptz_proto"] = proto
    dev.setdefault("ptz_proto", "none")
    if "ptz_port" in data or not existing:
        pp = data.get("ptz_port")
        if pp in (None, ""):
            dev["ptz_port"] = None
        else:
            try:
                pp = int(pp)
            except (TypeError, ValueError):
                raise ValidationError("PTZ port must be a number.")
            if not 1 <= pp <= 65535:
                raise ValidationError("PTZ port must be between 1 and 65535.")
            dev["ptz_port"] = pp
    dev.setdefault("ptz_port", None)
    if "ptz_presets" in data or not existing:
        presets, seen = [], set()
        raw = data.get("ptz_presets") or []
        if isinstance(raw, str):     # "1 Stage wide" per line (typed in the form, or "1 Wide; 2 Lectern" in CSV)
            lines, raw = [l for l in re.split(r"[\n;|]", raw) if l.strip()], []
            for line in lines:
                m = re.match(r"^\s*(\d{1,3})(?:\s*[:=,.)\-]\s*|\s+|$)(.*?)\s*$", line)
                if not m:
                    raise ValidationError("Preset lines start with the preset number, e.g. 1 Stage wide (not \"%s\")" % line.strip()[:30])
                raw.append({"num": m.group(1), "label": m.group(2)})
        for p in raw[:32]:
            if not isinstance(p, dict):
                continue
            try:
                num = int(p.get("num"))
            except (TypeError, ValueError):
                raise ValidationError("Preset lines start with the preset number, e.g. 1 Stage wide")
            if not 0 <= num <= PTZ_MAX_PRESET:
                raise ValidationError("Preset numbers go from 0 to %d." % PTZ_MAX_PRESET)
            if num in seen:
                raise ValidationError("Preset %d is in the list twice." % num)
            seen.add(num)
            presets.append({"num": num, "label": str(p.get("label") or "").strip()[:24]})
        dev["ptz_presets"] = presets
    dev.setdefault("ptz_presets", [])
    # --- audio levels (meters from the mixer) ---
    if "audio_src" in data or not existing:
        src = str(data.get("audio_src") or "none").lower()
        if src not in AUDIO_SOURCES:
            raise ValidationError("Unknown audio source: %s" % src)
        dev["audio_src"] = src
    dev.setdefault("audio_src", "none")
    if "audio_host" in data or not existing:     # the mixer's IP if it isn't this device (e.g. a Dante box showing desk channels)
        ah = str(data.get("audio_host") or "").strip()
        if ah == dev.get("host") or ah == str(data.get("host") or "").strip():
            ah = ""
        if " " in ah or len(ah) > 253:
            raise ValidationError("Enter the mixer's IP address (or leave it empty when this device is the mixer).")
        dev["audio_host"] = ah
    dev.setdefault("audio_host", "")
    if "audio_port" in data or not existing:
        ap = data.get("audio_port")
        if ap in (None, ""):
            dev["audio_port"] = None
        else:
            try:
                ap = int(ap)
            except (TypeError, ValueError):
                raise ValidationError("Audio port must be a number.")
            if not 1 <= ap <= 65535:
                raise ValidationError("Audio port must be between 1 and 65535.")
            dev["audio_port"] = ap
    dev.setdefault("audio_port", None)
    if "audio_points" in data or not existing:
        dev["audio_points"] = parse_audio_points(data.get("audio_points") or [])
    dev.setdefault("audio_points", [])
    for key, default, lo, hi, kind in (("audio_silence_db", -60.0, -128.0, 0.0, float), ("audio_silence_s", 10, 2, 3600, int),
                                       ("audio_loud_db", -3.0, -60.0, 10.0, float), ("audio_loud_s", 3, 1, 600, int)):
        if key in data or not existing:
            v = data.get(key, default)
            if key == "audio_loud_db" and v in (None, ""):
                dev[key] = None                  # blank = no "too loud" warning
                continue
            try:
                dev[key] = max(lo, min(hi, kind(float(v if v not in (None, "") else default))))
            except (TypeError, ValueError):
                raise ValidationError("Audio levels and times must be numbers.")
        dev.setdefault(key, default)
    if "self_power" in data or not existing:       # switches on / off by itself (+ the window it should be on)
        dev["self_power"] = bool(data.get("self_power"))
    dev.setdefault("self_power", False)
    if "on_hours" in data or not existing:
        oh = str(data.get("on_hours") or "").strip()[:120]
        try:
            parse_audio_hours(oh)
        except ValidationError:
            raise ValidationError("'Should be on' looks like 16:00-22:30 or Tue-Sun 16:00-22:30 (several separated by ;).")
        dev["on_hours"] = oh
    dev.setdefault("on_hours", "")
    if "audio_hours" in data or not existing:
        hours = str(data.get("audio_hours") or "").strip()[:120]
        parse_audio_hours(hours)
        dev["audio_hours"] = hours
    dev.setdefault("audio_hours", "")
    if "audio_notify" in data or not existing:     # NO AUDIO is never an alarm to acknowledge; this only sends it out
        dev["audio_notify"] = bool(data.get("audio_notify", False))
    dev.setdefault("audio_notify", False)
    dev.pop("audio_alarm", None)
    if "snmp" in data or not existing:           # network switch: read its ports over SNMP v2c (read-only)
        dev["snmp"] = "v2c" if str(data.get("snmp") or "off").lower() in ("v2c", "on", "yes", "true", "1") else "off"
    dev.setdefault("snmp", "off")
    if data.get("clear_snmp_community"):
        dev["snmp_community"] = ""
    elif data.get("snmp_community") not in (None, ""):
        dev["snmp_community"] = str(data.get("snmp_community"))[:64]
    dev.setdefault("snmp_community", "")
    if "snmp_port" in data or not existing:
        sp = data.get("snmp_port")
        if sp in (None, ""):
            dev["snmp_port"] = None
        else:
            try:
                sp = int(sp)
            except (TypeError, ValueError):
                raise ValidationError("SNMP port must be a number.")
            if not 1 <= sp <= 65535:
                raise ValidationError("SNMP port must be between 1 and 65535.")
            dev["snmp_port"] = sp
    dev.setdefault("snmp_port", None)
    if "matrix" in data or not existing:           # video matrix: routing panel + presets
        mx = str(data.get("matrix") or "none").lower()
        if mx not in MATRIX_MODELS and mx != "none":
            raise ValidationError("Unknown matrix model.")
        dev["matrix"] = mx
    dev.setdefault("matrix", "none")
    for key, what, hi in (("matrix_port", "Matrix port", 65535), ("matrix_inputs", "Number of inputs", MATRIX_MAX),
                          ("matrix_outputs", "Number of outputs", MATRIX_MAX)):
        if key in data or not existing:
            v = data.get(key)
            if v in (None, "", 0, "0"):
                dev[key] = None
            else:
                try:
                    v = int(v)
                except (TypeError, ValueError):
                    raise ValidationError("%s must be a number." % what)
                if not 1 <= v <= hi:
                    raise ValidationError("%s must be between 1 and %d." % (what, hi))
                dev[key] = v
        dev.setdefault(key, None)
    if "matrix_route_cmd" in data or not existing:
        dev["matrix_route_cmd"] = str(data.get("matrix_route_cmd") or "").strip()[:200]
    dev.setdefault("matrix_route_cmd", "")
    if "matrix_via" in data or not existing:
        dev["matrix_via"] = "http" if str(data.get("matrix_via") or "").lower() == "http" else "tcp"
    dev.setdefault("matrix_via", "tcp")
    if data.get("clear_matrix_password"):          # Extron telnet password (secret: has_matrix_password, never exported)
        dev["matrix_password"] = ""
    elif data.get("matrix_password") not in (None, ""):
        dev["matrix_password"] = str(data.get("matrix_password"))[:64]
    dev.setdefault("matrix_password", "")
    if dev["matrix"] == "custom" and not dev["matrix_route_cmd"] and ("matrix" in data or "matrix_route_cmd" in data):
        raise ValidationError("Write the route command, e.g. {in}*{out}! ({in} / {out} = the numbers).")
    for key in ("matrix_in_names", "matrix_out_names"):
        if key in data or not existing:
            dev[key] = parse_matrix_names(data.get(key))
        dev.setdefault(key, {})
    if "matrix_presets" in data and isinstance(data.get("matrix_presets"), list):
        presets = []
        for p in data["matrix_presets"][:20]:
            if isinstance(p, dict) and str(p.get("name") or "").strip() and isinstance(p.get("routes"), dict):
                routes = {}
                for o, i in p["routes"].items():
                    try:
                        if 1 <= int(o) <= MATRIX_MAX and 1 <= int(i) <= MATRIX_MAX:
                            routes[str(int(o))] = int(i)
                    except (TypeError, ValueError):
                        pass
                presets.append({"name": str(p["name"]).strip()[:40], "routes": routes})
        dev["matrix_presets"] = presets
    dev.setdefault("matrix_presets", [])
    if "matrix_expect" in data:
        dev["matrix_expect"] = str(data.get("matrix_expect") or "")[:40]
    dev.setdefault("matrix_expect", "")
    if "stats" in data or not existing:
        dev["stats"] = "off" if str(data.get("stats") or "auto").lower() == "off" else "auto"
    dev.setdefault("stats", "auto")
    if "stats_port" in data or not existing:
        sp = data.get("stats_port")
        if sp in (None, ""):
            dev["stats_port"] = None
        else:
            try:
                sp = int(sp)
            except (TypeError, ValueError):
                raise ValidationError("Agent port must be a number.")
            if not 1 <= sp <= 65535:
                raise ValidationError("Agent port must be between 1 and 65535.")
            dev["stats_port"] = sp
    dev.setdefault("stats_port", None)
    if "watch_procs" in data or not existing:      # programs that must be running (names as the agent lists them)
        raw = data.get("watch_procs") or []
        if isinstance(raw, str):
            raw = re.split(r"[\n;,]", raw)
        procs, seen = [], set()
        for p in raw[:20]:
            p = str(p or "").strip()[:80]
            if p and proc_key(p) not in seen:
                seen.add(proc_key(p))
                procs.append(p)
        dev["watch_procs"] = procs
    dev.setdefault("watch_procs", [])
    if "watch_displays" in data or not existing:
        try:
            dev["watch_displays"] = max(0, min(16, int(data.get("watch_displays") or 0)))
        except (TypeError, ValueError):
            raise ValidationError("Screens must be a number (0 = don't check).")
    dev.setdefault("watch_displays", 0)
    if "watch_notify" in data or not existing:
        dev["watch_notify"] = bool(data.get("watch_notify", True))
    dev.setdefault("watch_notify", True)
    if dev["audio_src"] != "none" and not dev["audio_points"]:
        raise ValidationError("Pick at least one channel, bus or matrix to watch (or set Audio levels to None).")
    if "notes" in data or not existing:
        dev["notes"] = str(data.get("notes", "") or "").strip()[:200]
    if "critical" in data or not existing:
        dev["critical"] = bool(data.get("critical", False))
    if "enabled" in data or not existing:
        dev["enabled"] = bool(data.get("enabled", True))
    dev.setdefault("id", uuid.uuid4().hex[:10])
    return dev


class DeviceRuntime(object):
    """Live status for one device (not saved to disk)."""

    def __init__(self):
        self.reset()

    def reset(self):
        self.status = "unknown"        # unknown | up | down
        self.latency = None
        self.history = deque(maxlen=HISTORY_LEN)
        self.fails = 0                 # consecutive failures
        self.since = now_ts()          # when the current status started
        self.last_seen = None
        self.last_check = None
        self.checks = 0
        self.ok = 0
        self.acked = False
        self.down_since = None
        self.cache = {}                # protocol session cache (PJLink class, input names...)
        self.info = None               # last details from a signal check
        self.signal_text = ""
        self.sig_state = "na"          # na | ok | bad
        self.sig_bad = 0
        self.sig_since = None
        self.sig_acked = False
        self.power_grace_until = None  # after switching on: don't alarm while it boots / warms up
        self.power_off_at = None       # when Show Monitor last switched it off
        self.pj_off_seen = True        # projector said Standby / Cooling since it last said On (True: no reading yet)
        self.on_at = None              # projector: when it last went Standby -> Warming up / On (slots + the client's messages)
        self.off_at = None             # projector: when it last went On -> Standby / Cooling down
        self.pj_last_on = None         # the last clear power reading was "on" (None: no reading yet, so no time to report)
        self.down_logged = False
        self.aud_state = "na"          # audio: na | ok | silent | loud
        self.aud_since = None
        self.aud_acked = False
        self.aud_text = ""
        self.aud_points = []
        self.aud_live = False
        self.aud_armed = True
        self.aud_model = ""
        self.stats = None              # last reading from the Show Monitor Agent on this PC
        self.stats_at = None
        self.stats_warn = ""
        self.watch_state = "na"        # programs / screens: na | ok | bad
        self.watch_items = []
        self.watch_text = ""
        self.watch_since = None
        self.matrix_warn = ""          # routing differs from the expected preset


class Monitor(object):
    def __init__(self, config_path):
        self.config_path = config_path
        self.lock = threading.RLock()
        self.show_name = APP_NAME
        self.settings = dict(DEFAULT_SETTINGS)
        self.devices = []              # list of device config dicts (ordered)
        self.runtime = {}              # id -> DeviceRuntime
        self.events = deque(maxlen=MAX_EVENTS)
        self.ignored_ips = set()       # auto-detect: devices the user dismissed
        self.groups = []               # ordered [{"name", "color"}] - stays even when devices are off
        self.phone = {"pin_hash": "", "salt": "", "can_edit": False, "tokens": {}, "pin_actions": True}   # phone control (PIN); pin_actions = ask it before power / input / buttons
        self.alerts = dict(ALERT_DEFAULTS)   # Telegram / email / report / watchdog
        self.schedule = []                   # power schedule lines
        self.slots = []                      # show slots: projectors on / audio on / show start / show end / system off (checks + client messages)
        self.client = {"title": "", "emails": "", "telegram": ""}   # who gets the client's simple messages (times only): email and / or Telegram
        self.slot_plans = json.loads(json.dumps(SLOT_PLAN_DEFAULT))   # day plans: which slots run on which weekday / date
        self.updates = {"auto": True, "repo": "", "token": ""}   # self-update (repo "" = the one built in)
        self.admin = {"salt": "", "hash": ""}   # the restart passkey (restart / update from the page), not the phone PIN
        self.admin_fails = {}
        self.connections = []          # other Show Monitors this computer connects to (start screen: Osaka's Pi...), machine level
        self.maint = {}                # device id -> {until, note}: maintenance / rehearsal, no alarms or alerts
        self.net_lost = None           # {since, rounds, announced}: no device answers at all (our own network?)
        self.net_last_ok = None
        self.net_quiet_until = 0
        self.current_show = ""         # file in shows/ that mirrors the open show ("" = not saved as a show yet)
        self.notifier = None
        self.round_done = time.time()  # when the last check round finished (the stuck guard watches it)
        self.ack_saved = {}            # {device id: ["down" | "sig" | "aud"]}: acknowledgements kept over a restart (Boss 20 Oct 2026)
        self.round_count = 0           # finished check rounds (the page's Refresh waits for a round that started after its click)
        self.round_busy = False
        self.expect_changed = False    # a projector switched on elsewhere reset power_expect: save after the round
        self.history = None           # History (minute samples + events on disk)
        self.pin_fails = {}            # ip -> [failed tries, locked until]
        self.started = now_ts()
        self.wake = threading.Event()
        self.stop_flag = threading.Event()
        self.pool = ThreadPoolExecutor(max_workers=64)
        self.load()

    # ---------- persistence ----------
    def load(self):
        if not os.path.exists(self.config_path):
            self.save()
            return
        try:
            with open(self.config_path, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError) as exc:
            print("! Could not read %s (%s). Starting with an empty list." % (self.config_path, exc))
            return
        self._apply_show(data)
        cur = str(data.get("current_show") or "")
        self.current_show = cur if re.fullmatch(r"[\w-]+\.json", cur) else ""
        for k, v in (data.get("acked") or {}).items() if isinstance(data.get("acked"), dict) else []:
            kinds = [x for x in (v if isinstance(v, list) else []) if x in ("down", "sig", "aud")]
            if kinds:
                self.ack_saved[str(k)] = kinds
        for k, v in (data.get("maintenance") or {}).items() if isinstance(data.get("maintenance"), dict) else []:
            try:
                self.maint[str(k)] = {"until": float(v["until"]), "note": str(v.get("note") or "")[:80]}
            except (TypeError, ValueError, KeyError, AttributeError):
                pass
        alerts = data.get("alerts") or {}
        if isinstance(alerts, dict):
            for key, default in ALERT_DEFAULTS.items():
                if key in alerts:
                    try:
                        self.alerts[key] = type(default)(alerts[key])
                    except (TypeError, ValueError):
                        pass
        try:
            self.updates = clean_updates(data.get("updates") or {}, self.updates)
        except ValidationError:
            pass
        self.connections = clean_connections(data.get("connections"))
        ak = data.get("admin_key") or {}
        if isinstance(ak, dict) and re.fullmatch(r"[0-9a-f]{32}", str(ak.get("salt") or "")) and re.fullmatch(r"[0-9a-f]{64}", str(ak.get("hash") or "")):
            self.admin = {"salt": ak["salt"], "hash": ak["hash"]}
        if not self.slots and self.alerts.get("opencheck_enabled"):    # Legion's opening check time became the "Show start" slot (2.0.7)
            days = [int(x) for x in str(self.alerts.get("opencheck_days") or "").split(",") if x.strip().isdigit() and 0 <= int(x) <= 6]
            try:
                self.slots = clean_slots([{"kind": "show_start", "time": self.alerts.get("opencheck_time") or "09:00", "days": days or list(range(7))}])
            except ValidationError:
                pass
            self.alerts["opencheck_enabled"] = False
        phone = data.get("phone") or {}
        if isinstance(phone, dict):
            self.phone["pin_hash"] = str(phone.get("pin_hash") or "")
            self.phone["salt"] = str(phone.get("salt") or "")
            self.phone["can_edit"] = bool(phone.get("can_edit"))
            self.phone["pin_actions"] = bool(phone.get("pin_actions", True))
            tokens = phone.get("tokens") if isinstance(phone.get("tokens"), dict) else {}
            self.phone["tokens"] = {str(k): v for k, v in tokens.items() if isinstance(v, dict)}

    def _apply_show(self, data):
        """Load the show part of a config (devices, groups, schedule, check settings, name): at start, or when a show opens.
        Machine settings (phone PIN, alerts, updates) are not part of a show."""
        self.show_name = str(data.get("show_name") or APP_NAME)[:80]
        self.ignored_ips = set(str(x) for x in (data.get("ignored_ips") or []))
        self.groups, self.devices, self.runtime = [], [], {}
        for g in data.get("groups") or []:
            if isinstance(g, dict) and str(g.get("name") or "").strip():
                color = str(g.get("color") or "")
                self.groups.append({"name": str(g["name"]).strip()[:40],
                                    "color": color if re.fullmatch(r"#[0-9A-Fa-f]{6}", color) else ""})
        try:
            self.schedule = clean_schedule(data.get("schedule") or [])
        except ValidationError:
            self.schedule = []
        try:
            self.slots = clean_slots(data.get("slots") or [])
        except ValidationError:
            self.slots = []
        try:
            self.slot_plans = clean_slot_plans(data.get("slot_plans") or {})
        except ValidationError:
            self.slot_plans = json.loads(json.dumps(SLOT_PLAN_DEFAULT))
        fit_slots_to_plans(self.slots, self.slot_plans)
        try:
            self.client = clean_client(data.get("client") or {})
        except ValidationError:
            self.client = {"title": "", "emails": "", "telegram": ""}
        settings = data.get("settings") or {}
        self.settings = dict(DEFAULT_SETTINGS)
        for key, default in DEFAULT_SETTINGS.items():
            try:
                self.settings[key] = type(default)(settings.get(key, default))
            except (TypeError, ValueError):
                self.settings[key] = default
        self._clamp_settings()
        skipped = 0
        for raw in data.get("devices") or []:
            try:
                dev = clean_device(raw)
                if raw.get("id"):
                    dev["id"] = str(raw["id"])[:40]
                self.devices.append(dev)
                self.runtime[dev["id"]] = DeviceRuntime()
            except (ValidationError, AttributeError, TypeError) as exc:
                skipped += 1
                print("! Skipped device %r: %s" % (raw.get("name") if isinstance(raw, dict) else raw, exc))
        self._ensure_groups()
        return skipped

    # ---------- shows: one file per event in shows/, the open one kept up to date on every save ----------
    SHOW_KEYS = ("show_name", "settings", "devices", "groups", "ignored_ips", "schedule", "slots", "slot_plans", "client")

    def shows_dir(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.config_path)), "shows")

    def _show_path(self, file):
        if not re.fullmatch(r"[\w-]{1,60}\.json", str(file or "")):
            raise ValidationError("Unknown show.")
        return os.path.join(self.shows_dir(), file)

    def _show_data(self):
        self._ensure_groups()
        return {"format": "showmonitor-show", "app_version": APP_VERSION, "saved": now_ts(),
                "show_name": self.show_name, "settings": self.settings, "devices": self.devices, "groups": self.groups,
                "ignored_ips": sorted(self.ignored_ips), "schedule": self.schedule, "slots": self.slots, "slot_plans": self.slot_plans, "client": self.client}

    def _write_json(self, path, data):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2, ensure_ascii=False)
        os.replace(tmp, path)

    def _read_show(self, file):
        try:
            with open(self._show_path(file), encoding="utf-8") as fh:
                data = json.load(fh)
        except OSError:
            raise ValidationError("That show file isn't there any more.")
        except ValueError:
            raise ValidationError("That show file is damaged (not readable).")
        if not isinstance(data, dict) or not isinstance(data.get("devices", []), list):
            raise ValidationError("That file isn't a Show Monitor show.")
        return data

    def _new_show_file(self, name):
        slug = re.sub(r"[^\w-]+", "-", name.strip().lower()).strip("-")[:50] or "show"
        file, n = slug + ".json", 2
        while os.path.exists(os.path.join(self.shows_dir(), file)):
            file, n = "%s-%d.json" % (slug, n), n + 1
        return file

    def list_shows(self):
        out = []
        try:
            names = [f for f in os.listdir(self.shows_dir()) if re.fullmatch(r"[\w-]{1,60}\.json", f)]
        except OSError:
            names = []
        for f in names:
            try:
                with open(os.path.join(self.shows_dir(), f), encoding="utf-8") as fh:
                    data = json.load(fh)
                out.append({"file": f, "name": str(data.get("show_name") or f[:-5]), "devices": len(data.get("devices") or []),
                            "groups": len(data.get("groups") or []), "saved": data.get("saved"), "current": f == self.current_show})
            except (OSError, ValueError, AttributeError):
                out.append({"file": f, "name": f[:-5] + " (damaged)", "devices": 0, "groups": 0, "saved": None,
                            "current": f == self.current_show, "damaged": True})
        return sorted(out, key=lambda s: (not s["current"], -(s["saved"] or 0)))

    def _name_taken(self, name, except_file=None):
        return any(s["name"].strip().lower() == name.strip().lower() and s["file"] != except_file for s in self.list_shows())

    def _free_name(self, name, mark):
        if not self._name_taken(name):
            return name
        n = 1
        while True:
            cand = "%s (%s%s)" % (name, mark, "" if n == 1 else " %d" % n)
            if not self._name_taken(cand):
                return cand
            n += 1

    def save_show_as(self, name):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the show a name.")
        if self._name_taken(name):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        with self.lock:
            old = self.current_show
            self.show_name = name
            self.current_show = self._new_show_file(name)
            floorplans_follow(self.config_path, old, self.current_show, move=not old)   # first save: move, "save as": copy
            self.save()
            self.add_event("INFO", None, "show saved as \"%s\"" % name)
        return self.current_show

    def open_show(self, file):
        data = self._read_show(file)
        with self.lock:
            if not self.current_show and self.devices:      # never lose a list that wasn't saved as a show
                self.current_show = self._new_show_file(self.show_name or "Show")
                floorplans_follow(self.config_path, "", self.current_show, move=True)
                self.save()
            skipped = self._apply_show(data)
            self.current_show = file
            self.save()
            self.add_event("INFO", None, "show opened: \"%s\" (%d devices)" % (self.show_name, len(self.devices)) +
                           (" - %d device(s) skipped (damaged)" % skipped if skipped else ""))
        self.wake.set()
        return {"name": self.show_name, "devices": len(self.devices), "skipped": skipped}

    def new_show(self, name, source=""):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the new show a name.")
        if self._name_taken(name):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        if source:
            data = self._read_show(source)
        else:
            data = {"devices": [], "groups": [], "schedule": [], "settings": dict(self.settings)}
        data = dict(data, show_name=name, saved=now_ts(), format="showmonitor-show")
        file = self._new_show_file(name)
        self._write_json(os.path.join(self.shows_dir(), file), data)
        if source:
            floorplans_follow(self.config_path, source, file, move=False)   # same devices, same plans
        return self.open_show(file)

    def delete_show(self, file):
        path = self._show_path(file)
        if file == self.current_show:
            raise ValidationError("That show is open. Open another show first, then delete this one.")
        try:
            os.remove(path)
        except OSError:
            raise ValidationError("Couldn't delete that show file.")
        floorplans_drop(self.config_path, file)

    def rename_show(self, file, name):
        name = str(name or "").strip()[:80]
        if not name:
            raise ValidationError("Give the show a name.")
        if self._name_taken(name, except_file=file):
            raise ValidationError("There's already a show called \"%s\". Pick another name." % name)
        with self.lock:
            if file == self.current_show:
                self.show_name = name
                self.save()
                return
            data = self._read_show(file)
            data["show_name"] = name
            self._write_json(self._show_path(file), data)

    def export_show(self, file=None):
        """A show as a file to download: passwords left out (they never go to a browser)."""
        with self.lock:
            data = self._read_show(file) if file and file != self.current_show else self._show_data()
            data = json.loads(json.dumps(data))
        for d in data.get("devices") or []:
            for key in ("password", "shutdown_password", "cam_password", "snmp_community", "matrix_password"):
                d.pop(key, None)
        data["exported"] = now_ts()
        data["note"] = "Passwords are not included: enter them again after importing."
        return data

    def import_show(self, data, name=""):
        if not isinstance(data, dict) or not isinstance(data.get("devices"), list):
            raise ValidationError("That file isn't a Show Monitor show (export one from the Shows window).")
        good, bad = [], 0
        for raw in data["devices"][:2000]:
            try:
                dev = clean_device(raw)
                if isinstance(raw, dict) and raw.get("id"):
                    dev["id"] = str(raw["id"])[:40]
                good.append(dev)
            except (ValidationError, AttributeError, TypeError):
                bad += 1
        name = self._free_name(str(name or data.get("show_name") or "Imported show").strip()[:70], "imported")
        clean = {k: data.get(k) for k in self.SHOW_KEYS if k in data}
        clean.update(devices=good, show_name=name, saved=now_ts(), format="showmonitor-show")
        file = self._new_show_file(name)
        self._write_json(os.path.join(self.shows_dir(), file), clean)
        return {"file": file, "name": name, "devices": len(good), "skipped": bad}

    def _ensure_groups(self):
        """Every group used by a device exists in the ordered list and has a colour."""
        names = [g["name"] for g in self.groups]
        for d in self.devices:
            if d["group"] not in names:
                self.groups.append({"name": d["group"], "color": ""})
                names.append(d["group"])
        used = set(g["color"] for g in self.groups if g["color"])
        for g in self.groups:
            if not g["color"]:
                free = [c for c in GROUP_COLORS if c not in used] or GROUP_COLORS
                g["color"] = free[0]
                used.add(g["color"])

    def set_groups(self, items):
        """Order, colours and renames from the Settings > Groups editor."""
        with self.lock:
            new, seen = [], set()
            for it in items or []:
                if not isinstance(it, dict):
                    continue
                name = str(it.get("name") or "").strip()[:40]
                if not name or name.lower() in seen:
                    continue
                seen.add(name.lower())
                old = str(it.get("old") or "").strip()
                if old and old != name:
                    for d in self.devices:
                        if d["group"] == old:
                            d["group"] = name
                    for e in self.schedule + self.slots:     # schedule lines and slots for the group follow the new name
                        if e.get("target") == "group:" + old:
                            e["target"] = ("group:" + name)[:60]
                color = str(it.get("color") or "")
                new.append({"name": name, "color": color if re.fullmatch(r"#[0-9A-Fa-f]{6}", color) else ""})
            self.groups = new
            self.save()

    def move_device(self, dev_id, group=None, before_id=None):
        """Drag and drop: move a device to a group and position."""
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if group:
                dev["group"] = str(group).strip()[:40] or dev["group"]
            self.devices.remove(dev)
            idx = None
            if before_id:
                for i, d in enumerate(self.devices):
                    if d["id"] == before_id:
                        idx = i
                        break
            if idx is None:
                last = [i for i, d in enumerate(self.devices) if d["group"] == dev["group"]]
                idx = (last[-1] + 1) if last else len(self.devices)
            self.devices.insert(idx, dev)
            self.save()

    def power(self, dev_id, on):
        """Switch a device on/off (PJLink, Wake-on-LAN/shutdown, command, URL) or just mark it."""
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        try:
            ok, msg = run_power_action(dev, on)
        except Exception as exc:
            ok, msg = False, str(exc)
        with self.lock:
            real = self._find(dev_id)
            if real is None:
                raise KeyError(dev_id)
            rt = self.runtime.setdefault(dev_id, DeviceRuntime())
            if ok:
                real["power_expect"] = "on" if on else "off"
                rt.power_grace_until = (now_ts() + POWER_GRACE.get(real.get("power_method") or "none", 60)) if on else None
                rt.power_off_at = None if on else now_ts()
                rt.acked = False
                self.save()
                self.add_event("INFO", real, ("switched on" if on else "switched off") + (" - " + msg if msg else ""))
            else:
                self.add_event("INFO", real, "switch %s failed - %s" % ("on" if on else "off", msg))
        self.wake.set()
        return ok, msg

    def _pjlink_target(self, dev_id):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if dev["check"] != "pjlink" and dev.get("power_method") != "pjlink":
                raise ValidationError("Input switching and video mute work with PJLink projectors / displays.")
            rt = self.runtime.setdefault(dev_id, DeviceRuntime())
            port = dev.get("port") if dev["check"] == "pjlink" and dev.get("port") else PJLINK_PORT
            return dict(dev), rt, port

    def set_input(self, dev_id, code):
        code = str(code or "").strip().upper()
        if not re.fullmatch(r"[1-9][1-9A-Z]", code):
            raise ValidationError("Unknown input.")
        dev, rt, port = self._pjlink_target(dev_id)
        cls2 = str(rt.cache.get("class", "1")).startswith("2") or not code.isdigit()
        label = (rt.cache.get("input_names") or {}).get(code) or "%s %s" % (PJLINK_INPUT_TYPES.get(code[:1], "Input"), code[1:])
        ok, msg = pjlink_command(dev["host"], port, dev.get("password", ""), ("%2INPT " if cls2 else "%1INPT ") + code)
        with self.lock:
            real = self._find(dev_id) or dev
            if ok:
                self.add_event("INFO", real, "input switched to %s" % label)
                rt.cache["cmd_input"] = (code, time.time())   # so the change isn't logged twice
                rt.last_check = None          # read the new input straight away
            else:
                self.add_event("INFO", real, "input switch to %s failed - %s" % (label, msg))
        self.wake.set()
        return ok, ("Switched to %s" % label) if ok else msg

    def set_mute(self, dev_id, on):
        dev, rt, port = self._pjlink_target(dev_id)
        ok, msg = pjlink_command(dev["host"], port, dev.get("password", ""), "%1AVMT " + ("11" if on else "10"))
        with self.lock:
            real = self._find(dev_id) or dev
            self.add_event("INFO", real, ("video muted" if on else "video unmuted") if ok else "video mute failed - %s" % msg)
            if ok:
                rt.last_check = None
        self.wake.set()
        return ok, ("Video muted" if on else "Video back") if ok else msg

    def press_button(self, dev_id, index):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            dev = dict(dev)
        buttons = dev.get("buttons") or []
        try:
            button = buttons[int(index)]
        except (ValueError, TypeError, IndexError):
            raise ValidationError("Unknown button.")
        port = dev.get("buttons_port") or dev.get("port")
        if dev.get("buttons_via") == "http":
            ok, msg = http_request(dev["host"], port, button["command"])
        else:
            ok, msg = tcp_send(dev["host"], port, button["command"])
        with self.lock:
            real = self._find(dev_id) or dev
            self.add_event("INFO", real, ("\"%s\" sent" % button["label"]) + (" - " + re.sub(r"^sent, ", "", msg) if ok and msg != "sent" else "")
                           if ok else "\"%s\" failed - %s" % (button["label"], msg))
            rt = self.runtime.get(dev_id)
            if rt and ok:
                rt.last_check = None          # signal checks re-read right away
        self.wake.set()
        return ok, ("%s: %s" % (button["label"], msg)) if ok else msg

    def bulk_power(self, ids, on):
        from concurrent.futures import ThreadPoolExecutor as _TPE
        ids = [str(i) for i in ids][:200]
        results = {}
        with _TPE(max_workers=16) as ex:
            futures = {i: ex.submit(self.power, i, on) for i in ids}
            for i, fut in futures.items():
                try:
                    ok, msg = fut.result()
                except KeyError:
                    ok, msg = False, "device not found"
                results[i] = {"ok": ok, "message": msg}
        return results

    # ---------- phone control (PIN) ----------
    @staticmethod
    def _pin_hash(salt, pin):
        return hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), salt.encode("utf-8"), 60000).hex()

    def phone_settings(self, data):
        with self.lock:
            if "pin" in data and data["pin"] is not None:
                pin = str(data["pin"]).strip()
                if pin and not re.fullmatch(r"\d{4,8}", pin):
                    raise ValidationError("The phone PIN must be 4 to 8 digits.")
                if pin:
                    self.phone["salt"] = uuid.uuid4().hex
                    self.phone["pin_hash"] = self._pin_hash(self.phone["salt"], pin)
                else:
                    self.phone["salt"] = self.phone["pin_hash"] = ""
                self.phone["tokens"] = {}          # a new PIN signs every phone out
            if "can_edit" in data:
                self.phone["can_edit"] = bool(data["can_edit"])
            if "pin_actions" in data:
                self.phone["pin_actions"] = bool(data["pin_actions"])
            if data.get("signout_all"):
                self.phone["tokens"] = {}
        self.save()

    def _pin_try(self, pin, ip):
        """-> "" when the PIN is right, else the reason. 5 wrong PINs lock that address out for a minute (8: 5 minutes)."""
        now = time.time()
        with self.lock:
            fails, until = self.pin_fails.get(ip, [0, 0.0])
            if until > now:
                return "Too many wrong PINs. Try again in %d s." % int(until - now + 1)
            salt, want = self.phone["salt"], self.phone["pin_hash"]
        import hmac
        if not hmac.compare_digest(self._pin_hash(salt, str(pin or "").strip()), want):
            with self.lock:
                fails += 1
                self.pin_fails[ip] = [fails, now + (60 if fails >= 5 else 0) * (1 if fails < 8 else 5)]
            return "Wrong PIN." + (" Locked for a minute." if fails >= 5 else "")
        with self.lock:
            self.pin_fails.pop(ip, None)
        return ""

    def action_pin(self, pin, ip, unlock=False):
        """Power / input / buttons / routing from any screen: "" = go ahead, else why not (PIN missing / wrong / locked out).
        Only when a PIN is set and Settings > Phone control > Ask for the PIN is on (the default). unlock = the page's
        "Controls locked" button: the PIN whenever one is set (that setting doesn't matter)."""
        with self.lock:
            if not (self.phone["pin_hash"] and (unlock or self.phone.get("pin_actions", True))):
                return ""
        if not str(pin or "").strip():
            return "Type the PIN to do this."
        return self._pin_try(pin, ip)

    def _admin_try(self, key, ip):
        """The restart passkey (not the phone PIN): "" when right, else why. 5 wrong lock that address out for a minute (8: 5 min)."""
        now = time.time()
        with self.lock:
            fails, until = self.admin_fails.get(ip, [0, 0.0])
            if until > now:
                return "Too many wrong passkeys. Try again in %d s." % int(until - now + 1)
            salt, want = self.admin["salt"], self.admin["hash"]
        if not want:
            return "No restart passkey is set yet."
        if not hmac.compare_digest(self._pin_hash(salt, str(key or "")), want):
            with self.lock:
                fails += 1
                self.admin_fails[ip] = [fails, now + (60 if fails >= 5 else 0) * (1 if fails < 8 else 5)]
            return "Wrong passkey." + (" Locked for a minute." if fails >= 5 else "")
        with self.lock:
            self.admin_fails.pop(ip, None)
        return ""

    def set_admin_key(self, new, current, ip):
        """Set / change the restart passkey (6-64 characters, not the phone PIN). Changing needs the current one."""
        new = str(new or "")
        if self.admin["hash"]:
            why = self._admin_try(current, ip)
            if why:
                raise ValidationError(why if why != "Wrong passkey." else "The current passkey is wrong.")
        if not 6 <= len(new) <= 64 or not new.strip():
            raise ValidationError("The passkey needs 6 to 64 characters (letters, numbers, anything).")
        with self.lock:
            if self.phone["pin_hash"] and hmac.compare_digest(self._pin_hash(self.phone["salt"], new.strip()), self.phone["pin_hash"]):
                raise ValidationError("Use something other than the phone PIN: the passkey is the second lock.")
            self.admin = {"salt": uuid.uuid4().hex, "hash": ""}
            self.admin["hash"] = self._pin_hash(self.admin["salt"], new)
            self.save()
        self.add_event("INFO", None, "restart passkey %s" % ("changed" if current else "set"))

    def phone_login(self, pin, ip, ua):
        """-> (token, "") or (None, reason). 5 wrong PINs lock that phone out for a minute."""
        now = time.time()
        with self.lock:
            if not self.phone["pin_hash"]:
                return None, "No phone PIN is set. Set one on the show laptop: Settings > Phone control."
        why = self._pin_try(pin, ip)
        if why:
            return None, why
        token = uuid.uuid4().hex + uuid.uuid4().hex
        with self.lock:
            tokens = self.phone["tokens"]
            tokens[hashlib.sha256(token.encode()).hexdigest()] = {"ip": ip, "device": describe_user_agent(ua)[0] or "browser", "at": now_ts()}
            while len(tokens) > 30:                 # keep the 30 newest phones
                tokens.pop(min(tokens, key=lambda k: tokens[k].get("at", 0)))
        self.save()
        return token, ""

    def phone_check(self, token):
        if not token or len(token) > 100:
            return False
        with self.lock:
            return bool(self.phone["pin_hash"]) and hashlib.sha256(token.encode()).hexdigest() in self.phone["tokens"]

    def phone_logout(self, token):
        with self.lock:
            found = self.phone["tokens"].pop(hashlib.sha256((token or "").encode()).hexdigest(), None)
        if found:
            self.save()

    def save(self):
        with self.lock:
            self._ensure_groups()
            data = {
                "show_name": self.show_name,
                "settings": self.settings,
                "devices": self.devices,
                "ignored_ips": sorted(self.ignored_ips),
                "groups": self.groups,
                "phone": self.phone,
                "alerts": self.alerts,
                "schedule": self.schedule,
                "slots": self.slots,
                "slot_plans": self.slot_plans,
                "client": self.client,
                "updates": self.updates,
                "connections": self.connections,
                "admin_key": self.admin,
                "current_show": self.current_show,
                "maintenance": self.maint,
                "acked": self.ack_saved,
            }
            tmp = self.config_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(data, fh, indent=2, ensure_ascii=False)
            os.replace(tmp, self.config_path)
            if self.current_show:          # the open show's file follows every change
                try:
                    self._write_json(self._show_path(self.current_show), self._show_data())
                except (OSError, ValidationError) as exc:
                    safe_print("! Couldn't save the show file %s (%s)" % (self.current_show, exc))

    def _clamp_settings(self):
        s = self.settings
        s["interval"] = min(60.0, max(0.5, float(s["interval"])))
        s["timeout_ms"] = min(10000, max(100, int(s["timeout_ms"])))
        s["fail_threshold"] = min(20, max(1, int(s["fail_threshold"])))
        s["warn_latency_ms"] = min(10000, max(1, int(s["warn_latency_ms"])))
        s["watch_new"] = bool(s.get("watch_new", True))
        s["watch_minutes"] = min(60, max(1, int(s.get("watch_minutes", 5))))
        s["problems_first"] = bool(s.get("problems_first", False))
        s["hot_c"] = min(110, max(40, int(s.get("hot_c", 85))))
        s["busy_pct"] = min(100, max(30, int(s.get("busy_pct", 95))))

    # ---------- events ----------
    def add_event(self, kind, dev, detail=""):
        ev = {
            "ts": now_ts(),
            "kind": kind,                      # DOWN | UP | INFO
            "device_id": dev.get("id") if dev else None,
            "name": dev.get("name") if dev else "",
            "host": dev.get("host") if dev else "",
            "group": dev.get("group") if dev else "",
            "critical": bool(dev.get("critical")) if dev else False,
            "detail": detail,
            "maint": bool(dev and self.in_maint(dev.get("id"))),     # during maintenance: logged, but no alerts
            "net": bool(dev) and (bool(self.net_lost) or (kind in ("UP", "SIGOK") and now_ts() < self.net_quiet_until)),   # part of a whole-network outage
        }
        self.events.append(ev)
        self._write_log(ev)
        if self.notifier is not None:
            self.notifier.on_event(ev)
        if self.history is not None:
            self.history.on_event(ev)
        stamp = datetime.fromtimestamp(ev["ts"]).strftime("%H:%M:%S")
        safe_print("[%s] %-5s %s %s %s" % (stamp, kind, ev["name"], ev["host"], detail))

    def _write_log(self, ev):
        try:
            os.makedirs(LOG_DIR, exist_ok=True)
            path = os.path.join(LOG_DIR, datetime.fromtimestamp(ev["ts"]).strftime("%Y-%m-%d") + ".csv")
            new_file = not os.path.exists(path)
            with open(path, "a", newline="", encoding="utf-8-sig") as fh:
                writer = csv.writer(fh)
                if new_file:
                    writer.writerow(["time", "event", "device", "host", "group", "critical", "detail"])
                writer.writerow([fmt_ts(ev["ts"]), ev["kind"], ev["name"], ev["host"],
                                 ev["group"], "yes" if ev["critical"] else "", ev["detail"]])
        except OSError:
            pass

    # ---------- checking ----------
    @staticmethod
    def check_device(dev, timeout_ms, cache=None):
        """Run one check. Always returns a dict with 'latency' (None = no answer)."""
        check = dev["check"]
        if check == "tcp":
            return {"latency": tcp_once(dev["host"], dev["port"], timeout_ms)}
        if check == "pjlink":
            return pjlink_check(dev["host"], dev.get("port") or PJLINK_PORT, dev.get("password", ""),
                                timeout_ms, cache if cache is not None else {})
        if check == "command":
            return command_check(dev["host"], dev.get("port"), dev.get("command", ""), dev.get("expect", ""), timeout_ms)
        if check == "http":
            return http_check(dev["host"], dev.get("port"), dev.get("path") or "/", dev.get("expect", ""), timeout_ms)
        return {"latency": ping_once(dev["host"], timeout_ms)}

    def run_round(self):
        with self.lock:
            now = now_ts()
            if self.maint:
                self._maint_tick()
            targets = []
            for d in self.devices:
                if not d.get("enabled", True):
                    continue
                rt = self.runtime.setdefault(d["id"], DeviceRuntime())
                if d["check"] in SIGNAL_CHECKS and rt.last_check and now - rt.last_check < SIGNAL_MIN_GAP:
                    continue  # don't hammer control ports
                targets.append((dict(d), rt.cache))
            timeout_ms = self.settings["timeout_ms"]
        if not targets:
            return
        futures = [(d, self.pool.submit(self.check_device, d, timeout_ms, cache)) for d, cache in targets]
        results = []
        for dev, fut in futures:
            try:
                results.append((dev, fut.result()))
            except Exception:  # never let one bad check kill the loop
                results.append((dev, {"latency": None}))
        with self.lock:
            self._net_guard(results)
            for dev, result in results:
                self._apply_result(dev, result)
            if self._ack_tidy():
                self.expect_changed = True
            if self.expect_changed:
                self.expect_changed = False
                self.save()

    NET_MIN = 4               # devices (not this computer) that must all fail together

    def _net_guard(self, results):
        """Every device stops answering in the same round: that's Show Monitor's own network (cable, Wi-Fi, main switch),
        not N separate faults. One NO DEVICE ANSWERS event instead of N alerts (call with the lock held)."""
        local = set(local_ipv4_addresses())
        loop_ok = os.environ.get("SHOWMON_NET_GUARD_LOOPBACK") == "1"      # tests: fakes on 127.0.0.x count as network devices
        remote = [r for d, r in results if (loop_ok and d["host"] != "127.0.0.1" or not d["host"].startswith("127."))
                  and d["host"].lower() != "localhost" and d["host"] not in local]
        t = now_ts()
        if any((r or {}).get("latency") is not None for r in remote):
            self.net_last_ok = t
            if self.net_lost:
                announced = self.net_lost.get("announced")
                since = self.net_lost["since"]
                self.net_lost = None
                if announced:
                    self.net_quiet_until = t + max(8, 3 * self.settings["interval"])      # the "back online" wave that follows is part of it
                    self.add_event("UP", None, "Network back: devices answer again (no answer for %s)" % fmt_duration(t - since))
            return
        if len(remote) < self.NET_MIN:
            return
        if self.net_lost is None:
            self.net_lost = {"since": t, "rounds": 0, "announced": False}
        self.net_lost["rounds"] += 1
        if not self.net_lost["announced"] and self.net_lost["rounds"] >= self.settings["fail_threshold"]:
            self.net_lost["announced"] = True
            no_ip = not [ip for ip in local if not ip.startswith(("127.", "169.254."))]
            self.add_event("DOWN", None, ("NO DEVICE ANSWERS: this computer has no network connection (cable / Wi-Fi?)" if no_ip else
                                          "NO DEVICE ANSWERS: none of the %d devices answers - Show Monitor's own network is probably down "
                                          "(its cable / Wi-Fi, or the main switch)" % len(remote)))


    def _apply_signal(self, dev, rt, result, t, threshold):
        ok = result.get("signal_ok")
        text = result.get("signal_text") or ""
        info = result.get("info") or {}
        old = rt.info or {}
        if rt.info is not None and dev["check"] == "pjlink":
            if info.get("power") and old.get("power") and info["power"] != old["power"]:
                self.add_event("INFO", dev, "power: %s -> %s" % (old["power"], info["power"]))
            commanded = rt.cache.get("cmd_input") or (None, 0)
            if info.get("power") == "On" and old.get("input_label") and info.get("input_label") \
                    and info["input_label"] != old["input_label"] \
                    and not (commanded[0] == info.get("input") and time.time() - commanded[1] < 20):
                self.add_event("INFO", dev, "input changed: %s -> %s" % (old["input_label"], info["input_label"]))
            new_errors = set(info.get("errors") or []) - set(old.get("errors") or [])
            if new_errors:
                self.add_event("INFO", dev, "projector reports: " + ", ".join(sorted(new_errors)))
        pw = info.get("power")
        if dev["check"] == "pjlink" and pw in ("On", "Warming up", "Standby", "Cooling down"):   # real on / off times ("Unknown" in between ignored)
            on_now = pw in ("On", "Warming up")
            if rt.pj_last_on is not None and on_now != rt.pj_last_on:
                if on_now:
                    rt.on_at = t
                else:
                    rt.off_at = t
            rt.pj_last_on = on_now
        if dev["check"] == "pjlink" and info.get("power") in ("Standby", "Cooling down"):
            rt.pj_off_seen = True
        elif dev["check"] == "pjlink" and info.get("power") in ("On", "Warming up") \
                and not (rt.power_off_at and t - rt.power_off_at < POWER_OFF_GRACE):
            # Marked "switched off on purpose", but the projector itself says it's on. Believe the projector, so it's
            # watched again instead of sitting grey "OFF" while it runs (Osaka, 14 Oct 2026: switched off in Show
            # Monitor on an off day, the museum's own timer switched them on the next day).
            why = None
            if dev.get("power_expect") == "off":
                if rt.pj_off_seen:            # it was off (or Show Monitor just started) and came on: timer, remote...
                    why = "switched on outside Show Monitor (projector says %s)" % info["power"].lower()
                elif rt.power_off_at:         # Show Monitor switched it off, it said OK, but it never went off
                    why = "still on %s after Show Monitor switched it off" % fmt_duration(t - rt.power_off_at)
            if why:
                dev["power_expect"] = "on"
                self.expect_changed = True    # run_round saves once after all the results
                self.add_event("INFO", dev, why + " - watching it again")
            rt.pj_off_seen = False
            rt.power_off_at = None
        rt.info = info
        rt.signal_text = text
        if ok is False:
            rt.sig_bad += 1
            if rt.sig_state != "bad" and rt.sig_bad >= SIGNAL_THRESHOLD:
                rt.sig_state, rt.sig_since, rt.sig_acked = "bad", t, self._ack_kept(dev["id"], "sig")
                where = info.get("input_label")
                self.add_event("NOSIG", dev, (text or "check failed") + ((" on " + where) if where else ""))
        else:
            new_state = "ok" if ok else "na"
            if rt.sig_state == "bad":
                if ok:
                    self.add_event("SIGOK", dev, "signal back: %s (after %s)" % (text, fmt_duration(t - (rt.sig_since or t))))
                else:
                    self.add_event("INFO", dev, "signal check paused: %s" % (text or "n/a"))
            if new_state != rt.sig_state:
                rt.sig_since = t
            rt.sig_state, rt.sig_bad = new_state, 0

    def _apply_result(self, dev_snapshot, result):
        if not isinstance(result, dict):
            result = {"latency": result}
        latency = result.get("latency")
        dev = self._find(dev_snapshot["id"])
        if dev is None or dev["host"] != dev_snapshot["host"] or dev["check"] != dev_snapshot["check"] \
                or dev.get("port") != dev_snapshot.get("port") or not dev.get("enabled", True):
            return  # device was edited / removed / paused while the check ran
        rt = self.runtime.setdefault(dev["id"], DeviceRuntime())
        t = now_ts()
        rt.last_check = t
        rt.checks += 1
        rt.history.append(None if latency is None else round(latency, 2))
        threshold = self.settings["fail_threshold"]

        if latency is not None:
            rt.ok += 1
            rt.latency = round(latency, 2)
            rt.last_seen = t
            rt.fails = 0
            rejoined = False
            if dev.get("self_power") and not dev.get("spare") and not rt.down_logged and                     (rt.status == "down" or (rt.status == "unknown" and rt.checks > 1)):
                rejoined = True        # it switched itself on: one friendly line instead of "online"
                self.add_event("INFO", dev, "switched on by itself - answering, no problems")
            if dev.get("spare") and rt.status != "up":
                # a spare that answers (plugged back in): it's part of its group again, alarms as usual from now on
                dev["spare"] = False
                self.expect_changed = True
                rt.down_logged = False
                rejoined = True        # this line is its only message (no extra "online")
                self.add_event("INFO", dev, "spare is answering again - back in %s" % (dev.get("group") or "its group"))
            if rt.status != "up":
                if rejoined:
                    pass
                elif rt.status == "down" and rt.down_logged:
                    outage = t - (rt.down_since or rt.since)
                    self.add_event("UP", dev, "back online after %s" % fmt_duration(outage))
                elif rt.status == "down" or (rt.status == "unknown" and rt.checks > 1):
                    self.add_event("UP", dev, "online")
                rt.down_logged = False
                rt.status = "up"
                rt.since = t
                rt.acked = False
                rt.down_since = None
        else:
            rt.latency = None
            rt.fails += 1
            self_off = self_power_may_be_off(dev)
            quiet = dev.get("power_expect") == "off" or bool(dev.get("spare")) or self_off or bool(rt.power_grace_until and t < rt.power_grace_until)
            if rt.status != "down" and rt.fails >= threshold:
                if self_off and rt.status == "up" and not dev.get("spare"):
                    self.add_event("INFO", dev, "switched off by itself (as planned)")
                rt.status = "down"
                rt.since = t
                rt.down_since = t
                rt.acked = self._ack_kept(dev["id"], "down")
                rt.down_logged = not quiet
                if not quiet:
                    self.add_event("DOWN", dev, ("no response (%d checks)" % rt.fails) if rt.last_seen else
                                   "not answering since Show Monitor started (%d checks)" % rt.fails)
            elif rt.status == "down" and not rt.down_logged and not quiet:
                # it was switched off / starting, but now it should be on and still isn't
                rt.since = rt.down_since = t
                rt.acked = False
                rt.down_logged = True
                self.add_event("DOWN", dev, "no response (should be on)")
        if latency is not None and "signal_ok" in result:
            self._apply_signal(dev, rt, result, t, threshold)

    def loop(self):
        while not self.stop_flag.is_set():
            started = time.time()
            self.round_busy = True
            try:
                self.run_round()
            except Exception as exc:  # keep running no matter what
                print("! check round error:", exc)
            self.round_done = time.time()
            self.round_busy = False
            self.round_count += 1
            wait = max(0.05, self.settings["interval"] - (time.time() - started))
            self.wake.wait(wait)
            self.wake.clear()

    # ---------- device CRUD ----------
    def _find(self, dev_id):
        for d in self.devices:
            if d["id"] == dev_id:
                return d
        return None

    def add_device(self, data):
        with self.lock:
            dev = clean_device(data)
            while self._find(dev["id"]):
                dev["id"] = uuid.uuid4().hex[:10]
            self.devices.append(dev)
            self.runtime[dev["id"]] = DeviceRuntime()
            self.save()
            self.add_event("INFO", dev, "device added")
        self.wake.set()
        return dev

    def update_device(self, dev_id, data):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            keys = ("host", "check", "port", "enabled", "command", "expect", "path", "password")
            before = tuple(dev.get(k) for k in keys)
            updated = clean_device(data, existing=dev)
            dev.clear()
            dev.update(updated)
            after = tuple(dev.get(k) for k in keys)
            if before != after:
                self.runtime[dev_id] = DeviceRuntime()
            self.save()
        self.wake.set()
        return dev

    def delete_device(self, dev_id):
        with self.lock:
            dev = self._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            self.devices.remove(dev)
            self.runtime.pop(dev_id, None)
            self.save()
            self.add_event("INFO", dev, "device removed")

    @staticmethod
    def _target_key(d):
        check = d["check"]
        return (d["host"].lower(), check,
                d.get("port") if check != "ping" else None,
                d.get("command", "") if check == "command" else "",
                d.get("path", "") if check == "http" else "")

    def _same_target(self, a, b):
        return self._target_key(a) == self._target_key(b)

    def add_devices(self, items):
        """Add many devices at once. All-or-nothing: if any row is invalid nothing is
        added and the errors come back per row, so the user can fix and resend."""
        if not isinstance(items, list) or not items:
            raise ValidationError("Nothing to add.")
        if len(items) > MAX_BULK:
            raise ValidationError("Too many rows at once (max %d)." % MAX_BULK)
        with self.lock:
            cleaned, errors = [], []
            for idx, raw in enumerate(items):
                if not isinstance(raw, dict):
                    errors.append({"index": idx, "error": "Invalid row."})
                    continue
                try:
                    dev = clean_device(raw)
                except ValidationError as exc:
                    errors.append({"index": idx, "error": str(exc)})
                    continue
                dup = next((d for d in self.devices if self._same_target(d, dev)), None)
                if dup:
                    errors.append({"index": idx, "error": "Already monitored as \"%s\"." % dup["name"]})
                    continue
                dup = next((c for c in cleaned if self._same_target(c, dev)), None)
                if dup:
                    errors.append({"index": idx, "error": "Same IP/check as another row (%s)." % dup["name"]})
                    continue
                cleaned.append(dev)
            if errors:
                return [], errors
            for dev in cleaned:
                while self._find(dev["id"]) or any(c is not dev and c["id"] == dev["id"] for c in cleaned):
                    dev["id"] = uuid.uuid4().hex[:10]
                self.devices.append(dev)
                self.runtime[dev["id"]] = DeviceRuntime()
            self.save()
            self.add_event("INFO", {"name": "%d devices" % len(cleaned), "host": "", "group": ""}, "added in one go")
        self.wake.set()
        return cleaned, []

    def bulk_update(self, ids, changes):
        allowed = {k: changes[k] for k in ("group", "enabled", "critical", "spare", "self_power") if k in changes}
        if not allowed:
            raise ValidationError("Nothing to change.")
        ids = set(str(i) for i in ids)
        with self.lock:
            count = 0
            for dev in self.devices:
                if dev["id"] not in ids:
                    continue
                before = dev.get("enabled", True)
                updated = clean_device(allowed, existing=dev)
                dev.clear()
                dev.update(updated)
                if dev.get("enabled", True) != before:
                    self.runtime[dev["id"]] = DeviceRuntime()
                count += 1
            if count:
                self.save()
        self.wake.set()
        return count

    def bulk_delete(self, ids):
        ids = set(str(i) for i in ids)
        with self.lock:
            keep = [d for d in self.devices if d["id"] not in ids]
            removed = len(self.devices) - len(keep)
            if removed:
                self.devices = keep
                for i in ids:
                    self.runtime.pop(i, None)
                self.save()
                self.add_event("INFO", {"name": "%d devices" % removed, "host": "", "group": ""}, "removed")
        return removed

    def reorder(self, ids):
        with self.lock:
            lookup = {d["id"]: d for d in self.devices}
            ordered = [lookup.pop(i) for i in ids if i in lookup]
            ordered.extend(lookup.values())
            self.devices = ordered
            self.save()

    # ---------- maintenance / rehearsal: no alarms or alerts for chosen devices until a time ----------
    def in_maint(self, dev_id, t=None):
        m = self.maint.get(dev_id)
        return bool(m and m["until"] > (t or now_ts()))

    def _maint_names(self, devs):
        """'Projection (all 6), Media 1' - whole groups by their name, the rest one by one."""
        ids = set(d["id"] for d in devs)
        parts, done = [], set()
        for d in devs:
            g = d.get("group") or ""
            if g in done:
                continue
            members = [x for x in self.devices if (x.get("group") or "") == g]
            if len(members) > 1 and all(x["id"] in ids for x in members):
                parts.append("%s (all %d)" % (g or "Other", len(members)))
                done.add(g)
        parts += [d["name"] for d in devs if (d.get("group") or "") not in done]
        text = ", ".join(parts)
        return text if len(text) <= 300 else text[:297] + "..."

    def start_maint(self, ids, minutes=None, until=None, note=""):
        with self.lock:
            want = set(str(i) for i in (ids or []))
            devs = [d for d in self.devices if d["id"] in want]
            if not devs:
                raise ValidationError("Pick the devices or groups for maintenance.")
            t = now_ts()
            if until:
                m = re.fullmatch(r"\s*(\d{1,2})[:.](\d{2})\s*", str(until))
                if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
                    raise ValidationError("Write the end time like 15:00.")
                end = datetime.now().replace(hour=int(m.group(1)), minute=int(m.group(2)), second=0, microsecond=0)
                if end.timestamp() <= t + 30:
                    end += timedelta(days=1)          # 08:00 when it's already 14:00 = tomorrow morning
                end_ts = end.timestamp()
            else:
                try:
                    minutes = int(minutes)
                except (TypeError, ValueError):
                    raise ValidationError("How long should maintenance last?")
                if not 1 <= minutes <= 24 * 60:
                    raise ValidationError("Maintenance can last 1 minute to 24 hours.")
                end_ts = t + minutes * 60
            if end_ts - t > 24 * 3600 + 60:
                raise ValidationError("Maintenance can last 24 hours at most.")
            note = re.sub(r"\s+", " ", str(note or "")).strip()[:80]
            for d in devs:
                self.maint[d["id"]] = {"until": end_ts, "note": note}
            self.save()
            self.add_event("INFO", None, "Maintenance until %s%s: %s - no alarms or alerts for them" % (
                datetime.fromtimestamp(end_ts).strftime("%H:%M"), (" (" + note + ")") if note else "", self._maint_names(devs)))
        return {"until": end_ts, "count": len(devs)}

    def end_maint(self, ids=None):
        with self.lock:
            keys = [k for k in self.maint if ids is None or not ids or k in set(ids)]
            n = self._finish_maint(keys, "ended")
            self.save()
        return n

    def _finish_maint(self, keys, why):
        """Maintenance over: anything still offline / without signal alarms and alerts from now on (call with the lock held)."""
        devs = [d for d in self.devices if d["id"] in set(keys)]
        for k in keys:
            self.maint.pop(k, None)
        if not devs:
            return 0
        self.add_event("INFO", None, "Maintenance %s: %s" % (why, self._maint_names(devs)))
        for d in devs:
            rt = self.runtime.get(d["id"])
            if not rt or not d.get("enabled", True) or d.get("power_expect") == "off":
                continue
            if rt.status == "down":
                rt.acked, rt.down_logged = False, True
                self.add_event("DOWN", d, "still offline after maintenance")
            elif rt.sig_state == "bad":
                rt.sig_acked = False
                self.add_event("NOSIG", d, "still no signal after maintenance: %s" % (rt.signal_text or "check failed"))
        return len(devs)

    def _maint_tick(self):
        t = now_ts()
        known = set(d["id"] for d in self.devices)
        for k in [k for k in self.maint if k not in known]:     # removed, or another show opened
            self.maint.pop(k, None)
        done = [k for k, v in self.maint.items() if v["until"] <= t]
        if done:
            self._finish_maint(done, "time up")
            self.save()

    def _ack_kept(self, dev_id, kind):
        """Was this device acknowledged (offline / no signal / no audio) before a restart, and hasn't come back since?"""
        return kind in self.ack_saved.get(dev_id, ())

    def _ack_tidy(self):
        """A device that came back forgets its kept acknowledgement (the next failure alarms as usual). True when changed.
        Not on "unknown" / "na" (right after a start, before the first answer)."""
        changed = False
        ids = {d["id"] for d in self.devices}
        for dev_id, kinds in list(self.ack_saved.items()):
            rt = self.runtime.get(dev_id)
            keep = [] if dev_id not in ids else [k for k in kinds if not rt or not (
                (k == "down" and rt.status == "up") or (k == "sig" and rt.sig_state == "ok") or (k == "aud" and rt.aud_state in ("ok", "loud")))]
            if keep != kinds:
                changed = True
                if keep:
                    self.ack_saved[dev_id] = keep
                else:
                    self.ack_saved.pop(dev_id, None)
        return changed

    def ack(self, dev_id=None):
        with self.lock:
            for d in self.devices:
                if dev_id is None or d["id"] == dev_id:
                    rt = self.runtime.get(d["id"])
                    kinds = set(self.ack_saved.get(d["id"], ()))
                    if rt and rt.status == "down":
                        rt.acked = True
                        kinds.add("down")
                    if rt and rt.sig_state == "bad":
                        rt.sig_acked = True
                        kinds.add("sig")
                    if rt and rt.aud_state == "silent":
                        rt.aud_acked = True
                        kinds.add("aud")
                    if kinds:
                        self.ack_saved[d["id"]] = sorted(kinds)
        self.save()     # kept over a restart

    def test_check(self, data):
        """Run a check once with the given (unsaved) settings - for the Test button."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("password") and not data.get("clear_password"):
                dev["password"] = existing.get("password", "")
            timeout_ms = max(self.settings["timeout_ms"], 2000)
        result = self.check_device(dev, timeout_ms, {})
        out = {"reachable": result.get("latency") is not None, "latency": result.get("latency")}
        for key in ("signal_ok", "signal_text", "info", "raw"):
            if key in result:
                out[key] = result[key]
        return out

    def test_camera(self, data):
        """Grab one picture with the given (unsaved) camera settings - for the Test camera button."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("cam_password") and not data.get("clear_cam_password"):
                dev["cam_password"] = existing.get("cam_password", "")
        if dev["cam_mode"] == "none":
            raise ValidationError("Pick a camera source first.")
        started = time.time()
        live, probes = [], []
        if dev["cam_mode"] == "ffmpeg" and ffmpeg_available():
            for q in (("hd", "sd") if dev.get("cam_url_sd") else ("hd",)):
                t = threading.Thread(target=lambda q=q: live.append(live_probe(dev, q)), daemon=True)
                t.start()
                probes.append(t)
        ok, error, jpg = camera_grab(dev)
        for t in probes:
            t.join(20)
        live.sort(key=lambda x: x["q"])
        where = redact(camera_url(dev)) if dev["cam_mode"] != "ndi" else \
            ("NDI source: " + dev["cam_url"] if dev["cam_url"] else "NDI source at " + dev["host"])
        if not ok:
            return {"ok": False, "error": error, "url": where, "live": live}
        where = error or where   # on success camera_grab returns which source it actually used
        size = jpeg_size(jpg)
        return {"ok": True, "image": "data:image/jpeg;base64," + base64.b64encode(jpg).decode("ascii"),
                "size": "%dx%d" % size if size else "", "kb": round(len(jpg) / 1024.0), "ms": int((time.time() - started) * 1000),
                "url": where, "live": live}

    def test_matrix(self, data):
        """'Test matrix' button: read the routing with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("matrix_password") and not data.get("clear_matrix_password"):
                dev["matrix_password"] = existing.get("matrix_password", "")
        if dev.get("matrix", "none") == "none":
            return {"ok": False, "message": "Pick the matrix model first."}
        return matrix_test(dev)

    def test_snmp(self, data):
        """'Test SNMP' button: read the switch with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("snmp_community") and not data.get("clear_snmp_community"):
                dev["snmp_community"] = existing.get("snmp_community", "")
        return snmp_test(dev)

    def test_ptz(self, data):
        """'Test PTZ' button: talk to the camera with the given (unsaved) settings."""
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            dev = clean_device(dict(data, name=data.get("name") or "test"))
            if existing and not data.get("cam_password") and not data.get("clear_cam_password"):
                dev["cam_password"] = existing.get("cam_password", "")
        return ptz_test(dev)

    def update_settings(self, data):
        with self.lock:
            if "show_name" in data:
                self.show_name = (str(data["show_name"]).strip() or APP_NAME)[:80]
            for key, default in DEFAULT_SETTINGS.items():
                if key in data:
                    try:
                        self.settings[key] = type(default)(data[key])
                    except (TypeError, ValueError):
                        raise ValidationError("Invalid value for %s." % key)
            self._clamp_settings()
            self.save()
        self.wake.set()

    # ---------- CSV ----------
    CSV_FIELDS = ["name", "host", "group", "check", "port", "notes", "critical", "enabled",
                  "command", "expect", "path", "signal_alarm",
                  "mac", "power_method", "power_on", "power_off", "power_port",
                  "cam_mode", "cam_url", "cam_user", "cam_fps",
                  "ptz_proto", "ptz_port", "ptz_presets",
                  "audio_src", "audio_host", "audio_port", "audio_points", "audio_silence_db", "audio_silence_s", "audio_loud_db",
                  "audio_hours", "stats", "stats_port", "watch_procs", "watch_displays", "snmp", "snmp_port",
                  "matrix", "matrix_port", "matrix_inputs", "matrix_outputs", "matrix_route_cmd",
                  "cam_url_sd"]   # passwords / communities never exported

    def export_devices_csv(self):
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(self.CSV_FIELDS)
        with self.lock:
            for d in self.devices:
                writer.writerow([
                    d["name"], d["host"], d["group"], d["check"], d.get("port") or "",
                    d.get("notes", ""), "yes" if d.get("critical") else "",
                    "yes" if d.get("enabled", True) else "no",
                    d.get("command", ""), d.get("expect", ""), d.get("path", ""),
                    "yes" if d.get("signal_alarm", True) else "no",
                    d.get("mac", ""), d.get("power_method", "none"), d.get("power_on", ""), d.get("power_off", ""),
                    d.get("power_port") or "",
                    d.get("cam_mode", "none"), d.get("cam_url", ""), d.get("cam_user", ""), d.get("cam_fps", 5),
                    d.get("ptz_proto", "none"), d.get("ptz_port") or "",
                    "; ".join(("%d %s" % (p["num"], p["label"])).strip() for p in d.get("ptz_presets") or []),
                    d.get("audio_src", "none"), d.get("audio_host", ""), d.get("audio_port") or "",
                    "; ".join(("%s %s" % (p["key"], p["label"])).strip() for p in d.get("audio_points") or []),
                    d.get("audio_silence_db", -60), d.get("audio_silence_s", 10),
                    "" if d.get("audio_loud_db") is None else d.get("audio_loud_db"), d.get("audio_hours", ""),
                    d.get("stats", "auto"), d.get("stats_port") or "",
                    "; ".join(d.get("watch_procs") or []), d.get("watch_displays") or "",
                    d.get("snmp", "off"), d.get("snmp_port") or "",
                    d.get("matrix", "none"), d.get("matrix_port") or "", d.get("matrix_inputs") or "", d.get("matrix_outputs") or "",
                    d.get("matrix_route_cmd", ""), d.get("cam_url_sd", ""),
                ])
        return buf.getvalue()

    def import_devices_csv(self, text):
        reader = csv.DictReader(io.StringIO(text.lstrip("﻿")))
        if not reader.fieldnames or "name" not in [f.strip().lower() for f in reader.fieldnames]:
            raise ValidationError("CSV needs a header row with at least: name, host")
        added, errors = 0, []

        def truthy(v, default):
            v = str(v or "").strip().lower()
            if not v:
                return default
            return v in ("1", "yes", "y", "true", "x", "on")

        for lineno, row in enumerate(reader, start=2):
            row = {(k or "").strip().lower(): (v or "").strip() for k, v in row.items()}
            if not row.get("name") and not row.get("host"):
                continue
            data = {
                "name": row.get("name"),
                "host": row.get("host") or row.get("ip"),
                "group": row.get("group"),
                "check": (row.get("check") or "ping").lower(),
                "port": row.get("port") or None,
                "notes": row.get("notes"),
                "critical": truthy(row.get("critical"), False),
                "enabled": truthy(row.get("enabled"), True),
                "command": row.get("command") or "",
                "expect": row.get("expect") or "",
                "path": row.get("path") or "",
                "signal_alarm": truthy(row.get("signal_alarm"), True),
                "password": row.get("password") or "",
                "mac": row.get("mac") or "",
                "power_method": row.get("power_method") or "",
                "power_on": row.get("power_on") or "",
                "power_off": row.get("power_off") or "",
                "power_port": row.get("power_port") or None,
                "cam_mode": (row.get("cam_mode") or "none").lower(),
                "cam_url": row.get("cam_url") or "",
                "cam_url_sd": row.get("cam_url_sd") or "",
                "cam_user": row.get("cam_user") or "",
                "cam_password": row.get("cam_password") or "",
                "cam_fps": row.get("cam_fps") or 5,
                "ptz_proto": (row.get("ptz_proto") or "none").lower(),
                "ptz_port": row.get("ptz_port") or None,
                "ptz_presets": row.get("ptz_presets") or "",
                "audio_src": (row.get("audio_src") or "none").lower(),
                "audio_host": row.get("audio_host") or "",
                "audio_port": row.get("audio_port") or None,
                "audio_points": row.get("audio_points") or "",
                "audio_silence_db": row.get("audio_silence_db") or -60,
                "audio_silence_s": row.get("audio_silence_s") or 10,
                "audio_loud_db": row.get("audio_loud_db") if "audio_loud_db" in row else -3,
                "audio_hours": row.get("audio_hours") or "",
                "stats": row.get("stats") or "auto",
                "stats_port": row.get("stats_port") or None,
                "watch_procs": row.get("watch_procs") or "",
                "watch_displays": row.get("watch_displays") or 0,
                "snmp": row.get("snmp") or "off",
                "snmp_port": row.get("snmp_port") or None,
                "matrix": row.get("matrix") or "none",
                "matrix_port": row.get("matrix_port") or None,
                "matrix_inputs": row.get("matrix_inputs") or None,
                "matrix_outputs": row.get("matrix_outputs") or None,
                "matrix_route_cmd": row.get("matrix_route_cmd") or "",
                "matrix_password": row.get("matrix_password") or "",
            }
            try:
                self.add_device(data)
                added += 1
            except ValidationError as exc:
                errors.append("Line %d: %s" % (lineno, exc))
        return added, errors

    def export_events_csv(self):
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(["time", "event", "device", "host", "group", "critical", "detail"])
        with self.lock:
            for ev in self.events:
                writer.writerow([fmt_ts(ev["ts"]), ev["kind"], ev["name"], ev["host"],
                                 ev["group"], "yes" if ev["critical"] else "", ev["detail"]])
        return buf.getvalue()

    # ---------- snapshot for the UI ----------
    def snapshot(self):
        with self.lock:
            t = now_ts()
            devices = []
            summary = {"total": 0, "up": 0, "down": 0, "nosignal": 0, "warn": 0, "unknown": 0, "paused": 0, "alarm": 0,
                       "signal_devices": 0, "standby": 0, "off": 0, "starting": 0, "warming": 0, "maint": 0, "spare": 0}
            warn_ms = self.settings["warn_latency_ms"]
            for d in self.devices:
                rt = self.runtime.get(d["id"]) or DeviceRuntime()
                hist = list(rt.history)
                fails_in_hist = sum(1 for h in hist if h is None)
                loss = round(100.0 * fails_in_hist / len(hist), 1) if hist else None
                info = rt.info or {}
                has_audio = (d.get("audio_src") or "none") != "none"
                aud = rt.aud_state if has_audio and d.get("enabled", True) else "na"
                watch_bad = rt.watch_state == "bad" and bool(rt.stats_at and time.time() - rt.stats_at < 40) and \
                    d.get("stats", "auto") != "off" and bool(d.get("watch_procs") or d.get("watch_displays"))
                if d["check"] in SIGNAL_CHECKS or has_audio:
                    summary["signal_devices"] += 1
                expect_off = d.get("power_expect") == "off"
                in_grace = bool(rt.power_grace_until and t < rt.power_grace_until)
                pj_power = info.get("power") if d["check"] == "pjlink" else None
                if not d.get("enabled", True):
                    state = "paused"
                elif rt.status == "down" or (rt.status == "unknown" and (expect_off or in_grace or self_power_may_be_off(d))):
                    if expect_off or self_power_may_be_off(d):     # outside its "Should be on" window off is fine (an outage inside it stays in the log)
                        state = "off"
                    elif in_grace:
                        state = "starting"
                    else:
                        state = "down" if rt.status == "down" else "unknown"
                elif rt.status == "up" and pj_power == "Standby":
                    state = "standby"          # on the network, but powered down
                elif rt.status == "up" and pj_power in ("Warming up", "Cooling down"):
                    state = "warming"
                elif rt.status == "up" and expect_off:
                    state = "standby"          # marked off, but still answers on the network
                elif rt.status == "up" and (rt.sig_state == "bad" or aud == "silent" or watch_bad):
                    state = "nosignal"
                elif rt.status == "up" and (rt.fails > 0 or (rt.latency is not None and rt.latency > warn_ms)
                                            or info.get("errors") or info.get("error") or aud == "loud"
                                            or (aud == "na" and has_audio and rt.aud_text)
                                            or (rt.stats_warn and rt.stats_at and time.time() - rt.stats_at < 60)
                                            or (rt.matrix_warn and d.get("matrix", "none") != "none")):
                    state = "warn"
                elif rt.status == "up":
                    state = "up"
                else:
                    state = "unknown"
                in_maint = self.in_maint(d["id"], t)
                if in_maint and state in ("down", "nosignal", "warn", "unknown"):
                    state = "maint"            # being worked on: shown, but no alarm
                if d.get("spare") and state != "paused":
                    state = "spare"            # backup gear: shown in Spares, no alarm, joins its group when it answers
                summary["total"] += 1
                summary[state] += 1
                alarm = (state == "down" and not rt.acked) or \
                        (state == "nosignal" and rt.sig_state == "bad" and d.get("signal_alarm", True) and not rt.sig_acked)
                if alarm:
                    summary["alarm"] += 1
                item = dict(d)
                item["has_password"] = bool(item.pop("password", ""))   # never send passwords to browsers
                item["has_shutdown_password"] = bool(item.pop("shutdown_password", ""))
                item["has_cam_password"] = bool(item.pop("cam_password", ""))
                item["has_snmp_community"] = bool(item.pop("snmp_community", ""))
                item["has_matrix_password"] = bool(item.pop("matrix_password", ""))
                item.update({
                    "state": state,
                    "latency": rt.latency,
                    "history": hist,
                    "loss": loss,
                    "fails": rt.fails,
                    "since": rt.since,
                    "on_at": rt.on_at,
                    "off_at": rt.off_at,
                    "last_seen": rt.last_seen,
                    "last_check": rt.last_check,
                    "maint": dict(self.maint[d["id"]]) if in_maint else None,
                    "uptime": round(100.0 * rt.ok / rt.checks, 1) if rt.checks else None,
                    "checks": rt.checks,
                    "acked": rt.acked if state != "nosignal" else (rt.sig_acked if rt.sig_state == "bad" else False),
                    "alarm": alarm,
                    "signal": {"state": rt.sig_state, "text": rt.signal_text, "since": rt.sig_since,
                               "info": info} if d["check"] in SIGNAL_CHECKS else None,
                    "audio": {"state": aud, "text": rt.aud_text, "since": rt.aud_since, "points": rt.aud_points,
                              "live": rt.aud_live, "armed": rt.aud_armed, "model": rt.aud_model} if has_audio else None,
                    "stats": dict(rt.stats, age=round(time.time() - rt.stats_at), warn=rt.stats_warn, procs=None)
                    if rt.stats and d.get("stats", "auto") != "off" else None,
                    "watch": {"state": "bad" if watch_bad else rt.watch_state, "text": rt.watch_text, "items": rt.watch_items,
                              "since": rt.watch_since} if (d.get("watch_procs") or d.get("watch_displays")) else None,
                })
                devices.append(item)
            return {
                "app": APP_NAME,
                "version": APP_VERSION,
                "show_name": self.show_name,
                "settings": dict(self.settings),
                "server_time": t,
                "started": self.started,
                "devices": devices,
                "summary": summary,
                "events": list(self.events)[-300:],
                "groups": [dict(g) for g in self.groups],
                "net_lost": {"since": self.net_lost["since"]} if self.net_lost and self.net_lost.get("announced") else None,
                "rounds": self.round_count,
            }


# --------------------------------------------------------------------------- #
#  Video matrix: read the routing (who is on which output), switch it, presets
# --------------------------------------------------------------------------- #

MATRIX_MODELS = {
    "videohub": ("Blackmagic Videohub", 9990),
    "extron": ("Extron (SIS)", 23),
    "kramer": ("Kramer (Protocol 3000)", 5000),
    "lightware": ("Lightware (LW3)", 6107),
    "kumo": ("AJA KUMO", 80),
    "custom": ("Other (route command only)", 23),
}
MATRIX_MAX = 288
MX_SILENT = "The matrix took the connection but didn't answer (busy, or another program is connected?)"


class MatrixError(Exception):
    pass


class _MxSock(object):
    """Small text connection: send, and read until a condition or until it goes quiet."""

    def __init__(self, host, port, timeout=3.0):
        try:
            self.s = socket.create_connection((host, int(port)), timeout=timeout)
        except (OSError, ValueError):
            raise MatrixError("No answer from the matrix on port %s (is the IP / port right, is it on the network?)" % port)
        self.buf = ""

    def send(self, text):
        try:
            self.s.sendall(text.encode("latin-1", "replace"))
        except OSError as exc:
            raise MatrixError("The matrix closed the connection (%s)" % exc)

    def read(self, done=None, timeout=3.0, quiet=0.5):
        """Read until done(buf) is true, or nothing new arrived for `quiet` s after something did, or `timeout`."""
        end, got_at = time.time() + timeout, None
        while time.time() < end:
            if done and done(self.buf):
                break
            if got_at and not done and time.time() - got_at > quiet:
                break
            self.s.settimeout(0.15)
            try:
                chunk = self.s.recv(65536)
            except socket.timeout:
                continue
            except OSError:
                break
            if not chunk:
                break
            self.buf += chunk.decode("utf-8", "replace").replace("\r\n", "\n")
            got_at = time.time()
        out, self.buf = self.buf, ""
        return out

    def close(self):
        try:
            self.s.close()
        except OSError:
            pass


def _mx_port(dev):
    return dev.get("matrix_port") or MATRIX_MODELS.get(dev.get("matrix"), ("", 23))[1]


def _mx_size(dev, default=8):
    return int(dev.get("matrix_inputs") or default), int(dev.get("matrix_outputs") or default)


def _videohub_parse(text):
    r = {"in_names": {}, "out_names": {}, "routes": {}}
    for block in text.split("\n\n"):
        lines = [l for l in block.strip("\n").split("\n") if l.strip()]
        if not lines:
            continue
        head, body = lines[0].strip(), lines[1:]
        if head == "VIDEOHUB DEVICE:":
            for l in body:
                k, _, v = l.partition(":")
                if k.strip() == "Video inputs" and v.strip().isdigit():
                    r["inputs"] = int(v)
                elif k.strip() == "Video outputs" and v.strip().isdigit():
                    r["outputs"] = int(v)
                elif k.strip() == "Model name":
                    r["model"] = v.strip()
        elif head in ("INPUT LABELS:", "OUTPUT LABELS:", "VIDEO OUTPUT ROUTING:"):
            for l in body:
                a, _, b = l.strip().partition(" ")
                if not a.isdigit():
                    continue
                if head == "VIDEO OUTPUT ROUTING:":
                    if b.strip().isdigit():
                        r["routes"][int(a) + 1] = int(b) + 1
                else:
                    r["in_names" if head.startswith("INPUT") else "out_names"][int(a) + 1] = b.strip()
    return r


def _vh_dump_done(buf):
    """The status dump is complete: protocol 2.x ends it with "END PRELUDE:", older ones after the routing block."""
    if re.search(r"(^|\n)END PRELUDE:\s*\n", buf):
        return True
    i = buf.find("VIDEO OUTPUT ROUTING:")
    return i >= 0 and buf.find("\n\n", i) >= 0 and "END PRELUDE" not in buf[:i] and "Version: 2." not in buf[:i]


def _vh_check(text):
    """Plain errors for what a Videohub (or Blackmagic's Videohub software) can say instead of its routing."""
    if not text.strip():
        raise MatrixError(MX_SILENT)
    if "VIDEOHUB DEVICE:" in text and re.search(r"Device present:\s*false", text):
        raise MatrixError("Blackmagic's Videohub software answers, but no Videohub is connected to it (Device present: false).")
    if re.search(r"Device present:\s*needs_update", text):
        raise MatrixError("The Videohub needs a firmware update (Blackmagic Videohub Setup) before it can be controlled.")
    if "VIDEO OUTPUT ROUTING:" not in text:
        raise MatrixError("That doesn't answer like a Blackmagic Videohub (port 9990).")


def _extron_login(c, dev):
    """Read the Extron's hello; if it asks for a password, send the one saved on the device (SIS: "Password:" → "Login ...")."""
    banner = c.read(timeout=1.0, quiet=0.3)
    if not re.search(r"password", banner, re.I):
        return
    pw = dev.get("matrix_password") or ""
    if not pw:
        raise MatrixError("The Extron asks for a password: enter it in the device settings (Video matrix → Password).")
    c.send(pw + "\r")
    reply = c.read(lambda b: re.search(r"Login\s+\w+\s*\n|password|E\d\d", b, re.I), timeout=3)
    if re.search(r"Login", reply, re.I):
        return
    if re.search(r"password|E\d\d", reply, re.I):
        raise MatrixError("The Extron didn't accept the password (check it in the device settings).")
    raise MatrixError("The Extron didn't answer after the password (%s)" % (reply.strip()[:60] or "no answer"))


def _kumo_get(dev, param):
    url = "http://%s:%s/config?action=get&configid=0&paramid=%s" % (dev["host"], _mx_port(dev), param)
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=3) as resp:
            return str(json.loads(resp.read().decode("utf-8", "replace") or "{}").get("value", ""))
    except (OSError, ValueError) as exc:
        raise MatrixError("The KUMO didn't answer (%s)" % getattr(exc, "reason", exc))


def matrix_read(dev, names=True):
    """{inputs, outputs, routes {out: in}, in_names, out_names, model} straight from the matrix (numbers start at 1)."""
    kind = dev.get("matrix")
    host, port = dev["host"], _mx_port(dev)
    if kind == "custom":
        n_in, n_out = _mx_size(dev)
        return {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "blind": True}
    if kind == "kumo":
        n_in = int(_kumo_get(dev, "eParamID_NumberOfSources") or 0) or _mx_size(dev, 16)[0]
        n_out = int(_kumo_get(dev, "eParamID_NumberOfDestinations") or 0) or _mx_size(dev, 16)[1]
        r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "AJA KUMO"}
        for o in range(1, n_out + 1):
            v = _kumo_get(dev, "eParamID_XPT_Destination%d_Status" % o)
            if v.isdigit() and int(v):
                r["routes"][o] = int(v)
        if names:
            for i in range(1, n_in + 1):
                r["in_names"][i] = _kumo_get(dev, "eParamID_XPT_Source%d_Line_1" % i)
            for o in range(1, n_out + 1):
                r["out_names"][o] = _kumo_get(dev, "eParamID_XPT_Destination%d_Line_1" % o)
        return r
    c = _MxSock(host, port)
    try:
        if kind == "videohub":
            text = c.read(_vh_dump_done, timeout=4)
            _vh_check(text)
            r = _videohub_parse(text)
            r.setdefault("inputs", max(list(r["in_names"]) + list(r["routes"].values()) + [0]))
            r.setdefault("outputs", max(list(r["out_names"]) + list(r["routes"]) + [0]))
            return r
        if kind == "extron":
            _extron_login(c, dev)
            c.send("I")
            info = c.read(lambda b: "\n" in b, timeout=2)
            m = re.search(r"V(?:id)?\s*(\d+)\s*X\s*(\d+)", info, re.I)
            n_in, n_out = (int(m.group(1)), int(m.group(2))) if m else _mx_size(dev)
            r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "Extron " + info.strip()[:40]}
            for o in range(1, min(n_out, MATRIX_MAX) + 1):
                c.send("%d%%" % o)            # Extron SIS: "N%" = which video input is on output N
                line = c.read(lambda b: "\n" in b, timeout=1.5).strip()
                if line.isdigit() and int(line):
                    r["routes"][o] = int(line)
                elif line.startswith("E"):
                    break
            return r
        if kind == "kramer":
            n_in, n_out = _mx_size(dev)
            c.send("#\r")
            hello = c.read(lambda b: "OK" in b or "ERR" in b, timeout=2)
            if not hello.strip():
                raise MatrixError(MX_SILENT)
            if "~" not in hello:
                raise MatrixError("That doesn't answer like a Kramer (Protocol 3000, port 5000).")
            c.send("#ROUTE? 1,*\r")
            text = c.read(timeout=3, quiet=0.5)
            r = {"inputs": n_in, "outputs": n_out, "routes": {}, "in_names": {}, "out_names": {}, "model": "Kramer"}
            for o, i in re.findall(r"ROUTE\s+1,(\d+),(\d+)", text):
                if int(i):
                    r["routes"][int(o)] = int(i)
            if r["routes"]:
                r["outputs"] = max(n_out, max(r["routes"]))
            return r
        if kind == "lightware":
            c.send("GET /MEDIA/XP/VIDEO.DestinationConnectionList\n")
            text = c.read(lambda b: "DestinationConnectionList=" in b and b.rstrip(" ").endswith("\n"), timeout=3)
            m = re.search(r"DestinationConnectionList=([^\n]*)", text)
            if not m and not text.strip():
                raise MatrixError(MX_SILENT)
            if not m:
                raise MatrixError("That doesn't answer like a Lightware (LW3, port 6107).")
            c.send("GET /MEDIA/XP/VIDEO.SourcePortCount\n")
            cnt = re.search(r"SourcePortCount=(\d+)", c.read(lambda b: "SourcePortCount=" in b and b.endswith("\n"), timeout=2))
            items = [x.strip() for x in m.group(1).split(";")]
            r = {"inputs": int(cnt.group(1)) if cnt else _mx_size(dev)[0], "outputs": len(items), "routes": {}, "in_names": {},
                 "out_names": {}, "model": "Lightware"}
            for o, x in enumerate(items, 1):
                if re.fullmatch(r"I\d+", x):
                    r["routes"][o] = int(x[1:])
            return r
        raise MatrixError("Pick the matrix model.")
    finally:
        c.close()


def matrix_route(dev, inp, out):
    """Put input `inp` on output `out` (numbers start at 1). Returns a short message; raises MatrixError."""
    kind = dev.get("matrix")
    inp, out = int(inp), int(out)
    if kind == "custom":
        tmpl = dev.get("matrix_route_cmd") or ""
        if not tmpl:
            raise MatrixError("Set the route command for this matrix first (device settings → Video matrix).")
        cmd = tmpl.replace("{in}", str(inp)).replace("{out}", str(out)).replace("{in0}", str(inp - 1)).replace("{out0}", str(out - 1))
        ok, msg = http_request(dev["host"], _mx_port(dev), cmd) if dev.get("matrix_via") == "http" else tcp_send(dev["host"], _mx_port(dev), cmd)
        if not ok:
            raise MatrixError(msg)
        return msg
    if kind == "kumo":
        url = "http://%s:%s/config?action=set&configid=0&paramid=eParamID_XPT_Destination%d_Status&value=%d" % (dev["host"], _mx_port(dev), out, inp)
        try:
            urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=3).read()
        except OSError as exc:
            raise MatrixError("The KUMO didn't answer (%s)" % getattr(exc, "reason", exc))
        return "ok"
    c = _MxSock(dev["host"], _mx_port(dev))
    try:
        if kind == "videohub":
            _vh_check(c.read(_vh_dump_done, timeout=4))
            c.send("VIDEO OUTPUT ROUTING:\n%d %d\n\n" % (out - 1, inp - 1))
            reply = c.read(lambda b: "ACK" in b or "NAK" in b, timeout=3)
            if "NAK" in reply or "ACK" not in reply:
                raise MatrixError("The Videohub refused it (does input %d / output %d exist?)" % (inp, out))
            return "ok"
        if kind == "extron":
            _extron_login(c, dev)
            c.send("%d*%d!" % (inp, out))
            reply = c.read(lambda b: "\n" in b, timeout=2).strip()
            if not re.search(r"Out0*%d\s+In0*%d" % (out, inp), reply):
                raise MatrixError("The Extron refused it (%s)" % (reply or "no answer"))
            return "ok"
        if kind == "kramer":
            c.send("#ROUTE 1,%d,%d\r" % (out, inp))
            reply = c.read(lambda b: "OK" in b or "ERR" in b, timeout=2)
            if "OK" not in reply:
                raise MatrixError("The Kramer refused it (%s)" % (reply.strip() or "no answer"))
            return "ok"
        if kind == "lightware":
            c.send("CALL /MEDIA/XP/VIDEO:switch(I%d:O%d)\n" % (inp, out))
            reply = c.read(lambda b: "mO " in b or "mE " in b or "\n" in b, timeout=2)
            if "mO " not in reply:
                raise MatrixError("The Lightware refused it (%s)" % (reply.strip() or "no answer"))
            return "ok"
        raise MatrixError("Pick the matrix model.")
    finally:
        c.close()


def parse_matrix_names(value):
    """'1 Media server A' / '2: Camera' lines (or a dict) -> {"1": "Media server A", ...}; plain lines count up from 1."""
    if isinstance(value, dict):
        items = [(str(k), str(v)) for k, v in value.items()]
    else:
        items, n = [], 0
        for line in str(value or "").splitlines():
            line = line.strip()
            if not line:
                continue
            m = re.match(r"^(\d{1,3})\s*[:=.)-]?\s+(.*)$", line) or re.match(r"^(\d{1,3})\s*[:=]\s*(.*)$", line)
            if m:
                n = int(m.group(1))
                items.append((str(n), m.group(2)))
            else:
                n += 1
                items.append((str(n), line))
    out = {}
    for k, v in items:
        if k.isdigit() and 1 <= int(k) <= MATRIX_MAX and v.strip():
            out[str(int(k))] = v.strip()[:40]
    return out


class MatrixHub(object):
    """Reads every matrix every 15 s (names every 5 min), logs routing changes, warns when it differs from the expected preset."""
    POLL = 15
    NAMES_EVERY = 300

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.state = {}               # id -> {at, error, inputs, outputs, routes, in_names, out_names, model, names_at}
        self.ours = {}                # id -> {out: (in, time)} routes we just made (not "changed by someone")
        self.busy = {}
        threading.Thread(target=self._loop, name="matrix", daemon=True).start()

    def _devices(self):
        with self.m.lock:
            return [dict(d) for d in self.m.devices if d.get("matrix", "none") != "none" and d.get("enabled", True)]

    def _loop(self):
        nxt = {}
        while True:
            try:
                devs = self._devices()
                live = set(d["id"] for d in devs)
                with self.lock:
                    for k in list(self.state):
                        if k not in live:
                            self.state.pop(k, None)
                for d in devs:
                    if time.time() >= nxt.get(d["id"], 0) and not self.busy.get(d["id"]):
                        nxt[d["id"]] = time.time() + self.POLL
                        self.busy[d["id"]] = True
                        threading.Thread(target=self.poll, args=(d,), daemon=True).start()
            except Exception as exc:   # never let the matrix reader die
                safe_print("! matrix:", exc)
            time.sleep(1)

    def poll(self, dev):
        try:
            old = self.state.get(dev["id"]) or {}
            names = time.time() - old.get("names_at", 0) > self.NAMES_EVERY or dev.get("matrix") != "kumo"
            try:
                r = matrix_read(dev, names=names)
                r["error"] = ""
            except MatrixError as exc:
                r = dict(old, error=str(exc))
            except Exception as exc:
                r = dict(old, error="couldn't read the matrix (%s)" % exc)
            r["at"] = time.time()
            if names and not r["error"]:
                r["names_at"] = time.time()
            elif old.get("names_at"):
                r.setdefault("names_at", old["names_at"])
                if not r.get("in_names"):
                    r["in_names"], r["out_names"] = old.get("in_names", {}), old.get("out_names", {})
            if r.get("blind"):
                r["routes"] = dict(old.get("routes") or {})       # can't read it back: keep what we sent
            with self.lock:
                self.state[dev["id"]] = r
            self._changes(dev, old, r)
        finally:
            self.busy[dev["id"]] = False

    def name(self, dev, side, n, r=None):
        own = (dev.get("matrix_in_names" if side == "in" else "matrix_out_names") or {}).get(str(n))
        r = r or self.state.get(dev["id"]) or {}
        theirs = (r.get("in_names" if side == "in" else "out_names") or {}).get(n)
        return own or theirs or ("In %d" % n if side == "in" else "Out %d" % n)

    def _label(self, dev, side, n, r=None):
        nm = self.name(dev, side, n, r)
        base = ("In %d" if side == "in" else "Out %d") % n
        return base if nm == base else "%s %d (%s)" % ("In" if side == "in" else "Out", n, nm)

    def _changes(self, dev, old, r):
        if r.get("error"):
            if not old.get("error") and old.get("at"):
                with self.m.lock:
                    self.m.add_event("INFO", self.m._find(dev["id"]) or dev, "matrix not answering: %s" % r["error"])
            return
        real = None
        with self.m.lock:
            real = self.m._find(dev["id"])
        if real is None:
            return
        if old.get("error") and old.get("at"):
            with self.m.lock:
                self.m.add_event("INFO", real, "matrix answering again")
        ours = self.ours.get(dev["id"]) or {}
        if old.get("routes") is not None and old.get("at") and not old.get("error") and not r.get("blind"):
            changed = []
            for o, i in sorted(r["routes"].items()):
                if old["routes"].get(o) != i:
                    mine = ours.get(o)
                    if mine and mine[0] == i and time.time() - mine[1] < 60:
                        continue
                    changed.append("%s now shows %s" % (self._label(real, "out", o, r), self._label(real, "in", i, r)))
            if changed:
                with self.m.lock:
                    self.m.add_event("INFO", real, "routing changed on the matrix: " + "; ".join(changed[:6]) +
                                     (" (+%d more)" % (len(changed) - 6) if len(changed) > 6 else ""))
        self._expect(real, r)

    def _expect(self, dev, r):
        want = self.preset(dev, dev.get("matrix_expect"))
        diff = []
        if want and not r.get("error") and not r.get("blind"):
            for o, i in sorted(want["routes"].items(), key=lambda kv: int(kv[0])):
                if r["routes"].get(int(o)) != int(i):
                    diff.append(int(o))
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            if rt is None:
                return
            text = ("routing differs from preset \"%s\" on %s" % (want["name"], ", ".join("Out %d" % o for o in diff[:8]) +
                                                                     (" +%d" % (len(diff) - 8) if len(diff) > 8 else ""))) if diff else ""
            if text and not rt.matrix_warn:
                self.m.add_event("INFO", self.m._find(dev["id"]) or dev, text)
            elif rt.matrix_warn and not text and want:
                self.m.add_event("INFO", self.m._find(dev["id"]) or dev, "routing matches preset \"%s\" again" % want["name"])
            rt.matrix_warn = text

    @staticmethod
    def preset(dev, name):
        for p in dev.get("matrix_presets") or []:
            if name and p["name"].lower() == str(name).lower():
                return p
        return None

    # ----- for the browser -----
    def summary(self, dev):
        r = self.state.get(dev["id"])
        if not r:
            return {"reading": True}
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            warn = rt.matrix_warn if rt else ""
        return {"inputs": r.get("inputs"), "outputs": r.get("outputs"), "error": r.get("error", ""), "age": round(time.time() - r["at"]),
                "routed": len(r.get("routes") or {}), "warn": warn, "expect": dev.get("matrix_expect") or "", "blind": bool(r.get("blind"))}

    def detail(self, dev):
        r = self.state.get(dev["id"]) or {}
        n_in, n_out = int(r.get("inputs") or 0), int(r.get("outputs") or 0)
        want = self.preset(dev, dev.get("matrix_expect"))
        with self.m.lock:
            rt = self.m.runtime.get(dev["id"])
            warn = rt.matrix_warn if rt else ""
        return {"id": dev["id"], "name": dev["name"], "model": r.get("model") or MATRIX_MODELS.get(dev.get("matrix"), ("",))[0],
                "error": r.get("error", ""), "at": r.get("at"), "blind": bool(r.get("blind")), "reading": not r,
                "inputs": [{"n": i, "name": self.name(dev, "in", i, r)} for i in range(1, min(n_in, MATRIX_MAX) + 1)],
                "outputs": [{"n": o, "name": self.name(dev, "out", o, r), "in": (r.get("routes") or {}).get(o),
                             "want": int(want["routes"][str(o)]) if want and str(o) in want["routes"] else None}
                            for o in range(1, min(n_out, MATRIX_MAX) + 1)],
                "presets": [{"name": p["name"], "count": len(p["routes"])} for p in dev.get("matrix_presets") or []],
                "expect": dev.get("matrix_expect") or "", "warn": warn}

    # ----- commands -----
    def route(self, dev_id, routes, why=""):
        """routes {out: in}. Returns (ok, message)."""
        with self.m.lock:
            dev = self.m._find(dev_id)
            dev = dict(dev) if dev else None
        if dev is None:
            raise KeyError(dev_id)
        if dev.get("matrix", "none") == "none":
            return False, "This device isn't set up as a video matrix."
        done, errs = [], []
        for o, i in sorted(routes.items()):
            try:
                matrix_route(dev, i, o)
                self.ours.setdefault(dev_id, {})[int(o)] = (int(i), time.time())
                done.append((int(o), int(i)))
                st = self.state.get(dev_id)
                if st and st.get("blind"):
                    st.setdefault("routes", {})[int(o)] = int(i)
            except MatrixError as exc:
                errs.append("Out %s: %s" % (o, exc))
                break
        with self.m.lock:
            real = self.m._find(dev_id) or dev
            if done:
                self.m.add_event("INFO", real, (why + ": " if why else "routed ") + "; ".join(
                    "%s -> %s" % (self._label(real, "in", i), self._label(real, "out", o)) for o, i in done[:6]) +
                    (" (+%d more)" % (len(done) - 6) if len(done) > 6 else ""))
            if errs:
                self.m.add_event("INFO", real, "routing failed - " + errs[0])
        if done and not dev.get("matrix") == "custom":
            threading.Thread(target=self.poll, args=(dev,), daemon=True).start()
        if errs:
            return False, errs[0]
        return True, ("Routed %d output%s" % (len(done), "" if len(done) == 1 else "s")) if len(done) != 1 else \
            "%s → %s" % (self.name(dev, "in", done[0][1]), self.name(dev, "out", done[0][0]))

    def command(self, dev_id, data, can_edit):
        act = data.get("action")
        with self.m.lock:
            dev = self.m._find(dev_id)
            if dev is None:
                raise KeyError(dev_id)
            if act in ("save", "delete", "expect") and not can_edit:
                return False, "Presets are saved / changed from the show laptop."
            if act == "save":
                name = re.sub(r"\s+", " ", str(data.get("name") or "")).strip()[:40]
                if not name:
                    raise ValidationError("Give the preset a name, e.g. Show or Rehearsal.")
                r = self.state.get(dev_id) or {}
                if r.get("error") or not r.get("routes"):
                    raise ValidationError("Can't read the routing right now, so there's nothing to save.")
                outs = data.get("outputs")
                routes = {str(o): int(i) for o, i in r["routes"].items() if not outs or int(o) in [int(x) for x in outs]}
                presets = [p for p in dev.get("matrix_presets") or [] if p["name"].lower() != name.lower()]
                if len(presets) >= 20:
                    raise ValidationError("20 presets at most: delete one first.")
                presets.append({"name": name, "routes": routes})
                dev["matrix_presets"] = presets
                self.m.save()
                self.m.add_event("INFO", dev, "matrix preset \"%s\" saved (%d outputs)" % (name, len(routes)))
                return True, "Preset \"%s\" saved." % name
            if act == "delete":
                name = str(data.get("name") or "")
                before = len(dev.get("matrix_presets") or [])
                dev["matrix_presets"] = [p for p in dev.get("matrix_presets") or [] if p["name"].lower() != name.lower()]
                if (dev.get("matrix_expect") or "").lower() == name.lower():
                    dev["matrix_expect"] = ""
                self.m.save()
                return len(dev["matrix_presets"]) < before, "Preset deleted."
            if act == "expect":
                name = str(data.get("name") or "")
                if name and not self.preset(dev, name):
                    raise ValidationError("Unknown preset.")
                dev["matrix_expect"] = self.preset(dev, name)["name"] if name else ""
                self.m.save()
                rt = self.m.runtime.get(dev_id)
                if rt and not name:
                    rt.matrix_warn = ""
                snap = dict(dev)
            if act == "recall":
                p = self.preset(dev, data.get("name"))
                if not p:
                    raise ValidationError("Unknown preset.")
                routes, why = {int(o): int(i) for o, i in p["routes"].items()}, "preset \"%s\" recalled" % p["name"]
                p = dict(p)
        if act == "expect":
            r = self.state.get(dev_id)
            if r:
                self._expect(snap, r)
            return True, ("Show Monitor now warns when the routing differs from \"%s\"." % snap["matrix_expect"]) if snap["matrix_expect"] else "Routing watch off."
        if act == "recall":
            r = self.state.get(dev_id) or {}
            if not r.get("error") and r.get("routes") and not r.get("blind"):
                routes = {o: i for o, i in routes.items() if r["routes"].get(o) != i}      # only what differs
            if not routes:
                return True, "Already as preset \"%s\"." % p["name"]
            return self.route(dev_id, routes, why)
        if act == "route":
            try:
                o, i = int(data.get("output")), int(data.get("input"))
            except (TypeError, ValueError):
                raise ValidationError("Pick an input and an output.")
            r = self.state.get(dev_id) or {}
            if not (1 <= i <= int(r.get("inputs") or MATRIX_MAX) and 1 <= o <= int(r.get("outputs") or MATRIX_MAX)):
                raise ValidationError("This matrix has %s inputs and %s outputs." % (r.get("inputs"), r.get("outputs")))
            return self.route(dev_id, {o: i})
        raise ValidationError("Unknown matrix action.")


def matrix_test(dev):
    try:
        r = matrix_read(dev)
    except MatrixError as exc:
        return {"ok": False, "message": str(exc)}
    if r.get("blind"):
        return {"ok": True, "message": "Route command set: Show Monitor can switch this matrix but can't read its routing back (%d x %d)." % (r["inputs"], r["outputs"])}
    named = sum(1 for v in list(r["in_names"].values()) + list(r["out_names"].values()) if v)
    return {"ok": True, "message": "%s: %d inputs x %d outputs, %d output%s routed%s." % (
        r.get("model") or "Matrix", r["inputs"], r["outputs"], len(r["routes"]), "" if len(r["routes"]) == 1 else "s",
        (", %d names read" % named) if named else "")}


# --------------------------------------------------------------------------- #
#  Inventory: the company's gear (tags, serials, MACs), where each item is, and which items are on the network
# --------------------------------------------------------------------------- #

INV_STATUS = {"store": "In store", "out": "Out at a show", "repair": "Repair", "lost": "Missing"}
INV_CATEGORIES = ["Projector", "LED processor", "Camera", "Media server", "Computer", "Switch", "Audio", "Video", "Lighting",
                  "Control", "Power", "Cable", "Other"]
INV_MAX = 5000
INV_FIELDS = ["tag", "name", "category", "model", "serial", "mac", "status", "show", "notes"]


def _inv_mac(value):
    raw = str(value or "").strip()
    mac = re.sub(r"[^0-9A-Fa-f]", "", raw)
    if raw and (len(mac) != 12 or re.search(r"[^0-9A-Fa-f:.\- ]", raw)):
        raise ValidationError("MAC address should look like AA:BB:CC:DD:EE:FF.")
    return ":".join(mac[i:i + 2] for i in range(0, 12, 2)).upper() if mac else ""


def floorplans_dir(config_path, show_file=""):
    """floorplans/<show file without .json>/ next to the config ("-unsaved" for a list not saved as a show yet)."""
    key = show_file[:-5] if re.fullmatch(r"[\w-]{1,60}\.json", str(show_file or "")) else "-unsaved"
    return os.path.join(os.path.dirname(os.path.abspath(config_path)), "floorplans", key)


def floorplans_follow(config_path, old_file, new_file, move):
    """A show got a new file (saved for the first time = move, "save as" / new from a template = copy): its plans go along."""
    src, dst = floorplans_dir(config_path, old_file), floorplans_dir(config_path, new_file)
    if src == dst or not os.path.isdir(src) or os.path.exists(dst):
        return
    try:
        if move:
            os.replace(src, dst)
        else:
            shutil.copytree(src, dst)
    except OSError as exc:
        print("  floor plans not carried over to %s: %s" % (new_file, exc))


def floorplans_drop(config_path, show_file):
    folder = floorplans_dir(config_path, show_file)
    if show_file and os.path.isdir(folder):
        shutil.rmtree(folder, ignore_errors=True)


class FloorPlans(object):
    """Floor plans every screen sees (Legion, 18 Oct 2026; up to 2.0.6 each browser kept its own in localStorage, so a
    plan made on one computer never showed on another). One set per show, because the dots point at that show's devices:
    floorplans/<show>/plans.json {rev, list: [{id, name, img, look, pos {device id: [x, y] 0..1}, areas [...]}]} and
    the pictures as <sha256 16>.png|jpg next to it (named by content: cached for good by the browsers). `rev` goes up
    on every save (time based, never repeats); /api/state carries "<show>:<rev>" so the screens reload when it changes.
    Saving needs edit rights; a save made from an older rev than the file's is refused (409) so two editors don't
    overwrite each other unseen."""
    MAX_PLANS, MAX_AREAS, MAX_DOTS, MAX_IMG = 20, 60, 3000, 16 * 1024 * 1024
    LOOKS = ("invert", "dim", "normal")
    IMG_RE = re.compile(r"[0-9a-f]{16}\.(?:png|jpg)")

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.Lock()
        self.cache = {}      # folder -> (mtime_ns, data)

    def folder(self):
        return floorplans_dir(self.m.config_path, self.m.current_show)

    def _load(self, folder):
        path = os.path.join(folder, "plans.json")
        try:
            mt = os.stat(path).st_mtime_ns
        except OSError:
            return {"rev": 0, "list": []}
        hit = self.cache.get(folder)
        if hit and hit[0] == mt:
            return hit[1]
        try:
            with open(path, encoding="utf-8") as fh:
                data = json.load(fh)
            data = {"rev": int(data.get("rev") or 0), "list": [x for x in data.get("list") or [] if isinstance(x, dict)]}
        except (OSError, ValueError, AttributeError, TypeError):
            data = {"rev": 0, "list": []}
        self.cache[folder] = (mt, data)
        return data

    def token(self):
        """Changes whenever the open show or its plans change (the page compares it with what it loaded)."""
        folder = self.folder()
        with self.lock:
            return "%s:%d" % (os.path.basename(folder), self._load(folder)["rev"])

    def get(self):
        folder = self.folder()
        with self.lock:
            data = self._load(folder)
            return {"show": os.path.basename(folder), "rev": data["rev"], "list": json.loads(json.dumps(data["list"]))}

    @staticmethod
    def _num(v):
        try:
            v = float(v)
        except (TypeError, ValueError):
            return 0.0
        return round(min(1.0, max(0.0, v)), 4) if v == v else 0.0

    def _clean(self, plans, folder):
        if not isinstance(plans, list):
            raise ValidationError("Floor plans: a list was expected.")
        if len(plans) > self.MAX_PLANS:
            raise ValidationError("Up to %d floor plans per show." % self.MAX_PLANS)
        out, ids = [], set()
        for p in plans:
            if not isinstance(p, dict):
                raise ValidationError("Floor plans: damaged plan.")
            pid = str(p.get("id") or "")
            if not re.fullmatch(r"[\w-]{1,40}", pid) or pid in ids:
                raise ValidationError("Floor plans: bad plan id.")
            ids.add(pid)
            img = str(p.get("img") or "")
            if not self.IMG_RE.fullmatch(img) or not os.path.isfile(os.path.join(folder, img)):
                raise ValidationError("The picture of plan \"%s\" isn't on Show Monitor (upload it again)." % str(p.get("name") or pid)[:40])
            pos = {}
            for did, xy in list((p.get("pos") or {}).items())[:self.MAX_DOTS] if isinstance(p.get("pos"), dict) else []:
                if isinstance(xy, (list, tuple)) and len(xy) == 2 and 0 < len(str(did)) <= 64:
                    pos[str(did)] = [self._num(xy[0]), self._num(xy[1])]
            areas = []
            for a in (p.get("areas") or [])[:self.MAX_AREAS] if isinstance(p.get("areas"), list) else []:
                if isinstance(a, dict) and re.fullmatch(r"[\w-]{1,40}", str(a.get("id") or "")):
                    areas.append({"id": str(a["id"]), "name": re.sub(r"\s+", " ", str(a.get("name") or "")).strip()[:30] or "Area",
                                  "x": self._num(a.get("x")), "y": self._num(a.get("y")), "w": self._num(a.get("w")), "h": self._num(a.get("h"))})
            out.append({"id": pid, "name": re.sub(r"\s+", " ", str(p.get("name") or "")).strip()[:40] or "Plan", "img": img,
                        "look": p.get("look") if p.get("look") in self.LOOKS else "invert", "pos": pos, "areas": areas})
        return out

    def save(self, plans, base_rev):
        """-> (True, new state) or (False, current state) when someone else saved in between."""
        try:
            base_rev = None if base_rev is None else int(base_rev)
        except (TypeError, ValueError):      # the page always sends a number; anything else is a plain 400, not a dropped connection
            raise ValidationError("Floor plans: bad revision number.")
        folder = self.folder()
        with self.lock:
            cur = self._load(folder)
            if base_rev is not None and base_rev != cur["rev"]:
                return False, {"show": os.path.basename(folder), "rev": cur["rev"], "list": json.loads(json.dumps(cur["list"]))}
            clean = self._clean(plans, folder)
            data = {"format": "showmonitor-floorplans", "saved": now_ts(), "rev": max(cur["rev"] + 1, int(time.time() * 1000)), "list": clean}
            os.makedirs(folder, exist_ok=True)
            tmp = os.path.join(folder, "plans.json.tmp")
            with open(tmp, "w", encoding="utf-8") as fh:
                json.dump(data, fh, ensure_ascii=False)
            os.replace(tmp, os.path.join(folder, "plans.json"))
            self.cache.pop(folder, None)
            used = set(p["img"] for p in clean)
            for f in os.listdir(folder):      # pictures no plan uses any more (10 min grace: another screen may be mid-upload)
                full = os.path.join(folder, f)
                if self.IMG_RE.fullmatch(f) and f not in used:
                    try:
                        if time.time() - os.path.getmtime(full) > 600:
                            os.remove(full)
                    except OSError:
                        pass
            return True, {"show": os.path.basename(folder), "rev": data["rev"], "list": clean}

    def add_image(self, raw):
        if raw[:8] == b"\x89PNG\r\n\x1a\n":
            ext = "png"
        elif raw[:3] == b"\xff\xd8\xff":
            ext = "jpg"
        else:
            raise ValidationError("The floor plan picture must be a PNG or JPEG.")
        name = hashlib.sha256(raw).hexdigest()[:16] + "." + ext
        folder = self.folder()
        with self.lock:
            os.makedirs(folder, exist_ok=True)
            path = os.path.join(folder, name)
            if os.path.isfile(path):
                os.utime(path, None)
            else:
                with open(path + ".tmp", "wb") as fh:
                    fh.write(raw)
                os.replace(path + ".tmp", path)
        return name

    def image(self, name):
        """(bytes, content type) of a picture of the open show, or None."""
        if not self.IMG_RE.fullmatch(name or ""):
            return None
        try:
            with open(os.path.join(self.folder(), name), "rb") as fh:
                return fh.read(), "image/png" if name.endswith(".png") else "image/jpeg"
        except OSError:
            return None


class Inventory(object):
    """inventory.json next to the config (machine level: the same gear list whatever show is open)."""

    def __init__(self, monitor):
        self.m = monitor
        self.lock = threading.RLock()
        self.items = []
        self.arp = {"at": 0, "table": {}}
        self.load()

    def path(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.m.config_path)), "inventory.json")

    def load(self):
        try:
            with open(self.path(), encoding="utf-8") as fh:
                data = json.load(fh)
            self.items = [i for i in data.get("items") or [] if isinstance(i, dict) and i.get("id") and i.get("name")]
        except (OSError, ValueError):
            self.items = []

    def save(self):
        tmp = self.path() + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump({"format": "showmonitor-inventory", "saved": now_ts(), "items": self.items}, fh, indent=1, ensure_ascii=False)
        os.replace(tmp, self.path())

    def _find(self, iid):
        for i in self.items:
            if i["id"] == iid:
                return i
        return None

    @staticmethod
    def _log(item, what):
        item.setdefault("log", []).append({"t": now_ts(), "what": what})
        item["log"] = item["log"][-50:]

    def clean(self, data, existing=None):
        item = dict(existing or {})
        for key, limit in (("tag", 30), ("name", 80), ("category", 30), ("model", 80), ("serial", 60), ("notes", 300)):
            if key in data or not existing:
                item[key] = re.sub(r"\s+", " ", str(data.get(key) or "")).strip()[:limit]
        if not item.get("name"):
            raise ValidationError("Give the item a name (e.g. Epson EB-PU2010 projector).")
        if "mac" in data or not existing:
            item["mac"] = _inv_mac(data.get("mac"))
        if item.get("tag"):
            for other in self.items:
                if other.get("id") != item.get("id") and (other.get("tag") or "").lower() == item["tag"].lower():
                    raise ValidationError("Asset tag %s is already used by %s." % (item["tag"], other["name"]))
        if item.get("mac"):
            for other in self.items:
                if other.get("id") != item.get("id") and other.get("mac") == item["mac"]:
                    raise ValidationError("MAC %s is already on %s." % (item["mac"], other["name"]))
        item.setdefault("status", "store")
        item.setdefault("show", "")
        return item

    # ----- edit (laptop) -----
    def save_item(self, data):
        with self.lock:
            existing = self._find(str(data.get("id") or "")) if data.get("id") else None
            if data.get("id") and existing is None:
                raise ValidationError("That item was deleted meanwhile.")
            if existing is None and len(self.items) >= INV_MAX:
                raise ValidationError("The inventory is full (%d items)." % INV_MAX)
            item = self.clean(data, existing)
            if existing is None:
                item["id"] = uuid.uuid4().hex[:10]
                item["since"] = now_ts()
                self._log(item, "added")
                self.items.append(item)
            else:
                changed = [k for k in ("tag", "name", "serial", "mac") if existing.get(k) != item.get(k)]
                existing.clear()
                existing.update(item)
                if changed:
                    self._log(existing, "edited: " + ", ".join(changed))
                item = existing
            self.save()
            return dict(item)

    def delete(self, ids):
        with self.lock:
            ids = set(str(i) for i in ids or [])
            before = len(self.items)
            self.items = [i for i in self.items if i["id"] not in ids]
            self.save()
            return before - len(self.items)

    def import_csv(self, text):
        """Columns (any order, header row): tag, name, category, model, serial, mac, notes. Same tag = update that item."""
        reader = csv.DictReader(io.StringIO(str(text or "").lstrip("﻿")))
        if not reader.fieldnames or "name" not in [f.strip().lower() for f in reader.fieldnames]:
            raise ValidationError("The first row must name the columns, with at least: name (also tag, category, model, serial, mac, notes).")
        added, updated, errors = 0, 0, []
        with self.lock:
            for n, row in enumerate(reader, 2):
                row = {str(k or "").strip().lower(): (v or "").strip() for k, v in row.items()}
                if not any(row.values()):
                    continue
                data = {k: row.get(k, "") for k in ("tag", "name", "category", "model", "serial", "mac", "notes")}
                same = next((i for i in self.items if data["tag"] and (i.get("tag") or "").lower() == data["tag"].lower()), None)
                try:
                    if same:
                        self.save_item(dict(data, id=same["id"]))
                        updated += 1
                    else:
                        self.save_item(data)
                        added += 1
                except ValidationError as exc:
                    errors.append("Line %d: %s" % (n, exc))
        return {"added": added, "updated": updated, "errors": errors[:20]}

    def export_csv(self):
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow(INV_FIELDS + ["since"])
        with self.lock:
            for i in self.items:
                w.writerow([i.get(k, "") if k != "status" else INV_STATUS.get(i.get("status"), "") for k in INV_FIELDS] +
                           [fmt_ts(i["since"]) if i.get("since") else ""])
        return buf.getvalue()

    def from_devices(self, ids):
        """Make inventory items from monitored devices (name, MAC, group as category)."""
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d["id"] in set(ids or [])]
        made, skipped = 0, []
        for d in devs:
            if d.get("mac") and any(i.get("mac") == d["mac"] for i in self.items):
                skipped.append(d["name"])
                continue
            cat = next((c for c in INV_CATEGORIES if c.lower() in (d.get("group") or "").lower() or c.lower() in d["name"].lower()), "Other")
            try:
                self.save_item({"name": d["name"], "mac": d.get("mac") or "", "category": cat,
                                "notes": "from Show Monitor (%s)" % d["host"]})
                made += 1
            except ValidationError as exc:
                skipped.append("%s (%s)" % (d["name"], exc))
        return {"added": made, "skipped": skipped}

    # ----- crew (laptop or PIN phone): where things are -----
    def move(self, ids, status, show=None):
        if status not in INV_STATUS:
            raise ValidationError("Unknown status.")
        with self.m.lock:
            show = (show or self.m.show_name or "").strip()[:80] if status == "out" else ""
        with self.lock:
            moved = []
            for i in self.items:
                if i["id"] in set(ids or []) and (i.get("status"), i.get("show", "")) != (status, show):
                    i["status"], i["show"], i["since"] = status, show, now_ts()
                    self._log(i, INV_STATUS[status] + ((": " + show) if show else ""))
                    moved.append(i["tag"] or i["name"])
            if moved:
                self.save()
        if moved:
            with self.m.lock:
                self.m.add_event("INFO", None, "Inventory: %d item%s %s%s" % (
                    len(moved), "" if len(moved) == 1 else "s", {"out": "out to", "store": "back in store", "repair": "to repair",
                                                                  "lost": "marked missing"}[status], (" " + show) if show else ""))
        return len(moved)

    # ----- which items are on the network now (by MAC) -----
    def seen(self, devices=None):
        with self.lock:
            if not any(i.get("mac") for i in self.items):
                return {}
        if time.time() - self.arp["at"] > 30:
            try:
                table = {ip: mac.upper() for ip, mac in read_arp_table().items()}
            except Exception:
                table = {}
            self.arp = {"at": time.time(), "table": table}
        by_mac = {}
        for ip, mac in self.arp["table"].items():
            by_mac.setdefault(mac, ip)
        devs = {}
        for d in (devices if devices is not None else self.m.snapshot()["devices"]):
            mac = d.get("mac") or self.arp["table"].get(d["host"], "")
            if mac:
                devs[mac] = d
        out = {}
        with self.lock:
            for i in self.items:
                mac = i.get("mac")
                if not mac:
                    continue
                d = devs.get(mac)
                if d:
                    out[i["id"]] = {"device": d["name"], "device_id": d["id"], "ip": d["host"],
                                    "online": d["state"] not in ("down", "unknown", "paused", "off")}
                elif mac in by_mac:
                    out[i["id"]] = {"device": "", "device_id": "", "ip": by_mac[mac], "online": True}
        return out

    def asset_tags(self, devices):
        """device id -> asset tag / name, for the cards."""
        out = {}
        for iid, s in self.seen(devices).items():
            if s["device_id"]:
                i = self._find(iid)
                if i:
                    out[s["device_id"]] = i.get("tag") or i["name"]
        return out

    def state(self):
        seen = self.seen()
        with self.lock:
            items = [dict(i, seen=seen.get(i["id"])) for i in self.items]
        with self.m.lock:
            show = self.m.show_name
        return {"items": items, "statuses": INV_STATUS, "categories": sorted(set(INV_CATEGORIES) | {i.get("category") for i in items if i.get("category")}),
                "show": show, "counts": {k: sum(1 for i in items if i.get("status") == k) for k in INV_STATUS}}


def packing_html(inv, show):
    st = inv.state()
    show = show or st["show"]
    items = [i for i in st["items"] if i.get("status") == "out" and i.get("show") == show]
    seen_not_out = [i for i in st["items"] if i.get("seen") and not (i.get("status") == "out" and i.get("show") == show)]
    esc = html_escape
    rows, cat = [], None
    for i in sorted(items, key=lambda x: ((x.get("category") or "Other").lower(), (x.get("tag") or "").lower(), x["name"].lower())):
        if (i.get("category") or "Other") != cat:
            cat = i.get("category") or "Other"
            rows.append('<tr class="grp"><td colspan="7">%s (%d)</td></tr>' % (esc(cat), sum(1 for x in items if (x.get("category") or "Other") == cat)))
        s = i.get("seen")
        rows.append("<tr><td class='box'>☐</td><td class='box'>☐</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
            esc(i.get("tag") or ""), esc(i["name"]), esc(i.get("model") or ""), esc(i.get("serial") or ""),
            ("<span class='good'>on the network now (%s)</span>" % esc(s["ip"])) if s and s.get("online") else ""))
    extra = "".join("<tr><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
        esc(i.get("tag") or ""), esc(i["name"]), esc(INV_STATUS.get(i.get("status"), "") + ((": " + i["show"]) if i.get("show") else "")),
        esc(i["seen"]["ip"])) for i in seen_not_out)
    return ("<!doctype html><html lang='en'><head><meta charset='utf-8'><meta name='viewport' content='width=device-width, initial-scale=1'>"
            "<title>%s - packing list</title><style>%s .box{width:34px;text-align:center;font-size:16px}</style></head><body>"
            "<div class='bar'><button type='button' onclick='history.length>1?history.back():window.close()'>Close</button>"
            "<button type='button' class='primary' onclick='window.print()'>Print / save as PDF</button></div><div class='page'>"
            "<h1>%s</h1><div class='sub'>Packing list · %d item%s out to this show · printed %s</div>"
            "<h2>Gear out to this show</h2>%s"
            "%s<div class='foot'><span>Made by Show Monitor v%s · tick Out when it leaves, Back when it's back in store</span></div></div></body></html>") % (
        esc(show), REPORT_CSS, esc(show), len(items), "" if len(items) == 1 else "s", esc(datetime.now().strftime("%d %b %Y %H:%M")),
        ("<div class='tw'><table><thead><tr><th class='box'>Out</th><th class='box'>Back</th><th>Tag</th><th>Item</th><th>Model</th>"
         "<th>Serial</th><th>Seen</th></tr></thead><tbody>%s</tbody></table></div>" % "".join(rows)) if items else
        "<p class='empty'>Nothing is checked out to this show yet: in Show Monitor, Inventory → tick the items → Out to this show.</p>",
        ("<h2>On the network here, but not checked out to this show</h2><div class='tw'><table><thead><tr><th>Tag</th><th>Item</th>"
         "<th>Inventory says</th><th>Seen at</th></tr></thead><tbody>%s</tbody></table></div>" % extra) if extra else "",
        APP_VERSION)


# --------------------------------------------------------------------------- #
#  History: one line a minute per device (state, ping, CPU, temperatures) + the events,
#  one file per day in history/ next to the config; graphs and the post-show report read it
# --------------------------------------------------------------------------- #

HIST_STEP = 60             # seconds between samples
HIST_KEEP_DAYS = 120
# state letters in the files, and how bad each one is (the worst one wins when minutes are merged)
HIST_CODE = {"up": "u", "warn": "w", "down": "d", "nosignal": "n", "standby": "s", "off": "o", "starting": "b",
             "warming": "m", "paused": "p", "unknown": "x", "maint": "r", "spare": "p"}
HIST_WORST = "pusombrxwnd"         # later = worse
HIST_COUNTED = "uwdn"               # minutes that count for availability (expected on and checked)
HIST_INFO_RE = re.compile(r"running hot|busy|almost full|errors rising|port \S+ DOWN|projector reports|too loud|"
                          r"meters stopped|failed|PROGRAM STOPPED|SCREEN MISSING", re.I)


def _hist_worse(a, b):
    return a if HIST_WORST.find(a) >= HIST_WORST.find(b) else b


class History(object):
    """Writes and reads history/<day>.jsonl. Lines: {"t", "names": {id: [name, group, host]}, "show"} when the list changes,
    {"t", "d": {id: [state, ms, cpu, cpu_temp, gpu_temp, ram]}} every minute, {"t", "ev": event} for every event."""

    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.names = None
        self.day = None
        self.cache = {}                # path -> {"pos", "names", "samples", "events"} (read incrementally)
        self.pruned = None
        monitor.history = self
        threading.Thread(target=self._loop, name="history", daemon=True).start()

    def folder(self):
        return os.path.join(os.path.dirname(os.path.abspath(self.monitor.config_path)), "history")

    def _path(self, ts):
        return os.path.join(self.folder(), datetime.fromtimestamp(ts).strftime("%Y-%m-%d") + ".jsonl")

    def _write(self, obj):
        try:
            os.makedirs(self.folder(), exist_ok=True)
            with open(self._path(obj["t"]), "a", encoding="utf-8") as fh:
                fh.write(json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n")
        except OSError:
            pass

    def on_event(self, ev):
        if not ev.get("device_id") and ev["kind"] == "INFO" and not (ev.get("detail") or "").startswith("Maintenance"):
            return
        e = {"kind": ev["kind"], "id": ev.get("device_id"), "name": ev.get("name") or "", "detail": ev.get("detail") or ""}
        if ev.get("maint"):
            e["m"] = 1
        if ev.get("net"):
            e["n"] = 1
        with self.lock:
            self._write({"t": ev["ts"], "ev": e})

    def _loop(self):
        time.sleep(HIST_STEP - time.time() % HIST_STEP + 1)
        while True:
            try:
                self.sample()
            except Exception as exc:   # history must never stop the program
                print("! history:", exc)
            time.sleep(max(5, HIST_STEP - time.time() % HIST_STEP + 1))

    def sample(self, t=None):
        mon = self.monitor
        snap = mon.snapshot()
        t = int(t or time.time())
        per = max(1, int(round(HIST_STEP / max(1, snap["settings"].get("interval") or 5))))
        names, rows = {}, {}
        for d in snap["devices"]:
            names[d["id"]] = [d["name"], d.get("group") or "", d["host"]]
            hist = [h for h in (d.get("history") or [])[-per:] if h is not None]
            ms = round(sum(hist) / len(hist), 1) if hist else None
            s = d.get("stats") if d.get("stats") and (d["stats"].get("age") or 0) < 90 else {}
            cpu = (s.get("cpu") or {}) if s else {}
            gtemps = [g.get("temp") for g in (s.get("gpus") or []) if g.get("temp") is not None] if s else []
            code = HIST_CODE.get(d["state"], "x")
            if snap.get("net_lost") and code in "dw":
                code = "x"                 # our own network was down: we don't know, so it doesn't count against the device
            rows[d["id"]] = [code, ms, cpu.get("usage"), cpu.get("temp"),
                             max(gtemps) if gtemps else None, (s.get("ram") or {}).get("usage") if s else None]
        day = datetime.fromtimestamp(t).strftime("%Y-%m-%d")
        with self.lock:
            if names != self.names or day != self.day:
                self._write({"t": t, "show": snap["show_name"], "names": names})
                self.names, self.day = names, day
            if rows:
                self._write({"t": t, "d": rows})
        if self.pruned != day:
            self.pruned = day
            self._prune()

    def _prune(self):
        cutoff = (datetime.now() - timedelta(days=HIST_KEEP_DAYS)).strftime("%Y-%m-%d")
        try:
            for f in os.listdir(self.folder()):
                if re.fullmatch(r"\d{4}-\d\d-\d\d\.jsonl", f) and f[:10] < cutoff:
                    os.remove(os.path.join(self.folder(), f))
        except OSError:
            pass

    # ----- reading -----
    def _day(self, path):
        """Everything in one day file; only the new part of a growing file is read again."""
        try:
            size = os.path.getsize(path)
        except OSError:
            return None
        with self.lock:
            c = self.cache.get(path)
            if c is None or size < c["pos"]:
                c = {"pos": 0, "names": [], "samples": [], "events": []}
            if size > c["pos"]:
                try:
                    with open(path, "rb") as fh:
                        fh.seek(c["pos"])
                        chunk = fh.read(size - c["pos"])
                except OSError:
                    return c
                end = chunk.rfind(b"\n") + 1          # leave a half-written last line for next time
                for line in chunk[:end].splitlines():
                    try:
                        o = json.loads(line.decode("utf-8"))
                        t = int(o["t"])
                    except (ValueError, KeyError, TypeError, UnicodeDecodeError):
                        continue
                    if "d" in o:
                        c["samples"].append((t, o["d"]))
                    elif "ev" in o:
                        c["events"].append(dict(o["ev"], ts=t))
                    elif "names" in o:
                        c["names"].append((t, o.get("show") or "", o["names"]))
                c["pos"] += end
            self.cache[path] = c
            if len(self.cache) > 8:
                for k in sorted(self.cache)[:len(self.cache) - 8]:
                    if k != path:
                        self.cache.pop(k, None)
            return c

    def read(self, t0, t1):
        """(samples, events, names) between t0 and t1; names = id -> [name, group, host, show] (latest wins)."""
        samples, events, names = [], [], {}
        day = datetime.fromtimestamp(t0).date()
        while day <= datetime.fromtimestamp(t1).date():
            c = self._day(os.path.join(self.folder(), day.strftime("%Y-%m-%d") + ".jsonl"))
            day += timedelta(days=1)
            if not c:
                continue
            for t, show, nm in c["names"]:
                if t <= t1:
                    for k, v in nm.items():
                        names[k] = list(v[:3]) + [show]
            samples.extend(s for s in c["samples"] if t0 <= s[0] <= t1)
            events.extend(e for e in c["events"] if t0 <= e["ts"] <= t1)
        return samples, events, names

    @staticmethod
    def _range(q, default_hours=24):
        now = time.time()
        try:
            t1 = float(q.get("to") or now)
            t0 = float(q.get("from") or (t1 - float(q.get("hours") or default_hours) * 3600))
        except ValueError:
            raise ValidationError("Bad time range.")
        t1 = min(t1, now)
        if t1 - t0 < 600:
            t0 = t1 - 600
        if t1 - t0 > 62 * 86400:
            raise ValidationError("Pick at most two months at a time.")
        return t0, t1

    def device(self, dev_id, q):
        """Graph points for one device: [t, worst state, avg ping, max cpu, max cpu temp, max gpu temp, max ram] per bucket."""
        t0, t1 = self._range(q)
        samples, events, names = self.read(t0, t1)
        n = 360
        step = max(HIST_STEP, (t1 - t0) / n)
        buckets = {}
        for t, rows in samples:
            r = rows.get(dev_id)
            if not r:
                continue
            b = int((t - t0) // step)
            cur = buckets.get(b)
            if cur is None:
                buckets[b] = [r[0], [r[1]] if r[1] is not None else [], r[2], r[3], r[4], r[5]]
                continue
            cur[0] = _hist_worse(r[0], cur[0])
            if r[1] is not None:
                cur[1].append(r[1])
            for i in (2, 3, 4, 5):
                if r[i] is not None and (cur[i] is None or r[i] > cur[i]):
                    cur[i] = r[i]
        points = [[round(t0 + (b + 0.5) * step), v[0], round(sum(v[1]) / len(v[1]), 1) if v[1] else None] + v[2:]
                  for b, v in sorted(buckets.items())]
        nm = names.get(dev_id) or [dev_id, "", "", ""]
        evs = [e for e in events if e.get("id") == dev_id][-200:]
        return {"id": dev_id, "name": nm[0], "group": nm[1], "host": nm[2], "from": t0, "to": t1, "step": step,
                "points": points, "events": evs}

    def overview(self, q):
        """A state strip per device (worst state per bucket, '' = not recorded) for the timeline of the whole show."""
        t0, t1 = self._range(q)
        samples, events, names = self.read(t0, t1)
        # 240 slots, but never shorter than one sample (1 a minute): 1 hour = 60 slots, 3 hours = 180. Before (20 Oct 2026),
        # a short range still sent 240 slots with only the first 60 / 180 used, so the page drew the hour in the left quarter.
        n = min(240, max(1, int((t1 - t0) // HIST_STEP)))
        step = (t1 - t0) / n
        strips = {}
        for t, rows in samples:
            b = min(n - 1, int((t - t0) // step))
            for k, r in rows.items():
                s = strips.setdefault(k, [""] * n)
                s[b] = _hist_worse(r[0], s[b]) if s[b] else r[0]
        with self.monitor.lock:
            order = [d["id"] for d in self.monitor.devices]
            gorder = [g["name"] for g in self.monitor.groups]
            for d in self.monitor.devices:
                names[d["id"]] = [d["name"], d.get("group") or "", d["host"], ""]
        rank = {i: n for n, i in enumerate(order)}
        ids = sorted(strips, key=lambda i: (i not in rank, gorder.index((names.get(i) or ["", ""])[1]) if (names.get(i) or ["", ""])[1] in gorder else len(gorder),
                                            rank.get(i, 0), (names.get(i) or [i])[0].lower()))
        return {"from": t0, "to": t1, "step": step, "buckets": n,
                "devices": [{"id": i, "name": (names.get(i) or [i])[0], "group": (names.get(i) or ["", ""])[1],
                             "current": i in order, "strip": "".join(c or "-" for c in strips[i])} for i in ids]}

    def report_data(self, t0, t1, only_show=True):
        """Numbers for the post-show report."""
        samples, events, names = self.read(t0, t1)
        mon = self.monitor
        with mon.lock:
            show = mon.show_name
            current = [d["id"] for d in mon.devices]
            cur_info = {d["id"]: [d["name"], d.get("group") or "", d["host"]] for d in mon.devices}
            group_order = [g["name"] for g in mon.groups]
        keep = set(current) | {k for k, v in names.items() if v[3] == show} if only_show else set(names) | set(current)
        stats = {}
        last_t = {}
        for t, rows in samples:
            for k, r in rows.items():
                if k not in keep:
                    continue
                st = stats.setdefault(k, {"min": 0, "counted": 0, "down": 0, "nosig": 0, "warn": 0, "ms": [], "cpu": None,
                                          "ct": None, "gt": None, "strip": {}})
                dt = min(HIST_STEP * 3, t - last_t[k]) if k in last_t else HIST_STEP
                last_t[k] = t
                st["min"] += dt
                if r[0] in HIST_COUNTED:
                    st["counted"] += dt
                if r[0] == "d":
                    st["down"] += dt
                elif r[0] == "n":
                    st["nosig"] += dt
                elif r[0] == "w":
                    st["warn"] += dt
                if r[1] is not None:
                    st["ms"].append(r[1])
                for key, i in (("cpu", 2), ("ct", 3), ("gt", 4)):
                    if r[i] is not None and (st[key] is None or r[i] > st[key]):
                        st[key] = r[i]
                b = min(119, int((t - t0) * 120 // max(1, t1 - t0)))
                st["strip"][b] = _hist_worse(r[0], st["strip"].get(b, "p")) if b in st["strip"] else r[0]
        # incidents: DOWN -> UP and NOSIG -> SIGOK per device
        incidents, open_ = [], {}
        notes, maint = [], []
        for e in sorted(events, key=lambda e: e["ts"]):
            k = e.get("id")
            if k is None and e["kind"] == "INFO" and (e.get("detail") or "").startswith("Maintenance"):
                maint.append(e)
                continue
            if k is None and e["kind"] == "DOWN" and (e.get("detail") or "").startswith("NO DEVICE ANSWERS"):
                if open_.get("net") is None:
                    open_["net"] = {"id": None, "name": "Show Monitor's own network", "kind": "network lost", "start": e["ts"],
                                    "end": None, "detail": e["detail"].split(": ", 1)[-1], "end_detail": ""}
                    incidents.append(open_["net"])
                continue
            if k is None and e["kind"] == "UP" and (e.get("detail") or "").startswith("Network back"):
                item = open_.pop("net", None)
                if item:
                    item["end"], item["end_detail"] = e["ts"], e["detail"]
                continue
            if k not in keep:
                continue
            kind = e["kind"]
            if kind in ("DOWN", "NOSIG") and (e.get("m") or e.get("n")):
                open_.setdefault((k, kind), None)      # dropped during maintenance: not an incident
                continue
            if kind in ("DOWN", "NOSIG"):
                if open_.get((k, kind)) is None:
                    item = {"id": k, "name": e["name"], "kind": ("offline at start" if (e.get("detail") or "").startswith("not answering since")
                                                                 else "offline") if kind == "DOWN" else "no signal",
                            "start": e["ts"], "end": None, "detail": e["detail"], "end_detail": ""}
                    open_[(k, kind)] = item
                    incidents.append(item)
            elif kind in ("UP", "SIGOK"):
                item = open_.pop((k, "DOWN" if kind == "UP" else "NOSIG"), None)
                if item:
                    item["end"], item["end_detail"] = e["ts"], e["detail"]
            elif kind == "INFO" and HIST_INFO_RE.search(e["detail"] or ""):
                notes.append(e)
        devs = []
        for k, st in stats.items():
            nm = cur_info.get(k) or (names.get(k) or [k, "", ""])[:3]
            av = round(100.0 * (st["counted"] - st["down"]) / st["counted"], 2) if st["counted"] else None
            devs.append({"id": k, "name": nm[0], "group": nm[1], "host": nm[2], "monitored": st["min"], "counted": st["counted"],
                         "down": st["down"], "nosig": st["nosig"], "warn": st["warn"], "availability": av,
                         "drops": sum(1 for i in incidents if i["id"] == k and i["kind"] == "offline"),
                         "sig_issues": sum(1 for i in incidents if i["id"] == k and i["kind"] == "no signal"),
                         "ping": round(sum(st["ms"]) / len(st["ms"]), 1) if st["ms"] else None,
                         "ping_max": max(st["ms"]) if st["ms"] else None,
                         "cpu_max": st["cpu"], "cpu_temp_max": st["ct"], "gpu_temp_max": st["gt"],
                         "strip": "".join(st["strip"].get(b, "-") for b in range(120))})
        rank = {d: i for i, d in enumerate(current)}
        devs.sort(key=lambda d: (group_order.index(d["group"]) if d["group"] in group_order else len(group_order), rank.get(d["id"], 1e9), d["name"].lower()))
        counted = sum(d["counted"] for d in devs)
        down = sum(d["down"] for d in devs)
        return {"show": show, "from": t0, "to": t1, "devices": devs, "incidents": incidents, "notes": notes[-60:], "maint": maint[-40:],
                "availability": round(100.0 * (counted - down) / counted, 2) if counted else None,
                "downtime": down, "samples": len(samples),
                "first": samples[0][0] if samples else None, "last": samples[-1][0] if samples else None}


REPORT_CSS = """
:root { --ink:#11161D; --muted:#5B6575; --line:#D9DEE5; --up:#1FA055; --warn:#E09400; --down:#D93636; --nosig:#D9448C; --off:#9AA3B1; }
* { box-sizing: border-box; }
body { margin: 0; background: #EEF1F5; color: var(--ink); font: 13px/1.45 -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif; }
.page { max-width: 1000px; margin: 18px auto; overflow: hidden; background: #fff; padding: 28px 34px; border-radius: 10px; box-shadow: 0 2px 14px rgba(0,0,0,.08); }
.bar { max-width: 1000px; margin: 14px auto 0; display: flex; gap: 8px; justify-content: flex-end; padding: 0 4px; }
.bar button { font: inherit; padding: 8px 14px; border-radius: 8px; border: 1px solid #B8C0CC; background: #fff; cursor: pointer; }
.bar button.primary { background: #2D6BE4; color: #fff; border-color: #2D6BE4; }
h1 { font-size: 22px; margin: 0 0 2px; }
h2 { font-size: 15px; margin: 22px 0 8px; padding-bottom: 4px; border-bottom: 2px solid var(--ink); }
.sub { color: var(--muted); }
.kpis { display: grid; grid-template-columns: repeat(5, 1fr); gap: 10px; margin: 18px 0 6px; }
.kpi { border: 1px solid var(--line); border-radius: 8px; padding: 10px 12px; }
.kpi b { display: block; font-size: 20px; }
.kpi span { color: var(--muted); font-size: 11.5px; }
table { width: 100%; border-collapse: collapse; }
th, td { text-align: left; padding: 5px 6px; border-bottom: 1px solid var(--line); vertical-align: top; }
th { font-size: 11px; text-transform: uppercase; letter-spacing: .03em; color: var(--muted); font-weight: 600; }
td.n, th.n { text-align: right; white-space: nowrap; }
tr.grp td { background: #F4F6F9; font-weight: 700; padding-top: 7px; }
.strip { display: flex; height: 12px; width: 100%; min-width: 120px; border-radius: 2px; overflow: hidden; background: #F1F3F6; }
.strip i { flex: 1; }
.c-u { background: var(--up); } .c-w { background: var(--warn); } .c-d { background: var(--down); } .c-n { background: var(--nosig); }
.c-s, .c-o, .c-b, .c-m { background: var(--off); } .c-r { background: #4C7DDB; } .c-p, .c-x { background: #DADFE6; } .c-z { background: transparent; }
.tw { overflow-x: auto; }
.good { color: var(--up); font-weight: 700; } .bad { color: var(--down); font-weight: 700; } .meh { color: var(--warn); font-weight: 700; }
.legend { color: var(--muted); font-size: 11.5px; margin-top: 6px; display: flex; gap: 12px; flex-wrap: wrap; }
.legend i { display: inline-block; width: 10px; height: 10px; border-radius: 2px; margin-right: 4px; vertical-align: -1px; }
.notes { border: 1px dashed #B8C0CC; border-radius: 8px; min-height: 64px; padding: 10px 12px; white-space: pre-wrap; }
.notes:empty::before { content: attr(data-ph); color: #9AA3B1; }
.foot { margin-top: 22px; color: var(--muted); font-size: 11px; display: flex; justify-content: space-between; gap: 10px; flex-wrap: wrap; }
.empty { color: var(--muted); padding: 8px 0; }
@media (max-width: 860px) { .page { padding: 18px 16px; margin: 8px; } .kpis { grid-template-columns: repeat(3, 1fr); } }
@media (max-width: 700px) { .page { padding: 18px 14px; margin: 8px; } .kpis { grid-template-columns: repeat(2, 1fr); } .hide-sm { display: none; } }
@page { size: A4; margin: 12mm 10mm; }
@media print {
  body { background: #fff; } .bar { display: none; } .page { box-shadow: none; margin: 0; max-width: none; padding: 0; border-radius: 0; }
  .notes { border-color: #ccc; } .notes:empty { display: none; } h2 { break-after: avoid; } tr { break-inside: avoid; }
  body { font-size: 12px; } th, td { padding: 4px 5px; } .strip { min-width: 90px; }   /* the device table fits A4 */
  .foot { margin-top: 10px; break-before: avoid; break-inside: avoid; }   /* not alone on a last page */
  * { -webkit-print-color-adjust: exact; print-color-adjust: exact; }
}
"""


def _rep_dur(sec):
    sec = int(sec or 0)
    if sec < 60:
        return "%d s" % sec if sec else "0"
    m = sec // 60
    if m < 60:
        return "%d min" % m
    h, m = divmod(m, 60)
    if h < 48:
        return "%d h %02d min" % (h, m)
    return "%d days %d h" % divmod(h, 24)


def report_html(data, pdf=False):
    """The post-show report page. pdf=True: for printing to a PDF file (no buttons, no notes box to type in)."""
    esc = html_escape
    t0, t1 = data["from"], data["to"]

    def when(ts, with_day=None):
        dt = datetime.fromtimestamp(ts)
        multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()
        return dt.strftime("%a %d %b %H:%M" if (with_day if with_day is not None else multi) else "%H:%M")

    offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone) // 60
    tz = "UTC%+03d:%02d" % (offset // 60, abs(offset) % 60) if offset % 60 else "UTC%+d" % (offset // 60)
    av = data["availability"]
    cls = (lambda v: "good" if v is None or v >= 99.9 else "meh" if v >= 99 else "bad")
    devs = data["devices"]
    inc = data["incidents"]
    longest = max(((i["end"] or t1) - i["start"] for i in inc if i["kind"] == "offline"), default=0)
    out = ['<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">',
           "<title>%s - show report</title><style>%s</style></head><body>" % (esc(data["show"]), REPORT_CSS),
           ("" if pdf else '<div class="bar"><button type="button" onclick="history.length>1?history.back():window.close()">Close</button>'
                           '<button type="button" class="primary" onclick="window.print()">Print / save as PDF</button></div>') + '<div class="page">',
           "<h1>%s</h1>" % esc(data["show"]),
           '<div class="sub">Show report · %s → %s (%s, venue time)</div>' % (esc(when(t0, True)), esc(when(t1, True)), esc(tz))]
    if not data["samples"]:
        out.append('<p class="empty">Nothing was recorded in this time. History starts when Show Monitor v1.19 or newer runs; '
                   "pick a time when it was running.</p>")
    out.append('<div class="kpis">'
               '<div class="kpi"><b class="%s">%s</b><span>availability (all devices)</span></div>' % (cls(av), "%.2f %%" % av if av is not None else "–") +
               '<div class="kpi"><b>%d</b><span>devices monitored</span></div>' % len(devs) +
               '<div class="kpi"><b class="%s">%d</b><span>times a device went offline</span></div>' % ("bad" if any(i["kind"] == "offline" for i in inc) else "good",
                                                                                                     sum(1 for i in inc if i["kind"] == "offline")) +
               '<div class="kpi"><b>%s</b><span>total device downtime</span></div>' % esc(_rep_dur(data["downtime"])) +
               '<div class="kpi"><b>%s</b><span>longest outage</span></div></div>' % esc(_rep_dur(longest)))
    if data["first"] and (data["first"] - t0 > 900 or t1 - data["last"] > 900):
        out.append('<div class="sub">Recorded from %s to %s.</div>' % (esc(when(data["first"], True)), esc(when(data["last"], True))))
    if not pdf:
        out.append('<h2>Notes</h2><div class="notes" contenteditable="true" data-ph="Click here to add notes for the client before printing '
                   '(what was fixed, changes made, recommendations)…"></div>')
    # devices
    out.append("<h2>Devices</h2>")
    if devs:
        out.append('<div class="tw"><table><thead><tr><th>Device</th><th class="hide-sm">Address</th><th class="n">Available</th><th class="n">Offline</th>'
                   '<th class="n hide-sm">Drops</th><th class="n hide-sm">No signal</th><th class="n hide-sm">Ping</th>'
                   '<th class="n hide-sm">Hottest</th><th style="width:28%%">%s → %s</th></tr></thead><tbody>' % (esc(when(t0)), esc(when(t1))))
        group = None
        for d in devs:
            if d["group"] != group:
                group = d["group"]
                out.append('<tr class="grp"><td colspan="9">%s</td></tr>' % esc(group or "Other"))
            hot = max([v for v in (d["cpu_temp_max"], d["gpu_temp_max"]) if v is not None], default=None)
            out.append("<tr><td>%s</td><td class='hide-sm'>%s</td><td class='n %s'>%s</td><td class='n'>%s</td><td class='n hide-sm'>%s</td>"
                       "<td class='n hide-sm'>%s</td><td class='n hide-sm'>%s</td><td class='n hide-sm'>%s</td><td><div class='strip'>%s</div></td></tr>" % (
                           esc(d["name"]), esc(d["host"]), cls(d["availability"]),
                           "%.2f %%" % d["availability"] if d["availability"] is not None else "–",
                           esc(_rep_dur(d["down"])) if d["down"] else "–", d["drops"] or "–",
                           esc(_rep_dur(d["nosig"])) if d["nosig"] else "–",
                           "%s ms" % d["ping"] if d["ping"] is not None else "–",
                           "%d °C" % round(hot) if hot is not None else "–",
                           "".join('<i class="c-%s"></i>' % ("z" if c == "-" else c) for c in d["strip"])))
        out.append("</tbody></table></div>")
        out.append('<div class="legend"><span><i class="c-u"></i>online</span><span><i class="c-w"></i>unstable</span><span><i class="c-d"></i>offline</span>'
                   '<span><i class="c-n"></i>no signal / audio / program</span><span><i class="c-s"></i>switched off / starting</span>'
                   '<span><i class="c-r"></i>maintenance</span><span><i class="c-p"></i>paused</span><span>blank = Show Monitor wasn\'t running</span></div>')
        out.append('<div class="legend">Available = time online ÷ time it should have been on (switched off, paused, starting and maintenance times don\'t count).</div>')
    else:
        out.append('<p class="empty">No devices recorded in this time.</p>')
    # incidents
    out.append("<h2>Incidents</h2>")
    if inc:
        out.append('<div class="tw"><table><thead><tr><th>Started</th><th>Device</th><th>What happened</th><th>Back</th><th class="n">Lasted</th></tr></thead><tbody>')
        for i in inc:
            out.append("<tr><td>%s</td><td>%s</td><td>%s%s</td><td>%s</td><td class='n'>%s</td></tr>" % (
                esc(when(i["start"])), esc(i["name"]), "<b>%s</b> · " % esc(i["kind"].upper()), esc(i["detail"]),
                esc(when(i["end"])) if i["end"] else "<span class='bad'>not back by the end</span>",
                esc(_rep_dur((i["end"] or t1) - i["start"]))))
        out.append("</tbody></table></div>")
    else:
        out.append('<p class="empty good">No device went offline and no signal was lost.</p>' if data["samples"] else '<p class="empty">–</p>')
    if data["maint"]:
        out.append('<h2>Maintenance / rehearsal</h2><div class="tw"><table><tbody>')
        for e in data["maint"]:
            out.append("<tr><td style='width:120px'>%s</td><td>%s</td></tr>" % (esc(when(e["ts"])), esc(e.get("detail") or "")))
        out.append("</tbody></table></div>")
    if data["notes"]:
        out.append('<h2>Warnings</h2><div class="tw"><table><tbody>')
        for e in data["notes"]:
            out.append("<tr><td style='width:120px'>%s</td><td style='width:200px'>%s</td><td>%s</td></tr>" % (
                esc(when(e["ts"])), esc(e.get("name") or ""), esc(e.get("detail") or "")))
        out.append("</tbody></table></div>")
    out.append('<div class="foot"><span>Made by Show Monitor v%s · checked every few seconds, recorded every minute</span><span>Printed %s</span></div>'
               % (APP_VERSION, esc(datetime.now().strftime("%d %b %Y %H:%M"))))
    out.append("</div></body></html>")
    return "".join(out)


# --------------------------------------------------------------------------- #
#  The report as a PDF (Boss: a PDF opens straight away on any phone, an HTML file has to be downloaded first).
#  Best: the computer's own Edge / Chrome / Chromium prints the report page (the same look, any language: Windows
#  always has Edge, Raspberry Pi OS with a desktop has Chromium). Else Show Monitor's own simple PDF writer below.
# --------------------------------------------------------------------------- #

_PDF_BROWSER = []


def pdf_browser():
    """A Chromium-family browser that can print a page to PDF without a screen, or "" (env SHOWMON_PDF_BROWSER: a path or "none")."""
    if _PDF_BROWSER:
        return _PDF_BROWSER[0]
    import shutil
    found = ""
    env = os.environ.get("SHOWMON_PDF_BROWSER", "").strip()
    if env:
        found = "" if env.lower() == "none" else env
    elif IS_WINDOWS:
        bases = [os.environ.get(k) for k in ("ProgramFiles(x86)", "ProgramFiles", "LOCALAPPDATA")]
        for rel in (r"Microsoft\Edge\Application\msedge.exe", r"Google\Chrome\Application\chrome.exe"):
            found = next((os.path.join(b, rel) for b in bases if b and os.path.isfile(os.path.join(b, rel))), "")
            if found:
                break
    elif IS_MAC:
        found = next((p for p in ("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                                  "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
                                  "/Applications/Chromium.app/Contents/MacOS/Chromium") if os.path.isfile(p)), "")
    else:
        found = next((shutil.which(n) for n in ("chromium", "chromium-browser", "google-chrome", "google-chrome-stable",
                                                "microsoft-edge", "microsoft-edge-stable") if shutil.which(n)), "") or ""
    _PDF_BROWSER.append(found)
    return found


def html_to_pdf(html, timeout=60):
    """-> (pdf bytes, "") or (None, why): the page printed by a headless browser (paper size from the page's @page rule)."""
    import shutil
    import tempfile
    exe = pdf_browser()
    if not exe:
        return None, "no Edge / Chrome / Chromium on this computer"
    tmp = tempfile.mkdtemp(prefix="smpdf")
    try:
        page, out = os.path.join(tmp, "report.html"), os.path.join(tmp, "report.pdf")
        with open(page, "w", encoding="utf-8") as fh:
            fh.write(html)
        args = [exe, "--headless", "--disable-gpu", "--no-first-run", "--no-default-browser-check", "--disable-extensions",
                "--disable-background-networking", "--disable-sync", "--user-data-dir=" + os.path.join(tmp, "profile"),
                "--no-pdf-header-footer", "--print-to-pdf-no-header", "--print-to-pdf=" + out,
                "file:///" + page.replace("\\", "/").lstrip("/")]
        if not IS_WINDOWS and hasattr(os, "geteuid") and os.geteuid() == 0:
            args.insert(1, "--no-sandbox")              # the Pi service runs as root: Chromium won't start without this
        kw = {"stdin": subprocess.DEVNULL, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
        if IS_WINDOWS:
            kw["creationflags"] = 0x08000000 | 0x00000200   # no console window, own process group
        else:
            kw["start_new_session"] = True
        proc = subprocess.Popen(args, **kw)
        try:
            proc.wait(timeout)
        except subprocess.TimeoutExpired:
            if IS_WINDOWS:
                subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True, creationflags=0x08000000)
            else:
                try:
                    os.killpg(proc.pid, 9)
                except OSError:
                    proc.kill()
            return None, "the browser took longer than %d s" % timeout
        data = b""
        if os.path.exists(out):
            with open(out, "rb") as fh:
                data = fh.read()
        return (data, "") if data.startswith(b"%PDF") else (None, "the browser made no PDF")
    except OSError as exc:
        return None, "couldn't start the browser (%s)" % exc
    finally:
        for _ in range(20):                              # the browser may hold its profile files for a moment
            try:
                shutil.rmtree(tmp)
                break
            except OSError:
                time.sleep(0.3)


def report_pdf(data):
    """-> (pdf bytes, how): the report page printed by the browser, else the built-in simple PDF."""
    pdf, why = html_to_pdf(report_html(data, pdf=True))
    if pdf:
        return pdf, "browser"
    return report_pdf_basic(data), "built-in (%s)" % why


# Helvetica / Helvetica-Bold widths (1/1000 em) for characters 32-126: the PDF standard fonts, nothing to embed
_HELV_W = ([278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278] + [556] * 10 +
           [278, 278, 584, 584, 584, 556, 1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778, 667, 778,
            722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556, 333, 556, 556, 500, 556, 556, 278, 556, 556, 222,
            222, 500, 222, 833, 556, 556, 556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584])
_HELVB_W = ([278, 333, 474, 556, 556, 889, 722, 238, 333, 333, 389, 584, 278, 333, 278, 278] + [556] * 10 +
            [333, 333, 584, 584, 584, 611, 975, 722, 722, 722, 722, 667, 611, 778, 722, 278, 556, 722, 611, 833, 722, 778, 667, 778,
             722, 667, 611, 722, 667, 944, 667, 667, 611, 333, 278, 333, 584, 556, 333, 556, 611, 556, 611, 556, 333, 611, 611, 278,
             278, 556, 278, 889, 611, 611, 611, 611, 389, 556, 333, 611, 556, 778, 556, 556, 500, 389, 280, 389, 584])
_PDF_COL = {"u": (0.12, 0.63, 0.33), "w": (0.88, 0.58, 0.0), "d": (0.85, 0.21, 0.21), "n": (0.85, 0.27, 0.55), "s": (0.60, 0.64, 0.69),
            "o": (0.60, 0.64, 0.69), "b": (0.60, 0.64, 0.69), "m": (0.60, 0.64, 0.69), "r": (0.30, 0.49, 0.86), "p": (0.85, 0.87, 0.90),
            "x": (0.85, 0.87, 0.90)}


class _PdfDoc(object):
    """A tiny A4 PDF writer: text in Helvetica (Latin characters; others print as ?), filled boxes, lines, page breaks."""
    W, H, L, R, TOP, BOT = 595.28, 841.89, 36.0, 36.0, 40.0, 46.0

    def __init__(self):
        self.pages, self.ops, self.y = [], None, 0.0
        self.new_page()

    def new_page(self):
        self.ops = []
        self.pages.append(self.ops)
        self.y = self.H - self.TOP

    def need(self, h):
        if self.y - h < self.BOT:
            self.new_page()
            return True
        return False

    @staticmethod
    def width(text, size, bold=False):
        tab = _HELVB_W if bold else _HELV_W
        return sum(tab[ord(c) - 32] if 32 <= ord(c) <= 126 else 556 for c in text) * size / 1000.0

    def fit(self, text, size, w, bold=False):
        text = str(text)
        if self.width(text, size, bold) <= w:
            return text
        while text and self.width(text + "...", size, bold) > w:
            text = text[:-1]
        return text + "..."

    def wrap(self, text, size, w, bold=False):
        lines, cur = [], ""
        for word in str(text).split():
            t = (cur + " " + word) if cur else word
            if self.width(t, size, bold) <= w:
                cur = t
            else:
                if cur:
                    lines.append(cur)
                cur = self.fit(word, size, w, bold)
        return lines + ([cur] if cur else []) or [""]

    def text(self, x, y, text, size=9, bold=False, color=(0.07, 0.09, 0.11), right=None):
        if right is not None:
            x = right - self.width(text, size, bold)
        raw = str(text).encode("cp1252", "replace").replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)")
        self.ops.append("BT %.3f %.3f %.3f rg /%s %.1f Tf 1 0 0 1 %.2f %.2f Tm (%s) Tj ET" % (
            color[0], color[1], color[2], "F2" if bold else "F1", size, x, y, raw.decode("latin-1")))

    def box(self, x, y, w, h, color):
        self.ops.append("%.3f %.3f %.3f rg %.2f %.2f %.2f %.2f re f" % (color[0], color[1], color[2], x, y, w, h))

    def line(self, x1, y1, x2, y2, color=(0.85, 0.87, 0.90), width=0.6):
        self.ops.append("%.3f %.3f %.3f RG %.2f w %.2f %.2f m %.2f %.2f l S" % (color[0], color[1], color[2], width, x1, y1, x2, y2))

    def build(self, title, footer):
        import zlib
        n = len(self.pages)
        for i, ops in enumerate(self.pages, 1):
            self.ops = ops
            self.text(self.L, 24, footer, 7.5, color=(0.36, 0.40, 0.46))
            self.text(0, 24, "page %d of %d" % (i, n), 7.5, color=(0.36, 0.40, 0.46), right=self.W - self.R)
        objs = [None, None, b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>",
                b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>"]
        kids = []
        for ops in self.pages:
            raw = zlib.compress("\n".join(ops).encode("latin-1"))
            objs.append(b"<< /Length %d /Filter /FlateDecode >>\nstream\n" % len(raw) + raw + b"\nendstream")
            objs.append(("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %.2f %.2f] /Resources << /Font << /F1 3 0 R /F2 4 0 R >> >> "
                         "/Contents %d 0 R >>" % (self.W, self.H, len(objs))).encode())
            kids.append(len(objs))
        info = "(%s)" % title.encode("cp1252", "replace").replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)").decode("latin-1")
        objs.append(("<< /Title %s /Producer (Show Monitor v%s) >>" % (info, APP_VERSION)).encode("latin-1"))
        objs[0] = b"<< /Type /Catalog /Pages 2 0 R >>"
        objs[1] = ("<< /Type /Pages /Kids [%s] /Count %d >>" % (" ".join("%d 0 R" % k for k in kids), len(kids))).encode()
        out, offs = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n"), []
        for i, body in enumerate(objs, 1):
            offs.append(len(out))
            out += b"%d 0 obj\n" % i + body + b"\nendobj\n"
        xref = len(out)
        out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1) + b"".join(b"%010d 00000 n \n" % o for o in offs)
        out += b"trailer\n<< /Size %d /Root 1 0 R /Info %d 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (len(objs) + 1, len(objs), xref)
        return bytes(out)


def report_pdf_basic(data):
    """The report as a simple PDF made by Show Monitor itself (for computers without Edge / Chrome / Chromium)."""
    t0, t1 = data["from"], data["to"]
    multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()

    def when(ts, with_day=None):
        return datetime.fromtimestamp(ts).strftime("%a %d %b %H:%M" if (with_day if with_day is not None else multi) else "%H:%M")

    offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone) // 60
    tz = "UTC%+03d:%02d" % (offset // 60, abs(offset) % 60) if offset % 60 else "UTC%+d" % (offset // 60)
    ink, muted, line = (0.07, 0.09, 0.11), (0.36, 0.40, 0.46), (0.85, 0.87, 0.90)
    good, meh, bad = (0.12, 0.63, 0.33), (0.88, 0.58, 0.0), (0.85, 0.21, 0.21)
    colr = (lambda v: good if v is None or v >= 99.9 else meh if v >= 99 else bad)
    devs, inc = data["devices"], data["incidents"]
    longest = max(((i["end"] or t1) - i["start"] for i in inc if i["kind"] == "offline"), default=0)
    pdf = _PdfDoc()
    L, R = pdf.L, pdf.W - pdf.R
    pdf.text(L, pdf.y - 18, pdf.fit(data["show"], 18, R - L, True), 18, True)
    pdf.y -= 34
    pdf.text(L, pdf.y, "Show report  |  %s  ->  %s  (%s, venue time)" % (when(t0, True), when(t1, True), tz), 9.5, color=muted)
    pdf.y -= 26
    av = data["availability"]
    kpis = [("%.2f %%" % av if av is not None else "-", "availability (all devices)", colr(av)), (str(len(devs)), "devices monitored", ink),
            (str(sum(1 for i in inc if i["kind"] == "offline")), "times a device went offline", bad if any(i["kind"] == "offline" for i in inc) else good),
            (_rep_dur(data["downtime"]), "total device downtime", ink), (_rep_dur(longest), "longest outage", ink)]
    kw = (R - L - 4 * 8) / 5.0
    for k, (big, small, c) in enumerate(kpis):
        x = L + k * (kw + 8)
        for x1, y1, x2, y2 in ((x, pdf.y, x + kw, pdf.y), (x, pdf.y - 46, x + kw, pdf.y - 46), (x, pdf.y, x, pdf.y - 46), (x + kw, pdf.y, x + kw, pdf.y - 46)):
            pdf.line(x1, y1, x2, y2, line)
        pdf.text(x + 8, pdf.y - 19, pdf.fit(big, 15, kw - 14, True), 15, True, c)
        for k2, ln in enumerate(pdf.wrap(small, 7, kw - 14)[:2]):        # a long label on two lines
            pdf.text(x + 8, pdf.y - 31 - 8.5 * k2, ln, 7, color=muted)
    pdf.y -= 56
    if not data["samples"]:
        pdf.text(L, pdf.y, "Nothing was recorded in this time: pick a time when Show Monitor was running.", 9.5, color=muted)
        pdf.y -= 16

    def heading(title):
        pdf.need(40)
        pdf.y -= 10
        pdf.text(L, pdf.y, title, 12, True)
        pdf.y -= 5
        pdf.line(L, pdf.y, R, pdf.y, ink, 1.2)
        pdf.y -= 14

    # devices: name, address, available, offline, drops, no signal, ping, hottest, timeline
    heading("Devices")
    cols = [("Device", 118, False), ("Address", 76, False), ("Available", 48, True), ("Offline", 46, True), ("Drops", 28, True),
            ("No signal", 42, True), ("Ping", 36, True), ("Hottest", 34, True)]
    strip_x = L + sum(c[1] for c in cols) + 6
    strip_w = R - strip_x

    def dev_head():
        x = L
        for name, w, right in cols:
            pdf.text(x + 2, pdf.y, name.upper(), 6.5, True, muted, right=(x + w - 2) if right else None)
            x += w
        pdf.text(strip_x, pdf.y, "%s -> %s" % (when(t0), when(t1)), 6.5, True, muted)
        pdf.y -= 5
        pdf.line(L, pdf.y, R, pdf.y)
        pdf.y -= 11
    if devs:
        dev_head()
        group = None
        for d in devs:
            if pdf.need(28):
                dev_head()
            if d["group"] != group:
                group = d["group"]
                pdf.box(L, pdf.y - 4, R - L, 13, (0.96, 0.97, 0.98))
                pdf.text(L + 2, pdf.y, pdf.fit(group or "Other", 8.5, R - L - 4, True), 8.5, True)
                pdf.y -= 14
            hot = max([v for v in (d["cpu_temp_max"], d["gpu_temp_max"]) if v is not None], default=None)
            vals = [d["name"], d["host"], "%.2f %%" % d["availability"] if d["availability"] is not None else "-",
                    _rep_dur(d["down"]) if d["down"] else "-", str(d["drops"] or "-"), _rep_dur(d["nosig"]) if d["nosig"] else "-",
                    "%s ms" % d["ping"] if d["ping"] is not None else "-", "%d C" % round(hot) if hot is not None else "-"]
            x = L
            for k, (name, w, right) in enumerate(cols):
                c = colr(d["availability"]) if k == 2 else ink
                pdf.text(x + 2, pdf.y, pdf.fit(vals[k], 8, w - 4, k == 2), 8, k == 2, c, right=(x + w - 2) if right else None)
                x += w
            strip = d.get("strip") or ""
            pdf.box(strip_x, pdf.y - 1, strip_w, 8, (0.95, 0.96, 0.97))
            i, n = 0, max(1, len(strip))
            while i < len(strip):                    # one box per run of the same state
                j = i
                while j < len(strip) and strip[j] == strip[i]:
                    j += 1
                if strip[i] in _PDF_COL:
                    pdf.box(strip_x + strip_w * i / n, pdf.y - 1, strip_w * (j - i) / n, 8, _PDF_COL[strip[i]])
                i = j
            pdf.y -= 4
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 10
        pdf.need(30)
        x = L
        for key, label in (("u", "online"), ("w", "unstable"), ("d", "offline"), ("n", "no signal / audio / program"),
                           ("s", "switched off / starting"), ("r", "maintenance"), ("p", "paused")):
            pdf.box(x, pdf.y - 1, 7, 7, _PDF_COL[key])
            pdf.text(x + 10, pdf.y, label, 7, color=muted)
            x += 14 + pdf.width(label, 7)
        pdf.y -= 12
        pdf.text(L, pdf.y, "Available = time online / time it should have been on (switched off, paused, starting and maintenance "
                           "times don't count). Blank = Show Monitor wasn't running.", 7, color=muted)
        pdf.y -= 10
    else:
        pdf.text(L, pdf.y, "No devices recorded in this time.", 9, color=muted)
        pdf.y -= 14

    # incidents
    heading("Incidents")
    icols = [("Started", 74), ("Device", 112), ("What happened", 0), ("Back", 74), ("Lasted", 58)]
    what_w = R - L - sum(c[1] for c in icols)
    if inc:
        def inc_head():
            x = L
            for name, w in icols:
                pdf.text(x + 2, pdf.y, name.upper(), 6.5, True, muted, right=(x + (w or what_w) - 2) if name == "Lasted" else None)
                x += w or what_w
            pdf.y -= 5
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
        inc_head()
        for i in inc:
            what = pdf.wrap("%s: %s" % (i["kind"].upper(), i["detail"] or ""), 8, what_w - 6)
            if pdf.need(12 * len(what) + 8):
                inc_head()
            x = L
            pdf.text(x + 2, pdf.y, when(i["start"]), 8)
            x += icols[0][1]
            pdf.text(x + 2, pdf.y, pdf.fit(i["name"], 8, icols[1][1] - 4), 8)
            x += icols[1][1]
            for k, ln in enumerate(what):
                pdf.text(x + 2, pdf.y - 11 * k, ln, 8)
            x += what_w
            pdf.text(x + 2, pdf.y, when(i["end"]) if i["end"] else "not back by the end", 8, not i["end"], ink if i["end"] else bad)
            x += icols[3][1]
            pdf.text(0, pdf.y, _rep_dur((i["end"] or t1) - i["start"]), 8, right=x + icols[4][1] - 2)
            pdf.y -= 11 * len(what) - 7
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
    else:
        pdf.text(L, pdf.y, "No device went offline and no signal was lost." if data["samples"] else "-", 9, data["samples"] > 0,
                 good if data["samples"] else muted)
        pdf.y -= 14

    def two_col(title, rows):
        heading(title)
        for ts, who, what in rows:
            body = pdf.wrap((who + ": " if who else "") + (what or ""), 8, R - L - 86)
            pdf.need(11 * len(body) + 6)
            pdf.text(L + 2, pdf.y, when(ts), 8, color=muted)
            for k, ln in enumerate(body):
                pdf.text(L + 84, pdf.y - 11 * k, ln, 8)
            pdf.y -= 11 * len(body) - 7
            pdf.line(L, pdf.y, R, pdf.y)
            pdf.y -= 11
    if data["maint"]:
        two_col("Maintenance / rehearsal", [(e["ts"], "", e.get("detail") or "") for e in data["maint"]])
    if data["notes"]:
        two_col("Warnings", [(e["ts"], e.get("name") or "", e.get("detail") or "") for e in data["notes"]])
    return pdf.build("%s - show report" % data["show"],
                     "Made by Show Monitor v%s - checked every few seconds, recorded every minute - printed %s" % (
                         APP_VERSION, datetime.now().strftime("%d %b %Y %H:%M")))


# --------------------------------------------------------------------------- #
#  Network scan (ping sweep) - find what's alive so it can be added in one go
# --------------------------------------------------------------------------- #

_MAC_RE = re.compile(r"\b([0-9a-fA-F]{1,2}[:-]){5}[0-9a-fA-F]{1,2}\b")
_IP_RE = re.compile(r"\b(\d{1,3}(?:\.\d{1,3}){3})\b")


def parse_scan_target(text):
    """'192.168.1.0/24', '192.168.1.10-192.168.1.50', '192.168.1.10-50' or one IP."""
    text = str(text or "").strip().replace(" ", "")
    if not text:
        raise ValidationError("Enter a range to scan, e.g. 192.168.1.0/24")
    try:
        if "/" in text:
            net = ipaddress.ip_network(text, strict=False)
            if net.version != 4:
                raise ValidationError("Only IPv4 ranges can be scanned.")
            if net.num_addresses > MAX_SCAN_HOSTS + 2:
                raise ValidationError("That range is too big (max %d addresses). Try a /24, e.g. %s/24."
                                      % (MAX_SCAN_HOSTS, str(net.network_address)))
            hosts = list(net.hosts()) if net.num_addresses > 2 else list(net)
        elif "-" in text:
            first, last = text.split("-", 1)
            start = ipaddress.IPv4Address(first)
            if "." not in last:
                last = first.rsplit(".", 1)[0] + "." + last
            end = ipaddress.IPv4Address(last)
            if end < start:
                start, end = end, start
            count = int(end) - int(start) + 1
            if count > MAX_SCAN_HOSTS:
                raise ValidationError("That range is too big (max %d addresses)." % MAX_SCAN_HOSTS)
            hosts = [ipaddress.IPv4Address(int(start) + i) for i in range(count)]
        else:
            hosts = [ipaddress.IPv4Address(text)]
    except ValueError:
        raise ValidationError("Not a valid range. Examples: 192.168.1.0/24 or 192.168.1.10-50")
    return [str(h) for h in hosts]


def read_arp_table():
    """IP -> MAC from the OS neighbour table (filled in by the ping sweep)."""
    cmds = [["arp", "-a"]] if (IS_WINDOWS or IS_MAC) else [["ip", "neigh"], ["arp", "-an"]]
    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
    table = {}
    for cmd in cmds:
        try:
            out = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                                 errors="replace", timeout=5, **kwargs).stdout or ""
        except (OSError, subprocess.TimeoutExpired):
            continue
        for line in out.splitlines():
            ip_m, mac_m = _IP_RE.search(line), _MAC_RE.search(line)
            if not (ip_m and mac_m):
                continue
            mac = ":".join(part.zfill(2) for part in re.split("[:-]", mac_m.group(0))).upper()
            if mac in ("FF:FF:FF:FF:FF:FF", "00:00:00:00:00:00"):
                continue
            table[ip_m.group(1)] = mac
        if table:
            break
    return table


# ---------- laptop network detection ----------

_SKIP_ADAPTER_RE = re.compile(r"(vEthernet|Loopback|VMware|VirtualBox|Hyper-V|WSL|Bluetooth|Teredo|isatap|docker|br-|veth|utun|awdl|llw|tailscale|ZeroTier)", re.I)
_net_cache = {"at": 0, "nets": []}


def _prefix_from_mask(mask):
    try:
        return sum(bin(int(p)).count("1") for p in mask.split("."))
    except ValueError:
        return 24


def _run_text(cmd, timeout=8):
    kwargs = {"creationflags": 0x08000000} if IS_WINDOWS else {}
    try:
        return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                              errors="replace", timeout=timeout, **kwargs).stdout or ""
    except (OSError, subprocess.TimeoutExpired):
        return ""


def _windows_networks():
    nets = []
    ps = ("Get-NetIPAddress -AddressFamily IPv4 | "
          "Select-Object IPAddress,PrefixLength,InterfaceAlias | ConvertTo-Json -Compress")
    out = _run_text(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps], timeout=10).strip()
    if out:
        try:
            data = json.loads(out)
            for row in (data if isinstance(data, list) else [data]):
                nets.append((row.get("InterfaceAlias") or "", row.get("IPAddress"), int(row.get("PrefixLength") or 24)))
        except (ValueError, TypeError, AttributeError):
            nets = []
    if nets:
        return nets
    # Fallback: ipconfig (works in any Windows language: an IPv4 line, then a 255.x mask line)
    name, ip = "", None
    for line in _run_text(["ipconfig"]).splitlines():
        if line and not line[0].isspace() and line.rstrip().endswith(":"):
            name, ip = line.strip().rstrip(":"), None
            continue
        found = _IP_RE.findall(line)
        if not found:
            continue
        if "IPv4" in line or "IP Address" in line:
            ip = found[-1]
        elif ip and found[-1].startswith("255."):
            nets.append((name, ip, _prefix_from_mask(found[-1])))
            ip = None
    return nets


def _posix_networks():
    nets = []
    out = _run_text(["ip", "-o", "-4", "addr", "show"])
    for line in out.splitlines():
        m = re.search(r"^\d+:\s+(\S+)\s+inet\s+(\d+\.\d+\.\d+\.\d+)/(\d+)", line)
        if m:
            nets.append((m.group(1), m.group(2), int(m.group(3))))
    if nets:
        return nets
    name = ""
    for line in _run_text(["ifconfig"]).splitlines():
        if line and not line[0].isspace():
            name = line.split(":")[0].split()[0]
        m = re.search(r"inet (?:addr:)?(\d+\.\d+\.\d+\.\d+).*?(?:netmask|Mask:)\s*(0x[0-9a-fA-F]+|\d+\.\d+\.\d+\.\d+)", line)
        if m:
            mask = m.group(2)
            prefix = bin(int(mask, 16)).count("1") if mask.startswith("0x") else _prefix_from_mask(mask)
            nets.append((name, m.group(1), prefix))
    if nets:
        return nets
    try:  # last resort on Linux: ask the kernel directly
        import fcntl
        import struct as _st
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        for _, ifname in socket.if_nameindex():
            try:
                req = _st.pack("256s", ifname[:15].encode())
                ip = socket.inet_ntoa(fcntl.ioctl(s.fileno(), 0x8915, req)[20:24])     # SIOCGIFADDR
                mask = socket.inet_ntoa(fcntl.ioctl(s.fileno(), 0x891b, req)[20:24])   # SIOCGIFNETMASK
                nets.append((ifname, ip, _prefix_from_mask(mask)))
            except OSError:
                continue
        s.close()
    except (ImportError, OSError, AttributeError):
        pass
    return nets


def cached_networks():
    """For the 1-second dashboard poll: never blocks. Refreshes in the background when stale."""
    if time.time() - _net_cache["at"] > 30 and not _net_cache.get("refreshing"):
        _net_cache["refreshing"] = True

        def refresh():
            try:
                local_networks(max_age=0)
            finally:
                _net_cache["refreshing"] = False
        threading.Thread(target=refresh, daemon=True).start()
    return [dict(n) for n in _net_cache["nets"]]


def local_networks(max_age=30):
    """Every IPv4 network this computer is on: [{adapter, ip, prefix, cidr, kind, scan, note}]
    'scan' is the range the auto scan pings (or None, with a note saying why)."""
    if time.time() - _net_cache["at"] < max_age and _net_cache["nets"]:
        return [dict(n) for n in _net_cache["nets"]]
    raw = _windows_networks() if IS_WINDOWS else _posix_networks()
    result, seen = [], set()
    for adapter, ip, prefix in raw:
        try:
            addr = ipaddress.IPv4Address(ip)
            net = ipaddress.IPv4Network("%s/%d" % (ip, prefix), strict=False)
        except (ValueError, TypeError):
            continue
        if addr.is_loopback or ip in seen:
            continue
        seen.add(ip)
        item = {"adapter": adapter, "ip": ip, "prefix": prefix, "cidr": str(net), "kind": "lan", "scan": None, "note": ""}
        if addr.is_link_local:
            item["kind"] = "link-local"
            item["note"] = "Link-local (169.254.x.x, usual for Dante without DHCP). Found by listening for announcements."
        elif _SKIP_ADAPTER_RE.search(adapter or ""):
            item["kind"] = "virtual"
            item["note"] = "Virtual adapter, skipped."
        elif net.num_addresses <= MAX_SCAN_HOSTS + 2:
            item["scan"] = str(net)
        else:
            near = ipaddress.IPv4Network("%s/24" % ip, strict=False)
            item["scan"] = str(near)
            item["note"] = "Big network (/%d), so only %s around this laptop is pinged. Scan a wider range by hand if needed." % (prefix, near)
        result.append(item)
    _net_cache.update(at=time.time(), nets=result)
    return [dict(n) for n in result]


def ip_in_networks(ip, nets):
    try:
        addr = ipaddress.IPv4Address(ip)
    except ValueError:
        return False
    for n in nets:
        try:
            if addr in ipaddress.IPv4Network(n["cidr"]):
                return True
        except ValueError:
            continue
    return False


# ---------- mDNS / DNS-SD listening (finds gear that announces itself) ----------

MDNS_GROUP = "224.0.0.251"
MDNS_PORT = 5353
MDNS_SERVICES = {
    "_netaudio-arc._udp": "Dante", "_netaudio-cmc._udp": "Dante", "_netaudio-dbc._udp": "Dante",
    "_netaudio-chan._udp": "Dante", "_http._tcp": "Web UI", "_https._tcp": "Web UI",
    "_workstation._tcp": "Computer", "_smb._tcp": "Computer", "_device-info._tcp": "",
    "_ssh._tcp": "SSH", "_osc._udp": "OSC", "_airplay._tcp": "AirPlay", "_raop._tcp": "AirPlay",
    "_ipp._tcp": "Printer", "_printer._tcp": "Printer", "_ndi._tcp": "NDI", "_rtsp._tcp": "Video stream",
    "_companion-link._tcp": "Apple device", "_rfb._tcp": "Screen sharing", "_afpovertcp._tcp": "File sharing",
    "_sftp-ssh._tcp": "SSH", "_apple-mobdev2._tcp": "iPhone/iPad", "_googlecast._tcp": "Cast device",
}


def _dns_qname(name):
    out = b""
    for label in name.strip(".").split("."):
        raw = label.encode("utf-8")[:63]
        out += bytes([len(raw)]) + raw
    return out + b"\x00"


def build_mdns_query(names, qtype=12):
    """A multicast DNS query (PTR by default) for several names at once."""
    import struct
    header = struct.pack("!6H", 0, 0, len(names), 0, 0, 0)
    return header + b"".join(_dns_qname(n) + struct.pack("!HH", qtype, 1) for n in names)


def _read_dns_name(data, off):
    labels, end, jumps = [], None, 0
    while True:
        if off >= len(data):
            raise ValueError("name runs past packet")
        length = data[off]
        if length == 0:
            off += 1
            break
        if length & 0xC0 == 0xC0:
            if off + 1 >= len(data) or jumps > 20:
                raise ValueError("bad pointer")
            if end is None:
                end = off + 2
            off = ((length & 0x3F) << 8) | data[off + 1]
            jumps += 1
            continue
        off += 1
        labels.append(data[off:off + length].decode("utf-8", "replace"))
        off += length
    return ".".join(labels), (end if end is not None else off)


def parse_mdns_packet(data):
    """Return a list of (type, name, value) for A, PTR and SRV records."""
    import struct
    if len(data) < 12:
        return []
    qd, an, ns, ar = struct.unpack("!4H", data[4:12])
    off, records = 12, []
    try:
        for _ in range(qd):
            _, off = _read_dns_name(data, off)
            off += 4
        for _ in range(an + ns + ar):
            name, off = _read_dns_name(data, off)
            if off + 10 > len(data):
                break
            rtype, _rclass, _ttl, rdlen = struct.unpack("!HHIH", data[off:off + 10])
            off += 10
            rdata = off
            off += rdlen
            if off > len(data):
                break
            if rtype == 1 and rdlen == 4:
                records.append(("A", name, socket.inet_ntoa(data[rdata:rdata + 4])))
            elif rtype == 12:
                records.append(("PTR", name, _read_dns_name(data, rdata)[0]))
            elif rtype == 33 and rdlen >= 7:
                port = struct.unpack("!H", data[rdata + 4:rdata + 6])[0]
                records.append(("SRV", name, (_read_dns_name(data, rdata + 6)[0], port)))
            elif rtype == 16:
                strings, i = [], rdata
                while i < off:
                    ln = data[i]
                    strings.append(data[i + 1:i + 1 + ln].decode("utf-8", "replace"))
                    i += 1 + ln
                records.append(("TXT", name, strings))
    except (ValueError, IndexError, struct.error):
        pass
    return records


def _service_of(instance):
    """'FOH-Rio._netaudio-arc._udp.local' -> ('FOH-Rio', '_netaudio-arc._udp')"""
    parts = instance.split(".")
    for i in range(len(parts) - 2):
        if parts[i].startswith("_") and parts[i + 1] in ("_tcp", "_udp"):
            return ".".join(parts[:i]), parts[i] + "." + parts[i + 1]
    return instance, ""


def mdns_reverse(ips, interface_ips, wait=2.0):
    """Ask 'who is 192.168.1.23?' over mDNS. iPhones, iPads and Macs answer with their name
    (e.g. Boss-iPhone.local); Android phones and Windows PCs usually don't."""
    import select
    out = {}
    ips = [ip for ip in ips if not ip.startswith("127.")][:200]
    if not ips:
        return out
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind(("", 0))
        s.setblocking(False)
    except OSError:
        return out
    try:
        names = [".".join(reversed(ip.split("."))) + ".in-addr.arpa" for ip in ips]
        for i in range(0, len(names), 12):
            packet = build_mdns_query(names[i:i + 12])
            for iface in interface_ips or [None]:
                try:
                    if iface:
                        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(iface))
                    s.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                except OSError:
                    pass
        deadline = time.time() + wait
        while time.time() < deadline:
            try:
                ready, _, _ = select.select([s], [], [], 0.2)
            except (OSError, ValueError):
                break
            if not ready:
                continue
            try:
                data, _addr = s.recvfrom(9000)
            except OSError:
                continue
            for rtype, name, value in parse_mdns_packet(data):
                if rtype == "PTR" and name.lower().endswith(".in-addr.arpa"):
                    parts = name.split(".")[:4]
                    if len(parts) == 4:
                        ip = ".".join(reversed(parts))
                        host = value[:-6] if value.lower().endswith(".local") else value
                        out[ip] = host[:60]
    finally:
        s.close()
    return out


def mdns_discover(interface_ips, duration=4.0, cancelled=lambda: False):
    """Ask the network who's there via mDNS and listen. Works across IP ranges on the same
    physical network/VLAN, because answers are multicast to everyone on the link.
    Returns ({ip: {"names": set, "services": set, "dante": str}}, status_text)."""
    devices, status = {}, "ok"
    own = set(interface_ips)
    socks = []
    listener = None
    try:
        listener = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        if hasattr(socket, "SO_REUSEPORT"):
            try:
                listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
            except OSError:
                pass
        listener.bind(("", MDNS_PORT))
        joined = 0
        for ip in interface_ips or ["0.0.0.0"]:
            try:
                listener.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                                    socket.inet_aton(MDNS_GROUP) + socket.inet_aton(ip))
                joined += 1
            except OSError:
                pass
        if not joined:
            listener.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                                socket.inet_aton(MDNS_GROUP) + socket.inet_aton("0.0.0.0"))
        listener.setblocking(False)
        socks.append(listener)
    except OSError as exc:
        status = "limited (port 5353 busy: %s) - only devices in this laptop's range can answer" % exc
        if listener:
            listener.close()
        listener = None
    try:  # extra socket on a random port: devices answer it directly (same range only)
        oneshot = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        oneshot.bind(("", 0))
        oneshot.setblocking(False)
        socks.append(oneshot)
    except OSError:
        oneshot = None
    if not socks:
        return devices, "unavailable"

    def send(names):
        packet = build_mdns_query(names)
        for ip in interface_ips or [None]:
            for s in (listener, oneshot):
                if s is None:
                    continue
                try:
                    if ip:
                        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 255)
                    s.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                except OSError:
                    pass

    base = ["_services._dns-sd._udp.local"] + [t + ".local" for t in MDNS_SERVICES]
    queried = set(base)
    send(base[:9])
    send(base[9:])
    import select
    started, resent = time.time(), False
    while time.time() - started < duration and not cancelled():
        if not resent and time.time() - started > 1.2:
            # second round: repeat (packets get lost) + any service types we just learned about
            learned = set()
            for info in devices.values():
                learned |= info["types"]
            extra = [t + ".local" for t in learned if t + ".local" not in queried]
            queried |= set(extra)
            send(base[:9])
            send(base[9:] + extra[:20])
            insts = set()
            for info in devices.values():
                insts |= info["instances"]
            if insts:   # ask Macs for their model (MacBook... = laptop)
                packet = build_mdns_query([i + "._device-info._tcp.local" for i in sorted(insts)[:15]], qtype=16)
                for ip in interface_ips or [None]:
                    for sk in (listener, oneshot):
                        if sk is None:
                            continue
                        try:
                            if ip:
                                sk.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                            sk.sendto(packet, (MDNS_GROUP, MDNS_PORT))
                        except OSError:
                            pass
            resent = True
        try:
            ready, _, _ = select.select(socks, [], [], 0.25)
        except (OSError, ValueError):
            break
        for s in ready:
            try:
                data, addr = s.recvfrom(9000)
            except OSError:
                continue
            records = parse_mdns_packet(data)
            if not records:
                continue
            a_records = {}
            for rtype, name, value in records:
                if rtype == "A":
                    a_records.setdefault(name.lower(), set()).add(value)
            src = addr[0]
            targets = {src}
            for ips in a_records.values():
                targets |= ips
            for ip in targets:
                if ip in own or ip.startswith("127."):
                    continue
                info = devices.setdefault(ip, {"names": set(), "instances": set(), "services": set(), "types": set(),
                                               "dante": "", "model": ""})
                for host, ips in a_records.items():
                    if ip in ips:
                        info["names"].add(host[:-6] if host.endswith(".local") else host)
                for rtype, name, value in records:
                    if rtype == "TXT" and "_device-info._tcp" in name.lower():
                        for kv in value:
                            if kv.lower().startswith("model="):
                                info["model"] = kv[6:][:60]
                    if rtype == "PTR":
                        if name.lower() == "_services._dns-sd._udp.local":
                            info["types"].add(value.lower().replace(".local", ""))
                            continue
                        inst, stype = _service_of(value)
                        stype = stype.lower()
                        if stype:
                            info["types"].add(stype)
                            label = MDNS_SERVICES.get(stype)
                            if label:
                                info["services"].add(label)
                            if stype == "_netaudio-arc._udp" and inst:
                                info["dante"] = inst
                            elif inst and label is not None:
                                info["instances"].add(inst)
                    elif rtype == "SRV":
                        inst, stype = _service_of(name)
                        stype = stype.lower()
                        if stype in MDNS_SERVICES and MDNS_SERVICES[stype]:
                            info["services"].add(MDNS_SERVICES[stype])
                        if stype == "_netaudio-arc._udp" and inst:
                            info["dante"] = inst
                        elif inst and stype in MDNS_SERVICES:
                            info["instances"].add(inst)
    for s in socks:
        try:
            s.close()
        except OSError:
            pass
    return devices, status


# --------------------------------------------------------------------------- #
#  Device identification - what kind of thing is at this IP? (auto, evidence-based)
# --------------------------------------------------------------------------- #

ID_PORTS = (22, 80, 135, 139, 443, 445, 548, 554, 3389, 5900, 8000, 8080, 8088, 9990, 9993, 53000, 3040)
WEB_PORTS = (80, 8080, 8088, 8000, 443)
# (label, kind, regex) matched against a web page's <title>, Server header and first part of the page.
WEB_SIGNS = [
    ("vMix", "software", r"<vmix>|vMix"),
    ("Bitfocus Companion", "software", r"(?i)bitfocus|<title>[^<]*companion"),
    ("Resolume", "media", r"(?i)resolume"),
    ("PIXERA", "media", r"(?i)pixera"),
    ("WATCHOUT", "media", r"(?i)watchout|dataton"),
    ("disguise", "media", r"(?i)\bdisguise\b"),
    ("Hippotizer", "media", r"(?i)hippotizer|green hippo"),
    ("Millumin", "media", r"(?i)millumin"),
    ("Hirender", "media", r"(?i)hirender"),
    ("Supermicro BMC", "bmc", r"(?i)supermicro"),
    ("Dell iDRAC", "bmc", r"iDRAC"),
    ("HPE iLO", "bmc", r"\biLO\b|Integrated Lights.Out"),
    ("IPMI / BMC", "bmc", r"\bIPMI\b|\bBMC\b"),
    ("NovaStar", "led", r"(?i)novastar"),
    ("PTZOptics", "camera", r"(?i)ptzoptics"),
    ("Panasonic PTZ", "camera", r"AW-(?:UE|HE|UN|UR)\d"),
    ("Sony camera", "camera", r"\b(?:SRG|BRC|FR7)-"),
    ("BirdDog", "camera", r"(?i)birddog"),
    ("Lumens", "camera", r"(?i)\blumens\b"),
    ("AVer", "camera", r"\bAVer\b"),
    ("Marshall", "camera", r"(?i)marshall"),
    ("Axis camera", "camera", r"\bAXIS\b"),
    ("Hikvision", "camera", r"(?i)hikvision"),
    ("Dahua", "camera", r"(?i)dahua"),
    ("IP camera", "camera", r"(?i)\bptz\b|ip ?camera|network camera"),
    ("Blackmagic", "video", r"(?i)blackmagic"),
    ("Q-SYS", "audio", r"Q-SYS"),
    ("Yamaha", "audio", r"YAMAHA"),
    ("NETGEAR", "network", r"NETGEAR"),
    ("Cisco", "network", r"\bCisco\b"),
    ("UniFi", "network", r"UniFi|Ubiquiti"),
    ("Windows web server", "windows", r"Microsoft-IIS|Microsoft-HTTPAPI"),
]
MEDIA_NAME_RE = re.compile(r"(pixera|watch ?out|resolume|disguise|(?<![a-z0-9])d3(?![a-z0-9])|hippo|hirender|millumin|qlab|"
                           r"media.?server|playback|(?<![a-z])vj(?![a-z]))", re.I)
SERVER_NAME_RE = re.compile(r"(super ?server|(?<![a-z])srv(?![a-z])|server)", re.I)
LAPTOP_NAME_RE = re.compile(r"(laptop|macbook|notebook)", re.I)
PHONE_NAME_RE = re.compile(r"(iphone|ipad|android|galaxy|pixel|oneplus|redmi|xiaomi|huawei|honor|oppo|vivo|realme|"
                           r"poco|nokia|motorola|(?<![a-z])moto|(?<![a-z])sm-[a-z]\d)", re.I)
VENDOR_HINTS = [
    (r"(?i)super ?micro", "server_hw"), (r"(?i)\bapple\b", "apple"), (r"(?i)audinate", "dante"),
    (r"(?i)dell|hewlett|hp inc|lenovo|asustek|micro-star|giga-?byte|intel corporate|liteon|azurewave|quanta|compal|wistron|pegatron", "pc_nic"),
    (r"(?i)yamaha|shure|sennheiser|allen ?& ?heath|music tribe|behringer|midas|digico|focusrite", "audio"),
    (r"(?i)epson|panasonic|barco|christie|\bnec\b|sony|optoma|benq|vivitek", "av"),
    (r"(?i)blackmagic", "video"), (r"(?i)novastar", "led"),
    (r"(?i)cisco|netgear|ubiquiti|tp-link|aruba|juniper|mikrotik|d-link|zyxel|luminex", "network"),
]
# Used only when no IEEE oui.csv is next to the program: a few prefixes that matter here.
BUILTIN_OUI = {"002590": "Super Micro Computer, Inc.", "0CC47A": "Super Micro Computer, Inc.",
               "AC1F6B": "Super Micro Computer, Inc.", "003048": "Super Micro Computer, Inc.",
               "001DC1": "Audinate Pty Ltd"}
_oui = {"loaded": False, "map": {}, "source": "built-in (small)"}


def oui_vendor(mac):
    """MAC -> manufacturer. Put the IEEE list (oui.csv or oui.txt) next to the program for full coverage."""
    if not mac:
        return ""
    if not _oui["loaded"]:
        _oui["loaded"] = True
        for fname in ("oui.csv", "oui.txt"):
            path = os.path.join(BASE_DIR, fname)
            if not os.path.exists(path):
                continue
            try:
                with open(path, encoding="utf-8", errors="replace") as fh:
                    if fname.endswith(".csv"):
                        for row in csv.reader(fh):
                            if len(row) >= 3 and re.fullmatch(r"[0-9A-Fa-f]{6}", row[1].strip()):
                                _oui["map"][row[1].strip().upper()] = row[2].strip()
                    else:
                        for line in fh:
                            m = re.match(r"^([0-9A-F]{2})-([0-9A-F]{2})-([0-9A-F]{2})\s+\(hex\)\s+(.+)$", line.strip(), re.I)
                            if m:
                                _oui["map"][(m.group(1) + m.group(2) + m.group(3)).upper()] = m.group(4).strip()
                if _oui["map"]:
                    _oui["source"] = fname
                    break
            except OSError:
                pass
    key = re.sub(r"[^0-9A-Fa-f]", "", mac)[:6].upper()
    return _oui["map"].get(key) or BUILTIN_OUI.get(key, "")


def mac_is_random(mac):
    """Locally administered (randomised) MAC - phones and laptops on Wi-Fi do this for privacy."""
    digits = re.sub(r"[^0-9A-Fa-f]", "", mac or "")
    return len(digits) == 12 and bool(int(digits[1], 16) & 0x2)


def _nb_name_query():
    import struct
    encoded = b"".join(bytes([0x41 + (c >> 4), 0x41 + (c & 0x0F)]) for c in b"*" + b"\x00" * 15)
    return struct.pack("!6H", 0x5eed, 0, 1, 0, 0, 0) + b"\x20" + encoded + b"\x00" + struct.pack("!HH", 0x21, 1)


def parse_nbstat(data):
    """NetBIOS node-status reply -> {'name', 'group', 'mac', 'file_server'} (what 'nbtstat -A' shows)."""
    import struct
    try:
        if len(data) < 57:
            return None
        off = 12
        if data[off] & 0xC0 == 0xC0:
            off += 2
        else:
            while data[off] != 0:
                off += data[off] + 1
            off += 1
        rtype, _cls, _ttl, _len = struct.unpack("!HHIH", data[off:off + 10])
        off += 10
        if rtype != 0x21:
            return None
        count = data[off]
        off += 1
        name, group, file_server = "", "", False
        for _ in range(count):
            entry = data[off:off + 18]
            off += 18
            if len(entry) < 18:
                break
            label = entry[:15].decode("latin-1", "replace").strip()
            suffix, flags = entry[15], struct.unpack("!H", entry[16:18])[0]
            is_group = bool(flags & 0x8000)
            if suffix == 0x00 and not is_group and not name:
                name = label
            elif suffix == 0x00 and is_group and not group:
                group = label
            elif suffix == 0x20:
                file_server = True
        mac = ""
        if off + 6 <= len(data) and any(data[off:off + 6]):
            mac = ":".join("%02X" % b for b in data[off:off + 6])
        return {"name": name, "group": group, "mac": mac, "file_server": file_server} if name else None
    except (IndexError, struct.error):
        return None


def _udp_sweep(ips, port, packet, wait, parse, extra_send=None):
    """Send one UDP packet to each IP and collect parsed replies by source IP."""
    import select
    out = {}
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.bind(("", 0))
        s.setblocking(False)
    except OSError:
        return out
    try:
        if extra_send:
            extra_send(s)
        for ip in ips:
            try:
                s.sendto(packet, (ip, port))
            except OSError:
                pass
        deadline = time.time() + wait
        while time.time() < deadline:
            try:
                ready, _, _ = select.select([s], [], [], 0.2)
            except (OSError, ValueError):
                break
            if not ready:
                continue
            try:
                data, addr = s.recvfrom(9000)
            except OSError:
                continue
            parsed = parse(data)
            if parsed:
                if isinstance(parsed, dict) and addr[0] in out and isinstance(out[addr[0]], dict):
                    merged = out[addr[0]]
                    for k, v in parsed.items():
                        if v and not merged.get(k):
                            merged[k] = v
                else:
                    out[addr[0]] = parsed
    finally:
        s.close()
    return out


def netbios_sweep(ips, wait=1.5):
    return _udp_sweep(ips, 137, _nb_name_query(), wait, parse_nbstat)


RMCP_PING = bytes([0x06, 0x00, 0xFF, 0x06, 0x00, 0x00, 0x11, 0xBE, 0x80, 0x00, 0x00, 0x00])


def rmcp_sweep(ips, wait=1.2):
    """IPMI/ASF presence ping (UDP 623): server management controllers (BMC) answer with a pong."""
    def parse(data):
        return {"bmc": True} if len(data) >= 9 and data[0] == 0x06 and data[3] == 0x06 and data[8] == 0x40 else None
    return _udp_sweep(ips, 623, RMCP_PING, wait, parse)


def ssdp_sweep(iface_ips, ips, wait=2.5):
    """UPnP discovery: Windows PCs (network discovery on), TVs, NAS, some AV gear answer with a SERVER line."""
    msg = ("M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\n"
           "MX: 2\r\nST: ssdp:all\r\n\r\n").encode()

    def multicast(s):
        try:
            s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
        except OSError:
            pass
        for ip in iface_ips or [None]:
            try:
                if ip:
                    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(ip))
                s.sendto(msg, ("239.255.255.250", 1900))
            except OSError:
                pass

    def parse(data):
        text = data.decode("utf-8", "replace")
        if not text.upper().startswith(("HTTP/1.1 200", "NOTIFY")):
            return None
        headers = {}
        for line in text.split("\r\n")[1:]:
            if ":" in line:
                k, v = line.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        return {"server": headers.get("server", "")[:120], "location": headers.get("location", "")[:300]}
    return _udp_sweep(list(ips)[:256], 1900, msg, wait, parse, extra_send=multicast)


def ssdp_describe(location, timeout=2.0):
    import html as _html
    if not location.lower().startswith("http://"):
        return {}
    try:
        body = _HTTP_OPENER.open(location, timeout=timeout).read(65536).decode("utf-8", "replace")
    except Exception:
        return {}

    def tag(t):
        m = re.search(r"<%s>\s*([^<]{1,120}?)\s*</%s>" % (t, t), body, re.I)
        return _html.unescape(m.group(1)) if m else ""
    return {"friendly": tag("friendlyName"), "maker": tag("manufacturer"), "model": tag("modelName")}


def web_fingerprint(ip, port, timeout=2.0):
    """Look at a device's web page: title, Server header and known product names."""
    import html as _html
    scheme = "https" if port == 443 else "http"
    path = "/api" if port == 8088 else "/"          # vMix serves its API at /api on 8088
    url = "%s://%s:%d%s" % (scheme, ip, port, path)
    try:
        resp = _HTTP_OPENER.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor"}), timeout=timeout)
        code, headers, body = resp.getcode(), resp.headers, resp.read(65536)
    except urllib.error.HTTPError as exc:
        code, headers = exc.code, exc.headers
        try:
            body = exc.read(16384)
        except Exception:
            body = b""
    except Exception:
        return None
    text = body.decode("utf-8", "replace")
    m = re.search(r"<title[^>]*>(.*?)</title>", text, re.I | re.S)
    title = _html.unescape(re.sub(r"\s+", " ", m.group(1)).strip())[:100] if m else ""
    server = (headers.get("Server") if headers else "") or ""
    hay = " ".join([title, server, text[:6000]])
    signs = [(label, kind) for label, kind, rx in WEB_SIGNS if re.search(rx, hay)]
    return {"port": port, "title": title, "server": server[:80], "code": code, "signs": signs}


def grab_banner(ip, port, timeout=1.0):
    try:
        sock = socket.create_connection((ip, port), timeout=timeout)
    except OSError:
        return ""
    data = b""
    try:
        sock.settimeout(0.3)
        deadline = time.time() + timeout
        while time.time() < deadline and len(data) < 2048:
            try:
                chunk = sock.recv(1024)
            except socket.timeout:
                if data:
                    break
                continue
            if not chunk:
                break
            data += chunk
    except OSError:
        pass
    finally:
        try:
            sock.close()
        except OSError:
            pass
    return data.decode("utf-8", "replace")


def classify_device(item, ports, nb, ssdp, webs, banners, bmc_ping):
    """Turn the collected evidence into a type label. Writes kind/os/software/evidence/confidence."""
    ev, sw, tags = [], [], set()

    def note(text):
        if text and text not in ev:
            ev.append(text)

    if nb:
        tags.add("computer")
        item["netbios"] = nb["name"]
        note("Computer name %s%s" % (nb["name"], " · workgroup " + nb["group"] if nb.get("group") else ""))
        if nb.get("mac") and not item.get("mac"):
            item["mac"] = nb["mac"]
    if 445 in ports:
        tags.add("computer"); note("File sharing (SMB) open")
    if 135 in ports:
        tags.add("windows"); note("Windows RPC open")
    if 3389 in ports:
        tags |= {"windows", "computer"}; note("Remote Desktop open")
    if 548 in ports:
        tags |= {"mac", "computer"}; note("Mac file sharing open")
    if 5900 in ports:
        tags.add("computer"); note("Screen sharing (VNC) open")
    ssh = (banners.get(22) or "").strip()
    if ssh.startswith("SSH-"):
        line = ssh.splitlines()[0][:60]
        note("SSH: " + line)
        if "Windows" in line:
            tags |= {"windows", "computer"}
        elif re.search(r"(?i)ubuntu|debian|raspbian|centos|fedora|red ?hat", line):
            tags.add("linux")
        else:
            tags.add("ssh")
    if re.search(r"(?i)protocol preamble|videohub", banners.get(9990) or ""):
        tags.add("video"); sw.append("Blackmagic Videohub"); note("Videohub protocol on port 9990")
    if re.search(r"(?i)connection info|hyperdeck", banners.get(9993) or ""):
        tags.add("video"); sw.append("Blackmagic HyperDeck"); note("HyperDeck protocol on port 9993")
    if 554 in ports:
        tags.add("rtsp"); note("RTSP video stream (554) open")
    if 53000 in ports:
        tags.add("media_maybe"); sw.append("QLab?"); note("Port 53000 open (QLab uses it)")
    if 3040 in ports:
        tags.add("media_maybe"); sw.append("WATCHOUT?"); note("Port 3040 open (WATCHOUT displays use it)")
    for w in webs:
        note("Web page on port %d: %s" % (w["port"], w["title"] or w["server"] or "HTTP %d" % w["code"]))
        for label, kind in w["signs"]:
            if kind == "media":
                tags |= {"media", "computer"}
            elif kind == "software":
                tags.add("computer")
            elif kind == "windows":
                tags.add("windows")
                continue
            else:
                tags.add(kind)
            if label not in sw:
                sw.append(label)
    if bmc_ping:
        tags.add("bmc"); note("Answers IPMI (server management)")
    if ssdp:
        srv = ssdp.get("server") or ""
        if srv:
            note("UPnP: " + srv[:70])
            if "Windows" in srv:
                tags |= {"windows", "computer"}
        desc = ssdp.get("desc") or {}
        made = " ".join(x for x in (desc.get("maker"), desc.get("model")) if x)
        if made:
            note("UPnP device: " + made)
            for rx, tag in VENDOR_HINTS:
                if re.search(rx, made):
                    tags.add(tag)
        if desc.get("friendly") and not item.get("name"):
            item["upnp_name"] = desc["friendly"]
    model = item.get("model") or ""
    if model:
        note("Model: " + model)
        if re.match(r"(?i)macbook", model):
            tags |= {"laptop", "mac", "computer"}
        elif re.match(r"(?i)(imac|macmini|macpro|mac\d)", model):
            tags |= {"mac", "computer"}
        elif re.match(r"(?i)(iphone|ipad|ipod|appletv|audioaccessory)", model):
            tags.add("apple_mobile")
    services = item.get("services") or []
    if "Computer" in services or "Screen sharing" in services or "File sharing" in services:
        tags.add("computer")
    if "Apple device" in services:
        tags.add("apple")
    if "NDI" in services:
        tags.add("media_maybe"); note("Sends NDI video")
    if "Dante" in services:
        tags.add("dante")
    if "Projector (PJLink)" in services:
        tags.add("projector")
    if "Printer" in services:
        tags.add("printer")
    vendor = oui_vendor(item.get("mac") or "")
    if vendor:
        item["vendor"] = vendor
        note("Network card made by " + vendor)
        for rx, tag in VENDOR_HINTS:
            if re.search(rx, vendor):
                tags.add(tag)
    elif mac_is_random(item.get("mac")):
        tags.add("random_mac"); note("Randomised MAC (Wi-Fi privacy, usually a laptop or phone)")
    ttl = item.get("ttl")
    if ttl:
        if 64 < ttl <= 128:
            tags.add("ttl128"); note("Ping TTL %d (typical of Windows)" % ttl)
        elif ttl <= 64:
            tags.add("ttl64")
        else:
            tags.add("ttl255")
    viewer = VIEWERS.get(item["ip"])
    if viewer:
        what, ua_os = describe_user_agent(viewer.get("ua"))
        if what:
            note("Opened the dashboard: " + what)
            if ua_os in ("iOS", "Android"):
                tags.add("phone_ua")
                item["phone_model"] = what
            if ua_os == "Windows":
                tags |= {"windows", "computer"}
            if ua_os == "macOS":
                tags |= {"mac", "computer"}
            item["ua_os"] = ua_os
    if item.get("mdns_name"):
        note("Answers to its name over Bonjour: %s.local" % item["mdns_name"])
        tags.add("mdns_name")
    if "iPhone/iPad" in services:
        tags.add("apple_mobile")
    if "Cast device" in services:
        tags.add("cast")
    names = " ".join(x for x in (item.get("name"), item.get("hostname"), item.get("netbios"), item.get("upnp_name"),
                                 item.get("mdns_name")) if x)
    pm = PHONE_NAME_RE.search(names)
    if pm:
        tags.add("phone_name"); note("Name says phone/tablet (\"%s\")" % pm.group(1))
    if re.search(r"(?i)(^|\s)LAPTOP-", names):
        tags.add("laptop"); note("Windows default laptop name (LAPTOP-…)")
    elif LAPTOP_NAME_RE.search(names):
        tags.add("laptop_name"); note("Name says laptop")
    if re.search(r"(?i)(^|\s)DESKTOP-", names):
        tags.add("desktop_name"); note("Windows default PC name (DESKTOP-…)")
    m = MEDIA_NAME_RE.search(names)
    if m:
        tags.add("media_name"); note("Name contains \"%s\"" % m.group(1))
    if SERVER_NAME_RE.search(names):
        tags.add("server_name")

    computer = bool(tags & {"computer", "windows", "mac"})
    phone_os = ""
    if "apple_mobile" in tags or re.search(r"(?i)iphone|ipad", names) or item.get("ua_os") == "iOS":
        phone_os = "iOS"
    elif re.search(r"(?i)android|galaxy|pixel|oneplus|redmi|xiaomi|huawei|honor|oppo|vivo|realme|poco|(?<![a-z])sm-[a-z]\d", names) \
            or item.get("ua_os") == "Android":
        phone_os = "Android"
    quiet = not ports and not nb and not webs and not (ssdp or {}).get("server")
    kind, conf = "", ""
    if "bmc" in tags:
        kind, conf = "Server management (BMC)", "high"
    elif "media" in tags:
        kind, conf = "Media server", "high"
    elif ("apple_mobile" in tags or "phone_ua" in tags or ("phone_name" in tags and not computer)):
        kind = "Phone / tablet"
        conf = "high" if ("apple_mobile" in tags or "phone_ua" in tags) else "medium"
        if item.get("phone_model"):
            item["model"] = item.get("model") or item["phone_model"]
    elif "random_mac" in tags and "ttl64" in tags and quiet and not computer:
        if "mdns_name" in tags or "apple" in tags:
            kind, conf, phone_os = "Phone / tablet", "medium", "iOS"
            note("Private Wi-Fi address + answers Bonjour, like an iPhone/iPad")
        else:
            kind, conf, phone_os = "Phone / tablet", "low", "Android"
            note("Private Wi-Fi address, no open ports, no Bonjour: usually an Android phone")
    elif "media_name" in tags and (computer or "linux" in tags):
        kind, conf = "Media server", "medium"
    elif "media_maybe" in tags and computer:
        kind, conf = "Media server", "low"
    elif "laptop" in tags and (computer or "pc_nic" in tags or "random_mac" in tags):
        kind, conf = "Laptop", "high" if ("mac" in tags or nb) else "medium"
    elif "laptop" in tags or ("laptop_name" in tags and computer):
        kind, conf = "Laptop", "medium"
    elif "server_hw" in tags:
        kind, conf = "Server", "medium"
    elif "server_name" in tags and computer:
        kind, conf = "Server", "low"
    elif computer:
        kind = "Computer"
        conf = "high" if (nb or "windows" in tags or "mac" in tags) else "medium"
    elif "media_name" in tags:
        kind, conf = "Media server", "low"
    elif "camera" in tags or ("rtsp" in tags and not computer):
        kind, conf = "Camera", "high" if "camera" in tags else "medium"
    elif "projector" in tags:
        kind, conf = "Projector / display", "high"
    elif "dante" in tags:
        kind, conf = "Dante device", "high"
    elif "video" in tags:
        kind, conf = "Video device", "high"
    elif "led" in tags:
        kind, conf = "LED processor", "medium"
    elif "audio" in tags:
        kind, conf = "Audio device", "medium"
    elif "av" in tags:
        kind, conf = "AV device", "low"
    elif "network" in tags:
        kind, conf = "Network device", "medium"
    elif "printer" in tags:
        kind, conf = "Printer", "high"
    elif "cast" in tags:
        kind, conf = "TV / cast device", "medium"
    elif "random_mac" in tags:
        kind, conf = "Phone or laptop (Wi-Fi)", "low"
    elif "apple" in tags:
        kind, conf = "Apple device", "medium"
    elif tags & {"linux", "ssh"}:
        kind, conf = "Linux / embedded device", "low"
    os_name = "Windows" if "windows" in tags else "macOS" if "mac" in tags else "Linux" if "linux" in tags else ""
    if kind == "Phone / tablet":
        os_name = phone_os or os_name
    if kind in ("Computer", "Laptop", "Server", "Media server") and not os_name and nb:
        os_name = "Windows"
    # put the evidence that decided the type first
    keys = {"Media server": ("Name contains", "Web page", "Port 53000", "Port 3040", "NDI"),
            "Phone / tablet": ("dashboard", "phone", "Model", "Bonjour", "Private Wi-Fi"),
            "Laptop": ("laptop", "Model"), "Server": ("Network card made by", "Name"),
            "Server management (BMC)": ("IPMI", "Web page"), "Computer": ("Computer name", "Remote Desktop", "UPnP", "Mac")}.get(kind, ())
    ev.sort(key=lambda e: 0 if any(k.lower() in e.lower() for k in keys) else 1)
    item.update({"kind": kind, "os": os_name, "software": sw, "evidence": ev[:8], "confidence": conf})
    return item


def identify_devices(items, nets, pool, cancelled=lambda: False, cache=None):
    """Probe every reachable found device and label it. Re-uses recent results from 'cache'."""
    from concurrent.futures import wait
    cache = cache if cache is not None else {}
    now = time.time()
    reach = [it for it in items if (it.get("latency") is not None or ip_in_networks(it["ip"], nets))
             and not it.get("is_self")]
    todo = []
    for it in reach:
        hit = cache.get(it["ip"])
        if hit and now - hit["at"] < 1800 and (not it.get("mac") or hit.get("mac") in ("", it.get("mac"))):
            for k in ("kind", "os", "software", "evidence", "confidence", "netbios", "vendor", "upnp_name", "mdns_name", "model"):
                if k in hit["data"]:
                    it[k] = hit["data"][k]
            if hit["data"].get("mac") and not it.get("mac"):
                it["mac"] = hit["data"]["mac"]
        else:
            todo.append(it)
    ips = [it["ip"] for it in todo][:128]
    results = {"nb": {}, "ssdp": {}, "bmc": {}}
    iface_ips = [n["ip"] for n in nets if n.get("kind") != "virtual"]

    def run_nb():
        results["nb"] = netbios_sweep(ips)

    def run_ssdp():
        results["ssdp"] = ssdp_sweep(iface_ips, ips)

    def run_bmc():
        results["bmc"] = rmcp_sweep(ips)

    def run_rev():
        results["rev"] = mdns_reverse([it["ip"] for it in todo if not it.get("name")], iface_ips)
    results["rev"] = {}
    threads = [threading.Thread(target=f, daemon=True) for f in (run_nb, run_ssdp, run_bmc, run_rev)] if ips else []
    for t in threads:
        t.start()
    open_ports = {ip: set() for ip in ips}

    def probe(ip, port):
        if cancelled():
            return
        if tcp_once(ip, port, 350) is not None:
            open_ports[ip].add(port)
    futures = [pool.submit(probe, ip, port) for ip in ips for port in ID_PORTS]
    wait(futures, timeout=12)
    webs, banners = {ip: [] for ip in ips}, {ip: {} for ip in ips}

    def fp(ip, port):
        res = web_fingerprint(ip, port)
        if res:
            webs[ip].append(res)

    def bn(ip, port):
        banners[ip][port] = grab_banner(ip, port)
    futures = []
    for ip in ips:
        for port in [p for p in WEB_PORTS if p in open_ports[ip]][:3]:
            futures.append(pool.submit(fp, ip, port))
        for port in (22, 9990, 9993):
            if port in open_ports[ip]:
                futures.append(pool.submit(bn, ip, port))
    if futures and not cancelled():
        wait(futures, timeout=8)
    for t in threads:
        t.join(4)
    ssdp = results["ssdp"]
    describe = [(ip, info["location"]) for ip, info in ssdp.items() if info.get("location")][:40]
    desc_futures = {ip: pool.submit(ssdp_describe, loc) for ip, loc in describe}
    if desc_futures:
        wait(list(desc_futures.values()), timeout=4)
    for ip, fut in desc_futures.items():
        if fut.done():
            try:
                ssdp[ip]["desc"] = fut.result()
            except Exception:
                pass
    for it in todo:
        ip = it["ip"]
        if results["rev"].get(ip):
            it["mdns_name"] = results["rev"][ip]
        classify_device(it, open_ports.get(ip, set()), results["nb"].get(ip), ssdp.get(ip),
                        webs.get(ip, []), banners.get(ip, {}), bool(results["bmc"].get(ip)))
        cache[ip] = {"at": now, "mac": it.get("mac", ""),
                     "data": {k: it.get(k) for k in ("kind", "os", "software", "evidence", "confidence",
                                                      "netbios", "vendor", "upnp_name", "mac", "mdns_name", "model")}}
    for it in items:   # devices only heard by announcement (other IP range): classify from what we have
        if "kind" not in it:
            classify_device(it, set(), None, None, [], {}, False)
    return items


# ---------- scanner ----------

class Scanner(object):
    def __init__(self, monitor):
        self.monitor = monitor
        self.lock = threading.Lock()
        self.pool = ThreadPoolExecutor(max_workers=64)  # separate from monitoring
        self.probe_pool = ThreadPoolExecutor(max_workers=128)
        self.job = None
        self.id_cache = {}
        self.new_devices = {}     # ip -> what auto-detect found that isn't in the device list
        threading.Thread(target=self._watch_loop, name="auto-detect", daemon=True).start()

    def _watch_loop(self):
        """Auto-detect: scan + identify every network in the background, so new laptops, media
        servers etc. show up on the dashboard by themselves."""
        time.sleep(8)
        last = 0
        while not self.monitor.stop_flag.is_set():
            settings = self.monitor.settings
            if settings.get("watch_new", True) and time.time() - last >= settings.get("watch_minutes", 5) * 60:
                with self.lock:
                    busy = bool(self.job and self.job["running"])
                if not busy:
                    try:
                        self.start(mode="auto", listen=True, identify=True, background=True)
                        last = time.time()
                    except ValidationError:
                        pass
            time.sleep(5)

    def _update_new_devices(self, job):
        with self.monitor.lock:
            hosts = set(d["host"] for d in self.monitor.devices)
            ignored = set(self.monitor.ignored_ips)
        own = set(n["ip"] for n in job.get("networks") or [])
        t = now_ts()
        with self.lock:
            for f in job["found"]:
                ip = f["ip"]
                if ip in own or ip in hosts or ip in ignored:
                    self.new_devices.pop(ip, None)
                    continue
                entry = self.new_devices.setdefault(ip, {"ip": ip, "first_seen": t})
                entry.update({"last_seen": t, "name": f.get("name") or f.get("hostname") or f.get("netbios") or "",
                              "kind": f.get("kind", ""), "os": f.get("os", ""), "software": f.get("software", []),
                              "reachable": f.get("latency") is not None or ip_in_networks(ip, job.get("networks") or [])})

    def new_devices_list(self):
        with self.monitor.lock:
            hosts = set(d["host"] for d in self.monitor.devices)
            ignored = set(self.monitor.ignored_ips)
        order = ["Media server", "Server", "Laptop", "Computer", "Server management (BMC)", "Projector / display"]
        with self.lock:
            items = [dict(v) for ip, v in self.new_devices.items() if ip not in hosts and ip not in ignored]
        items.sort(key=lambda x: (order.index(x["kind"]) if x["kind"] in order else 99, x["ip"]))
        return items[:100]

    def dismiss(self, ips=None):
        with self.lock:
            ips = list(self.new_devices) if not ips else [str(i) for i in ips]
            for ip in ips:
                self.new_devices.pop(ip, None)
        with self.monitor.lock:
            self.monitor.ignored_ips |= set(ips)
            self.monitor.save()
        return len(ips)

    def start(self, target=None, timeout_ms=500, mode="range", listen=True, identify=True, background=False):
        try:
            timeout_ms = min(3000, max(100, int(timeout_ms)))
        except (TypeError, ValueError):
            timeout_ms = 500
        hosts = None
        if mode != "auto":
            hosts = parse_scan_target(target)  # validate before starting
        if not background:   # a scan you ask for wins over a background auto-detect
            with self.lock:
                bg = self.job if (self.job and self.job["running"] and self.job.get("background")) else None
                if bg:
                    bg["cancelled"] = True
            for _ in range(40):
                if not bg or not bg["running"]:
                    break
                time.sleep(0.1)
        with self.lock:
            if self.job and self.job["running"]:
                raise ValidationError("A scan is already running - results in a few seconds.")
            self.job = {"mode": mode, "target": target if mode != "auto" else "all networks", "ranges": [],
                        "total": len(hosts or []), "done": 0, "found": [], "running": True, "cancelled": False,
                        "started": now_ts(), "finished": None, "stage": "preparing",
                        "listen": bool(listen), "listen_status": "", "networks": [],
                        "identify": bool(identify), "background": bool(background)}
            job = self.job
        threading.Thread(target=self._run, args=(job, hosts, timeout_ms), daemon=True).start()
        return self.status()

    def cancel(self):
        with self.lock:
            if self.job and self.job["running"]:
                self.job["cancelled"] = True

    def _item(self, job, index, ip):
        item = index.get(ip)
        if item is None:
            item = {"ip": ip, "latency": None, "hostname": "", "name": "", "mac": "", "services": [], "via": []}
            index[ip] = item
            job["found"].append(item)
        return item

    def _run(self, job, hosts, timeout_ms):
        index = {}
        try:
            nets = local_networks()
            with self.lock:
                job["networks"] = nets
            if job["mode"] == "auto":
                plan, seen = [], set()
                for n in nets:
                    if n["scan"] and n["scan"] not in seen:
                        seen.add(n["scan"])
                        plan.append(n["scan"])
                hosts, uniq = [], set()
                for cidr in plan:
                    for h in ipaddress.IPv4Network(cidr).hosts():
                        h = str(h)
                        if h not in uniq:
                            uniq.add(h)
                            hosts.append(h)
                hosts = hosts[:MAX_SCAN_HOSTS * 4]
                with self.lock:
                    job["ranges"] = plan
                    job["total"] = len(hosts)
            else:
                with self.lock:
                    job["ranges"] = [job["target"]]

            # listen for announcements while the ping sweep runs
            listen_result = {}
            listener = None
            if job["listen"]:
                iface_ips = [n["ip"] for n in nets if n["kind"] != "virtual"]

                def do_listen():
                    found, status = mdns_discover(iface_ips, duration=4.0, cancelled=lambda: job["cancelled"])
                    listen_result["found"], listen_result["status"] = found, status
                listener = threading.Thread(target=do_listen, daemon=True)
                listener.start()
                with self.lock:
                    job["listen_status"] = "listening"

            with self.lock:
                job["stage"] = "ping"

            def probe(ip):
                if job["cancelled"]:
                    return ip, (None, None)
                return ip, ping_once(ip, timeout_ms, want_ttl=True)

            for ip, (latency, ttl) in self.pool.map(probe, hosts or []):
                with self.lock:
                    job["done"] += 1
                    if latency is not None:
                        item = self._item(job, index, ip)
                        item["latency"] = round(latency, 2)
                        item["ttl"] = ttl
                        item["via"].append("ping")

            if listener:
                listener.join(6)
                with self.lock:
                    job["listen_status"] = listen_result.get("status", "no answer")
                    own = set(n["ip"] for n in nets)
                    for ip, info in (listen_result.get("found") or {}).items():
                        if ip in own:
                            continue
                        item = self._item(job, index, ip)
                        if "mdns" not in item["via"]:
                            item["via"].append("mdns")
                        item["services"] = sorted(info["services"])
                        instances = sorted(info.get("instances") or [], key=len)
                        names = sorted(info["names"], key=len)
                        item["name"] = info["dante"] or (instances[0] if instances else "") or (names[0] if names else "")
                        if info.get("model"):
                            item["model"] = info["model"]

            if index and not job["cancelled"]:
                with self.lock:
                    job["stage"] = "names"
                items = list(index.values())

                def lookup(item):
                    if item["name"]:
                        return
                    try:
                        name = socket.gethostbyaddr(item["ip"])[0]
                        if name and name != item["ip"]:
                            item["hostname"] = name[:-6] if name.endswith(".local") else name.split(".")[0]
                    except (OSError, UnicodeError):
                        pass
                def probe_pj(item):
                    found = pjlink_probe(item["ip"])
                    if found:
                        item["pjlink"] = True
                        if "Projector (PJLink)" not in item["services"]:
                            item["services"] = item["services"] + ["Projector (PJLink)"]
                        if found.get("name") and not item["name"]:
                            item["name"] = found["name"]
                futures = [self.pool.submit(lookup, it) for it in items]
                futures += [self.pool.submit(probe_pj, it) for it in items if it.get("latency") is not None]
                from concurrent.futures import wait
                wait(futures, timeout=6)  # don't let slow reverse-DNS hold the result
                arp = read_arp_table()
                own = set(n["ip"] for n in nets)
                with self.lock:
                    for it in items:
                        it["mac"] = arp.get(it["ip"], "")
                        it["is_self"] = it["ip"] in own
                if job.get("identify") and not job["cancelled"]:
                    with self.lock:
                        job["stage"] = "identify"
                    identify_devices(items, nets, self.probe_pool, cancelled=lambda: job["cancelled"], cache=self.id_cache)
        except Exception as exc:  # never crash the server because of a scan
            safe_print("! scan error:", exc)
        finally:
            if not job["cancelled"]:
                try:
                    self._update_new_devices(job)
                except Exception as exc:
                    safe_print("! auto-detect error:", exc)
            with self.lock:
                job["running"] = False
                job["stage"] = "done"
                job["finished"] = now_ts()

    def status(self):
        job = None
        with self.lock:
            if self.job:
                job = dict(self.job)
                job["found"] = [dict(f) for f in self.job["found"]]
        if job is None:
            return {"running": False, "total": 0, "done": 0, "found": [], "networks": local_networks(), "ranges": []}
        nets = job.get("networks") or local_networks()
        job["networks"] = nets
        own = set(n["ip"] for n in nets)
        with self.monitor.lock:
            for f in job["found"]:
                match = next((d for d in self.monitor.devices if d["host"] == f["ip"]), None)
                f["monitored_as"] = match["name"] if match else ""
                f["reachable"] = f.get("latency") is not None or ip_in_networks(f["ip"], nets)
                f["is_self"] = f["ip"] in own
                f["display"] = f.get("name") or f.get("hostname") or f.get("netbios") or f.get("upnp_name") or f.get("mdns_name") or ""
        job["found"].sort(key=lambda f: tuple(int(p) for p in f["ip"].split(".")))
        return job


# --------------------------------------------------------------------------- #
#  HTTP server
# --------------------------------------------------------------------------- #

_ip_cache = {"at": 0, "ips": []}
VIEWERS = {}   # ip -> {"ua": browser string, "seen": time} for devices that open the dashboard


def describe_user_agent(ua):
    """Browser string -> ('iPhone', 'iOS') / ('Android phone SM-S918B', 'Android') / ('', '')"""
    ua = ua or ""
    if "iPhone" in ua:
        return "iPhone", "iOS"
    if "iPad" in ua:
        return "iPad", "iOS"
    if "Android" in ua:
        m = re.search(r"Android [\d.]+; (?:[a-z]{2}-[a-z]{2}; )?([^;)]+?)(?: Build|\))", ua)
        model = m.group(1).strip() if m else ""
        if model.upper() == "K":      # newer Chrome hides the model
            model = ""
        kind = "Android tablet" if "Mobile" not in ua else "Android phone"
        return (kind + (" " + model if model else "")), "Android"
    if "Macintosh" in ua:
        return "Mac", "macOS"
    if "Windows" in ua:
        return "Windows PC", "Windows"
    return "", ""


def local_ipv4_addresses():
    """All IPv4 addresses of this machine (cached for 15 s)."""
    if time.time() - _ip_cache["at"] < 15:
        return list(_ip_cache["ips"])
    ips = _local_ipv4_addresses()
    _ip_cache.update(at=time.time(), ips=ips)
    return list(ips)


def _local_ipv4_addresses():
    found = set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            found.add(info[4][0])
    except OSError:
        pass
    for probe in ("10.255.255.255", "192.168.255.255", "172.31.255.255"):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect((probe, 1))
            found.add(s.getsockname()[0])
            s.close()
        except OSError:
            pass
    result = []
    for ip in found:
        try:
            addr = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if not addr.is_loopback and not addr.is_link_local and not addr.is_unspecified:
            result.append(ip)
    return sorted(result, key=lambda x: tuple(int(p) for p in x.split(".")))



# --------------------------------------------------------------------------- #
#  Remote site: alerts (Telegram / email), daily report, watchdog heartbeat,
#  power schedule. Everything here goes OUT over the venue's internet, so it
#  works without the VPN.
# --------------------------------------------------------------------------- #

TELEGRAM_API = os.environ.get("SHOWMON_TELEGRAM_API", "https://api.telegram.org")
ALERT_DEFAULTS = {
    "enabled": False,
    "telegram_token": "", "telegram_chats": "",
    "ntfy_server": "https://ntfy.sh", "ntfy_topic": "", "ntfy_token": "",
    "email_enabled": False, "smtp_host": "", "smtp_port": 587, "smtp_security": "starttls",
    "smtp_user": "", "smtp_password": "", "email_from": "", "email_to": "",
    "critical_only": False, "send_recovery": True, "send_signal": True, "send_info": True, "send_schedule": True,
    "batch_seconds": 20, "mute_until": 0, "alert_after_s": 0,
    "report_enabled": False, "report_times": "09:00",
    "showreport_enabled": False, "showreport_time": "18:00", "showreport_hours": 24,
    "opencheck_enabled": False, "opencheck_time": "09:00", "opencheck_days": "0,1,2,3,4,5,6", "opencheck_all_on": True,
    "opencheck_recheck": 15,
    "heartbeat_url": "", "heartbeat_minutes": 5,
}
ALERT_SECRETS = ("telegram_token", "smtp_password", "ntfy_token")
WEEKDAYS = ("Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun")


def clean_alerts(data, current):
    out = dict(current)
    for key, default in ALERT_DEFAULTS.items():
        if key not in data or key in ("mute_until",):
            continue
        value = data[key]
        if key in ALERT_SECRETS:
            if value not in (None, ""):
                out[key] = str(value).strip()[:300]
            continue
        if isinstance(default, bool):
            out[key] = bool(value)
        elif isinstance(default, int):
            try:
                out[key] = int(value)
            except (TypeError, ValueError):
                raise ValidationError("Invalid value for %s." % key)
        else:
            out[key] = str(value or "").strip()[:500]
    for key in ALERT_SECRETS:
        if data.get("clear_" + key):
            out[key] = ""
    out["smtp_port"] = min(65535, max(1, out["smtp_port"]))
    out["batch_seconds"] = min(300, max(5, out["batch_seconds"]))
    out["alert_after_s"] = min(900, max(0, out["alert_after_s"]))
    out["heartbeat_minutes"] = min(60, max(1, out["heartbeat_minutes"]))
    if out["smtp_security"] not in ("starttls", "ssl", "none"):
        out["smtp_security"] = "starttls"
    chats = [c.strip() for c in re.split(r"[,\s]+", out["telegram_chats"]) if c.strip()]
    for c in chats:
        if not re.fullmatch(r"-?\d{3,20}|@[A-Za-z0-9_]{4,40}", c):
            raise ValidationError("Telegram chat ID \"%s\" doesn't look right (numbers, e.g. 123456789 or -100123...)." % c)
    out["telegram_chats"] = ", ".join(chats)
    if out["telegram_token"] and not re.fullmatch(r"\d{5,15}:[\w-]{20,80}", out["telegram_token"]):
        raise ValidationError("That doesn't look like a Telegram bot token (it looks like 123456789:ABC-def...).")
    parse_times(out["report_times"])     # raises if bad
    try:
        one = len(parse_times(out["showreport_time"])) == 1
    except ValidationError:
        one = False
    if not one:
        raise ValidationError("Show report: one time, like 18:00 (24-hour).")
    out["showreport_time"] = parse_times(out["showreport_time"])[0]
    out["showreport_hours"] = min(72, max(1, out["showreport_hours"]))
    try:
        one = len(parse_times(out["opencheck_time"])) == 1
    except ValidationError:
        one = False
    if not one:
        raise ValidationError("Opening check: one time, like 09:00 (24-hour).")
    out["opencheck_time"] = parse_times(out["opencheck_time"])[0]
    days = sorted(set(int(x) for x in re.findall(r"\d", str(out["opencheck_days"])) if int(x) < 7))
    if not days:
        raise ValidationError("Opening check: tick at least one day.")
    out["opencheck_days"] = ",".join(str(x) for x in days)
    out["opencheck_recheck"] = min(120, max(0, out["opencheck_recheck"]))
    out["ntfy_server"] = (out["ntfy_server"] or "https://ntfy.sh").rstrip("/")
    if not re.match(r"^https?://[^\s/]+", out["ntfy_server"]):
        raise ValidationError("The ntfy server must look like https://ntfy.sh")
    if out["ntfy_topic"]:
        if not re.fullmatch(r"[A-Za-z0-9_-]{1,64}", out["ntfy_topic"]):
            raise ValidationError("ntfy topic: only letters, numbers, - and _ (max 64).")
        if len(out["ntfy_topic"]) < 10 and "ntfy.sh" in out["ntfy_server"]:
            raise ValidationError("Use a longer ntfy topic (10+ characters, press Random): on ntfy.sh the topic name is the password.")
    if out["heartbeat_url"] and not re.match(r"^https?://", out["heartbeat_url"]):
        raise ValidationError("The watchdog URL must start with https://")
    return out


def parse_times(text):
    out = []
    for part in re.split(r"[,\s]+", text or ""):
        if not part:
            continue
        m = re.fullmatch(r"(\d{1,2})[:.](\d{2})", part)
        if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
            raise ValidationError("Times must look like 09:00 (24-hour), separated by commas.")
        out.append("%02d:%02d" % (int(m.group(1)), int(m.group(2))))
    return sorted(set(out))


SLOT_KINDS = {   # kind: (label, icon, default devices, default "check after" minutes)
    "pj_on": ("Projectors on", "📽", "projectors", 3),
    "audio_on": ("Audio on", "🔊", "audio", 3),
    "show_start": ("Show start", "🎬", "all", 0),
    "show_end": ("Show end", "🏁", "all", 0),
    "system_off": ("System off", "🌙", "projectors", 5),
    "check": ("Check", "🔎", "all", 0),
    "doors_open": ("Doors open", "🚪", "all", 0),
    "break_start": ("Break start", "☕", "all", 0),
    "break_end": ("Break end", "▶️", "all", 0),
    "audio_off": ("Audio off", "🔇", "audio", 5),
    "reminder": ("Reminder", "📝", "all", 0),
}
SLOT_TARGETS = ("all", "projectors", "audio", "critical")
SLOT_DELAYED = ("pj_on", "audio_on", "system_off", "check", "audio_off")     # checked N minutes after the slot time
SLOT_READY = ("show_start", "check", "doors_open", "break_end")             # the READY / NOT READY check
SLOT_NO_RECHECK = ("show_end", "break_start", "reminder")                  # a summary / a note: never checked again
SLOT_PLAN_DEFAULT = {"plans": [{"id": "p1", "name": "Every day"}], "week": ["p1"] * 7, "dates": {}}


def clean_slots(entries):
    """Show slots (Boss, 19 Oct 2026): times in the day when something should have happened. Each one is checked (a message to
    our team every time) and, when "client" is ticked, the client gets a plain line with the time (never problems)."""
    out = []
    for raw in entries or []:
        if not isinstance(raw, dict):
            continue
        kind = raw.get("kind") if raw.get("kind") in SLOT_KINDS else "check"
        label0, _icon, target0, delay0 = SLOT_KINDS[kind]
        t = parse_times(str(raw.get("time") or ""))
        if len(t) != 1:
            raise ValidationError("Each slot needs one time, like 17:00.")
        days = sorted(set(int(d) for d in (raw.get("days") or []) if str(d).isdigit() and 0 <= int(d) <= 6))
        if not days:
            raise ValidationError("Pick at least one day for the %s slot." % t[0])
        target = str(raw.get("target") or target0)[:4000]
        if target.startswith("devices:"):
            ids = [i for i in target[8:].split(",") if re.fullmatch(r"[\w-]{1,40}", i)]
            if not ids:
                raise ValidationError("The %s slot is set to chosen devices, but none are ticked." % t[0])
            target = "devices:" + ",".join(dict.fromkeys(ids))
        elif target.startswith("group:"):
            target = target[:60]
        elif target not in SLOT_TARGETS:
            target = target0
        try:      # "check after": seconds since 20 Oct 2026 (delay_s, up to 1 hour); older saves have minutes (delay)
            delay_s = int(raw["delay_s"]) if raw.get("delay_s") is not None else int(raw.get("delay", delay0)) * 60
        except (TypeError, ValueError):
            delay_s = delay0 * 60
        delay_s = min(3600, max(0, delay_s)) if kind in SLOT_DELAYED else 0
        client_msg = re.sub(r"[ \t]+", " ", str(raw.get("client_msg") or "")).strip()[:300]
        label = re.sub(r"\s+", " ", str(raw.get("label") or "")).strip()[:40] or label0
        note = re.sub(r"[ \t]+", " ", str(raw.get("note") or "")).strip()[:200]
        if kind == "reminder":
            if not note:
                raise ValidationError("The %s reminder needs its message." % t[0])
            target = "all"
        plan = str(raw.get("plan") or "p1")
        # 📷 picture (Boss 20 Oct 2026): N s after the slot runs, a picture from the chosen cameras ([] = every camera) goes with its message
        photo = bool(raw.get("photo")) and kind != "reminder"
        cams = [str(i) for i in (raw.get("photo_cams") or []) if re.fullmatch(r"[\w-]{1,40}", str(i))][:6] if isinstance(raw.get("photo_cams"), list) else []
        try:
            pdelay = min(600, max(0, int(raw.get("photo_delay_s", 30))))
        except (TypeError, ValueError):
            pdelay = 30
        # who gets the picture (Boss 21 Oct 2026): team | client | both; older saves had "to the client too" (photo_client)
        photo_to = raw.get("photo_to") if raw.get("photo_to") in ("team", "client", "both") else ("both" if raw.get("photo_client") else "team")
        out.append({"id": str(raw.get("id") or uuid.uuid4().hex[:8])[:16], "kind": kind, "time": t[0], "days": days, "target": target,
                    "photo": photo, "photo_cams": cams, "photo_delay_s": pdelay, "photo_to": photo_to, "photo_client": photo and photo_to != "team",
                    "photo_q": "light" if raw.get("photo_q") == "light" else "sharp",
                    "delay": delay_s // 60, "delay_s": delay_s, "client_msg": client_msg if kind != "reminder" else "",
                    "label": label, "client": bool(raw.get("client")) and kind != "reminder", "enabled": bool(raw.get("enabled", True)),
                    "plan": plan if re.fullmatch(r"[\w-]{1,16}", plan) else "p1", "note": note if kind == "reminder" else ""})
    if len(out) > 60:
        raise ValidationError("60 slots max.")
    return sorted(out, key=lambda e: e["time"])


def photo_for(slot, who):
    """Does this slot's picture go to "team" / "client"? (photo_to: team | client | both; older saves: photo_client)"""
    to = slot.get("photo_to") or ("both" if slot.get("photo_client") else "team")
    return bool(slot.get("photo")) and to in (who, "both")


def clean_slot_plans(raw):
    """Day plans (Boss, 20 Oct 2026): named sets of slots ("Normal day", "Weekend 2 shows"...), which plan runs on each weekday
    ("" = no slots that day) and special dates that run another plan (or none: closed / holiday)."""
    raw = raw if isinstance(raw, dict) else {}
    plans, ids, names = [], set(), set()
    for pl in raw.get("plans") or []:
        if not isinstance(pl, dict):
            continue
        pid = str(pl.get("id") or "")
        if not re.fullmatch(r"[\w-]{1,16}", pid) or pid in ids:
            raise ValidationError("Day plans: bad plan id.")
        name = re.sub(r"\s+", " ", str(pl.get("name") or "")).strip()[:30] or "Plan"
        if name.lower() in names:
            raise ValidationError("Two day plans are called \u201c%s\u201d." % name)
        ids.add(pid)
        names.add(name.lower())
        plans.append({"id": pid, "name": name})
    if len(plans) > 10:
        raise ValidationError("10 day plans max.")
    if not plans:
        return json.loads(json.dumps(SLOT_PLAN_DEFAULT))
    week = list(raw.get("week") or []) + [plans[0]["id"]] * 7
    week = [("" if w in ("", None) else str(w) if str(w) in ids else plans[0]["id"]) for w in week[:7]]
    dates = {}
    for k, v in (raw.get("dates") or {}).items() if isinstance(raw.get("dates"), dict) else []:
        try:
            datetime.strptime(str(k), "%Y-%m-%d")
        except ValueError:
            raise ValidationError("\u201c%s\u201d isn't a date like 2026-12-25." % str(k)[:20])
        v = "" if v in ("", None) else str(v)
        if v and v not in ids:
            raise ValidationError("The special date %s points at a day plan that doesn't exist." % k)
        dates[str(k)] = v
    if len(dates) > 400:
        raise ValidationError("400 special dates max.")
    return {"plans": plans, "week": week, "dates": dict(sorted(dates.items()))}


def fit_slots_to_plans(slots, plans):
    """Slots of a plan that's gone move to the first plan."""
    ids = [pl["id"] for pl in plans["plans"]]
    for sl in slots:
        if sl.get("plan") not in ids:
            sl["plan"] = ids[0]
    return slots


def clean_client(raw):
    raw = raw if isinstance(raw, dict) else {}
    emails = []
    for a in re.split(r"[,;\s]+", str(raw.get("emails") or "")):
        if not a:
            continue
        if not re.fullmatch(r"[^@\s<>\"']{1,64}@[A-Za-z0-9.-]{1,190}\.[A-Za-z]{2,24}", a):
            raise ValidationError("\u201c%s\u201d doesn't look like an email address." % a[:60])
        if a.lower() not in [e.lower() for e in emails]:
            emails.append(a)
    if len(emails) > 10:
        raise ValidationError("10 client email addresses max.")
    chats = []
    for c in re.split(r"[,;\s]+", str(raw.get("telegram") or "")):
        if not c:
            continue
        if not re.fullmatch(r"-?\d{3,20}|@[A-Za-z][A-Za-z0-9_]{4,31}", c):
            raise ValidationError("\u201c%s\u201d isn't a Telegram chat ID (press Find the client's chat)." % c[:40])
        if c not in chats:
            chats.append(c)
    if len(chats) > 10:
        raise ValidationError("10 client Telegram chats max.")
    return {"title": re.sub(r"\s+", " ", str(raw.get("title") or "")).strip()[:80], "emails": ", ".join(emails), "telegram": ", ".join(chats)}


def client_team_overlap(client, alerts):
    """Client Telegram chats that are also on our team's list (they would get the problem messages too)."""
    team = set(c.strip() for c in str(alerts.get("telegram_chats") or "").split(",") if c.strip())
    return [c.strip() for c in str(client.get("telegram") or "").split(",") if c.strip() in team]


def check_client_team_overlap(client, alerts):
    both = client_team_overlap(client, alerts)
    if both:
        raise ValidationError("Telegram chat %s is on our team's alert list and the client's list: it would get the problem messages too. "
                              "Take it off one of the two." % ", ".join(both))


def clean_schedule(entries):
    out = []
    for raw in entries or []:
        if not isinstance(raw, dict):
            continue
        t = parse_times(str(raw.get("time") or ""))
        if len(t) != 1:
            raise ValidationError("Each schedule line needs one time, like 09:30.")
        days = sorted(set(int(d) for d in (raw.get("days") or []) if str(d).isdigit() and 0 <= int(d) <= 6))
        if not days:
            raise ValidationError("Pick at least one day for the %s line." % t[0])
        action = raw.get("action") if raw.get("action") in ("on", "off") else "on"
        target = str(raw.get("target") or "all")[:4000]
        if target.startswith("devices:"):          # chosen devices: "devices:id1,id2,..."
            ids = [i for i in target[8:].split(",") if re.fullmatch(r"[\w-]{1,40}", i)]
            if not ids:
                raise ValidationError("The %s line is set to chosen devices, but none are ticked." % t[0])
            target = "devices:" + ",".join(dict.fromkeys(ids))
        elif not (target in ("all", "critical") or target.startswith("group:")):
            target = "all"
        else:
            target = target[:60]
        out.append({"id": str(raw.get("id") or uuid.uuid4().hex[:8])[:16], "time": t[0], "days": days, "action": action,
                    "target": target, "enabled": bool(raw.get("enabled", True)), "label": str(raw.get("label") or "")[:60]})
    if len(out) > 50:
        raise ValidationError("50 schedule lines max.")
    return sorted(out, key=lambda e: e["time"])


def _h(text):
    return str(text).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def http_json(url, payload=None, timeout=15, raw=None, ctype="application/json"):
    data = raw if raw is not None else json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers={"Content-Type": ctype, "User-Agent": "ShowMonitor/" + APP_VERSION})
    opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
    try:
        with opener.open(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8") or "{}")
    except urllib.error.HTTPError as exc:
        try:
            body = json.loads(exc.read().decode("utf-8") or "{}")
        except ValueError:
            body = {}
        raise ValueError(body.get("description") or "HTTP %d" % exc.code)
    except urllib.error.URLError as exc:
        raise ValueError("no internet connection to %s (%s)" % (urlparse(url).hostname, getattr(exc, "reason", exc)))


def telegram_call(token, method, payload=None, timeout=15):
    if not token:
        raise ValueError("no Telegram bot token set")
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), payload or {}, timeout)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the request")
    return reply.get("result")


def telegram_document(token, chat, filename, data, caption="", ctype="text/html"):
    """Upload a file to a Telegram chat (multipart form, like a browser would)."""
    if not token:
        raise ValueError("no Telegram bot token set")
    boundary = "----showmonitor" + uuid.uuid4().hex
    parts = []
    for key, value in (("chat_id", chat), ("caption", caption), ("parse_mode", "HTML")):
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, key, value)).encode("utf-8"))
    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"document\"; filename=\"%s\"\r\nContent-Type: %s\r\n\r\n"
                  % (boundary, filename.replace('"', "'"), ctype)).encode("utf-8") + data + b"\r\n")
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/sendDocument" % (TELEGRAM_API, token), timeout=60, raw=body,
                      ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the file")
    return reply.get("result")


def telegram_photos(token, chat, photos, caption=""):
    """One picture (sendPhoto) or an album (sendMediaGroup, up to 10) with an HTML caption on the first one. photos = [(name, jpeg)]."""
    if not token:
        raise ValueError("no Telegram bot token set")
    photos = photos[:10]
    boundary = "----showmonitor" + uuid.uuid4().hex
    field = lambda k, v: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, k, v)).encode("utf-8")
    file = lambda k, name, data: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"; filename=\"%s\"\r\nContent-Type: image/jpeg\r\n\r\n"
                                  % (boundary, k, name.replace('"', "'"))).encode("utf-8") + data + b"\r\n"
    if len(photos) == 1:
        parts, method = [field("chat_id", chat), field("caption", caption), field("parse_mode", "HTML"), file("photo", photos[0][0], photos[0][1])], "sendPhoto"
    else:
        media = [dict({"type": "photo", "media": "attach://p%d" % i}, **({"caption": caption, "parse_mode": "HTML"} if i == 0 and caption else {}))
                 for i in range(len(photos))]
        parts = [field("chat_id", chat), field("media", json.dumps(media))] + [file("p%d" % i, n, d) for i, (n, d) in enumerate(photos)]
        method = "sendMediaGroup"
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), timeout=60, raw=body, ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the picture")
    return reply.get("result")


def telegram_message(token, chat, text, photos=None):
    """A message, or the pictures with the message as their caption (a long message: pictures first, then the text).
    If the pictures can't go, the text still goes (with a note). -> "" or the note about the pictures."""
    if photos:
        try:
            if len(text) <= 1000:
                telegram_photos(token, chat, photos, text)
                return ""
            telegram_photos(token, chat, photos, text.split("\n")[0][:1000])
        except ValueError as exc:
            text += "\n📷 (the picture couldn't be sent: %s)" % _h(str(exc)[:120])
            telegram_call(token, "sendMessage", {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True})
            return "picture not sent: %s" % exc
    telegram_call(token, "sendMessage", {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True})
    return ""


def send_email(cfg, subject, body, attachments=None):
    import smtplib
    from email.message import EmailMessage
    to = [a.strip() for a in re.split(r"[,;\s]+", cfg.get("email_to") or "") if a.strip()]
    if not cfg.get("smtp_host") or not to:
        raise ValueError("set the SMTP server and who to send to")
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = subject, cfg.get("email_from") or cfg.get("smtp_user") or "show-monitor@localhost", ", ".join(to)
    msg.set_content(body)
    for fname, data, mime in attachments or []:
        main, _, sub = mime.partition("/")
        msg.add_attachment(data, maintype=main, subtype=sub, filename=fname)
    host, port, sec = cfg["smtp_host"], int(cfg.get("smtp_port") or 587), cfg.get("smtp_security") or "starttls"
    try:
        if sec == "ssl":
            server = smtplib.SMTP_SSL(host, port, timeout=20, context=ssl.create_default_context())
        else:
            server = smtplib.SMTP(host, port, timeout=20)
            if sec == "starttls":
                server.starttls(context=ssl.create_default_context())
        try:
            if cfg.get("smtp_user"):
                server.login(cfg["smtp_user"], cfg.get("smtp_password") or "")
            server.send_message(msg)
        finally:
            try:
                server.quit()
            except Exception:
                pass
    except smtplib.SMTPAuthenticationError:
        raise ValueError("the mail server rejected the login (Gmail: use an App Password, not your normal password)")
    except (smtplib.SMTPException, OSError, ssl.SSLError) as exc:
        raise ValueError("email failed: %s" % exc)


def _plain(html_text):
    return re.sub(r"<[^>]+>", "", html_text).replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")


STUCK_LIMIT = int(os.environ.get("SHOWMON_STUCK_LIMIT", "300"))   # s without a finished check round = frozen


def stuck_marker(monitor):
    return os.path.join(os.path.dirname(os.path.abspath(monitor.config_path)), ".stuck")


def stuck_guard(monitor, quit=None):
    """Running as a service (systemd sets INVOCATION_ID, e.g. on the Raspberry Pi): if no check round has finished
    for 5 min, something inside is frozen (a stuck lock froze Osaka's copy on 9 Oct 2026: no checks, no alerts,
    process still alive). Note when, and quit: systemd (Restart=always) starts Show Monitor again 5 s later and the
    new start reports it. A copy started by hand has no one to restart it, so there the guard stays off."""
    if not (os.environ.get("INVOCATION_ID") or os.environ.get("SHOWMON_SUPERVISED")):   # systemd, or the Windows .exe's tray
        return None

    def check():
        late = time.time() - monitor.round_done
        if late <= max(STUCK_LIMIT, 20 * float(monitor.settings.get("interval", 2) or 2)):
            return False
        try:
            with open(stuck_marker(monitor), "w") as fh:
                fh.write(str(int(monitor.round_done)))
        except OSError:
            pass
        safe_print("! Show Monitor has been stuck for %d s - quitting so the service starts it again" % late)
        (quit or os._exit)(1)
        return True

    def run():
        while not check():
            time.sleep(15)
    threading.Thread(target=run, name="stuck-guard", daemon=True).start()
    return check


def report_stuck(monitor):
    """On start: if the last run quit because it was frozen, say so (an INFO with "failed" goes to the alerts)."""
    path = stuck_marker(monitor)
    try:
        with open(path) as fh:
            since = float(fh.read().strip() or 0)
    except (OSError, ValueError):
        return False
    try:
        os.remove(path)
    except OSError:
        pass
    when = datetime.fromtimestamp(since).strftime("%d %b %H:%M") if since else "?"
    with monitor.lock:
        monitor.add_event("INFO", None, "Show Monitor froze and restarted itself: monitoring failed from %s for %s"
                          % (when, fmt_duration(max(0, now_ts() - since)) if since else "a while"))
    return True


# ---------- why did Show Monitor (re)start? (Boss, 23 Oct 2026: update / restart / reboot / power trip) ----------
ALIVE_EVERY = float(os.environ.get("SHOWMON_ALIVE_EVERY", "60"))
STARTUP_MSG_S = float(os.environ.get("SHOWMON_STARTUP_MSG_S", "45"))  # the start message waits this long (the first checks are in)    # s between "still alive" notes (a power trip is known to this)


def alive_path(monitor):
    return os.path.join(os.path.dirname(os.path.abspath(monitor.config_path)), ".alive")


def boot_info():
    """This boot of the computer: Linux's boot id (new on every boot) and the boot time (wall clock - uptime).
    Windows has no boot id: the boot time from GetTickCount64 (Fast Startup "shut down" keeps the uptime: only a restart counts)."""
    bid, bt = os.environ.get("SHOWMON_BOOT_ID", ""), None
    if not bid:
        try:
            with open("/proc/sys/kernel/random/boot_id") as fh:
                bid = fh.read().strip()
        except OSError:
            pass
    try:
        with open("/proc/uptime") as fh:
            bt = time.time() - float(fh.read().split()[0])
    except (OSError, ValueError, IndexError):
        if IS_WINDOWS:
            try:
                k = ctypes.windll.kernel32
                k.GetTickCount64.restype = ctypes.c_ulonglong
                bt = time.time() - k.GetTickCount64() / 1000.0
            except Exception:
                bt = None
    return bid, bt


def _same_boot(old, bid, bt):
    if old.get("boot_id") and bid:
        return old["boot_id"] == bid
    if old.get("boot_t") and bt:
        return abs(float(old["boot_t"]) - bt) < 120
    return True                                      # can't tell: don't claim a reboot


def write_alive(monitor, stopped=None):
    """The "still alive" note (every ALIVE_EVERY s) and, on a proper stop, how it stopped. Never raises."""
    bid, bt = boot_info()
    data = {"t": time.time(), "boot_id": bid, "boot_t": bt, "version": APP_VERSION, "pid": os.getpid()}
    if stopped:
        data.update(stopped=time.time(), how=stopped)
    try:
        tmp = alive_path(monitor) + ".tmp"
        with open(tmp, "w") as fh:
            json.dump(data, fh)
        os.replace(tmp, alive_path(monitor))
    except OSError:
        pass


def alive_writer(monitor):
    def run():
        while not monitor.stop_flag.is_set():
            write_alive(monitor)
            monitor.stop_flag.wait(ALIVE_EVERY)
    threading.Thread(target=run, name="alive", daemon=True).start()


def restart_reason(monitor, updated_from=None, rolled_back=None):
    """On start, before the first note of this run: what the last run's note says -> monitor.restart_info
    {kind first | update | rollback | restart | reboot | power | crash | frozen, since (stop / last sign of life), how, cause}."""
    info = {"kind": "first", "since": None, "how": "", "cause": "", "mono": time.monotonic(), "old": "", "new": APP_VERSION}
    try:
        with open(alive_path(monitor)) as fh:
            old = json.load(fh)
        if not isinstance(old, dict):
            raise ValueError
    except (OSError, ValueError):
        old = None
    bid, bt = boot_info()
    if old:
        same = _same_boot(old, bid, bt)
        if old.get("stopped"):
            info.update(since=float(old["stopped"]), how=str(old.get("how") or ""), cause="restart" if same else "reboot")
        else:
            info.update(since=float(old.get("t") or 0) or None, cause="crash" if same else "power")
        if os.path.exists(stuck_marker(monitor)):
            info["cause"] = "frozen"
        info["kind"] = info["cause"]
        info["old"] = str(old.get("version") or "")
    if rolled_back:
        info.update(kind="rollback", old=rolled_back)
    elif updated_from:
        info.update(kind="update", old=updated_from)
    elif info["old"] and info["old"] != APP_VERSION:
        info["kind"] = "update"                       # a new file put in by hand (USB / scp) since the last run
    monitor.restart_info = info
    return info


def restart_text(info, now=None):
    """The first line(s) of the "Show Monitor started" message (Telegram HTML)."""
    now = now if now is not None else time.time()
    back = now - (time.monotonic() - info["mono"])          # when this run started, on the clock as it is NOW (a Pi
    since = info.get("since")                               # without a clock battery may start before its time is set)
    hm = lambda ts: datetime.fromtimestamp(ts).strftime("%H:%M")
    off = back - since if since else None
    span = ""
    if off is not None and 0 <= off < 60 * 86400:
        day = "" if datetime.fromtimestamp(since).date() == datetime.fromtimestamp(back).date() else datetime.fromtimestamp(since).strftime("%a %d %b ")
        span = "%s%s → %s, off %s%s" % (day, hm(since), hm(back), "about " if info["cause"] in ("power", "crash", "frozen") else "", fmt_duration(off))
    why = {"restart": "it was stopped properly and started again" + (" (%s)" % info["how"] if info.get("how") else ""),
           "reboot": "the Show Monitor computer was restarted (shut down properly)",
           "power": "the Show Monitor computer went off without shutting down: power trip or sudden reboot",
           "crash": "Show Monitor stopped unexpectedly (the computer stayed on)",
           "frozen": "Show Monitor froze and restarted itself"}.get(info.get("cause"), "")
    k = info["kind"]
    if k == "update":
        lines = ["🔄 <b>Restarted for the new update</b>: v%s → v%s" % (_h(info["old"]), APP_VERSION)]
        if info.get("cause") in ("power", "crash", "frozen", "reboot"):
            lines.append("Why it restarted: " + why)
    elif k == "rollback":
        lines = ["⚠️ <b>The update to v%s failed to start</b>: back on v%s" % (_h(info["old"]), APP_VERSION)]
    elif k == "restart":
        lines = ["🔁 <b>Show Monitor was restarted</b>", why[0].upper() + why[1:]]
    elif k == "reboot":
        lines = ["🔁 <b>The Show Monitor computer was restarted</b> (shut down properly)"]
    elif k == "power":
        lines = ["⚡ <b>Power trip or sudden reboot</b>", "The Show Monitor computer went off without shutting down."]
    elif k == "crash":
        lines = ["⚠️ <b>Show Monitor stopped unexpectedly</b> and started again (the computer stayed on)"]
    elif k == "frozen":
        lines = ["⚠️ <b>Show Monitor froze</b> and restarted itself"]
    else:
        lines = ["▶️ <b>Show Monitor started</b>"]
    if span:
        lines.append(("Last sign of life " if info["cause"] in ("power", "crash") else "") + span)
    return "\n".join(lines)


class Notifier(object):
    """Sends alerts, the daily report, the watchdog heartbeat, and runs the power schedule."""
    ICONS = {"DOWN": "🔴", "UP": "🟢", "NOSIG": "🟣", "SIGOK": "🟢", "INFO": "🔸"}

    def __init__(self, monitor, port=8765):
        self.m, self.port = monitor, port
        self.lock = threading.Lock()
        self.pending, self.first_at = [], 0.0
        self.chats_seen = {}            # chat id -> name (people who messaged the bot)
        self.status = {"telegram": "", "email": "", "heartbeat": "", "last_alert": 0}
        self.slot_day = {}             # slot id -> its last result today {d, t, ok, w} (the page's Today strip)
        self.started = time.time()
        self.next_heartbeat = 0.0
        self.done = set()               # report / schedule slots already handled ("2026-10-05 09:30 id")
        self.slot_rechecks = {}         # show slot key -> (when, slot): checked again once when it wasn't OK
        self.startup_sent = False
        self.offset, self.poll_token = 0, ""
        self.held = {}                  # (device id, DOWN|NOSIG) -> (due, event): waiting to see if it's only a short drop
        self.retries = []               # failed sends to try again: {due, tries, channel, fn, first}

    # ----- settings -----
    def cfg(self):
        with self.m.lock:
            return dict(self.m.alerts)

    def muted(self, cfg=None):
        return (cfg or self.cfg()).get("mute_until", 0) > time.time()

    def mute(self, minutes):
        with self.m.lock:
            self.m.alerts["mute_until"] = time.time() + minutes * 60 if minutes > 0 else 0
        self.m.save()
        if minutes <= 0:
            problems = self.problem_lines()
            self.notify("🔔 Alerts are back on." + ("\n\nRight now:\n" + "\n".join(problems) if problems else "\nNo problems right now."),
                        "alerts back on", force=True)

    def start(self):
        for target, name in ((self._loop, "notifier"), (self._telegram_poll, "telegram"), (self._ntfy_listen, "ntfy")):
            threading.Thread(target=target, name=name, daemon=True).start()

    # ----- events from the monitor (called with the monitor lock held: no network here) -----
    def on_event(self, ev):
        cfg = self.m.alerts
        if not cfg.get("enabled") or self.muted(cfg):
            return
        kind, detail = ev["kind"], ev.get("detail") or ""
        if ev.get("maint") or ev.get("net"):
            return                     # the device is in maintenance, or the whole network went: no alert per device
        delay = int(cfg.get("alert_after_s") or 0)
        dev_id = ev.get("device_id")
        if dev_id and delay > 0:       # only alert when it stays down: a drop that's back within `delay` s sends nothing
            pair = {"UP": "DOWN", "SIGOK": "NOSIG"}.get(kind)
            with self.lock:
                if kind in ("DOWN", "NOSIG"):
                    self.held[(dev_id, kind)] = (time.time() + delay, ev)
                    return
                if pair and (dev_id, pair) in self.held:
                    self.held.pop((dev_id, pair))
                    self.status["short_drops"] = self.status.get("short_drops", 0) + 1
                    return
        self._accept(ev, cfg)

    def _accept(self, ev, cfg):
        """The rest of the filters, then into the next message (call with the monitor lock held)."""
        kind, detail = ev["kind"], ev.get("detail") or ""
        is_maint_note = (kind == "INFO" and not ev.get("device_id") and detail.startswith("Maintenance")) or \
            (kind == "INFO" and detail.startswith(("spare is answering again", "switched on by itself", "switched off by itself"))) or \
            (not ev.get("device_id") and kind in ("DOWN", "UP") and detail.startswith(("NO DEVICE ANSWERS", "Network back")))
        if cfg.get("critical_only") and not ev.get("critical") and not is_maint_note:
            return
        if kind == "UP" and not is_maint_note and not (cfg.get("send_recovery") and detail.startswith("back online")):
            return
        if kind == "NOSIG" and not cfg.get("send_signal"):
            return
        if (kind == "NOSIG" and detail.startswith(("PROGRAM STOPPED", "SCREEN MISSING"))) or \
                (kind == "SIGOK" and detail.startswith("programs and screens OK")):
            dev = self.m._find(ev.get("device_id")) if ev.get("device_id") else None
            if not (dev and dev.get("watch_notify", True)):
                return
        if (kind == "NOSIG" and detail.startswith("NO AUDIO")) or (kind == "SIGOK" and detail.startswith("audio back")):
            dev = self.m._find(ev.get("device_id")) if ev.get("device_id") else None
            if not (dev and dev.get("audio_notify")):
                return
        if kind == "SIGOK" and not (cfg.get("send_signal") and cfg.get("send_recovery")):
            return
        if kind == "INFO" and not is_maint_note and not (cfg.get("send_info") and re.search(r"projector reports|failed|running hot|almost full", detail)
                                   and not detail.startswith("schedule")):
            return
        with self.lock:
            if not self.pending:
                self.first_at = time.time()
            self.pending.append(ev)

    def _release_held(self):
        """Drops that lasted longer than alert_after_s: alert now."""
        now = time.time()
        with self.lock:
            due = [k for k, (t, ev) in self.held.items() if t <= now]
            evs = [self.held.pop(k)[1] for k in due]
        if evs:
            cfg = self.cfg()
            with self.m.lock:
                for ev in evs:
                    if cfg.get("enabled") and not self.muted(cfg):
                        self._accept(ev, cfg)

    RETRY_DELAYS = tuple(int(x) for x in os.environ.get("SHOWMON_RETRY_DELAYS", "60,300,900").split(","))   # 1, 5, 15 min (tests: shorter)

    def _retry_later(self, channel, fn):
        """fn(first_try_time) sends again (raises ValueError when it fails again)."""
        with self.lock:
            self.retries.append({"due": time.time() + self.RETRY_DELAYS[0], "tries": 0, "channel": channel, "fn": fn,
                                 "first": datetime.now().strftime("%H:%M")})
            self.retries = self.retries[-50:]

    def _run_retries(self):
        now = time.time()
        with self.lock:
            due = [r for r in self.retries if r["due"] <= now]
            self.retries = [r for r in self.retries if r["due"] > now]
        for r in due:
            threading.Thread(target=self._retry_one, args=(r,), daemon=True).start()

    def _retry_one(self, r):
        cfg = self.cfg()
        if not cfg.get("enabled"):
            return
        try:
            r["fn"](r["first"])
            err = ""
        except ValueError as exc:
            err = str(exc)
        except Exception as exc:          # never let a retry kill anything
            err = "failed (%s)" % exc
        stamp = datetime.now().strftime("%H:%M")
        if not err:
            self.status[r["channel"]] = "%s sent on a retry (the try at %s failed)" % (stamp, r["first"])
            return
        r["tries"] += 1
        if r["tries"] < len(self.RETRY_DELAYS):
            r["due"] = time.time() + self.RETRY_DELAYS[r["tries"]]
            with self.lock:
                self.retries.append(r)
            self.status[r["channel"]] = "%s %s (will try again)" % (stamp, err)
        else:
            self.status[r["channel"]] = "%s gave up after 4 tries: %s" % (stamp, err)

    def _flush(self):
        # the monitor lock (cfg) first and never while holding self.lock: a check round holding the monitor lock calls
        # add_event -> on_event -> _accept -> self.lock. The other order froze Osaka's Show Monitor on 9 Oct 2026.
        cfg = self.cfg()
        with self.lock:
            if not self.pending or time.time() - self.first_at < cfg.get("batch_seconds", 20):
                return
            events, self.pending = self.pending[:60], self.pending[60:]
            if self.pending:
                self.first_at = time.time()
        downs = sum(1 for e in events if e["kind"] in ("DOWN", "NOSIG"))
        ups = sum(1 for e in events if e["kind"] in ("UP", "SIGOK"))
        head = ("⚠️ %d problem%s" % (downs, "" if downs == 1 else "s") if downs else "") + \
               (" · " if downs and ups else "") + ("✅ %d back" % ups if ups else "") or "🔸 %d event%s" % (len(events), "" if len(events) == 1 else "s")
        lines = []
        for e in events:
            label = {"DOWN": "OFFLINE", "UP": "BACK", "NOSIG": "NO SIGNAL", "SIGOK": "SIGNAL OK"}.get(e["kind"], "INFO")
            detail = e.get("detail") or ""
            if e["kind"] == "NOSIG" and detail.startswith("NO AUDIO"):
                label = "NO AUDIO"
            elif e["kind"] == "SIGOK" and detail.startswith("audio back"):
                label = "AUDIO OK"
            if not e.get("name"):          # not about one device (network lost / back, maintenance...)
                label = {"DOWN": "NETWORK", "UP": "NETWORK OK"}.get(e["kind"], label)
                if detail.startswith("NO DEVICE ANSWERS: "):
                    detail = "No device answers: " + detail.split(": ", 1)[1]
                lines.append("%s <b>%s</b> %s" % (self.ICONS.get(e["kind"], "•"), label, _h(detail)))
                continue
            lines.append("%s <b>%s</b> %s%s (%s) · %s" % (self.ICONS.get(e["kind"], "•"), label, "★ " if e.get("critical") else "",
                                                       _h(e["name"]), _h(e["host"]), _h(e.get("detail") or "")))
        self.notify(head + "\n" + "\n".join(lines), head, level="problem" if downs else "ok")

    # ----- sending -----
    def site(self):
        return self.m.show_name or APP_NAME

    def dashboard_line(self):
        ips = local_ipv4_addresses()
        return "Dashboard (via VPN): http://%s:%d" % (ips[0], self.port) if ips else ""

    def notify(self, html_text, subject, force=False, level="info", only=None, photos=None):
        """Send to every channel that's set up. Returns {"telegram": "ok"/error, "ntfy": ..., "email": ...}.
        level: problem / ok / info / schedule (sets the phone notification priority and icon).
        photos [(name, jpeg)]: Telegram gets them with the message as caption, the email as attachments (a slot's 📷 picture)."""
        cfg = self.cfg()
        if not force and (not cfg.get("enabled") or self.muted(cfg)):
            return {}
        stamp = datetime.now().strftime("%H:%M")
        text = "<b>%s</b> · %s\n%s" % (_h(self.site()), stamp, html_text)
        results = {}
        want = lambda ch: only is None or ch in only
        if want("telegram") and cfg.get("telegram_token") and cfg.get("telegram_chats"):
            errs = []
            for chat in [c.strip() for c in cfg["telegram_chats"].split(",") if c.strip()]:
                try:
                    note = telegram_message(cfg["telegram_token"], chat, text, photos)
                    if note:
                        errs.append("%s: %s" % (chat, note))
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    if subject != "test":
                        self._retry_later("telegram", lambda first, chat=chat, text=text: telegram_call(
                            self.cfg()["telegram_token"], "sendMessage",
                            {"chat_id": chat, "text": ("(Sent late: the try at %s failed.)\n" % first + text)[:4000], "parse_mode": "HTML",
                             "disable_web_page_preview": True}))
            results["telegram"] = "; ".join(errs) or "ok"
        if want("ntfy") and cfg.get("ntfy_topic"):
            try:
                self.ntfy_publish(cfg, _plain(subject), _plain(html_text), level)
                results["ntfy"] = "ok"
            except ValueError as exc:
                results["ntfy"] = str(exc)
                if subject != "test":
                    self._retry_later("ntfy", lambda first, s=subject, b=html_text, lv=level: self.ntfy_publish(
                        self.cfg(), _plain(s), "(Sent late: the try at %s failed.)\n" % first + _plain(b), lv))
        if want("email") and cfg.get("email_enabled"):
            try:
                subj = " ".join(re.sub(r"[^\w\s:/()+,.'-]", " ", _plain(subject)).split())
                body = _plain(text) + "\n\n" + self.dashboard_line()
                send_email(cfg, "[Show Monitor] %s: %s" % (self.site(), subj), body, [(n, d, "image/jpeg") for n, d in photos or []])
                results["email"] = "ok"
            except ValueError as exc:
                results["email"] = str(exc)
                if subject != "test":
                    self._retry_later("email", lambda first, s="[Show Monitor] %s: %s" % (self.site(), subj), b=body: send_email(
                        self.cfg(), s, "(Sent late: the try at %s failed.)\n\n" % first + b))
        for ch, res in results.items():
            self.status[ch] = "%s %s" % (stamp, res if res != "ok" else "sent")
        if results:
            self.status["last_alert"] = time.time()
        return results

    # ----- ntfy: free phone push (app for iPhone / Android, no account) -----
    def ntfy_publish(self, cfg, title, message, level="info"):
        server, topic = (cfg.get("ntfy_server") or "https://ntfy.sh").rstrip("/"), cfg.get("ntfy_topic")
        prio = {"problem": 5, "schedule": 3, "ok": 3, "info": 3}.get(level, 3)
        if level == "schedule" and "❌" in message:
            prio = 4
        tags = {"problem": ["rotating_light"], "ok": ["white_check_mark"], "schedule": ["alarm_clock"]}.get(level, ["clipboard"])
        cmd_url = "%s/%s-cmd" % (server, topic)
        auth = {"Authorization": "Bearer " + cfg["ntfy_token"]} if cfg.get("ntfy_token") else {}
        def button(label, body):
            b = {"action": "http", "label": label, "url": cmd_url, "method": "POST", "body": body, "clear": False}
            if auth:
                b["headers"] = auth
            return b
        actions = [button("Status", "status"), button("Unmute" if self.muted(cfg) else "Mute 1 h", "unmute" if self.muted(cfg) else "mute 60")]
        lines = message.split("\n")
        if lines and lines[0].strip() == title.strip() and len(lines) > 1:
            message = "\n".join(lines[1:])          # the title already says it
        payload = {"topic": topic, "title": ("%s: %s" % (self.site(), title))[:250], "message": message[:3900],
                   "priority": prio, "tags": tags, "actions": actions}
        ips = local_ipv4_addresses()
        if ips:
            payload["click"] = "http://%s:%d" % (ips[0], self.port)
        req = urllib.request.Request(server + "/", data=json.dumps(payload).encode("utf-8"),
                                     headers=dict({"Content-Type": "application/json", "User-Agent": "ShowMonitor/" + APP_VERSION}, **auth))
        opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        try:
            with opener.open(req, timeout=15) as resp:
                resp.read(500)
        except urllib.error.HTTPError as exc:
            detail = ""
            try:
                detail = json.loads(exc.read().decode("utf-8") or "{}").get("error", "")
            except ValueError:
                pass
            raise ValueError("ntfy refused it (HTTP %d%s)" % (exc.code, ": " + detail if detail else ""))
        except urllib.error.URLError as exc:
            raise ValueError("no internet connection to %s (%s)" % (urlparse(server).hostname, getattr(exc, "reason", exc)))

    def _ntfy_listen(self):
        """Taps on the notification buttons (Status / Mute 1 h) arrive on '<topic>-cmd'."""
        last_id, key = "", None
        while True:
            cfg = self.cfg()
            server, topic = (cfg.get("ntfy_server") or "https://ntfy.sh").rstrip("/"), cfg.get("ntfy_topic")
            if not topic:
                time.sleep(5)
                continue
            if key != (server, topic):
                key, last_id = (server, topic), ""
            url = "%s/%s-cmd/json" % (server, topic) + ("?since=" + last_id if last_id else "")
            headers = {"User-Agent": "ShowMonitor/" + APP_VERSION}
            if cfg.get("ntfy_token"):
                headers["Authorization"] = "Bearer " + cfg["ntfy_token"]
            try:
                opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
                with opener.open(urllib.request.Request(url, headers=headers), timeout=120) as resp:
                    self.status["ntfy_cmd"] = "listening"
                    for raw in resp:
                        if self.cfg().get("ntfy_topic") != topic:
                            break
                        try:
                            ev = json.loads(raw.decode("utf-8"))
                        except ValueError:
                            continue
                        if ev.get("event") != "message":
                            continue
                        last_id = ev.get("id") or last_id
                        if ev.get("time") and ev["time"] < time.time() - 120:
                            continue
                        self._ntfy_command((ev.get("message") or "").strip().lower())
            except Exception as exc:
                self.status["ntfy_cmd"] = "reconnecting: %s" % str(exc)[:100]
                time.sleep(10)

    def _ntfy_command(self, text):
        cmd, _, arg = text.lstrip("/").partition(" ")
        if cmd in ("status", "start"):
            self.notify(self.status_text(), "status", force=True, only=("ntfy",))
        elif cmd == "problems":
            p = self.problem_lines()
            self.notify("\n".join(p) if p else "✅ No problems right now.", "problems", force=True, only=("ntfy",))
        elif cmd == "mute":
            minutes = int(arg) if arg.strip().isdigit() else 60
            self.mute(minutes)
            self.notify("🔕 Alerts muted for %d min (until %s)." % (minutes, datetime.fromtimestamp(time.time() + minutes * 60).strftime("%H:%M")),
                        "muted", force=True, only=("ntfy",))
        elif cmd == "unmute":
            self.mute(0)

    # ----- status text (Telegram /status, daily report) -----
    def problem_lines(self, snap=None):
        snap = snap or self.m.snapshot()
        now, out = time.time(), []
        for d in snap["devices"]:
            if d["state"] in ("down", "nosignal", "warn"):
                icon = {"down": "🔴", "nosignal": "🟣", "warn": "🟠"}[d["state"]]
                what = {"down": "offline", "nosignal": "no signal", "warn": "unstable"}[d["state"]]
                aud = d.get("audio") or {}
                if d["state"] == "nosignal" and aud.get("state") == "silent" and not (d.get("signal") or {}).get("state") == "bad":
                    what = aud.get("text") or "no audio"
                elif d["state"] == "warn" and aud.get("state") == "loud":
                    what = aud.get("text") or "too loud"
                out.append("%s %s%s (%s) %s %s" % (icon, "★ " if d.get("critical") else "", _h(d["name"]), _h(d["host"]), what,
                                                   fmt_duration(now - (d.get("since") or now))))
        return out

    def status_text(self, title="Status"):
        snap = self.m.snapshot()
        s = snap["summary"]
        counts = "🟢 %d online · 🔴 %d offline" % (s["up"], s["down"])
        if s.get("signal_devices"):
            counts += " · 🟣 %d no signal" % s.get("nosignal", 0)
        counts += " · ⚪ %d standby/off · ⏸ %d paused" % (s.get("standby", 0) + s.get("off", 0) + s.get("warming", 0) + s.get("starting", 0), s["paused"])
        problems = self.problem_lines(snap)
        tz = time.strftime("%Z") or "venue time"
        lines = ["<b>%s</b> · %s (%s)" % (title, datetime.now().strftime("%a %H:%M"), tz), counts]
        lines += ["", "<b>Problems:</b>"] + problems[:30] if problems else ["✅ No problems."]
        with self.m.lock:
            mt = [v["until"] for k, v in self.m.maint.items() if v["until"] > time.time()]
        if mt:
            lines.append("🔧 Maintenance: %d device%s until %s (no alerts for them)" % (len(mt), "" if len(mt) == 1 else "s",
                                                                                    datetime.fromtimestamp(max(mt)).strftime("%H:%M")))
        if self.muted():
            lines.append("🔕 Alerts muted until %s" % datetime.fromtimestamp(self.cfg()["mute_until"]).strftime("%H:%M"))
        day = time.time() - 86400
        drops = sum(1 for e in list(self.m.events) if e["ts"] >= day and e["kind"] in ("DOWN", "NOSIG"))
        lines.append("Last 24 h: %d drop%s · running %s" % (drops, "" if drops == 1 else "s", fmt_duration(time.time() - self.started)))
        dash = self.dashboard_line()
        if dash:
            lines.append(dash)
        return "\n".join(lines)

    # ----- opening check (Legion, 18 Oct 2026): one message before the venue opens -----
    @staticmethod
    def _oc_warn_what(d, warn_ms):
        info = (d.get("signal") or {}).get("info") or {}
        why = list(info.get("errors") or [])
        if info.get("error"):
            why.append(str(info["error"]))
        st = d.get("stats") or {}
        if st.get("warn"):
            why.append(st["warn"])
        aud = d.get("audio") or {}
        if aud.get("state") == "loud" or (aud.get("state") == "na" and aud.get("text")):
            why.append(aud.get("text") or "too loud")
        if d.get("latency") is not None and d["latency"] > warn_ms:
            why.append("slow %d ms" % d["latency"])
        if d.get("fails"):
            why.append("missed %d repl%s" % (d["fails"], "y" if d["fails"] == 1 else "ies"))
        return ", ".join(_h(w) for w in why[:3]) or "unstable"

    @staticmethod
    def _oc_nosig_what(d):
        aud, sig, watch = d.get("audio") or {}, d.get("signal") or {}, d.get("watch") or {}
        if sig.get("state") == "bad":
            return "NO SIGNAL" + (" (%s)" % _h(sig["text"]) if sig.get("text") else "")
        if watch.get("state") == "bad":
            return _h(watch.get("text") or "program stopped / screen missing")
        if aud.get("state") == "silent":
            return _h(aud.get("text") or "no audio")
        return "no signal"

    def opening_check(self, cfg=None, title="Opening check", target="all", icon="🌅"):
        """Everything checked once, as one message: READY / NOT READY, what to fix, what to watch, the night.
        -> {ready, fix, watch, known, text (Telegram HTML)}. Boss: know before the visitors come, without opening the page.
        Same kind of problem = one line ("In standby (10): PJ 1, PJ 2, ..."); 3 or fewer = one line each with details.
        Acknowledged problems are listed as known and don't block READY (Osaka's iPads / MacBook are offline every day)."""
        cfg = cfg or self.cfg()
        all_on = cfg.get("opencheck_all_on", True)
        snap = self.m.snapshot()
        now, warn_ms = time.time(), snap["settings"].get("warn_latency_ms", 50)
        groups = {}           # (section, order, icon, title) -> [(name, detail)]
        maint, paused, ok, total = [], 0, 0, 0
        def add(section, order, icon, label, name, detail=""):
            groups.setdefault((section, order, icon, label), []).append((name, detail))
        for d in self.slot_devices(snap["devices"], target or "all"):
            st = d["state"]
            if st == "paused":
                paused += 1
                continue
            total += 1
            nm = ("★ " if d.get("critical") else "") + _h(d["name"])
            if st == "up":
                ok += 1
            elif st in ("down", "unknown"):
                if d.get("acked"):
                    add("known", 1, "🔴", "Offline", nm, "offline since " + datetime.fromtimestamp(d.get("since") or now).strftime("%a %H:%M"))
                else:
                    add("fix", 1, "🔴", "Offline", nm, "offline for " + fmt_duration(now - (d.get("since") or now)) if st == "down" else "no answer yet")
            elif st == "nosignal":
                what = self._oc_nosig_what(d)
                kind = "No audio" if what.lower().startswith("no audio") else "No signal" if what.startswith("NO SIGNAL") else "Program / screen"
                add("known" if d.get("acked") else "fix", 2, "🟣", kind, nm, what)
            elif st == "maint":
                m = d.get("maint") or {}
                maint.append("%s (until %s%s)" % (nm, datetime.fromtimestamp(m.get("until") or now).strftime("%H:%M"),
                                                 ": " + _h(m["note"]) if m.get("note") else ""))
            elif st == "off" and d.get("self_power"):
                add("off", 3.5, "⚪", "Off as planned (switches on / off by itself)", nm)
            elif st in ("standby", "off"):
                purpose = d.get("power_expect") == "off"
                add("fix" if all_on else "off", 3 if purpose else 2.5, "⚪",
                    "Still switched off (marked off on purpose)" if purpose else "In standby", nm)
            elif st in ("starting", "warming"):
                add("watch", 1, "⏳", "Still starting up", nm)
            else:
                add("watch", 2, "🟠", "Warning", nm, self._oc_warn_what(d, warn_ms))
        def section(name):
            out = []
            for key in sorted((k for k in groups if k[0] == name), key=lambda k: k[1]):
                items = groups[key]
                if len(items) <= 3:
                    out += ["%s %s · %s" % (key[2], n, det or key[3].lower()) for n, det in items]
                else:
                    names = ", ".join(n for n, _ in items[:12]) + (" +%d more" % (len(items) - 12) if len(items) > 12 else "")
                    out.append("%s %s (%d): %s" % (key[2], key[3], len(items), names))
            return out
        count = lambda name: sum(len(v) for k, v in groups.items() if k[0] == name)
        fix, watch, known, off = section("fix"), section("watch"), section("known"), section("off")
        n_fix, n_watch, n_known = count("fix"), count("watch"), count("known")
        net = snap.get("net_lost")
        if net:
            fix.insert(0, "❌ No device answers since %s: Show Monitor's own network or switch may be down" %
                       datetime.fromtimestamp(net["since"]).strftime("%H:%M"))
            n_fix += 1
        ready = not n_fix
        head = ("✅ <b>READY</b> · %d / %d OK" % (ok, total)) if ready else \
            ("⚠️ <b>NOT READY</b> · %d to fix · %d / %d OK" % (n_fix, ok, total))
        if n_known:
            head += " · %d known" % n_known
        lines = ["%s <b>%s</b> · %s" % (icon, title, datetime.now().strftime("%a %d %b")), head]
        if fix:
            lines += ["", "<b>Fix before opening:</b>"] + fix
        if watch:
            lines += ["", "<b>Keep an eye on:</b>"] + watch
        if known:
            lines += ["", "<b>Known (acknowledged):</b>"] + known
        if off:
            lines += ["", "<b>Off as planned:</b>"] + off
        extra = []
        if maint:
            extra.append("🔧 Maintenance: " + "; ".join(maint[:5]) + (" +%d more" % (len(maint) - 5) if len(maint) > 5 else ""))
        if paused:
            extra.append("⏸ %d paused device%s not checked" % (paused, "" if paused == 1 else "s"))
        night = [e for e in list(self.m.events) if e["ts"] >= now - 12 * 3600 and e["kind"] == "DOWN" and e.get("device_id")
                 and not e.get("net") and not e.get("maint") and "since Show Monitor started" not in (e.get("detail") or "")]
        if night:
            extra.append("🌙 Last 12 h: %d drop%s · %s" % (len(night), "" if len(night) == 1 else "s", ", ".join(
                "%s %s" % (_h(e.get("name") or "?"), datetime.fromtimestamp(e["ts"]).strftime("%H:%M")) for e in night[-4:])))
        else:
            extra.append("🌙 Last 12 h: no drops")
        if self.muted(cfg):
            extra.append("🔕 Alerts are muted until %s" % datetime.fromtimestamp(cfg["mute_until"]).strftime("%H:%M"))
        lines += [""] + extra
        dash = self.dashboard_line()
        if dash:
            lines.append(dash)
        return {"ready": ready, "fix": n_fix, "watch": n_watch, "known": n_known, "text": "\n".join(lines)}

    def send_opening_check(self, recheck=False):
        """The scheduled check (and its re-check while NOT READY). Sent even when alerts are muted (like the show report)."""
        cfg = self.cfg()
        r = self.opening_check(cfg, "Opening check again" if recheck else "Opening check")
        if recheck and r["ready"]:
            r["text"] = r["text"].replace("✅ <b>READY</b>", "✅ <b>READY now</b>", 1)
        res = self.notify(r["text"], "opening check: " + ("ready" if r["ready"] else "NOT READY"), force=True,
                          level="ok" if r["ready"] else "problem")
        self.status["opencheck"] = "%s %s" % (datetime.now().strftime("%H:%M"), "ready" if r["ready"] else "NOT READY")
        return r, res

    # ----- show slots (Boss, 19 Oct 2026): projectors on / audio on / show start / show end / system off -----
    @staticmethod
    def slot_devices(devices, target):
        devices = [d for d in devices if not d.get("spare")]        # spares are never part of a check
        if target == "projectors":
            return [d for d in devices if d.get("check") == "pjlink"]
        if target == "audio":
            return [d for d in devices if (d.get("audio_src") or "none") != "none"]
        if target == "critical":
            return [d for d in devices if d.get("critical")]
        if str(target).startswith("group:"):
            return [d for d in devices if d.get("group") == target[6:]]
        if str(target).startswith("devices:"):
            ids = target[8:].split(",")
            return [d for d in devices if d["id"] in ids]
        return list(devices)

    @staticmethod
    def _slot_lines(cats):
        """[(icon, label, [(name, detail)])] -> lines; more than 3 of a kind = one line with the names."""
        out = []
        for icon, label, items in cats:
            if not items:
                continue
            if len(items) <= 3:
                out += ["%s %s · %s" % (icon, n, det or label.lower()) for n, det in items]
            else:
                names = ", ".join(n for n, _ in items[:12]) + (" +%d more" % (len(items) - 12) if len(items) > 12 else "")
                out.append("%s %s (%d): %s" % (icon, label, len(items), names))
        return out

    @staticmethod
    def _today_ts(values, now):
        """The times from today (since midnight, not in the future)."""
        midnight = datetime(now.year, now.month, now.day).timestamp()
        return [v for v in values if v and midnight <= v <= now.timestamp() + 1]

    def _pj_first_on(self, devices, now):
        """When the projectors came on today (the first one), or None."""
        got = self._today_ts([d.get("on_at") for d in devices if d.get("check") == "pjlink"], now)
        return min(got) if got else None

    @staticmethod
    def plan_for(day, plans):
        """The day plan that runs on a date ("" = no slots that day)."""
        return plans["dates"].get(day.isoformat(), plans["week"][day.weekday()])

    def slot_runs(self, slot, day, plans):
        return bool(slot.get("enabled", True)) and day.weekday() in slot["days"] and slot.get("plan", "p1") == self.plan_for(day, plans)

    def _show_summary(self, slot, devs, peers, now, head, kind, hm):
        """Show end / break start: what dropped since the plan's latest Show start before this slot (else the last 6 h)."""
        end_ts = now.timestamp()
        starts = [x["time"] for x in peers if x["kind"] == "show_start" and x["time"] <= slot["time"]]
        start_hm = max(starts) if starts else None
        start_ts = datetime.combine(now.date(), datetime.strptime(start_hm, "%H:%M").time()).timestamp() if start_hm else end_ts - 6 * 3600
        ids = set(d["id"] for d in devs)
        evs = [e for e in list(self.m.events) if start_ts <= e["ts"] <= end_ts and e.get("device_id") in ids and not e.get("net") and not e.get("maint")]
        probs = []
        for i, e in enumerate(evs):
            if e["kind"] == "DOWN" and "since Show Monitor started" not in (e.get("detail") or "") or e["kind"] == "NOSIG":
                back = next((x for x in evs[i + 1:] if x.get("device_id") == e.get("device_id") and
                             x["kind"] == ("UP" if e["kind"] == "DOWN" else "SIGOK")), None)
                what = "offline" if e["kind"] == "DOWN" else ("no audio" if (e.get("detail") or "").startswith("NO AUDIO") else "no signal")
                probs.append("%s %s %s %s%s" % ("🔴" if e["kind"] == "DOWN" else "🟣", _h(e.get("name") or "?"), what, hm(e["ts"]),
                                               " → back %s" % hm(back["ts"]) if back else " → not back yet"))
        so_far = kind == "break_start"
        span = ("show %s–%s%s" % (start_hm, slot["time"], " so far" if so_far else "")) if start_hm else "the last 6 h"
        okn = sum(1 for d in devs if d["state"] == "up")
        counted = sum(1 for d in devs if d["state"] != "paused")
        lines = [head + " · " + span]
        if probs:
            lines += ["⚠️ <b>%d problem%s %s</b>" % (len(probs), "" if len(probs) == 1 else "s", "so far" if so_far else "during the show")] + probs[:8] + \
                     (["+%d more (History window)" % (len(probs) - 8)] if len(probs) > 8 else [])
        else:
            lines.append("✅ No drops so far" if so_far else "✅ No drops during the show")
        lines.append("Now: %d / %d OK" % (okn, counted))
        return not probs, "\n".join(lines), start_hm

    def slot_check(self, slot, cfg=None, again=False, now=None, client_title=None):
        """-> {ok, text (our team, Telegram HTML), client (plain times or None), client_subject}. Never sends anything.
        A slot's own client message (client_msg, Boss 20 Oct 2026) replaces the default lines under the client's name / date line:
        {name} {date} {time} {label} and, where the slot has them, {on} (first projector on) {start} {end} {off} (last one off)."""
        now = now or datetime.now()
        r = self._slot_check(slot, cfg, again, now, client_title)
        vals = r.pop("vals", {})
        msg = slot.get("client_msg") or ""
        if msg and r.get("client"):
            vals = dict(vals, time=slot["time"], date=now.strftime("%a %d %b"), label=slot["label"])
            body = re.sub(r"\{(name|date|time|label|on|start|end|off)\}", lambda m: str(vals.get(m.group(1)) or ""), msg)
            r["client"] = "%s <b>%s</b> · %s\n%s" % (SLOT_KINDS[slot["kind"]][1], _h(vals.get("name") or ""), vals["date"], _h(body))
        return r

    def _slot_check(self, slot, cfg=None, again=False, now=None, client_title=None):
        cfg = cfg or self.cfg()
        now = now or datetime.now()
        kind = slot["kind"]
        label, icon = slot["label"], SLOT_KINDS[kind][1]
        snap = self.m.snapshot()
        devs = self.slot_devices(snap["devices"], slot["target"])
        hm = lambda ts: datetime.fromtimestamp(ts).strftime("%H:%M")
        title = "%s %s%s" % (slot["time"], label, " (again)" if again else "")
        when = " · checked %s" % now.strftime("%H:%M") if kind in SLOT_DELAYED else ""
        head = "%s <b>%s</b>%s" % (icon, _h(title), when)
        with self.m.lock:
            client = dict(self.m.client)
            slots = [dict(x) for x in self.m.slots]
        # the other slots of the same day plan on this weekday (Show start for a summary, Break end for the break's end...)
        peers = [x for x in slots if x.get("plan", "p1") == slot.get("plan", "p1") and x.get("enabled", True) and now.weekday() in x["days"]]
        site = (client_title if client_title is not None else client.get("title")) or self.site()   # Try: the name typed in the window
        date = now.strftime("%a %d %b")
        # a slot renamed by Boss ("Session 1 Start", "Session 2 End / 15m Break") says that name to the client too (20 Oct 2026);
        # a slot with its standard name keeps the standard words
        named = slot["label"] != SLOT_KINDS[kind][0]
        say = lambda standard: _h(slot["label"]) if named else standard
        r = {"ok": True, "text": "", "client": None, "client_subject": "", "vals": {"name": site}}
        if kind == "reminder":
            r["text"] = "%s <b>%s</b>\n%s" % (icon, _h(title), _h(slot.get("note") or ""))
            return r
        if kind in SLOT_READY:
            oc = self.opening_check(cfg, _h(title), slot["target"], icon)   # the label is typed by people: escaped
            r["ok"] = oc["ready"]
            r["text"] = oc["text"].replace("✅ <b>READY</b>", "✅ <b>READY now</b>", 1) if again and oc["ready"] else oc["text"]
            if kind == "show_start":
                pjs = [d for d in snap["devices"] if d.get("check") == "pjlink"]
                pj_slots = [x for x in peers if x["kind"] == "pj_on"]
                if pj_slots:
                    pjs = [d for x in pj_slots for d in self.slot_devices(snap["devices"], x["target"])]
                first = self._pj_first_on(pjs, now)
                lines = ["🎬 <b>%s</b> · %s" % (_h(site), date)]
                if named:
                    lines.append("🎬 %s · %s" % (_h(slot["label"]), slot["time"]))
                if first:
                    lines.append("📽 Projectors on: %s" % hm(first))
                if not named:
                    lines.append("✅ Show started: %s" % slot["time"])
                elif oc["ready"]:
                    lines.append("✅ All systems ready")
                r["vals"].update(on=hm(first) if first else "", start=slot["time"])
                r["client"], r["client_subject"] = "\n".join(lines), "show started %s" % slot["time"]
            elif kind == "doors_open":
                r["client"], r["client_subject"] = "🚪 <b>%s</b> · %s\n🚪 %s: %s" % (_h(site), date, say("Doors open"), slot["time"]), "doors open %s" % slot["time"]
            elif kind == "break_end":
                r["client"], r["client_subject"] = "▶️ <b>%s</b> · %s\n▶️ %s: %s" % (_h(site), date, say("Show back on"), slot["time"]), "show back on %s" % slot["time"]
            return r
        if kind in ("show_end", "break_start"):
            r["ok"], r["text"], start_hm = self._show_summary(slot, devs, peers, now, head, kind, hm)
            if kind == "show_end":
                cl = ["🏁 <b>%s</b> · %s" % (_h(site), date)]
                if named:        # like our team's line (Boss's picture): "🏁 Session 2 End / 15m Break · show 18:30–19:00" + no drops
                    cl.append("🏁 %s · %s" % (_h(slot["label"]), "show %s–%s" % (start_hm, slot["time"]) if start_hm else slot["time"]))
                    if r["ok"]:
                        cl.append("✅ No drops during the show")
                else:
                    if start_hm:
                        cl.append("🎬 Show: %s – %s" % (start_hm, slot["time"]))
                    cl.append("✅ Show ended: %s" % slot["time"])
                r["vals"].update(start=start_hm or "", end=slot["time"])
                r["client"], r["client_subject"] = "\n".join(cl), "show ended %s" % slot["time"]
            else:
                ends = sorted(x["time"] for x in peers if x["kind"] == "break_end" and x["time"] > slot["time"])
                line = "☕ %s: %s – %s" % (say("Break"), slot["time"], ends[0]) if ends else "☕ %s: %s" % (say("Break started"), slot["time"])
                r["client"], r["client_subject"] = "☕ <b>%s</b> · %s\n%s" % (_h(site), date, line), "break %s" % slot["time"]
            return r
        good, known, maint, cats = [], [], [], []
        if kind == "pj_on":
            offline, standby, warming, offp = [], [], [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                pw = ((d.get("signal") or {}).get("info") or {}).get("power")
                if st == "paused":
                    continue
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown"):
                    (known if d.get("acked") else offline).append((nm, "offline"))
                elif d.get("check") == "pjlink" and pw and pw != "Unknown":
                    if pw == "On":
                        good.append(d)
                    elif pw == "Warming up":
                        warming.append((nm, "still warming up"))
                    else:
                        (offp if d.get("power_expect") == "off" else standby).append((nm, "in standby" if pw == "Standby" else pw.lower()))
                elif st in ("standby", "off"):
                    (offp if d.get("power_expect") == "off" else standby).append((nm, "switched off"))
                else:
                    good.append(d)
            cats = [("🔴", "Offline", offline), ("⚪", "Still in standby", standby), ("⏳", "Still warming up", warming),
                    ("⚪", "Marked off on purpose", offp)]
            word, first = "on", self._pj_first_on(good, now)
            note = "First one on at %s" % hm(first) if first else ""
            if slot.get("client"):
                r["client"] = "📽 <b>%s</b> · %s\n📽 %s: %s" % (_h(site), date, say("Projectors on"), hm(first)) if first else None
                r["vals"]["on"] = hm(first) if first else ""
                r["client_subject"] = "projectors on %s" % (hm(first) if first else "")
        elif kind == "audio_on":
            offline, silent, nometer = [], [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                if st == "paused" or not d.get("audio"):
                    continue
                a = (d.get("audio") or {}).get("state")
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown"):
                    (known if d.get("acked") else offline).append((nm, "offline"))
                elif a in ("ok", "loud"):
                    good.append(d)
                elif a == "silent":
                    silent.append((nm, _h((d.get("audio") or {}).get("text") or "no audio")))
                else:
                    nometer.append((nm, _h((d.get("audio") or {}).get("text") or "no meters from the mixer")))
            cats = [("🔴", "Offline", offline), ("🟣", "No audio", silent), ("🟠", "No meters", nometer)]
            word, note = "playing", ""
            if slot.get("client"):
                r["client"], r["client_subject"] = "🔊 <b>%s</b> · %s\n🔊 %s: %s" % (_h(site), date, say("Audio on"), slot["time"]), "audio on %s" % slot["time"]
        elif kind == "audio_off":
            playing, cant = [], []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                if st == "paused" or not d.get("audio"):
                    continue
                a = (d.get("audio") or {}).get("state")
                if st == "maint":
                    maint.append(nm)
                elif st in ("down", "unknown", "standby", "off") or a == "silent":
                    good.append(d)
                elif a in ("ok", "loud"):
                    playing.append((nm, "still playing"))
                else:
                    cant.append(nm)
            cats = [("🔊", "Still playing", playing)]
            word, note = "off", ""
            if cant:
                maint_note = "No meters (can't tell): " + ", ".join(cant)
                known.append((maint_note, ""))
            if slot.get("client"):
                r["client"], r["client_subject"] = "🔇 <b>%s</b> · %s\n🔇 %s: %s" % (_h(site), date, say("Audio off"), slot["time"]), "audio off %s" % slot["time"]
        else:   # system_off
            still = []
            for d in devs:
                st, nm = d["state"], _h(d["name"])
                pw = ((d.get("signal") or {}).get("info") or {}).get("power")
                if st == "paused":
                    continue
                if st == "maint":
                    maint.append(nm)
                elif d.get("check") == "pjlink" and pw and pw != "Unknown" and st not in ("down", "unknown"):
                    if pw in ("Standby", "Cooling down"):
                        good.append(d)
                    else:
                        still.append((nm, "still %s" % pw.lower()))
                elif st in ("standby", "off", "down", "unknown"):
                    good.append(d)
                else:
                    still.append((nm, "still on"))
            cats = [("🔆", "Still on", still)]
            word = "off"
            offs = self._today_ts([d.get("off_at") for d in good if d.get("check") == "pjlink"], now)
            note = "Last one off at %s" % hm(max(offs)) if offs else ""
            if slot.get("client"):
                r["client"] = "🌙 <b>%s</b> · %s\n🌙 %s: %s" % (_h(site), date, say("System off"), hm(max(offs))) if offs and not still else None
                r["vals"]["off"] = hm(max(offs)) if offs else ""
                r["client_subject"] = "system off %s" % (hm(max(offs)) if offs else "")
        bad = sum(len(c[2]) for c in cats)
        total = len(good) + bad
        lines = [head]
        if not total and not known and not maint:
            lines.append("No devices for this slot (pick a group in the slot).")
        elif bad:
            r["ok"] = False
            lines.append("⚠️ <b>%d / %d %s</b>" % (len(good), total, word))
            lines += self._slot_lines(cats)
        else:
            lines.append(("✅ %s%d / %d %s" % ("now " if again else "", len(good), total, word)) + (" · " + note if note else ""))
        if known and kind == "audio_off":
            lines += [n for n, _dt in known]
        elif known:
            lines.append("Known (acknowledged): " + ", ".join("%s %s" % (n, dt) for n, dt in known))
        if maint:
            lines.append("🔧 In maintenance: " + ", ".join(maint))
        r["text"] = "\n".join(lines)
        return r

    def client_send(self, cfg, subject, html_text, client=None, test=False, photos=None):
        """The client's simple message (times only) to the show's client: Telegram chats and / or email addresses.
        -> {"telegram": "ok" / why, "email": "ok" / why} for the channels the client has ({} when none is set)."""
        if client is None:
            with self.m.lock:
                client = dict(self.m.client)
        out = {}
        chats = [c.strip() for c in str(client.get("telegram") or "").split(",") if c.strip()]
        if chats:
            if not cfg.get("telegram_token"):
                out["telegram"] = "no Telegram bot set up (Telegram section above)"
            else:
                errs = []
                for chat in chats:
                    payload = {"chat_id": chat, "text": html_text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True}
                    try:
                        note = telegram_message(cfg["telegram_token"], chat, html_text, photos)
                        if note:
                            errs.append("%s: %s" % (chat, note))
                    except ValueError as exc:
                        errs.append("%s: %s" % (chat, exc))
                        if not test:
                            self._retry_later("client telegram", lambda first, pl=payload: telegram_call(self.cfg()["telegram_token"], "sendMessage", pl))
                out["telegram"] = "; ".join(errs) or "ok"
        if client.get("emails"):
            if not cfg.get("smtp_host"):
                out["email"] = "the email server (SMTP) isn't set up (Email section above)"
            else:
                subj = "%s: %s" % (client.get("title") or self.site(), subject)
                body = _plain(html_text) + "\n\n(Automatic message.)"
                try:
                    send_email(dict(cfg, email_to=client["emails"]), subj, body, [(n, d, "image/jpeg") for n, d in photos or []])
                    out["email"] = "ok"
                except ValueError as exc:
                    out["email"] = str(exc)
                    if not test:
                        self._retry_later("client email", lambda first, to=client["emails"], su=subj, b=body: send_email(dict(self.cfg(), email_to=to), su, b))
        return out

    def slot_photos(self, slot):
        """📷 One picture from each chosen camera (every camera when none is chosen), one camera after another so the
        computer never decodes two 4K pictures at once (Boss 21 Oct 2026: keep the Pi cool).
        -> [{"id", "name", "jpg" (bytes or None), "error"}]. The main stream's key frame, up to 1920 wide (photo_grab)."""
        want = set(slot.get("photo_cams") or [])
        with self.m.lock:
            devs = [dict(d) for d in self.m.devices if d.get("enabled", True) and (d.get("cam_mode") or "none") != "none"
                    and (not want or d["id"] in want)]
        out = [{"id": d["id"], "name": d["name"], "jpg": None, "error": ""} for d in devs[:6]]
        for i, d in enumerate(devs[:6]):
            try:
                ok, why, jpg = photo_grab(d, light=slot.get("photo_q") == "light")
                out[i]["jpg"], out[i]["error"] = (jpg, "") if ok else (None, why or "no picture")
            except Exception as exc:          # a camera problem must never stop the slot's message
                out[i]["error"] = str(exc)[:160]
        return out

    @staticmethod
    def _photo_files(shots, slot):
        stamp = datetime.now().strftime("%Y-%m-%d %H%M%S")
        return [("%s - %s - %s.jpg" % (re.sub(r"[^\w -]+", "", slot["label"])[:40] or "slot", re.sub(r"[^\w -]+", "", p["name"])[:40] or "camera", stamp), p["jpg"])
                for p in shots if p["jpg"]]

    def send_slot(self, slot, again=False, team=True, client=True):
        cfg = self.cfg()
        shots = self.slot_photos(slot) if slot.get("photo") and not again else []     # the picture first: the check is then as fresh
        r = self.slot_check(slot, cfg, again)
        files = self._photo_files(shots, slot)
        if shots:
            r["text"] += "".join("\n📷 No picture from %s: %s" % (_h(p["name"]), _h(p["error"])) for p in shots if not p["jpg"])
        elif slot.get("photo") and not again:
            r["text"] += "\n📷 No camera to take the picture (add a camera device, or pick one in the slot)."
        word = "reminder" if slot["kind"] == "reminder" else ("READY" if r["ok"] else "NOT READY") if slot["kind"] in SLOT_READY else ("OK" if r["ok"] else "NOT OK")
        level = "info" if slot["kind"] == "reminder" else "ok" if r["ok"] else "problem"
        res = self.notify(r["text"], "%s %s: %s" % (slot["time"], slot["label"], word), force=True, level=level,
                          photos=files if photo_for(slot, "team") else None) if team else {}
        cres = None
        if client and not again and slot.get("client") and r.get("client"):
            cres = self.client_send(cfg, r["client_subject"], r["client"], photos=files if photo_for(slot, "client") else None)
        note = "" if cres is None else " · client: " + (", ".join("%s %s" % (k, "sent" if v == "ok" else v) for k, v in cres.items())
                                                         or "no Telegram chat or email set")
        self.status.setdefault("slots", {})[slot["id"]] = "%s %s%s" % (datetime.now().strftime("%H:%M"), word, note)
        self.slot_day[slot["id"]] = {"d": datetime.now().date().isoformat(), "t": datetime.now().strftime("%H:%M"), "ok": bool(r["ok"]),
                                     "w": word, "again": bool(again)}
        return r, res, cres

    def today_slots(self):
        """Today's slots for the page's Today strip (every screen: names and times only, no addresses):
        [{id, time, label, kind, icon, done {t, ok, w} or None}] in time order."""
        now = datetime.now()
        with self.m.lock:
            slots = [dict(x) for x in self.m.slots]
            plans = json.loads(json.dumps(self.m.slot_plans))
        out = []
        for s in slots:
            if not self.slot_runs(s, now.date(), plans):
                continue
            run = self.slot_day.get(s["id"])
            out.append({"id": s["id"], "time": s["time"], "label": s.get("label") or SLOT_KINDS.get(s["kind"], ("",))[0], "kind": s["kind"],
                        "icon": SLOT_KINDS.get(s["kind"], ("", "•"))[1],
                        "done": {k: run[k] for k in ("t", "ok", "w")} if run and run["d"] == now.date().isoformat() else None})
        return sorted(out, key=lambda x: x["time"])

    def _slot_quietly(self, slot, key, again):
        try:
            r, _res, _c = self.send_slot(slot, again)
            mins = self.cfg().get("opencheck_recheck", 0)
            if not r["ok"] and not again and mins and slot["kind"] not in SLOT_NO_RECHECK:
                self.slot_rechecks[key] = (time.time() + mins * 60, slot)
        except Exception as exc:     # never let a slot stop the notifier
            safe_print("! show slot:", exc)

    def _slots_tick(self, cfg):
        """Every second from _timed: a slot is due at its time + its "check after" minutes (the day it belongs to counts,
        so 23:58 + 5 min still runs at 00:03); its re-check (once) when it wasn't OK."""
        if not cfg.get("enabled"):
            return
        with self.m.lock:
            slots = [dict(x) for x in self.m.slots if x.get("enabled")]
            plans = json.loads(json.dumps(self.m.slot_plans))
        now = datetime.now()
        cur = now.strftime("%Y-%m-%d %H:%M")
        for sl in slots:
            hh, mm = (int(x) for x in sl["time"].split(":"))
            for back in (0, 1):
                day = (now - timedelta(days=back)).date()
                if not self.slot_runs(sl, day, plans):          # its day plan runs that day (weekday / special date) and its own days
                    continue
                due = datetime(day.year, day.month, day.day, hh, mm) + timedelta(seconds=sl.get("delay_s", sl["delay"] * 60) if sl["kind"] in SLOT_DELAYED else 0)
                if sl.get("photo"):         # 📷 the message waits for the picture (Boss: "after 30 s take a snapshot, send it with the message")
                    due += timedelta(seconds=sl.get("photo_delay_s", 30))
                key = "%s slot %s %s" % (day, sl["id"], sl["time"])
                if due <= now < due + timedelta(seconds=90) and key not in self.done:     # to the second ("check after 30 s")
                    self.done.add(key)
                    threading.Thread(target=self._slot_quietly, args=(sl, key, False), daemon=True).start()
        for key, (when, sl) in list(self.slot_rechecks.items()):
            if time.time() >= when:
                self.slot_rechecks.pop(key, None)
                threading.Thread(target=self._slot_quietly, args=(sl, key, True), daemon=True).start()

    def _opencheck_quietly(self, recheck):
        try:
            self.send_opening_check(recheck)
        except Exception as exc:     # never let the check stop the notifier
            safe_print("! opening check:", exc)

    # ----- the post-show report as a file (Telegram document / email attachment) -----
    def report_summary(self, data):
        t0, t1 = data["from"], data["to"]
        multi = datetime.fromtimestamp(t0).date() != datetime.fromtimestamp(t1).date()
        when = lambda ts: datetime.fromtimestamp(ts).strftime("%a %d %b %H:%M" if multi else "%H:%M")
        inc = data["incidents"]
        drops = [i for i in inc if i["kind"] == "offline"]
        sig = [i for i in inc if i["kind"] == "no signal"]
        longest = max(((i["end"] or t1) - i["start"] for i in drops), default=0)
        av = data["availability"]
        lines = ["📋 <b>Show report</b> · %s → %s" % (datetime.fromtimestamp(t0).strftime("%a %d %b %H:%M"), when(t1))]
        if not data["samples"]:
            lines.append("Nothing was recorded in this time (Show Monitor wasn't running).")
            return "\n".join(lines)
        lines.append("Availability <b>%s</b> · %d device%s" % ("%.2f %%" % av if av is not None else "-", len(data["devices"]),
                                                           "" if len(data["devices"]) == 1 else "s"))
        if drops:
            lines.append("🔴 %d drop%s · downtime %s · longest %s" % (len(drops), "" if len(drops) == 1 else "s",
                                                                    _rep_dur(data["downtime"]), _rep_dur(longest)))
        if sig:
            lines.append("🟣 %d signal / audio / program issue%s" % (len(sig), "" if len(sig) == 1 else "s"))
        if inc:
            lines.append("")
            for i in inc[:8]:
                lines.append("• %s %s: %s %s%s" % (when(i["start"]), _h(i["name"]), i["kind"], _rep_dur((i["end"] or t1) - i["start"]),
                                                  "" if i["end"] else " (not back)"))
            if len(inc) > 8:
                lines.append("… +%d more in the file" % (len(inc) - 8))
        else:
            lines.append("✅ Nothing went offline, no signal lost.")
        if data.get("maint"):
            lines.append("🔧 Maintenance: %d note%s in the report" % (len(data["maint"]), "" if len(data["maint"]) == 1 else "s"))
        if data.get("notes"):
            lines.append("⚠️ %d warning%s (hot PCs, port errors...)" % (len(data["notes"]), "" if len(data["notes"]) == 1 else "s"))
        return "\n".join(lines)

    def send_report(self, t0, t1, force=False, chats=None):
        """Summary + the full report file to Telegram and email (ntfy: the summary). Returns {channel: "ok" / error}."""
        hist = self.m.history
        if hist is None:
            raise ValueError("History isn't running.")
        cfg = self.cfg()
        if not force and not cfg.get("enabled"):
            return {}
        data = hist.report_data(t0, t1)
        name = re.sub(r"[^\w -]+", "", self.site()).strip()[:60] or "Show"
        stem = "Show report - %s - %s" % (name, datetime.fromtimestamp(t1).strftime("%Y-%m-%d %H%M"))
        try:                     # a PDF opens straight away on any phone (Boss); the HTML page only if no PDF could be made
            page, how = report_pdf(data)
            fname, ftype, opened = stem + ".pdf", "application/pdf", "The full report is attached as a PDF."
        except Exception as exc:
            safe_print("report PDF: %s" % exc)
            page, fname, ftype = report_html(data).encode("utf-8"), stem + ".html", "text/html"
            opened = "The full report is attached: open it in a browser, then print it or save it as PDF."
        text = "<b>%s</b>\n%s" % (_h(self.site()), self.report_summary(data))
        results = {}
        targets = chats if chats is not None else [c.strip() for c in (cfg.get("telegram_chats") or "").split(",") if c.strip()]
        if cfg.get("telegram_token") and targets:
            errs = []
            for chat in targets:
                try:
                    telegram_document(cfg["telegram_token"], chat, fname, page, text[:1000], ftype)
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    self._retry_later("telegram", lambda first, chat=chat: telegram_document(
                        self.cfg()["telegram_token"], chat, fname, page, ("(Sent late: the try at %s failed.)\n" % first + text)[:1000], ftype))
            results["telegram"] = "; ".join(errs) or "ok"
        if chats is None and cfg.get("ntfy_topic"):
            try:
                self.ntfy_publish(cfg, "Show report", _plain(text))
                results["ntfy"] = "ok"
            except ValueError as exc:
                results["ntfy"] = str(exc)
        if chats is None and cfg.get("email_enabled"):
            try:
                rsubj = "[Show Monitor] %s: show report" % " ".join(re.sub(r"[^\w\s:/()+,.'-]", " ", self.site()).split())
                rbody = _plain(text) + "\n\n" + opened + "\n\n" + self.dashboard_line()
                send_email(cfg, rsubj, rbody, [(fname, page, ftype)])
                results["email"] = "ok"
            except ValueError as exc:
                results["email"] = str(exc)
                self._retry_later("email", lambda first: send_email(self.cfg(), rsubj, "(Sent late: the try at %s failed.)\n\n" % first + rbody,
                                                                    [(fname, page, ftype)]))
        stamp = datetime.now().strftime("%H:%M")
        for ch, res in results.items():
            self.status[ch] = "%s %s" % (stamp, "report sent" if res == "ok" else res)
        return results

    # ----- main loop: batches, startup message, heartbeat, report, schedule -----
    def _loop(self):
        while True:
            time.sleep(1)
            try:
                self._release_held()
                self._run_retries()
                self._flush()
                cfg = self.cfg()
                now = time.time()
                if not self.startup_sent and now - self.started > STARTUP_MSG_S:
                    self.startup_sent = True
                    info = getattr(self.m, "restart_info", None)     # why it (re)started: update / restart / reboot / power trip...
                    head = restart_text(info) if info else "▶️ <b>Show Monitor started</b>"
                    if info and info["kind"] != "first":
                        with self.m.lock:
                            self.m.add_event("INFO", None, "Show Monitor started: " + _plain(head).replace("\n", " · "))
                    if cfg.get("enabled"):
                        self.notify(head + "\n\n" + self.status_text("Status"), "started: " + _plain(head.split("\n")[0]))
                if cfg.get("heartbeat_url") and now >= self.next_heartbeat:
                    self.next_heartbeat = now + cfg.get("heartbeat_minutes", 5) * 60
                    self.heartbeat(cfg)
                self._timed(cfg)
            except Exception as exc:   # never let alerts stop
                safe_print("! notifier:", exc)

    def heartbeat(self, cfg=None):
        cfg = cfg or self.cfg()
        url = cfg.get("heartbeat_url")
        if not url:
            return "no watchdog URL set"
        try:
            opener = urllib.request.build_opener(urllib.request.HTTPSHandler(context=ssl.create_default_context()))
            with opener.open(urllib.request.Request(url, headers={"User-Agent": "ShowMonitor/" + APP_VERSION}), timeout=15) as resp:
                resp.read(200)
            self.status["heartbeat"] = datetime.now().strftime("%H:%M") + " ok"
            return "ok"
        except Exception as exc:
            self.status["heartbeat"] = datetime.now().strftime("%H:%M") + " failed: %s" % str(exc)[:120]
            return str(exc)[:200]

    def _timed(self, cfg):
        now = datetime.now()
        hhmm, day = now.strftime("%H:%M"), now.strftime("%Y-%m-%d")
        if cfg.get("report_enabled") and cfg.get("enabled"):
            for t in parse_times(cfg.get("report_times") or ""):
                key = "%s %s report" % (day, t)
                if t == hhmm and key not in self.done:
                    self.done.add(key)
                    self.notify(self.status_text("Daily report"), "daily report")
        if cfg.get("showreport_enabled") and cfg.get("enabled") and cfg.get("showreport_time") == hhmm:
            key = "%s %s showreport" % (day, hhmm)
            if key not in self.done:
                self.done.add(key)
                end = time.time()
                threading.Thread(target=self._send_report_quietly, args=(end - cfg.get("showreport_hours", 24) * 3600, end), daemon=True).start()
        self._slots_tick(cfg)
        with self.m.lock:
            entries = [dict(e) for e in self.m.schedule]
        for e in entries:
            key = "%s %s %s" % (day, e["time"], e["id"])
            if e["enabled"] and e["time"] == hhmm and now.weekday() in e["days"] and key not in self.done:
                self.done.add(key)
                threading.Thread(target=self.run_schedule, args=(e,), daemon=True).start()
        if len(self.done) > 500:
            self.done = set(k for k in self.done if k.startswith(day))

    def _send_report_quietly(self, t0, t1):
        try:
            self.send_report(t0, t1)
        except Exception as exc:     # never let the report stop the notifier
            safe_print("! show report:", exc)

    def schedule_targets(self, target):
        with self.m.lock:
            devs = [d for d in self.m.devices if d.get("enabled", True)]
        if target == "critical":
            devs = [d for d in devs if d.get("critical")]
        elif target.startswith("group:"):
            devs = [d for d in devs if d.get("group") == target[6:]]
        elif target.startswith("devices:"):
            ids = target[8:].split(",")
            devs = sorted((d for d in devs if d["id"] in ids), key=lambda d: ids.index(d["id"]))
        return devs

    def schedule_what(self, target, devs=None):
        if target == "all":
            return "everything"
        if target == "critical":
            return "critical devices"
        if target.startswith("devices:"):
            names = [d["name"] for d in (devs if devs is not None else self.schedule_targets(target))]
            if not names:
                return "the chosen devices"
            return ", ".join(names[:3]) + (" +%d more" % (len(names) - 3) if len(names) > 3 else "")
        return target[6:]

    def run_schedule(self, entry, manual=False):
        devs = self.schedule_targets(entry["target"])
        on = entry["action"] == "on"
        what = self.schedule_what(entry["target"], devs)
        if not devs:
            return {"ok": 0, "failed": [], "message": "no devices in %s" % what}
        results = self.m.bulk_power([d["id"] for d in devs], on)
        failed = [(d, results.get(d["id"]) or {}) for d in devs if not (results.get(d["id"]) or {}).get("ok")]
        msg = "schedule%s: power %s %s - %d ok, %d failed" % (" (run by hand)" if manual else "", "on" if on else "off", what,
                                                             len(devs) - len(failed), len(failed))
        with self.m.lock:
            self.m.add_event("INFO", None, msg)
        cfg = self.cfg()
        if cfg.get("send_schedule") or failed:
            lines = ["⏰ <b>Schedule</b> %s: power %s <b>%s</b> (%d device%s)" % ("run by hand" if manual else entry["time"], "ON" if on else "OFF",
                                                                                _h(what), len(devs), "" if len(devs) == 1 else "s")]
            lines += ["❌ %s (%s): %s" % (_h(d["name"]), _h(d["host"]), _h(r.get("message", ""))) for d, r in failed[:20]]
            if not failed:
                lines.append("✅ all done")
            self.notify("\n".join(lines), "schedule power %s %s" % ("on" if on else "off", what), level="schedule")
        return {"ok": len(devs) - len(failed), "failed": [d["name"] for d, _ in failed], "message": msg}

    # ----- Telegram bot: /status from anywhere, no VPN needed -----
    def _telegram_poll(self):
        backoff = 5
        while True:
            token = self.cfg().get("telegram_token")
            if not token:
                time.sleep(5)
                continue
            if token != self.poll_token:
                self.poll_token, self.offset = token, 0
            try:
                updates = telegram_call(token, "getUpdates", {"offset": self.offset, "timeout": 25,
                                                              "allowed_updates": ["message", "channel_post"]}, timeout=40) or []
                backoff = 5
            except ValueError as exc:
                self.status["telegram_bot"] = str(exc)[:160]
                time.sleep(backoff)
                backoff = min(120, backoff * 2)
                continue
            for upd in updates:
                self.offset = max(self.offset, int(upd.get("update_id", 0)) + 1)
                msg = upd.get("message") or upd.get("channel_post") or {}
                chat = msg.get("chat") or {}
                if not chat.get("id"):
                    continue
                cid = str(chat["id"])
                name = chat.get("title") or " ".join(x for x in (chat.get("first_name"), chat.get("last_name")) if x) or chat.get("username") or cid
                self.chats_seen[cid] = {"id": cid, "name": name, "type": chat.get("type", ""), "at": time.time()}
                if msg.get("date") and msg["date"] < time.time() - 120:
                    continue        # old command that waited while Show Monitor was off: don't replay it
                try:
                    self._command(token, cid, (msg.get("text") or "").strip())
                except ValueError as exc:
                    self.status["telegram_bot"] = str(exc)[:160]

    def _command(self, token, cid, text):
        if not text.startswith("/"):
            return
        cmd, _, arg = text.partition(" ")
        cmd = cmd.split("@")[0].lower()
        allowed = cid in [c.strip() for c in self.cfg().get("telegram_chats", "").split(",")]
        say = lambda t: telegram_call(token, "sendMessage", {"chat_id": cid, "text": t[:4000], "parse_mode": "HTML",
                                                             "disable_web_page_preview": True})
        if not allowed:
            with self.m.lock:
                cl = dict(self.m.client)
            if cid in [c.strip() for c in str(cl.get("telegram") or "").split(",")]:     # the client's chat: show times only, no commands
                say("👋 This chat gets the show times from <b>%s</b> (show start, show end). Nothing else is needed here." % _h(cl.get("title") or self.site()))
                return
            say("👋 This is the Show Monitor bot for <b>%s</b>.\nThis chat isn't on the alert list yet. Chat ID: <code>%s</code>\n"
                "Add it in Show Monitor → 🔔 Alerts, or press <b>Find my chat</b> there." % (_h(self.site()), cid))
            return
        if cmd in ("/status", "/start"):
            say(self.status_text())
        elif cmd == "/check":
            say(self.opening_check()["text"])
        elif cmd == "/problems":
            p = self.problem_lines()
            say("\n".join(p) if p else "✅ No problems right now.")
        elif cmd == "/mute":
            minutes = int(arg) if arg.strip().isdigit() else 60
            self.mute(minutes)
            say("🔕 Alerts muted for %d min (until %s). /unmute to turn them back on." %
                (minutes, datetime.fromtimestamp(time.time() + minutes * 60).strftime("%H:%M")))
        elif cmd == "/unmute":
            self.mute(0)
        elif cmd == "/report":
            hours = min(72, max(1, int(arg))) if arg.strip().isdigit() else 24
            say("📋 Making the report for the last %d hour%s…" % (hours, "" if hours == 1 else "s"))
            res = self.send_report(time.time() - hours * 3600, time.time(), force=True, chats=[cid])
            if res.get("telegram") != "ok":
                say("Couldn't send the report: %s" % _h(res.get("telegram") or "no Telegram bot set"))
        else:
            say("Commands:\n/status - what's online, what's not\n/problems - only the problems\n/check - the opening check now (ready or not)\n/report - the show report (file) for the last 24 h, /report 6 = last 6 h\n"
                "/mute 60 - no alerts for 60 minutes (maintenance)\n/unmute - alerts back on")


class QuietServer(ThreadingHTTPServer):
    daemon_threads = True
    request_queue_size = 128     # the default (5) refuses connections when phones, cameras and agents all arrive at once

    def server_bind(self):
        # Windows lets a second program take the same port when SO_REUSEADDR is on (Python's default): a new copy then
        # "starts" fine while the old one keeps answering the browser. Take the port for ourselves only.
        if IS_WINDOWS and hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.allow_reuse_address = False
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        ThreadingHTTPServer.server_bind(self)

    def handle_error(self, request, client_address):
        if isinstance(sys.exc_info()[1], (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, socket.timeout)):
            return   # a browser closed a picture / page early: normal, not worth a traceback
        ThreadingHTTPServer.handle_error(self, request, client_address)


def make_handler(monitor, options, scanner, cams=None, notifier=None, ptz=None, audio=None, stats=None, switches=None, matrix=None,
                 inventory=None, live=None):
    cams = cams or CameraHub(monitor)
    live = live or LiveHub(monitor)
    notifier = notifier or Notifier(monitor, options.port)
    ptz = ptz or PtzHub(monitor)
    audio = audio or AudioHub(monitor)
    stats = stats or StatsHub(monitor)
    switches = switches or SwitchHub(monitor)
    plans = FloorPlans(monitor)

    class Handler(BaseHTTPRequestHandler):
        server_version = "ShowMonitor/" + APP_VERSION

        def log_message(self, fmt, *args):  # keep the console clean
            pass

        # ----- helpers -----
        def client_is_local(self):
            try:
                return ipaddress.ip_address(self.client_address[0]).is_loopback
            except ValueError:
                return False

        def phone_token(self):
            for part in (self.headers.get("Cookie") or "").split(";"):
                key, _, value = part.strip().partition("=")
                if key == "sm_phone":
                    return value.strip()
            return ""

        def phone_ok(self):
            if not hasattr(self, "_phone_ok"):
                self._phone_ok = monitor.phone_check(self.phone_token())
            return self._phone_ok

        def can_control(self):
            """Power, inputs, buttons: the laptop, or a phone signed in with the PIN."""
            return options.allow_remote_edit or self.client_is_local() or self.phone_ok()

        def can_edit(self):
            """Adding / changing devices: the laptop, or PIN phones if that's allowed in Settings."""
            return options.allow_remote_edit or self.client_is_local() or (self.phone_ok() and monitor.phone.get("can_edit"))

        def send_body(self, code, body, ctype="application/json; charset=utf-8", extra=None):
            if isinstance(body, str):
                body = body.encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            if "Cache-Control" not in (extra or {}):
                self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            for k, v in (extra or {}).items():
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def send_json(self, code, obj, extra=None):
            self.send_body(code, json.dumps(obj, ensure_ascii=False), extra=extra)

        def read_json(self):
            length = int(self.headers.get("Content-Length") or 0)
            if length > 2 * 1024 * 1024:
                raise ValidationError("Request too large.")
            raw = self.rfile.read(length) if length else b"{}"
            try:
                data = json.loads(raw.decode("utf-8") or "{}")
            except ValueError:
                raise ValidationError("Invalid JSON.")
            if not isinstance(data, dict):
                raise ValidationError("Invalid request.")
            return data

        def forbid_if_cannot_control(self):
            if not self.can_control():
                self.send_json(403, {"error": "View-only: unlock phone control with the PIN first."})
                return True
            return False

        def forbid_if_readonly(self):
            if not self.can_edit():
                self.send_json(403, {"error": "View-only: edit devices on the show laptop."})
                return True
            return False

        def live_video(self, dev_id):
            """The camera's H.264 as one endless fragmented MP4 (Media Source Extensions in the page)."""
            q = "sd" if dict(parse_qsl(urlparse(self.path).query)).get("q") == "sd" else "hd"
            f, err = live.feed(dev_id, q)
            if f is None:
                self.send_json(err[0], {"error": err[1]})
                return
            with f.cond:
                f.viewers += 1      # counts while waiting for the first video too (the idle clean-up must not stop it)
            try:
                with f.cond:
                    f.cond.wait_for(lambda: f.init is not None or f.closed, 18)    # ffmpeg gives up after 15 s: say why
                    init, codec = f.init, f.codec
                if f.unsupported:
                    live.refuse(dev_id, f.quality, f)
                    self.send_json(415, {"error": f.error})
                    return
                if init is None:
                    self.send_json(503, {"error": f.error or "no video from the camera yet"})
                    return
                self.send_response(200)
                self.send_header("Content-Type", "video/mp4")
                self.send_header("X-Codec", codec)
                self.send_header("X-Size", f.size)
                self.send_header("X-Quality", f.quality)
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                try:
                    self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)   # send each 0.1 s piece at once
                except OSError:
                    pass
                self.wfile.write(init)
                with f.cond:     # start at the last keyframe; if the camera went quiet, wait for new video instead
                    seq = f.seq if time.time() - f.last_data > 3 else 0
                while True:
                    with f.cond:
                        f.cond.wait_for(lambda: f.seq > seq or f.closed, 5)
                        # a screen that fell behind (slow link) skips to the newest keyframe group by itself
                        new = [x for x in f.frags if x[0] > seq]
                        closed = f.closed
                        f.last_view = time.time()
                    if new:
                        self.wfile.write(b"".join(x[1] for x in new))
                        seq = new[-1][0]
                    elif closed:
                        break
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            finally:
                with f.cond:
                    f.viewers -= 1
                f.last_view = time.time()

        def camera(self, dev_id, what):
            if what == "status":
                self.send_json(200, cams.status(dev_id))
                return
            query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
            feed = cams.feed(dev_id, "sd" if query.get("q") == "sd" else "hd")
            if feed is None:
                self.send_json(404, {"error": "No camera view set up for this device."})
                return
            if what == "frame.jpg":
                # ?after=N waits (up to 5 s) for a picture newer than N, so a viewer gets each new frame once
                try:
                    after = int(query.get("after", "-1"))
                except ValueError:
                    after = -1
                deadline = time.time() + 5
                with feed.cond:
                    while not feed.closed and time.time() < deadline and (feed.frame is None or feed.seq <= after
                                                                          or time.time() - feed.frame_at > 6):
                        if feed.error and feed.frame is None and time.time() > deadline - 3:
                            break
                        feed.cond.wait(0.5)
                        feed.last_view = time.time()
                    frame, seq, fresh = feed.frame, feed.seq, feed.frame_at and time.time() - feed.frame_at <= 6
                if frame is None or (after >= 0 and (seq <= after or not fresh)):
                    self.send_json(503, {"error": feed.error or "waiting for the first picture…", "seq": seq})
                    return
                self.send_body(200, frame, "image/jpeg", {"X-Seq": str(seq), "X-Fresh": "1" if fresh else "0"})
                return
            # what == "stream": plain MJPEG, e.g. for VLC, OBS (browser/media source) or a second screen
            try:
                self.send_response(200)
                self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=smframe")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Connection", "close")
                self.end_headers()
                seq = -1
                while True:
                    if feed.closed:       # camera settings changed: carry on with the new feed
                        feed, seq = cams.feed(dev_id), -1
                        if feed is None:
                            break
                    feed.touch()
                    with feed.cond:
                        if feed.seq <= seq and not feed.closed:
                            feed.cond.wait(5)
                        frame, new_seq = feed.frame, feed.seq
                    if frame is None or new_seq <= seq:
                        continue
                    seq = new_seq
                    self.wfile.write(b"--smframe\r\nContent-Type: image/jpeg\r\nContent-Length: %d\r\n\r\n" % len(frame))
                    self.wfile.write(frame)
                    self.wfile.write(b"\r\n")
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass

        def needs_pin(self, path, data):
            """The actions that change the show (power, input, picture mute on, buttons, matrix routing): the PIN when it's asked."""
            if path == "/api/devices/bulk-power":
                return True
            action = path.split("/")[4]
            if action in ("power", "input", "button"):
                return True
            if action == "avmute":
                return bool(data.get("on"))
            if action == "matrix":
                return data.get("action") in ("route", "recall")
            return False

        def pin_refused(self, data):
            """True (and a 403 sent) when the PIN is asked and missing / wrong."""
            why = monitor.action_pin(data.get("pin"), self.client_address[0])
            if why:
                self.send_json(403, {"error": why, "need_pin": True})
                return True
            return False

        def control(self, path):
            data = self.read_json()
            if self.needs_pin(path, data) and self.pin_refused(data):
                return
            if path == "/api/devices/bulk-power":
                self.send_json(200, {"ok": True, "results": monitor.bulk_power(data.get("ids") or [], bool(data.get("on")))})
                return
            dev_id, action = path.split("/")[3], path.split("/")[4]
            try:
                if action == "power":
                    ok, msg = monitor.power(dev_id, bool(data.get("on")))
                elif action == "input":
                    ok, msg = monitor.set_input(dev_id, data.get("code"))
                elif action == "avmute":
                    ok, msg = monitor.set_mute(dev_id, bool(data.get("on")))
                elif action == "ptz":
                    if data.get("action") == "preset" and data.get("store") and not self.can_edit():
                        self.send_json(403, {"error": "Presets are stored from the show laptop."})
                        return
                    ok, msg = ptz.command(dev_id, data)
                elif action == "matrix":
                    ok, msg = matrix.command(dev_id, data, self.can_edit())
                else:
                    ok, msg = monitor.press_button(dev_id, data.get("index"))
                self.send_json(200, {"ok": ok, "message": msg})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})

        # ----- routes -----
        def do_GET(self):
            path = urlparse(self.path).path
            if path in ("/", "/index.html"):
                html, source = load_dashboard()
                if html is None:
                    self.send_body(500, "Show Monitor: dashboard page %s" % source, "text/plain; charset=utf-8")
                else:
                    self.send_body(200, html, "text/html; charset=utf-8")
                return
            m = re.match(r"^/(?:icon-(180|192|512)\.png|apple-touch-icon(?:-precomposed)?\.png)$", path)
            if m:
                self.send_body(200, base64.b64decode("".join(ICONS_B64[int(m.group(1) or 180)])), "image/png",
                               {"Cache-Control": "max-age=86400"})
                return
            if path == "/manifest.webmanifest":
                self.send_body(200, web_manifest(monitor.show_name), "application/manifest+json")
                return
            if path == "/api/state":
                if not self.client_is_local():
                    VIEWERS[self.client_address[0]] = {"ua": (self.headers.get("User-Agent") or "")[:300], "seen": now_ts()}
                snap = monitor.snapshot()
                snap["can_edit"] = self.can_edit()
                snap["can_control"] = self.can_control()
                local = self.client_is_local() or options.allow_remote_edit
                snap["phone"] = {"pin_set": bool(monitor.phone["pin_hash"]), "signed_in": self.phone_ok() and not self.client_is_local(),
                                 "pin_can_edit": bool(monitor.phone.get("can_edit")), "is_laptop": local,
                                 "pin_actions_on": bool(monitor.phone.get("pin_actions", True)),
                                 "pin_actions": bool(monitor.phone["pin_hash"] and monitor.phone.get("pin_actions", True)),
                                 "phones": len(monitor.phone["tokens"]) if local else None}
                ips = local_ipv4_addresses()
                snap["lan_urls"] = ["http://%s:%d" % (ip, options.port) for ip in ips] \
                    if options.host not in ("127.0.0.1", "localhost") else []
                snap["new_devices"] = scanner.new_devices_list()
                for d in snap["devices"]:
                    if d.get("cam_mode", "none") != "none":
                        d["cam"] = cams.status(d["id"])
                    if d.get("snmp", "off") != "off":
                        d["switch"] = switches.summary(d["id"])
                    if d.get("matrix", "none") != "none" and matrix is not None:
                        d["matrix_info"] = matrix.summary(d)
                    d["switch_port"] = switches.where(d["id"])
                if inventory is not None:
                    tags = inventory.asset_tags(snap["devices"])
                    for d in snap["devices"]:
                        d["asset"] = tags.get(d["id"])
                snap["ffmpeg"] = ffmpeg_available()
                snap["pdf_maker"] = os.path.basename(pdf_browser()) or "built-in"   # what makes the report PDF here
                with monitor.lock:
                    al = dict(monitor.alerts)
                    snap["schedule"] = [dict(e) for e in monitor.schedule]
                for key in ALERT_SECRETS:
                    al["has_" + key] = bool(al.pop(key, ""))
                al["muted"] = al.get("mute_until", 0) > time.time()
                al["status"] = dict(notifier.status)
                snap["alerts"] = al if self.can_edit() else {"enabled": al["enabled"], "muted": al["muted"], "mute_until": al["mute_until"]}
                if self.can_edit():      # the show slots + the client's addresses: only for screens that may change them
                    with monitor.lock:
                        snap["slots"] = [dict(x) for x in monitor.slots]
                        snap["client"] = dict(monitor.client)
                        snap["slot_plans"] = json.loads(json.dumps(monitor.slot_plans))
                    today = datetime.now().date()
                    pid = notifier.plan_for(today, snap["slot_plans"])
                    snap["slot_today"] = {"date": today.isoformat(), "plan": pid,
                                          "name": next((x["name"] for x in snap["slot_plans"]["plans"] if x["id"] == pid), "")}
                try:
                    snap["today"] = notifier.today_slots()
                except Exception:
                    snap["today"] = []
                offset = -(time.altzone if time.localtime().tm_isdst > 0 else time.timezone)
                snap["clock"] = {"time": datetime.now().strftime("%H:%M"), "day": datetime.now().weekday(),
                                 "tz": time.strftime("%Z"), "utc_offset_min": offset // 60}
                if local:      # where updates come from is set on the show laptop only
                    with monitor.lock:
                        upd = dict(monitor.updates)
                    snap["update"] = {"auto": upd["auto"], "repo": upd["repo"], "built_in": UPDATE_REPO, "has_token": bool(upd["token"]),
                                      "status": UPDATE_STATUS["text"], "at": UPDATE_STATUS["at"], "exe": FROZEN}
                snap["show"] = {"file": monitor.current_show}
                snap["admin"] = {"set": bool(monitor.admin["hash"]), "mode": run_mode()}
                if local:
                    snap["app"] = bool(os.environ.get("SHOWMON_LAUNCHER"))     # the Windows app (its window, its tray)
                snap["floorplans"] = plans.token()
                snap["local_subnets"] = [n["scan"] for n in cached_networks() if n["scan"]] or \
                    [ip.rsplit(".", 1)[0] + ".0/24" for ip in ips]
                self.send_json(200, snap)
                return
            if path in ("/api/inventory", "/api/inventory.csv", "/inventory/packing") and inventory is not None:
                if not self.can_control():   # serials, MACs, where the gear is: laptop or a PIN phone only
                    if path == "/api/inventory":
                        self.send_json(403, {"error": "View-only: unlock with the phone PIN to see the inventory."})
                    else:
                        self.send_body(403, "View-only: unlock with the phone PIN to see the inventory.", "text/plain; charset=utf-8")
                    return
                if path == "/api/inventory":
                    st = inventory.state()
                    st["can_edit"], st["can_control"] = self.can_edit(), self.can_control()
                    self.send_json(200, st)
                elif path == "/api/inventory.csv":
                    self.send_body(200, "\ufeff" + inventory.export_csv(), "text/csv; charset=utf-8",
                                   {"Content-Disposition": 'attachment; filename="inventory.csv"'})
                else:
                    q = dict(parse_qsl(urlparse(self.path).query))
                    self.send_body(200, packing_html(inventory, q.get("show")), "text/html; charset=utf-8")
                return
            if path == "/api/floorplans":     # the open show's floor plans (any screen may look, like the cards)
                self.send_json(200, dict(plans.get(), can_edit=self.can_edit()))
                return
            if path.startswith("/api/floorplans/img/"):
                got = plans.image(path.rsplit("/", 1)[-1])
                if got is None:
                    self.send_json(404, {"error": "No such floor plan picture."})
                else:          # named by its content, so it never changes
                    self.send_body(200, got[0], got[1], {"Cache-Control": "max-age=31536000, immutable"})
                return
            if path in ("/api/history", "/report", "/report.pdf"):   # graphs and the post-show report (viewing is fine from any screen)
                q = dict(parse_qsl(urlparse(self.path).query))
                hist = monitor.history
                if hist is None:
                    self.send_json(503, {"error": "History isn't running."})
                    return
                try:
                    if path == "/report":
                        t0, t1 = hist._range(q)
                        self.send_body(200, report_html(hist.report_data(t0, t1, q.get("all") != "1")), "text/html; charset=utf-8")
                    elif path == "/report.pdf":
                        t0, t1 = hist._range(q)
                        pdf, how = report_pdf(hist.report_data(t0, t1, q.get("all") != "1"))
                        name = re.sub(r"[^\w -]+", "", monitor.show_name or "Show").strip()[:60] or "Show"
                        self.send_body(200, pdf, "application/pdf", {
                            "Content-Disposition": 'attachment; filename="Show report - %s - %s.pdf"' % (name, datetime.fromtimestamp(t1).strftime("%Y-%m-%d %H%M")),
                            "X-Made-By": how.split(" ")[0]})
                    elif q.get("id"):
                        self.send_json(200, hist.device(q["id"], q))
                    else:
                        self.send_json(200, hist.overview(q))
                except ValidationError as exc:
                    if path in ("/report", "/report.pdf"):
                        self.send_body(400, "Show Monitor report: %s" % exc, "text/plain; charset=utf-8")
                    else:
                        self.send_json(400, {"error": str(exc)})
                return
            m = re.match(r"^/api/matrix/([^/]+)$", path)
            if m:   # routing of a video matrix (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if dev is None or dev.get("matrix", "none") == "none" or matrix is None:
                    self.send_json(404, {"error": "This device isn't set up as a video matrix."})
                else:
                    self.send_json(200, matrix.detail(dev))
                return
            m = re.match(r"^/api/switch/([^/]+)$", path)
            if m:   # all ports of a switch for the Ports view (viewing is fine from any screen)
                det = switches.detail(m.group(1))
                if det is None:
                    self.send_json(404, {"error": "No port readings for this device yet (is SNMP on for it?)."})
                else:
                    self.send_json(200, det)
                return
            m = re.match(r"^/agent/(windows|python)$", path)
            if m:   # signed agent for agents that update themselves (they verify the signature, so no login needed)
                bundle = agent_bundle()
                if not bundle or m.group(1) not in bundle:
                    self.send_json(404, {"error": "No signed agents in this Show Monitor."})
                else:
                    self.send_json(200, bundle[m.group(1)])
                return
            m = re.match(r"^/api/audio/([^/]+)$", path)
            if m:   # live levels for the audio big view (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if not dev or (dev.get("audio_src") or "none") == "none":
                    self.send_json(404, {"error": "No audio levels set up for this device."})
                    return
                rdr = audio.reader(dev.get("audio_host") or dev["host"], dev.get("audio_port"), create=False)
                rt = monitor.runtime.get(dev["id"])
                self.send_json(200, {"live": bool(rdr and rdr.live()), "points": audio.points(dev, rdr),
                                     "states": {p["key"]: p.get("state") for p in (rt.aud_points if rt else [])},
                                     "silence_db": dev.get("audio_silence_db"), "loud_db": dev.get("audio_loud_db"),
                                     "error": (rdr.error if rdr else "") or ""})
                return
            if path in ("/api/shows", "/api/shows/export"):
                if self.forbid_if_readonly():
                    return
                if path == "/api/shows":
                    with monitor.lock:
                        self.send_json(200, {"current": monitor.current_show, "show_name": monitor.show_name,
                                             "devices": len(monitor.devices), "shows": monitor.list_shows(),
                                             "connections": [dict(c) for c in monitor.connections]})
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                try:
                    data = monitor.export_show(unquote(query.get("file", "")) or None)
                except ValidationError as exc:
                    self.send_json(400, {"error": str(exc)})
                    return
                fname = re.sub(r"[^\w-]+", "-", data.get("show_name") or "show").strip("-") or "show"
                self.send_body(200, json.dumps(data, indent=2, ensure_ascii=False), "application/json; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s.showmonitor.json"' % fname})
                return
            if path == "/api/agent-check":
                if self.forbid_if_readonly():
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                host = unquote(query.get("host", "")).strip()
                if not host or " " in host:
                    self.send_json(400, {"error": "Enter the computer's IP address first."})
                    return
                self.send_json(200, stats.probe_now(host, query.get("port") or AGENT_PORT))
                return
            if path == "/api/audio-scan":
                if self.forbid_if_readonly():
                    return
                from urllib.parse import unquote
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                host = unquote(query.get("host", "")).strip()
                if not host or " " in host:
                    self.send_json(400, {"error": "Enter the mixer's IP address first."})
                    return
                try:
                    port = int(query.get("port") or X32_PORT)
                except ValueError:
                    port = X32_PORT
                self.send_json(200, audio.scan(host, port))
                return
            m = re.match(r"^/api/cam/([^/]+)/live\.mp4$", path)
            if m:   # live video: like the pictures, any screen may watch
                self.live_video(m.group(1))
                return
            m = re.match(r"^/api/cam/([^/]+)/(frame\.jpg|stream|status)$", path)
            if m:   # camera pictures: viewing is fine from any screen (read-only)
                self.camera(m.group(1), m.group(2))
                return
            if path == "/api/alerts/chats":
                if self.forbid_if_readonly():
                    return
                self.send_json(200, {"chats": sorted(notifier.chats_seen.values(), key=lambda c: -c["at"]),
                                     "bot": notifier.status.get("telegram_bot", "")})
                return
            if path == "/api/ndi/sources":
                query = dict(p.split("=", 1) for p in (urlparse(self.path).query or "").split("&") if "=" in p)
                with monitor.lock:
                    hosts = [d["host"] for d in monitor.devices if d.get("cam_mode") == "ndi"]
                from urllib.parse import unquote
                hosts.append(unquote(query.get("host", "")))
                found = Ndi.sources(",".join(h for h in hosts if h), wait_ms=900)
                self.send_json(200, {"ok": found is not None, "error": Ndi.error if found is None else "",
                                     "version": Ndi.version, "sources": found or [], "ffmpeg": ffmpeg_available()})
                return
            if path == "/api/scan":
                self.send_json(200, scanner.status())
                return
            if path in ("/api/devices.csv", "/api/events.csv") and not self.can_control():
                # the device list (names, IPs, MACs, commands) and the log only for the laptop or a PIN phone
                self.send_body(403, "View-only: unlock with the phone PIN to download this.", "text/plain; charset=utf-8")
                return
            if path == "/api/devices.csv":
                name = "devices-%s.csv" % datetime.now().strftime("%Y%m%d-%H%M")
                self.send_body(200, "﻿" + monitor.export_devices_csv(), "text/csv; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s"' % name})
                return
            if path == "/api/events.csv":
                name = "show-log-%s.csv" % datetime.now().strftime("%Y%m%d-%H%M")
                self.send_body(200, "﻿" + monitor.export_events_csv(), "text/csv; charset=utf-8",
                               {"Content-Disposition": 'attachment; filename="%s"' % name})
                return
            self.send_json(404, {"error": "Not found"})

        def do_POST(self):
            path = urlparse(self.path).path
            try:
                # Restart / update from the page (any screen: the restart passkey is the lock, not the phone PIN)
                if path == "/api/admin/check":
                    self.send_json(200, update_available(options.config))
                    return
                if path == "/api/admin/restart":
                    data = self.read_json()
                    why = monitor._admin_try(data.get("key"), self.client_address[0])
                    if why:
                        self.send_json(403, {"error": why, "need_key": True})
                        return
                    upd = bool(data.get("update"))
                    if upd:
                        u = update_available(options.config)
                        if u["error"] or not u["newer"]:
                            self.send_json(400, {"error": "Nothing to update: " + (u["error"] or "v%s is the newest" % APP_VERSION) + "."})
                            return
                        open(os.path.join(BASE_DIR, ".update-now"), "w").close()
                    monitor.add_event("INFO", None, "restart from the dashboard (%s)%s" % (self.client_address[0], " to update to v%s" % u["latest"] if upd else ""))
                    self.server.quit_how = "restarted from the dashboard" + (" to update" if upd else "")
                    self.server.restart = True
                    self.send_json(200, {"ok": True, "mode": run_mode(), "update": upd})
                    threading.Timer(0.5, self.server.shutdown).start()
                    return
                if path == "/api/admin/key":
                    if self.forbid_if_readonly():
                        return
                    data = self.read_json()
                    monitor.set_admin_key(data.get("key"), data.get("current"), self.client_address[0])
                    self.send_json(200, {"ok": True})
                    return
                # the Windows .exe's tray icon: Quit = stop properly (it started us with a one-time token; nobody else knows it)
                if path == "/api/quit":
                    token = os.environ.get("SHOWMON_QUIT_TOKEN", "")
                    if not (token and self.client_is_local() and hmac.compare_digest(self.headers.get("X-Quit-Token", ""), token)):
                        self.send_json(403, {"error": "Not allowed."})
                        return
                    self.server.quit_how = "closed from the tray icon"
                    self.send_json(200, {"ok": True})
                    threading.Thread(target=self.server.shutdown, daemon=True).start()
                    return
                # Acknowledging silences the alarm for everyone, so it needs control (laptop or a PIN phone):
                # people who only look can't quiet the show laptop
                if path == "/api/ack":
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    monitor.ack(data.get("id"))
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/check-now":       # Refresh: check every device now (a round already running brings old results: wait for the next one)
                    want = monitor.round_count + (2 if monitor.round_busy else 1)
                    monitor.wake.set()
                    self.send_json(200, {"ok": True, "want": want})
                    return
                if path == "/api/phone/login":
                    token, why = monitor.phone_login(self.read_json().get("pin"), self.client_address[0],
                                                     self.headers.get("User-Agent") or "")
                    if not token:
                        self.send_json(403, {"error": why})
                    else:
                        self.send_json(200, {"ok": True}, {"Set-Cookie": "sm_phone=%s; Max-Age=31536000; Path=/; HttpOnly; SameSite=Strict" % token})
                    return
                if path == "/api/phone/logout":
                    monitor.phone_logout(self.phone_token())
                    self.send_json(200, {"ok": True}, {"Set-Cookie": "sm_phone=; Max-Age=0; Path=/; HttpOnly; SameSite=Strict"})
                    return
                if path == "/api/phone/settings":
                    if not (self.client_is_local() or options.allow_remote_edit):
                        self.send_json(403, {"error": "Phone control is set up on the show laptop."})
                        return
                    monitor.phone_settings(self.read_json())
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/inventory/move" and inventory is not None:     # crew with the PIN can check gear in / out
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    self.send_json(200, {"ok": True, "moved": inventory.move(data.get("ids") or [], data.get("status"), data.get("show"))})
                    return
                if path in ("/api/maintenance", "/api/maintenance/end"):
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    ids = data.get("ids") if isinstance(data.get("ids"), list) else None
                    if path.endswith("/end"):
                        self.send_json(200, {"ok": True, "count": monitor.end_maint(ids)})
                    else:
                        self.send_json(200, dict(monitor.start_maint(ids, data.get("minutes"), data.get("until"), data.get("note")), ok=True))
                    return
                if path == "/api/report/send":
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    try:
                        t0, t1 = History._range({k: data.get(k) for k in ("from", "to") if data.get(k) is not None})
                        res = notifier.send_report(t0, t1, force=True)
                    except (ValueError, ValidationError) as exc:
                        self.send_json(400, {"error": str(exc)})
                        return
                    if not res:
                        self.send_json(400, {"error": "Set up Telegram or email first (🔔 Alerts on the show laptop)."})
                    else:
                        self.send_json(200, {"ok": all(v == "ok" for v in res.values()), "results": res})
                    return
                if path == "/api/alerts/mute":
                    if self.forbid_if_cannot_control():
                        return
                    minutes = int(self.read_json().get("minutes") or 0)
                    notifier.mute(max(0, min(minutes, 7 * 24 * 60)))
                    self.send_json(200, {"ok": True})
                    return
                if path == "/api/devices/bulk-power" or (path.startswith("/api/devices/") and len(path.split("/")) == 5 and
                                                         path.split("/")[4] in ("power", "input", "avmute", "button", "ptz", "matrix")):
                    if self.forbid_if_cannot_control():
                        return
                    self.control(path)
                    return
                if path == "/api/pin/check":           # the page checks the PIN once before switching several projectors' inputs
                    if self.forbid_if_cannot_control():
                        return
                    data = self.read_json()
                    why = monitor.action_pin(data.get("pin"), self.client_address[0], unlock=bool(data.get("unlock")))
                    self.send_json(403 if why else 200, {"error": why, "need_pin": True} if why else {"ok": True})
                    return
                if self.forbid_if_readonly():
                    return
                if path == "/api/devices":
                    dev = monitor.add_device(self.read_json())
                    self.send_json(200, {"ok": True, "device": public_device(dev)})
                elif path == "/api/devices/bulk":
                    added, errors = monitor.add_devices(self.read_json().get("devices"))
                    if errors:
                        self.send_json(400, {"error": "Fix the highlighted rows - nothing was added yet.", "errors": errors})
                    else:
                        self.send_json(200, {"ok": True, "added": len(added)})
                elif path == "/api/devices/bulk-update":
                    data = self.read_json()
                    n = monitor.bulk_update(data.get("ids") or [], data.get("changes") or {})
                    self.send_json(200, {"ok": True, "updated": n})
                elif path == "/api/devices/bulk-delete":
                    n = monitor.bulk_delete(self.read_json().get("ids") or [])
                    self.send_json(200, {"ok": True, "removed": n})
                elif path == "/api/scan":
                    data = self.read_json()
                    self.send_json(200, scanner.start(data.get("target"), data.get("timeout_ms", 500),
                                                      mode=data.get("mode") or "range", listen=data.get("listen", True),
                                                      identify=data.get("identify", True)))
                elif path == "/api/groups":
                    monitor.set_groups(self.read_json().get("groups") or [])
                    self.send_json(200, {"ok": True})
                elif path == "/api/move":
                    data = self.read_json()
                    try:
                        monitor.move_device(str(data.get("id") or ""), data.get("group"), data.get("before"))
                        self.send_json(200, {"ok": True})
                    except KeyError:
                        self.send_json(404, {"error": "Device not found"})
                elif path == "/api/new-devices/dismiss":
                    n = scanner.dismiss(self.read_json().get("ips"))
                    self.send_json(200, {"ok": True, "dismissed": n})
                elif path == "/api/test-check":
                    self.send_json(200, monitor.test_check(self.read_json()))
                elif path == "/api/alerts":
                    data = self.read_json()
                    with monitor.lock:
                        new_alerts = clean_alerts(data, monitor.alerts)
                        check_client_team_overlap(monitor.client, new_alerts)
                        monitor.alerts = new_alerts
                    monitor.save()
                    self.send_json(200, {"ok": True})
                elif path == "/api/alerts/test":
                    data = self.read_json()
                    channel = data.get("channel")
                    if channel == "heartbeat":
                        res = notifier.heartbeat()
                        self.send_json(200, {"ok": res == "ok", "message": "watchdog pinged" if res == "ok" else res})
                    elif channel == "telegram":
                        cfg = notifier.cfg()
                        try:
                            bot = telegram_call(cfg["telegram_token"], "getMe")
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": "Telegram: %s" % exc})
                            return
                        if not cfg.get("telegram_chats"):
                            self.send_json(200, {"ok": False, "message": "Bot @%s works. Now send it a message from Telegram, then press Find my chat."
                                                 % bot.get("username", "?")})
                            return
                        res = notifier.notify("✅ Test from Show Monitor. Alerts will arrive here.\n\n" + notifier.status_text(), "test", force=True)
                        r = res.get("telegram", "")
                        self.send_json(200, {"ok": r == "ok", "message": ("Sent via @%s" % bot.get("username", "?")) if r == "ok" else r})
                    elif channel == "ntfy":
                        cfg = notifier.cfg()
                        if not cfg.get("ntfy_topic"):
                            self.send_json(200, {"ok": False, "message": "Set a topic first (press Random)."})
                            return
                        try:
                            notifier.ntfy_publish(cfg, "test", "✅ Test from Show Monitor. Alerts will arrive here.\n\n" +
                                                  _plain(notifier.status_text()), "ok")
                            self.send_json(200, {"ok": True, "message": "Sent to topic %s" % cfg["ntfy_topic"]})
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": str(exc)})
                    elif channel == "email":
                        try:
                            send_email(notifier.cfg(), "[Show Monitor] %s: test" % notifier.site(),
                                       "Test from Show Monitor. Alerts will arrive here.\n\n" + _plain(notifier.status_text()))
                            self.send_json(200, {"ok": True, "message": "Email sent"})
                        except ValueError as exc:
                            self.send_json(200, {"ok": False, "message": str(exc)})
                    else:
                        self.send_json(400, {"error": "Unknown channel"})
                elif path == "/api/schedule":
                    entries = clean_schedule(self.read_json().get("entries"))
                    with monitor.lock:
                        monitor.schedule = entries
                    monitor.save()
                    self.send_json(200, {"ok": True, "entries": entries})
                elif path == "/api/schedule/run":
                    data = self.read_json()
                    if self.pin_refused(data):
                        return
                    with monitor.lock:
                        entry = next((dict(e) for e in monitor.schedule if e["id"] == data.get("id")), None)
                    if entry is None:
                        entry = (clean_schedule([data.get("entry")]) or [None])[0] if data.get("entry") else None
                    if entry is None:
                        self.send_json(404, {"error": "Schedule line not found - save it first."})
                    else:
                        self.send_json(200, dict(notifier.run_schedule(entry, manual=True), ok=True))
                elif path == "/api/cam-test":
                    self.send_json(200, monitor.test_camera(self.read_json()))
                elif path == "/api/connections":      # the start screen: other Show Monitors (e.g. the Osaka Pi) to watch from here
                    data = self.read_json()
                    action = str(data.get("action") or "")
                    url = normalize_link(data.get("url"))
                    if action == "test":
                        self.send_json(200, dict(probe_link(url), url=url))
                        return
                    with monitor.lock:
                        conns = [c for c in monitor.connections if c["url"] != url]
                        old = next((c for c in monitor.connections if c["url"] == url), None)
                    if action == "delete":
                        with monitor.lock:
                            monitor.connections = conns
                        monitor.save()
                        self.send_json(200, {"ok": True})
                        return
                    if action not in ("save", "open"):
                        self.send_json(404, {"error": "Not found"})
                        return
                    if action == "open" and not self.client_is_local():
                        self.send_json(403, {"error": "Connections open on the show laptop itself."})
                        return
                    name = str(data.get("name") or (old or {}).get("name") or "").strip()[:60] or urlparse(url).hostname
                    with monitor.lock:
                        monitor.connections = clean_connections([{"name": name, "url": url, "last": now_ts()}] + conns)
                    monitor.save()
                    how = "saved"
                    if action == "open":
                        how = "browser"
                        if os.environ.get("SHOWMON_LAUNCHER"):      # the Windows app: its tray opens it in a window of its own
                            try:
                                with open(os.path.join(BASE_DIR, ".open"), "w", encoding="utf-8") as fh:
                                    json.dump({"url": url, "name": name, "t": now_ts()}, fh)
                                how = "window"
                            except OSError:
                                pass
                    self.send_json(200, {"ok": True, "url": url, "name": name, "how": how})
                elif path.startswith("/api/shows/"):
                    data, action = self.read_json(), path.rsplit("/", 1)[-1]
                    if action == "save-as":
                        self.send_json(200, {"ok": True, "file": monitor.save_show_as(data.get("name"))})
                    elif action == "open":
                        self.send_json(200, dict(monitor.open_show(str(data.get("file") or "")), ok=True))
                    elif action == "new":
                        self.send_json(200, dict(monitor.new_show(data.get("name"), str(data.get("from") or "")), ok=True))
                    elif action == "delete":
                        monitor.delete_show(str(data.get("file") or ""))
                        self.send_json(200, {"ok": True})
                    elif action == "rename":
                        monitor.rename_show(str(data.get("file") or ""), data.get("name"))
                        self.send_json(200, {"ok": True})
                    elif action == "import":
                        self.send_json(200, dict(monitor.import_show(data.get("data"), data.get("name") or ""), ok=True))
                    else:
                        self.send_json(404, {"error": "Not found"})
                elif path == "/api/updates":
                    if not (self.client_is_local() or options.allow_remote_edit):
                        self.send_json(403, {"error": "Updates are set up on the show laptop."})
                        return
                    data = self.read_json()
                    with monitor.lock:
                        monitor.updates = clean_updates(data, monitor.updates)
                    monitor.save()
                    self.send_json(200, {"ok": True})
                elif path == "/api/inventory" and inventory is not None:
                    self.send_json(200, {"ok": True, "item": inventory.save_item(self.read_json())})
                elif path == "/api/inventory/delete" and inventory is not None:
                    self.send_json(200, {"ok": True, "deleted": inventory.delete(self.read_json().get("ids"))})
                elif path == "/api/inventory/import" and inventory is not None:
                    self.send_json(200, dict(inventory.import_csv(self.read_json().get("csv")), ok=True))
                elif path == "/api/inventory/from-devices" and inventory is not None:
                    self.send_json(200, dict(inventory.from_devices(self.read_json().get("ids")), ok=True))
                elif path == "/api/floorplans":
                    data = self.read_json()
                    ok, st = plans.save(data.get("list"), data.get("rev"))
                    if ok:
                        self.send_json(200, dict(st, ok=True))
                    else:
                        self.send_json(409, dict(st, error="Another screen changed the floor plans at the same time."))
                elif path == "/api/floorplans/image":      # the picture itself as the body (PNG / JPEG)
                    length = int(self.headers.get("Content-Length") or 0)
                    if length <= 0 or length > FloorPlans.MAX_IMG:
                        raise ValidationError("The floor plan picture must be under 16 MB.")
                    self.send_json(200, {"ok": True, "img": plans.add_image(self.rfile.read(length))})
                elif path == "/api/slots":             # Alerts → Show slots + the client's messages
                    data = self.read_json()
                    slots, client = clean_slots(data.get("slots") or []), clean_client(data.get("client") or {})
                    with monitor.lock:
                        splans = clean_slot_plans(data["plans"]) if isinstance(data.get("plans"), dict) else json.loads(json.dumps(monitor.slot_plans))
                        fit_slots_to_plans(slots, splans)
                        check_client_team_overlap(client, monitor.alerts)
                        monitor.slots, monitor.client, monitor.slot_plans = slots, client, splans
                    monitor.save()
                    self.send_json(200, {"ok": True, "slots": slots, "client": client, "plans": splans})
                elif path == "/api/slots/client-test":   # Alerts → Send a test to the client (the addresses typed in the window)
                    data = self.read_json()
                    with monitor.lock:
                        cl = clean_client(data["client"]) if isinstance(data.get("client"), dict) else dict(monitor.client)
                        check_client_team_overlap(cl, monitor.alerts)
                    text = "✅ <b>%s</b>\nTest message: the show times (projectors on, show start, show end) will arrive here." % _h(cl.get("title") or monitor.show_name)
                    res = notifier.client_send(notifier.cfg(), "test message", text, client=cl, test=True)
                    self.send_json(200, {"ok": bool(res) and all(v == "ok" for v in res.values()), "results": res})
                elif path == "/api/slots/try":         # one slot as it would go out now: our message + the client's (nothing sent unless send)
                    data = self.read_json()
                    sl = clean_slots([data.get("slot") or {}])[0]
                    cfg = notifier.cfg()
                    if "all_on" in data:
                        cfg["opencheck_all_on"] = bool(data["all_on"])
                    shots = notifier.slot_photos(sl) if sl.get("photo") else []
                    r = notifier.slot_check(sl, cfg, client_title=str(data["client_title"])[:80] if "client_title" in data else None)
                    files = notifier._photo_files(shots, sl)
                    if sl.get("photo"):
                        r["text"] += "".join("\n📷 No picture from %s: %s" % (_h(p["name"]), _h(p["error"])) for p in shots if not p["jpg"]) if shots else \
                            "\n📷 No camera to take the picture (add a camera device, or pick one in the slot)."
                    r["photos"] = [{"name": p["name"], "error": p["error"], "jpg": base64.b64encode(p["jpg"]).decode() if p["jpg"] else ""} for p in shots]
                    if data.get("send") == "team":
                        r["results"] = notifier.notify(r["text"], "%s %s (test)" % (sl["time"], sl["label"]), force=True,
                                                       level="ok" if r["ok"] else "problem", photos=files if photo_for(sl, "team") else None)
                    elif data.get("send") == "client":     # Boss 20 Oct 2026: see the client's real message in the client's chat / inbox
                        if not (sl.get("client") and r.get("client")):
                            raise ValidationError("Nothing to send to the client for this slot right now.")
                        with monitor.lock:
                            cl = clean_client(data["client"]) if isinstance(data.get("client"), dict) else dict(monitor.client)
                            check_client_team_overlap(cl, monitor.alerts)
                        r["results"] = notifier.client_send(cfg, r["client_subject"] + " (test)", r["client"], client=cl, test=True,
                                                            photos=files if photo_for(sl, "client") else None)
                    self.send_json(200, dict(r, slot=sl))
                elif path == "/api/opencheck":         # Alerts → Opening check: preview, or send it now
                    if self.read_json().get("send"):
                        r, res = notifier.send_opening_check()
                        self.send_json(200, dict(r, ok=bool(res) and all(v == "ok" for v in res.values()), results=res))
                    else:
                        self.send_json(200, dict(notifier.opening_check(), ok=True))
                elif path == "/api/matrix-test":
                    self.send_json(200, monitor.test_matrix(self.read_json()))
                elif path == "/api/snmp-test":
                    self.send_json(200, monitor.test_snmp(self.read_json()))
                elif path == "/api/ptz-test":
                    self.send_json(200, monitor.test_ptz(self.read_json()))
                elif path == "/api/scan/cancel":
                    scanner.cancel()
                    self.send_json(200, {"ok": True})
                elif path == "/api/settings":
                    monitor.update_settings(self.read_json())
                    self.send_json(200, {"ok": True})
                elif path == "/api/reorder":
                    ids = self.read_json().get("ids") or []
                    monitor.reorder([str(i) for i in ids])
                    self.send_json(200, {"ok": True})
                elif path == "/api/import":
                    text = str(self.read_json().get("csv") or "")
                    added, errors = monitor.import_devices_csv(text)
                    self.send_json(200, {"ok": True, "added": added, "errors": errors})
                elif path == "/api/events/clear":
                    with monitor.lock:
                        monitor.events.clear()
                    self.send_json(200, {"ok": True})
                else:
                    self.send_json(404, {"error": "Not found"})
            except ValidationError as exc:
                self.send_json(400, {"error": str(exc)})

        def do_PUT(self):
            path = urlparse(self.path).path
            if not path.startswith("/api/devices/"):
                self.send_json(404, {"error": "Not found"})
                return
            if self.forbid_if_readonly():
                return
            dev_id = path.rsplit("/", 1)[-1]
            try:
                dev = monitor.update_device(dev_id, self.read_json())
                self.send_json(200, {"ok": True, "device": public_device(dev)})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})
            except ValidationError as exc:
                self.send_json(400, {"error": str(exc)})

        def do_DELETE(self):
            path = urlparse(self.path).path
            if not path.startswith("/api/devices/"):
                self.send_json(404, {"error": "Not found"})
                return
            if self.forbid_if_readonly():
                return
            try:
                monitor.delete_device(path.rsplit("/", 1)[-1])
                self.send_json(200, {"ok": True})
            except KeyError:
                self.send_json(404, {"error": "Device not found"})

    return Handler


# --------------------------------------------------------------------------- #
#  Signed agent updates: RSA (PKCS#1 v1.5, SHA-256) in plain Python
# --------------------------------------------------------------------------- #

_SHA256_INFO = bytes.fromhex("3031300d060960864801650304020105000420")
AGENT_FILES = {"windows": ("ShowMonitorAgent.ps1", r'\$AgentVersion = "([\d.]+)"'),
               "python": ("show_monitor_agent.py", r'AGENT_VERSION = "([\d.]+)"')}


def _emsa(digest, k):
    t = _SHA256_INFO + digest
    return b"\x00\x01" + b"\xff" * (k - len(t) - 3) + b"\x00" + t


def rsa_sign(data, key):
    n, d = int(key["n"], 16), int(key["d"], 16)
    k = (n.bit_length() + 7) // 8
    m = int.from_bytes(_emsa(hashlib.sha256(data).digest(), k), "big")
    return pow(m, d, n).to_bytes(k, "big")


def rsa_verify(data, sig, n, e=65537):
    k = (n.bit_length() + 7) // 8
    if len(sig) != k:
        return False
    return pow(int.from_bytes(sig, "big"), e, n).to_bytes(k, "big") == _emsa(hashlib.sha256(data).digest(), k)


def load_signing_key(path=SIGNING_KEY_PATH):
    try:
        with open(path, encoding="utf-8") as fh:
            key = json.load(fh)
        int(key["n"], 16), int(key["d"], 16)
        return key
    except (OSError, ValueError, KeyError, TypeError):
        return None


def sign_agents(folder, key):
    """{kind: {version, file, code (base64), sig (base64)}} for the agent files in folder."""
    out = {}
    for kind, (name, pattern) in AGENT_FILES.items():
        with open(os.path.join(folder, name), "rb") as fh:
            code = fh.read().replace(b"\r\n", b"\n")
        m = re.search(pattern.encode(), code)
        out[kind] = {"version": m.group(1).decode() if m else "0", "file": name,
                     "code": base64.b64encode(code).decode(), "sig": base64.b64encode(rsa_sign(code, key)).decode()}
    return out


_AGENT_CACHE = {"key": None, "bundle": None}


def agent_bundle():
    """The signed agents this Show Monitor hands out: built in (release), or signed on the fly (working copy with the key)."""
    if AGENT_BUNDLE:
        if _AGENT_CACHE["bundle"] is None:
            import gzip
            _AGENT_CACHE["bundle"] = json.loads(gzip.decompress(base64.b64decode("".join(AGENT_BUNDLE))).decode("utf-8"))
        return _AGENT_CACHE["bundle"]
    folder = os.path.join(BASE_DIR, "agent")
    key = load_signing_key()
    if not key or not os.path.isdir(folder):
        return None
    try:
        stamp = tuple(os.path.getmtime(os.path.join(folder, f)) for f, _p in AGENT_FILES.values())
    except OSError:
        return None
    if _AGENT_CACHE["key"] != stamp:
        _AGENT_CACHE["key"], _AGENT_CACHE["bundle"] = stamp, sign_agents(folder, key)
    return _AGENT_CACHE["bundle"]


# --------------------------------------------------------------------------- #
#  Self-update from GitHub, when Show Monitor opens
# --------------------------------------------------------------------------- #

def clean_updates(data, current):
    out = dict(current)
    if not isinstance(data, dict):
        return out
    if "auto" in data:
        out["auto"] = bool(data.get("auto"))
    if "repo" in data:
        out["repo"] = ", ".join(update_sources(str(data.get("repo") or "")))[:400]
    if data.get("clear_token"):
        out["token"] = ""
    elif data.get("token") not in (None, ""):
        out["token"] = str(data.get("token")).strip()[:200]
    return out


def update_sources(text):
    """'owner/repo, https://site/folder/' -> ['owner/repo', 'https://site/folder'] (GitHub repos and / or web addresses)."""
    out = []
    for s in re.split(r"[,\s]+", text or ""):
        s = s.strip().rstrip("/")
        if not s:
            continue
        m = re.match(r"^(?:https?://)?(?:www\.)?github\.com/([\w.-]+/[\w.-]+?)(?:\.git)?$", s)
        if m:
            s = m.group(1)
        elif re.fullmatch(r"[\w.-]+/[\w.-]+\.git", s):
            s = s[:-4]                     # "owner/name.git" copied from GitHub's clone address (seen on the Osaka Pi)
        if not (re.match(r"^https?://[^\s/]+", s) or re.fullmatch(r"[\w.-]+/[\w.-]+", s)):
            raise ValidationError("Update sources are a GitHub repo (owner/name) or a web address (https://...), separated by commas.")
        if s not in out:
            out.append(s)
    return out[:5]


def source_file(source, path, token="", limit=20 * 1024 * 1024, timeout=10):
    """One release file from a source: a GitHub repo, or a web folder (<address>/<file>)."""
    if not source.startswith(("http://", "https://")):
        return github_file(source, path, token, limit, timeout)
    url = source.rstrip("/") + "/" + path
    headers = {"User-Agent": "ShowMonitor/" + APP_VERSION}
    if token:
        headers.update({"Authorization": "Bearer " + token, "PRIVATE-TOKEN": token})    # GitHub-style / GitLab-style keys
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=timeout) as r:
            data = r.read(limit + 1)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise ValueError("no %s at %s" % (path, source))
        if exc.code in (401, 403):
            raise ValueError(("%s refused the key (HTTP %d)" if token else "%s needs a login / key (HTTP %d)") % (source, exc.code))
        raise ValueError("%s answered HTTP %d" % (source, exc.code))
    except (urllib.error.URLError, OSError) as exc:
        raise ValueError("couldn't reach %s (%s)" % (urlparse(url).netloc, getattr(exc, "reason", exc)))
    if len(data) > limit:
        raise ValueError("the file at %s is too big" % source)
    return data


def latest_release(sources, token=""):
    """-> (source, latest.json) from the first source that answers."""
    problems = []
    for src in sources:
        try:
            info = json.loads(source_file(src, "latest.json", token, limit=64 * 1024, timeout=6).decode("utf-8"))
            if isinstance(info, dict) and info.get("version"):
                return src, info
            problems.append("%s: latest.json doesn't say a version" % src)
        except (ValueError, UnicodeDecodeError) as exc:
            problems.append(str(exc))
    raise ValueError("; ".join(problems) or "no update source set")


def version_tuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", str(v or "")))[:4]


def github_file(repo, path, token="", limit=20 * 1024 * 1024, timeout=10):
    """One file from the repo's default branch (public repos, or private ones with a read-only key)."""
    url = "%s/repos/%s/contents/%s" % (UPDATE_API.rstrip("/"), repo, path)
    headers = {"Accept": "application/vnd.github.raw", "User-Agent": "ShowMonitor/" + APP_VERSION}
    if token:
        headers["Authorization"] = "Bearer " + token
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=timeout) as r:
            data = r.read(limit + 1)
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            raise ValueError("no release files at github.com/%s (is the repo name right? a private repo needs a key)" % repo)
        if exc.code == 401:
            raise ValueError("GitHub didn't accept the key (wrong or expired)")
        if exc.code in (403, 429):
            # 403 is also "this key may not read this repo" (a fine-grained key without Contents: Read-only):
            # only GitHub's own words / counter tell a real limit apart (Osaka, 16 Oct 2026, said "too many checks")
            try:
                why = str(json.loads(exc.read(4096).decode("utf-8", "replace")).get("message") or "").strip()
            except (ValueError, OSError, AttributeError):
                why = ""
            left = (exc.headers.get("X-RateLimit-Remaining") if exc.headers else None) or ""
            if exc.code == 429 or left.strip() == "0" or "rate limit" in why.lower():
                raise ValueError("GitHub says too many checks from this network - try again later")
            raise ValueError("GitHub refused %s for github.com/%s%s" % (
                "the key" if token else "the check", repo, (" (%s)" % why[:150]) if why else "") +
                (" - the key needs Contents: Read-only on that repo" if token else " - a private repo needs a read-only key"))
        raise ValueError("GitHub answered HTTP %d" % exc.code)
    except (urllib.error.URLError, OSError) as exc:
        raise ValueError("couldn't reach GitHub, no internet? (%s)" % getattr(exc, "reason", exc))
    if len(data) > limit:
        raise ValueError("the file on GitHub is too big")
    return data


def _update_config(config_path):
    cfg = {"auto": True, "repo": "", "token": ""}
    try:
        with open(config_path, encoding="utf-8") as fh:
            cfg = clean_updates(json.load(fh).get("updates") or {}, cfg)
    except (OSError, ValueError, AttributeError, ValidationError):
        pass
    cfg["repo"] = cfg["repo"] or UPDATE_REPO
    return cfg


def _skipped():
    try:
        with open(os.path.join(BACKUP_DIR, "skip.json"), encoding="utf-8") as fh:
            return [str(v) for v in json.load(fh)]
    except (OSError, ValueError, TypeError):
        return []


def _skip(version):
    with open(os.path.join(BACKUP_DIR, "skip.json"), "w", encoding="utf-8") as fh:
        json.dump(sorted(set(_skipped() + [version])), fh)


def _prune_backups(keep=5):
    import shutil
    try:
        olds = sorted((d for d in os.listdir(BACKUP_DIR) if re.fullmatch(r"v[\d.]+", d)), key=version_tuple)
    except OSError:
        return
    for d in olds[:-keep]:
        shutil.rmtree(os.path.join(BACKUP_DIR, d), ignore_errors=True)


RESTART_EXIT = 75         # "start me again": the Pi's service (Restart=always) and the Windows app's tray restart Show Monitor on it


def run_mode():
    """Who starts Show Monitor again after a restart from the page: the Pi's service, the Windows app, or itself."""
    return "service" if os.environ.get("INVOCATION_ID") else "app" if os.environ.get("SHOWMON_SUPERVISED") else "self"


def restart_self():
    """Start again (after the server has stopped and noted it in .alive): an update, if asked for, happens on that start."""
    if run_mode() != "self":
        os._exit(RESTART_EXIT)
    env = {k: v for k, v in os.environ.items() if k not in ("SHOWMON_NO_UPDATE", "SHOWMON_UPDATED_FROM", "SHOWMON_ROLLED_BACK")}
    args = [sys.executable, os.path.abspath(__file__)] + sys.argv[1:] + ([] if "--no-browser" in sys.argv else ["--no-browser"])
    sys.stdout.flush()
    if not IS_WINDOWS:
        os.execve(sys.executable, args, env)
    subprocess.Popen(args, env=env)            # same console window; this one ends
    os._exit(0)


_UPDATE_CHECK = {"t": 0.0, "r": None}


def update_available(config_path):
    """Is there a newer version where this copy updates from? (cached 60 s) -> {current, latest, newer, error}."""
    if _UPDATE_CHECK["r"] and time.time() - _UPDATE_CHECK["t"] < 60:
        return _UPDATE_CHECK["r"]
    r = {"current": APP_VERSION, "latest": "", "newer": False, "error": ""}
    if os.path.exists(os.path.join(BASE_DIR, "make_release.py")):
        r["error"] = "this is the working copy (development folder): it never updates itself"
    else:
        cfg = _update_config(config_path)
        if FROZEN:
            r["error"] = "the old one-file .exe doesn't update itself"
        elif not cfg["repo"]:
            r["error"] = "no update source is set (Settings > Updates)"
        else:
            try:
                _src, info = latest_release(update_sources(cfg["repo"]), cfg["token"])
                r["latest"] = str(info.get("version") or "")
                r["newer"] = version_tuple(r["latest"]) > version_tuple(APP_VERSION)
                if r["newer"] and r["latest"] in _skipped():
                    r["error"] = "v%s didn't start here last time: it won't be tried again" % r["latest"]
                    r["newer"] = False
            except (ValueError, ValidationError) as exc:
                r["error"] = str(exc)
    _UPDATE_CHECK.update(t=time.time(), r=r)
    return r


def _wait(proc):
    while True:
        try:
            return proc.wait()
        except KeyboardInterrupt:
            continue      # Ctrl+C reaches the running version too: wait until it has stopped


def check_for_update(options):
    """When Show Monitor opens: if GitHub has a newer version, keep this one in backup/vX.Y.Z, put the new one in
    its place and run it. If the new one crashes while starting, put the old one back. Returns if there's nothing to do."""
    import shutil
    if os.environ.get("SHOWMON_NO_UPDATE") or options.no_update:
        return
    if os.path.exists(os.path.join(BASE_DIR, "make_release.py")):
        UPDATE_STATUS.update(at=now_ts(), text="this is the working copy (development folder): it never updates itself")
        return                                        # never overwrite the source we develop in, whatever Settings say
    cfg = _update_config(options.config)
    if not cfg["repo"]:
        return                                        # no update source built in or set
    if FROZEN:
        UPDATE_STATUS.update(at=now_ts(), text="the .exe version doesn't update itself - use show_monitor.py for automatic updates")
        return
    forced = os.path.exists(os.path.join(BASE_DIR, ".update-now"))     # "Update now" from the page (needs the restart passkey)
    if forced:
        try:
            os.remove(os.path.join(BASE_DIR, ".update-now"))
        except OSError:
            pass
    if not cfg["auto"] and not forced:
        UPDATE_STATUS.update(at=now_ts(), text="automatic updates are off")
        return
    script = os.path.abspath(__file__)
    print("Checking for a new version...", end=" ", flush=True)
    try:
        try:
            sources = update_sources(cfg["repo"])
        except ValidationError as exc:
            raise ValueError(str(exc))
        src, info = latest_release(sources, cfg["token"])
        new = str(info.get("version") or "")
        if not version_tuple(new) or version_tuple(new) <= version_tuple(APP_VERSION):
            print("up to date (v%s)." % APP_VERSION)
            UPDATE_STATUS.update(at=now_ts(), text="up to date")
            return
        if new in _skipped():
            print("v%s is out, but it didn't start here last time - staying on v%s." % (new, APP_VERSION))
            UPDATE_STATUS.update(at=now_ts(), text="v%s is out but didn't start here last time - staying on v%s" % (new, APP_VERSION))
            return
        print("v%s found, downloading..." % new, end=" ", flush=True)
        data = source_file(src, "show_monitor.py", cfg["token"], timeout=30)
        if hashlib.sha256(data).hexdigest() != str(info.get("sha256") or "").lower():
            raise ValueError("the download doesn't match its fingerprint (damaged on the way?)")
        text = data.decode("utf-8")
        if ('APP_VERSION = "%s"' % new) not in text:
            raise ValueError("the downloaded file isn't version %s" % new)
        compile(text, "show_monitor.py", "exec")      # it must at least be valid Python
    except (ValueError, SyntaxError, UnicodeDecodeError, KeyError) as exc:
        print("couldn't update: %s. Carrying on with v%s." % (exc, APP_VERSION))
        UPDATE_STATUS.update(at=now_ts(), text="couldn't update: %s" % exc)
        return
    backup = os.path.join(BACKUP_DIR, "v" + APP_VERSION)
    try:
        os.makedirs(backup, exist_ok=True)
        shutil.copy2(script, os.path.join(backup, "show_monitor.py"))
        tmp = script + ".new"
        with open(tmp, "wb") as fh:
            fh.write(data)
        os.replace(tmp, script)
    except OSError as exc:
        print("couldn't install it (%s). Carrying on with v%s." % (exc, APP_VERSION))
        UPDATE_STATUS.update(at=now_ts(), text="couldn't install v%s: %s" % (new, exc))
        return
    _prune_backups()
    print("installed (from %s). The old version is kept in %s" % (src, backup))
    sys.exit(_run_updated(script, APP_VERSION, new, backup))


def _run_updated(script, old, new, backup):
    import shutil
    flag = os.path.join(BACKUP_DIR, ".started-" + new)
    try:
        os.remove(flag)
    except OSError:
        pass
    print("Starting v%s..." % new, flush=True)
    started = time.time()
    code = _wait(subprocess.Popen([sys.executable, script] + sys.argv[1:],
                                  env=dict(os.environ, SHOWMON_NO_UPDATE="1", SHOWMON_UPDATED_FROM=old)))
    if code in (0, PORT_BUSY_EXIT) or os.path.exists(flag) or time.time() - started > 120:
        return code
    print("! v%s didn't start (exit code %s). Going back to v%s - it won't try v%s again." % (new, code, old, new))
    try:
        shutil.copy2(os.path.join(backup, "show_monitor.py"), script)
        _skip(new)
    except OSError as exc:
        print("! Couldn't put v%s back (%s). It's in %s: copy it over show_monitor.py." % (old, exc, backup))
        return code
    return _wait(subprocess.Popen([sys.executable, script] + sys.argv[1:],
                                  env=dict(os.environ, SHOWMON_NO_UPDATE="1", SHOWMON_ROLLED_BACK=new)))


CONSOLE_HANDLER = [None]     # kept alive: Windows calls it when the window closes


def main():
    parser = argparse.ArgumentParser(description="%s - live device monitor for show networks" % APP_NAME)
    parser.add_argument("--port", type=int, default=8765, help="dashboard port (default 8765)")
    parser.add_argument("--local-only", action="store_true",
                        help="only allow this computer to open the dashboard")
    parser.add_argument("--allow-remote-edit", action="store_true",
                        help="let other devices on the network add/edit devices (default: view + ack only)")
    parser.add_argument("--no-browser", action="store_true", help="don't open the browser on start")
    parser.add_argument("--config", default=CONFIG_PATH, help="path to devices.json")
    parser.add_argument("--no-update", action="store_true", help="don't check GitHub for a new version this time")
    options = parser.parse_args()
    options.host = "127.0.0.1" if options.local_only else "0.0.0.0"

    check_for_update(options)          # may install a new version and run that instead (never returns then)
    SM_PORT[0] = options.port
    monitor = Monitor(options.config)
    updated_from, rolled_back = os.environ.get("SHOWMON_UPDATED_FROM"), os.environ.get("SHOWMON_ROLLED_BACK")
    if updated_from:
        UPDATE_STATUS.update(at=now_ts(), text="updated from v%s to v%s when it opened" % (updated_from, APP_VERSION))
        monitor.add_event("INFO", None, "Show Monitor updated from v%s to v%s (old version kept in the backup folder)"
                          % (updated_from, APP_VERSION))
    if rolled_back:
        UPDATE_STATUS.update(at=now_ts(), text="v%s didn't start here, so it went back to v%s" % (rolled_back, APP_VERSION))
        monitor.add_event("INFO", None, "update to v%s failed to start - went back to v%s" % (rolled_back, APP_VERSION))
    restart_reason(monitor, updated_from, rolled_back)      # why this start: the last run's "still alive" note
    try:
        notifier = Notifier(monitor, options.port)
        monitor.notifier = notifier
        History(monitor)
        server = QuietServer((options.host, options.port),
                             make_handler(monitor, options, Scanner(monitor), CameraHub(monitor), notifier, PtzHub(monitor),
                                          AudioHub(monitor), StatsHub(monitor), SwitchHub(monitor), MatrixHub(monitor),
                                          Inventory(monitor), LiveHub(monitor)))
    except OSError as exc:
        print("! Could not start on port %d (%s)." % (options.port, exc))
        print("  Show Monitor is probably already running in another window.")
        print("  Close ALL other Show Monitor windows, then start it again.")
        print("  (Or run on another port: py show_monitor.py --port 8766)")
        if IS_WINDOWS and not sys.stdin.closed:
            try:
                input("Press Enter to close...")
            except EOFError:
                pass
        sys.exit(PORT_BUSY_EXIT)
    server.daemon_threads = True

    worker = threading.Thread(target=monitor.loop, name="checker", daemon=True)
    worker.start()
    notifier.start()
    alive_writer(monitor)                 # only now: the port is ours (a second copy that can't start must not touch the note)
    stopping = {"how": "stopped by hand (Ctrl+C)"}

    def on_signal(signum, _frame):        # a proper stop: service restart (systemd), computer shutting down, Ctrl+Break
        stopping["how"] = "service restart or shutdown" if signum == getattr(signal, "SIGTERM", None) else "stopped by hand"
        raise SystemExit(0)
    for name in ("SIGTERM", "SIGBREAK"):
        if hasattr(signal, name):
            try:
                signal.signal(getattr(signal, name), on_signal)
            except (ValueError, OSError):
                pass
    if IS_WINDOWS:                        # closing the window / logging off / shutting down: note it before Windows ends us
        try:
            def on_console(event):
                if event in (2, 5, 6):
                    write_alive(monitor, {2: "window closed", 5: "Windows logging off", 6: "Windows shutting down"}[event])
                return False
            CONSOLE_HANDLER[0] = ctypes.WINFUNCTYPE(ctypes.c_int, ctypes.c_uint)(on_console)
            ctypes.windll.kernel32.SetConsoleCtrlHandler(CONSOLE_HANDLER[0], True)
        except Exception:
            pass
    report_stuck(monitor)                 # the last run froze and quit? say so (alerts too)
    stuck_guard(monitor)                  # as a service: quit (and get restarted) if the checks ever freeze
    threading.Thread(target=local_networks, daemon=True).start()  # warm up network detection

    # 127.0.0.1, not "localhost": on Windows "localhost" tries IPv6 first and every request waits ~0.3 s for it
    local_url = "http://127.0.0.1:%d" % options.port
    print("=" * 60)
    print("  %s %s" % (APP_NAME, APP_VERSION))
    print("  Devices : %d   (config: %s)" % (len(monitor.devices), options.config))
    print("  Open    : %s" % local_url)
    if not options.local_only:
        for ip in local_ipv4_addresses():
            print("  Phones  : http://%s:%d" % (ip, options.port))
        if not options.allow_remote_edit:
            print("  (Other devices can view; acknowledging / control need the phone PIN; editing is laptop-only)")
    print("  Logs    : %s" % LOG_DIR)
    print("  Page    : %s" % load_dashboard()[1])
    print("  Python  : %s" % sys.version.split()[0])
    print("  Stop    : close this window or press Ctrl+C")
    print("=" * 60)

    if updated_from:     # tell the copy that installed us that we started fine (so it doesn't roll back)
        try:
            open(os.path.join(BACKUP_DIR, ".started-" + APP_VERSION), "w").close()
        except OSError:
            pass
    if not options.no_browser:
        threading.Timer(1.0, lambda: webbrowser.open(local_url)).start()

    try:
        server.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        pass
    finally:
        write_alive(monitor, getattr(server, "quit_how", None) or stopping["how"])    # stopped properly (next start: "restarted", not "power trip")
        monitor.stop_flag.set()
        monitor.wake.set()
        server.server_close()
        print("Stopped.")
        if getattr(server, "restart", False):          # restart / update from the page
            print("Starting again...", flush=True)
            restart_self()


if __name__ == "__main__":
    main()

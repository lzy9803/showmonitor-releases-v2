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
APP_VERSION = "2.1.9"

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
    "af3q0MicFYFRARH7sOlI29SqKYZrSAQ3Hg6tjITPrKvg5vx2nd2UzuEVFo0i4vRM032+iSF7GSwot5DEvTWucsWEKmAztBblMR4Y"
    "HuPeykqGlajWXWc6JlAAolux/1REtamH1Mgv4Xypt1qgm1qndnPFdPPLbDdDmruCvE5B7Ms5daTn5PA0I2bduOe/6S/t9G3y5TNK"
    "8ez+WpQ0VJ6WpFCSe4m6v75Jxi6rLGy2iUyvrmqSElqibNljo84lNty90VfSgo7ktiZNnnH4Zrda0YbdplI5g8IjWVVX/ctMuPxV"
    "EFWpavWBRQC35lGpGI5Bg88wbVS7R6U7N5n6zVz0wSIatScTUB8z7vulpMS2s2XwHmcjfsHFbtAuNpJICIZAiH4GhnrNmd2fTD/e"
    "nuJyy0MqVNPTWURuLBx/pCbLSPW3pmK7HgKKnuPgljAK2sYR0dSVW/nL9spKEzb7Nrd8EGROeyN47Bkm9tpCuZUjKkGeREVRiKrM"
    "bTPoIHYyemzn1NlgzZzWGVKiUTW15apbU/WRIKHLZ7JgCjteDxRIHSQNFMGqCpawLnehjVF6IdHKlCUql+20sy8Yij0j3z1ayypR"
    "/FTFErtd2ut1M/189FA4+Xz3zvnRwspVdVv1pqafGOfQM2Muf2G8qMlJHUAuX/JKt0mapuTQY4nCQv7GGW+ElZtOY959Vv3Zs0oP"
    "uSho7mdPQGQpa7Ceg62dhphZUptVPo/a+rI99pr6jPQx0Zx3Gizj9qiM7JrkYkS/C9nlSXSXZiEO23JBZVYRb5bBzzKYviS4bws3"
    "a0xdfBKNQcnf9SXQvJwHpbBf9U2UQD5jtNcmH73p9d7xUK3ZKD39ddjCxrRTXUlCaqlRgtCA/RVUwhU+QRXWLDalCHLSl3qnZBXP"
    "GbqW7601xsQH0gwoDYl/YwLxSOUj8VkiaIPzYm41mSLsXkwX/8tjokuuI+wL3I8q6NZcu5Kq+L6Hm0T/2i49o58D1CRqbKo6XfJY"
    "q59MM/3YOM5w+NwpTSU96iIq+RQhmOG6nep0cShhBhqz8EBzAARmOWxrYxStvDVDGgNEegHW97+RgEXG9nc1wcw0xNjXcT1T26Se"
    "u8Ptja0/ggne2z8yf0vjmGSuMD7blL1nDR2x9tYyE2ZjinlB9ham0PUkOJjL7JScxoYaMn9ApE2TnAITWvdmmJObTmOva34J6KTJ"
    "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"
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
    "H4sIAAAAAAAC/+19W5Oq2pLuXzmxX9eJXqBlzfJE9IM3FFSqREHlpUOhChC8zOndjv7v58scAwQvteZevfvlxHmoqCpBGIyRI/PL"
    "Ly/85z+O0cpfH7f/+D//6z//cfj8tY3WK/z9D/Xfyv/43//rH19R8kn/DsP1sb9eRbv1r1rwudr922ar0nFv7fNx/VwfzdrVst5S"
    "D/NloszLejAY+8l8NQjcZfWsa/5mvrQOfrnfxblDd1I/eCvrones9WzSD+xWf+Wd601bs4Peud6Rv4cDW6Hf8Wxi/tI7zmWKa+pt"
    "be826oo7Vo/uxAj9jnN2cQ2//RbYpfDgn+vmvFTZ+O3quRfhXmMt7o2r+3knftXbiaK3K4m/dM5621xPx5UVfRe/K347xBi9fSPq"
    "B4OVs5l3BsFsXFHm5/oEv+N52b/ojXCA34mXmGt3fNrqTXvfH8ZbXPMgv8/jwPkXv61t542XYJj9Xd/4jXp5NrHWesMw5itTmdI1"
    "NHM9L3vBCGPEsYMX1etuydn7jUo0nQwi3JO+f/Y7eMZSoswa1/F0hy80n/bNXLzqrcp4aFvGYEhz6WCeTcVbahu3FOL5tfJ0Egfd"
    "dqU0G1ub6VC9zMfxBnPF84+5iPWWZlqN2kFvJXu/7Wz1lj9whvdzPl86CdaiPxsbZ9cOQ29p4dpGknuWsz+u7DHeVS9YL3TNSrzy"
    "AOtQPbrjl2DWsRSvuT70Lidl1k4uvUl98bFYv5gX79grY34mkJF2stfbrWC6MiA/ZuJF/MyO17ZCjI2OK17J2bqLdeBO3MRbxUH/"
    "UgvmY/oerbd2mZVJPsLkwVzjvpqid4xkOuZ74XyXPg9ZTkokJ9rKhRz0GvVwvhwEkK3t57C+SdcPcguZt+n6IdZ34x3xnB0Tc12h"
    "uRHrDTl3h/d7xCslK/y9d8/1Xy7WZLp0tjS+bsc8kExNl9UY90rmHRNyX93L6+zdiVWel41fkOFwHtWP/sRc4++D27ZZ/kgWMa7B"
    "4BzvG6s61kXbdbUdxmz5hkZ7bxB8DGtinhv1uVf2sV/M9WRoYW9a589h3G1EluZhzr1YW/jt5DBP6md3jPldOvtpyabvR3Yp2dLc"
    "zDtJE/OiYJ1Vd6h3jZaYMwf7DM94mEe1qt7QT71FP6L95dBadGh9DcWf1DBerNGZZeVC+1xvG8mc5gpz4C3VEHvn6C0T/J0on6M1"
    "1uAlmA7rSx/zj/mJ8PwVXas39Q70A80RZMstVWmvQ4ZNkl2xduPkAlmJ7+UAe7s5DTBn5ek4UWiM3YYRin1Y38/LA9oXF5IHkmU9"
    "qv/EPSE3Pt+LZUvIEHQArtVWsUcg61G8x168f4bhUewzsZ5n0lF8XewBvb1LPOgezHPodmKShQTnQE7tAHNy8Bq0prRG9R/QDR13"
    "MtjZHeMwLTkX71zbDceDAGtsWDgPn28gJxuf1gdzjONYB+Mdn+2m42Okd5RgWtKUaSkIPs/1KtZ8NBv7vF+HJaeiN5VAXyZ1x65s"
    "Xc00vVLr7Jf8hbVMdr3StGyWtd64Ywx8jNFc9NVRs96elkO3q2zcebybzTWzYif15DMOFas9ONjJoOwqlt1vVNtOuzqcd8Kyq/nq"
    "EDrpfWJNhqvwZToJpwPFOrklf98vay5k6zR0zOZ7s//SVU1tWPY//I4xsaH1+i3r5bPjH8bj3c6L1V/eRIsHsXMZL1XFj+2jU54e"
    "Ry114o+TiTNy7MGipYxGYTR2rKGnDKBXNyV30brgHqa/CsrzZn0yLFUMexQmnto69aPdYjbemfZqoNgl9ewqVet9uPs1VZ3FKLF/"
    "zTq24rZPTb9VaQ8v9dXnOImGkMH+RT+aq81y1AxVq+O4g4vVH5X1l/7YdDBH0bCd9OfjdRnas+3Z/u4zPplO07CG5drpXTNjJ9Y6"
    "vr3rmGp9N07cje8Yi/kiHLqYzFHZtK1V0pm3jpWZlrx4jtuyYi0cXewXZ+KUZu3KYq6YA/tijoatSgv637BX/sEeKVU9WMdeyTzP"
    "JnXlPTF3w3b14jdIJqw97aX3c61w3IYN5ePNoGwubMibdZlCniCfr6Ol8+JrztGF/nSHOEfbxdDXCXTFznWU1/dYDT81N5x3nKR4"
    "Xfkdm2ym0CM0Lr5XqxLOx9j/kLtBZxvoCxwjGUzczmCo4/66orMuMVpOHEe4bmQOdb7GsGWZQ3FOSZ7Td2JrpC/oOoG8Tn/nLJPY"
    "Hb/xd/sjef3Y2njl+nY6SWDfDUV8p3WS14kgP1u/oW7mEV//ZDbEPW3FMnBuV2/UgvsfnCfHNhon5+nYDGH75H2n4r5LQ52NT0qP"
    "bBXfE99pegpkvWQ2g8fnRMq5PxqUcfxiLgYvD8YYfA3p/v3AK1tCX0GnfBIuaFfU+dhIyO59TuqJR9hq7C7did5tLF11vjShw2Fn"
    "NNha6Kf+MIj9KCbdsHGj2tqg77ePQW/snCALpS7pIOg9wgPQ8fF85RDOqV4/q8/nY02ZaZCHRFwTdgjYxYnmbcc3OlNgqNYGeqh4"
    "/5YLPTrYjVbuxm0nIfYezpHzTPYZupF0VrdhHRkftGprPbKAN6evdjnBvnZ29rJ68LXT6BN62h0rl35y2vtY+9m4tfNwvR7kF7Zq"
    "i3WCPFRK77Bv85KPdVLbmG/s/9O7Eyetod0KBqXq2YN8Qr43sHPeKHFHIzvx5nJ8vYm5mw0ryWfbjrpDzNdxfZWDdrKEnrZdjKPn"
    "1IFZgsDo1Oh5SMfD/hl7nZ4Dc8DnZ79v5rW2If38Lp5BGwGzQbbqbcKCPVtiOQfjGKzjQbmuAncu56TvMTdWyVF6trmZ28keMgFb"
    "CDxBmHzRP09Uem7gqrIJO5jM+5qSjn0BecF+ZCy+wL4gedkzxorqixnhcOCArsTjhN/0jqYCH1bYjnVMwjIbjPmqM9rhzik5EeuO"
    "xkOdsZknQmc0gg3se0Vgj6jOdg66dYS1umAsl0weIOejdhJhLnXgidgvacCiV4zVxbrpLcKblUfHsQ51dbo8bbxSSM+3IZwNjLD3"
    "aM3xP+49GdkxsDfwPfTVbALbvMLx88sjedzL79SAHzCvVaWnnDbArgls3Nnt+MBiTuaf6NEx0IGxgC8OozJwXvwIQ+sb2meN6Kpb"
    "DIwRa1/rtvwEe745G6vSn6gsoIt3I+A9yNsROifReUy13aB0gv4x3yHfhIOxV2i9aztrgnGWjfq0TLL9EjzGdHFOx0ld0OnvsS9U"
    "+HhFWW6RTjAP+HvBdqERQH77QQ/P5LVPIWHH9Jn5+fF87+f6JVtX0v34DubxDXoA+JPndjcqGT/dMWGuLduG2ZgwLGFXoeOAXb96"
    "Mel2GjP25QS6Wsrv/Xn8OcZpVbz2g+OJnJ+Ej+M8IZM0NkN72ztLbevjul/DehVrU73bu5DJXvSyJ/mjOZ2xH5PT48AI0wjPPDFK"
    "GGfQhXyynGOePthnVdk20l6htfJWtOfgZ3YEdn9vArtjnfX26TAv7cjPWIp70fqT74J9tHJgl+F/tB3pByWXeeQrjDmxFkKexFpK"
    "OWrRXuziuuT7Gh1zAax69Jub/qytTtyx8e5OQuWZzpfyGXuERZc8pzjfu64bsCDmOJkPK/h8sLdL1cUMesk7V+xpuQ58mhBfIOcx"
    "xbfWYcaY1QJ2rkbusEIyuafrDYD558v+Gnb6bJ5fjr1FDb449HkzOL437U0v8UPs1XV/UTvSMzHefnAdF3KEdVzg2RfwrfP3XMK/"
    "u7i0vm2yR/DhO2QLs2eE/J8OXslekwzk57M3BrbBXMxLW94bz+aS5Kk495W627ag40zoJ+vSbU6P3VHBTjBOu8qbmKeCbmivae6h"
    "D9zDrGTDDjoXv6VCx4YHt1HbORNjA7ywhn9yfI/eDv2RXua5a7yc3hc8dwfCZ9Nh5Sd04B74YueQfh5XVR+yOD3XYPtVBzqyMZ2Y"
    "m6kK/3JlEveRx0Ex1lNgyxb86LP6MV1ukin8qNQ+92I8Y/uUCL1TufRi7Qw/tTKi79Vy9hOYE/7hgtfkd6+VkC40fxV1pvisl9RV"
    "rxQAy6w3+eOpfu9m94OMlMn/u7Hn6fMx7srOBW7EPhrcnpfiphfIu7Ap5J/1xmQz6RqVMWRMJZ1NOIlsiB6F855zinvRye+e4+hW"
    "9+euPfeX1Y2rKXKuSXYG6ye6cZ/pNOhI6Ns92wHI37hM3BA4CFWh8dgklzjO+PDRcfocx0ty3GzDUzyHuTN5H4GXGV80H3ICngi4"
    "mu0Q9ibr+xd6puqDuarePWfRti5SrEfzOeD1suA7v7B9FDgriKdnuUeBc6alLXxg5zKTn38Ni/f4GtzitCCdy+vag5cAJ6J6yxe2"
    "O1hD/G0mwm/4xrazjtfJFop5X0mb3bC24DOVG7tx9cPL3+C/IibCXAe7VK5IblMb2oNsAQ8OsBYKdP2e/gcHcHTBOxhsE53sWE6+"
    "Yh86zpOY0ciN+4s4xzY4v+F179EcT86VDemUVHaNdgI/TlOwJ2ncqc796q2EnZV+g5CthsqcDNnTOeGVYf46xTFm52b+RyUR15V2"
    "GfOHMbbx7Bpkbd2zq9Fs6Sx80ud5fwP38jPbLTGNXHfx7I/XHXNL8g7MeQRn5ABHFeeiZ8PXhY70x8qmF2d/Z/J1q78bq1t/h23A"
    "CLoE9vC6HvMyywxj30Ep2Ukumfk3p5Ts+xfji3Aj9CbhtFWqD9PvT/N+QMNqeh3HmC/dQ/64MxGy/BhLEtf8At+pOsA6LC1w+bRG"
    "uEdskY1wxOcj1fzKOCjIItaLfCiFsI0usFbVUKv2nHyPhof9X6HvLQir5b/HdkbOmdEOyzQu4buE5VTOPamLjeK+kno2LHcFblj7"
    "58oVU0I+XGHLf5Bss70O5N6XcQeaNw9yO+U1t4mjpphB4BJWHX7Hcb/wWrjgK72zFwxsczBkvs6huYKt3jA/THEOcJbRnPyPRop3"
    "oRPb1aXPGK2FWEnyQnhEymiGJbtNstFxMCCuGdw0fjbmWSGu4NhvhVOdOGzsPbJfvOfo/2ZQ0RvMGYYucdft5BdwPMdADMgVZPJI"
    "XAfdb0pjW1bp2b54HhpH4vYZm04nkjtnHrW2nsq4Tn/4IuIPwkYvIFsch6A1G421l56T+Rjx1Z+qRZPobU1xFazHG2xQ3B2bR3/4"
    "hjiHUYxjgDvRkzp0+I542DenbcInOdnwt5OvFq6LOR2QL7oE1zw58RqSnw6/520S01gHUR6T3XAX2XilvPzPjB+27uoTWBw/sVie"
    "sB9Te8P4GboPz2O0cS0HGHki+AGS594q9aUIhzpb4E3SvRE46Axzy7XLxi+ftaDf0vu4k9btfQq47TP6hjNoqOw/gitjP84jjqVR"
    "LRMXgXPBn5kX9j2HddNWtIXXTr6I62f+W6N94NzM0e/6n/W3hxjoiX9Ien4AHU2xCl+j5xQ6EvOIZ3gLwPsB78J/wr7qn1/A05Ef"
    "9whj5X6I+xg75JeGLvlXEeJjmgkqwdJG9zgC64n4Q8N6JWwKm608xnHWq/B3w291vE22N3Y5jkBxBTC+4JG0L+F/I86wMm/nmfU8"
    "n89Y4b85zwKfPbavZIeT2zlWgv7Cu/QWLRXyv/l2Xu/n+cLYlPWmc+G4G2J6iLckXpCb52xfFeXW6Ky/wSuQ/zLpris2gUyDN62d"
    "4CcSJgj+ibFSnO9A/MLnsrqneKhX0hAzqQVD6GlwZHvyRUjPuw9w5meUxxr3e7hLsvE38QZ+Z7bDUhErvawDcJaG1UrqwNTgpZSg"
    "wF3Cx4RtJl7gkh7P2zS6BsUXSY75nEbwS299g31FDLUYL844JGvldQTHDx6wnJOllKslXmkLvLaQnMh+ANkFN98n3FzQ6a0c73nL"
    "uxLOBk4UMa9pUDy3tutNBFfZG/tHf6SyP9TrONgHp80n46nqvrfEseHp5jkqGL+9BT7dYT9UeisHazzI/Y88B8T7sQd2rsRLH2Pz"
    "4kcnyENIMUJwOfgba8+8UFP/o6CvxV5bEt9Ke411dyPlFNNnim/1tsRM08zHgFxfwLch56AW9bTTpQue7d6/ErLoZrKI/QG9Yw4f"
    "+rz8My6DVxgjjtzG3EywNmOLOH3oGotiw/HErud4t1rsJtvjZFix4UPuuo34R5bHgfUHRw8MPCB7vCR/kfzOVP6Lxww6Bg5C/SI9"
    "4GrV3TRi31PEtNvuvK8quK+azJ2qwjjzwTmmRucI+aa4TJG/168+QeOJj3jH89FaQ++uvuNjMww9xrwliM1Bpi2M4bQlfPWNbyW4"
    "Wun7dBsZbxkwv0Qx5jbJhyHjFNob4kzgmaqXeclVvjTE0MdV7NfTeEZxdmDRL425Gtzj1ITsIR4Xvlnwd4mX/bRP4HB2byJW5QNj"
    "hRXCwz1nWvDXZ+MpjSV97jwH3C3qRrnOnTrFC2AztSP5hYiF9B07aXVlTNsnnalZoVfaEu7a03dwPrgzkdvxHnF8f0PxE+AfxByg"
    "l4aCnyjyXkZl1HHIH60SB1307Qs8QpLyCH8RF4E8u22OlZMfOraIowsnCnJhHD4m4vr4Tt4Ok6604IvRPu0+3EcpHrX3oxu/V1+e"
    "wBFbX91m/WV8qe3e7dbOWrZ2bqL8mlzuPwP+BuaprNi3d97Wk46Hz/SHukHK6y/Ghy0hO5jTed9RyIYrd58nyuNrFPFNBLmhMc+N"
    "9s6XWLrwmYjl7qo39jo/psL547OlTG54pWxttW08U9W50bHALW2DcQlyODa2iB3F0MsO7AW4lU0o81US4mmwLvAf7N/b1xJLuPBv"
    "Z4jXkp+bjj8va6TXkbMBvpjWUcGeePnbGI7khY8JW4HvOEIX4zNPrVL+Vj3dOyNpY76XK+VfIFe69D8wznZC3HhCcz/i61FuxPY0"
    "cRTmGIERKH6WgGMED5s/P93/+bm94fjOMj8Kc5XLWVtQnA7c9mF+PkrfMzuW+dL8eVtD/LDOPAPpCJF/R5+rB8Tag8I6km0YV8+c"
    "P9R2Qn8pYnmYa6WoR3iusjjUdJX0EVuPezHH0Elfj8hvLmJgNT8PiEEBZ4DPc0mmtapPGDh/D6lDGQel/sGV4xL3z32+4liCxGd5"
    "f4IwDo0t4+zSsQM32pQTB3/oOs4auMLdxiP5Bu+T57rudCXLEcWXa0fK3ZilMaF2lXmN7LtNkpH4V/f8hCMXckh7+eJTLtLS97Nr"
    "qNjLjpTVwf13fclL3WOjwhxuJH6P56QfbmKSBuZX3p90+HoyWr/Cvu27zdaxD46jm1tf6B0xlzwu1e/JOLRHvHGjbmK/X8i3yc8n"
    "8QSw9ep8GO9zfxfnM30e+KIuYeOmko59L+37TsSeatHAVluw27CVDnw2sQd1mp8GYRORB/jsu0PmJI6RkAuDME8yz32Pr7UKokd6"
    "2OhwvKDAJ+s5PhnX++yVCAsr1+eIapFT5MyIA2kSbgV2OBCeR86E8kW5o5PTLTfyALse/9YYRsxvEc9InJDzZjXNlo4fvu+D+6Tz"
    "x3G0hgosAdmRPthV5o4P1vAab5H7h+MtY+KcSH8DE1N8IJN5uUbArYg3gaNiOUzzasS9nuBd5SHWzXK05DHMLTjpr/mYc4wEv4P9"
    "6Kb8UmOwfvSsqb8563j7LJaR50cbxjXfOe/zRSLW3X2Ch6V+A+7L8mighww8U4X1cldw+uzPyxwJe0p53S3Se8Th6ZQD3gLnHs6Y"
    "a0f8JhL2gXS03uD8mo3M/6ackoRkg8aIe1Dsj+LgiHf5a5GzmcYjOea78PK5ME6a89J/HjfI4W3soTdwPRR7v/JMiIEih+TEsQTI"
    "OuaPsHv+eBu4m2KgpX6ztsk4ffiVYixXjFrEE/1v8QRyfXgePcQdKXeUc0zKPvu0xRwPfJbluRhZvJv8WsRoxPo01GKOb4QcZTwH"
    "dMf202Y/hfIIHuBYa0fcxljN6/X+/jpOh8fAOI7yQdp8/ZLUxeDAq1vYyUUvlp+Df4CNpuen41tce8XHE/LPHOTGIE8AvrlD5yCn"
    "F5z26nOU32t6dOebFTH/7lvM//u85gQ5xBnPMbSJiyGesXoejNPcOVy7TfjtVIEtwm/k0I/t+xye9vY2Rgv8dB3TnV1MeVyWH85f"
    "wP7H+QpwCfL0ZoITwHWx5iuTsXRvmfnhyEnYHEiuui2BESnu48Uu7k269FQRzxd/449SvPIYUAzIYlnNH6/PgQtDL1H4PMjL3iG5"
    "GAabBz4z1XMckY9cueIWlXkekVfjMH5xCGcu7Tted0rzDN7/u5hfMe6f5bsXckwLsktxQZItrYBV57h2TLkyrqbWPnMxc6MRCqyd"
    "xS7j1GcX56T6dCzWzBN5tMy9F/I5ObcSdl/Um+xofShPFjzznvRtnu+3c59zTkiam3vV8xzPkbiQ/77R68Jn5/xQEQvvZjwhr8kv"
    "73fyBZXTAT74AranxXU5hVgfcQpu4pA/OlLIZjzL4fq9ecb8Wm3kNCN/AHuNuRvMwZdbIptXHxIGdZstyY3wsZHQi+Dmm1pnEBHf"
    "JPi4ScmPinY2oPUawV8UMQHbb8iYfKarpY3tSR4p549WkWMirot84suMfFBb+heOCf4w9TetJXRQMhTjzfsIB+zhNh2z2+BZxHya"
    "lPeF+pWb+P/N/BRyS0WdhchtppoGP9NNsv4K+cZ1UcegVUtkx1lHsa9/U6OxIA64z7zYlfulHLrqZVJ6mEdHz9Ak/4uuWfBvrnnl"
    "nJM7UKom/Fjbcox3YFyNMVEHtgVryTInObqutHkW55RD9w45Br4foXbBb1HOoOV4Gn2P8rvE/AMrLvDMsVeYF4rJ8XWf8ZLrfF7L"
    "NU4uOLfuX/OVFC9EDhTnEFIcrSCPufjaD8InuD/7k2PMq68V7+eP1Qjr8uHG2b4aEF4BB5PGrvN7BXZb+N03e0alupYHMo54iJgn"
    "kkGaT+DDxLV38BN4j5h/tUdyeyB3/qM5CU7AOUGXc0O/uWfBF9Ne4IttCfMyZ9vacf500R9lnjnltdlnJv0HnoHruphjFn//ENjT"
    "5Lk25N/von7wam/y9icvM7yOdch6xg/HHAtv8f9YR+QpgJeYlB+ttzjG/lBzm8sfLuhn5CT8FfZmHFPMS5vUOUda1u5cqD4H8YaI"
    "95CogfsiLk76HFmutSO/N6JjWVzoLodI5qWn9WrhHP6w4jo7n3gM4jupPiz3Ge7vXfnFR/mHHeMyHX6Tq5cQ/4w6qolVAZdxBo+r"
    "sL8wqa8/h5Uh4sZNb4VcyXZ1RPmxpPspR4Ty3qlOIe9Te43/1n2QX2QQFmD/pvgMNfjz1Rh+kyr1E+Et0p8KyS3H8G0DnDWssib1"
    "yDmI7bSejzFZfDPWivbZIf6K4yy/e81o4Gj1wU3sRsxxxZiLOtrCcxAOKPpo1zwy8NMhMDX0YbL8tEl2WsBe/Bt7MHyWr0v5qKqo"
    "W6uka7NCrPc466DGTAnr/YVdGoCXhE4/QB+fsVYLl3ysMuP3c5fyzqgm8hzf57vl8qwQowkFV6F0KYbpIs8+jVcPKHZW2u5Suc7n"
    "/7Mf+aTGUtZlco2dR3vmLHKlp1xH6YvYRElwWbNirS6ucaow7ub8adTvrIyNK/J4KB9sQ34o7UfJf6Q2/3mNVNG+ceyM+Cif93dw"
    "6TcKOWkpx55dD3Uw+rxs3uRgZ7nHCtW+3vhpzDfB1pQoT7znIAe/bJku+dQl+C4O9gdsob4MFb9Te+2dqz/6HeX186JVeyVZ91rO"
    "arfB76jLR+Oh/ML7ujHYb4dtPPJXKKe5j7wLm+55cVnOkwX5oR5hjePT/Ilzj3LfKb8YMoA6boofzf0Us8Df8KLKFdeAC4QMFI4L"
    "HGSN03PYl83JXJHnsYAlLJH3ynE6urflvy82wGrV3WCpXdzRVLElBurmec2ODr+3Gj+qlZD54GvYhwvl+UkdTjiBa3a7v6ULwjz2"
    "wrzwfto8jgV8X28HPLJkbqkhZR/nd4tzvUnjpAb5L3c1g5RHRs9UT+1RWpvOMb3bOnyuP3vAxaV5kU9zcqHLCCsIX6A+gj9NMY29"
    "q3EdVcGHuOaCJx/wBcgHp3WbkN5ybezpllGhevEu6r3gI2Cs4EMmXkSy+2DdTOgucL0J5SPAxycugXOYC99Nx5cfP2QjJJ7oWpNb"
    "P3LPgJXoGSDqzpBTLzE2zq9Q3h5qQinuRDJc95Y+6vSwLsixoDgG4hAReJ8DXRM5gltZt4acnpBsnOR0qsgNQB005VjH0MVc7yvO"
    "u7kXPXOU3S86dv+p/Jy/9YOxZuM2kBcn5m0KvENjAR9HPjr/LevT5eek41BPFsX3tQUUC57oezwTaqKDgn1EDjvlPRylXqyS7uZY"
    "+U2u23d7JMVd1CcC9u/XO7hmijmyTzoJgc+F34P8G6qdu40xXq8dg7fsWLJfgfA9hH/N/yN/R4vdlqzXmfTX5jUHaSHxFa6tEV+K"
    "uH7qZ0HnUw5xJHLJXcoJib6rj8DnjcoIeBh9BizyXRceyxbsO3Ql9E+WewObpWAPDcg2kd/iqVSXp+2pZl2uDdf0cU8KGR9N7XZj"
    "+U3sKONMxJqyDWsOjgX8CywNboL4i033LGpnrrWI2pLzByhW2EltqqyLL53izBdGXgTm7EKxYNhx1PrUkWdhKaIO1j9Qvq3ECsyR"
    "FGzn+U62aC+vyd8wZL8Cdyy4JDyDSrwl5UBNx9tiDZEmzgWuRgzOOWJPm+BIaK2AYZArhvo9c1Q7CpyzKdQMeXxP4rLZTgn9NRR2"
    "FnvnWZ+V17Q2LO3vwPnG4xPjHu5XEZGPyPWacp6Q7y57DFA9I+PWy9uGaozl/mHf06H+AW07rRWP7nS75BGwZqJviXa11/QjeapY"
    "1pLvyM8SPUAyzAG+F30sUJ9En8vxH2geUIuJHF5rQfwe46dinjy4pcxG2/Oz2uV6JdRS8d4E746/YVfVI8vxOd2b/ay3AvptcJ6V"
    "lIel4OvrJ+Ig2T9CXTpwKtWz1EUt07VWC+OCfUbtXUtThG/PvhjkDLy3jDPKOsFurrYIckZ8euoz3dSL5WWPfrfZB7jjjjMbUzol"
    "LnxR5APi+lTDKrkQ1GjBF7/DIbd1fpTrlatN45q0FF/z/mwJ3QfMlu63Yh7EleO8uzbkIZsf4lNETtZV/nvgDNFz43jNb7rnfq5z"
    "Dz5Z8BBZbZyMi788yav9V8rMgvp8UFxE5Hs6nIMgZAh5CFxXv+N1oJ4k9L1ZI9fTQ/QFqfRq9xjtmWz9LRuLvFn0KgqpztQrx9RT"
    "ier/N5TznvYuodxl4deYyfM6qGvcJ7M1aZ55CT6P5BuN9tV+UBwHWOeIXGvYFXNLMQU/s8kP/ZKFrPfcoz4RdSCIAWW+AuvXC+T3"
    "WIyXpNclf7QSZzWJ3J+ifyzKO+tRWoOdGGv2XciYNfJ5TZSbej0+nziG72pXjRE4Y/F9dSjPp1opheRhPrzDKXvJy6TXpucN3Rbl"
    "2tm39+e6gqznRha3veqtUVy1yf+aC7z0ip43B1pX6OSE1pljEROKH/p71mvks5bsLckt6Tj0kwJOB1/XRs3HsrD3R/KaXKuMfb18"
    "Uht5o78Ke07gdCHvwCMVnp8Rz0HwNPe0WJcQSB+PemQBV1FvENF/gnyWcHZ+VCMorjPL1aHpSWUK20s9fnbXOh2Ve3u8J5QLG3pu"
    "A/giknwcxeiyvkj1Oa0DfKxiLeM3eUwpv3ddP75u3t5QzD7iPCXMJY3xzo6mPajAb75HGbcn4tvgrGUdEufOPMqXucb9r3trIPdr"
    "L5G5oLZDvtOBxsm4s0N8QJ9060j4sd43NazCH5S1d3ccANaLa2Xyc/ng3EEuRvVP8SQZz38OSv3G4xybJ71tluS7P+1tk1+32vOc"
    "QIFHBI+PPi3IH6p/DM/6fV+ENu9tPHuWn/tpKQ72bfUibJD+JHcbPbDA4Q9Y/9Wvz/9kPf6mvTz3C7J5rW0RPaG4n1au1xTi4UvE"
    "jYboTwYcy/0xGtLG1R7nh0PXhpQjmNXuObKPG2K6HA+HvYCdOPTszYU5HRu6okO6Y0qx9gM4TarhujypQ/kGj92c+yjPCTw94b6P"
    "bK7swp4W8VbnL9bxLWC98YBzEf3aSKb8H/pS4uLFWmBmJcvFkP394AvLcyblDDNH75G+Yj/zvocaYq3EVxjQzzadl2Hkr6H34Dns"
    "x7xQQY4HR7NRf6f+ZpaI41B/opvnEPkN9BzMySGvgnKY9JWy+oa3iT7TmEXOtwT/hb4vFQ3448DYlnzLBHHBRbAnWRlQnAE+sFyn"
    "IufdptoJoZ+vHL8F33qwR7418XbMw4HzqduKaQyHbOsbYhxBNNQs2268oQed7AVA/F8J8bS2yKVgPelwnTLwnHak2gniqNnHL7Gs"
    "/uCekfARsO+q4DSXvVEI3V7fizwPWlO1z/nY7eCV4j6Ut0w6vBcjp2bpA18m4vyxyfG9np3WAhx3A+w9tlfQiZTjDr7h57RjBPM4"
    "y28i+cDYqK8OcDQdW9L4UU8/uOmXIPDNXvpuazl36I1Ro1jbmntiZmOKH+Im9M+g2EnSzdbyGFDO5P0zPfl+7G6pL2G38YDzl3L5"
    "RT7XGDFZ5J/ccjMp1kTshp83dx2KDfw79R/dRgG1H7WGay90P9a9/X6yPLX+6P9YnZN4UvX9uJ+s6n6l03V/IdS4Xfpaba8tVN/z"
    "P37uPn+9JutJeLE3o31iV8yPN/PXkKjd99nH0as0mqWdYs/hpUfDPxyv8vr2/vLaGLwF++3uz8R+hVkZ68t37/PndPOHh+lSjx+1"
    "Yfjn5Y/y4tDfvL1tW5O19nMYVaxd8FbrvjZKkXky12sjmnVet4rbm7788fUZKmPPVDpfY735c9apnuPXS8WZHpaVRns3vux6Q7/3"
    "1V1V1+1d9cdgdGi/D/2pf3zdf2xNt3UZ29OVNp/+uXEX9vt6O9iNf6iqHfcG22bn69erP/ZezrXx62x6GX39VNzyrPZVS/xmFHnV"
    "cbicviB5Pa4fpsbqZfxuHmav6t7xDt2WuVGCf//3f/wX5nhz3oXcFPamQWwp3yB2iwax/7EUHWL/YyZaxJ6LHWJbQPbmuVcCyoiq"
    "lBUQeB0wxqiy7h/XQHl69ymzIKrJhlPqaETaCN6EDYYJXan6VLX4yZ1K1XCKKre0qvlf0E32fjzUgVOzmnZDMEfcFe9So25ptLt2"
    "ojPoC3vnsLioiEN2OXem0ojF42gSuqBKKa5Tx1lkXVDVIO6jVnfpfSZp5GVVr9xasO4de/L2Jrp9qgvyWjmStHh5fW8C12WII905"
    "puqiO+gUUYxZ49rB9Ho/snL3Vrer1Tdk9QjJ+xNoNsmEeedCd9Pr/SPqHhpes0jRmZMjbyUZGbizhJWjd0EWz5mzmNMI3DOma4/x"
    "owugGD9psneqtCwziltRJgNl+nHWUltUDyAyt+8ONvcdY6M6I8PfjBwC+RzT7q+iq1LWjdUL0qr4GVeBUhQYzGiHuqoGzzrPUsdX"
    "sLmQ/GCzEZHcAa8NRZgayD4RzFl9BSQW5f6HBcK1IFe5z7hTT+7/g3e8XpOqu3zOhlS6YKdkZhg6QF3Pv8y48vGYO24ierFL/Fru"
    "Osh+8tKoRv76sMa5aymzrBOql7seZ+10pRfD3Ycgb7KzVT27FkfY7NBG0BudaKlC01SGtEfR3cdDZANVzhmzwhY97Y6FfTWwfW2U"
    "WF9O7CC6n3yMsq6zetRITMNS4L3H/tdQcdz/39n0/7XOphvHbll1p8VZaj/0lbkDYkWFMdhGRC70JUVhgG6x56kjBtipCDK01Kmr"
    "WsMg/ZHQ+XpkVBtJ/QPryV1FsKfXJN896HC37FK13EZkBAD9ROEFFUGI/hsr6pL5EaEzlsxOzz5PUCk1rICZtQjVIWQTy2iH6L7c"
    "iJPRRFHrA0LKHepAahEjvcPekIwTMmibCnc8xfXKyBAlWbYHjqWRDH+eDWSikTcAFI8MHoqapV5B/jPqJA5EiS5p3Pmki8jfkrPz"
    "o3AxJ2TYydi3ah8YJMfcveZReNbJBis4XWVZ9HuKIHTbJipVjoTyjmxHnSpF/o90TYeiJUPSx/AAmqpNLFKPdAXYcsru/5hk99/0"
    "SK8jUzL1xl0ZbQMr8GErwhvBdy+o/DummXLwBNJMA8qy2VDGX3e0LmTOpRF/whogJ1GlBQyyaK2xdunzZucIuSFPu17ibpbo4kze"
    "oIxUnTnzqxFKWQpLlOHSp67Z6XWJ5WuEHOXMxkHRvOKYZPUbd0Nfi8hyzB1X3GXweu/RZhkfS0SgWQ9CnvacFTC5dh/L5qtVHYmu"
    "D/rjNUT0lWRBR1eE3lD5l//Izttp9csav2EjTpR1QNEoZhlg79AF0JfzGQu55OzJKnWBQJYeopONbH2IlS+JzgFYH/m8KTvJMlac"
    "X1o/w1arUBr9+/lsS/ZY7IO5vqpfRIcytS5/yw6VDu+xyYPqcJEdyZVLkEdl7S5PyAQcrD9pn5PX3Am4moNkHHKN5yEdgC6ro43P"
    "egRr2qNOUO2TrOQKzzpMqduooPsbGIIOoj/3DNDIaWnIpt1GlEmqJ5wRStnja3Q2oU6I2zSjk3Bbl7KVlzynC1HxB53ClWit4rUF"
    "a/BgnpDFNT7F10zd++cT8o4shTLphL5gJhr6Jn1mZsLh2Xcd7gYgOxMEm/Gl9YpK0gdVWtZW6ItsfuEpArN1TKr0J6yIuQbL2bbA"
    "zlp+TifL8/rQmy8B2A1R/YYKHKEzlOx7j5lOIWPvwWN2C9VYIlMVeg5/bwiXkDym4+wNxfeJMe7R9eg4uqF4tHepE8Lg8XXRRQa2"
    "y5nrtE5Dg6um5VpyRu31vtT10/oS88M+EGWkirXmObC+0rFIO0PXuM+8ofEwPgp5jKSLxfULWTCsn7GGHMVGF6pNZjvEHuVM/dz+"
    "fLrfrnYj3WuwbyV0dGqIDBVUO5Id3nHUru0cWV6HFfKdwFhXZZaVR3vwqu+G3GWFMnkVrp4eVvj7XHmfZdKx78hdM7gCiLHpAN2i"
    "q2w7eiXcB5Fad/lGXcmEXDLzR5lCRdtHLL+I6FS2nNETBWyr2BfiNyhgcvAMlEEG/0VUMZD+WF67hgFvbO5l62p35PXT/UEsH3fI"
    "ZnlacSbY8fpsKlg0vJ0DsnK7/1xZNdGbEBtjI4KADCeuDq2c0/nTk9MLomYZe5StUXpdjkrkMAkq16eka0XkCh3skKWATtDIyJZd"
    "w4Ls2WiugG2/RrbWLDzv1YYxNvk+qok3jKDSaKT2U7/rnL05hjIy2dfTYn7TB1WLl070hhaRbbVUKctkMy330yhkxB0kbmwH6zDq"
    "NMdvGfGRiaCjwwR0eERzCRk9Q2dyJlV17ZfgG0bp73XUvbc1wibT9RrUqb0qZSBmHQnZ4C7aYq5Y3n/1R7IClDtBb+BDioiekBve"
    "Y9dOcnwO/DI1/1n8+rBrJjDC/TOFyEAnFlk/iDFsoEcqhM9uniWPObijjHyu6eZJJ1LGSb3lifepR3KIDgI9VMaA5V1RF96n128U"
    "12ZOFQFtikpRZT6qB0ZxpdcQOJwwdk9kNpBO2+R0jvj+Fae93nZr0NEVasZvBaF5qLBPjUzAA2P7kqjw64kKe3ozhqiU4m5a1VeS"
    "U+qe82DfijUfUpcnVFSiq6wXER533j6bQWlSho9fPoE5Nt+oKmnGOIhsutBBn5FcC+7MqZN9omsZv7UWeB7iS3qiGiHqPrErtA/9"
    "qLLN9nykkA7I+yOvzzt+1ShDRkTRKKuqEcp5pgitUnmHfabIWbcz3ciuaoiKvRzv9QmvZw4ba7vfsRk52y/8MPIxtG1EawY2XHaT"
    "VfdSx5ahnzAXXH31wE7UbrLiXc4MSK/pL9UvgVkMv3geZd/Z2Ri6hNeogw468jFWW4nj4Hxe4RccKHI0aQ+og8aW7iFt1JyYc7NZ"
    "q5iJwrr8/h4iIgNds5uCO9TbW+rUSFhtTfwV+CrYELDpqBrtIntZX2w877x9ei908b+/D1fPiQxEj7LAgMeowyLfWxyjCp1f6Xig"
    "rwbcjYeqtZdpBS+ilw2qPrz5fsc8UpUA2WKuzoSd0xtrcV6qawmP3OhM6lJHz01dQ+hZ542C7cMz1P10/+eOiWcb1n7q1MlhMdik"
    "dv6xjafKvKc2Xtp18l+Pe3oLCOsrYKuPBTBYVMRDGfajiibRxZGuC/0KENswqIJPdjklu82Yk58RncQSeibq4IKulVThHlIlIMnu"
    "TFSCYT4xZmSTzm2xFvDb0Z0y5W65yxjjfHRIWNMa5zAnVxne7bvONpIdBFboRAzeVj915XWgR7GH1z8pc4Z8V32VqwADD8J+cXr9"
    "u3Mldy7Pu+JUUYVGukB+V3AlqS8io5JsfydKpg9EN4UrduBqf8qoU9PKYe7YBj/NXPvEEzQq4F8T7L/gtoNX3ibQW83u7YCM6rLP"
    "wnt/R+cxBv0f7wj3W5nWGMdYdglqqguvPN0i6rqW2UP0t0r8tHeGnvoLvCr2PNuM+Sf2jrTN6V55EfiA5yOTe4wx6j70x9I9MiW/"
    "ChlX9hO7UScOB9xXnd64ATu1jUSFNOSPurRpCuEeyQlImWwLXo14KomNrp8n4nOay0mZ5tWijhfEbbFOSP1tdJm7QOdvek+yEu5+"
    "lred4nSpbzNOZ0l+ZXfI/KCIExA/uCy8NS+6dpHmORWdi1gHUbcIyuINGWtAbgiHkU4ibhAcOnVqAE7vAFcj+xX+AfS2UpkMgdMn"
    "LiLP/CaZ1yz7WbyRb00dZ2m/kK4Hhhbxr/wzy+y/K2YzOQ7FWIG6pzhVflvapJx2xxoUsQP7kHwNxClM8Ow+69sH2CfrXJLH08UO"
    "hnrgRsz1FOZgyh2QBfaZdXz4Sy/p758Sz5wmiIBTx4eH+FZcv3T1e8LlM/wj5EnoacHTURVri7IF0QE2xa05nJp2yxE48m4fMI+z"
    "pOwA5v+QHcEVxcStcvce8aZEZI9MwD9ENXpr3wVxPKpW2XNsZ8znr6mqWVaSIB5pCD9arNXmkY6d4v9PIYti3jMdTc8Xb7/DcOLH"
    "uOkoo7/KZ9xmx64dZQrcsYjZ4PwGVRlSBa4dFbqni0ogztwU3af5/xTTyTfd3etuf2lS3JH4Z/I/nmW13sZ9X2XcjeO6HnWdoOpq"
    "GcObK/3bTt55+y0wXx5PdfQINkDybXFEGNwHjzY+G6VpCTG9JXHaupwj0QFKVgATxrzr6jV/gN2/kxnxNrIqd02C73r7rBvh811l"
    "IYtnrMQYsE7n/jCEb84cKjialpAfod9kVbga5b7b/Vu68SorV124chcUv52WVMoG2txy6NxZLYs1iGrs38H9aRarqHLP9gliGNBX"
    "bEvCbY4LucV+33O5S8qmRDyF7MotNyn4/ty1AdnEWFknFHRg+/qmugyn5PTe9Hyv9zI8qm6PvVHid6Mqxcx3j334l5wO7z/Onm2/"
    "PNONrE/QnSH00H0TWV3reXTXVeIiu7+Dl4fBl8/THSbz98X0CDtN+KwFDmcwammuzfGpbS6ORJlEBlcfkSyg8dk1rtTO3qb3dL1v"
    "eR5PZnRNmL/i6r1z7i1ir7p4QyhnrlOn/Lmsmr3df/wmsWGFeUvC9sDG12dQxfjRlegPqjx4YNNIh22zDLecf/hwfCRPiTnIOqhO"
    "TO4Q6gh/njHlDHzNPDL8Qqxr1GIcXZQbaa9QGfWUe2b8SviTZYtj/j3CP8ga7nIsI079kBFiodkaiDc1cGYb6bc59Na3Pr+4z0Dw"
    "JcAaqe+C6107J6hUxWGUuMJQQ+fPb/md7LqUYfgEGw7SsX/Jz0i+RqLLF70xhnSeqAyEzoufjGmR73IFPS2fmbLIk0dvnEFHMZPf"
    "tio7D4luWItn/EudMNvdMXTVxnyf6mOnv0+rBlFlJWOa9l7IZEC+IO+Xj7GQr8dV+kV5FW+jMVI9JKsjsIZ5/jLNZhQ6J9vX33Jd"
    "JWQdDquMV7uR8lO+bVml7OScLQbuDFv09jvEGVo235/iuRZ1cRvMSA6XJuYNOLd2gyGlD55mmwJ3Vamqkqp/5tSliSoHH8wzH6e4"
    "xD+Dm7LnjzfXGJu+o/3Zhz7rP/BnvrPJ105LBZlj2cpwz3W9aE0yX9af1FPd89d2jn3aWz6J37BFcRlZoXAMvue98Lbg5QvmCLF2"
    "kWNzh0uuPBxjYBnT4XPXXKklPr/BEJIXeYSH8zwkyRXlBJ2rsqOPfeVYrhVAGSZgvrDtwh7CwHTYH9x0szh7jh+4xhdkDlsxtvBA"
    "z19jokLHv6GzusCemsiXAKaT10I38ccxiewaaQ5Fts86zAGmeVJ77jijVqUfC777nHEPzF1QXFbixCwu76U2NO3MFNWeZ4anb5/O"
    "d22Cnb3PcSIZqF7YH7jmee1Te9W98w2g31QZl8B3urfxHZXup8s4rXhrtk6fK9UR7Blxj7fxti/K6OeYtiZzY1ppTouQneL9wxu+"
    "3B/YsYN8r+RrFMPHHSmExz910YV41Wtc5QwyBC4PemFCbwd3qLKJuwUR3horEp8WcmiufxOWwzMhF+cG/y656pT290VURws7xB2s"
    "RLeodU6eo17GSXKFuKj2LHOuTSr/OP/2HhTLJE4jZ+8oN8KpcjcscS2uIE/x/G18/54b6Qz4sym/8YbvT924OBY3FR1w192Jcrv2"
    "1D2K78HVb+wncHcl+kx0VrqXF9kZDvfVdgU92ePuAgZzj3neEHtlL/nRA+3BbrQO+peafAbhY6KDW/qsMeK8aWy7cP6Xczd+2cmT"
    "5iDzJ7ZyjLLDE2GJAv4UfFOa+8l+S9rtSM8fk12U6DmdgSXnX3wG/FbklcRadMyvnG98kVUOue5PutBVsAHeWbxFXuYVCZ0qux/k"
    "zn+lz9JKiiwnYCUraBJwZ1ddxrEKxqjcJbugD++w/tUPyzo9pd2duKNTxr1GKVdSYT9vUpJdM9qyGwn8MHNBHa65c8kaOqgzipN3"
    "S632LCcWMrlMVlnHBu5yWYP/UYmQ6/RFHKKLOBvpbHBSZeJjwC+/5GzllnOhkEOLYyF07q8nurrNb+dMc4CY45GVCUuqVFMRywvw"
    "dlBUhl5aqCatx33C/CP8NKd4w3bthDea41hN6TdRzTWqqRRXNPE3xWuh57I8W8qLno501YzEnEEfEC9GMa31PecOPHAOiZvcs2yA"
    "bxPVEyHNM8kb8g49xrO4v9q/4LP2y4Y44utcb3PnEW6qRyJWX/c+MW6d4oZtPZp0wqUb6Zwfgrdj7mT+i8I2vdnnOM00Mug7R/5O"
    "p4BTRFexKMftASVb9EYtcA+YF/axsEcRi0L3iBJ3Xkjz8bkS8EleM3SnpuSrGT/OdSPNNRedlMSb1YQdDxMpk5JL570iu/i+cF2A"
    "xJRpfjFwBDopjPU95lxU6tf+Mg/sJo/F3vyV3/jRqMt8UsrJEbmjk6F8qw/2Md4A0UoxxXx4gyfEPRfZW5XyOL+gW6gaSuzh2/tj"
    "b5zebyqgH/uGNB9H7lgy66A6t7nGfqIKUie+dnCStQaQFWOYey7KkX3wlgeMi9+8J3zXCmE15H6F9/PeqNBnB8LQXdqTDamHqCq7"
    "ibfTUQxW5KUgF8BKRJcd8H5cORVE3Qf5dJAd0SW4A7wIee4KbEpV/syrfIrcwToq8d4drTpGR8nR0K6+53A/dVV9zJd8f03ER/Q1"
    "PXvqW2ZdpDg3ifXC5vY+evMIvRPS2wSecTGP5SA7JrpNpXn/vaVeMtvpXIXUoYxywkjXPsw/ZIxOVXlXvc7XhF5nvsxcwN9eTJFP"
    "6/DnXdrL8CtJvxKueOq3P7CBnDNPdl3Et7KaB4PyVUX1cUJvmiqOp1AjcldjgYrXCvPkDXpWL+UArpiX8rNzY/FKSjRhbBo/eTvJ"
    "bfeCov9O9RgfQ8ZKnJsLH5A4BPp8PVGrS+ryMFHf7uVH1nLM6S3tkcjrFTk+WRepyAemgUxRd/PlrPlkXtvuureSlXWi+9cDWSXf"
    "N3tbuswL5njJnvcm+YQiV/iBX9vHeKgr1FTmraPbFOLy8HvAJdjE1XBuuis7R02pc+1QXk+jvMpi7vp7kr29baFztTh3Hrm+FZLk"
    "CW8DvnZgC+Xb27gug+JYt52ZZG6y88IdI0QXSpozcDEPcnSfymHWkYSqgRczyB3kMKI3XtI9vr/Ot3qXOk/cvOXtQRcm4CkZwwuu"
    "9SkhvRE7EXUpmKuJQ/Olkw/KeczpXmuzXwu96n9xJ3f2IUPuugA5+jm94ee4k9ex8N14jjfDWA5zt6hjuj1fVrbTG1Lb0z3mh94o"
    "QW/tEDkGCb1hgWrb1Ky2Ld+Bq9htS+TE8htPivlct3Ea+GmUZ2FQPY+M8dzv90LXlLSLE3UqQmc3d5irx8reUJ/fgybHb7ryudIK"
    "UdSvyU4GpogvC/0uu2E/1pnQI4E+Un7Djouf2/N6D/EBz/mul+GNjGP5RXzzLeYQayf10E0eKcWJ024BD2w+OuhblBeX2Q9pq9Gx"
    "FJ1rgDVTzgRYNRHV1uyX4q2MRUzhUhfLqC5kbyX1I+ZFj96iv3HffNX7047U7COIroxfORsLn1jrWHbFnqiuZqNea6S8EA6W1e6U"
    "6yb9IMSaoNdkt0XiVdHVoNjt6D5e82T806hQ4U7xfYpdLkU9glE1zpy3VXhDkFw34iSRe01yV6eO+w/1eeHc7O1/6Op6rRjnN6oL"
    "Lu93q86DYsxe7gfyIxHbTXNF1vRGFH4LDL21QvpdbDuQF9cVvgLPR/eWL3w25t+oWhfc5Prh+ArXW/XXj87xObYCzlxWrotOBFxX"
    "g3peR3BEnHdVyD8HVwh8p1VF7MCpfsmaqS/EPpFrVfmanPWspilXn7hP6wlRV4t4MHAf5dyAQ0lrVajmEDqKuqfsPxzrTG9ySPfq"
    "1c+21qzXuFtXxZ5J7ps65BGe+Zikeo7e9oy3kaHL+3whaqCIW+JOeleu9EJdj9MuRBSDl58zVp0Ijh/8TYV4R6XfiF9v9bB8A0ro"
    "0hvpxNui1bT7oLDZ1a1LewB+wd/rlvetP5Ifv32da193NGsgugMTXxhElCuKOCLyMCiGxDV3FCO52st7vCy6ABW6xUocgW4saW0Y"
    "xQr588s9BsPYuCPuQ4wg+DvsI+6qhhy7FzX/1kNPjv1ZnnGKtziPKrnziwW321xTfdzegA/JbxtKu/aNqQMax0l2TzrzMbbpinmi"
    "XLqzl/k5VHPCuaLfdOejHM/qPn8/cOYK5fPCx+d63Pfojd6sQh3o19TRh33IVOcKjH7vdyEONFINO/1NNgY5WeDFA1nzl9Wey1rf"
    "ipAPp8qd94QsxN1cN4duvD/1NugdP3tXWi9GvzffnLrBQl29rf8YOYOvP996sz925dPHvm62RrVWsK2FzV0YaH80zMYvf/zz/b3h"
    "RpPpy/jjLdSMTktZV4+RWR9bux/desM/NoxxE90e6srFDKKXUa/8Z22jjaY/Ok23YpvTaSU8edV667U2in8Zp8WlM6iYytish+vX"
    "Bjb6qjLq/VluxY6X9DueVa3Z7fFi+edl3Xl//xW/bEo/yuc4Ns6fjUbYbI27837ktMZR//xz+/HHYHhZ/Bwcg/fG1qiuXz9qv1Zf"
    "pYpuzs/2QBtvB+jdHXW6h/alY7ZW/jwcxcb0a75zK5eXcffwdlnXo0Oj0bGPQdN6e2svqrPdHDW+9T+Sz+3729ubsvbe9p2PtRIO"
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
    tags = "," + "".join("s" if isinstance(a, str) else "f" if isinstance(a, float) else "i" for a in args)
    out = pad(addr.encode()) + pad(tags.encode())
    for a in args:
        out += pad(a.encode()) if isinstance(a, str) else struct.pack(">f", a) if isinstance(a, float) else struct.pack(">i", a)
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


# The virtual mixer (Mixer window): every strip's fader / mute / name, kept in sync with /xremote.
# key -> (OSC base, default name); DCAs have no "/mix" part and no meter.
X32_STRIPS = [("ch", 32, "/ch/%02d", "Ch %d"), ("aux", 8, "/auxin/%02d", "Aux in %d"), ("fx", 8, "/fxrtn/%02d", "FX return %d"),
              ("bus", 16, "/bus/%02d", "Bus %d"), ("mtx", 6, "/mtx/%02d", "Matrix %d"), ("dca", 8, "/dca/%d", "DCA %d")]
X32_MIX_MAINS = [("main", "/main/st", "Main LR"), ("mono", "/main/m", "Mono / Centre")]
X32_SCENES = 100
X32_MIX_ACTIVE_S = 15        # the window asks every second; sync stops this long after the last ask (unless "watch" is on)
X32_MIX_QUIET_S = 2.0        # a fader moved in one go = one log line, written this long after it stopped
X32_ASK_GAP_S = 0.05         # 8 questions per gap: a real M32C dropped answers when ~340 were asked at once (Osaka, 30 Oct 2026)
X32_MIX_RETRY_S = 2.0        # values still missing are asked again this long after the last question went out
X32_SET_HOLD_S = 0.8         # after Show Monitor sets a value, other values for it are the desk's late old answers (a real M32C
                             # answered a question sent right after a mute with "unmuted": MUTE lit only on the 2nd click)
X32_SET_CONFIRM_S = 1.0      # ... and it's asked back this long after the set


def x32_strips():
    """key -> {kind, n, fader path, on path, name path, default name} for every strip the Mixer window shows."""
    out = {}
    for kind, count, base, default in X32_STRIPS:
        for i in range(1, count + 1):
            b = base % i
            mix = b if kind == "dca" else b + "/mix"
            out["%s%d" % (kind, i)] = {"kind": kind, "n": i, "fader": mix + "/fader", "on": mix + "/on",
                                       "name": b + "/config/name", "color": b + "/config/color", "default": default % i}
    for key, base, default in X32_MIX_MAINS:
        out[key] = {"kind": key, "n": 0, "fader": base + "/mix/fader", "on": base + "/mix/on", "name": base + "/config/name",
                    "color": base + "/config/color", "default": default}
    return out


X32_STRIP_INFO = x32_strips()


def x32_fader_db(f):
    """The desk's fader position (0..1) -> dB, the X32 / M32 fader law (0 = -oo, shown as -90)."""
    f = max(0.0, min(1.0, float(f)))
    if f >= 0.5:
        return f * 40 - 30
    if f >= 0.25:
        return f * 80 - 50
    if f >= 0.0625:
        return f * 160 - 70
    return f * 480 - 90


def x32_db_fader(db):
    """dB -> fader position, rounded to the desk's 1024 steps (-90 or less = all the way down, +10 = the top)."""
    db = max(-90.0, min(10.0, float(db)))
    if db < -60:
        f = (db + 90) / 480
    elif db < -30:
        f = (db + 70) / 160
    elif db < -10:
        f = (db + 50) / 80
    else:
        f = (db + 30) / 40
    return round(max(0.0, min(1.0, f)) * 1023) / 1023


def x32_db_text(f):
    db = x32_fader_db(f)
    return "-oo" if db <= -89.9 else "%+.1f dB" % db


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
        # virtual mixer: read only while a Mixer window is open (mix_until) or a device asks to watch the desk (mix_watch)
        self.mix_lock = threading.Lock()
        self.mix, self.mix_until, self.mix_watch, self.mix_queue = {}, 0.0, False, []
        self.mix_paths = {}            # OSC path -> (key, field)
        for key, st in X32_STRIP_INFO.items():
            self.mix_paths[st["fader"]] = (key, "fader")
            self.mix_paths[st["on"]] = (key, "on")
            self.mix_paths[st["color"]] = (key, "color")      # the scribble strip's colour (0-15, 8+ = inverted)
            if st["kind"] == "dca":
                self.mix_paths[st["name"]] = (key, "name")
        for i in range(X32_SCENES):
            self.mix_paths["/-show/showfile/scene/%03d/name" % i] = ("scene", i)
        self.mix_paths["/-show/prepos/current"] = ("scene", "current")
        self.scenes, self.scene_cur, self.scenes_at = {}, None, 0.0
        self.ours = {}                 # (key, field) -> [(value, time)]: what Show Monitor set lately (its echo isn't "changed on the desk";
                                       # a quick drag sends several values, and the desk may answer an older one after the next is sent)
        self.pending = {}              # (key, field) -> {old, new, at, by}: changes waiting to be logged
        self.quiet_until = 0.0         # after a scene recall: the flood of changes isn't logged one by one
        self.sock, self.xremote_at = None, 0.0
        self._name_queue, self.next_ask, self.next_missing, self.missing_tries = [], 0.0, 0.0, 0
        self.held = {}                 # (key, field) -> (value Show Monitor set, until): the desk's other answers ignored till then
        self.confirm = {}              # OSC path -> when to ask it back after a set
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

    # ----- virtual mixer -----
    def mix_active(self):
        return self.mix_watch or time.time() < self.mix_until

    def mix_want(self):
        """A Mixer window is open: keep the faders / mutes in sync for a while."""
        self.mix_until = time.time() + X32_MIX_ACTIVE_S
        self.last_use = time.time()

    def strip_name(self, key):
        st = X32_STRIP_INFO[key]
        n = self.names.get(key, "") if st["kind"] != "dca" else (self.mix.get(key) or {}).get("name", "")
        return n or ""

    def label(self, key):
        """'Ch 1 Main Audio L' (the number always, the desk's name when it has one)."""
        st = X32_STRIP_INFO[key]
        nm = self.strip_name(key)
        return st["default"] + (" " + nm if nm and nm != st["default"] else "")

    def _mix_got(self, key, field, val, by=None):
        """A value from the desk (a reply, an /xremote push) or one Show Monitor just set (by = who)."""
        now = time.time()
        with self.mix_lock:
            h = self.held.get((key, field))
            if by is None and h and now < h[1] and not (abs(h[0] - val) < 0.0006 if field == "fader" else h[0] == val):
                return             # the desk's late answer from before our set (asked again at X32_SET_CONFIRM_S)
            if key == "scene":
                if field == "current":
                    old, self.scene_cur = self.scene_cur, int(val)
                    if old is not None and old != self.scene_cur and by is None:     # a scene recalled on the desk: one line for it,
                        self.quiet_until = now + 5                                  # not one per fader it moved (before or after)
                        for k, p in list(self.pending.items()):
                            if p["by"] == "desk" and now - p["at"] < 1.5:
                                del self.pending[k]
                        self.pending[("scene", "current")] = {"old": old, "new": self.scene_cur, "at": now - X32_MIX_QUIET_S, "by": "desk"}
                else:
                    self.scenes[field] = str(val).strip()
                return
            s = self.mix.setdefault(key, {})
            old = s.get(field)
            s[field], s["at"] = val, now
            same = old is not None and (abs(old - val) < 0.0006 if field == "fader" else old == val)
            if old is None or same or field == "color":
                return
            mine = [v for v, at in self.ours.get((key, field), ()) if now - at < 60]
            if by is None and any((abs(v - val) < 0.0006 if field == "fader" else v == val) for v in mine):
                return             # our own change coming back
            if by is None and now < self.quiet_until:
                return             # part of a scene recall
            p = self.pending.get((key, field))
            if p:
                p.update(new=val, at=now, by=by or "desk")
            else:
                self.pending[(key, field)] = {"old": old, "new": val, "at": now, "by": by or "desk"}

    def drain(self, quiet=X32_MIX_QUIET_S):
        """Changes that settled (nothing new for `quiet` s) -> [(by, words)], for the event log."""
        now, out = time.time(), []
        with self.mix_lock:
            for k, p in list(self.pending.items()):
                if now - p["at"] < quiet:
                    continue
                del self.pending[k]
                key, field = k
                if key == "scene":
                    nm = self.scenes.get(p["new"], "")
                    out.append((p["by"], "scene %02d%s recalled" % (p["new"], ' "%s"' % nm if nm else "")))
                elif field == "fader":
                    if abs(p["old"] - p["new"]) >= 0.0006:
                        out.append((p["by"], "%s fader %s -> %s" % (self.label(key), x32_db_text(p["old"]), x32_db_text(p["new"]))))
                elif field == "on":
                    if p["old"] != p["new"]:
                        out.append((p["by"], "%s %s" % (self.label(key), "unmuted" if p["new"] else "muted")))
                elif field == "name" and p["old"] != p["new"]:
                    out.append((p["by"], '%s renamed "%s" -> "%s"' % (X32_STRIP_INFO[key]["default"], p["old"], p["new"])))
        return out

    def _send(self, *msgs):
        sock = self.sock
        if sock is None:
            raise OSError("not connected to the mixer")
        for m in msgs:
            sock.send(m)

    def set_strip(self, key, field, value, by):
        """Move a fader (value = dB) or mute / unmute (value = True = muted) on the desk. -> (ok, words)."""
        st = X32_STRIP_INFO.get(key)
        if st is None:
            raise ValidationError("Unknown mixer strip: %s" % key)
        if field == "fader":
            try:
                db = float(value)
            except (TypeError, ValueError):
                raise ValidationError("The fader value must be a number of dB.")
            if db != db:
                raise ValidationError("The fader value must be a number of dB.")
            f = x32_db_fader(db)
            msg, val, path = _osc(st["fader"], float(f)), f, st["fader"]
            words = "%s fader to %s" % (self.label(key), x32_db_text(f))
        elif field == "mute":
            on = 0 if value else 1
            msg, val, path, field = _osc(st["on"], on), on, st["on"], "on"
            words = "%s %s" % (self.label(key), "muted" if value else "unmuted")
        else:
            raise ValidationError("Unknown mixer change: %s" % field)
        with self.mix_lock:                       # noted before sending: a quick desk answers before _send returns
            now = time.time()
            self.ours[(key, field)] = [x for x in self.ours.get((key, field), ()) if now - x[1] < 60][-19:] + [(val, now)]
            self.held[(key, field)] = (val, now + X32_SET_HOLD_S)
            self.confirm[path] = now + X32_SET_CONFIRM_S
        self._mix_got(key, field, val, by=by)
        try:
            self._send(msg)                       # set; asked back a second later (asked at once, the desk answers the old value)
        except OSError as exc:
            return False, "Couldn't reach the mixer: %s" % exc
        return True, words

    def recall_scene(self, index, by):
        try:
            i = int(index)
        except (TypeError, ValueError):
            raise ValidationError("Pick a scene.")
        if not 0 <= i < X32_SCENES:
            raise ValidationError("Scenes are numbered 00 to 99.")
        try:
            self._send(_osc("/-action/goscene", i))
        except OSError as exc:
            return False, "Couldn't reach the mixer: %s" % exc
        with self.mix_lock:
            now = time.time()
            self.quiet_until = now + 5             # the desk now sends every value that changed: one line for the scene
            self.scene_cur = i
            self.held[("scene", "current")] = (i, now + X32_SET_HOLD_S)
            self.confirm["/-show/prepos/current"] = now + X32_SET_CONFIRM_S
            self.pending[("scene", "ours")] = {"old": None, "new": i, "at": now - X32_MIX_QUIET_S, "by": by}
            self.next_full = now + X32_SET_CONFIRM_S    # read everything again (once the desk has loaded it)
        nm = self.scenes.get(i, "")
        return True, "scene %02d%s recalled" % (i, ' "%s"' % nm if nm else "")

    def _mix_missing(self):
        """The questions whose answers never came (fader / mute / colour / DCA name / scene name)."""
        with self.mix_lock:
            q = []
            for key, st in X32_STRIP_INFO.items():
                m = self.mix.get(key) or {}
                q += [st[f] for f in ("fader", "on", "color") if m.get(f) is None]
                if st["kind"] == "dca" and m.get("name") is None:
                    q.append(st["name"])
            if self.scene_cur is None:
                q.append("/-show/prepos/current")
            if self.scenes_at:
                q += ["/-show/showfile/scene/%03d/name" % i for i in range(X32_SCENES) if i not in self.scenes]
        return q

    def mixer(self):
        """Everything the Mixer window draws."""
        strips = []
        with self.mix_lock:
            mix = dict((k, dict(v)) for k, v in self.mix.items())
            scenes = sorted((i, n) for i, n in self.scenes.items() if n)
            cur = self.scene_cur
        for key, st in X32_STRIP_INFO.items():
            m = mix.get(key) or {}
            db = self.db(key) if st["kind"] != "dca" else None
            f = m.get("fader")
            strips.append({"key": key, "kind": st["kind"], "n": st["n"], "default": st["default"], "name": self.strip_name(key),
                           "db": None if db is None else round(db, 1), "fader": None if f is None else round(f, 4),
                           "fader_db": None if f is None else round(x32_fader_db(f), 1),
                           "mute": None if m.get("on") is None else not m["on"], "color": m.get("color")})
        have = sum(1 for x in strips if x["fader"] is not None and x["mute"] is not None)
        return {"live": self.live(), "model": self.model.strip(), "error": self.error, "strips": strips,
                "synced": have == len(strips), "read": have, "total": len(strips), "watch": bool(self.mix_watch),
                "scenes": [{"i": i, "name": n} for i, n in scenes], "scene": cur}

    def _run(self):
        sock, next_sub, next_names = None, 0.0, 0.0
        while not self.closed:
            try:
                if sock is None:
                    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    sock.connect((self.host, self.port))
                    sock.settimeout(0.5)
                    sock.send(_osc("/info"))
                    self.sock, self.next_full = sock, 0.0
                now = time.time()
                if self.mix_active():
                    if now >= self.xremote_at:     # the desk pushes every change for 10 s after this
                        sock.send(_osc("/xremote"))
                        self.xremote_at = now + 8
                    if now >= getattr(self, "next_full", 0.0):     # read everything (again: UDP can lose a push)
                        self.next_full, self.missing_tries = now + 60, 0
                        q = []
                        for st in X32_STRIP_INFO.values():
                            q += [st["fader"], st["on"], st["color"]] + ([st["name"]] if st["kind"] == "dca" else [])
                        q.append("/-show/prepos/current")
                        if now - self.scenes_at > 300:
                            self.scenes_at = now
                            q += ["/-show/showfile/scene/%03d/name" % i for i in range(X32_SCENES)]
                        self.mix_queue = q
                    elif not self.mix_queue and now >= self.next_missing and self.missing_tries < 5:
                        self.next_missing, self.missing_tries = now + X32_MIX_RETRY_S, self.missing_tries + 1
                        self.mix_queue = self._mix_missing()     # the real desk drops answers when asked too fast: ask those again
                else:
                    self.xremote_at, self.next_full, self.mix_queue = 0.0, 0.0, []
                if self.confirm:
                    with self.mix_lock:
                        due = [p for p, t in self.confirm.items() if now >= t]
                        for p in due:
                            del self.confirm[p]
                    for p in due:
                        sock.send(_osc(p))
                if now >= self.next_ask and (self.mix_queue or self._name_queue):
                    self.next_ask = now + X32_ASK_GAP_S          # a few questions at a time, at a steady pace (a burst loses replies)
                    q = self._name_queue or self.mix_queue      # names first: they label the strips
                    for path in q[:8]:
                        sock.send(_osc(path))
                    if q is self._name_queue:
                        self._name_queue = q[8:]
                    else:
                        self.mix_queue = q[8:]
                        if not self.mix_queue:
                            self.next_missing = now + X32_MIX_RETRY_S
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
                sock.settimeout(X32_ASK_GAP_S if self.mix_queue or self._name_queue else 0.5)    # keep the pace without meters too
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
                sock, next_sub, next_names, self.sock = None, 0.0, 0.0, None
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
                old = self.names.get(key)
                self.names[key] = args[0].strip()
                if old is not None and old != self.names[key] and key in X32_STRIP_INFO and self.mix_active():
                    with self.mix_lock:
                        self.pending[(key, "name")] = {"old": old, "new": self.names[key], "at": time.time(), "by": "desk"}
        elif addr in self.mix_paths and args:
            key, field = self.mix_paths[addr]
            v = args[0]
            if field == "fader" and isinstance(v, (int, float)):
                self._mix_got(key, "fader", float(v))
            elif field == "on" and isinstance(v, (int, float)):
                self._mix_got(key, "on", 1 if int(v) else 0)
            elif field == "name" and isinstance(v, str):
                self._mix_got(key, "name", v.strip())
            elif field == "color" and isinstance(v, (int, float)):
                self._mix_got(key, "color", int(v) & 15)
            elif key == "scene" and field == "current" and isinstance(v, (int, float)):
                self._mix_got("scene", "current", int(v))
            elif key == "scene" and isinstance(v, str):
                self._mix_got("scene", field, v)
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
        used, desks = set(), {}
        for d in devs:
            rdr = self.reader(d.get("audio_host") or d["host"], d.get("audio_port"))
            used.add((rdr.host, rdr.port))
            self.evaluate(d, rdr)
            desks.setdefault(rdr, []).append(d)           # every reader here is an X32 / M32 desk
        for rdr, ds in desks.items():
            rdr.mix_watch = any(d.get("x32_watch") for d in ds)
            self.log_mixer(rdr, ds)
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

    def log_mixer(self, rdr, devs):
        """Mixer changes that settled -> one INFO line each on the desk's own card (else the first card that shows it)."""
        changes = rdr.drain()
        if not changes:
            return
        own = [d for d in devs if not d.get("audio_host")] or devs
        by = {}
        for who, words in changes:
            by.setdefault(who, []).append(words)
        with self.m.lock:
            real = self.m._find(own[0]["id"])
            if real is None:
                return
            for who, items in by.items():
                text = "; ".join(items[:6]) + (" (+%d more)" % (len(items) - 6) if len(items) > 6 else "")
                self.m.add_event("INFO", real, ("mixer: changed on the desk: " if who == "desk" else "mixer: set from Show Monitor (%s): " % who) + text)

    def mixer_reader(self, dev):
        if (dev.get("audio_src") or "none") != "x32":
            raise ValidationError("The Mixer window is for a Behringer X32 / Midas M32: set this device's Audio levels to X32 / M32.")
        return self.reader(dev.get("audio_host") or dev["host"], dev.get("audio_port"))

    def mixer_allowed(self, dev):
        """Look-only unless a card on this desk has "Allow control from the Mixer window" ticked (Boss, 30 Oct 2026)."""
        key = (dev.get("audio_host") or dev["host"], int(dev.get("audio_port") or X32_PORT))
        with self.m.lock:
            return any(d.get("x32_control") and (d.get("audio_src") or "none") == "x32"
                       and (d.get("audio_host") or d["host"], int(d.get("audio_port") or X32_PORT)) == key
                       for d in self.m.devices)

    def mixer_detail(self, dev):
        rdr = self.mixer_reader(dev)
        rdr.mix_want()
        out = rdr.mixer()
        out["host"] = rdr.host
        out["control"] = self.mixer_allowed(dev)
        return out

    def mixer_command(self, dev, data, who):
        """{action: set, key, fader (dB) | mute (bool)} or {action: scene, index} -> (ok, words)."""
        rdr = self.mixer_reader(dev)
        if not self.mixer_allowed(dev):
            raise ValidationError(MIXER_LOOK_ONLY)
        rdr.mix_want()
        act = data.get("action")
        if act == "set":
            if "fader" in data:
                return rdr.set_strip(str(data.get("key") or ""), "fader", data.get("fader"), who)
            return rdr.set_strip(str(data.get("key") or ""), "mute", bool(data.get("mute")), who)
        if act == "scene":
            return rdr.recall_scene(data.get("index"), who)
        raise ValidationError("Unknown mixer action.")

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


MIXER_LOOK_ONLY = ("This desk's Mixer window is look-only. To change faders, mutes or scenes from Show Monitor, "
                   "tick \"Allow control from the Mixer window\" in the desk's Audio levels (on the show laptop).")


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
    if "x32_watch" in data or not existing:        # Mixer: keep the faders / mutes in sync and log changes on the desk all the time
        dev["x32_watch"] = bool(data.get("x32_watch", False))
    dev.setdefault("x32_watch", False)
    if "x32_control" in data or not existing:      # Mixer: look-only unless ticked (faders, mutes, scenes from Show Monitor)
        dev["x32_control"] = bool(data.get("x32_control", False))
    dev.setdefault("x32_control", False)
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
    "telegram_token": "", "telegram_chats": "", "telegram_topics": {},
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
TG_TOPIC_WORDS = {"alerts": "alert", "alert": "alert", "attention": "alert", "show": "show", "reports": "report", "report": "report"}
TG_TOPIC_LABELS = {"alert": "Alerts", "show": "Show day", "report": "Reports"}
WEEKDAYS = ("Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun")


def clean_alerts(data, current):
    out = dict(current)
    for key, default in ALERT_DEFAULTS.items():
        if key not in data or key in ("mute_until", "telegram_topics"):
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


def telegram_text(chat, text, thread=0):
    """sendMessage's fields. thread: the group's topic (0 = its main chat, General)."""
    out = {"chat_id": chat, "text": text[:4000], "parse_mode": "HTML", "disable_web_page_preview": True}
    if thread:
        out["message_thread_id"] = thread
    return out


def telegram_document(token, chat, filename, data, caption="", ctype="text/html", thread=0):
    """Upload a file to a Telegram chat (multipart form, like a browser would)."""
    if not token:
        raise ValueError("no Telegram bot token set")
    boundary = "----showmonitor" + uuid.uuid4().hex
    parts = []
    for key, value in (("chat_id", chat), ("caption", caption), ("parse_mode", "HTML")) + ((("message_thread_id", thread),) if thread else ()):
        parts.append(("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, key, value)).encode("utf-8"))
    parts.append(("--%s\r\nContent-Disposition: form-data; name=\"document\"; filename=\"%s\"\r\nContent-Type: %s\r\n\r\n"
                  % (boundary, filename.replace('"', "'"), ctype)).encode("utf-8") + data + b"\r\n")
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/sendDocument" % (TELEGRAM_API, token), timeout=60, raw=body,
                      ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the file")
    return reply.get("result")


def telegram_photos(token, chat, photos, caption="", thread=0):
    """One picture (sendPhoto) or an album (sendMediaGroup, up to 10) with an HTML caption on the first one. photos = [(name, jpeg)]."""
    if not token:
        raise ValueError("no Telegram bot token set")
    photos = photos[:10]
    boundary = "----showmonitor" + uuid.uuid4().hex
    field = lambda k, v: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"\r\n\r\n%s\r\n" % (boundary, k, v)).encode("utf-8")
    file = lambda k, name, data: ("--%s\r\nContent-Disposition: form-data; name=\"%s\"; filename=\"%s\"\r\nContent-Type: image/jpeg\r\n\r\n"
                                  % (boundary, k, name.replace('"', "'"))).encode("utf-8") + data + b"\r\n"
    where = [field("chat_id", chat)] + ([field("message_thread_id", thread)] if thread else [])
    if len(photos) == 1:
        parts, method = where + [field("caption", caption), field("parse_mode", "HTML"), file("photo", photos[0][0], photos[0][1])], "sendPhoto"
    else:
        media = [dict({"type": "photo", "media": "attach://p%d" % i}, **({"caption": caption, "parse_mode": "HTML"} if i == 0 and caption else {}))
                 for i in range(len(photos))]
        parts = where + [field("media", json.dumps(media))] + [file("p%d" % i, n, d) for i, (n, d) in enumerate(photos)]
        method = "sendMediaGroup"
    body = b"".join(parts) + ("--%s--\r\n" % boundary).encode()
    reply = http_json("%s/bot%s/%s" % (TELEGRAM_API, token, method), timeout=60, raw=body, ctype="multipart/form-data; boundary=" + boundary)
    if not reply.get("ok"):
        raise ValueError(reply.get("description") or "Telegram refused the picture")
    return reply.get("result")


def telegram_message(token, chat, text, photos=None, thread=0):
    """A message, or the pictures with the message as their caption (a long message: pictures first, then the text).
    If the pictures can't go, the text still goes (with a note). -> "" or the note about the pictures."""
    if photos:
        try:
            if len(text) <= 1000:
                telegram_photos(token, chat, photos, text, thread)
                return ""
            telegram_photos(token, chat, photos, text.split("\n")[0][:1000], thread)
        except ValueError as exc:
            text += "\n📷 (the picture couldn't be sent: %s)" % _h(str(exc)[:120])
            telegram_call(token, "sendMessage", telegram_text(chat, text, thread))
            return "picture not sent: %s" % exc
    telegram_call(token, "sendMessage", telegram_text(chat, text, thread))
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

    @staticmethod
    def topic_of(cfg, chat, kind):
        return int((((cfg.get("telegram_topics") or {}).get(str(chat)) or {}).get(kind) or {}).get("id") or 0)

    def _to_topic(self, cfg, chat, kind, send):
        """send(thread, warning) into the chat's topic for this kind of message. A topic that was deleted or closed must
        never lose an alert: it then goes to the group's main chat, with a line saying so."""
        thread = self.topic_of(cfg, chat, kind)
        try:
            return send(thread, "")
        except ValueError as exc:
            if not thread or not re.search(r"thread|topic", str(exc), re.I):
                raise
            self.status["telegram_topic"] = "%s %s topic: %s" % (datetime.now().strftime("%H:%M"), TG_TOPIC_LABELS[kind], str(exc)[:120])
            return send(0, "⚠️ The %s topic can't be used (%s). Type <code>/topic %s</code> in the right topic.\n"
                        % (TG_TOPIC_LABELS[kind], _h(str(exc)[:80]), TG_TOPIC_LABELS[kind].split()[0].lower()))

    def set_topic(self, chat, kind, thread, name):
        with self.m.lock:
            topics = json.loads(json.dumps(self.m.alerts.get("telegram_topics") or {}))
            topics.setdefault(str(chat), {})[kind] = {"id": int(thread or 0), "name": str(name)[:60]}
            self.m.alerts["telegram_topics"] = topics
            self.m.add_event("INFO", None, "Telegram: %s messages now go to %s" % (TG_TOPIC_LABELS[kind], str(name)[:60]))
        self.m.save()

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
        calm = all(e["kind"] == "INFO" and (e.get("detail") or "").startswith(
            ("spare is answering again", "switched on by itself", "switched off by itself", "Maintenance")) for e in events)
        self.notify(head + "\n" + "\n".join(lines), head, level="problem" if downs else "ok", topic="report" if calm else "alert")

    # ----- sending -----
    def site(self):
        return self.m.show_name or APP_NAME

    def dashboard_line(self):
        ips = local_ipv4_addresses()
        return "Dashboard (via VPN): http://%s:%d" % (ips[0], self.port) if ips else ""

    def notify(self, html_text, subject, force=False, level="info", only=None, photos=None, topic="alert"):
        """Send to every channel that's set up. Returns {"telegram": "ok"/error, "ntfy": ..., "email": ...}.
        level: problem / ok / info / schedule (sets the phone notification priority and icon).
        photos [(name, jpeg)]: Telegram gets them with the message as caption, the email as attachments (a slot's 📷 picture).
        topic: alert / show / report: which topic of a Telegram group with Topics it goes to (the bot's /topic)."""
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
                    note = self._to_topic(cfg, chat, topic, lambda th, warn, chat=chat: telegram_message(cfg["telegram_token"], chat, warn + text, photos, th))
                    if note:
                        errs.append("%s: %s" % (chat, note))
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    if subject != "test":
                        self._retry_later("telegram", lambda first, chat=chat, text=text: self._to_topic(
                            self.cfg(), chat, topic, lambda th, warn: telegram_call(self.cfg()["telegram_token"], "sendMessage", telegram_text(
                                chat, warn + "(Sent late: the try at %s failed.)\n" % first + text, th))))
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
                          level="ok" if r["ready"] else "problem", topic="show" if r["ready"] and not recheck else "alert")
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
                          photos=files if photo_for(slot, "team") else None, topic="show" if r["ok"] and not again else "alert") if team else {}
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

    def send_report(self, t0, t1, force=False, chats=None, thread=0):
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
                    if chats is not None:       # /report: back where it was asked
                        telegram_document(cfg["telegram_token"], chat, fname, page, text[:1000], ftype, thread)
                    else:
                        self._to_topic(cfg, chat, "report", lambda th, warn, chat=chat: telegram_document(
                            cfg["telegram_token"], chat, fname, page, (warn + text)[:1000], ftype, th))
                except ValueError as exc:
                    errs.append("%s: %s" % (chat, exc))
                    self._retry_later("telegram", lambda first, chat=chat: self._to_topic(self.cfg(), chat, "report", lambda th, warn: telegram_document(
                        self.cfg()["telegram_token"], chat, fname, page, (warn + "(Sent late: the try at %s failed.)\n" % first + text)[:1000], ftype,
                        thread if chats is not None else th)))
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
                        self.notify(head + "\n\n" + self.status_text("Status"), "started: " + _plain(head.split("\n")[0]),
                                    topic="alert" if info and info["kind"] in ("power", "crash", "frozen", "rollback") else "report")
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
                    self.notify(self.status_text("Daily report"), "daily report", topic="report")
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
            self.notify("\n".join(lines), "schedule power %s %s" % ("on" if on else "off", what), level="schedule", topic="alert" if failed else "show")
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
                    self._command(token, cid, (msg.get("text") or "").strip(), msg.get("message_thread_id") if msg.get("is_topic_message") else 0,
                                  ((msg.get("reply_to_message") or {}).get("forum_topic_created") or {}).get("name") or "")
                except ValueError as exc:
                    self.status["telegram_bot"] = str(exc)[:160]

    def _command(self, token, cid, text, thread=0, topic_name=""):
        if not text.startswith("/"):
            return
        cmd, _, arg = text.partition(" ")
        cmd = cmd.split("@")[0].lower()
        allowed = cid in [c.strip() for c in self.cfg().get("telegram_chats", "").split(",")]
        say = lambda t: telegram_call(token, "sendMessage", telegram_text(cid, t, thread))     # answers in the topic it was asked in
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
            res = self.send_report(time.time() - hours * 3600, time.time(), force=True, chats=[cid], thread=thread)
            if res.get("telegram") != "ok":
                say("Couldn't send the report: %s" % _h(res.get("telegram") or "no Telegram bot set"))
        elif cmd == "/topic":
            kind = TG_TOPIC_WORDS.get(arg.strip().lower())
            if kind:
                here = topic_name or ("topic %s" % thread if thread else "the main chat")
                self.set_topic(cid, kind, thread, here)
                say("✅ <b>%s</b> messages now come to %s." % (TG_TOPIC_LABELS[kind], _h(here)))
            else:
                now = self.cfg().get("telegram_topics", {}).get(cid) or {}
                say("Type this in the topic where the messages should go:\n/topic alerts - offline, hot, NOT READY\n/topic show - session messages, READY, pictures\n"
                    "/topic reports - show report, restarts\n\nNow:\n" + "\n".join(
                        "%s: %s" % (TG_TOPIC_LABELS[k], _h((now.get(k) or {}).get("name") or "the main chat")) for k in TG_TOPIC_LABELS))
        else:
            say("Commands:\n/status - what's online, what's not\n/problems - only the problems\n/check - the opening check now (ready or not)\n/report - the show report (file) for the last 24 h, /report 6 = last 6 h\n"
                "/topic - which topic gets which messages\n/mute 60 - no alerts for 60 minutes (maintenance)\n/unmute - alerts back on")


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
    mix_tokens = {}         # Mixer window: token -> (address, until): the PIN once per window, not on every fader move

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
            if action == "mixer":         # the PIN once per Mixer window: then a token for its fader moves (scenes: see control())
                return data.get("action") == "set" and not self.mix_token_ok(data.get("token")) and self.mixer_open(path)
            return False

        def mixer_open(self, path):
            """False when the desk is look-only: then control() answers that instead of asking for the PIN."""
            with monitor.lock:
                dev = monitor._find(path.split("/")[3])
                dev = dict(dev) if dev else None
            return bool(dev) and (dev.get("audio_src") or "none") == "x32" and audio.mixer_allowed(dev)

        def mix_token_ok(self, token):
            now = time.time()
            for t, (ip, until) in list(mix_tokens.items()):
                if until < now:
                    del mix_tokens[t]
            got = mix_tokens.get(str(token or ""))
            if got and got[0] == self.client_address[0]:
                mix_tokens[str(token)] = (got[0], now + 600)     # 10 minutes after the last move
                return True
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
                elif action == "mixer":
                    with monitor.lock:
                        dev = monitor._find(dev_id)
                        dev = dict(dev) if dev else None
                    if dev is None:
                        raise KeyError(dev_id)
                    if (dev.get("audio_src") or "none") == "x32" and not audio.mixer_allowed(dev):
                        self.send_json(403, {"error": MIXER_LOOK_ONLY, "look_only": True})
                        return
                    if data.get("action") == "scene":          # a whole scene: the PIN whenever one is set
                        why = monitor.action_pin(data.get("pin"), self.client_address[0], unlock=True)
                        if why:
                            self.send_json(403, {"error": why, "need_pin": True})
                            return
                    ip = self.client_address[0]
                    try:
                        ok, msg = audio.mixer_command(dev, data, "this computer" if self.client_is_local() else ip)
                    except ValidationError as exc:
                        self.send_json(400, {"error": str(exc)})
                        return
                    out = {"ok": ok, "message": msg}
                    if ok and data.get("action") == "set":
                        tok = data.get("token") if self.mix_token_ok(data.get("token")) else os.urandom(16).hex()
                        mix_tokens[tok] = (ip, time.time() + 600)
                        out["token"] = tok
                    self.send_json(200, out)
                    return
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
            m = re.match(r"^/api/mixer/([^/]+)$", path)
            if m:   # the virtual mixer: every strip's name, level, fader and mute (viewing is fine from any screen)
                with monitor.lock:
                    dev = monitor._find(m.group(1))
                    dev = dict(dev) if dev else None
                if not dev:
                    self.send_json(404, {"error": "Device not found"})
                    return
                try:
                    out = audio.mixer_detail(dev)
                except ValidationError as exc:
                    self.send_json(404, {"error": str(exc)})
                    return
                out["can_control"] = self.can_control()
                out["pin"] = bool(monitor.action_pin("", self.client_address[0]))
                self.send_json(200, out)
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
                                                         path.split("/")[4] in ("power", "input", "avmute", "button", "ptz", "matrix", "mixer")):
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
                                                       level="ok" if r["ok"] else "problem", photos=files if photo_for(sl, "team") else None,
                                                       topic="show" if r["ok"] else "alert")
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

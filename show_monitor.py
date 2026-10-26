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
APP_VERSION = "2.1.2"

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
    "3eSe5caNG5e5aC0/8KJVP7BLdffMXH6W5PoV7j2WIuHTxXHT4chl844W82b1mpTpaHS3kbDi4JsdbwYXeqosfkmOy+Y3sJXncYI7"
    "9PINAo+HS85G9w2qyZ3JLiqBnYhWCs+YD79XSNAKDbZMzKgio6B0wvPyCHkn58sfCAvap1TY/bJZX+da2HUNlyGIMKa+KLSKS1Fr"
    "NyyHsxQmx3P42dGQRLb0KHRRnC7CI50yDprc4GpLtjne8PKQG+vlsnpxC4bQTTnPzOWNvrEenr/xGRG+uZbg23iqzIh8TpgOEKd+"
    "1+JfOkt5t1w3CJaha5j+yZSOxetM4k3TZCa5o1tmTvQSaPikVaOvXRLn9q69vOka1OAd7+xSWHbe+Mss/yJrv/Qyy+/TTKO+5hn1"
    "NYsYcBHrRHBLZPW5vG4xPiYdLpwoLYBbJ0UITMKS/yZHpXxM82I9Slb6hZz0p5KR3lUavZi7Vi/myEd/KvnoXZpPOHjJyb+1y46z"
    "17cuG2XBywhzBidMem1d8rVVz0Nzb13yvbWSJb641t1Amd6+1xVUKPWqS6ZPEd8yvUNOjW8Mf3FKsb6o9sS2uYRjnfj2wbKZ1HzL"
    "EPM26MdIW0ZsKyyZ6c+cbPXHdG9Zw6NMkwiTZmwsih0K+MWxAKQ5oVUgmrVt0p21G9/Fn1Sxhm8h+xm7IbHX/BX22S/+13eGF2IT"
    "818gtd7Fr+/8L86uNvri1FS9i3tnJ0ocKhb5yNck4hAQr2CwD+1JSxF9wQLt7csvqnMqP2/fjvkSgiMsnXauPxxPWlPxgixBUSCm"
    "bP1C3W5xKdvAgPkNqi80ERxukOY7pOGi4jR4ZbcDF3MgEB5U+l1I8UmAQ8zNmfEAmDKiMGMN9VRpyjbwMOwm3SD5a1yQarVk+Dzv"
    "ZKguIRZLuOzTrrI60CV8ge50vkCzxeUAlyVmF6F3k/EklV7vGE4llBA+O3brcAKaOyn5gDN0+KFwk/GWB6brhueSzJouUR/cA9r/"
    "H3VvuhxHkqQJ/q+ncHpXFyOKgQABHskMJEjhmWQXSUAIZmb3kmxKABEAIhlXhweuSlKk/myLrMzIXrWzJTJSLT2/9vc+w86b5BPM"
    "I6x+qmpmau7mEQEmc7qnpSuJcDczt0NNTU2PT6ViR+t/KsulkU319qZBD+YPoQH5AxbW6+2vbjV94ISMxUUt0YyR5VlmiMbW5agY"
    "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"
    "R4i1jlcL1Xv7+L8BN/IeTbwnOWMYbqPiBxC9zHyuncoLHDf+mbnT2qLqU2/rgVnp9DGq5mA0HVrAAumECilWLCgwf7DIkF6ANL9H"
    "AEbXsW+EsXc4xzJyOrkJd3B6ogyWSK5jSrD33sEyowJ3jR/YPFzjC26jvMl7C5AHz52Ue96WDtNwztv2eyF5UfwcSYXx15b7A3kO"
    "mHocCI422bQdE0b7KU725V5jgp0PSUjHFCcXrGI/stznv9xsZr6F7azSmksy/5N6qEi9ViZZNehGdvvBV5t3rsMLYzCbn3R9nrF3"
    "zQQkYK9iG5Jsas9F0dkoh53/VvYd63M0Sikhy/itKX/4kgtDqpRGF2VdR5F0JrlQubSZcw070KSc4zxqbO+YaJvlyFLsUdSfF3ey"
    "jY3vv+rezG6SBf86WbHvZNdPb0ryx8q7r9q31jYTRjf6wnNu0kD2erY2GRsM5dLklZcksgnBkd8zNfltAV+4BfJ+pv2jzB7e0f15"
    "+MFpM8PPfUoEZ0oSTy6iipSaN/yEJVV/vqtzQGHSkahBBHHJvpJNOuH0fefhRPtU6TtfIFhhwijU9Isx2vGAabBZ+u11jL8JF/Fa"
    "2qDzB94GIfWqRKNJZggwUFx1sK3hgR5HcbdjunJQgG1HrMuPQotDcnA5HBLjb6sL/JOhrnJMfGSO0gucQPZx4yG7wGC8pymYay9v"
    "ifuaDthcQ3OxrUSXxHugl914tl38NJQ76blHJjxNzliZ/mt8k9yTRLi8GlljjxNOSW8hdQ+MBoIkcEbtpDMS2s52M3gDaoejaS6J"
    "jA7b1H+yqkiiV+uMAgEkQMxmB/9pKW34bI/U04oYnpTDw4rGdjHm4S0HHR7pacuw6g4CHegLfrr1CL/tj/AOOWaM4WjN80RRE8Ux"
    "KTHxhWLuvEfgN4IVwZlDQkIEvg7iefT6H3YfvyeIBjjCKJTV5EfWcyITzAxC3vl2vplnF9v5V3nGEfz0m2ABJYR/O9+gv2dcZv3u"
    "NweDGYV4Zwf0e+M2ZR2mWgQbmM228xt4DZzqjDJxvrhN3Pf4Jv65eYw3V1sKUgSrbvXLt/2XN26aL2+aL7umRxvU6PXs9tqN043r"
    "wzX694+hfXaeR/O+IzdJKDpd+4r+3bj+/Y0XG5v8+2v8cYd+k7SI37fwx8YmCqDHt198nd2h/258lW3cPr4d2p8eVPt+Iz1rNxJ9"
    "p0Npc+P4Dj6+cfv0VmhXjPK27Zvc9s0wL7dN2xvS9kb7VtQ6tfr1MXUidBc7zrZ6m1vdDK1uhlY33TqXWt2gKblzvBla1VSY1ZnY"
    "uJmciq/SvaVlpCP5uH194wWtZ/ibRnHz+69pqm53b2e3w8H+4lZ2o4uS1/XZBp3soVdk+58Nzm2nbpSWZ+OOmcI7qeW5kX19vHGH"
    "/tm4hX+/zojGaLVu8b9mtTgfmqWyrzFFtzGOzU0ie1BZ96vsK+7o9TWivc32V99vfHV853Rts33jvn+VoaShX0ZLRst2n21G++zr"
    "eHGIjE9vDm9kvD6/UeCKsPOf33/w+Dk7wZl9jzys8nfe8ltSg9xdAAs9uI9/6TeIPofm/WTO2jVHrPlz/gMlhM5y0SWTBx9UAqRI"
    "isklfyl/5S2/WPn35G0x0Z9oWmY2f45/ia/lLTcluaAdlNEfiJFCnxMAwFnbFBKjWdi2Zio/qbr70yy8H6kkY35dEU//cV9yT1PB"
    "6fyP73E7nkjJ8LNUdP3tfoNefqSmPsoUN9/uK+wOgRK4gyuXdwa4pyeQRZpI60dyd/uQ+wZ//OiXsfm2+P3b3u+TjfpCUbsyy873"
    "n/8OneZPyNOPp1iU45P9jwVHnfZniU/okkWTWIxHU3Whx1/cOAKoZEKksY8kbxEZfTwigYWUzR+nlPmAhvjxbLB273DwEQBeBVyL"
    "yZ3+49v97vTt/kcSXvqwTyV6obRlurE+IHeyjwOmyI/yX6FG+uKwe37xkeSY2WTQS80aStumRt2DffLl+CgE/5F87vr4nagqJeLZ"
    "4G30HugyPCXhZ5lSRuQWOKPBjm5s0n/P6b+kvZ73P3INetLrDmgW3u6zxf4jpTyjXwWlQ/tAtXrF9ONFd9Q97n4cDXrd4uN+H1hH"
    "R8k14wbtAHm7feyNzj8eAYRk1EUvutQ8GXlGxUXxcQj76Ee6Tazdo6n+WHQPxqnRo5mI1CCPFiGaomiTskHiTYmMpwf0hbPibe8j"
    "1g7vaSd/FC3NxykmgwZDomb34xl0kkQvH1kio77Q8GazC+rldMC0/5FQOabybHxy8PFAmRT/0R1Ts6llPvAwx/KAOUwV1LEH6Yyj"
    "T3vl5FeB60QtxTGkXJ9a4byC8yjfIZ4Y/vxmLoGmGd+8RYW5LbdtCgI7PWLL7YMJnQU4MjZJpKGDlqxWQ03gB8UcZQwlkI2TGd1j"
    "5hwy456uuRPZP4A7MJnDt3MGfIoeI3LVPb8beknyo/QRsa6nR3dtxOuninB7BjMhFOvMx2AKcz65JKcPcWmgde8VapWme8MZZz3s"
    "DQSs6YQCLURvd0Fy7qgk1Prl4dZfD6aLVodctc5Y8ya85/2UEiTgnnMoCpwQLk1+I2SQOpzYEHj2Pj17zRARBfJhNoozXI1nNiqM"
    "NXdnbfFSRZjQM6J7+VqGr1GqHjgun2kPOAqIn+tj/vsaEggCiZMcQwll4g8KXA+21coUfklvDIrXyffjtvHhpO+SgnM6PDlCSg5i"
    "npNstQ+3BQCisnvj5Bk2QGGfTk/o23yqRz1qMPxnYsr1D9EnDhzA5Yl9DApcnZDYiWMMyER3DxBSY9Y9KjeXkfvRYXzuYwd8Tukv"
    "Zbrmu27/M9FJbgm6AA/JxFz3FerID4O1J4Pk1/g8QPO7ktwCTcphUnD6etY/uJRVTi/NnyuwbNywEgPVpsId3RMDLJb20frm1nZF"
    "pQTWlXALQiB46Ke4MaF00ONsd/JYtPXcKn+8KbE7iNOom1l3kLJ7sk4QFMuhx/oZStKpkcB00gy4WRLfLgTRzCWKmU8m0Ue0074R"
    "TQuzYDVsPKIYvEn/gaDNYv6eA5xlr2E/BI92onxxn4683jVBZgfd3NfkI+yX8Gw3I8UO9Jy8y0Asuli8Koh0tnjnns3zBrimvOGa"
    "dK+cM74uVLSM9NRr8xnnoHa6/IjPacuKHNKMaZNAXpj7rO++2vn21X3yIn+9s7v7+JEeeGesh1W5N5x997E16awfiS/HCOkyAPcF"
    "tgJUlWm/5zU6uw+FeTlILW6xGTLI/2Ppy517JJGutzQGk6RtqkkzDwIRVVEDRro5WFnxAREb69n98cUj+tFs5wvHGfr/WjtGJEDn"
    "B3wvfQYaVofA8/0YsSHtLOwTB2XPJEZrzduYzyjLqgokJ9K2WLc4jnvVtb0qyEeIgXBdx3zWXDDh7gWuLtCEdWUZQKx2LruVuURI"
    "wHePnu2UJzEEteZ2SPgG+6bTXKwL73AePNQDdfvXXYbyjyBQZix66/BJvQdJi5V8RTzS1A3ELoGZNHyN6IV0hBIHFrLNSSbp8WGb"
    "tYrvGdOI54GK4135VXKYLAWq/Y7GSYOlEVCdVjggsXP1MsPDa/nxifaZT0Oq0i7v4vyZYxuiYJYm8emrsIJRGg9yumPmMuNQQ16/"
    "RkVq8NtsPJE8yZ76OZ2JUpmc3lfFHqcHBXX8rL/PdjjXuRr+oQHulndwZJsXtLUvKGeB3lXKd1EglHNLuQPl6/ILWsztrIMlH9K0"
    "kGcSeAPmskvJGCnk6QzRZNQEb78hIgshG2AU/oSjyv3hIU6BmKDWH+5+RzOx4OOBL+EsIS5dzE+gmx3qHL4mNTYFX41prmbCoLro"
    "SOkzxIzo4jCiRFDrgwUDhVXDfa+QpmjDY6WhiAYMDQ1q1udzQxxFHmbdQ1G5qs9b/F1iMB8WffEJrXcGayNY0QfYb+mMakyGkuZ6"
    "1mP9LmwAR0WJFRbzcmOlnSpHRbhgWrKhrDmWdz6nnyGEkyDeByOwSxLGxN/PHfWBNwzpZBte5ovjbm7fMJPz348OZbHec4yn/x5t"
    "D0qEQ/uxo1HyoZXq0Jm3MMCZt8A6fBP9oPLaUI589zSEirfy7t+9f/zq1fvXz3bfJIuSjXlItjtEAdBPCeVw2cusgIvxnxS6jyPz"
    "s2/P98k/Sa2lsLH3fA8xShp+wHs7ZsKnRnXGvA97vDc4PKQZFAmQ5a0Z4GnbFIIF7wztPB7ho8ah0zE7OlnIMa9X7tshecXCW/R6"
    "0/JP+HX2CyFtsMwBvAwYBWIIW4Y/9gy8sLzidfhbongicHPEUT4ouhSIDAhhaCgR6o7Pd4lPFxdOZGznTgir5+zMqSjNsnYqBgcJ"
    "/asDBYn7Fn9e+LfrbczBXUeqSoX5YJpWKZjrbKRTmHNqDoPzQi0wGJjVJSBDx7zpwap+sBfwDuCqsqhULhgxQbit3uGVqFmaJ+0F"
    "eR1eXOXZJJJqcKazQ+9F0nLRpxpckb6vE9+cISwWeoAw/CXZGj30WTQnEVaMF6IYXuP+wz/krbSuNzb600hewNnw+Hg0ctbwadAb"
    "47HTGisf6OTeekv+1FPmJr8n0G/QFv3ceCcoZyU3YCKtZ+PGyPiWjCjKnmrdoz+YygYcOWEii0d0FtyWaM/smEl3lP2tVMkz87tp"
    "6+cOFXJ9PStxWuAzc1pD3GAlHyOtVyGuAHP1Yui50/tMbmbuACQrNgIkGVu9mEQeWCzxMfwTaXCY/cnnSRbWfK5gDLAI4HrRjRy8"
    "RXQkDRmYVsLySfrlD0Jdhfu6HMHSW1oV7xJ+1P9eR+Mcw6kMYlr3uoNe0juc98V3MuwEAiNDCYpFXeepCqUffdY7MnlPQdunqCV7"
    "ryWOG2FFOLBveU6MFRUc6PdROXuMLttrzk5VKpxCCI/KJ1DCXVRKEUXlJGOhIvpCbx0JEc85zTl9YFGNVZZlRJJv59wPutF5aecC"
    "V3vDh05kCagw71vjppN5hpnuqudxt28jmaLkP6HQvrhLvnnHPmFt9mNckM69p+6Z1i+hZ3Z4jz1o4BdApKSDIeeNbl+y3jWevdz9"
    "7vXH14///jW5iN3/uPf4+eOHr5u/Vfm4i/jFo5cMxUPl6Sf7rRp71T77WEcQMobk0ZF4B4hr3KqLF08wC7CvK8tYCJ9AiAl7CclK"
    "azyUBaitLqIQeYlii3rybsU9SlPv0i3nY6Sk/7UpDff44HtOZ07sY+cA1gv/PiRzoXeeZSRQFPqnAXy1NuYkph8DQaWImHGKaOjT"
    "C1F1r9jWKkhmaWS1S2QYRrdeITNxF9AM/td+U6ynlO3IgHZt0Kl1HeVIHVJ5rBW6ApqmmKJUdN8+KOXNPu5ydhGem0tMsB9kS9E5"
    "XRMl/9C4AS4af58dVS+5IoRnx278ZSSkA2DVEM5SS6wpIb6EFaJw9olSYAD1sKQgOMbtfFvwEEPCnTIQai/hTHX1G03nAAPWtoOC"
    "zyQR0fDHk9E0SJ2MAO/ywl1bDMsm5QVjTGBUueW7LNPgZUlEDF5VpSNBBqcwqwyqxtgyBuSSbio3HWrbtbz8co3mQWSnyawfQXp/"
    "KvlwUpgCKagmdnIV07wYrgFnm/4RCLwtRsWiFz//9f+GHefR4++fPXysOB97AVJbVhOjjTixqobc3QJqRJoHuvhciJqlwfzV2Teu"
    "FrG+3FuJAEPnlP5g232P26l6FfIoC7dUk7QZe8dND4LBZCfQLuMXC3dChb9waK3gALLbdM3ciYLUIwn6mXTCrJlPhkMxPcTakfb5"
    "wfPHL7gV+w4d2fC+h3ucu1MmnbeNlFVn7UuwipgfNhfOYGrAH8aYmzCq//xfkqP6w8udH17+orHxbswiSzR9Hr4L+d0GLQr1g8J1"
    "jlTNRVpLWQKN+VTL7tXK8GSq6senU+MX7X/O7j9/nu28ZNR83838D0gwSD3rX0DDLpoY6Tt/oDqtV+Jzc9UOxIi1oQO88Tx8LUui"
    "+CVleUbwc0QBbnTN7mc///P/me0dqMLMbU5Gmfr5r3+GDyvxfL5NMBAve2WLknBONsBmeaOVOl2drm93dh6ZycrLcGQVEHdnNyIV"
    "2azLEmw4JejqTAklxpc/k+CyUxEFFLm7elphkfRTTelHe3pSHLtnTNWwk65nrgnrKO8COUxFfcYV+a9cwcQl0CPaAoXHeZbWGIaz"
    "1Jognl5j0FEL4ZlbeYqFrIqU5s8LnsHyqKVS9DVth43tIrdZKCsGumXA0Zymg3WcoV2ZKEGKx4ClVX13L4CHyvPo7DMHmM9No5Ch"
    "Kq+yHge1PYCoR1YvhoA+JSn7aplnINXEXXfQ04+mBTvnTB2g03vVinguNbmEreVkgUodBjd2H2MwUVPNAKlbTRRhq0K7gK24Tv/9"
    "S0u36fmc3eh5d1OGwuylKEka5MJPrt7zAcJzosAwRllrQb/xgrjhRcFGJ2IdO0X3AwzsqFKIHShEVXNXPMnIL9ZEE+QlBeqGPAPs"
    "dH8vqJzM4zZaxgKK4gJdf0YV1zZcnAQ1moqtUrR7iX1FnW/IMQjn7nm7pyEB3Aen6USIgPv8uX707jaXafqvDoI4a6jj9UQwjqQv"
    "nh7jBZxTth4u6M4PpzQs4+5XYLjZkKW9vofILvylmAzEFplifv6X/xh5qej8D6a2ak5XDZiKGJlfWpkHbb8+OUOkPvMQGTR7O5wz"
    "6uDS+fpGilAVKEdofyM+iuZ/wiZ0Ug8jYIfdPO5pvogu24x4/rYWZRsA+dPXWIAO42HizsMznRQJqRCzeIBWjsfEf5nNVlUWD6bN"
    "KLcBHrqBaooDzFsANOf3gwOoWK6pGlKesflW8j3MvYaymNf1rSSa0L68Szv0qijhSVNamfY1pdIUF6lPvZDkibWRwhrwY+/2Xzj7"
    "K1+b3tmjjzgcnr2eiD9NOhOw1IsgsmI9/R5HjbKDYIdd6QAJ0feGyhZ7teAX7VsaF3M78s4hAaQx9c4TW6IfJgXQYy3FltDCRckn"
    "4kokWjWK+5VHUdxvKXgRoWI1wYsjebUoeFHaJwAbaIT47xCAiOrpAETtKLI7hKliCvJj5Sfuuz5HTKoewrPoRub9tRoHJHAjYkoh"
    "R503PYl+ZGYmavHZE6vTj3ltVzvScSjMVKrcSBF6ws94vZ3lyesrgYJTO33x3JXjIGWoJg7SL7OJg/QNsS6utLKrx0DiI18q/nEw"
    "Pv23CYacjL9EIORkXKGzH+F94d0N+CZfISGIw8LFkkGQtWQF7QI2/GcFRfqNevmgSCU8CaFTUqtNFPzloh4ldZZL7RTNCkc/0oWP"
    "40lNfKPK/y090wXxEf+4oEXnYyTWNFmOg4kztFVjIvUc/eWRkWW29e8uNFLXdeXQyCzFQUq26NI1W/zGYTxiJlxjbkYlmBTi7KmF"
    "z1+GxeW/2yq46VXaq+vdLdAJ9ZourZorjWGzBQli9Zu21e2rxszDJFBYEUzX7/vnU4Sy+TgaV47MtO+5RKx/dn6y6MviTkSetFD3"
    "rWAlOBmLCqukdBdWoYjhSPAjU1BNwIPPh8Jvehbygb/Ff74TjPxoWN86zAWbRSA0VVWez6FUoTkgs/P7OfE2OHq9n1OMAw/W+WAi"
    "J6O+IxcYIQB2HGBwIdKpjKSVYjSfvueEHVHlPqkShtRqXM2oFEj5UQSHAmQlgnVfHkudFhd61UeSimsNfmOcDYgIKMuhOhVY94c3"
    "uqMIUpf2KPPHtsvWq39yhngAzUBNCJxG5kczydvQ5X0D2NpOVlOVzyOq10P5n//0V5HpQ8o/yN4//+lf2H8ASZOD799YDxrxKlIJ"
    "59vBqcikjCCFzSv5WSZiQKTrADsFeE9h57Ud7vNydVevJuBgHk0Uk7fAaUS2Es0XXQC1mphNNEdWzXIXKe8wL6oFdMxe5sOWvFdR"
    "zziOMHAedIW6iFd1hEk1YhMjmyJ8G85NzMswosfnB/Cz00FB0jFjQsvrcFT3zXHBTXpHD7Xgpo6Hb4ylwbv9cxdpmrHTzKC+yW7K"
    "ZOyKAyxn9JKtJfPhKmP0/JwvpH5LlpVxYi7Wt8MBuXBoqCnjM3JAaSvTbMr0h5ozYJ34EID7M8L8g6TC4e9hrfVYNFPjDkpMr3xz"
    "2cozB2U+qQ9l9I+ZZDXERl3HdPymrGgLwGN9uAHpllWHzeW8ne12ys4WjgCfEKhh0gGxu/dWuMS21KwVdeEuRUTjki1GrejVGn21"
    "bNWS9fhBwx3qwhzucWlybVCvLsKdBc/woyStCnKgQqt20MeC4FJamRv+SV5RAEyUXMeJpVhoSXKmQzHGTqZzkUBkjV4gjzz7aDsD"
    "I8fkkIlRViq31i5/Q1M/0xOBlEQSkQbbyKxneUvMZiESoMnqwQuR6DhdtDC1MxbDAkE6od6RI34zMXJfXT8rEwFXEDo/xoKbhuN3"
    "zhkyKdZNWfZ9kUjmzB9nIh7KKOsqgih21J7yhp5CS6Wnm5ACn2f0lI8tefTOCQkPSH7tE3dyWuVrmVIOl3PtsNC7DhLiNjz7Pgb+"
    "lCRo8TuYnUPGE1xFcdvgGBeHT+mkYp1Gkb7CNMrYU1yczzn2QIwcfoWjl6iFbatS2N2eFaq9vp17tW/YFCG+jyZeBCyNiYzPKv2b"
    "bkzUdz337mcOAY62UJ8EItqbjJ+s3pOMG19qkTyCHv2Dg14NehzXOOx2EhgpfvYLZ1EOHj8VCUoMGXP1HHA3EZmq8JolAnA7yerj"
    "byYKoIjIE4jlwb4oM6CRczjEJNDJbUMgPSPqQokEBTRSMW5GTki9IoXgjugWRCTGrssCWtdf+cyIoG8TkwMRkoh7vk+pHt9TNvIK"
    "lf2AIfVYzyB7MyrOkYMDdPRIhSI1eZtiI0mHAnq75f05ZeqeHWaR0d+JWL0B30xlPunjiCIpBiRSEOD1URvbcTg/5ttS0R5MCEa4"
    "j5RDtFM7WcIFH3C9GgMBktGPrEJXfvDliXNCbWpfPoEMzCWUwEJZ5lngsEDqyw59Qd3AuE9z6IVsLIeaoztJ5EO2+PSjwxxt9Sb0"
    "aUZDJtUoM3ETkjwo/GDxtTBU09XyCMvw+Yn8uJzO1bNzWNgLzS5rdQN6dD0QIPhC1IscrCalxee1K4hQRGEziL/lvGzz7MnO00Dz"
    "rmO6YDONBJVYb1GwvKtzfsOleWlOcs4qiZs1e6mGa3ZLmMK2vFwMq3wFirW5HPRs8NjmysuwmCcfkt5SqkTmzkRaZAsynAeT/TeS"
    "wJk/HIyx3IHA8TnNc706OsoipOnEGekRIjaPaHvbNmnxcl1fPc6nKBntJAcLHAqSFH3EJloTCFCckBfNDNliM047RSlgEenfuRoH"
    "XFCOHnJT7wkwi+0P7D9/m0umWckmW1AS3yGbg/zM0PZKTI0GSombg7NTOR1XavDOgI2An4ugzwY7+m//+r/+L7FFh3uRN1PzgBWg"
    "eRACW2Ra9Ha2aMLUwiaGNNrJ1kQWp9ulyR0cqE/buTdH/jln++G1bENs2JqLt1RxXraqNbWVadVaTs/yu/QfGkJ36I2n2iuvymNa"
    "1OUJlrdeNGHBMO+rUZmjiZqFJ5w6yz0InUm6+mnn9ud0KKNx5/x3cjTR3Ohox3v9SXf2Y6++vDIK7s7mL/zqZuWzmyt8FxeWz/hw"
    "7OsozSi18FE6mPvPXrUkzNE16XTwztToWdWlcrZETMPigccM3ORuCdvmM0yaR4tMmrQs73DC/biwUMXueRTb/9lB/Shp+6QPlOLp"
    "eqILDWdvdVIiWGtfTUKZ9XjHBsDf5XwacWmvW3K5q1i7pDGoVcDvTExHsXmn1GLotomwMAtHqSNC5ojgAvdjcvW9PSqyIv+Ynkln"
    "RTbJiIymfNxjBEjO0YEriDEk/NL0HKymZusCvP20cbYyJMDLK6k6fHYORfWkwH6WWeWiwNK02M4mEgMlYFPi9CHpJqNcH2pnC8oP"
    "0d3536hdyfvhEmz8d8rn8clyCdXEXXLnSu6b8obsvjme9Q/fBTSILYc9ClXkWIF6YNDWi0Q5ztUFq0s+HLIOkqzjMkqy+pYVvD3c"
    "LQID6S1gDke9/pzsKuHHmmbc0aw1Yht41J9z7Knw2ZbEgaKb8AJTL0h2b2twtzjoVXKFB5ajCNveTBvojDwpKZoR2TpJ88yJaqJU"
    "6EdwnzzqpTYVOiwAXvXv1yRFXpR/ugezRE1j1EvuOo35zdGY4gvVMmsfbgljsI+iXAKZs9O7Epg9XA70ZzM266ZjdDgEAedh/eoR"
    "rjUB8BT9iLmjTszfcYTgaTJDmjYRz5B72ntzFGbAPtQZsI/SM+BL5K1QevXxU4Y+jvpJ5JOjd29ckrd4AqRShdyShFbOIsd1F6WS"
    "q5rJR+e1fRydSxdH51EPpcYlOviCI8ylXqpzo/OavhVntX0rzlQ+OIv6JjUu0Tfh3VIvefKd1fTtaLSIMbGXcCy1+CDhI0GGpxaS"
    "u56r5n7q6EfjUpFfDht/Wz7E191FpgRJS5Qc4/FwwRhJBxGP8Hh4mYl/OsAeu6BaqVk4Znkz2SnCdKilCnonnaM/or5ppUv0j01N"
    "Wi/Vw+5Jr6aDg0V+fAQlE3VssL/SUSJFQ64UOjQG+0m9ESH4mRPaysksKA+SXoLUKwjiA0hhtYXwkksJ3g4XM65y7lspzxk61xlD"
    "h91l9KGqUDimyyXbIqEveI+SYtiUGXg3UX7LcGxBh8emX5dYbAwlX/iQItlJAwvcXVx4K9diW4OtKAbr/yevZHkpZamDCJzzYFlo"
    "xaR1ZGIjybUuMq18howWEROgl2LWvL+yYDJichglVxrtYqXxb32pyVhTC+YbEdYH18LeiiZmxBPTPeW2nTjP/jyYgxKoPfLez1Tx"
    "PTfrDOcoOFpnnHmTmk3Q3AtAVJlKTHPlh6CYBAGOLAEKiQFCpo+AUfbn3x/CPeuE8j0NBYPvZMzDbac+soJv1fIpEs13inKiLEB1"
    "9LO/iH5Iqoo9ildnRvuBGaWYzT5T136SbvbnnJmLioCLX0sXopdcyPGa/eW8RuwQYu8YkZlHMhMAnc8u9X7MR2oIYT8iBGYmaB7F"
    "9pfxkdTS7vPSqroIS0uOCX2Cr8YkfBZfmC5aV8qyGa3rdHW2wOs2TS4JtcrsXxJIT1fmCWaRuK6/QbMlgoIdzCVajBOY8HJZRIDx"
    "QoWyunTN8ikSLZ1V47kmM+DbsB/GwMXciaHmQkAMC4VtdKONehH3YIU9HqtHrqBF0ZCYnTzgTNsLV7xYuOTs+ufvwidj+R2Jxpeg"
    "gmL6jGPZ0ossMXV8c60pod9n89XE5VdC2cTNVUv6m9d0P53iLlMd0ncrq5AwiiY2G3+i47uyKOmdEwNcWSQJmpwKuIVkweqEkFfB"
    "qOFzoEtQ5G3giR5N+oWPhvCqBCTfKMHjqJeQkNoDVBiMQ4UOF8FXCnVp03pXCweS2raySKRkWqRmKs2vJnhbpk6qJ0vqzHQBXeK1"
    "J0v8INroTSLCxNOVKZMKM2miUpIB0XMhzUUluBOgTnAVbSxBmtKY+zyX+kKkycNg2rSOuh3uzz311e2IVnIVatVq8BoSj8vCqCTB"
    "J6cnsymtS4eIq3/R8hTchmvmHuOdIrZ/MoZL5mSsSL+kyMM8sW+mkOkPzg3HOVpaMv1CBFqe5l9Modha9QRKb+Ob4sGHlYixqtDu"
    "qhf8AJ4cFByRujQeAAjVrShPSe08fP6ADwTGJKl1IigAaFgxuXbUVw448L8MUmXvymK2Fh81DltKi20+nppVbLhJq2FhaRUfndYj"
    "QB/20wFENrDDurMZIwxqsBSd1QyezSDlDpDMZRwMGF3kkTZ7ROWwK4IP/wJUpjZaXRPHKc7qmcxImAoFjCqGBVr6LYzgM74k1VZX"
    "9WNC2cWs3lBXQzNsiEjT0Ru0egRCereEklCQmfYiEtjS9E7A1ojTHvN3gIfsCIvNIq+JJApCqmz3Ca/yYE6TSowUH8kxUSp8ClJU"
    "qQKCxOh3I8eFYp3zCcCLhjtpsaHOFRvKW0KXzDB9dlZvT7miH6g4whzNBjW7FW88RhR+xJXrEiqXCX9rRcYQa6FnbPJYtGJsSnWj"
    "Si+c3RWBKWAoybJK1yvPOacO+jef79Vnlm/G4pcpm+ESU0zn+8KSHYMD6C9yUlVNN1A5Y+ZTSmd2zG+WtqvkAq4np97pclSy2PtK"
    "DdmiciZPbxsExUpyr7uW5Kc2aS2We+pSU4goDtUU/P4hg2hS24a+EYfOrslG27Rod71TnwD2kpLbIL5SSHxbKpRN1Yml2wND2zlZ"
    "aIEUVH/6m8pLVIf05QjjyyxFVXphrunEl4GjmY7801Ky7TjyhcpO163h5tIHCH7uZDptoMwmOgSy5nOPbvRqaZZP8ZngiKHr+rqv"
    "tyiKiXN4c79I0CpN9aoHAd33kzGsK22sxTKDOwkvJzL48zNIJisF7EriycUDplg6DverZcTkC0BlRCn0eIwEcBxxEB5mYrc2vDNh"
    "1WD7pZHLK6x4Ffuo/8RyC2kJM/SLDILtnJ83BjWhLhpAbEX9NfrPttDP67+aWRf1P7a0/hr9F5Pd5w1AzIGL+l8yCP4aAwg3t4Wj"
    "sPD/dRe4RSMxl7jqNW7FipHgTJHWVJu89BFwvrq/Ir76gGIZifLINzq3TonS4qNBAQD5S0IJVM8+am3NnVQ9bbMlyTmq/mXuYH8q"
    "wAk42WZtraXIXU4ayl5SaAmHr5wNkLlqzv+F3+fJtCwIuAPrM7UBfmboCKTD4vIAC7X6jC+jrSi5DOrAYx/Bwz6alo+zWCkWVJxP"
    "HYDMrrFXTl7j9+dambV/LGTfVstJQm0JSQ/AIpFHT0omw0VQr9qqoWAfyuI3C49rKaSqT74QvEse3F4tv7/yztgPF4xexZ3zkz28"
    "IQg+fPr44R/eP3328vVeSOLMucI5uoiTcUuU2whhpMjaJYEw5GUeUly1NRvr/GDq8nFxJDhFQJqgV83WRzCsHfb3++5ZdoeCeE5f"
    "UIqJ+7v4ceeOxO1ydkX6ff06xftOJj3uAH+bg4n2sTwF99N9WTIJIbBmMrNBb6wqkhRNhXR89++ewyGxweOhkmRNpkIA1WEfXJND"
    "rJTkJ2s8ffTiWSt7+ugBwf6/RiCeFpOcPZJGkheC+kAorXvPvn15/7mElQ0ps+Y65b5Zp+ACwkbqsqFZ0oEQAAtoU/sFDeu44h7p"
    "Ir+JnE4kaBSp0pipS+K9mzdubdIIpCeaX0FglrRdPjOyzS39Y8PgScroEB3kZlOtpDqdmgXE5WsFVMkBQrdkdp8/foSuIrMqJlyI"
    "I3v9cNeH7nEK2wMgDqkd1k3ZmnaU90fIK+fzGbmK1IPxCY2rQaY8SlJOZpa3b2f0vzH97/z6poLRSoIZRk4rQuI8SbbkzkkJeeWk"
    "LzIwTi3ED2f9o/65hbWVBGZdKI8YVJRRMN2Y6N+xRJ5viV4bXIsoReLDDgEfQtl3iK7clB7P51OdT7OJeB+A9huc5iSey1YUSIxp"
    "dyvwRUf8+LzL2ED8k6Y2l8V5m3feUrowcGqkUGpkTfoSYvgKhX/WQDFoHij+F069b/OwB6g6/W68+ce3+btrzbc5p+zz+aN3dwi4"
    "uMR2xpLmmX13OOeghlOY70gI2wh3Ig1Vm8wk9eF44oiWOwium6nJQ+w4JeNGmW2AMv1e8VklPaxoO/uu0MhvcD36iitKk4+Eo4hR"
    "pit1w29GWqIf1ARIwZSwgZD2AoGRDOfDsMvewNwd7QNuZTB2nwuv0O2OSgeTCAXCRbjOHaMw3PBsMuwgZJvG/QMpQcj0vvb8/kuK"
    "6AajoWbsQ+U2uw+JiB8829mT3JY+cSIpbNvZDk/hDwzAj5QZnGmvOD6ZYxxAER+QUlTYTRQFik9JJXBBOi0o/pTsHwcUqzAXVt4/"
    "p+OsMFm3+POlL8gmJE8apvoX9x+6cwdrjVS1zKL5kEAgpk8eAFyLwdwF+UJQrDI4WXjeD/gSbxR9S92CHwCxslaCOZW52wLu9Lzf"
    "VYgSJg86AeYMQXFSmKdMQCVu8bCL6Npu9t2r5yhfeN+GdVC17joBWwLJ3mPxZVu2BUW5AmySWyKxhJpwORPlGCRxjtsES+7Kz1mf"
    "fafCVg1hHBfjA/ZTeDLoD3sx6tFI4iMP+f2LPkVgk6gvaSVE3rdZes40DkSiTiSmpT74URIySKge6lLilgPuAbK8K2r2RFILjFy6"
    "gbFXKEuVokdbd5aoVSq1e7aszHSX1qlUSEnFdgEzXqq4M/68aoeHl6vnl2FnnAYstHU4ghyFiROAPCSk3j1wXyo3fHh4qZaJcZSa"
    "pid1beNewumWjil9HaNNlVtN0Dq3HWJKXP8LRkYK+7YkS7QAd8DWamzTWWKYn9EXtcz7zjhuLn2p/SS38ZQ9u0uTao7JN6N3Ifui"
    "mvVKWy5xQ2CvV8AyxvvXXQgPWVRfXDWNt2cr81aPEnoqUmGKJdhtKpFn6VK+ra0q8wmRZipOkNvgoxmFs3uQ8lLoOV15X9Eh5EdA"
    "X92XR3kzCuN2DZW84veXhv9SxTUKwNLgzv2BBHYONPhXJGyJC50zeq4UO9zO2WOQgBm65xLMvJ3fuJ5nhvK2c9lwGU9MCBjdD+C4"
    "Lrk7P9jOH4jcJC0jmNU7WlxN9EQHQGlxJqZbntFEHSv3jCOYsYQ0wd8PuvEaxxuF86feowTwG78jcXOLfm1v8G7RL+lhFm8RG2h7"
    "NTEDWlfnoJgSGAXLxNs52wviaXmoQ7q7WpwuHLNdYpL9HhoIKxq1+4p16Sqt5nd//ut/8nG7Eqx7tRKsa/ZwoMPqHnSu4jV2eQT8"
    "LXDgHbzzBksqGdsrHZ2/uUavko64g7z57s0ihd4+cch39vv+xPf6pkVj+wV4x1iNMLb99MgY6450ktfSfsY9HGEtCrXfKrOIWGPG"
    "IGj04jMgSX1PHJIQQaTdNErCzZtKM0AoO8+AmCzCJRzGk9ClvkVOB/CT7HDBXwoCba4+85VBeaIpbNKyqm7qb3TZsrZjajrVqBry"
    "oNKPN+YJIYRtvItbcwQMxdbBSXlqA89YcPhEwxB+H8mkfAQlZNIDlUmjI+qLS6NTIw8eKOimcUaRs202r0gSB/FhSSwSN0Zww4MS"
    "67xz3Tz1PPmeyhibN5iDUqHKByHKD2bs9KK1STfHYmOpsUjgPAujifJz20IHo16plGsqFl4JJKRUrirhimtjTXOms9WapKNg4Jsf"
    "Zt1ppb+JYdY09tvQUlqsrS7VfXXvFW0LAwqRVkF1gA1x+51X05g3FQbPVlZVjYtzlgzfvmN8kiXFQqO0fXOQEAsvK9VVt9IW2kHC"
    "wB3evyWHHI9u72Qw35owsAcEurXqdpT8d70LrwbKGL+TYZAO4bPvijvoVC0EVEMp9HTC+BOpQmr7R6lvxY0lKsYzt4NVzF0NyWqb"
    "HbR8gD601Y4KsLkBRoiLdUckH91vIvdQe5ys09VGYqRCh4I/a7rpwPyk5EMH7Ufzjt4QKJuztwk4nxR7LD+qpfxRUGUb3Lzbrdpn"
    "Pj/cB9TVuLFs92hbj7l8sins/wo/4wmjF+V1sBVlJ71nNZ2MdE93aHWo4iA94qtDp+4u4QqT7kDKvOge1CyEUzi9J83MTD/O6oNl"
    "5Z0a0NXZPbM0QZ7SfeRGC0sE9473NbUf4qU2oeNNNiKDFwL1Q0+RY1wBgWPxlTuaJS0EnWrpNpwo5ujFlnw5sR2PHdb9vIlTD8+V"
    "hHiUVzbAUGsx+s1fqBadjAlA+WSm+2xn/BQ/ahZMBa5OEKUqXmk256TesRyZ0q3W3zkYXSxu9f3poNvJqtehcrGwZFRu0YKR38n7"
    "EQeJMl10Ry84zDZuFYUID9CX+W42rGMzUvJ90Us2KFv18JDsU0eeWXB7e71FG5ab9fsFNeo3DMqWqL07WmmzJGriuau+aKOg6uG0"
    "8N97Mi3sB295mp7/8T2riRZMDysuQNXyh5L+/I+7qFfZJGgw7E8qtWh38tf75IFcmFb5d7ldxJ1O3hcz5Wfkf7I3O0gXCp+nUos+"
    "L8XDqUrFFxysrnGSTgrTPH7WdJbEIoqUfd/bD30eDB/tx7OLmV2jXOTpMukWC1t4zw5v43pcYzg56dkOPKffqR7o8Z4slWixiIpG"
    "PbhRnl3Ppnh66/mUlCfxYXB44Su85J9VBij2WXe24e/q0Yenhhik2CJ60Cp8gytspWfjJVVItVOuI1LkokqsHnpPdwtb7eGoVzM/"
    "WsszXCmf4Llu5BHn0NGvwnaS9ZnzmEYWMR8/jwxtX5pJyLdFTZdpQqpVaCKTdYrxSOXcvfFomnprFh9FFi09F8cxd0JWvItQB5Lj"
    "KmJNorrINNK1RbMFRboOGLmyq+PEQzsU/F40FsaxBVc/0GY5TG0Xv8ttS1HnLNKBtbvoPyNPZF/tkb7zNYnFSA6FuA27b7lieeeW"
    "0wGXrttR9nWRmYX83IebfGVqe+OzGuBKpbZKrfAiWILVZmTZTGMhevGT9cFCYe/ppPfDyzuTmQufvS22MkGEQpQ+qWRO5jIofwcN"
    "k6V5dJ657kvIhntooo34rWSE9n/CsIA29ZpN31mSvU3KxPdvQi0v8DVgfnitYzr8s+o6h6+vubw46NcipDpG2iFYU7I/jA8nSL/S"
    "5j80nQwiKQuTmVUHPqORkB8ZetPk6lQkRgYluYKzJN8lNyXJIq0In5l1gOkNeuO3QLjvF+SU32Ntv1AMO55Ed+IcxmTxyOLkQ86i"
    "j71qgj097iDFWslFbyINscKzvrMEp3p35w++k84E4Fthu70kPln6KUkftGRi0oMNaiDv3yXogdDIZE/uPyMPnih5YOaTGa7U1dz3"
    "lBPKzhb0klMS33248/Ll44evHz+6/NQsnGsCin/49D7liY7apSyKlHeSmh6SvXN8cKGg4kWE8VI3aXR7iggzBCozghGRdRsROzMG"
    "MOJfJH2TfYuJXFTe+a5TqmkyglCrZerU5h7QnJEoKG5woFvKlmdd5BjWJ5TgxBmC+GAiln2P+Ypa6qPcWn07UiRRl2Wr92rFsy08"
    "wwvTgino+y/PmKWFhF+waJWr8TMeRXIAwWMr7oO4EkonyiVlXdeie1C5sdS34AQpQrDLhRp/83kXUozvvykOMjvOS21Ko+JEGedU"
    "iJt9zCVMw+p3GTKhhNDz35S6zEWj5sxjS/VE2t0zpfHuWUglzi+leqpvUKLa30AfMX5GlP+IYq5gCOFWpcdvxx5t1Z1P1obN+/pa"
    "/FGs1NsxVVTmIO9MczalaW3kWc0HF3BQfMs4fqfTqiYC5Ernqcb5R97LmsZNk2LC3VJcbw/t9JFL2CgzmUUf3n9R8josxgTceDzx"
    "aT2c6xo7nPfZi5md7xw4lHco0e8KAAec1vgv8vpjj2n2sWIXY03aeZVdPcWVs539NJh+gl0ABgCyDPWAAeKcC9W1LfIHG/1IShlO"
    "TQC3M0rrMCG3WfKRoxGv/d3u42/hYtKnLCql3imw6ud+VXRB6rX66vXernpN777+n9ywKAR/XsDB7Nlu59atm+vwimbvs/HFnNEg"
    "+KiRhkIursbeq9fkSP369a523Hm0ImU9J90Qh+2n7c3bN92ngF0xRK6v00GvP8ka7N5mmBLW4HAGhjjTDHzcWTLODCfdnvOeJJxO"
    "iuKhz7kMXX6mkEHdTSON4Dk+tfdIvLeRnLuvobxKCcXl55N8G7CG44vs5aNnSJowOyDdHv5ex38/Pv17N1bxim9lOw/2KGkLjxE5"
    "zaw/cKb3bOteyMdBxb0wfCxj5kI99l6MmreJxfXsCflqmtKFer3Sk6uFzEGGgCKsj0wUoljg9Ik6ryXz7CGljWhhpG1epqYsC69/"
    "u3/e9ykqZB1qXA2hpKt3NCwp5oLBzNXKF9pxE56CnAmwNwhOXvTD2FS9VjU246IG8dXHPN/bdVOtM8wGW9o4a8SCNrLGQzLEjek4"
    "34Bw4S7+iuStHImPV3XfBKWtuxftH6dHOHK1PPOGSmF9SvSmGxRPeYtuVEaWNn3q8MyQmLwaLqGAiEWSb42d/HyzVBOktHgZrlCp"
    "pl27PbUrL1m8K0ZLbTMiuktwWRcLxerzCQW5ApgsmKPeHxwN2K6lz+hI6lJsEOVlMA8n49PBYW47GXxJF3YTcwdAUfdthzqNyRQ/"
    "aWZLR8iHCjduZoXr2c7L7589Efbq4gy6Y/N156N6yW9zC2/yqSignbmdf4uC2T7C3RYOL/XpjJd6SkyjHeYDi2MleLyXaMzvd3fo"
    "jHkzNQZtcY+c/zHtHElVxAYeV+E780AM5e64j7wnFYoytncYF2La+01p4ZpiGIR8wHqS8b1B/z7kZDqSv0N3Mr38+T//F1dA8AZi"
    "xifJ/WD948PJNzXzXvaNowvyVydGTWEUdJLQmCmaq3ibE70MhoiNP5hMLyxn1fyVhDDGvvA8sRwDD8a0x+kcVLSRd5z6Eh7gyLs5"
    "knft6QXHNMFxUpJkWqGoHW2F5KJg2pwrAgd6uHWFwEUnN7nIvx9AyL+1eePOBtGKPJLAsVu3v7rjH5308Ghj89bX9MjtWPF2IQpz"
    "u9U94J0qP0yUiaOQcozJLk47DMwIcnO6RRbB9Z8m5ojTJ/84oYRoVL6V/XEykTx1Yqbx3lsaQeFkF3fam8HuTcYXa5xHJ/v+2d7D"
    "+xJY8GxXQ7+INKLHrsVIiAM6PsW0QKRRWcGIYfB97H6QlGmTuAMyta/ocmK+4QO0NIiJj6YdYuwHBcSGQkISsB5bcJi+0FzU9ouQ"
    "LrA6ONxQkPLJ850/6riLI+HOR92S5Q3doiF/92iXCpJiEqnwiD9i1vg2Q9dn08GOdA7ftuESSh6QIn1RnXNMn2OojXUqR+6N43Xi"
    "Kwfz2bBNv5uR2O6rk4h60usN+w81P2F6JkxskJISrKF8Vq6X44OI8dAayQnQlQPAhyIZkt51f2f3f1h7+pja+Y7/8xL/eQUBkNK0"
    "yUri5KDJET7OWds3fv7TnzcQOflFuuU2lj+aOtnTwQdaQ066+qh7fNKl3KsUxSMzBPIkAvZT4+hbqkd0zRVARV33Gh1klPuFvW26"
    "4ZIGAYFTMuqI7HSDclZmoqUNyn3Sym7Q3QRdsbcyausJfBPB3S+KEGqm7XRPkCgWBYKgGkugl3OxCmLtljLR16v5WGVl2eYXfVdP"
    "+VW/q8V/bVW/7dW/K23//eKDA5sWyvgsvT8Nb437slzrX1awaKKatKYWnCipGTc6F/zyOjdVego4wahQFa5TcnoNW2eByYC+ueCD"
    "/8NokfxmFn5y2TgYkPep0rFeRYUUT6vIYgidhaXm1OVg/wj3c07NvF3nxVjyV0agY+PEeCdxbcore+KyxGvTuOnlqvNGGSj3fCGn"
    "N0x6uEg3CXwrcfd1RbgbUm7jXbNccK+XLrrpiobJwtZy7sefyxyr3Uy5mut99DMZmOFVnFV9W5uUvGf1fMB8+RnpjCuicv58MmHG"
    "AqnfaF1wTDW6NoYcmbs5HXyUcTI3nObbxwaxpEcQGdLUPSz/dg3AVg3VNRdxJjUvTj5o7Nai8c1ES850h+Ep7NppF0kThlVNUCrp"
    "2ZIPOD2VV3JXHoG5hbnNhReWyiQTzcu1joRa1owh66Rq1ATvNmRPfDmxi+eqPStcYlQoTiAqdcdeB1ngaFLR+J6KzTJDzsU3lkTa"
    "uYU5piweQRFW9faj6/hzWJwedm2qugr5hFkoZbpMoJTXZDbkSBpaIJvEUA5gjpES2J8oxeFAExyycRXj4GyRqBP3mpcE7+nQcycC"
    "kpdUk1fSAkiKTJO60vUh9yk0S7ktpRsmuaXL7mgQiG2o1iJI4iU0ao6trV9ySnl+82VDqajZ2kiqJPdPRlOxxiTOQJviLOI/m8KG"
    "QvrAyilY97VBQKNcEMSkE+bC8lZCxXOKLJBaKztnKtyPFVirnkolTCPYLVCPs83OLHQlnroLERsxxNDirkjDghQ0jF1z3OeLp7GA"
    "MHAUeIh10oFxHkXUHlq7uVnlLSLyefufVPMssUXPn33/mCwfzA3576eP8hhOEsbE3GSvTUum2OX8CbBTI6KKVcdtR2qjGPyx72QY"
    "taU08nMcaP/1L2ybNAGsdSKp/VjF9+LcHEUBhiwZj6kL/Gtfdiwd/Xu67IjzhvqdVzSkibfY+yCah6pLYq8oXOLHrFED6gkdnBu3"
    "Mr1hROUuf4uij696ixKr/OSDPdCWXzr4SvXs4evvXj1OXavezJhaYZD/sM+E/YcH6Byp3T5kub9qrZNnIGVbJY7yZHDepzzZIlMU"
    "ea1rCuWvBqlHJ1uw18/a5LiPNsqMBImiB6Mjf0jq9KxNYcjoDkn4YwZTY72mHs0OwgFNzmUjvV8hC7I/DcWIe5lZ9BdFmcnEZVEd"
    "K3jCaGzioFAarkt6XBp07KzxP5a3gnBuRdRSxwTfmDzmUfbKhs9e23sSB/+/ffbgunKlMQoMbtSGZ5ixjPGVZQTPKw6tp4l2f4IQ"
    "pFXsRVgUtZl7/q+OtseP+A/HjOmb4hzOlP1f/8LUP2qrVRoLO2rvD2FR1vTsYAmCYNPC3+xXSP0HMK+4L2ELcBvsDC5wifKn+G1R"
    "nzjeyDXowKze5lJN31K1t3nsspVCbBidi4tfVzoIIjAJ2zPFTQ2bA9kQ9R3pkY0YTLCbnLFpOyfbw3wwx7tX1G1G0TuDPw8HgGbw"
    "fFOjvYPyostES5WVhZNj/9u//l9/Qu4ibYKTsydSwY/OSbkdyLaYRxJvSBLuDDGjcwDdshUGKM7sI029HcFVTX5gxPJ3ySJvQGYH"
    "EV2C+OIElE7suCTWtwqgJVB16bIcgiiqvzkJ8raBNP8t4HNfY+Ir4nev7WSCDpMSnFVNpW8Z1b3EHgyNwJpFvpCp7eKgHaShB91Z"
    "qZ3cfieZVV3H+Nqn9P4U8QJ9odPNPtouq7dOBK+elbvDhNEyXIm/jEWsqqUk0Z+rVqNQkDEvwOlOY26a7OT+C00AXZ8pMc0gWjvP"
    "+dTFatUFqufdsg0MhGqCe6f6qQA2lfmzMw+A+5BpXdarld3EuW/Tb4TYaDtyXdaYpGcmacB86AH0iVm+d+YrGPaBftkHYAoJhlEh"
    "PDBUl7yQkgDDPrItdiVnByKjKlE2PnNsXN+1vDLnnv+rI968pTNFD5JZYP2G1XPIu+xCTdcoIHfMJCPvO5i7mR3j6F8iNJk48i4W"
    "haQHZalBLxQf+kI1ajPrKM+8yuN2NeN70zQB/rMSiMxVEXD0ZAKJTdvOZ5cY/wAJxlPHjtGaTI1ORfQm82Fw+XVih9T3x0+f4sfJ"
    "eZexfuiI7LPgNW0L8B4KumOaT9+71W/lZaWIuS1VTAMyn6QI09mDc0PbTWvpehNmEqt1rSyPFf1p7s+7laaYHOV7OA73yAkud/Pt"
    "hCFDh2Gq/Hznd1HJk2TXGQ6ZvZd1QnKdiCnLXi38cMRP205Nxmbo7VxjizqHw/751lF32rk9Pd/qkmPdeG1AuLBF56DP8N93f4Cg"
    "JUbZ3oBy2JCNkyX3bwSRVkes0fd3vxGPLAePlN9t9CYct8HRSM1v1uV9hASVLaT1QOVSdSEZO5RcO695iqC0G8yPAzGJ1MJt0MLz"
    "5N3No55ejYf9CGBYFoDpkSQs6OrqJSakVILXN0zKSlORf+O6/3lDy0u3Fs+02GDB9wavzurS90/7j4d9/ALLT7+xiZgWlyB9mDvK"
    "dLkifZ12oYnzjG8fKtHggjEz/JVGWWgMEh8O8WwNzGz9lCH9W5vU3nP+lw8XccAXwvkUtGom8U44d+KmJ7HeCnsCqfnoQkLz48ya"
    "NAv+CV4OoqyzePFStCRc/R4IWsbxRqsBwYhvVopAQnEY3GV9TSvLXe942a7uYjHh/aKfyfl7lsnfjSQYBiRzjNsx4olh+nerDzl/"
    "qVwXSIOknRxXLwAR9JtuIj1hJvIxqbbCyWI33DMFjM7quhvSqmIZiGE4w/PVytZU1uLZdAOItjj+cYiIygiP4EvezEu7rWINAIEm"
    "VJ5ldmaB5M7tBODHthLPUt523p6vvvvtnChhREQDCsvvqt+KUcgIy1XhAIWK7GogSewq1x1H4FbyDb02N8KEeaOWC7D83ZLtSTtj"
    "gextrX3JC1PUD4flFL70ZDKBUs/RIHvodccemzxj1ytmDgYJl87HGbulc4pVDFdkY1VIQmIW7yB93IDnJXiaBClC9l4DpHSHIpFR"
    "JJsew9LnhG32BmNw5Gcvw1fbhuTyDGNV1G8oObd8pvkR+a05M57qezTLq3QIOYrarDFkOR7U5ry4CufPbySTAasROH29UW2UrowU"
    "MM/hd6Ro/vCiOCrlUKhqU5ekYDLXNlo6vQeuoHkVgDv1WmlwV0QY85ezTmaSQYhBeSt1m7rBl6koP2i9KY5FTLoC8m0K+VL07zYc"
    "295zAub5MUAT6cWipKH+Th4nUfS30ZWcRCITXLHABEesOJjgWIFypXBR3uXrupgPrhXpHD+ctZY2jBRR7/eJHnqNcqXA0CUnrjW+"
    "rP+jZ/HrLU12re0UbeF2xZui7bjjM6i/3lWTsBfE1k84cUaY0sxbvnhjIJ9BlBY5SfZ0axkM+ZWkkvhNOcH7Q14AW5kTs0OH1rc5"
    "3Acv7QmK7ylP0TKYYH3JW1NmD3uz4ZrgR+2CwSWv474vGcWbhtmabw/m9VnAdVvKtv0p63IZBGygZt7SrnXwb0sYIcIsp4mc8CVj"
    "sdNHXdpUPF1Ip9M4cXwsk005viJNmCZRsl00uaUqWB44n8ybPDWLNh2HnO3ZY2a17iSA4sDdkDQ7gjLJ0BKamY6X52KvrgPXR0QF"
    "i4PTcWLms4Wp9pgjVebzb/Sy2kxaYwmrggKKGjlTHlyD2EnGbYkGxxFBV4K4MHKOnhUAs8acEhYh4eE0ES2ae4bCjYKniJOFePhE"
    "Pc2qA8f544dtKgZ6W5HaFrDFaGpU/RbutE1OzapvAxMp9VOEI9/TGIlW8hAu+hZfJG1eLeW60aJUEW4rHTMKggOl7at647QCnciZ"
    "9642m9WRSM69MOfceba6lQYVFMulNfCKytSmJ8KrOAZb7bpJOpjWMZf9GeCwJ7rMBXF6JSwinCbbLoCLY4OWZzUkK8dh0ncDIfNE"
    "IsMVAFubK33mgLGGPu9DOiYSn+eTUb76N6dnv/STSEozGV/ikzBef/6EuqApHakJmvqAwNuZfeK6VgoAi5Cn4hiwn8Q6enxCEF35"
    "119/jbgeaYV+E9ZtK5OvIFKItOx5S2JSzxhLML+9cf0rFDkZTVxQkHRTKmefkgj6nkYv5VAfk77agC7jUi+lf20nE9OnfxMfkyXO"
    "9OFquHUZFxCp9rm+9I2FzvQv7r9+9ezvY8ePzurYOVebl3WG/2LuCZ/tXOjLM9jYa1qtxmT/x9LVcWcfsCvISFngrfgfkDmTtrH5"
    "IEUCWfTMLmnU9rljsUrmgynzweswqNk3H94ZFcpb50pn/Sf04o8IsEKQAgy6Q3G22MadsGtr8tH/rnZt6aa3a3sg6rPlNmwed26q"
    "XN6CLTNoLNihsXozNfqWNFO7FykztY6zYqYO41cztfnyAjO1r1ZjppaB/RIztf+CmKmVNpaaqVddhS9mpg4TKGbqyvzZmY/N1LJe"
    "rezWQjO1H3nIl1Kc1ZmTQZ0wEPdobDP8wf6n99R2i9iTWeR+uYo11ysGdW5bbHvjTZ90bC1dRg+G0LhQ5Snf4qeYlpmIJScCrJ/h"
    "X3dhpwLUwfezQSF3ffoRvZxOnCskEi5Kff2zY2G1mHf0T/FtqlViHfVqaeO1Xs3cHhMSSAiDY3VwyWYwdXyC/iKjYlfQrdbk/qtP"
    "vIrCOVtNqV8H4sJl8qpRKjOCKaKtTNCMGUDucz9LwFq6Z+vrs2syb/gTUZ6TOQGYq6Kyaha4WrGAeBN8yeSdcn1yfk8YJ2eUE6wG"
    "GFmoZztPnuDDiTX/bpe7XJztTUkhSLUL/Mtuho92fniZNxcaUMysRt0fjq39nIukVPBG/U8UYj0TTFu9U2mLiwR4qrg5XTJKJ3Iz"
    "1ZeTKeDWkCGO/cX1wGxcrSx20aztYnnyiM3QM5ppQGPARtdMffnnf/5zFmZCSpNPnKe3n//5/8iC9RRSqimwoC/Yfveq+yC9Madi"
    "aqP+KN3tTh6bXvkacCW4xxdv4lKcKoxx2mSCqdSyThmGEfWMsljfdVviqtsgUhLTQLNyKyOaXdlAU2WIainJd5kdsmMNR4LvvXyx"
    "aywRmPGz44k6H0qKRg6cJ4iDfhE8gYVAEOyskEWcRpzON25pE51toi3KRNkHBuhMLmtMZCdTYNuw6nXb7X4aKic7k+QjmH1ZHKtK"
    "NwfWquoKKzQl1BWxrFH2uuWpWY4QFqk3gFabUG6wEqMMtCuXcXAgh7VSKMauR1YpFEA3evAFsFasksNdarVrl7rS2uHyhdb1b9Ur"
    "rSv/a19qo379e7zWegH7ctdajOtXCRBn4l8hQpzlt7IfPj90nviLbsL4yufHhP9bX4MNrxiMQbcT4n3mZkkP+VoZfKRb8A3osBe+"
    "UtlqF85nrnkR6sensKKh7U9b/Esb81zut8iidUoAfKNFu1BKJe9vaPU5YQy5tIm+N/556u6GrlQubqWvVO9qlTuZn8y85vJFn/HO"
    "r3z1MPODa1fywkW1wCIqN6757O438x4dcENQw3Z+J1/1AjbvkcRH1Ve5hCVnwc9XfN3SOSag8PoLF5WBPWcc8UO04yanlf2TsD6U"
    "pDU6OF4Y8tvKXJA6ynOG9aCDp+3n3z3szmMMPb1xkF8UvBGryo5BHFyFtiAZDrCp+0fYMnLD4+OQnjni0P1mqhZzRWLjuwWcmqkV"
    "zQYv4hlxdzwfMC3zsxn/2VzeaEGCSmgUUos0RH+1yduDoE8XN8JgX3Kk+/65B75t3108LhYM9Z9Q+s2AzDgkFA30tjxwTtjoFhni"
    "+S8SzrkEMkXhDzerLZ2FdwHGOF7xNsef7Bw2/kkip9c20t3RZwbefZkKr9HoVhaXDosuRhN+d+U8LcVwf0O191O19+Pa+8nalAhk"
    "gw6cjVodRcRIk/vGJb+s6pPUc37mveZb6nA/s872y4OMPR/IaAlO19BS0rjCU7q/UIxj3+jYKZKmbo/PBrNdWxr+L+/s5tUnMUcs"
    "e9tRtzNdEUKQKjnBhhclZcVBwg+WNQIHJlB/sbPcwSJXOa+ClFGWk/Ku2LOUd5//NMczVr/pktPNxDWeth12vPi41vNA98UVWRZ/"
    "1wVSMD9avf0U9zLt2ZmrwciQ75gYD37g9DcHNITJzN9N5Yd/p+4wLHyzAwzPDp44dFNmyaECORB1BzOJ3JM//ash0GoYa2hQ4Ibo"
    "3vAQr7mMAR4XA14cuR0eyftytShJ3jviEShhKzzdwe0Kx6owBD1hbYMJEYIrBN2M/Kx6ORt1H3R9sjgthOgz7cSyK0AI6H9rjhwd"
    "0ZSce2f6uF+8cSXYXGmLezGXMdkXEd894xgqj5qxqtLvmflMgTrgXB/66GIdIVDF+asZ2X9/cu4APgqXGjmueFVw41m8fYPH77hT"
    "mnnEqFdXdToWzpuFLxmXYxbgYgUj5ECT2fpuqBcdPir70f/ySsMNPaXLKp5YmBy4PAUJt9urrnVPDHRKEM/v2+qVE9KMoqZ6Vh6T"
    "CBF1wzrTbZsYBe3Eg76fVMrvAM+kHlrEi6YZlW0xKMKKyrVzgM3Aq18ovwrLCw2JofuoxM9/+d8yLvXzX/6D6Dw5rlXV6Dw0Fr6a"
    "kddzYcBcZGt0eN26BzVRX+Je3h/7qC+no14+63bCWUirzLdcIZLxUkvuJi5EaEoXO9wlN25OzzMKD/IO8hEbByyz+MS7IGjxCn4J"
    "0FLiSoi/YoBz4fXwaSZocvqHRMkRKwG72cO97+GvRMDiyIfI0qnIpkHsVBnVSagsn/LAmwxp3WUEdT0ErjpQ8aJdMyPOncrakpVB"
    "pI4z2u/iV7YQQ5pNiMRCmqWqD3GcVyGtBYXBySm2DklGVNzoCNBqSffKF3FxU3c+2wIPBUd1mmmcQ/yCMKKYlpW3weSmS0ElDhxM"
    "6ggn7jqrPrLYH72dWR/zZ1yTndG71krDjuSUmWc+D4BR7vRsJBaGIagY/IGsouSfOSsrfQkN8w/96Rzd8hf39o8FfAMUK9gGabYC"
    "lhXjosFXUZTG+Gw7T950KRdHY8Se6TrvnJyjslCjQnn0VqnYImJAu1Udx2NakAYm33oeXnF3BH8DiC8JsSaG1/Ye/wO9YkdVMzqc"
    "SIB93T0y+EW2oj92JICIS9v8xqXiIdSIS5q7eqlgfHyY6CRUA7zfsKainG3lLu3xZq+pYo8ZU8ck1C1/g/hwZdA2E3J51IGtlkby"
    "nJUtVljjehB5UBF3MNppTweQYC8014u+UGdtuLcTefKF2btvb2yWLbPDkmXWn4mUBrYZHz7DNiKXm+ZeITbsUtcT6ruqTtmQg4Uw"
    "/I2XVpeo1SPdotPJWz3VqoaWOjWgXk3fGC0UafmCikl+gE6XWTOqPWH5klqI7vXWuBDE9Uv7tB8swj+D9Bp5tR/wVd37nBykEcgK"
    "bKotrRCy6Xlxl4RdBwLJTrzi3mvfJ5SdMfohKzNwjazvOzXj/bxnkPBLHEw4n2N0K9031cGEWkuOG14u6toURxz4A/TSAKoTZ+Jx"
    "07hlrmspQnJq2MnYTHh76ZS3edLhVl2e+NI4SHh4yYkLVrVhlZT4djZcqktvcahquO0M9nqX+yovMKfRsg097JLkPrxES6uZGFLG"
    "ifBRCWj4XLPfT5A/O+UD1HnDl0/KIKJ2ymejyqyd6uHnxNhO4pRr+dzw9ihTWbeTOLRM6k4zLdbyaB7XGfyCbWSBwU/D1HI+ghzA"
    "mJUn9JePDG4Hc9DnrKg1FnlDSF28ncg/1ppSwa20gvwXRa7E+VkLXSn8u6i5bCxdkHU0To/hRkrrT/9pZaJs6aQhKbl8M2F7TARF"
    "omzPK+IcZBw/TAPRnkzpG4gV1SVbkdWElVxieq0PhLRrqVZQimu5PxuZ7wRB4zI8Z5VVUkG9F8A2ovNNpXjXISVI0z85DPhoKakM"
    "yR12OLxwRwSLij2rIr1HkqqjP9SPQlMrXLgyJUQjpQ9KNFDOBk0FCIpP+2Qzqa67lpaSsI8oCkRcQ5+eMqWK0Kb+nSC6iEP8MppS"
    "NkWeSI/6p59NPGlP7Vio7xkpB0BuwdBSITLPcl+7G3R23OV8Te4L0K7kfkClhURzLgosfwEEzOBQICoA73lVJTz/icE4aFYoFwrr"
    "Zejm37yXVZUBQ7iAXbjcGuFrrB34MJhOeRkThvoaykH/1rQjq9BPib/RIioN8V8Ocls7EhRYLaeyj9+wgkYekZ1RxwZPxr6NsNX0"
    "fd0jUWrI0V5AycUUw4kHGW5v3Hck/CWZoRpcWJX2ZDDsf47ge+jkXhLJ+8Dc1xhfz3MElKF6sHGK7jHFOeDLrzg9jhvXrAeF6oRR"
    "IatfXbzsohjkBT8oTjtoizRD5Lm3eNlrF96trx5f9ijLDUqT1Wk6k1D51TUGy5qQhmrUKJqdqAxNnJAFKYCulCpWF/5zlz7pC4LV"
    "smGZITzWrwbI974E1RxW6Ge3y5R6CUn9jHODsctJIzdrN9WWaM7f7w+7yCFf8YE8FtUI+XF2p8dwAp6SQW6NGQyZ6qATNv5OKBzF"
    "0uRIwoVUvJ1s8+ZlgCNVI2MibFzbLgCmnLtNPegTXB1AJJOTaSEnURmWKG3t1gY63GXYGoLRW+378LWu3jP5xGjI99702vwH93QH"
    "zCjHbXPBSz2EOKdvz5j1raAj1VN33CPj6YexXdPByXfUHuZsEUfGoKI9Onq34PirM5MHfNO74dFqEFeua8H24ZVfWGw53K3qDqNK"
    "FHF7yVDIlieZVwyr0oibTrqBLQx/0m2QiH+iXbDXX5q1sgrJCAuEyiDdYR8+2T5boPxua1KHZsmXjgceu5GVn1YCsfA2MLRI120n"
    "Selnke9KKL4II189V4oqdAhC2wkuiOZkbw7/+ca15NWIfNX4XuPXlLlIM+0KF0aX8kn0TaQcExOTmYwiM7SlHC0rd67Gl1Ep5x6X"
    "4aQqLjc54rLo+PodTOi10WdqaFwCWE4tXdmOegn6cjnTK9NYQnLwb2NAUde0hLU9lf0GBfjMoQy45zukIEdUpUfZrvHAXH3v/fKg"
    "t/TixsQQe106Mmplt6/Xul2iECo04PUDm2w5AhQi1iPaxVQg+73gudPBx0mSesQaidafYg0aYhTocDSUe/OCUnTPsRFjAGo2R9/N"
    "7tymSyBRTI993ghkpI/v6Dai9DH9QzqnepDEzvr9D70u7BnECVg6k1+U+Y5EXoJ4/xQsEnOisHlymEjPFwiN3VbQEXgHkU1vjf6B"
    "zO987N9o9ifY8xq8b+jhdRKlsm8o5Ij+vXatyUZLyVgfZ1/xsyptwr8Hn/o91V7PbupERwb7eIbQbjkrA/rw9Nne6/fPH3/7+OWj"
    "Kp2RHDPsH4F3ayDZNwP/slg7gX/I4K54Gth4srjYmRQ7GRdsC60v2NP2Dg9Ng8755Gqiwlgq0A2yIKhPsp+tU2LB3mCCzIazCclj"
    "o/qPFVJXsW168KCgapyalcHB6+rNpN6IUtKTRAmNcH3ZqZSddgH/FhVjWRJbYQIE3wPE/tCtLELqPesWjDU6OxmPoQON4ueubpW9"
    "NktMJsSXYhXTabLEpixyXAv5TsjWLFl5EaNWDKlvQJcXQzzbTEC5SIQroq7J+Xtl5gRKc92/FDtzbhd+NkgZ4G/rYEXtGMhYyhVq"
    "GB8xW0Aw1rDP4HUnY06ZThvldKO98XWz7WHFq9agY/JB4IuGisERBnoYWFqUNeeAk1dxnPBfmATXor7ckq9dS221o9k0sPWy6Fvi"
    "7e5cqm2MlksdyY6tA5oB2y9FuQaZlP4kz9MZqMQ7GDF6ZKQ8AW7gaALtgfMVsz5B49HVmpaO2AZUIw9bXyEhdzuughi5TlGvzT9c"
    "Zr68udB/1W5KjvR13m2DkvOq9cqKwgaXCceyEIl16NIRIV22B4ZxabtmWXDylCEMNnIlh1sIVqxFoG3wq5ZctbCwnHMqlAhuTOFk"
    "pzQsnMI/0C+cs5R3F39tXG/VHFSnXQ7wdieVfCNB+QWmF5ig1VdTJ15MCchu8M6hyDa5bTna5I1ID7G+kMvEWunoCkuDhROLDhnb"
    "gxBjjmntz9vd6XR40ZCLM5ppQrZoU8AmFdoILeBo4VtwP+H1XJTgcB1X6E6jGLOsbuiEkmMVOGYWHFIrdabxAfeYKfQra2jozQcG"
    "yMXvu1DbzftT6vpm+xYd59Uvp1otS6vSe8xUo6HfkQVu4ogTseEHm0OnlcFY2HhKBW/S/2ROaUdQfl/90jomHVPKhTauN2318N0e"
    "mFEDvab9/kISXfGuOvfS1IX8taVji+IoEjH6U+pLpgysJ4wL2S+3BeiKzqsZ5SKW12TpngwnMykkL9bOBr358Xa+0b6dZ6d8SVvr"
    "E6rdwZwbWKOE2UQQR2tSOl93t9akP/vRCTxEGYkcrpXnG5yY5HxTvv6DfPdiQ4Oo3WT6CdP3m4vfuwH9zY1bN6/f2vQD6XULYgOz"
    "7sV2fjO7eanBMEdAFvPtBbuF8iiewlrJO5BCjE/oFrMAgOYaA9C0susgKbNrjUciUG8WbbSwxkyS6qfJS9gpL+ddcmJ1QZA+M0tA"
    "dnBOQr8b7xfTrXxBcprjAzBTPRn573ACLu0p7QTztZZDYJDGwJVDW/hVB0qtGPz+9GO2HrAzdRCadq3wh2ISsmFGDfLaojHyqHp5"
    "Mmrgd+xP5XrDimAyeM/ossgvtQYt/YIKwPZlijc1mBska9TgPNAqE31BOn0wQUaf7Hrmdo008lTmkoH9Zqf9+wUgCF91aRV0r4si"
    "jvfgNWXj19xeNKkseV+ubejO5D8uZKe6rffU7TQmONktHSLZxtoaJORmhXmsttto4KdHxlk+orvu+QIhoJRVKCQmlrk+NSR4CniK"
    "Db7k8l6eISsqSnTcK3pzanhzgJ59277+WwGdRWHLvqsxYJEqY+n1Fo82b5JQQe4xkfyQuOlmY73oclm96q75LasiS51c4YzH/oQa"
    "g3m25PfhcDKZ1Z94Y+jG+Ktv9qFlnlKa5VJcGHyb2VBMY+lJiMv11TqGQzk/OeuNcx8ziPabWJPr7P0nbV+7tqUH+MY7CTBBSAa+"
    "hTefypJmHTQQ0g8DEYhvCS3f8XuA3/BbtQE6+T180eXtGn8HM6JPwhkeF5HgM9/mdaKXTdntf+tAHnAjw0WLrgInQ8o1BkRuMSOu"
    "gkKkV0ad0i91Y/SYrhrZYG+P4rl/yRvkCpfG1OGSSENwF76cfUk5xju+eq1x/Oi4D+zFzsYdF6MgG+ULXW/CWVLuxqocKlw6o7sJ"
    "+X6Qx/y4ENKAbncEI/cb2hpEPc7jLJ9ixdbFVR9AknzaZ/nf3Hx45xHwhT65dObpjzzc/Q5N/61v+YZvmV4hjbRtdPPBo5u3H+eQ"
    "U7jwbV/41f0XtuCDm3ceytdbYK4Lu/C6T1k7Z11kfURX/r//96HvzE3bGdv+k1v3b23eDB255Qt+Wyr45Oajm3YaOKhWgK/IBguz"
    "pHfEqDhfx72uXkXJFCQrrpQmkDOd61vyeTkBR0gL2Nw6JG6zdiakSLpeJ7VAAxkpsti6Gj151J9TIvIiVld5wmtEGE34ERN2P4Ef"
    "nX/DJJhWh5IbW2G0n0kh6YOPEey3yZxbtsbJQ+HGL3f2nn3LAEaA3sCfgD8O7+nRzh/4Pf2V4U/3Pk6MbfsKYyvmpCaRYCqoKQw4"
    "1i4mBudzRCl1RDqzeBWqeEhLFRoJ3URc59K+h4t9r48X+l7HFu4aZ+pjcaZezQBq7SCmZMlU1Ey3ludf3GZatkM6r4aFMz6aEONT"
    "18q6RAl8uavOelvOLLyHp8fMzpEJ9Ud1mGNn8l89uauWQApfxZXv9AgL8wCyKQ2VQrmouwQaPweGxuGsi8Bw2hUH/PzvAWY6OSem"
    "cDiHbIK/WfAWm5A3d3C934MNGtnT5qjrMzqH1dwuF9mucC2nRuruF056nANmwT9EKfe86b40Lemu8Lg6I+QrJRNSnnLO/dDDdFHm"
    "kwQZayGn4WyhPC5ZtRXw0qorWP8Teh7k4dIUqg3OdJmBENDnyLpNPcf9CkL0yaxkuD7fQF739KtNeSVm5+NKm7NeRcD1zF1738pK"
    "PTY4izSFC9JlcQPXjP4N8bB/+jO4tl6uXIlwm8U8WqXCepZX92KtX2UaCCxmXOydppj3vxLviHsr7ghf2lP8uNZNPDamI21KnQvD"
    "VuyCsoj9/bKAq7KPQ8WkXwq84EW5DOJa5JSV51Vo/yEM0pz+peQ1SzPzhD7+D9TbBpPhWmzypn1xzC82Em/ZkC6G39fRi5Vs6O5A"
    "JyWB5Ej6HIdLQYOP6DpCs7eOQA8Vyn+hK5DUs8Fj8gUgD0kzcG12B7HTC4xZsPDOBSICUNnXE3Nkm0Wg8r6Mba9UyrWH5tfEwwAe"
    "Czp3pTWmppiWo/k5FaQZO8c+DgZdRvMUoHnWaGp6+1YmehXieTARU0aS0aBXGhs9AaOVVaYa+v9m0k5lEebk5USsRbyjt7mldcPw"
    "2UvFFL+gDd6fSZWfpAemimuFuTHPhbsTl9txORu8OK81/RhSC+m+IgOPS4ZlbEYD0NNXjL3fUNWmcTWXbGdi1hc9wH7/EEgs4KB9"
    "RG1DSi77nDteIKYAGZrrPlNB49opjs0bt10nfHZGFOtYdRQfWFhKfXrQHwwpW1pTPDrD9tuZ9j8H3hEndSA64cZ0cY/9WcUN9R66"
    "si0uvipT5b+bT/TJfGJ9XC3vBd32Di/BCNk19sGkIN/Qbrb76AmQUvvdYkBOBbSwU9r3ElTfFcd6Pu6mpJGuGZSFq0wjT6XAIPlh"
    "yeGBogbc6UndYiBJUVP24bfs5qk97R0um6uqt1m/iJ0BrtATZF/z2G99CTlpVKrOmV45fxpIngPyGyyUNvKnr18LtjKqK15NhGXN"
    "/JcvQ1TgmH3WOR9ZI9dxrz2i3LiTYsDQUpqPrMWZZNbhHw81xHbeePOP+btrzXyd0iL2CdipV7bDofX94WS/2vt9e2FHb7o24eoB"
    "+WnPXdJU8m9kIXYGxdl3r57rW3Hdpd/UVrAkdtvHsz5c+an4Fv2CXlId8BHUPoL+lDQme8HNGuuWG1Ok6wPHDpK9i7b7Q9Lu9Rrd"
    "Jhpk2m3wnxo0br5eG5aEbpPChTT+odvUQ4FUVKe4kjFzmWM8rRSpUJHLe4SoFqVOccZPO80v8OtL43Em9sIjN5/0rbwShBFcdn8Z"
    "Q/pyexfd0TTodZE2QgaUGXQM59nZ4j3KRtHubF6OkgOlS3hGsTS9RkfjRkMVSrShsFEfWEnk0q3HRaIdLETQEHaBOq8kaIBTtfIl"
    "p+OedQS+h7sdadWR6lHYzS8Jw/lF9LTHp+kke003O3je0RndJye5YV6DBmsc6KjozGVcs7ESozlHSUwHiL8URFjR0tPBcvt6IiTi"
    "Bdokd1y/zCNiCgON3nSBDXjvs47UwCn4ehHigDUVSTbocjRFFQUglvR50NUQuaY2VxctEbrTa6c6hIxEcwRSGxFWW1RVK0nO8oBu"
    "09ILRgRhiRrzcS/9OoLbGM2/Q7bIWP+Fvumi0IPbKg6N5g6/hcZO5rAZrwxYCIuu80d8NQkt422da36ciXUe49zw76UwN6HUJVFu"
    "XE9X8PqXopnGUA/G736p1/+VxJTTcqVv0vRBDQcI61ETClBZEMO8fRQQQoL2L8yuKZF5mk65ieDraLwXnZrggkJoeArwhxiK9aNi"
    "CeYVkLfVGB8OSYLJom/yCGmXk8GpR2bzHbG3CLO5yia15fjb4ZvauXQokcBlSI+82fcoQMW6V2FodsNi9svhO1qhOoxqIhTuqNje"
    "JdJqEespcZAK0GVNwnX1Sf2GI6Pc06N8IW7haH5UiaFihycxK8dJOhK4hQHa9ChyCM0SVg9tl7bFmK5+cdOKfXnIZ7R91Yl+heBg"
    "PsvtqwpqQGRgWudJuVuaL9SPU7L0qkaunpWZzdRzi+o3yzwRUHuRb4v67JKNx56fksXXzfnxyFVv84umWwMPnrhk/ZLuwtyt8kG0"
    "ZAGjMDeZLiOgr+J2W/LCW8yAsaEcA54fpRnwQd1eOkiy1TkdSF9wkx0wl6AWiEXDzx7AeXfJv6JKwLHfcRrQwX+Ps1O/4JjPFBCR"
    "7WPMxwvKWLIgmF9zrqF7VnaJ2VgaENCE3xOReF19HHk8CIRjGnw87u0x5MWiw5rG62ORE1VLwik9jzYMPEUE69U3o2O1vaaTq+A8"
    "W6aU8hSADEaJVzw7v3wO88gwV0eELQmyW1yuZ/1riHuudGijbKN6Yssp5k+5YANwmFx1QqkFiaruiEj2HfRWaX5549K0KuLK4maU"
    "zZeFtC+OmMPSXtoSEonHC2S3rUUSdhCXzUhc0XrQN6kYauzNxaL4y6FkAuepxfrQKwAjdEKloXLaZOahOAjJg7Z2ngRo8/BVAScI"
    "F5JO4qrzKTLkl6ZQkaPkgNxOzLGSFJcKCxVWrT5XqucmK6SVUUXPi8qZzcGuIzLIyknN7MUxJ4VOL0so7nES06gDOJXusDsb8VRr"
    "2LQ4xhGYVYCprty6mKZxO5tOhsON5Xgesr4LIaoMP74MyS2c7HVR7ihhpGlyFTiVaC3AM3q/aN4dONivP6f4wEM5US5nmhTlSBnU"
    "jtt7fGlN30prtBAVKbEAjfTskx4uuy8kDeSdfYLkgP3AErWf4OXYaivj0BAwE3fxEtOcZpYOFVlPCMsmY6XVVtWa6A+zB2wbNjyZ"
    "5b3PUz4Rv+rOlBtq2wZpd0rRNW7gl5XADlzFkjDoi0YQYy/McUE9qsfTS5wPF98pS3cKCjS3QC2B4JfKxcjctETfhfsMU2H0lEjR"
    "QSRtkQpHPs2a3sz8qEMm8SDX3CIQa7BnyCX4hQ0hprgPEpJrmLfomS1N6XdTGurU7cZ1MoHzshinJUZiwYgb5Uc07uvsnFA2S7kA"
    "oBQ0S62CQ7Wrw+FlqVvjbCGzJi5e/pLtgVy4KL4D1Sj9c5eZutdZ5MDIkvMZ/zoSWH4JrPakHjHG3JFtXFGWN2sD4nhSSxlMVZYg"
    "knIX7w8+mqh8kxZ7QUn16s+TS+GzlBp5fHmEF20h3vsVBOdKpnLSDxdRdnI8eBS8eFr8RAD9HPKfcwsMmSipiNEls5+1iojcnmqM"
    "IR/W65bp3SU1yjC5wWYZlMoupK6SdRularK72RHPnI5dm00qfT3W9ryI0NqDD2eMFJVG6Yh8HZZjbMSIGkCQJUcmg7hxQSafGsiN"
    "0DjMsKnG4VlGlTfXeoOjAd92WGA3j+qV3/ECOKuln9S0oVIJ4yXF1cdKWwXqgAMH3EM6TkEYtqOkz3lvlGH7kQ/3W1ZnvhXFmQcc"
    "qAqg7kVSBA0pbJyr/cwE36cydhArKIgoCkA69IeHGYExXkxOKEA/pPAw8fiV+nHEpkQPnFFm6ya3zOlAGFuXmu0KZADF4PjJYWQk"
    "1UAqTJJrHSbjYgS2O6UsfF3C8c0AYYDW7hdYO/jl3QU9h7ZpSrkRcnKPliuhZJfVMIoe92BhLHhXGUmFtSBLHUMNLtKkoxYgGTQ5"
    "iwFFyFiv61WzqoRFeROYyu2bcNJI6zwehVCGIoA4FLWrz50hiMf87s7u45dxvpYImSCdVnxEwQzyxSJBqj4BVuFMM3gnf+bSLyEL"
    "hSUsPP5ylBNASzWb5W4t6RyZMQufA8dNAHFr6mp3RNJ+z22bq5clQVmXLsI/IbbnvOEN2UXJez7za9FXZuycA6df/Bu+ZD6EwXcT"
    "rcB1ZtscI+v9c/EAIzLavppG0rJEljlvm7uPueI3693KCEvAHiuOkFdG9hITvwC6JjYAT4Fi7d6Na0Uow/e4rqL3Ou4qMxWlfFpi"
    "X6ik4PVhNUKgInRIECEYD1RayP5DXmzzt5TuBSTBuXvE1bDLxyenB+oPyRHPbTLPm+g1OJm6Py7OLch6O/KmmM4vSokFhW9V5FEb"
    "s37F02JCGDU8bgmIYcSCHk6mlPTosJNV2Y7FM0zZcFyecnT88u7VPBON6kWZ36HJF90xDTVclZ2Ux1e3GqnQLEcpbYxLrMIArniv"
    "4bhmuVwqoe9IiUgnvtsudJ3TvEETaNNL6X0OMH94iTmVHPON7/YetMRjpsn5f8YuoRRFfACkt53tEl2eccQqqUHgLkZWQNnXUF4B"
    "65ZC0UhIFbVI1j0iqTzrHuIB5ockqLauiRFCUz4/bn3SWY9/AcSvkeLl/+AXxcS9rgi2cYSuB3SGd2jWgEtptnk726FsdZvXN293"
    "XCUU2Sm6H8jbdMAIzsBb62ZqZ6N7fvii9OA1VXCfhj8q3U3hpApoK4Q/k/v3B0E84o8fYx/vPnsJPRSBHlHebmRWHHUvEG+aIViE"
    "7vgM9k9rNe73eyyUSCnwB8qqMOb0VW13YbkonnfncbxSuJhcFC+KowaFd08+uJvJSC8m/AqkPCrdSebuRjJaeCGZN9MlJthuV67A"
    "fyyWl3ljXQRZWYLBcI+rRjqxb6bCc/Zo4tEl9tmaMGrKT0ACgYTQYcta9qpbTPeJWC5o0YiB6kvSj82FhxZKwfsXKp82qY/kxqnV"
    "f2AP5wJPUIfiHQkbxdWkNrgyVfmNc+gcHkJWxnvaLtToMfCtzdecECz1sk9vuj3O5PTOwujKIqTh1BjWnP4/IuFTFoV4UhClizll"
    "5cLPf/preONvB3j385/+BYF4gvoGARfleA5Zz2z78Yf+xX1yoV1y7e5yoEDTVnw5oapLqi2qF4883Otd8jY6Nsvbi47ODvZJOBSV"
    "zVVYAO/6bthoDMlOmyfXpezUtU9Hs7Y/GdfsQKRv68tlZNidErCJ5NvTPQ4UQSKOwdjBwNOmj+s34wWg7/1AUHgr6z0kF3GyAey0"
    "6lzCP0/WwdZ6eDJb4bPR+r1ReoF6QVrQv172z8Jfm0tTTKVQuaVT302rgXx6gPq33F0csnjHEtZWlRk6DmjTv9GjV7LgcS5B33iX"
    "LYIVT1VTvx76VyeVIQma3i/cCCsXxSpJwohPetvBRYHbwV5/frlsQbReVeOR58HGbGP6e1lr7omdNpwlJ8llOSkvJX9viQc28/11"
    "B+7w00I7nF33CE5XseYxJaWu7Xd7yZ51IQ3xVyMI+wCT6IOTZm2S9Pqptul5qu1TaW8oPeXkMoVkbZ4ru9cS7joETXE7L3268jU6"
    "cBMf+24KD2pmgo1qs/iYZKI8Q6Rx+Ei9RLbS/BmBLTaCWZHk20lD2LMlJfDd7XAWeZt6EBWoBOsrdUe/prshj6HEvZ351LfjMvWV"
    "TD+fxQnEc6TMVOqIV3vGNmbqWQf/aenR1KFTUQ+ppLd8sK1bfuM2cmR/1mbuYdHpL2SmLaPTqFzCR5Gue6YyRDuTHCpywgHIhm4k"
    "B3PJ2THrQ74vguBEV+d9kOzGdQp9vnE9I/tL7u/FHFzgYG+jLtR+ZGHDy4zc0Rx9Pk/P3ILG1nL2JaInHNNLh6f7uw2x/L1SY4Vg"
    "o5OqRICfjCNeOA9Cx1fl7rKHeAQlRu5HermmoquVShOflytu7CcdwkBlE48ZDcMX2LRxt35jAxLqbMI0qnvaX1NdMtuEq0/dJvzA"
    "gopuQNKrKBfsBPknuP8s2IjqafCqJCqyRgcZeQloE/I/OUFKIu+ie0h7HGmGC9dxf/kzvjP2jpO48WzZRxDBSgie4Txfwr2TFG4Z"
    "dHyXlkHKdu3wSrCcu84fdCp41jgAAIz3Mo6b7riqouCInAMcD5VLd+kyzddZfHhX4rMQV/jm3u/e8bPtjbf7622cnA1EVGNwNB/I"
    "cNpE3rfYZDffpUQ0fW+ZBuXZhlnBQJfFnxzwgQO2Y2QtRbJEaKP/EpBD9VJV+nrAxGugr03tbON3H3/bXLe7hGKwS8iX+wiV0Zy7"
    "nwy4Htpx6Hrme5Tg6phDGniJxafwU3zFLkohLfx7SUCLK3NJ42MxR+bCBqB9JE43k1jdruq6SfRH6mziGt2eA3q7ke0PjjSRBUFq"
    "k653m5+7J3Jf9qfzXHMjlqGEtqK3i/rNvdPi97nfxbKbqlYp5lHWaJcLyn64BD4inpJ6blBGqMNyiuBYESLax4oqhDFxSpe8SDui"
    "8y5KyHk5tTUNs/gQJRqkvdeFTzvTJV6qIo0ZsTkEL2Mz9ryrYjZ2OlWX8IO/Wk2fEj+uXKLE3ihsBWtWH2J34GmPSK836Rc+oxjx"
    "ooKk83t6SwcMKF3Oiw8FuzXuk/2MnmUHM2JJaxTRTGLkCWk9myFqV3gI+fJTSO471jntnxR0hGD2yFG0NOIQa1w5hsxA+CDq8t9Q"
    "PREzyzmGmZLQ4zOJA4gDuit9mVcm/FPTGHJqD4HqmCZ0zWEqaGV8z+lYEb46TONE8umXp2lLWNOjbeGt6fPFpvT53sl+VV/gjegu"
    "h53VjIUsZp9nIUd9p4QTU2Skl2P2arcl+kVOBf1qN90bEc5Vlzer6PGMRwVoV0D8Enukiu1og5R5MiMiUMUqA30SDlUbRI7BHpgr"
    "Oo17qgHFP//1zzzeaXo6pykrLs/PtK3J4QqbRM48lWgITtdBIoPPwxHMedSEm15t4VSacE87ikc7lSu7dPcv+h15FMJDamzrmuyA"
    "HIqM4ZFyjXBEHiP/iklxjqkPJi2ezFTuAvJFufvf/vU//u8ptL35eW6hmw/aJacOnKORddp/KcgK/3g8n0+Le52362/XRWQwIL3r"
    "KkXw7B2Q4qGYu6njv8GPUwZzKRrby6u9afBSsUMAn/g6qquyVEIuCF3vGKri1YTqoASbiKZKH7Lfjp1RsiUGYiSUdsvUs1nYzCq5"
    "6LdX7CEWrEND+HhkHEWrKdy0RHWVgCT+1//kLcRRpjIwxcmY+GLj1zGsfhbJLnIEqdLsn//DCjRbLKXZopYjfLbzBkpPFJnygHwO"
    "yFVr5ugmEMsirxXvsJK93Pmh1mnFLWXZ+bYA/iDAGFrMio3zD34t9QIQpGGxYRgDP1an5e5XWBo2J9jLVaxRcd2uHqWUvEdt2A1Z"
    "4iBkqsjGue/wl58hHHJauCqgefWx0h8dIKNB0QcKxWTIYCc+Yir4H0YykHiOsK8LRCB8qSP3x1XiK3aET/mz0RyLztE/QWRNc82W"
    "3efcabMc6bi3Fgy0FGThppiEzGdiircmQ8awhsUQ42ODIYzlipuEu4/agtuo3PWyp9PD0VbNRifKjrMZYHKdwZ91LfLdxnQyXaPO"
    "78OgTAcezfUhTMZsopL5Efs8qInUJ7MPKgE3QWavuwS3I1FSaipjkQSk1Wi32y10otmOiUjqxNGeJmviFHk5GAexE0NEsR6vI+hP"
    "ca7TuH33fUmcTJxZepFwZV1JnE72T9yrWG7rMqQpC9v8LQFNZlL6tCzhH0DSzwSMRYZK29vQJvZzkjiJDpwfgNSDNOWJ0lsSZNgY"
    "PU8hZ8oT8xUeBQWAgBjN2gxjFBkF7ALw+zDx9Nd4Is1GIVtpyq/NJ+j7iS75fSJQU1Rkq6TWDD45fNAyqguedZTDqaJImF7Jz6lV"
    "0TItZoU8Bax1y53+ci7ax88BHFIWCblYPLU6JFdnn6Lb99Vvjm/cfalM+5t1+mFP5MNBf9jzSAd0ad2WDrFH0F02oPCllEGWWc1O"
    "f9C9yMMA2Ih63BbUZ9W3gfw5cuhs53fofGd573gypAvUdk4wFu3s2/6YdfC0xw4o8iN71D9gjVteAdG+ukrP2bVMfccgKvmeSjxS"
    "6J4UrHidPYa/GWn4KR24Y9RqFafMF+Om9URzks4XEZsu5Yl2X3yplvuiVdEGZBoSeUrM3EJIW+6rHHspY0q/nZCTHIObMalMrKfo"
    "sua86IdANyQfufuA/iiLrKVYNceYL7l/7NZ4WLdVV9srqE6p4yk94jPYoegv0h8s3R2+VmI/bHy92d64fad9+zpl8dro3Pnq9i3y"
    "OZ/+/+y923ZbR5I2eO+ngNBdY6AEQqRkuWzQlJasQ1l/2ZLapMtdTbO4QAAkYYIAhA2e7NZafflfT69Zc9Mz8wpz99/PvEk9wTzC"
    "xBcRmRmZO/cGKMn19xxqdVvE3pm58xgZxy8oGwLLudQP6EDe53Tgq+ZgE8Unv/cFyxFr9bh0oD/PHmhxSfuObvyL8xXdJIGANUvm"
    "I3v4/eiFOMMI5VUmgYgvZ610HMef37zCquFPJkoaWV37wbV2dtQd2uCP0Ke1N3J6LtAKHwzZaL/xgXhBROKWzhdc5+U0YxUMbzxq"
    "oPmUOJ3e9mNZHrbsyLqdnHKnkfrwb5l2RQG9Npo17C+jWD0N5F+H3bCdrsPL6fvACh87RGH2bQWXGH4RTpmqFo/LjogLF76Eb3/P"
    "mJiOS1oMuzMHI5mzGHLwk7fUs7kJRf/L7utXZE9Clg1qQYD8UrOO0+zvwV+MxSSxIiZ8D79peRsjWm5nLKOaURSjphBBGGb6IvAx"
    "m3YujW2QCoaUNUAKHbIuGu5iQydXtdvByOPsPIERV3mOCVXTUiqCt50QElwzyjdYZtRlxE4ekChGhy7Knak2a+aj3EsTULrZ/NnL"
    "/48GODayWk88rGHSQsJA9uujjQp4Ywogm01VUgMR1U+Uv8tXUyAHGocmc63q4lA4cR73hcPMGJODrwW6GjmdWa2R19t/UmWoECFd"
    "XMWbEnS37FOcar185KX0l+fqP35LOV3V7cXZmHBVWR3UcRp7fYTC+rfRC1r5PiTvDrqPhTB3Ji3K7TaRiEL+rBMLNnxSIOaarHvJ"
    "BWFp4q3hYJYGDiZ4SpSQYeTOOmi2pcvBCliOaB9y9GmmBXpxYHF96HdYSPIdJidW0u2QhzwLnGEP3cKopWE2KmnTrxxMDfek2a7A"
    "CV0RxRoZu/IhrdWGyffbBfEZChNdnObnGT2NJro4lU/4zVmc5ucFNWmJP4zeMZDzNN81LFzUtcE0vrIGgoco2sGMDTYVyK7Nkl0z"
    "NeOMb9P8+NCiLCGuXXM9DdrmChAle0esoh2ni/poS5ecr39wclY7nompuDo6fYKlyV0a13k4H8w9iKjo7+4/jjW0y3vP9LnF7AVd"
    "RYyn7FH9q1FWdRQW3vUqyjawHqF2iosKnZUEoK2pWP1A1WrjIx7I8qr6OxGbt/yqvOIQNd2Kp3e2LjnBXiChwJ07+fY6mrYo3MkQ"
    "veKNgq9YJg+OrOMg6HYalSJrZucgxVHkmOvEv21+Ved4nfqP6HXUBz4ZDfKx1wH3TCak9/Zw4Lktb9C53aBVg2k0y0ZFMSNuR3Xj"
    "0Vqb9culqsOL3q3t16mtP7I4JxbmJLU2eqCZRsqMne6odiXbZzoZt3syaweGxxHNum/gANghK3M973q1++rzmNcAVy6ZOIhn9qDf"
    "eBUc121YK3LBRHhxnrliNMJRlz3Ldxi5kQgVizjmIXBP4Nzr8PjOMXgREdNnlGBKja3Mg43Id4FVuM9Gx30S4jAbBtbPyfYBrjxC"
    "fbgVm8hkowwZ+A8xjEG7LL7qFUZOFqSBJcqPnz61Kd8BLSY2OXV0j/rSCuggENjcD4tBYaURfw+yGxvfdm6P255V3XYYzka/SG48"
    "t4XzzKLeabsOHoIH9VPTpbx2lek4/9SM4b30AJkA1jUgv1wQcC2wmgGL+KjgkAhkr0SHDPkQj0r1hB3tiMKgMtmh8J4dkG9uJVek"
    "P4jywhUW66RKZR9ziNIHNTcrI6jOzqUwa7+puEucC4FT2/gr4yiT7yHnBxbFGjU+noE6NVHLxgsM1U/NOj5qPcnXwT9ILdg1yrJw"
    "N9UHRDHX78F7Zbf5US59Q266TUDfu2Dm9IuoaBRZbtuTKmJSpyVyBZpU5LQga1Ke6qXXPsWL31mbDK2gKu9DTvJzN3ToFNY+naIR"
    "3DHeHGWkAjl4CdDTuhKJl+9XHJL8p9WqrTQbpFraGxqpqIIivx9NTvgJxWa4FVrEJ2V5MAPx4MUDTe5VwuXQNG0mh80nZdHR0b5a"
    "4bHUgYoIt1w6nE/eT9rkQa3jquNlywwlFDeVxLsW3l9sC67RD+bI3JpE7vZHb/3MNcmtH6A9qu1Fv5GVQgyMUpmc0thMUW234F9r"
    "2C7gcx2bL0SrZi0Y0laVFcNt5xV2DGFEgZGB9jDLYsbgYUUGtHWpVFmJja6vuMpz8CzJ5eZ13OXt3Wt8HA03aWXlwm/bjd9Ausei"
    "wT7tM3gVCe4BbLUCHNJtlnThlo6+542fPw7ldUnV5W5bZFTmBn2xfzEck5+3GpE0SEjmTIwtGhhmgoengycXwxcwxMegezMNPDym"
    "17uLQZR8m/yfpqOAtdB3DawIBZpN27bOG1p4rne7at/MittUU/+pMIwaIhLNRhxlTR/+kYXWYSsJsrZ4rfqhN5za2l9kkiT63k/T"
    "e7mIm4nFkZnorScSMnmjt/b7G78c3P1p+Pv2vbEKKpRjGd/dR5o9hmIkLczTPmh1OfuUy4hG5cv5mvqLMx7uNB4URB473tXpPfrS"
    "isnxQR+sTbKUgbmRcLGr/aychKDT9kE78YqLJrsGaz8M1N0t2uP341sCy9EhqEsGSdDOYHNmNEV4m3llGBY0ox4B2rU8vXzuMKQI"
    "UvN6tCBsnpdvnJ7Tgfavw7as/BC5Drh0nPwlkvaIaaZsnFegL7MpHZCmbSWD5dhsVkTCMZnagKfaY4ybE3dmQO9kTpDcE3dEVSm/"
    "DRZ+elWUWeWEemfRFRSnFXPhESvSy5IPC7Fau+MTLuZS2qfy+tzI66QQPSIiKo6+xJDw70eNjS83M8jIKzpGVyCwhyYMkyl/aeJD"
    "d8/5PpkMKSB3U5KDKCiIokhG+JeozQL3qtyibkgGn084SgkgUo9qJNslyGiKZyboradsrae784q5FWJBLqb8Z7hFa7eK72fscjhP"
    "sacLnumaOfyklLcp68DkaErwXJx3GYAggBxK8tXwOkSpCIAl9cQkgKKfJomTxn9EcRsN045oj4ei5rQxOSHeI+6U16e3eKw7OnZp"
    "5qjxFVKa3f8DJ7VE3tilBAkNSZcwe0Gnd9jalFaGX8fhRwGO0TA0cVqnRnxPrJICVmzZBM/kvWWDeCt9VKWgXF3VOkEBVqm+pST2"
    "rwiXQh07kJKKiSEVjhmIk+wtBJWHv1FRf21uwrn9tjh9e5mfYA0JtmCcFhNdsJmZpC8uXwC/ZaR9qen8fwRynuKLTHTYcFTAY3LW"
    "+BnxGnhCdapZKUmlvNQd+tPU7dHSDg0GAtpowFAnK92H3/WzC73qudHXiE6PGIDKK54qrgBRT9gAVKi8+V2IVnz5U5TI5aiKBci0"
    "pxc8J7mZCXySGDHrtRzRPY5p2GDPwo90kQMvoviQqxwDjQFbbcQYTdQGzGiPXr1uPPnj81d7SnYb3kHd4VvlL/trQahGJzvs10Gm"
    "uvmFDfnl/JzXXTejnmxfd2eFtxTih6fqPIlc6LrLfx+qMbQTrt+nb37QdMaDoKt93IxuBnLt4BBzPPqdll0SLq2/KB/bsvyGa//v"
    "T5ld0AwXeD5aUCrzxcj3W/SkGqDVlDwcAKJAjOq346PF6Jv+Ykjg4iPvRska5v7SCdxtM5Tvn3zX09FSImLqM0H/nBxxV+6Z58sZ"
    "Ne9e/PFrUfq7Kn6Y7aZ3eaGenhDRqUY2YAgPoVRMnJp/dJN60k2t1q0T/cpOmDvGMj6JJrktRatm+aQ8y804QTx1mk7aWU2vz9Je"
    "U8b4M279zPe6p7+PiRkzU4afLsXmWTqhzagfOELcFfKTJ6C86IO7jFlTOO9UogkeAiBUCfxlq/zQJ24xr6pDSwo/ro5ClYNobKdZ"
    "Mmzil2QcZPEYJIMgJzzkvS48dKcZAxe3DHILCqA3YGj5nppn6raToDP7LQbmklMN1x/EHCDHuDsxoODy1rPL/guwFQtGUGE0s6Zx"
    "8gdjQCpW8z7hVvQB+YNcLGd00Y8HzJxOWd/F6yElDn0SnQ0duH3O82hxx5LGoUukCFuqS7NAYZcylkjpyDW6R/2ljyV+87SBcCkC"
    "SF2MHG6ybzMglZmhribf5KvyiEl34/WflHr/NLVR74XhDlZyq2teF659q8uzkfTvy8oqRhN24CtNyLN/EOmd8CqneLpKtE5c5g12"
    "8m3VTmeWUYy4PwN80B1djxT7QBhjoktXkmUpq2+6qoAjQQ/fsCNHoqVHbit694L52YSHinvV4bFH8xLSY2nziXTp57deNL9zLAJV"
    "PAkudfSxIPxsbGVC4+YZRIFquRPdMZKlESqv9uepQs/ImNTAp5lEvvMEWL8O2t1N0EfVe62t2XJfX6Xaeg8Gt0rHVf/JKh74/zHs"
    "7qoRVqqutBVmZd2FucYasd2JyPopcrtM5XKT2yy94spXQ6O11aW860sGzM+YniwVjHrWLSbw07CWytpehuNu8xmnt7jDGXKf4g1A"
    "0+9Xz2u1JJtEIWDTDCzQn1wRE4Omug2r46ljlvyHHA/kmL7QyUhZFpHDVcJjo0Rf19DT1E7ix1LURMOoVtHH3XeV42utunZiTYOj"
    "aLIH2uUJivuo18ZH1SSh3VpVkjpAZHVJqAz9gqibxGHGXg2hFatuWsUH/Cb6pqT+OlwE36U0tPdTLElWvhrmp0pRlDslWRsqcBUv"
    "x2TsMFCa9ObPeCSpj3uKjbmkHGgL92M+6gMQD9oA4sFxV4sFN4IqfIIvCHB7lNStFeVUXDM+xCeCdyEgstmGiYOodJ1Lc1n3gDss"
    "vKR/Jkr2ZmTg3QPoRIlIDI0MyvMW1fl6fFJKn2OzQV0MNwgH08cci0thhPok7VTjGnLHLCC8tdfuWT5zMCFwUaSrI46/5QbKS2d5"
    "FTNN8HpLPi9oiyVXkaGYS7VincnrXgUrQFth1Y0/Fh+08J3UDW+46F/JxlrUgI7IiN6T4Mfd2Ym6A/1xdrqiuYZz62hplgFr1Amm"
    "ZbnUiOdFRkNidbfub5Ygg3yX7Ig/4kkyS1n2pWUywBtfyIRq/ubLwhix5HsdtpDtcJpGSlV7ZSm2mrGy9q5gKATlp6P1rxINwUEL"
    "JhGp9RqeQ0lnVntoUXGpp9+SK/oET7dtRnb0wm4q+m2Cku/BPDieDJUjn1ycE18DcV4leXJ3umkwkhsjzpL3knMhisgI/dcGwxRI"
    "G5mjBPzC2c02LVLaIzJtxb/vfxb/fvB5/PuzL+Lfn/v2LHGpJlPSybsVC1Q2MSZDoclyFsasfTHC6xgeEerdv/27JkCLM/kRz0RY"
    "F9TrMSDigAeX5peLMNhOfdbHoxmJguc9fJu2BjhPWAUHo0NsDOrC7zxcHyVr0QuPvZ80c5kvjcIwGj7ymG72+9TwZHYxPDTW2BIw"
    "3GkDRap7pg0k3dqbzbieCn3SLfetUp9UJo5m5l5dJkZjzS0XPLuxBZ0BNpOhLmMsFVkG+6ascZknYaEzzWjrt2CMf/xpV/fSvt1K"
    "jip82jz41DGWVCa9DZgtvMQHMMuwBBMnOT8zNxVf/PvcXBQ2eodKEf1C5UdU+6x7iZ8gZRv4tUQu5oeUbra6NeaPLntogkhFj+u+"
    "sx3jnU2lqN8p5nNXdn0wPeNnl/cOwNoRS03oSzet5sbG+Sk8e/g9seh0e3wzYr8EWqv5dWgh85ExWAlu8lSq7KCv3lS+xev9u2ZN"
    "C0e+BdnPYJeIZgxYy405SxujyduaX7ebESlUFw6+qwq5StpuDk1aK+lBFBKmO0P048uajtLCZzJCKVaFegqQSnj35bekUXVOA9bq"
    "QaTJPzZeBht/+6//a8nHYCu6qxt1zAZlKIecTaEx6rei8XN0yOGoTV9gmAv6grPIcQkyUPGKF8GCzM5J5BrmbvevZwTbSRBYkbEg"
    "wZuE88BsBsERZ7zPfWOgjn637/PGsjjrIVbJz02U9fTWO9CccpZbkM8uY8K6fIP4aEJYm2XCCm8MNpU1JdU9Fz90RXhDbKnbRhEl"
    "Di7TXP5iQjObCc1k54+A/eu+h1TNHkH4iea3x9Xu1ItRwbYxuLz7pMSg56RnkohLEnokjkgIQx2Dnoho9n/kHk1FKEfYeACbZVEq"
    "INVAil0ZWGWOR7KUyOAmUQHXS/buPl7giAnw46smuyYQ77Tw+c5IUFdIdCnJ9g2YbagV+ZTJX0YC7ohy7LJvA2OaBICXObDSuetQ"
    "pV7hG+TF4POqcX4O2XBIDWnZ3qf98zekPqLJHRNUyvj8hAKo+0iVNpVM8Z3GW3fRsLO7F/nk1zmYMvqv/qaqCE7uz/W3a4Ue+j9p"
    "I0bL907LvqVCby2l4qfFCM+hJuefTt3m9UP81EkDGr7CAEVLIB3YJxfpAyIEXjDF7vNTAT0hGThJ1d4V6MOdjEroju0PRzrG/ROd"
    "sXZPNURyceW/M5tnff3zo462d5gCI3z6SQjJNPyjLh1phdsoJ6tolOfvk0Z1xykD0YgUM9V9x8icsOL2jKodjY6qgDN10nsGg/7h"
    "+2+p9OXsbPT66Gfa7fQ7vDWtllY32Th2sRvx5uT22rWjxApmh8g3L9IjlWKG2BTpt4flpxjZJZZR2cMfFTJybRKzJaV0Q3VYtM0C"
    "jCw3I2mRHExkRRWK9Am2AG5QwqWejADGDnqVPE2wBfjb2gz+kadM/FqKNNA/r9JKcGUoGujuuMfUrvvz/OQx00Y2anABrBrcIfH3"
    "W9wj/8Pb8PKtXBeIGhkQzUR20Sk5/gKhrNlRd9KejPMx/9NVF1OClCVF3fEYIaAhhLgu1sSYRVQuW3R/LoC5U9KAG9kYtKys6/hZ"
    "qAOCfzHHz8F/tH42fEh86dAZH0MF3vpmb++Nu+mJqbsoxEkhcrVohGkj9hoxPy+nADU/5QiPAprgVvOfN3ZHbzFvYACQID3M9FbJ"
    "xXXRJQjjIxuSUjFfKFaaMrvr8SleDGgF/N7xE9oEZTBRMXTZccTTXXLjw+7x8XVuXij7gLs3I6Tkqz4lisV/5/goURLiSRd9ZsX7"
    "ZFihi3AoroH0Pfu1p7Qk50hm8Hx4oolCkfqTsVDlOp7yo6F8p3UM1T0MVJQd6aFnEe4V25I5qmgMx0OKnmpHLsZCl0DFBgwSGqgY"
    "zx+JUYuRhoK9RFhRGRiM3ymkt5n+4Ww6stMfwKoqaQeq+FxiHRG8tk0D1JX6sDMTfMaGMejEeKkemx8lQBKzPTi7aHx5UV9sv8rI"
    "cKyOzBmMatt5lzKJ9aWjeXhXnhQ5rDtrtekTv6XNYGvuYEeEF2VqwZbYT5J5m51J4qE1Ttev2SuTb0u3oQR2hY+fJY3xpHPU1oTz"
    "PKPxqNcN/ywdj77BHe93knmSn0YMEZ8ipS/+8QOqZACoVDq//iOZSda3ngWQn/7654TTdkk86SurvG9L7VgOxIc1QaGY6CAv81XL"
    "d0EABinRRNNv24p3GlIpVmnRqpG5j1z1x8vmSvpO9HDlgD3sOvc7VRupbxF9DZnBPEI7vk4b8L4o5b+j1G2kFr1ubXak95AhNhqt"
    "wLrQr+VmO73ybs0p4btJdqR3lXIg6w0ux8PRjC46Nd61K6RBJESUK/xTwZL/pnv/8886gKseS/7xJBG1i6XdEDaJiCLp+WcNApIi"
    "wI7v3nxG6zmCoQFXD2z71AgCZuRr31HOMYrPJfGZRMXn1yQYw7uXrITHEN455cOF2Kyotlxj5IBLcpzk79zsPqCPHI1IEKS8iIhj"
    "L8iFjgbZl4ib3Wd0Ibq7rS2fvDodCfqwT8vFWXjRNfK564hKX3gYiR/WCZgtNGfL9Iwa1atb6kKUpe921Rb6LfXju93AnQok7pDH"
    "qkOl3eZehqeRMRRrtnsxlwjgIISw7ON8su609FN0kuSv7rgAwleo+Ckv+73z+WckZ9HyDKCHvxxsdT+7/3xz63nzUwYkqmCjw5vv"
    "NVSasEFH/XOfgsPGX2unnKdDapFC/1Q25y5ZoXw2xdL9MI9ELdmvO7JvqyVw/0aa4Dfy53Yi5xtx6i3niwZkVI0cfsJ5zTe3syKk"
    "NnxeJHLaUfwb8paSaS3/QyrakVaSbfL7B6Zd7MZyjwLNl1B9Yq0L00VagcVN3PhkxpJ40mskXNqz8iQefAfFWGjsZLaUTulACHHv"
    "aDKyj47n9uP06wnXIMonYItY/rDqtWoIaGveWvypaFkcNIE35/snb/nB25hUlwT1rFib0f+wzma7RvWRTniyHtEcmdmWNSDS/hJe"
    "fOSDkaPtrM9S4n7/4abVBqhqrBWk+oppvZXWxe3xu3e3y14AYT+1VT/j++7HFHXxYhmpRW57LvL73e0wv4qXDrNCiII8r9W/CMG8"
    "7IJ7K+uI4v3Gh7OK5zQlsmf5Xe3aDC6W2aX52MqtHEmp7hV5KpKrT4mDDdeLW0t33njaGWnhhrPXwgx2P3nL//1xPFyeOq42PyOa"
    "tWENPRQpcZkU370rLNVo6vU/WTWP1e/wvizrevQJUDeXsR+CvDm6WY7M3nsfrRAu8C7du4+tzmcNbY9T86yv2sHseD79JPjhlBjw"
    "j60HSgQsJ/qXdUKGAV2tDxq5Bzv+nc/9kxNsnMmYmBuukmiLnuKFoLIq5zP8bHPrGNj/QoRyLBLMydIi+58nU1jBa6G9tgsdiCej"
    "yTEfGY5zadltZdGb5uOlKfls62GYDSPjuggh7IH+cgnzOvrDZ6cO+FqEIJoy0rMdzYY3mDYH4SOV4zys68tXfGjNtmRQRyty0W+I"
    "EXeMyMXvJ30YK5uGES+Y7UT6Boai6zRUK7GmaJsekKz6YX3BNt4NWo3jX9wq7fA6Mfhn8nTzs7a/8k+YTY1z1pbLQ7tB2rKCuskm"
    "yotp4XZcM6tiMp1KWnu4+UCnOGbnVIVoJR8OPoI1EIinEuJEywBrLQSgWHiV9aoT6cP5L6/dCq6GG49uCfKLBFLYSGDOXd/p3uSM"
    "3mqf3CIuqtMgse0LKIobTEFGkohUxEialhsIi9UcotstxCDZy8Tf274L/NJwPKKRPopYg0j7QSPQUiW+h58yn5nly/S0Ml8WWnWM"
    "f6X2gD3aIhOOv/+EscQREt0FOQbACrMpxpjG7+XxnO7G+6ZI6Ca8N2iiKWeH7VFZaVO9widOcEuW+Or0xjIEzKsr107Sgvvxtsz0"
    "W+YcU22NZCIaisDRafjv1PdQ6GnUw0Bbq3iWS6csNLyqXwfaHY4aCnulf1reKkCQ+gJyY9FzvmoCHB4zjdpwJcsYkqmc9qmfrJYJ"
    "viJ0N51BoRHM8BzNoThp1IpAEuBeWsThXOUEnQlOuo6thrk2JbYb4Udygtg/qtB7Ve7giNnjd+dF+QCaueOZC4tRqaFpk8yg8RvI"
    "ybvkTcFqJScR+tQtb2Avods7o+aZjkbDgveD7eUPlVaU88KJrKr5DTWiEMK8EWV21mH2KmwM2lBlt5OC+6bos3nDSNWlSTPsH50X"
    "jtXpx6yOu6VpKft6k0b36DZ3stXPXl68lRO+kldShiLz+vXF8TGNhA9BpBg/Yo8pBgYfkRBE/ifNbWMjU00kM17wOdEcppKkDEFa"
    "uvs12Fgh8o4Al09E+BImNLiDFPEnyzMsUbwUTpENv8Fw3CQWR0qK5xfn81bJdhM2cnFEObaiRDsx+mHKIfIUj9phat9B9IBHTo/3"
    "bwDRW0H7QJAiyidwe3W0b42tGtv7wgv4GrViP2IP7tcqsbHXZeNSWRb61bVBXPeAPL2zss47Z+5SRjRvulMoAOm7lkfQzLCqggh9"
    "kMZdiDpH4MRS5l1AZUg4Uoxw5Vtwm0Nmx2yBdHtxl0p8NzGQ0ktOTavjszx9a829gH5UC+xH7koujjpZTY0YXY7YaH8kEfbKe98J"
    "agsX4uSfnrO3n/5p78c7BqI70v8ZEuKi0Oh7R0w0RkPr0HvkvkYX7KVLTw0WiriaI9FTAh2K3HrvM6N35EIMw8tOqeJndjMI4WED"
    "wTlVhbMcwKUsFDXUDOSsRjYNjpKaGb1Dg30gW2PROY4bXzVKE0WP795tUyt3d8zL/fFBspkQeypk+geyz3zxZEE5pFvT9m2/8ysa"
    "grtxK/oY95vhcIvKjviTkVV7CyklgkvAg0Le6UMemtqQOtuIkRSdbD1c8O0jSSWDPE2ZBzw4zEjEOZauAdow4rWEfNVpiAk9YDlX"
    "ngVBp0hVZ+6mEb/IzS65VhScLfqGpr7vLEh0k4yGkPbo5mH4UbIl/aImMi9jFRVaz3LsDOE8dyr8tiLVrz9ScgY/5HjxoboMZyq5"
    "jWJaKBGePlTRxkrxd4UMPmps4hiKN73Xez+BUz2Mq5tt1VgLA28MxXqN3ycpDyFlmMDmilRatMk4tJT+DTSABBmayiUPzJxowi7q"
    "Q0BDHeoYnVSyUTKTwSIb/VYdYXKCjuKDw6OFvtSRjjH23mZ38yHrT+FALv0ZY2PieTt8KeBM8Vzqc4QiUNdofroPo4yJXiieQd+2"
    "UAMpMYgLSTRIyV4p4wb53hI51/yrRBgQy6pTmq6QE1Opp+aL1uihsaekBfJu/BFZ3AmmcTcBycTL/JJFl8jIJX8R7Pb3LAk5zy7F"
    "qLc7SPqz2f1DO1Ore78q5yLPj2xZMhgX5+TyfkqO3YjSB8ND0EDM/tGg0/zp7oMPsh/c/GI7V+Er0IJ29bj82lKJPnCfHG895+2I"
    "Wi0NaZkLqiP3ve3+KHMzxrbBRzkY/ko0VIyBy7ItkJZTH/IRfeKeh0dRdEy6VS5TS4F3LA5qj/Wta6QAG8SdSkyUiQeszoBJa5D2"
    "z5AaP+hHpCQDrakkUul0VB4D2WIMBV4sx0B+IBjRswm+Pcad7wn9Nq4BuLLDF0+uadXCnRA7V3HdqTJ9MftlxFfYwMcJlzRsZRKY"
    "WCujAdQGgsqMXdN2/gwkOQ5Qj5rRo02r/sCvuiPdY3hMzJfoJk+HkCdDuzP3h127Mq2zh1oReHGEZZL6i8X4Et9BXIG87WnkyWb3"
    "8+DUIVr5ARWHI4idd9posrD7NAFMqQ787F6dcl5cX84NXOxiZovRSwqYRczsI1at+QuNKhWn42PD2ePgn7iFkXr2oJlG5VBog+GD"
    "J/KZL/VhS2jrCWFYtsl3pdUKpfCbva6ZRH0eJZuxa+ZnieNfMEljSNIw5CuUulPvposYZYINV/BbJmxkbPgz6jntyj9d9AmQ4YZE"
    "lsp33iOzI5rcgiMtHjfeCowbV3khL3rUytXo6GxMWbPYN4mfP51dTJdWjctlDWSumV/2auDJ3NFpKhEGV6RtbdbWD8x9IWoSK/F7"
    "UbHei1bUN+d3Q+xewTtQWow2hVUnt6s95955RzE2mvXPwdyqoqyD369mS2eZN/ckP+5BVSrKQocAIfncESwE32RWJhpbn0cxSx2b"
    "3kQG8Dvajbbtj6r41GWIYqnoHa8tp5YqKVXQm9FC1T8SwTc9ASqDQqo9RW0UaaXutKkqOE5LIcT465uXQyAROAAJsF6KOqAfphl5"
    "WcIdYA3jqeZ+k2ORYDYvZ7x7uQD5I2H3DelGPz8kl8/DgrM3FCK3E2cWuVIuaUT/1KK+L0kiaPKsQc7BKfiBBCAHUsug1rOLydD4"
    "qXkMOnViYwGJxs8CEYd1EYX2K0tdjKGaW+g0j2jIAZL87d1n3Ms36mvnE0kg1KS2c32BtoXvClhRZ8YxuHd6g5sh82S4UctWE1c9"
    "Ej+LMS414CgJtJCOq9vk1ZWOO3Oau6T1tyYV99hNFqYJQAz4Asn/o/MjVYEnwG66e0tgDPr89VlrGLtXDMN6h417fEwooydNn7M8"
    "JC+XN8yEx86Byuzoif6n18IowW5fc0269fUpry7HxXgp9F1dOmWoxIwmo/knGUh141enuqyBUCA1SPiWMjjxRuw1TodwrRyK02aJ"
    "PvAEBueGcCLcfeIGTxG04yHHCU+KP8ILQFPPY6bfdrErhmxEwpEzDMzbsK0lH304iO2Gdxm0K25q0Mf0F/qF+wjnQStE28Fs5Les"
    "AmAPyEGUf1F+J+Nh7zQRgDSTVVJim8a7WzPet8Zx0xF6RriUOEVCZplPbqRvGdQY8zIh3kJZOV0MtWRJ8R1DilnnMCyDxLiVo3Y7"
    "cnuAJN5xU6kFpVFx0XMR1OFKqM12gjbbUTOg1uRdX1PJ1GEZjq8nfzP4VlzEYJKduRQQp5eeSr5+NaqE2vRCjNwZo+8XmmvccFfl"
    "C6+0A6k1NOtvz6rv2WlvSkqL7JyTCcSgrvHH/BSUzSMgNEdj8HL5FFUeFH3G3gdw3QP7Lpz2dAYvFQqumqmG7D02oR9VKGjO7lrx"
    "jbWzJuugJzVlIyKGQRgKOhTR0YvTyOFsfGz0tbecobO6W37obKceti3RyiKycUSew9NslzzZvxst+63Jpe3epSB8hP0UUdb9wNJM"
    "LrsJ4wCde3AzZGHB/KTb/v/8n1FRnyr2RY9BFCaXkTLrkvl1MPfUCjPtJL+SEk5eCIdCfwg2wIHzfVoFp/DO8Nd7pxfnR4Iixvy1"
    "2abO6SO5XZ8JMpN10mq1ElbAJfWshG+ynIbhMGJ+w+SrajidkTHFXdGKE5lsOV2UxMfb4D486vYnLtMyfhHy1MlJXxQL6tPCjyGA"
    "icqn2UcuKQ9yKQH37zR2hSRL6O5pzqZQB/WYi/iKijyi8zTCISzkjiAnF1aC4j2xKIR3RaEqgCiCEh0AAUhSxwZ7UQ+zD4MUBHvT"
    "0PjHdprx66lbssQbldfLQV3V5Xvi3PQF8keey1mjPyrSPc2uY2mDXVyQxDpzwKiVpqqn/a7ax51vzVmcHlsPepc7Qkr0CcXpFLBR"
    "esIm5PUYXO6wwcV6yt6yo2sAjFBiS6N3Nm9MxL4wI0Ep7fR/qXTjN4zbSEGAKY1DkAPPiQln2AYaSo+z25u4uCUfXZ9sMAP2sMWO"
    "SwlmGEvqXZ5s/id37feLDZEp7tyZSzA+hEQwdu1YgdGQNmSd7OiXHK9HChHaFq/c4eKP4pOkVyZsnq9HtAlGUpSH2OXQ36d0sQ39"
    "d1b30M2DQQ3wbEN8C16Rhu21/+ufLsbL19O2n0d/X/FNZZ4KS+EuYb8F1EFwMXQhVzGLf48/gkwFN7MLcpg4XjYjKUncXADhU7T8"
    "0ufORUB/9IF6suk4StVuGtflwIUZxticEad9CtTZIVqeU5KhMXf/bhbXUq5F3pwgmXQNnCzG0FUukSczQrPsoAGnmhIO0/4aBq3V"
    "7PyPC4BkCozOu/QCcNqGQMHtrbCK1pdBL9+lIJuBNwxTnV5N4XQnVHG7Suhjw0XYJIaKK+sW7ZZx5Hw5nJx4dsAh5hiDF71WyET8"
    "VYK6FNTFNguZ1NNdZvWYKrjoZdEgyGvMfYYp1j20h3X1tN/uWeWQeOErt23DlqrYou9iYYSLqryujyzKaNRJRh2Mu6h8RiEE1W+T"
    "jgIp4lUC1JfulxxyosNA3AkqLvwk/qF6SgIWrYkEVKbOzm00+gQJkVXfC74IZTdgtXDxCRgPj0ZV7GQx/UzgMIk7S158KSG59OLB"
    "Q/WlQKsRkqGtolBWEVwhvRcMVoKrEn1FgTQPXUJYGMMbWnOHclwr1FxXUDpB4ekN08jnpHBciEsnNKunovfA2JvdCHGRe1PeVMOY"
    "Q1hyPvvAf4gD4XPhjIhTGF+GCwtlY2g0PIE5DS+W/aOXQO+3zib8ooh4D4qpgXzmQPrb27lCnkHp8H7KF+ovxv2NSZ8ML2iPdWui"
    "mfAJZo7GJ0nvK/Fx/dpk8HHTcrAjqmz6qFwC39FuPYrQGYcEguZgFBVhMnpPYGv9UCAGz6xlfnRkhiFgdoAfZ/gB3rfiGMMvWiiY"
    "qgKE3Dg1EbkDUjDRknPKC/npJRyTaCACQFbCMoWtszab5Bi1RCfqrpGIilEfiH0XOmyoWPbc4y5aRXJscvOs8M93dlnz9CPgvTC9"
    "ApIo4iN5I5Cn+zfxK5Uh5d2RoH5vyV8/xiGKjJ5Cj34kg9ofNi3tKc8nqT2JO6fp5EqG8srvWhWroLT0+EL1/DoYL2mUQ4QuTk5j"
    "UM2CO/aIRgczF+yGoJMAE6b9d+XsVsekXKF4jh9puJ+TkarFFeGkAWMhfsR7U8Ae8ecewc3ARv1UEXFp5gngnCiUhjRNipC6aHkl"
    "aJQB9zFp7Aml7PkeSuOoV1Tt90TdyWj5eVvhLKvt3NUtOugsdtrhyWFnDPqHLg8SkAbs62Ymb+G6MRiRY+0UE6HZVnxMhJmwMFtk"
    "/mt9454v/PMFW/8+p7++jDj4K1oT3lScQ0B3F/k76JYbbEd21FtNPzfhp98bKAk3p2MnWL7etouDj6mjfFkJRdtu/Mso6+gcsZTt"
    "6NRvp0qiiDdzNMHa9PQQbyuI7C+7xJW2wFCbYxN0WOx+YrS0LuylWnMbdKJWvbyrVsRKXacpKxRrZToKKfx1n1MqrNFsHl1eOYlC"
    "J8TyhdsfmXP18qAj7dFCVqucNYERbrSEqidIrFb1CJBk7oLXnUgwZlRGIH6hk+Oilmflz7U1E84xsUlF61fAFWHT7jJljPzf32X2"
    "oBUfVFRLDR5OQnO57INUkWLXxVtYldCez3ftQ1emf95+9c5Ki3d2kEr47+p3auXmy+z/mgydYZFytpKXVQxR8qmINYqqd9KiGXbJ"
    "0ICcmihpb7MuAuY2PgWfxFHJwc9FTBzDRuwpwGyJW+zohUjuuRufB9treLqlPkyi0yzUBwcwrbGR1S+P9qSSrUBomITCaE12XCYH"
    "H0QgTutMX/apg9RY35oVOZ2Y2QsmEXvizHaL1QVwF16S50ARzDV9WthLJx21xf6YfdclND5AaLP2rq277BURXNbb3o6ILEdz6nSL"
    "9FDL/goZfdtNTxBd4SRZyqJxCzHeZWTLmHNi8oYG98lfGQCF1FPwZ6Ef7cbv7M+Drjk6nibm/BzYzhMlbxlwRgh6ZVNFOCPPoAvm"
    "AfiW/IdPh9O8BptCVpy2mm0GbKd5LP96UG15+hUCfEkPQEU3U4vNGqYaM4DSsa60c5cXKauCYdTiWNPwyPn8Csw54tq/FsjZ1MYz"
    "6U/hfVCUn7C3GbwbZuT8Sx3vzijt/HhaYoQC5VIByGpVLcuAnfTbMAwp1xfO/AptR0CALIu4297ekINoS3YcSWkcwQY4E9dDqAQQ"
    "8j9QjAq4ewwYXr0NT3S44C67IwO6N5qUNSmNYkMUGLJudwE7xh5bWK3JyOCJW4U9F3CCtBSJPpNB08/lFaqr02XVRLleEcKKYVdn"
    "563XL158+/LV86ao0PT4xvNJU/QcM5L5kKpXoiGgdPLpQYACSZeg2Uyr1nly0ATXzlbX6YXSwevKvArogpj6SHnUTO9wx5hkQfrt"
    "kWYfO74xJbW0eYXJ3vJA+UUzcvFdzi44hEhlK05EL4B4AXgtPGw1W5xCB8qcwQzguAQNIu+DH76H8adOKIx/Sz5DfdgjFaoB5lVA"
    "O6eRlxnhrH51hWiATNUUFZ8cgYkHAdFQjzKvKuVchi4Jsc0DiGrOT1BS3quuIkUW7N0aGJ6DsrzrYOJYU++I8UkK7FrL13vGhr2h"
    "jB/oWw6Ri5w5bCyg96dlVJPREnuv8Dxii/0PgZcxo9+Lxvd7u2/an9RQtnnEVsK7ITwwLlS4ONWzNgazZTcRpo5U8zFIJDk+KI7H"
    "neAqgVuY3s1r6aZtk97uIWuAtptv1fuOspdGz/l6oOBdruLi1nSrkW8oB0nAPRTnVemr+2/LUJl5IC/JYa7L1bbGsfe5OVZSU3E2"
    "oYeR+0sPnI6HgPRlmjH9XSdhh3UNqiOZke9kuWqSV0e9g3ag0qUkOrUtR/6RrmWOKzVhknrHU1Fyjqj4LPtNWL8k4yLBerCcJWGO"
    "vLeMBUSYlLQvWlVuSdaE9TZOMV8p45YV3rKUlwqZ1pITMY8s8BWKnfLEgWQltd6QcHH7Wiqh3LJWzXiFcWGOKR3W+OQ5LvpyYjwc"
    "9Iqydf6VTG8cnejFV7tv5rsPvMqdnnAYUSeOY9mxzPfdxkpst6EHdpN60Novf0kEV3Ovv4Yf9Ue929kwsPwF4Fw3YNnD58MHaWLe"
    "7P1LD/n/Tvg6nffZg59z0RH1OAUk9b/MyCB5r/ECgi0TVuEL6ECNCMu4F27qclNEXi8KseSbm5/auEsN/u2//o+NX9A2/d6i5Ehf"
    "aptFiWvYbxygqTfkRdYg6J97jWdAGo4ZiIQ59lF8wy4N/JApjLizhZ/Bny3ynr8j0hPFdx0OBCbQTp6M8oLcTInz0feMUMyjfPPy"
    "lZ8/o1Rp1jFcTqGR5nsDcwp365BCTUtqEjW2JBqxwfWRJu0rfaeZ1+RFtppfvZbcLFLT3rPLFOFZ0dUquLA81vJr8F4GEUx5lz+/"
    "eSX27j7F49OJ5t3imL1u6GspUd8jQRaWtsB1/vnbp7QvXn+92whqKRcm8FXfG2Fn0xmJU4vRccgmiCYkmWBDnF93modHJDqfNaE7"
    "o2R3M7iSIH9gWoMms/8oDnbh7frDXKNgsPtw6UHtQPf3Q1E3ePNbCDB02jZE0oynip3E7gKO6Wu7yWjbyCzv8VvcKgt94tUjZpHI"
    "g1ivper2DLtrqum9tG43nPJrYyv5vN5Ut20nNNNKPcQlhIUgneBoBosaG2h1rr2XES2bLoTy3GJaLdpeBXO96aPfbjaDKTe5Kssd"
    "Z5rLmo68B7bi8CX+1wyQV/LJBgnrNPDfDSxDk/UxvmMlNBF2sQUrzARq71+YMksAVF8mJe4BejqKRVL/Af+adEpq6/7nbZmJzKu/"
    "ePsj0ITmdASJriSAQuvNXAqOlMwb+qaZ9nLpG4fX3D+Vm/ZKI0CQMqn2hze1xf5CxW6880uYb9MPNoz2ye1teA0YmM85nDZ5GH7e"
    "sFUX0AheC4xYaaed3NgK2Yfzs+egeCIzza0d/5dZx//YquZTry9Tt7llnfexQ0eR7tbEeBBfwFJR2kmHh0Ncw9VsoU5TuEuwl1nV"
    "Ds/AWn/B2wV8lDW1JJeII7qbI6zpvb+2Xr5688Pev+4+//b5071/3Xv+z3tPvn/+pP2P94j/pPnzE7rsn7wKKdYlC3yfd1pgzpjr"
    "0O/gzxGDD/+JspPKLyjowi9yoKcfNtM72qN3dLYP//T8L7v7I058GVtuaBpx9p2phtkxRGTDN4GWmmRU8GQbzJE5HqqrRoxno+M+"
    "Ob4mUUvUf1b/ms8lj8RJgh5SfxFb3Ep6CMV0UJGUHTKi0d376/7WxpcHYYKRTtaE/9BLYVaEi2yIC1oBGj9bBBRCF+pCZ4Y69kY5"
    "zmoRc3qBzb9/l78Hh4zYhV7A1Erz1PBtt+5mJU1qFick+07cy9orp0Z2THnHTkWXIj1mjQM452esdQDGbHh+wA94Kc1WNAWeYJt8"
    "j7syypFNwy1/4Id52vz+Ws1/C9dvY6ibagpRfKVqeh3B5LKBXJYioWrSaVaRnFq6WHEhl2ilQVNhQIUw5OcQ29KJasgdnh3pLant"
    "baZAIO4qiO7zYlDij05mxLa6bCmcMtb7w7O5+ZNVtnDjaOOdGehR5LAeLF8r5sRaidYdcS6HatahXYORslZ1DnpnuQjqtg0KkRfb"
    "ukCCuKghePoqWFjbm9uVDmU8klKPopwTdOy1VOefFLEE1i+22cx6EQROhmm7RoJAYHaXNlLsiESlVvDo7eh6vHzhS7SrXlTDKXpI"
    "aY4KEbhlzuojFXVKpkMfocr/ZZehYk/uZePo7P7QrqIoj8uVpekigl9EXZYpw5N6Z5eo3JoiSjk2tDSdt5+zEDZaPay6yiu5stDH"
    "fOSt2Wk6HYmevHrvkKrhOY3SLjHrJF6Y3z7VtEOpDsZhjt3ygzABOszjqFYmpV4ha9WPnmGELASMY+EW+E9QZWIfT0eTYUfLnCBo"
    "cKMYTYfiOMP6HQHtI2QjgM02XgLWhmAMmES+vRiPlvKpFnnON5jsDNVxV0RQNPPjeOPFuF3KkAVKUFh4dQ+M4iBoWcPSV+WByyNF"
    "NEWi4nzoEKu5xLZAjF4P7ktg9fgP8Hn8B3PR/NfRRXHTczB1wzElh/e/OOGYaxYcXhTKJM7c6INj8Lgj/nbvUXwudYC6sbFF2I+B"
    "qQgv/PMf5niIbtqnzxhW3j9HM7w5mnebeIzBaPHmTunJhn3CPWgeJo+SqCrBgSB8ZMoOGNKsuDBk+FFMdolNpH2B+/jlcnRObnU+"
    "QvXSC6O0zakFAAvlIQ/xllMjxx/flY9fhk9HnyzcJ1Ekm+pFmNvd+QhxnAIWi34rusX5IXSgBb+luXjoyZqr8+d++SxnmoymzL2M"
    "4pB9UtZMbZ+R9aGASiWBZ1Sc8NJgqYlBUCBiQGoBg0h/YkO4v1mZrH/zrm6X23R8qGkSxYUNuaNCQX86iu8A7yuWoBbYlgl0O47C"
    "ExuBhl5X2QmclYAaaGZmoDhpYRnExOJShUz8crDBA+FqyWItlYVGlDVewopZfly2t9BXOFqDrSul3jxbOBCImCcCTdOLBzSXQqU5"
    "/SwoFOjGturUCklGe04skwjsJzNHopmNd+h1UQYDWeM4vbeuWBl4Ac9BxJwoyjTMowbGJnlX1r+2FUwsmg+0lo8COXWa5ABS98Nx"
    "q/nm9e6eWHp0N0Bz0+cJJDo5xPw5Wqz72FFkt5cdYXb72dNnv6nrM/1ocCNTIDdNv9pMPrqrTA4RlRu8xcRsrewRwCZp+4aaTUnu"
    "3oly1qb5VXLd0gaifCY+JW3FEK3Dl1lBs152L/Byts3Wtc5AOtqoU4yVGQhPu+G3X5wuw7XYiZDbwAqkyTuxW5DrQk5KU6AdYVYD"
    "oFSc0ySlpkSrZ5FrpHcNNsO1bnizKndvo/q4tGhzG1s2jUfHIlrMyCuctJP3N0Gc75sMpDq3eM1+LHrW8HsH11zopRyrd1GYV+RY"
    "HK9LmVIDRERYuRC+6jRMBl3BEe18NIU47ho3daijKEq92dZQGEqXPS1o3s6NcFQH2OAuiEYXHGIeqUHcEDJO8Fxju2rFie/DNyIK"
    "i8zgI7CVAE5kllPAPzUXBXEGyFEDwkCnh1hNuaCYyFAfFYHGTV0ypxHlDJv+V0eclOrxHbsTrtgdQ4wYf9UsZDmTJ3/W+aCnA+tf"
    "imHCW0p7dEmcETt8sRBjGJspmGE+5/6td0NUnOYMjVZiFNFpSQ79rlbsqprM282cr2IyjuKnD+iuupWUn+J8cNTP0xGBkwTK0Kji"
    "Y9w+RCI5QbRzPXCkPLctxSWidO3DR4c+SoVEElK9h+J7OqnLk6/ZVLxqh6kZfj2rfNkon1tuyhbuWUNFXGRPjHa0DcPNLuejxBt7"
    "v5PmpnoENbeaMbVJp7bsSyM90RMYLRsb7daoeyetXO+OAy+EDTCSAIhjfjaqL8nUE190v/kkJIC3Ly/Djl2U0qb7cdGfrxhCWDBy"
    "WVnaPsRv0NHsdsaO+2j7XO8hqcCuLN+vWgS7KSW50vRyfBzfJE9e3LKN0+Vyfjg4GVt1+mRcLM18s0XCngp+EKAH4nIkx0rysgec"
    "v+xhp/H5QRL5MbXZGYnKEHs5BUz9EcK+WXoPGBOIMmDi8192X7+iGxLTNz6+aaGPCdbDHWWbChu/FaiXx2holGwtVh+JhpP+kg/J"
    "OE7qwl3/9CtV0sBTcMdBDDScOUU8OuZd+lO8OYItJTh7zLv8wPl7QC6Sly1g8AMGoglDW1Oe3IUKmqQzOJs6N5ummpea0cfgG2Ix"
    "T/U71F7yVXKwQUKPR7Y6nHL0ITBRuf3aYup8IjPwyHiiq+NnM/ERsdT8Cf/VAkqPaHzgUVdKnCZkQQMncqJWqKmXh38QhexUSUX4"
    "fLsmU2m1uGCEBZFo4njuxsLbzD9YBsldhmrUoxXRExTBfoFOBV1JTLUIm0CjQcwOkpVtuc3SFHBd+cnZPK1XGx88/gQ7Us+mZIw4"
    "bzX5O7GblqZSAMDtWNA4C/mcYmc8/mn6Iykr2ZJ+Re8KylY1FBd8qD41rmrYTZNYhv1j2CX1BOwoZcHMcC97Oh+0FNptGuCuUGQ5"
    "UH+cMfc3a/COdp2DR+aqvcHO4Vh+YQ2o8d/itghbIOdPhBn/eXZDIh3Zw0iPHMyj/WEwMPcZluKMJA7/TMQPOhDj2PISsFOX1sHF"
    "4QlQs9A2fg35jLr5lJ1SvueEjJ3G95zL9oohKUhgs94vcH5pjYyvy6LLDPVG43sId9+TJ5Mt8RcuAT10KDBhHonFw+ItBWtdk2h4"
    "TWt1Q//eRKIhSqrl7rpxbwc1yT/I/yUNbQXLNiYmJ4jxD6ATSDoefLD1PfXo/oN22wf0bSnuQIfL3NSWaUc+t/gG+gIUe8q8+rgB"
    "7B+fupJHscGvMAGb3S/oWt0iuHuXpQE5P36B2kv1V+d03wM95Xg8RcyJ2h84hY9PDcAEQj/7uAGPWvz1e6s47QVsHVUA/CrKIgy/"
    "cKqiDQy0SGKH/d5BTpjEO2quRI810py6VszY6kOs4cXz8bCUsnZu5ZL+sE68rlzJZn5IwRaRjATfKZuitK/VFnvnvqY8wiMEd8aD"
    "ybpp8ADNVGxHOTLRFwT6ytunZJ4huRTzadXu1z41fCOZJDYdhhniYx3D3tQOFjNcNs7LMMPa7ejaafO+6X3XzMUcgoz+8Cb/JhQH"
    "/iEPDPGvJV2G+GBk+zm65OQW5psoliJFOSe1Gp2KuE7AnxGasYNqnQqfvl/EH131olCpqAOYxnh4OnzGSZsyDhPuSwxqOwZtzTvp"
    "0Dt39x793fZktAGPMtvPLH7VNjwq2a9F8WRI0Uwh5GaiuTsT8YQtYpAxaFZ+b5Sb3QcdQ6hAqajEdlBTxrvaREh7dJc7R3l7Cncs"
    "QI3Wac0y3d60fVAC8lE3/lF+21/Mza7P7Q2MkLhh2vAX5SOco0TeBwLBfBKu1EBtiPLihFyGSjaedVCqpnDJm2UVsVOfVgKDYKm8"
    "l94Z55/BxpDmL5Gsz77dOohFx7A6qHBQp2u+bLcZ++i0P423Xt2mM7+SzResnkHM/KgQ2OIHuO28/j6Kf5/1W6IGv6Hg1lt4vWeZ"
    "8VO0wShrwlzjNzPU29GnWG/xQR9i8nvYJ4yspoBBWyOycuCZD+QR3Fcp1Rxn3tFMf6ogSr6q1uXyV8dTQneu+GilwVtSKLKd2+dJ"
    "iC3nocTaPakYv2QJm1wsIkqgTmYmckrjirxjCAe3hv1DATu3W1ZvcUiHGBSgW9g6uaQ4dryi0Fz3w1Wf2qz9VL33ONP6zLF26uHE"
    "UVlhf5M36/kqS3cqEc6wjKLt0Nld1fuV+Q2yOQXi1VvRJ3gwnWJ3VLmlZQ0mjPpHFpqTPh2/LryfviZY9Nk0zSSfK9NK7SvAVvp6"
    "Mjtq7SeaxYzh5QDmGGj56BmC48eCW3Lv5wIKv3ftktNL0HaJN1gEXyyepa0ElksMC1CyJ4rqkju1IBTRzRRh6ddnvrsu4SpHofT4"
    "EA2fPS+HrNKl4raA7M8ni/PU3ksHjjpQEZbOXnVQqUsfWcfyZDh0P30Lx4hIMI5B0gXWv/S8wIZy3xCrVCqHiPak3B8BCp8UbKHk"
    "+eiQAeMx0UOBmOfge5k8eSAWH9rIbPApvdl9Q4EVu9Rg9MaoxdCBXSCpRzqfYGkq8M6WJUe6NwQHsagqT+8P5yhgKr2efkNx+IUZ"
    "oys+mx6e4lXb4pOYKmuYSip6ZT7/FE9KK8HlJNsXXY6h9BtK9BQVFmMCPRXzAf6IF5AckijgdlhewoG8UHCEpNYbYtXKVeZ9ycdd"
    "Lv/8ek6caLnGiJ/n6+yOT55M+ovzaLFk+GRhmPYnh3285q0iAOk9A0YuvSwKCh6yg4sH4V+z1vNUsnn5aaMQ/sO5lmENJutKW7Bd"
    "k5UTgaLQYCJXmmhrX3GCDG+xg6n6zdUam6CV+V7bbgFpKaPYdEUQF/P6YrkGVJ/sNIKPOJ1l1pz3/uE5v+VFYWssL8w0Gtzxd/1B"
    "ufp5f1CxlMMfCt7fSYXi9GIJIfrwAhm5K6ryyHPrp68q1863/oGLiO/cchlLny6tp3a+akVlnaqOM1bJHGr/MzmkePF6WrXMYmnO"
    "nG2udnxcWe/4uL7iq9lVBYGVBvTQi2X12NtVj5bTZwtycw4DdYFcj8PficHwKDJwqmHzSIxunYaSMDxx1IwtnjCdHoR+UwT1n8f9"
    "8nD1k4eXBMaAAS8Hcxkz/oiq59fJ1fcrFT0IcyfBDdQMMIc9zCz5XvCEvhiTEqRo2f1D+C+z4ShDsl2+ntqjS9WJP8vXBu5Ydm2l"
    "0u6wshqSUFbWzB5+rlh57oHGWXXw3bvKk4+mP/DQ8zdueertZ0sH3nW68sRTgRfzoryNHI7AY/N3r/Ewgv69Bf2H+oKcEjKn2/sr"
    "1G4fNJAnS6jviZL7kZAIq6XJ1VffhsTXIXUTiDzNnZFcDfNimyVLxPhc5CM1jf80TfcYfeAWE/fkYri7yFx6/YvheHZYLAb100bV"
    "89Mm9f3EmZ/x1FEDGabcd4B589xJ6ks9DC1xwGhFYk1lhjAr3UhG22vrYcVTHK+PyVblPThmc37HfQ9eGdcsU7S9J4U+hECirg5S"
    "z7k6lBwd/NSSVreonly8jaYXD+p3FYKB3mdX8UYZT54dVfWmIIsFaaQPh0c+l/Tj3Euy932+mTa7u6rVItMY6MVW3NS3s4th0kWz"
    "mSb0Fl0IwSwMPJa8xsA3HpSarewiV7P90weUeyXZ5rG8lexzepm/Mqgqod2QZqGC+5AGplykbc/HC9KeZM6HJrLUAlmYtyaqFeoG"
    "CSXOFHwHecRwthfCZVqMrwUjCOleWM7GiwlVmCgSCfmLdxsCp0ikl4EJqXC3GdiAJ+hAygR8x23neHD+5grmHWXy5EjqB3pkf8fT"
    "La28nFa2wcrXwraiT3LtCBXON0TOvmlL7lGuqafnw6p5OSQVwnJ0ODivYFakgSw3qA2sYAZ1aqs4F/O6knlxM/5h/Iv70i1ZmOTj"
    "JS7GDKCSkXEbA7qm9BzjCBTwFmuZTXHIT9tV+2LNdmhlsw2dX695y+OsyUfLx213ep5RcxX0lHcDizH4LP6Ia+WPGWqGQxZ+JcIv"
    "PYeCpkoADq+rhWA0DenngtKT36yzmeYXRxOfTtnLwNTMbWXg6MtlAVhmtGoXofYt1g2tZVaNGJzMTQK+R+4QtmLxwvFfSc2KpcMr"
    "s3bhZ8x3ndAVsSZv+SOoPrHlgwwLwzcCGPOBEEDzu5oH4QafjQsgqFa2OdT3pln/qGfwraS1zNU6NDXlWq1WxqHDb8asyszcsXj7"
    "ghnPunTRacHMmXCfyd/Wr8g6J/HVnFbsuxntTIKQe4KlIjevLckzT/GLb552Q5vkdFfNHdDL9biDV89eNhTRlaNeNOSbrA/ImelY"
    "ALiW0WkEGl7MBEA6LO1vgPtl9jewAyt4pKcLsj8M2OgZr+MdwLTqy0YvJenPp8jUO8ys/kjeVC88iRfPAbe76hywwcVFuIoVhKHt"
    "vFmkHmM2W875kajHrG0sWaln/EE73xhnacZpMB5jpJRd0thXJBeE9U+gEd8eqU8NWClMH6VvWt6Qeecjtvb1xeTsls2hClKT9afO"
    "x+ATN0cvZqy2L7dWXBydjyuA8Ko8otg/Y8bAWSKqfj1DILeF1ULa+WBZe6zO5z/A93ytWGxf1zmo0ya2DuxRI00t45R3b6tDVZMd"
    "w44lxtFr1i/Mt/3d3OVr+JlmjaQdTjCavB3h1kHignh1OL9DSjKy1fJuWKXINfGAt5Db/oi5c5kJIzdu8UnAeD6rzzuLyBGf31sB"
    "pThfHFBIm9Y1GEXDYGJLqcScltzfwsmnd2lmLMGwhycFaO7QkoAIfSTe+zkLbdZ7re7bjt7AYYeihzfb1cnpeCM+I7S5vee338/t"
    "W29O3ZZu/8lgEBCwveZec/u6OrIC2yQgt9j/NQhWerEkh+chpQNGYCH4qo5IxcMZAdezBYFgYk5Hwwty/EzrWw+A0/PWsnDQCUNN"
    "8oQQbXoM+EWedafwIf/VFjvZs/KhJXnteqz7cW++G09JdixaDp4NzT57wogn+83vZlibPbj8NX/kRKh7p/jviwUnMe3zfy+a5N/A"
    "fXeGDjFDmNTCsAQ8wRyAAb2Ik/f2JwxGDZ2dTJND9+cgsv6EWdEL/5SM38vCf6Mhv7vzi+K0RWXPaSxMcihl6Xf4G3lLCd2YXLNZ"
    "5UWzp6UO+SGTxIm/7qXiE+nGbIrKTLXMw+NjfhqFsHSny2PE5YeuNN8wMg7+FmR/aABdwbjuks7MyaJ/Htff06dRbV80bmF03sdI"
    "bPXneBTVlUJxxVMSWJZHlCExrvyj7suofiib7/7h0Sxp5uvZMtt7Ltn2YEiCHw00GCxzU1dYhQABkGbEeyHNOz81cep+aj76P/5b"
    "CiEMfmTywxSru0KgczvFVsR22ROc3piq2W2lu4AcMBryrG5r0VmTSw9NKw1oDC84XohWA+3DibfX3I7SRan/DgNym6RR7I9KRkrk"
    "k7lYDg4lZ9chuZ+iVJBr+k9Rs8y1g+xLzxm7jVxxOUMz6ZtGC4RYoVYPFzGPBmd/Kod/JKd/KMf/Qs7/WAjAUijAtHlAyayG/Rvu"
    "yoHXMFNSCoSyO6bdhRSGl7/4V4gV+2HvKb/AMB/tMHAsASJhBglbnQuZTJ0ed5ZKI6rlc85+lTz+HTBrHxuaV37dDqGQ7W455Ti4"
    "Zj5NjmsWT8u+ebbaG0ZKs9Ha+HoqCx3e1fhXJt2I/abBt8rObJV9wsoOYJUUl8OXoVuOXcjMIYE31orhmuhoKDxwLxBTvzI6OanH"
    "HQPfePtawKH/hk5XOVsDhueSEcEnklGkdQqgwGbgMncJT71UbbHMWjPgvgvuGcWu0r3NCQa4G0a45kbXEhA5ooL99AwH089Jpnfu"
    "hJvKRCL39072Zmejaaw5SN7EijRqB6osT5CXKLWOEm3r/oPPHn7+hy++7D35+ukGgX3ZbBPyRdaCraFTy/ahvW1bqdKj+U+dxnqw"
    "/iTcMYNTpwzzc4HiNfaQvRMCwCABrUw5oxG+oht8b4asKNGHcbHTGOi5/SgK744Wl5Fex5Uu+AUXRxR90bt3D89JAje1b9Gn/B6w"
    "77K7QHu+5g4wOvnw7Vuuefhieztuo37FS0TUHwq8OHRHg8vuni/niWEZrCQ9NTblUDTRibqirP8EpNsXf7AdQY3d0SBTgRAM6X5f"
    "8j3YZKjU5aQw30l8Rly14DCSfia1ucQvsgsqPX8/O0v48C3XNPpoeztupn5ZXxBwbjwnsp6cSMOe4FmulDp2aBneImudGagMkTOm"
    "vJucvpBcySY30ixFJc+g7owKY/FIsjlc6MugLNThsztntop4epoKpmOqcy1XGtOL0jdwWym0Wfkr7ipLKn0N/j6eyyPWdgv+JpPN"
    "+5tS9snxMt2xfLcdMnLnYWF4z4ZO1VzOUjKrIvTGh1TKMmMaf0ILL5llxfJuftnb3Iz3KF3KVL/8IdzWuY9pBXwtOYGhgmdWt77g"
    "79mKqf0+rukN+Pc/s718zZxZSrSoKlg2fkDuvthp6RqhIu26xE06qriQ18adgSK/e9kyNrOU87X3ft9O3kCwvHCCbUVYDAdLeM9i"
    "VTU+kvbaHeydrPyUXtkl+kd1q6/rwTqHnNLzLKvLuRJrWLNkMb85ij0MQfqcVBx8DLe1LClWqsqei86FbxZXfOV4SoKI1aZF6hed"
    "Zn/81QUq9guyqK0cwcLYpq0kmGVkM8aJHodJjjEOYApvy+CjTtpbelR8tK7SxejdbqurhC8fooLIQVyXArH3BXm4Od9qCtQJ/f2c"
    "6TzJuRS1Q0qvq9HojCF/tzgwd9V/D6AApHXvMaxt2+j6l/N4IuhWU2EaJwQdCvNG2dynTy8YQMMNkksUlFnxfFTh+TV38TvLObsK"
    "P8Yne2kLyA3jcpf7JcpE1l77IOj36cK1DAgzoH+Xx6I98euJeYMfMawl+PNiWrSiXYlZSR7tYke1SmKWUJ8f+4tpXDzST8aCXJVx"
    "zEnwLEGuMgsEIT0W3jn+h51BWib7B6UJmcirggCvZksP3E2qGg4OMjmcTsLm0RprOT1edy8JiO+iP6nwdQyxX5wd1K9FEjaWzWIt"
    "/WKnjXzUlAQen/iE7ScLwaWjrBeNE1Eg0iNLe7gvJyX9TESUjFq5QpfRcZO6E018rK/ATkuunUBgA3CZeZYQrAjwiyF0xnr1c52X"
    "RL5HZJQbkCjCADI+SNtNR1Ont6dwfZtRgkUuy0rwfdp8DALw3CNpgszsNx0Ti3fOOt5wpr6DAyAWkJ2jJZORdP/ELP5+k4uw/uwE"
    "Udj8i/V3Jxws3/YwYa5N6pTvvR/jY2hc+C/nmMtAODIvJpN0W5UztiiUDAcHEdpDwfa+0Lb/INV2k2lhfHTKuuy0YIa6NENdIqoR"
    "bBg1LtTJ1eLtuO/a7YTlUmCp1r2/yizd6wRlJuUxLpB5WoIEm3H/ySMlVUjhmSh9tlMv4+H40mX84/2zQQHUDPI2spYLaUV8tgJg"
    "XDEWv+RxGdft06/Yc1Hx55hRPJpdu3qUUlAbb5a/1VBmNuDIYUT0BdHVK0rdtwQf1ECIK8Po7DQZzqm39cX8evt0xHj5/Hd/MCCK"
    "uTGYTWaLHs1Oa2NDHrXr+gte3fRVfiaO2CNWP8t0fFrRSRYIku/YtJVD+BqxFzfMYslRGQJwxWL7rYXuR03uaH9kpWxK3x033fiw"
    "Jwj4yh2lj/FomgyqN8xD6EW+5VG+zGi4DF4T5lICmCtnTMATmo8S73etQT2X+g5kklNDN+Qbdsd8+ogjgRqvX3l/+LRF2ssJEGHS"
    "OBWoaL3pWn/xIjR/T8qtGL4c7qbbAHSAryrngjJv0Bl3hJW3iaMa8U5ZVuySfAQBaFFYaP7JIy4UVi833qavu3WQDTPIb4fyjLSU"
    "LlVsYZ0WCmxrMH6jO4SUr9ySGodG+WwG4GPYlVpIbIqgTmT5aj4iJg6P/aaNV9otzlpdaIwH/nAVQweQaQ+XLtf3bPdHmlU683/7"
    "j//JfLyUQNbfLkxz4X7HpspRR28tx0qI3cSYkb66RwQ7E9tBJWLScgorxSNK5exFtRu6VPSIfprlSarAps4BDpdHmmJMR7i7gJYA"
    "hms87UveZAE0D/AcpPxQtGNh15Y8zpJFLLAw4fJczcEAO9QVKiZw2fqCGGoCQyCvjE6zneZ8l2jGzJdXL4RxurlhSALYtta4cddi"
    "bNHkPiKEgAY0jOGC2E8bwoxwNSX2O0qnwQ1RMxnuO1su4cKZwYYVaidhojakG/rTQEPTnFHhDDeB+kTNzXM82SgI8ocJWss2GJIq"
    "f3X0yGFwFoaD82ANaUXOvOonv5Cz0mMHjUB9QMCkluwRgtX73J2gDqeVS5ultKRMEu+Wv7hBdblL5zPNk94sJY2Wsbyaeb5UNr09"
    "iYYstHjKH2fPcQtzxe9lFuAKNbSzIcuVm4VGcTaez8kqXJHO+j0pMpbxkd7Jh/iB7z5jKHJhsonA+bsrAeGtIGcCACeNAXQxslzy"
    "Frub7DHeS0BFls1UKXF4wisus5eFN1JXIpTYY6JyJc/vSTgmxtnu0u2Lts9oYy5GPr/ijLniS3rcPGfGwLvCm/FZtgevio3nSTlZ"
    "zOnY8c30qI4Vn1PBwBqcGL5A2CAztCxvbvknxlEHTmhc6dNGuEV2CCPp04Svbz7ynjzy/UbVAZhy+h9mSc0XINnp3v7qnow4TjRe"
    "nh1Uly3DDSV8d8xNmUkWrGGDhI0+KxjMXclnzp2zIZq1k09ftw1JgiOd/5qtsGolWKulcxuntx+GQNGGgc2WV67XHjw7ndVt840S"
    "s4eDHB3nijJNq1vWqZXDHZUoX84EhAXOYEzpvEgHMmRHRfxwqYZ3rKh+FyUcbW8GjxjL76wFORaSfIJ4w6nDEfN7BKU5m4yc0od8"
    "pfqN5iDSLjSZGwxu18SoVqPmFWMPmneHSpZ9azDYSF20f5fK5VDzCsLMP+BJsmoh1I9CBy5tb3LYn0OkqAcLNF9VEvTGqEOHjAjp"
    "lCTcDaxHPQ6UBEiPLi2FjTO9u2QHaIsVJ/iO7qeQpgjdveMynFtN2Xj6Rx7J+5L+xTzDUMWlrWJ57ZFzv/xJv3bayrXmQdtX/Ri3"
    "FM+I3UX5c1TKroBdFQkDlLY3XLVInzubazoCIkWclYDSUJKrMzmvhDiojEmHPcTYe3ynVvhofbofKZhqtjkTzING6N+nZhvyt9ry"
    "SdPFHQwgQpSsJwtlTMQICnONY011V5yg4tgefgZbO/5gEhBm4liUGqp+SBLUOMNARjfKpgVxVZOnvNy5TanWyB1Lhu1NyhkFArnO"
    "CnMgAOQ0WUXVDduFEsIp7pjgKb/p05sh7uV2XF9N4yGBeGnfZrOKUxP7xwe2cVzyMgPhojeSqTPS99LupKvkdKNt3vhluydUUzB6"
    "pvTgFlt6Bbrrh95UgImu2ZidzEYeH5irqX9T83l6G+UNp98xnYdcfpeeZnGqycCKJAOgm9gEsSY0ordn3moUSsqt41MA+udQNpBI"
    "SWlGt0Ib4S25cSBQBH0qoj5Z7Swtxy7bj8OX6/ZfdCMkC0QS4oHkSTeGJO3jmPuYbPMk42Nt4zg22np0ju6EXyua5y12Ma3bYvQ6"
    "WmT6HRa5X5w9dSk9oOoTJeBjSPH4ydGiXu8FFgyvKccG4UqQRlWVC0KNcipf/rfH+mUnuT5iOAqlRP5D1Gp0hubjaZSM52LadXqg"
    "kFqTHiZ+GNTUlJbdOrxGQXzcUYbVFL8B/Q1EeUIVld9E+XpQxdkn29wAXY1sBR9PS3JjOWLPzdo96mZzde6ZEJTnQ5cws5SxnpxJ"
    "RkPJPCJ/WymS7XP+RdDA2DwuyK1a11C7bcWRKNCqPtiK9zaFWmGfsZ5B/+7CK/uQl3B5CgJIL7ZrQ7MykWLpmuvdkl903j/bcT7Q"
    "Unffo0HT/cBBvhOiW9rwNv9RdHfcKlw28RQSOvkr57TtORc7uKggG/Y+Kd5Kebg6AdqWg0OELABmgI3QeiVKpHS111AC+s7eExL8"
    "moRLug3s2816xlM3IqfvXs47XCGO3CIGb+1e3qnblW8YT+1ehUu3ls06crsPRh7Kvbw3MwV5OPfkXtaH2XfK+yb3GjYjdcmTOaSk"
    "/uIPrieRm3Iv586s7cMnuZd1XPb9CH66vZInb1IIedtjJ95kSSKv216Fiy5nKw4et70K51wtJl62vawzrhaBT20v43brZ8v60fYq"
    "XG6Rzdq4zyaLEnnb+hW5T+crcqRNakV+t77WZsezGtbBtZf1vO00rBttr8rjNlmHsvtsL+9v22kkjrO9KjfbsG8Tf9le426lgy27"
    "0rpOpd6yvSrn2k6j5Pvai3Ia361yrsXs+kmI3Dp7ZedPP6KST2eyjJEbaDiOQs0D45QJ49FPtDnIOorT2WlUF0+bTNzv2xzRTY8O"
    "S20GAc3VjsMPUDWOLNjJBCnELZTiUsygTNjJTqOucLnJykFFbeYHVFk3HVuo7uxwZY0nxVMkYXe3Cv2qZPDEobDZsXdjTcj7qh30"
    "63uGidUGjmzXxnuV8BSM5C5GlPWC7i20g53YDwN3KDNf7+oTOv2DcQNtiPADP4aKzE5LL2DQn7dizlxidCR6oqoZ0RifBd9NAA48"
    "K7967gdsmI9hE8YFj0wQmd7FeGrjZAwVwyvvit54R1lvgtsaOlQSlKgbMtGvNBdkf7KxkOryMuF/dyVBNoItcbUmApU9UFm+vf7A"
    "3OPJQa4FxSzsYSrfZcWASD6qHoUEKnNiRsicZyz3HPU5fVN5eL7g3/7j302K1bAvP1kl99T0BF/NfTTa93l5J1k6p0sroZx48AoJ"
    "eRWXfPLIKMi1YuvLxmtykrq/ef/zdk8MWxQ0u0QEf0PidO5KJhd2ryYv5WJ8PifJXrtWNBTIAht899vXe4d/evnq2a74sM5/PpRg"
    "cwIL+5lPHdAX2GveP6BfD9izVfAu5fUT/K1F+bkvhQEccgAeR6jzcNwvkVY2DzoldyNJt8V1aXf6mvq3r4cylCdzdH4oWr7mLv9q"
    "6K+o0w/FHZd5Dfjiuj9WdWJIMe7FIbgZlH424znRX7YjR+QpfhZG+jV+ZobqS+pYpFw6sIq+6JTL6HTO5YebdBklEVpo6Rgc5Hvz"
    "t2uftYd+Azz99uXzV3uQ8xq8AXqMXUObp9f427/9R7QVsNGIUPzt3/4X8oWjTcZxWvTHDfvJE6QK8gdRuTbuTN0fcXNup4SWmvnR"
    "CgcsE1rXI2oEtuSws+houYYbbgfFDbi9FJX0+ygp63eUHfsVne1o3FegAYAyqBxN2EfxB8KOCp0xeykuLLtlCxoC+vnv+GvrIfdI"
    "8C+wJn5HMd1o++by03DUZ1i4VWvhd152NWlytL4w0+wZbkKLEhwavPoTbUrJDKeXSaBFKyyfzgXzzCXAIUY+VN5/WHJWQ0dGBDs4"
    "ij9oyJ0lZTFB8fQiHL0DrwE/M+4mhmZDIS9hTEqy729akg2nAty6DGIjtL0DKAPE38yRN5mCmagJ2pKUx2CMaAHEKlmybYOqYLjt"
    "JPFIiHHazk7BbuIrOMRDCh4NSNF3w0NKp+N+iVRGsEYEGZ2krqav4o5UXznuHm7gJI5orUiYcnKjAKBEXZubTELlThAoHKMvjYuZ"
    "xd7QJIWMPA+TE4KkX19NiYbQXC9v6P4nvjJ0luealH/UiPdOSt7u08uDJItTMXMelBtgCq/wsOUBoe4O90H56Z+tA/KF2+I/79Ns"
    "EF/5rA992104yP2u8YdIHgnfxZbYvxoelBOHU5HX7FtctArOSQHLwPBbm0C81JpEiFWjk1f5Qs8Tnxu3Wuv4Qs+zoOux08snzgMp"
    "/rx8jQNNoIZt1n7LjL/seZ2JV9JwtXXildZwXOWgoJkY5CqjCLGJOhJpKM8fR/uXn7WjpF0a3Im+7hFkThIRtXphP1k7IGI+yS13"
    "LiwirH4gPQnQvl/z4Mptwh9Lzps8cMBJybQ472vr/xhHVcQeU+u5Zi7Jq9mPlSTCR3cb6Lxvev3KtH8efT/CCDOO87foxGA2v3n0"
    "lP5jmynRz+Bku3W7MRL5fiRogCUX+zjVmd9hvAylpJW6U5v8WmxS8gxWKIlDa/Gi+gthOVdweCe/yNlsp6Cx7sM/EpFLtnY+0Gec"
    "2dLqvHkkforYh7BDRhEl8ysbjVAVR/JML2/wRL4t2dOW2Ca0eUzkvflKR5pEdCQegbkcE24KQADS4+0iboNJ0D+JZ2ZRCnZkN9r+"
    "zbPx8TGMg2QUIFU0OUagf1t1wW1zjmzzjpeLKHItctJEX3y54/TGkI/Wh32xraIm7Iv6QiFOy5nzr6z8+rL8dRkqETASgW7Xq72Z"
    "CDgFOI6hhGnAaxy0eXVvjU8w+59uSah6T5xy2bInzlieyFWFQc2H83V26vKUPch5+5T26oJJiNmg7iiSVybpGMc8po8WhWRDgOZD"
    "QC5n4n5oakN/s+E/7xW9YxnmTPiOOWVir70FfJrW/R4+r7eo7Dxp4+v7IyWQ1iVw3kVHsW8RJ5QGu1vyP52ot0skNOQT2k+a3vvF"
    "RfYnUf3roXdkfFoGWeyEkoCQhS4wXXeSQgj+GV1xsFGsenP0kGS1q1PyjCjfsOtAJjTnHGkjUcnTu3e9fBJeGOfN4ky1h6HVt8RH"
    "jo7LZLqlKXZJTiG8bF9MQBnVgBAicR5sRr5Xd6ZeVglMo+bfvc0gwczQZv4W8ZpP+4Dr5UFPk2dI5suC70BmP4DyEizlaAFkhL4X"
    "giU9DaPeS34aYpz65GfT9K4htuepdcI5ca3c0X0cydgSU8VB7bD1z3d5a9MI7GScLPUsdIoXawsgMrKyrSavr4bqQdzzoyaHsJNu"
    "AywNFDH3WRFVtBGH3/TndboVH1h1BxxuCZjwS/YFS0ehviLs2TTccoAo1Cuo1+MTTe9L7t4V07fAIU125f1ooDQ4Xj+EjpLih2Wt"
    "i4UP5yDdD4MM6CM/xPt+iKE4je7+uh0Dd/x3WtgHVQuLPmBwLTvghvQsOpN+1A/yC/tg7YV94Bf2gfFKMlAw9WoUwXIp08kqCBmH"
    "eFuN0HONwWly8wE77g8cYgz1dtt0jccxaG8n/bbb8sG6q08fTLfl+ZhDLT98KuLoMF43pcED5y0pcpP4c7uDnd/7LP5w16CcgFUN"
    "HpB4yg85spC+H4qVow893/O42U63T6pMe59r8055Dkr76tYTW9MoFoumkWMksqBCHRc2axsoDRjiVdQCHiSSz5Xp2JVEn0h0qHy/"
    "17iyHfPiU/kweJfHRdg3aIrWw+12blKCtQEExhJbq2KnS9mq+JJ6ripFRwruhrG4vHZcVuRvXhuedOVuqLGDtIv3YyL73h0fZIIG"
    "SmhQ3q65a7l08jMmQw6JIozSPlqIrNX6tQll+cbW/Y37nzUFHotnnG5RshwVDQiNpEklKW0BMCp4tWtQGfwJlOVQ6Q2V21bzR9pa"
    "4uChKCYqm0Xwp1c4iXubmz3+v3/BjCCB+5KQsbkEQ/a7Hzi208DJDIlfern7Wt3TzRWxtdlOFNdOOu+TkcZsYnaUolAqMpG08AWl"
    "yUdpp2gKzOt++hpo3F98/tnooUkpYAC8ENYfx7RgznhC+7gxKdPvWP3DhTISFJsoEZY0c7wmB9updpwYBKAxcxTMeTxUBxdm9iJl"
    "wURPVEmPX6kuvq3xAB148dp8AyicOcJn8XWBY4iK+/hPCEffOrCEfyEe0/7Ipwr/swMU0G0DrQKCAsQG1WaFSgPWKOdhyuf8Itzo"
    "4pZ5hlnjf9B6L/eN2A/A88BoK4uGrrRHx5uuw44HrF9F8MDStdwZEOUI7fbGVzs8tm1n4cDghxh5u9R5xmBYeDi5cm9h50BnKZwi"
    "3kE+uApQa7TDxg1OIARWjI8jR8xsPOJaXcy0Gj22NRtUC3dt3zk3tBtsmCV1BantP10GAPZ7f/1p+Otn7zbov/f1v/94rws3lZbo"
    "ghBCVlNoacxBBiiWEa1mFMQtjfBG4On7JKeCcyNn9Rv+WDIAvBHXp6Tf/fK+4WF/mKPRL+83HIEDmTwh3dQDglKYLk/peJQEqShC"
    "y6/tzw2Al9E/X6UaRXp4927MYf8sVjjC6KOPkD/laDs5Uq6J/Z8PQrohDOfuGhpHDt4CAdcdhsNF/33kNl8YvxR7pM9xoeOfXiNo"
    "8Jq0M4VKSbCdky+xMWb0kKOzVk3SO7OYGMQj5MwprQI9S0yyuHAmkxWNJxepn/yIOrit0fMHQygE8xlMUfyM8227ul5y9JmIhnOf"
    "3Dd9md+vSAmkE01x872GCaot8ToOq029MxM9l1Nk3547qQ+mI130B0TTUW122ZsM7RaG7p5HnY3ldd89Pgjew3zOa8ouD8puuH5E"
    "OUFnCKg4OgWGjCjBlQV2R4p6rocKf4EobSvtFGrJHiPsFypRqHLAXYKXEgkG1dMzWj2YuR9MFc5niTWtWf33UXPuB13yQZWyM2x0"
    "idu7e5TfOjXbYivH0lcMNgTNDIdSfhqFCSsvJfIHEYTFaNSIeVTeccsZAeLgV0vSwOy4aDwqPyU1GkbVtpalYGW27CoVMXc0M/Uv"
    "iNj8hbxJmTclpwQIns1NsdJxtincHvyS7nPlUDfulwovxUUB3zClQtymv15oRpnnoCtG/vyq8cWm+3H3bifDRFg2jScoDk72TY+l"
    "2TE1OZVDMkJQMu4srXbnvZ08tDvjdju+nEYjJwn6cyOONkNbbQpOss0qPXXuDieA86KyV5ePZYzlvXeJFupdnoreLg+j345bNgVj"
    "xnhx6wb/4BtMEV9FYn1vxNe1HSvIssC+va1yxpx2lJusHTCsbc4mER5rNRyxc9RaqiOHbp5BquXvPTbfqwOnlTsip1TJoCRJWspz"
    "ppYEs6K2Ce/1eVuM2shPllJrTRrmSfD1dS/5B/RY18RenQPJrmivBXZbQqj9CKi37w0u69Fp10OYrYPTS6AgLPbt+yHT1gLO8t64"
    "DfLs5D2RZycfAXkW1OHvgTw7+ejIs8YIj8ZxzGrAR8m8ddqfA/5D7O/GmzXe3Wdrw4+e7XMCN/W2O3Nur3ri65zgzuBn+AG4o8ks"
    "IxdfmAgechMGFSGDO83PNjOzPhEXxLpptzYW1o7/fcF/J/+50H9bIOiPs3PvKADOPZJvm9WQn2Yx7m/mVgPFQoa/eElMrNlO8zvF"
    "JYCm5QIgsf1zEMETTRHMa/Vm718QaLtEqG/q3MEXkFPHYMF6NWfqPzG+r6PfvxHIb+QUaR3U5XQjL0Q2wtA7HReOkXFe3Z3GBbMD"
    "lPNyzCldWlTGZV3kK6l5PjZ5VKK5KXvTSEYbDonOOV5NL86PiNEIS8le4upntckbUg/QhfAmBdx2H3xOKpSeJoj8NNqmUbkhfM+H"
    "hc8lafZrFJ4Q7xDZoJwicIbQNvTd0xaOVGk+Km1B7vdF5a7TpLyNGZDuOai8hLaNWbUjwO/8ron7/ogKVuFtF+U5ye/CIgOpbbdf"
    "q12GUzYxP/uy3Q6Y7ghgo6U1g0kzBXDMVF4DuxEzLQYtR1U19VANH0FIlxJoEnAq1xoKQEpC86vI6eCcAATSTh7yQ0NUH2SJaiic"
    "Ja0WVDMmsjIuRyVpOsjl54aF/xFUONNhf8EGsY6zZEEnQL39iVQC7F3RbfyKf981foUoS/9gd9M/PFHvdIqDYCBxLuikfWoi83gd"
    "fp1N32WhSkuVEK0mVbg6fZiehLpJjRBPo585PjZlE1zwv+DWgdx0Hi6iEM3YzMGDy73JvG8SbhmUMf/X//bv/w0xNuMBUbyRKl/0"
    "KvPWQr8eiNqJgnYS6ktBbrcGxaU6h+eUSB370/wCM0GX+JRztbcFSBtCLomCp6TMOORPSeyMhjo1mytJOO9sru9gbauO9V7/bJSb"
    "F4TxLfotgg11EcIwqpR3o58yO39XfTg/QH8zTvn3tWQO6bnuYv6xgk7w6r6RMeRRbRu2qTIjEuZ6Bf8h8yLsRylORdx+0YqBb5JM"
    "VVJP3OZtAQ/hRBo+LXPDkIMRQ1HCq+UmqpE1q5idBDR36LwaHSJ1LaMzXCOCp0KeqOL/ZNrfVs65LmnjLeVGIpAcv2t3T/sMTcqb"
    "DgCZ5KdEjCq5EZG+lzdeIBlEK7+FnOnI68WRlu6pu7LufWA8nCMhKQnlhDxxFprR1NzNTF6EdKILdCzauYdv5YhP0IfqBBwyopYZ"
    "TLuKN5CWkm/srPxG85FMQyvMQLs+H0dODBPmcH22UPqnAYUJe/h5cqn64bj4w5BP8cEmq1Si13WMYaNiI4E5PO9PbxwzlzCJCgAd"
    "D7bI+OgrSam6bQjquMFKN84Vpt/WW2Ur3CrbZpsihRIDJQN1SazYyiWMi5D+If6fRJsx1y8zIxadcHd4HuuITKG8FSDPxTKAcX9z"
    "HI1aoKTwdvaztG9UpciFSKf1WqVFHoBJbGV4MSrNHbGl77qbXfSH8nfHxRi7xjgHRabbNQJMCBjJUx29YfKkvrx8nvbkXmZYCPuD"
    "bsPR5JjM9iN2rLkoiJy1m9k0Kw2e2YS0z1aQ9lmkKJo5EVavzSqaPisriaqJeTr1VrII2oxY8mh/cCabCcEz5jLZSOA6baUAatEv"
    "JBz/anZB1t2TGeOycK4buAEA6gRciygU9xY3HzvXzWSNXDdCYVbkuhnhTiYWEcaO/RFnN8kluRAdMAoRXYddhJyEeg13z4fKpSwb"
    "7x1awxYV5w7mvWGRnAMQoS/GmA/YNhmwhMM3CQaUrEdyUHjPkzn0kuxg4gHQcPARBTbqDSDHoogdYwr7baCmJ+tBTU9uBTXtTD2V"
    "SNOTLNI0K5dzONPWuM8i1RF8Cgv2LoaUxC7I9wzKPl+OpAuaTuhk6JGgkAyddKp/Q3rq6dAYiGbabwZkYNBL1kB1GlP7InbvjKNP"
    "uJKIGTQ95hfGNmP9mH3YmO7H7ncR+jRXuX+Q4lpP6ZmtY3RfjNSvFR8cMEaBR9v1rAQ1oO+2zRt97iCuWXWmKpwQHODnhEtvRt24"
    "YzUQeOk6rpdeklacfbwcfQ72uhKIN0jgdoywXeUXXI13fOzwxVkzB1cP8+CiGbMsTaPwI4fbs9F8ifPs+KTWBbtAbTUAF6gAgoDi"
    "B0fHyjEbSPFyWuceQ1cw94BP38V6ZS8OmrGBvmokpaMjKMag/0yGsMDBPUbAEu/zIL4iJ8MtkvmLCFP4qp8oWiUtRLxfaBDW2yfa"
    "1lrGKwaJtKPN3/EmldaNsy8eiNKTd2qM4B72MhUr+YvHAQM2sOXSfUORFz0u4tT1O8BaxnDclQNM+iOt0xUCBW8nFDfqy0u6Wi7l"
    "bCYHkCsfTwgFpxU1y/Ow1g430rs/+EZ7kvqmgxONnxxojrMyrHf0BSfGJB/JzANPQ3bO4w+biS+jiv92kPmiYHEeLmEo7OWcGZjz"
    "XcwO+sFm1V4sz+OHYPVHDamgIIxxNX0kJxvrjuUh0RxnTjMI+Z5vTrDnqTPbb5MRYPIhGQEmUUYAz2+snxBg8kEZASb/n0gJMDEp"
    "Abz3TjYjQH7bvU9IdG1/SBDi/qBVEl/YiROMRc4l0ZSB4jYK/Slvm4BgKTteMCPbHT4bO9FIZPZuiTTZYuWxPbSQSncFczLW7nMK"
    "lZ5om+MyzhStJcTUp5iVbZ+dIKiKyRPozN35Xr8nLAyueIeaLwPK4PpjVe/RnDOGJX5JkgDoCFegHqtNiAVVLjbYw58lvOKBYqjJ"
    "v4IsW4W9lqDiMY5bdlbdn2EOWTvDg62H3lT/OFbqIPgNM1mN2RXHFv48P8lkeppHuR2c8mJ8fhKZIvBNEpYnSws75PTMn5asj9G7"
    "YjFgBJB+b3xOxPzez/PRyfYRhah//lmHITDQM3V5yiRZs05yc3G5Noz7Y7unnGLNchZVurW2/9Pjtc6uI79A9uqKNY2kMGw+8jox"
    "qJeC0pGmkj5/J15qWSuvP7Z+YrMB6OHlmCTGTy1m6o04psFjpGmAmhZ8Xo1SIHLB4Z7eSmWDnRe5m+EYi9bAHOQo37BNh/dp+fOl"
    "idoLWlPWxLX2FHmXbnEG1m3b2bOrymFe4W8/sXJM1pzWZn27j8OfvU/q9eildh7DECTqKtKssIOgIGzOFEK+J744TNcCCuYpwfVS"
    "uBOzMowGwxBiXTUscXu9oE5GSc2tOpsGc1431uW181uiZtjvu1sGWRWfmhyjCwIWx3StRcl33l9gPH0gTyBgy4UESREyeWCq2slm"
    "NNr38nasAqKR81yDaW21A3r//ja4xq//5BYYf6pLqe5RAg7QfQSRUvSeQaPhw+5Lt0ia/nXA8ZNd6at6VNPldZbEbA6gExhQt+n5"
    "4Kx8YVjYzcECsY587Gi4cYLYVfNEbavhlLbeHXzQWFqjyYuajCfxTmgFeGZhE1DQAKx/fochiwmUG7KJ+EDqISK1CAbGR8yc8cFZ"
    "xtnTjVuZ0qaDCecbW9vb8888vKp8VXMz6+h55nZ05tw2KPTK57dto8PnDKvtVCMgGd+iRV5w5EZplWU57TIvEI5bu7gLiWR9v9Ut"
    "fcqs9XsudVWThtASIeBjgCA6YGgTm+h3gF/8/hE0+BzOk6x53DEcRiwIWsWY8LZ6S5zJmeX8TjJx7A9g1pDzPPVkoXe1XXeHyq4o"
    "jTBUjJf+t8Q6TxT2IvfcWmoe1EmtfFNEcusAfR+UofCd/HN3kBVguSEIOJ7m5cCpjlb1pTIS7aimR0eVPeJEoYuLrEBnZYSweX5t"
    "rBQyeO9KwpkBJxoo5ZoxSQu4mZM0l9K7BLDAyrkmdLsQg9DYG69z6pZCorKdda6MZ087+gVOmzuScvbol2N8d0Cf9U7n1E96Ytsh"
    "0pudsthME0cflbUsHHxdjiXq8D6M5DKAinjcAa46vYkCiRJUrRgoJTBL1y5+ItBFtuGDId7JZssSUOF7+52fioO79zzx/ZoQPkcU"
    "PG8OQ1cWm4llTc4qUjqLDsZcfLRCMqfR8twgodix2vWwnM913jXwkSlia/e7vTe6Fh3yuz0ZE84gxUE0XAIXbDHsB2Qw6Uan12fT"
    "4S7X5E3BsvQnCOlLkuVUDSZc4KXxKIHHcHwpEuBkNLmuhm6uWosMusJ4GMd3YaG9rixkKA/DwOI3JB+3i20nLQ+DHjiqT+NDnHuP"
    "/fHE2I3EDyIQ0N4696et26BcYbDIjkj7jEPB/EzsHeXH+c4mAqbdzfyV3VNhIkx3Ew8VhvXnY0HcwwX3itHgpu4E6z6jLsRMFszI"
    "dnOE7Uxrb7+MnlD3QhfUNM28m3ZH+kLKr4jDZ0lxGoSrroFfDUTta1Kpp9C3V46fqqlRhwV55XIwulty31NjXEJEcwEv789rpxEO"
    "gvwtJOGgaoNRf+jfGvN46GwaFLo6t7utK/Wowy/YXH2rhDp8py6nGuFslI6DoHHUhNryjW85e/b2Jx8t4823s9lZlOZmzSQ3ML1T"
    "IPH5uLAkfsZ8HJETxI7R1+gB4fw/3NyUKab/13O/Kn3OH5+XsucM5ApYmS3nY9wdIdVR3yn/5M8q3d/AxlJaeqaqd4DDtXNJ2deQ"
    "7vDh9+Dy03pPsQtjDoSpDDEStGWJcPbYV3zRBeWHCBgSN7FCDI8tiw8iI1giA4nzIzwkCm5dgs0RGoMa7ArzpLAfZm59rtwQXzPE"
    "1LCxggwVQGpoESWULmlL44UEgwa363vsYu+uUamM86d52u3McG55q2mUiYnlj8Gt4+QGaCboYAfeifhReBRcg1m9452GXWFc9zBe"
    "Ev3Wv1hEnC/GlwzhDKU9xFVfDWViDzNud0Vo3X/GvE7vDOEUovZxcTF4eSqlEQGeLDxZXZc6dMCCVIAC8xftdU0fiNgab/YbqsFv"
    "PDRXZ+gEg0EWVmLNuLcoBs9T5yZLJ5DmjzIbE1XmkzRiBCjW+kVKvTI7Z5ZitPZCrH+DfcTLStOzYTAqm2Qztb13njaxcMk8bYRs"
    "bRmj1Oq0bTUqpAy8G3QU7pi+l1r0k0plDyPC1St4rDyTCD8pUxrpebjpW+r2IqXe85I2TzU+Veo8eV2lz/vPR+B8eeKXYBVvwWOu"
    "w+YLx0VGwH/WuZAdDiNYqV/Z27HHMfAd9dOSptiJsMch7iHv9Rl5B3bE9xE/kHmuNnu22+h37jhSEaXMdkhaBoSjA9lhJIbURNt1"
    "+9TfHxPHNsZHQRY3tByOAX7t20cAP2RMBGzLrT8g17gSkxjC162jT4HF7Tu/g1sClsI/+JaT5L08V2tYquYmAia3bstg4cSjWeHi"
    "esYrmXgw9kvugCQsfL6Cc6f+LekL8/C5Gv+w7+fRZxuTSYeHrXtl84/R2/sPo7dxCkV6/2DTQc6lpTSP4P2t3mcPc2Wi3GZU6iH1"
    "4yDOD79yPSWTKd1HnGP8tvue5nlRMF06GhDE/cnp+Oez8+n8LU3txeXV9c0v9x989vDzP3zxJbXAucyQv+7iWOGufiC76RdPFgtK"
    "mrX1mfbbQecPFjdzMdTrg/PiKT9i0C/p8J/BdhQtajAFsDIoU/TWQyMyzNQCsIbc8X16BwS+38lPLWY0g8WYU4UoSBH4XU0DhdUR"
    "LhkxnPgJRYPF1Q9QMft/7W/8srnxJTFmAL2hlGIGRmbjXzf+kR9b8PH7m6Zdz2ppKmfygLHJhlGGwCMZ5ou76zC/FnFFx9ZUMy6l"
    "kgkX8wpgNRdHBGc2PtJIXra8UofcJYzsuFAYOmaNL+oRjlm85z6u0iHk543UDipC//+qh7VUD05lEGkM/ntJ+/33EPFZsPe2CZbf"
    "yR3dFZUM9hyZUim7u8BoaEwdBG1ZUj+/UbHl7yax/79BYG8zktv7CtvRUf7IAvfa8vZtVXK1QveHyNxpR8qCdyRq52VskOUqmfp2"
    "KdvPaVi/Ucp2KEPvVqRsx2fDlqtMXs7FIA6fC/hLjxrN70SZL0afEGreQN0hMxWS6sFD2DQbp+KPpQU17a7hJhtzAk7falkC7ki4"
    "cGZcc5dxDiulP+mREeg8NHEuyTh2Bhql1JN5Vo4u7/NxRYQdRRmTrxEVfzY67hNVbxlRhJ4qHiij1uXQD68jUzaynlxzTgiR9a67"
    "Iu2JFHfNXuBkWOS6+C1/BQHwOgD2OUHOG1vZhq2dI1M1gwMSLz8i05kBH9N0b2JVHuA4CoQ9XH6RrYXmcoNjs09HEwIVLRRrlyN/"
    "m4dNUv1Sm9dYfG6ZmQqYv9xnh4RFOh8NY5fkSA1hUU9w2UQhWT4Sayanr9EykeS9BnkXMGoB7F4M4k9ZqWVYw/GQjKDtwKBOxMu3"
    "CpXyOj5PM4Mj34gUOdftCvR98f0HU7B4smxtipWTpqhN8XlQeFAG57MDaxmYCTwZvTA4ZQkU4iw2U76/4gv78WIiB1y3ac/v13XZ"
    "p9i1gM5/hYbN+48XPZfoOev4LUmKTFIA6oXLAFvbIX3jDrJQWWbZZxApth1Jl7nqOKEXukSdCJ7KIdMhR4BWaJj4gE/0hkO7zwnC"
    "eNHkmI46zRK9rXGbNITJpNImZ+vpiFHoF7OJS4FN36X41tng7Ovl9JYSAVWdjynubX6xtCKRyDL0RodSGbNhGvFzDXnqO/K4nWjk"
    "h/nAMV2LKUg2vf6o9La89XjS7rEzBm9A+mIvO/LsrRa2lB1kuqHeRAsjy3GrbWRojNtMYf4/bCtFI6he68wila5HnkpyZ7v9TqtZ"
    "lhlb5X+t4ymau+OTKRwqLohUsNQsJ4H+gHuv3ETktBxNeM2ZXcUXBGUdL2yxvgdfyjWjs/UbkyTXJYLYhTjSOGmQh3TLiu61gtUK"
    "XSurGUiBmfO686RvIpNX8MdkUtN5cxT2g6aPg5/7l98Sn2vivt0uetW//NiSCH2sVhA5qxImpuhLkCXUeiEAVBLfCtn3af/8z7TZ"
    "qJMc/pkLWNOahGI/8tW+ox/lKFA/MVoFZGXbZSbglX1D80oMRHwLuM2iu1N/3f44Bt/AeJrQKBQUhkIkCrtQjuJ3iT3sT8pltVsk"
    "kEmJUIcj1VRRU11vKQUISjDU3Dsl0QuIgdXVjsmmdLh05UJVKG2ra13R28MJPZoObqIv/ojNH4LZcjWpwCG0UmDpDLIBn05xPyte"
    "QEseteKA4H076qlWHJoEaWjim1nNHFFozuEAvOEXD0ONry+Km+oqR/T2cD5gONQvtRa7VzhtvULJKy59lcuLBSS/c9K9HC+WhGaS"
    "iXk7iWQaSeB4wqoWTtgRfgjONf3kP6yAIqIew5w/J9aSguLbyQJ9N65dW6yQCq4Y0MNADeanvrxcJgYfnxcwatgmaJc3BsISCflO"
    "u3SHHhYCkbuL4AgSmkgwOSIe9gyKOOAstH2IChWMW3xKxRc/LvrzFe5z4UPtcv1on6UbktgJmsJkK2pzjnePij/hdSyiGlpeBM6C"
    "bDTZvZ+/mVBXbp4AZUbZIv8dk+Lfpa3I1WtuszuZoqPlupwqibMF9fzl9HhWvjkZSIlSgWCjscZCtofWCZ/7YT7cFb/fFYsl9S/m"
    "nLhku+FIOHxuZ6LwZ3ygSZ/MMnNG9/Lb82Lut6fUd04EFOcJDIo5bCBs3qE/jy7okB6SDcHIitrRJxfANjArSMX7Fxrpl6wbFf+e"
    "GjXb3nwmaVcLxqcg7QrJ8KPFPbQQV478mpPTZV6XGmenZ7zkQwZJrfaYTZHW+uKIbkGOF2xnvrLusbMfb1c0U3f6qGB2z1G7o+uR"
    "RF4hdZcgsfAz3Xbs2jwkNAY4b+tWEAg18Wjmm/lcNm13Tpm+RB9v93KX4MkZxQ6+0Vj88z55BWtjhfHsuIPN5fqCjL75D6NLn0pP"
    "oWWBVwkKs4W438AOGLImCAYmMi9r3YJMB4NRtxHAsf44Xn5D8Iu8w7jq1egImlZWssI+hptDe8naQd9RP1uXpWMK7SKlmtbEd+DA"
    "kNtmKXipkoSWRul0z6R6/v29do0y7t5fT5fLefG4p6nvrgFGfo39dUIjvKC8SrPze2j0OopTYr2wwTLTLLhT6upkUgiEFe1q12dC"
    "oOwzHmX/qn8jQIhIy6UyjoMfYr9J0pQSbTiWUzFFsLK6eREbwY75pHqz8wineVccZwmrBXaHtvnPBTzUof2I91A3hLgS0pFLJgMb"
    "B4Or8UyK6Si8xaxHOAJCl7NqgUjCGi1/Y/nfClguL63jZnsljtehDjjetSdgNS8mM/JeyLG9HqcgcK29AHBTxfQy1I2rGTOuSe0S"
    "4xtVTbjXpK7lfJNqyrr2cqyuKxUzpr06vjZu2JsKkt7E/JqH+3noajNTm9QyXLCv8IWv4XjapJJlhH2tLx86HUylmqdSUSo8Mcvo"
    "8mfPsM5r870+zkzZX/onz/0a+0R1Z7Nsgoq/FASWybl+RPpVTpeIS6CXZxE6TI97OYYgRMGZKJ7cle6jq/DBrtzYO42akttpKHbN"
    "5aqtwiixOHRt21RpnEEdRZjPgXjdKjE9HDvDhfj2cYUCsyPBNab//qf5cDrHldtHLzE471ATa65tXkLp+FV8B3x0N7FGXEnmFNNB"
    "5azZ3CSB7Xzhs7qiELEJp4BrglTLPLUEk8n337x8RSY9ugHIfeUzXDtfkD2FrsEisuLzJEnH6L//d2tXt9RGkqXv+ynKNb1raQzC"
    "uG1HDxgIGtvd3vUPYbpnY4NmHAJJWIOQFCphQzS+nfvdvdgH2jeZJ9nznXMy82RWlkDYG7NuUZWV/3ny/H7Hm7Tjta1LLG37YTB4"
    "mA8S8QVrWRNg3OZwtoitvOyTqb0u7aCB1gKBpx267N6H9mrVRUgI1nLEO8J5cCBSk5ocVh9EKAjZzg70GnMWihv3XE29KA01bjlf"
    "FbTBJfgN3mg7epiwMDu1bhT7fmdUsDyqgHcCto+14F4pzqbB4VyYhOZaRH3d8zV1Ca3T63g7Ev7dNBXNRJOSUji1ab/RLOQyV6TV"
    "L6UbtRr8IJd+M2OQUIZIayNeRkkawkhlYvSnFxVLJ07R0YqSNniVT82QyYF1+PawJ+ohGC5b8QPG7ePExn4haA5OQ0eShIDm/vTu"
    "S813apQd0KWS5g7wNSrNL0oYh3RKSBOnTkGncRa4OAkDLuJahhN3QWOL/Onx3o/PX76M8sqdDvyXUR4eekQ+U3CCCDUF3KZF+dw4"
    "PUutFwbzybeLZ7UkZLYXvB+YF0lbXBrc+fRi2ojt/AbewReK+T8MGQFDAkuD8v/Pf/xXFnj6Ln0iB9fx4l6hhO1XffuRK/iCvv5P"
    "tq+tcRaQ2if4I054VZL8PX08vRSXMxZRFaSY/WLEW3vdpyysYuwhi4O2cevZ6cGBe+bnJwbk3hYQ7jCku+Bg/yx6YuT5o/MI7w4S"
    "WE/6Hn4ZOEzsNJJDso7pwjcGsz5dBCkZFr4RlvoUsNSHi3CwTwkH+6iGpRpJtjeN8E6WLl3uRe52wZB1nMuuTcdXoBwZVjNrD+Mi"
    "m/aEOLBHnJGV4uFK7h2AIJE+zpm4PL+X7wafx5s6IoXyXXnw7bpCGRy5J/WqmvqFLwT58ssiQ0UIsas+kd6rf9sc8HYjDNSMDEtM"
    "n9EHwl/A35adkEFhRygHa07BzKP19/wg5PLGXx3iqyYMbVSzMFOff8UVFPS0+on4LW86OdA/7fZ2K3zRGsSDH54DrG15K6VEdF+6"
    "wMK4O5GUw1OAosZnYJ/+7Rd7B3+VOiZw0Z5MGAMCc+fiV7ztOjbQ1vlpGYVEBlafNqTWhY7h2pFX/CHxXeJsza6k6RXgHucuAnrZ"
    "Bxtp3bydt3H6CtVWZ0P41m1EBQCzvgEdHW3b9KNti3Q98J1p5zdBkM1u6SF1a28LlqzJLP4t3EtYN4iYThEym11L3o1XJcE88FrY"
    "1XFWZ/q/ZmjBf8v+nyYiKTjtGUXgjM7Un5My+aRlleuXL97gA5VAV3w6E9UH0J+EzL47O49tEAEMtz/aI2j1ufXes7Koq84n9Y7h"
    "jkSN8RN19qduLFdwdgRfeaBBhLd3oInGgcNzLJ9GxhYIiBQJUGWsdbniGSubnxf90rtfq76m9mm3WkXVx1T1SlH7HEfA95uzj4eJ"
    "B/Ulvos8ZRFxMpn+Iu4bbobovOrzFtv7PNZ2NezBP2x0cU5KAg7RZsAgoNZ8BDGiH1BKV0F1LnNZMxgJ8+iz2EiPD1EeXC62P/3c"
    "75JkpL8R2XPu/kAWcv15QApT95g81Af7CL3Sv38bn4SCtKH6c18zSr0bR39J+Bx60AVfeBMyi7HlCuP7MHJIZsavQtZuYihRiJl4"
    "sTb53b7/b6+HZO9LQD9N7Cd/ElCqNP5sJ05SKHmUGsTdGLhS2j3sSRaZWOvXalE2ODhTdUeiooOcO5iE3zygRtl66JyEpdchjMEl"
    "jXaxDPpewhn0ZerJ7vNR/TI/HzG6bjYrn1YV7pMDTgwhk+9gpe2zQkmDmfJ2Y14+rT2W4Ee3yMg3SgJzRovy64XDKufFOTBm+DVk"
    "kSrF81qnxmuD/GdWNaGFNpMiVUPNK75Wxz3E31nvhXjmaVOIq6ixmWGa5QZciO1uiBKQrenW4UVjmh/Z4EJ9MSWJK5AgFVJ7qX4O"
    "f5VOXjP3x/zAf9aaeKVydDWRq0R8L2023UuObwaxTO6WWtNCvKV1AyUmuK16PPlw9pheFfah4uvbR5HN4MZeJBN5S9Ykma7oorIW"
    "0NFzZDy9a7WKfB9V+HbZCqPVap6OqJHdOwWx59wOs6ljz8FyMcRqXh0ZE2Xv5xq7jjWtaQzSAGZgdzodXbVEFiOPAdEYJ0FsWVZJ"
    "BTBEkCmyWTS2Omuq41xDq6vSOZYqqIYN/LOi0feVC8OvmoMeDBdKPfZx0eUflLwYjL5U32t/W/9evwWY51heqDt1+vERS8zNIt2p"
    "xSxA2GVXAaE401cqwcVVOkf2RLALa63yPpleC2KdWUvYo0zSX7wCS1FrT8W5IfVb8A3VR08bhDUXqXJHs1rQa2EbX8CXoGzHk8lT"
    "l5414ehuf6LtKH0MGFMKHitXFw22UyYtKt/4lU2KDzvPLnuXwPvETrEPAjbWDVS0/3nWLMVwAbCe5gb6ykNandHFSPvpnKo0/BCH"
    "vE3GO5YfkmeDwQ7NQFxaffooAaAtT0X94zaDWcbSuqO9RhtgijRoho+3qXnHf6adSFtPmrULJ4Zhx5f5if150mJChKBCFNnEGt6b"
    "jOvXcuMnui5yeKMuYg/EveQn9Y4aJUnFuU0iUJwbCOtU5RlLV+FNp/3bYNv5XZGcJmdvAZDhUMFDoH8dH7w5KFAwjToAMKD6HjxQ"
    "LgUg2czj63sXSW9jBDOzKnijZlLxwM0p+ovJJLm1TKe4FWN2I8iZXXw2HGS3VR2ZslZrdEtNEJM/ulbAOkOUdr87436/94F3jbgf"
    "0IvNJa4hJ5UuR6yEhERVxnz70qpal9KRFbRiETC/je6MiZHPEZljiSSbcW9idlfCJX2l1Mrh4Vgmxme5jQjbbgwJGBoaMjTZLvkX"
    "5jbJE8nttnl8stW5iyvSH1II9fpHGSDee1z+BvJtqLSqEkCn3VMmzQ8KUxEfCy/UMvW1bxvJL5gDrU1yzLKo7mhz8WuIa64cmBIH"
    "qDmi7XqU647yHVxnnVh/Z/I5Skw0xgrfCba+tciNdjZhEttXSGRG6/xMsCmkgbrgNNJUjqK2w7gdTIcgw2mcd+oX0rK+SB7Kh/+M"
    "fGBy8b/0fs0hZ/1h6S9Nq2K6gMZORuT40F7opCIcHB9RunIwdStupvimMrgasV9IhudvrMWc6b9PjnEF8BrFGo35LfwG3ZXE+2SM"
    "nf3b+1d7E7IIjImwtOawUmHN15y9k4wLVIgYJ0Z0sxdVjaZGboaTsw2nE1ZqieQ4LoD+S11P5CIr/QWMLmKw2YNRRZsS78yF7BaQ"
    "9kwLNdQv1SoJo+frc1bVKcnMZs+gq5E1Po5tkcv2ps/uue/iyzLcimX9QowNKMlQb3NB+pm+4aI0OEV8ZxIM38OHcbBtcquRdnU5"
    "AStcbWlOPNUrz4bzO7L10AoPT7ojy9dLqiHL07tSNZFCVM53a7rCt5E8kZHWuIG6KBPU23dsm77/wPyk6YBtuvKsN7zpwXVRYmmQ"
    "UfryE+R4POJsDd1Rd3Yed3BwQ/eyLAd/+G78CxKF3yJ8hZkQnz40mhzV9X/thgiy5W/j89qeqC2JGhXuHlS9kpqchEVIXHIdH+SU"
    "j4EMxRpJUR0dp+FjJ8JUoPPHabCYjIBJANtkdgqF3oJEW2bOe03lVtOIRh1wXoA396Fk6YzoyKIEwd+0vdsotnrObKQCWFYsv0Gx"
    "legllZCL75Izp6vDqJUVY+ttRof5TeLbvZXx9vofk9k06ICqk+60z6mwYzvjvTyKFBke2H/1EKFNkgU1pw5ebHwGKtw5CbTDKdke"
    "G8zNL1+9eP38APKHuBfSKn/UjAysN+N0DcrSleoagXSKfUnkoJShPLJqHWRYqLus4uP9jy2uzKZGY+ZWkIRPpgyyxs0gu1d4Nf37"
    "iEyB/PbxD08eMZ+OoNLEdM0BgtR8KxOcAVBNDE1+qVIQP12k0xR2kZVCUg7iBQ9Ty8QkcKVg3wqFxo37QJItgt/6vZhfueeSBczY"
    "t1PjD0y6F/8anYxft5MmKNqNRA5Mc4sVO2Jdbrm5dyzJs4Le+ocsgoUJ4jrrLsU4QREp/igmRifT+urqkuks673LLlyOYnFlD2Cw"
    "nM/EZ5Fmy7os3jeeMPC5dL6I9KA02QmTjJ3znis3vjg37pfP1ua9WtHtjPstd8V72Cb2ypl1xjXRqluut7xgO1oWf7D/usSb1f1U"
    "33I0PPQfrp/wTEZP79+ipzpOCuObhG7zia13W7pS7/b6Xx511p/+2FnvUC71atofjfgIbKlZMertq/2799V1TwgJw4PpHwxRWO8w"
    "v8v1+B1k24yv8237pmZt1yEhaLEDNx7VqsPPw0NHGcp9/JcEtkMmVfTg1719+VvpE8qw00J5dJTIkZMGRMu6jXwCVZw/DJycBHQQ"
    "FIE7Ir4CXGrHeonEx4MKrB8lhvUcGqX6IHMl27c4MHTCjrEW2Y0olJvcoWmTsaf6Vvn0yZMfnmTWGkWbzpReFTryzBnapwJfvy/l"
    "GsscdzzPnVw8v12zzjMcDa52R6Rz2zjpsx0oCULAACm5auiUv1KVuLi/ea2VuTc+6/Em1rJpH11vxEd9/cfp5SZBflMksvzunqBv"
    "qxKiSHS7tboqj9qNk7rIO53aJgd1HVHikh51V1i82nxWnyiDK3pKm+gxYUhyT+U3YoQo+dRW+ZAiDh49pv+VnN4Aa0m2cERYU8Qe"
    "TeLFjK6z+Z4EasjTVa3zUeexf0SHtk+MGfp8QUjL28+mXbo3KZfzm6fF09H6o2L90Zv1Hwv6o1j/sVyj2aDObZusuZgLSpoekm2L"
    "ZyXfX+34ugs32SoZcakt3FqTEXzmt8q/kLO+mQbNlyDbUStz9xm3V8ZqHudFR55wiZMLuiBlAods/PcaHP+8+2Dk+hfuftHMeE7H"
    "OxK6zoDUN3m27dD/b1gwCFQLmIds2ZIyDQTx66Z4ig0prxJCtomMY1o6D4h1GPeYvaIhVlbloqztgplQCHz+UNo33FrKoT2Ac7lx"
    "ZBDuSzr0XbqsS4dPzGfZ6IL57NCxXkdQYg1sqYxf1aCM1PMcG5X1RDcTc/hgPsvVhdCstvNmn8V1zA4HUbAFIzALSJenkjtmPBrA"
    "uZEJz0jOoVfgKmMpiHjzWUYwBqPZttaTsbimU2H8ekEaQVqCgyHhjYxP7aHnciTQ4b9Zv1d38EmW4zLQYo3nb0ma08b3iIvvcT1t"
    "K9Oj8oGZB9rm1JlYWrx/GN3AR/dryEXxjbqZ1swc5MKKmTWuV2zEFWZ4F9EapxlauKe/AhqO7prmDLXu5C0M+QgRH+nJXffJP8wZ"
    "5X9J8pYgBA/vMSBNefHi8oT0ymsE0dJHFsbWvHu86rJSQjuHa6uSooyIS1w4cNeRRBQQLOP55BaTxYWbJ0s4jTBhctb5aTR67Nv6"
    "0/T4e5IiRXXyw7cNBMbQjgGTjvksYwSVU0YqE1r/6fGkO+s9h/k4JLaInrP/J360hKVLA0TwXQs/vJ9t+fu8dE627N+Nlz7BxO+z"
    "nd/H369Jgonwydh/0vZdxnpTjtfhuEvwwxURgVF/lReP1+JGlGhwHGxpStr32S0YsYablo9UtufvbHJwfnAYPZYsNwrKIG+mk6l1"
    "tYqKbxc8E4QQUP25heN9Lfdm+/fjtaGABUgjsF6hYGs4vWaZsvbaNVd9HA5YTUuT9FECk2gTBBxmBi2iOLAFlwNDZVAZUUz5xRiY"
    "OWQatpcr5SiklJU+1RUVeE55umJdBdYQC4OXfhXm4S4wtECG8YBTma9Hl0V0Bfpi3irObWQ69Aks+9/TXBMCqu3GeIhpIdudDwXD"
    "29Tcjw8xLfRvgg+h1F6qtHeJEy+3ijURYt3iUh1t1sap6m2jWCOpN33LOjunPAuN+Vg826KTbLhRJ9ZQu39rrV9fXV/1q2soYK8v"
    "r93L9ve2uaR2YhdQ95EMN0UH0EWla5XiC/Z0hJjCZ1th/yDRA8+qLIyJEN4OpSJIh6hC+tzJsWEWeUY2cwxHxLFntlN0OJs5wyIK"
    "fRPmOPm0LDgE/kFy4LNuDqnLI10y7zlPzzKWogYFY9T1tIlq/eESreRyFq0/1FxFy3eBI8CaMwEvHKiotu0K/lBrSC/umwALnfY+"
    "FlGWtZYNe5fcJ9Jdd680ztO5E91aX+vCqL3uOqUt1IpGpURHjNm/rUXaa+8+Jp2TSgKpE+38Dcpx1LriPxE1fvxMFfq+HvEgrlWk"
    "qsTwnWr/vZotWCKodPRQCSHInnvurQa+OrEeLFebasNQhEGHFQU/VKqGiDBHE0U6DWMzA/Kminv3Ap0N7+Osf/7xeZcwucgW1j2R"
    "iu2QyGr94bxPUH+9DaZ44W8pW0NmMeyYW/WcR9eizcm2k0heS5QdtwUDzcv+ISxksYWTTZv6YMOfr4xHad94v9SMYKYrNVya2H9l"
    "lwOE2ehJhDsfRexf5Al6wbcTnH3IF8048BTLodQ3unFKWLHlVpJXmeW8dKg5EYdEJOXwUpi3I+VrIBv4Vb+UX3FGbURQ7nfHfdEy"
    "mXRK3iqe3pcx4r7ZO98Acj+KAA4RVK6PYjn6Iw5YzeQLCjuj6PRGp6skLVZkLe8eZzMGGZ+0eS5+zJsEyKSdY7RJ5dhX0YbJbWNo"
    "mZv3Q5lrOiAz9VMpyaA9zkaBTtVxBY1wir3pQq+VKQfs8TxtRpSDe8akkpsC5RgAJPGA/lJ/3kxZ6V9bNRDv8Relc4LeOCg8m0zu"
    "2VW4i5JinlVSyHLKNqcV9HtkwRLlXBrhEcC7G0XqMVfB1bgT4NJq3jJBHYIco0F9eTOf84U1HgDgJewvxs4Cs6maDKRLZYjMpQl1"
    "/dSywHhxPO5L6h4eEYVRdkcf3FOTfI8HxUCaPOkeyAD+FlLaX0CZUluukPdg5oDD+oczht2tgRaHr0NsVufhGlkn6KB0KHOpy+Dj"
    "lhxLx1enJWHpBZGCqRp90FLxiX7DWAY4ailX06Squ6Mx1+w8nXAq8XsW2FhxQile7Rd8DAtxM/F1DKe/ToDdOZzawzIN3CO9UHbG"
    "SeAdd2CmTogBtXjsAfM4W1BkpHjYnOP0sYoLEcvLAInrKz8EgETKdcqs4gP8Ii3JoydPMu0V3Nq4+DO9f4prmYtHmlv3Tc3AQNo9"
    "molpy0blHJJBY3ubWqPB/SvaXCn0yfrT9MmP/sFYfhypOVc88CKvDiwE1jWSGLpyFfrtbAPzVljHircvxr3moL1uOzjYOGcYjnSj"
    "ykWipW3AacgZHkrSPpYOTYZhehidM+huOkHbxl3omk0Qsr7+0A5jVTxics81JAMKSt1oXRoMTvcx3XDu2THY68qccrkGme+uDQgO"
    "/n4wQ8bIpukY9uKB9G+qAv72iyt4VlSOQ+Ko7U0eB1gQ8KouqlFUGhfCqJCeogq+NahGXmHDPs12pAs8b0yXFARbqfjRxFEWb7qX"
    "vJW7EjoQesiHlC7f4aXui33+I8WLBTl7LlyqOZEXSE5oUXtnby/OI9BeOd9Dwmd+SzlXzmEe4Y/WrcLvTJveE62V+5wkK04gagSt"
    "TYseZjnwHEXgiUiowswrEpznmA4e8yWWR+ofGbTbzp/MHedKn6ooiv7mIl9rsif137mdYUA7MsmTcDKLpfzRcjToDx7WhszJlwbL"
    "b8wtWRw2GHoCIVnxvPRMS1sFfLC61bnrmWPo42hdqxgnX0/mS9x5f7oIt/1S1AVYmYLX5lL0D7RIl52MZ+FGKa+cuF3ulJq/NeY9"
    "tRNeUf7U69OxLxAVIdkKxUXDll1FWfQH6YGKlnqvRiZfhB4QQHzbTVptlqQpoXLOEICJOnQEG3z4C8l67g4jfuJk4b8/O8dN2UQ3"
    "QbU025Xr28KyEP4wLhVB5/b2SyhvQdjhmkL5Zarh8ZCo/VUUWBevHhcaiZii3KM1N2aYfd/Vn9Gv7p180ZPNn93oIrzrgwassbCv"
    "wCemmxMmnfBWlMo+KF7uVdyi5HDGlCIXFe9IRkNIvPVq6Bj3hLw87UaUbl0mILAqaqYCvtaL930+h0gJDRvmaHjW11gzntuCtBpG"
    "zxw4RfCQZA2fI8FEYTCwHGtZyLW6wk/YIGgf7A81DQeCdYH8TTvgHaLecuHkVnpEWT5Jbp2bGFtLQgd9KEtcRs2upBk8oWMF3+Lx"
    "ZLWaIyFYQ7BxiHZCOoZWNtm4jVsIw+051TL3PEJw63VmF+MxFD20e1KeHlx/O5pJE6VgJmOleGJCCrzdxk8R70w7uey0blumv5ig"
    "8W/q1AC+VC6K1AlPQVkUL5TEZDCPxQMsu4xTr2l0eJcXOPd0N/JmiXJoRJqfpnTajnpiY/37q7fPP7x7//zFe/Z4f0PScVfz33L8"
    "aPKLlKJjUgRBV1C0fnqz18ar1wzZjV+I8LuYywf7LoaOTP6kZiQh8IqLcHo5VaaWz7t0kJ0qj97+lfDCJubv1y+eIxiPVI3VhGvd"
    "vegNbYHdv5o/3uq50Sextz3p/3rvZsBGOXOMJfieMAGe7z4L2ZiHzkC+Q5uCqOwwESZQ6R6k+NaZVTwoHYtmM0Can+OxiYhe+5tM"
    "ropbZ+1QVL+tJenTKcee0id+6sPHtgm/Gtc85dc80dc0vdc8o9d+Hq9lgTJ9oWyB0fEvOb62zMhykK35bmC51qIsBA1LnhosMJrw"
    "MIfTTUnPm3HUp9Un7//+vIpUQPIg9a7AyRmLyxsUGrXASiuHjjsobSIyvXKCvv1lmHPpC0oSOPeZv3BhKHUXxtm8y+quC6YdZewf"
    "SF9pSnvr2JhpNeYTx7F9/zMSvG/p8NDuPqO/s2uhPCOrSwc7XHM1knVmlfVNzHu8ZKJGAX8jZhtA+lpynNeKUFRyUh0INCdJG5I1"
    "j6Qs2sB0n5SLoMtpCOzyG3rIlTHQp8YRkN+tR01DoniuVXyvlBboMymPIPUI0ZmdtU0Nw6mEJcskODHHU2qHTf2MsaZ9FDxm0rmN"
    "+xeu2/CAk4zWNIDkQ3mRfOqd1pfEpX478YwDb5pO8UrgAzXP2nR0cXra77EnVUjCpp/sWKzqRu1hvIHkLlruCCWICFxFgwZSGDr+"
    "0Ihv38uFiKtRlH4WZc4eAdy9qFe42jQhhUvhLXTA+5cmJEU4DMP6cjpMx4oAJaLQa9+LnXzxbwAjpUcO2PyDVwOYi1Z/IDwBcTOW"
    "O7CaXyZnvY6uTxVUovHwF4W/Bq7EAONlJy6UjArudYknGd3QSkMjdOOcftWXvP7qXsqeoCoZsdc6z5wwWTukqJl/7LDDemv94UNS"
    "QPY6mHwwHlKGj9O/4GgZFpGO4/oTflg+tB59M8Ee2+Ky8ltZN5flzJZ2mUsj9jPWqKLjiJEXK/cMLo8StcKnpwzGyZhkMfZPjQ2N"
    "KoOMUfmKXk8mXI/ihOF7puZCDcwNJHfK4qqJPxjPh4MrX/srfeAwE2q1uqjwltAbuK0JSwJohsAIUa/acdtcfyssJ19ErhldgQcB"
    "+1kXF0/W9IF8SQv52t1FJgddgbrlknIQ0uHKgg6MSACN5YQ3WmXor2tw4fx9SeZvNo/CrXVoJ3yQcNgAXESzM0X6F24LIIgdgStq"
    "mFK+TaJ3C1kFM26dPIwaKCqnzpDu5jSamBXcEFXjbPBNHk1kiy1cUfm2+aBTxqKZfkl02f3+oEn0Mo9g1CgnZ7L7KGCEcvC5NdvQ"
    "RY8/yDSInIGnTBakhcFwPKw+YnlkR+/6lJB8URM3hIo/noPshrLsQCDpFqMV18Mr0jySbHEl9N8BOKbPoltGaCrt+St/tjmLu17I"
    "nGySrh8O9Z5POmVEBQ94XHX40jmrC1gYdCcOERpqYLL1UyWkXSd8+pOPASKXERlkM9Wu7IENzx10+EtcEZsRyi6FHYiuk+p6L8bl"
    "QALpmb2AMxRRVZtnryfi7IgvEonA9mNAPFmwiKw//Uvn0ZPHzjDycDNxb8SecHU6fenjVF+aVs/Hq6MyquxsPvb+kdv9qhU19wA+"
    "NUPepvxg+P5BmbxYhYXOKUGjfJFIHHYZ8fGl4iuZzxNaYN54SkC7SYhBwWAjgvKCfdEbMqT0eB6skOpj73fKBiM7eUynIQfJBqa3"
    "w7BOYVM5C1Y4+wb0g8S8ue48zawpRa/6804ZsdLHM3DvL4eX0vzp8FPfsKt0eJL7EGa0Ph0YsRxB2UYnVgbUSrj94p//+G8q9ekx"
    "MGsI8Wk+pI7h2W7vEyhxT/8gVRIg2DhV6PCyj5rbK5IyQU+TU05Qd17tRwNohU2840fj9udl51KlobaMDumPo8GJqOSGyBpMQGsN"
    "t98dIzwGCWRpmC6bqc9eSyLC1bO14TalekViMYJWef4LaUDlal2hhwgNqHgyK01bS4PTboXqaBKZWkEhycecOyd9OiXNX8fT8XjB"
    "/pN0maJ0QjZbwCnw4gLiC5vk6j49ZbGCtiiU9uQRQSWtFIKvfYvngWTjFNzoWqRIgVHRxHXCktBbIMTYazVhkuuhg1K4TkwSAsQs"
    "tdGCgMYAaawrORvvEWnVo0Hof13mLvUzeKrQW0qDh4WL/LZD8nKph6hry5BoYLx7BfAhWjwKGfuKjfpLEA7jM6SkvdsT1vcwltJY"
    "C9DW12LyiSVQ1hJAjA4KMfcRB7nOh3OE2zJaHc38CQlGTugedE78U2+BiuDQQ01xYdFKwK97B19ZwVkySLUzLK7ja9Pr6YaxXYzP"
    "xoA2cSOhyGcH6MmEVKgEHWHy7SduhHUrlNyAiPL2b/KpE7Db8cxOqkVtTyo7DZMqP7wWbtDB/DOSBjbi7bOVsLklflNUn05Cg5dJ"
    "a+auRYtEchZnz7t02JeZ/rkb/dKGIF3Klr1xty3XV3HvksoCa0J9+jTspt0pz3tjB5nPXheL+1Bu7+oN2Kstr6jYYL2jpmh3+A1+"
    "eBSVUf4V49ZzX0utpm39Gm5s19p3IUFaQlQa6tgdIV/RVeHL2oNoK8inYttwlKqh+ldjmLuEDLo+1tRVsnyUnYl0Vv3PseLJxcUF"
    "ytZ2M4Sw8SJTEXJB23PJSdbJ7lZniIdglcttdnj33FDavtdEzmf3heRYIssSlwdhoVuuvC+Z8mrICgmQwXAaABUGqmdUQAtH27N4"
    "Bi0h99kEfQGCIEIREP/Not7at0Y9yGtRXXt1sJnymTyI2W35Rv82yk3trO3OAJlWqDcEdOTPm6mf6BKduKADj7TJ7gj6rXLfa2+v"
    "jGtBcvfgZd3TijUDXNQ2uF38wOvkEolEWlz7IAspYroqVEdzligJ8spfoiDLTpDrRLblGLckU+f5BVQa2psBx0O4RaPfbQc8pfcz"
    "ORL0BKkoP/nawIAEWurt+XB05bo+4Z6HXSQ1LTGH9e1ItWiSeKLobCenjg3O56+78/BKBTMWn26cWbd5vPWDeOxIBbIJnhy6FuQT"
    "H12V2/pnshzLbIGg4TDLGINeJNlhlIUlAWcJ9le4zwad7K4Lgvu62khpwaxRb0gqkj6rSnbUTa9iaF7Qznbs2leZxL2quKixGgPH"
    "agTu2Rl5zwrHUjB3qdwYRc9I5QQ1jis6/GHz+UZ6D0D4JTj78hW57JD4ZnrTJY9Ro2MIlmdyEV01fx7zadamj4/onf7uHkXBPTzq"
    "g4tzAphMRRJ0I5FIzmr4vA28ujMmuykB8fJ87kZk2zZUMcwUjs3//a/XG5xFLEPzzkxGs2hD8eiy+4n/DNx827o9Hch+zeC5TFkC"
    "ejWtvFFHZ2h3NutSru/ZhDTJtAMxox3I2q1FISpOSpRo/0O95o829A7fINtea8Nd2uTc5twcw1KdWNi/XNDDcFpGuO+Jf6IfaYJL"
    "Y8aZ2qwDXchAy+xfzA20DPFRrE8jXQmTXrz10JT2ZabyPKiMVyCykHmXuU3nNG6aM/MEUZkbMnDEbIvl3tg3Fn04yP23cuGLsSWm"
    "N8DG8GJ6Tan4Rhi5nKXyGprLZm1Tc2cDqKwf99Kw/ZOxcy2MTKPfYlkyJPokkKUTs0acNStMQuMpOJKyURBW7rjHoUHBjQoJJ33a"
    "rthVzu7MHgS2Pzg95Qb/u6LGIvZerhmTKWBYKZC8f+WtZqHEXFzMPpxzuGTw+67U9yzy/bZO8Jwjkw0h4gLG3dPtoZmEYqN5U/im"
    "Oufh8ybc2Z7bjA1OdpG34DdMphQbs2+duKvuHRcdiDvXpsFytjo/xV+f7+iPHBBKvvl4PN4Of9sh5ffA2omrJ5MXtrbADc6DCelh"
    "ar90fP60im8pl6doms9TxMmzZlPd9NkQAuLFX03NcW61/G5GyJv+FmeLdrPOitlGVOXUpMUgsGLGYRg9jdmuEMMV8ldzRahG8+eQ"
    "yoq50Vh3ZrVB4D5eQ3FOOljhWmkOSfG3klPyBTvUkTPm/TSZkOfuOBZUI/QujpSn2l1L3Ku6LdAGFdxGf5cYxtBrFQWT4HknQZZv"
    "dvfEvM4PJIrDKlu2vPp6R30Nvc6m9MWdeLflxbsykr/ApzD54y+OfC9uPV+gL7zheOEEo4BZJXGoRPJbVr4FP7nI65MHah6wlNmy"
    "xY0rp31s/Dl3wl+VVcUlfqNGyJGPDkKLUc3igcvV8k8ugU3gtaBsCPJqUJSUJ0lNkbcuSvED66yox73ax75fk6Feu8Fc24m51sF8"
    "nxtNoptzYUhBiyR7zEUfTX3EEYgGvfOLuCKoDoObUR3sWgfAnxYPhQiK38WfJyMeMMNt1iOZ8tXUkLVTYIuxAKsuBNlWVugWQQuB"
    "rEp2kzRYYc+n02G/ocWBCsp0gY7SNStclzwjY+iZf8TgWmQdxQnpUOZpMVWXf/rcBbPKIbj/AQFLmQJWDZDibI0L8OsquLZrhjm2"
    "LPL71jH5OiHfgjjwFC/f/VJIOnPwJUB1QC++tPEvSaQ0j9P5Nv0CC4T/AgR0+7v/BztcuTkJNwoA"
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

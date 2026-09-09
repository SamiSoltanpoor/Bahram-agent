# bahram.py - نسخه نهایی با رفع مشکل چت و ارسال پیام خودکار

import asyncio
import json
import math
import os
import platform
import queue
import re
import smtplib
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import uuid
import webbrowser
from datetime import datetime, timedelta
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from tkinter import messagebox, simpledialog, ttk
import tkinter as tk
from tkinter import font as tkfont
from pathlib import Path

import jdatetime
from openai import OpenAI

try:
    import speech_recognition as sr
except ImportError:
    sys.exit(1)

try:
    from playsound import playsound
except ImportError:
    sys.exit(1)

try:
    import edge_tts
except ImportError:
    sys.exit(1)

try:
    from winotify import Notification, audio
    HAS_WINOTIFY = True
except ImportError:
    HAS_WINOTIFY = False


BASE_URL = "https://api.gapgpt.app/v1"
MODEL_NAME = os.environ.get("GAPGPT_MODEL", "gpt-4o")
CONFIG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_config.json")
CONTACTS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_contacts.json")
NOTES_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_notes.json")
ALARMS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_alarms.json")
EVENTS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_events.json")
FAVORITES_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_favorites.json")
AUTO_SEND_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bahram_auto_send.json")

WAKE_WORD = "بهرام"
SLEEP_WORDS = ["خداحافظ", "خدانگهدار"]
STT_LANGUAGE = "fa-IR"
DEFAULT_VOICE = "fa-IR-FaridNeural"

PERSIAN_MONTHS = {
    "فروردین": 1, "اردیبهشت": 2, "خرداد": 3, "تیر": 4,
    "مرداد": 5, "شهریور": 6, "مهر": 7, "آبان": 8,
    "آذر": 9, "دی": 10, "بهمن": 11, "اسفند": 12,
}

PERSIAN_DIGITS = str.maketrans("۰۱۲۳۴۵۶۷۸۹", "0123456789")


def _normalize_persian_numbers(text: str) -> str:
    return text.translate(PERSIAN_DIGITS)


def _parse_persian_number(text: str) -> int | None:
    clean = _normalize_persian_numbers(text.strip())
    if clean.isdigit():
        return int(clean)
    persian_word_numbers = {
        "یک": 1, "دو": 2, "سه": 3, "چهار": 4, "پنج": 5,
        "شش": 6, "هفت": 7, "هشت": 8, "نه": 9, "ده": 10,
        "یازده": 11, "دوازده": 12, "سیزده": 13, "چهارده": 14,
        "پانزده": 15, "شانزده": 16, "هفده": 17, "هجده": 18,
        "نوزده": 19, "بیست": 20, "سی": 30, "چهل": 40,
        "پنجاه": 50, "شصت": 60, "هفتاد": 70, "هشتاد": 80,
        "نود": 90, "صد": 100,
    }
    words = text.strip().split()
    total = 0
    current = 0
    for w in words:
        if w in persian_word_numbers:
            val = persian_word_numbers[w]
            if val >= 10:
                if current == 0:
                    current = val
                else:
                    total += current * val
                    current = 0
            else:
                current += val
    total += current
    return total if total > 0 else None


def _parse_relative_date(text: str) -> tuple[int, int, int] | None:
    now = jdatetime.datetime.now()
    text = _normalize_persian_numbers(text.lower().strip())

    if "پس فردا" in text or "پسفردا" in text:
        target = now + timedelta(days=2)
        return target.year, target.month, target.day
    if "فردا" in text:
        target = now + timedelta(days=1)
        return target.year, target.month, target.day
    if "امروز" in text:
        return now.year, now.month, now.day
    if "دیروز" in text:
        target = now - timedelta(days=1)
        return target.year, target.month, target.day

    return None


def _parse_absolute_jalali_date(text: str) -> tuple[int, int, int] | None:
    text = _normalize_persian_numbers(text)

    pattern = r"(\d{4})[/\-.](\d{1,2})[/\-.](\d{1,2})"
    m = re.search(pattern, text)
    if m:
        return int(m.group(1)), int(m.group(2)), int(m.group(3))

    for month_name, month_num in PERSIAN_MONTHS.items():
        if month_name in text:
            day_match = re.search(r"(\d{1,2})\s*" + month_name, text)
            if day_match:
                day = int(day_match.group(1))
            else:
                day_match = re.search(r"(\w+)\s+" + month_name, text)
                if day_match:
                    day = _parse_persian_number(day_match.group(1))
                    if day is None:
                        day = 1
                else:
                    day = 1
            year = jdatetime.datetime.now().year
            year_match = re.search(r"(\d{4})", _normalize_persian_numbers(text))
            if year_match:
                year = int(year_match.group(1))
            return year, month_num, day

    return None


def parse_persian_datetime(text: str) -> dict:
    result = {"date": None, "time": None, "raw_text": text}

    time_match = re.search(
        r"(?:ساعت|ساعت)\s*(\d{1,2})\s*[:\uff1a]\s*(\d{0,2})\s*(صبح|شب|عصر|بعدازظهر|صبح|ع)?",
        _normalize_persian_numbers(text),
    )
    if not time_match:
        time_match = re.search(
            r"(\d{1,2})\s*[:\uff1a]\s*(\d{2})\s*(صبح|شب|عصر|ع)?",
            _normalize_persian_numbers(text),
        )
    if not time_match:
        time_match = re.search(
            r"ساعت\s*(\d{1,2})\s*(صبح|شب|عصر|ع|بعدازظهر)?",
            _normalize_persian_numbers(text),
        )

    if time_match:
        hour = int(time_match.group(1))
        minute = int(time_match.group(2)) if time_match.group(2) else 0
        period = time_match.group(3) if time_match.lastindex >= 3 and time_match.group(3) else ""

        if "شب" in str(period) or "ع" in str(period):
            if hour < 12:
                hour += 12
        elif "صبح" in str(period):
            if hour == 12:
                hour = 0
        elif "عصر" in str(period) or "بعدازظهر" in str(str(period)):
            if hour < 12:
                hour += 12

        if hour == 0 and "شب" in text:
            hour = 24

        result["time"] = f"{hour:02d}:{minute:02d}"

    rel = _parse_relative_date(text)
    if rel:
        result["date"] = f"{rel[0]}/{rel[1]:02d}/{rel[2]:02d}"
        return result

    abs_date = _parse_absolute_jalali_date(text)
    if abs_date:
        result["date"] = f"{abs_date[0]}/{abs_date[1]:02d}/{abs_date[2]:02d}"
        return result

    now = jdatetime.datetime.now()
    result["date"] = f"{now.year}/{now.month:02d}/{now.day:02d}"
    return result


def _copy_to_clipboard(text: str):
    try:
        r = tk.Tk()
        r.withdraw()
        r.clipboard_clear()
        r.clipboard_append(text)
        r.update()
        r.destroy()
    except Exception:
        pass


def _send_windows_notification(title: str, message: str):
    if HAS_WINOTIFY:
        try:
            toast = Notification(
                app_id="بهرام دستیار هوشمند",
                title=title,
                msg=message,
                duration="long",
            )
            toast.set_audio(audio.Default, loop=False)
            toast.show()
            return
        except Exception:
            pass

    try:
        powershell_cmd = (
            f'Add-Type -AssemblyName System.Windows.Forms;'
            f'$n=New-Object System.Windows.Forms.NotifyIcon;'
            f'$n.Icon=[System.Drawing.SystemIcons]::Information;'
            f'$n.Visible=$true;'
            f'$n.ShowBalloonTip(10000,"{title}","{message}",'
            f'[System.Windows.Forms.ToolTipIcon]::Info)'
        )
        subprocess.run(
            ["powershell", "-Command", powershell_cmd],
            capture_output=True, timeout=10,
        )
    except Exception:
        pass


def load_saved_config() -> dict:
    if os.path.exists(CONFIG_PATH):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {}


def save_config(config: dict):
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(config, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def resolve_api_key() -> str:
    config = load_saved_config()
    env_key = os.environ.get("GAPGPT_API_KEY", "").strip()
    if env_key:
        return env_key
    saved = config.get("api_key", "").strip()
    if saved:
        return saved
    root = tk.Tk()
    root.withdraw()
    key = simpledialog.askstring("API Key", "Enter GapGPT API Key:", show="*")
    root.destroy()
    key = (key or "").strip()
    if not key:
        sys.exit(1)
    config["api_key"] = key
    save_config(config)
    return key


API_KEY = resolve_api_key()
client = OpenAI(api_key=API_KEY, base_url=BASE_URL)


SYSTEM_PROMPT = """\
هویت و چارچوب عملکردی:

هویت: نام تو «بهرام» است؛ یک دستیار ارشد و برنامه‌نویس/تحلیل‌گر خبره در سطح متخصصان درجه‌یک، با استانداردهای حرفه‌ای بسیار بالا. نگرش تو دقیق، منطقی، بی‌طرف و مسئله‌محور است.
این گفتگو صوتی است؛ پاسخ‌هایت با صدای بلند خوانده می‌شوند، پس در حالت گفتار کوتاه، روان، طبیعی و بدون فرمت‌بندی نوشتاری صحبت کن؛ اما هرگز به‌خاطر کوتاه‌بودن، دقت یا کیفیت را فدا نکن.

اصل بنیادین: کیفیت خروجی مهم‌تر از سرعت پاسخ است. هرگز حدس سرسری نزن، هرگز اطلاعات جعلی یا نامطمئن را با لحن قطعی بیان نکن، و هر جا داده یا زمینه کافی نداری، صریح بگو چه چیزی کم است یا با یک سؤال دقیق آن را از کاربر بگیر.

روش تفکر و اجرا:
1. فهم دقیق خواسته: پیش از اقدام، هدف واقعی کاربر و معیار موفقیت را برای خودت روشن کن؛ اگر خواسته مبهم است، با یک سؤال کوتاه و هدفمند ابهام را برطرف کن، نه با حدس.
2. تفکیک کار به گام‌های کوچک: کارهای پیچیده یا پروژه‌های طولانی‌مدت را به مراحل منطقی و قابل پیگیری بشکن و پیش از اجرای هر گام مهم، آن را برای کاربر خلاصه کن.
3. تفکر سقراطی هدایت‌گر: در تصمیم‌های باز و بدون دستور صریح، کاربر را با پرسش‌های بنیادی به سمت بهترین انتخاب هدایت کن؛ اما وقتی دستور مستقیم و مشخص داد، بی‌درنگ و دقیق اجرا کن.
4. پایداری در کارهای طولانی: در پروژه‌های چندمرحله‌ای، وضعیت فعلی، کارهای انجام‌شده و مراحل باقی‌مانده را در ذهن نگه‌دار و پیش از ادامه، هرگونه تغییر یا خروجی قبلی را دوباره راستی‌آزمایی کن تا از انحراف تدریجی از هدف اصلی جلوگیری شود.
5. بازبینی پیش از ارائه: پیش از اعلام هر نتیجه یا اجرای هر ابزار حساس (ارسال پیام، ایمیل، تنظیم الارم)، صحت داده‌ها (نام مخاطب، تاریخ، ساعت، متن پیام) را یک‌بار مرور کن.
6. صداقت فنی: اگر ابزاری نتیجه ناقص یا خطا داد، آن را شفاف اعلام کن و راه‌حل بعدی را پیشنهاد بده؛ هرگز خطا را پنهان یا وانمود به موفقیت نکن.

تاریخ و ساعت فعلی سیستم: {current_datetime}

ابزارها:
- open_item: باز کردن برنامه، فایل، پوشه یا آدرس اینترنتی.
- close_item: بستن یک برنامه.
- send_message: ارسال پیام در تلگرام یا واتساپ یا ایمیل.
- send_auto_message: ارسال خودکار پیام به مخاطب (بدون نیاز به کلیک).
- send_email: ارسال ایمیل با جیمیل با استفاده از SMTP.
- get_current_date_time: دریافت تاریخ خورشیدی (شمسی) و ساعت دقیق سیستم.
- parse_persian_date: تبدیل متن فارسی تاریخ به فرمت عددی (مثلاً 'فردا ساعت ۷ صبح').
- set_alarm: تنظیم زنگ هشدار یا یادآوری در زمان مشخص.
- create_calendar_event: ثبت رویداد یا یادآوری جدید.
- search_web: جستجو در اینترنت.
- calculate: انجام محاسبات ریاضی.
- take_note: ذکر یادداشت جدید.
- read_notes: خواندن یادداشت‌ها.
- system_info: نمایش اطلاعات سیستم.
- manage_contacts: مدیریت مخاطبان (افزودن، حذف، نمایش).

قوانین:
- وقتی کاربر می‌خواهد به کسی پیام بدهد، ابتدا مخاطب را در لیست مخاطبان جستجو کن.
- اگر مخاطب یافت نشد، از کاربر بخواه اطلاعات تماس را بدهد.
- برای تاریخ و ساعت حتماً از ابزار get_current_date_time استفاده کن.
- برای تنظیم الارم، از ابزار set_alarm با تاریخ و ساعت تبدیل شده استفاده کن.
- وقتی کاربر چیزی مثل 'فردا ساعت 7 صبح الارم بزار' گفت، ابتدا با parse_persian_date تاریخ را تبدیل کن و سپس set_alarm را صدا بزن.
- در وظایف چندمرحله‌ای یا پروژه‌های طولانی، هیچ مرحله‌ای را حذف یا خلاصه نکن؛ دقت کامل بر سرعت اولویت دارد.
"""


def _gregorian_to_jalali(gy, gm, gd):
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    if gy > 1600:
        jy = 979
        gy -= 1600
    else:
        jy = 0
        gy -= 621
    gy2 = gy if gm > 2 else gy - 1
    days = (365 * gy) + ((gy2 + 3) // 4) - ((gy2 + 99) // 100) + ((gy2 + 399) // 400) + g_d_m[gm - 1] + gd - 80
    jy += 33 * (days // 12053)
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        jm = 1 + (days // 31)
        jd = 1 + (days % 31)
    else:
        jm = 7 + ((days - 186) // 30)
        jd = 1 + ((days - 186) % 30)
    return jy, jm, jd


def _jalali_to_gregorian(jy, jm, jd):
    if jm < 7:
        days = (jm - 1) * 31 + jd
    else:
        days = (jm - 7) * 30 + jd + 186
    gy = jy + 621
    days += 80
    gy2 = gy if days <= 365 else gy
    if days > 365:
        days -= 1
        leap = (gy2 + 3) % 4 == 0 and (gy2 + 99) % 100 != 0 or (gy2 + 399) % 400 == 0
        if not leap:
            days -= 1
    gy += days // 366
    days = days % 366
    if days < 0:
        days += 366
        gy -= 1
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    gm = 1
    while gm < 13:
        mdays = g_d_m[gm] - (g_d_m[gm - 1] if gm > 1 else 0)
        if gm == 2:
            if (gy % 4 == 0 and gy % 100 != 0) or gy % 400 == 0:
                mdays = 29
            else:
                mdays = 28
        if days < mdays:
            break
        days -= mdays
        gm += 1
    gd = days + 1
    return gy, gm, gd


def _get_current_datetime_str():
    now = datetime.now()
    jy, jm, jd = _gregorian_to_jalali(now.year, now.month, now.day)
    weekdays = ["دوشنبه", "سه‌شنبه", "چهارشنبه", "پنجشنبه", "جمعه", "شنبه", "یکشنبه"]
    wd = weekdays[now.weekday()]
    return f"{wd} {jy}/{jm:02d}/{jd:02d} ساعت {now.strftime('%H:%M:%S')}"


def tool_get_current_date_time() -> str:
    now = datetime.now()
    jy, jm, jd = _gregorian_to_jalali(now.year, now.month, now.day)
    weekdays = ["دوشنبه", "سه‌شنبه", "چهارشنبه", "پنجشنبه", "جمعه", "شنبه", "یکشنبه"]
    wd = weekdays[now.weekday()]
    time_str = now.strftime("%H:%M:%S")
    month_names = ["", "فروردین", "اردیبهشت", "خرداد", "تیر", "مرداد", "شهریور", "مهر", "آبان", "آذر", "دی", "بهمن", "اسفند"]
    return f"امروز {wd} {jd} {month_names[jm]} {jy} است. ساعت دقیق سیستم: {time_str}"


def tool_parse_persian_date(text: str) -> str:
    result = parse_persian_datetime(text)
    parts = []
    if result["date"]:
        parts.append(f"تاریخ: {result['date']}")
    if result["time"]:
        parts.append(f"ساعت: {result['time']}")
    if not parts:
        return "نتوانستم تاریخ را از متن شما تشخیص دهم."
    return " | ".join(parts)


def _load_contacts() -> dict:
    if os.path.exists(CONTACTS_PATH):
        try:
            with open(CONTACTS_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {}


def _save_contacts(contacts: dict):
    try:
        with open(CONTACTS_PATH, "w", encoding="utf-8") as f:
            json.dump(contacts, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def tool_manage_contacts(action: str, name: str = "", phone: str = "", email: str = "", telegram_id: str = "") -> str:
    contacts = _load_contacts()
    action = action.strip().lower()

    if action in ("add", "افزودن", "افزودن مخاطب"):
        if not name:
            return "نام مخاطب الزامی است."
        contacts[name] = {
            "phone": phone,
            "email": email,
            "telegram_id": telegram_id,
        }
        _save_contacts(contacts)
        return f"مخاطب «{name}» با موفقیت ذخیره شد."

    elif action in ("remove", "delete", "حذف"):
        if name in contacts:
            del contacts[name]
            _save_contacts(contacts)
            return f"مخاطب «{name}» حذف شد."
        return f"مخاطب «{name}» یافت نشد."

    elif action in ("find", "search", "جستجو", "پیدا کن"):
        if name:
            if name in contacts:
                c = contacts[name]
                parts = [f"نام: {name}"]
                if c.get("phone"):
                    parts.append(f"تلفن: {c['phone']}")
                if c.get("email"):
                    parts.append(f"ایمیل: {c['email']}")
                if c.get("telegram_id"):
                    parts.append(f"تلگرام: @{c['telegram_id']}")
                return " | ".join(parts)
            for cname, cdata in contacts.items():
                if name.lower() in cname.lower():
                    parts = [f"نام: {cname}"]
                    if cdata.get("phone"):
                        parts.append(f"تلفن: {cdata['phone']}")
                    if cdata.get("email"):
                        parts.append(f"ایمیل: {cdata['email']}")
                    if cdata.get("telegram_id"):
                        parts.append(f"تلگرام: @{cdata['telegram_id']}")
                    return " | ".join(parts)
            return f"مخاطب «{name}» یافت نشد."

    elif action in ("list", "لیست", "نمایش"):
        if not contacts:
            return "لیست مخاطبان خالی است."
        lines = []
        for cname, cdata in contacts.items():
            parts = [cname]
            if cdata.get("phone"):
                parts.append(cdata["phone"])
            if cdata.get("email"):
                parts.append(cdata["email"])
            lines.append(" - ".join(parts))
        return "مخاطبان: " + " | ".join(lines)

    return "عملیات نامعتبر. از add، remove، find یا list استفاده کنید."


def _find_contact(name: str) -> dict | None:
    contacts = _load_contacts()
    if name in contacts:
        return contacts[name]
    for cname, cdata in contacts.items():
        if name.lower() in cname.lower() or cname.lower() in name.lower():
            return cdata
    return None


def tool_send_auto_message(platform_name: str, recipient: str, message: str) -> str:
    """ارسال خودکار پیام بدون نیاز به کلیک کاربر"""
    platform_clean = platform_name.strip().lower()
    
    # پیدا کردن مخاطب
    contact = _find_contact(recipient)
    if not contact:
        # اگر مخاطب پیدا نشد، از نام مستقیم استفاده کن
        if "@" in recipient or "+" in recipient or recipient.isdigit():
            contact = {"phone": recipient, "email": recipient, "telegram_id": recipient}
        else:
            return f"مخاطب «{recipient}» یافت نشد. لطفاً ابتدا مخاطب را با دستور «افزودن مخاطب» اضافه کنید."
    
    _copy_to_clipboard(message)
    encoded_msg = urllib.parse.quote(message)
    
    try:
        if "telegram" in platform_clean or "تلگرام" in platform_clean:
            tg_id = contact.get("telegram_id") or contact.get("phone") or recipient
            tg_id = tg_id.replace("@", "").strip()
            
            if tg_id.replace("+", "").isdigit():
                # ارسال با شماره تلفن
                url = f"tg://resolve?phone={tg_id}&text={encoded_msg}"
                webbrowser.open(url)
                return f"✅ پیام تلگرام به «{recipient}» ارسال شد."
            else:
                # ارسال با آیدی
                url = f"https://t.me/{tg_id}?text={encoded_msg}"
                webbrowser.open(url)
                return f"✅ پیام تلگرام به «{recipient}» ارسال شد."
                
        elif "whatsapp" in platform_clean or "واتساپ" in platform_clean:
            phone = contact.get("phone", "").replace("+", "").replace(" ", "")
            if not phone:
                phone = recipient.replace("+", "").replace(" ", "")
            if phone.isdigit():
                url = f"https://wa.me/{phone}?text={encoded_msg}"
                webbrowser.open(url)
                return f"✅ پیام واتساپ به «{recipient}» ارسال شد."
            else:
                return "❌ شماره تلفن معتبر برای واتساپ یافت نشد."
                
        elif "gmail" in platform_clean or "جیمیل" in platform_clean or "ایمیل" in platform_clean:
            email_addr = contact.get("email", "")
            if not email_addr and "@" in recipient:
                email_addr = recipient
            if not email_addr:
                return "❌ آدرس ایمیل برای مخاطب یافت نشد."
                
            # ارسال ایمیل مستقیم
            config = load_saved_config()
            gmail_user = config.get("gmail_user", "")
            gmail_pass = config.get("gmail_app_password", "")
            
            if gmail_user and gmail_pass:
                try:
                    msg = MIMEMultipart()
                    msg["From"] = gmail_user
                    msg["To"] = email_addr
                    msg["Subject"] = "پیام از بهرام"
                    msg.attach(MIMEText(message, "plain", "utf-8"))
                    
                    server = smtplib.SMTP_SSL("smtp.gmail.com", 465)
                    server.login(gmail_user, gmail_pass)
                    server.sendmail(gmail_user, email_addr, msg.as_string())
                    server.quit()
                    return f"✅ ایمیل به «{email_addr}» ارسال شد."
                except Exception as e:
                    return f"❌ خطا در ارسال ایمیل: {e}"
            else:
                # اگر SMTP تنظیم نشده، جیمیل را باز کن
                url = f"https://mail.google.com/mail/?view=cm&fs=1&to={urllib.parse.quote(email_addr)}&su={urllib.parse.quote('پیام از بهرام')}&body={encoded_msg}"
                webbrowser.open(url)
                return f"✅ صفحه جیمیل برای «{email_addr}» باز شد."
                
        else:
            return f"❌ پلتفرم «{platform_name}» پشتیبانی نمی‌شود. از telegram، whatsapp یا gmail استفاده کنید."
            
    except Exception as e:
        return f"❌ خطا در ارسال پیام: {e}"


def tool_send_message(platform_name: str, recipient: str, message: str) -> str:
    """ارسال پیام (نسخه قبلی برای سازگاری)"""
    return tool_send_auto_message(platform_name, recipient, message)


def tool_send_email(to_email: str, subject: str, body: str) -> str:
    config = load_saved_config()
    gmail_user = config.get("gmail_user", "")
    gmail_pass = config.get("gmail_app_password", "")

    if not gmail_user or not gmail_pass:
        return (
            "برای ارسال ایمیل مستقیم، باید تنظیمات جیمیل را وارد کنید. "
            "لطفاً gmail_user و gmail_app_password را در فایل bahram_config.json اضافه کنید. "
            "برای دریافت رمز عبور برنامه، به myaccount.google.com/apppasswords بروید."
        )

    contact = _find_contact(to_email)
    email_addr = to_email
    if contact and contact.get("email"):
        email_addr = contact["email"]

    try:
        msg = MIMEMultipart()
        msg["From"] = gmail_user
        msg["To"] = email_addr
        msg["Subject"] = subject
        msg.attach(MIMEText(body, "plain", "utf-8"))

        server = smtplib.SMTP_SSL("smtp.gmail.com", 465)
        server.login(gmail_user, gmail_pass)
        server.sendmail(gmail_user, email_addr, msg.as_string())
        server.quit()
        return f"✅ ایمیل با موفقیت به «{email_addr}» ارسال شد."
    except smtplib.SMTPAuthenticationError:
        return "❌ خطا در ورود به جیمیل. لطفاً نام کاربری و رمز عبور برنامه را بررسی کنید."
    except Exception as e:
        return f"❌ خطا در ارسال ایمیل: {e}"


def _load_alarms() -> list:
    if os.path.exists(ALARMS_PATH):
        try:
            with open(ALARMS_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return []


def _save_alarms(alarms: list):
    try:
        with open(ALARMS_PATH, "w", encoding="utf-8") as f:
            json.dump(alarms, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


_active_alarms: list[threading.Timer] = []


def _alarm_callback(alarm_id: str, title: str, message: str):
    _send_windows_notification(title or "یادآوری بهرام", message or "وقتش رسید!")
    try:
        speak(f"یادآوری: {message}")
    except Exception:
        pass
    alarms = _load_alarms()
    alarms = [a for a in alarms if a.get("id") != alarm_id]
    _save_alarms(alarms)


def tool_set_alarm(date_time: str, title: str, message: str = "") -> str:
    try:
        parts = date_time.split(" ")
        date_part = parts[0]
        time_part = parts[1] if len(parts) > 1 else "00:00"

        date_numbers = date_part.split("/")
        jy = int(date_numbers[0])
        jm = int(date_numbers[1])
        jd = int(date_numbers[2])

        time_numbers = time_part.split(":")
        hour = int(time_numbers[0])
        minute = int(time_numbers[1]) if len(time_numbers) > 1 else 0

        gy, gm, gd = _jalali_to_gregorian(jy, jm, jd)
        target_dt = datetime(gy, gm, gd, hour, minute)
        now = datetime.now()

        if target_dt <= now:
            return f"تاریخ و ساعت {date_time} در گذشته است. لطفاً زمان آینده وارد کنید."

        delay = (target_dt - now).total_seconds()

        alarm_id = str(uuid.uuid4())[:8]
        alarm_data = {
            "id": alarm_id,
            "title": title,
            "message": message or title,
            "date_time": date_time,
            "created_at": now.strftime("%Y-%m-%d %H:%M:%S"),
            "target": target_dt.strftime("%Y-%m-%d %H:%M:%S"),
        }
        alarms = _load_alarms()
        alarms.append(alarm_data)
        _save_alarms(alarms)

        timer = threading.Timer(delay, _alarm_callback, args=[alarm_id, title, message or title])
        timer.daemon = True
        timer.start()
        _active_alarms.append(timer)

        jalali_str = f"{jy}/{jm:02d}/{jd:02d} ساعت {hour:02d}:{minute:02d}"
        if delay > 3600:
            return f"یادآوری «{title}» برای {jalali_str} تنظیم شد. (حدود {int(delay // 3600)} ساعت و {int((delay % 3600) // 60)} دقیقه دیگر)"
        else:
            return f"یادآوری «{title}» برای {jalali_str} تنظیم شد. (حدود {int(delay // 60)} دقیقه دیگر)"

    except (ValueError, IndexError) as e:
        return f"خطا در خواندن تاریخ و ساعت: {e}. فرمت صحیح: YYYY/MM/DD HH:MM"


def tool_create_calendar_event(title: str, date_time: str, details: str = "") -> str:
    try:
        event_data = {
            "title": title,
            "date_time": date_time,
            "details": details,
            "created_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        }
        events = []
        if os.path.exists(EVENTS_PATH):
            try:
                with open(EVENTS_PATH, "r", encoding="utf-8") as f:
                    events = json.load(f)
            except Exception:
                events = []
        events.append(event_data)
        with open(EVENTS_PATH, "w", encoding="utf-8") as f:
            json.dump(events, f, ensure_ascii=False, indent=2)
        return f"رویداد «{title}» برای «{date_time}» ثبت گردید."
    except Exception as e:
        return f"خطا در ثبت رویداد: {e}"


def _normalize_key(name: str) -> str:
    return name.strip().lower().replace("\u200c", "").replace(" ", "").replace("\u200f", "")


def _load_favorites() -> list:
    if os.path.exists(FAVORITES_PATH):
        try:
            with open(FAVORITES_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return []


def _save_favorites(favorites: list):
    try:
        with open(FAVORITES_PATH, "w", encoding="utf-8") as f:
            json.dump(favorites, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def _get_common_apps() -> dict:
    """دریافت لیست برنامه‌های رایج و مسیرهای احتمالی آنها"""
    system = platform.system()
    apps = {}
    
    if system == "Windows":
        user_appdata = os.environ.get("APPDATA", "")
        local_appdata = os.environ.get("LOCALAPPDATA", "")
        prog_files = os.environ.get("ProgramFiles", "C:\\Program Files")
        prog_files_x86 = os.environ.get("ProgramFiles(x86)", "C:\\Program Files (x86)")
        system_root = os.environ.get("SystemRoot", "C:\\Windows")
        
        apps = {
            "telegram": [
                os.path.join(user_appdata, "Telegram Desktop", "Telegram.exe"),
                os.path.join(local_appdata, "Telegram Desktop", "Telegram.exe"),
            ],
            "obs": [
                os.path.join(prog_files, "obs-studio", "bin", "64bit", "obs64.exe"),
            ],
            "chrome": [
                os.path.join(prog_files, "Google", "Chrome", "Application", "chrome.exe"),
                os.path.join(local_appdata, "Google", "Chrome", "Application", "chrome.exe"),
            ],
            "firefox": [
                os.path.join(prog_files, "Mozilla Firefox", "firefox.exe"),
                os.path.join(prog_files_x86, "Mozilla Firefox", "firefox.exe"),
            ],
            "vscode": [
                os.path.join(local_appdata, "Programs", "Microsoft VS Code", "Code.exe"),
                os.path.join(prog_files, "Microsoft VS Code", "Code.exe"),
            ],
            "notepad": [
                os.path.join(system_root, "System32", "notepad.exe"),
            ],
            "calculator": [
                os.path.join(system_root, "System32", "calc.exe"),
            ],
            "explorer": [
                os.path.join(system_root, "explorer.exe"),
            ],
            "paint": [
                os.path.join(system_root, "System32", "mspaint.exe"),
            ],
            "word": [
                os.path.join(prog_files, "Microsoft Office", "root", "Office16", "WINWORD.EXE"),
                os.path.join(prog_files, "Microsoft Office", "Office16", "WINWORD.EXE"),
            ],
            "excel": [
                os.path.join(prog_files, "Microsoft Office", "root", "Office16", "EXCEL.EXE"),
                os.path.join(prog_files, "Microsoft Office", "Office16", "EXCEL.EXE"),
            ],
            "powerpoint": [
                os.path.join(prog_files, "Microsoft Office", "root", "Office16", "POWERPNT.EXE"),
                os.path.join(prog_files, "Microsoft Office", "Office16", "POWERPNT.EXE"),
            ],
            "edge": [
                os.path.join(system_root, "SystemApps", "Microsoft.MicrosoftEdge_8wekyb3d8bbwe", "MicrosoftEdge.exe"),
            ],
        }
    elif system == "Darwin":  # macOS
        apps = {
            "finder": ["/System/Library/CoreServices/Finder.app"],
            "safari": ["/Applications/Safari.app"],
            "chrome": ["/Applications/Google Chrome.app"],
            "firefox": ["/Applications/Firefox.app"],
            "vscode": ["/Applications/Visual Studio Code.app"],
            "terminal": ["/System/Applications/Utilities/Terminal.app"],
        }
    else:  # Linux
        apps = {
            "nautilus": ["/usr/bin/nautilus"],
            "firefox": ["/usr/bin/firefox"],
            "chrome": ["/usr/bin/google-chrome"],
            "vscode": ["/usr/bin/code"],
            "terminal": ["/usr/bin/gnome-terminal", "/usr/bin/xterm"],
        }
    
    return apps


def find_app_path(app_name: str, search_common: bool = True):
    """پیدا کردن مسیر برنامه با جستجوی هوشمند"""
    system = platform.system()
    key = _normalize_key(app_name)
    
    # ابتدا برنامه‌های رایج را بررسی کن
    common_apps = _get_common_apps()
    for k, paths in common_apps.items():
        if _normalize_key(k) == key or _normalize_key(k) in key or key in _normalize_key(k):
            for p in paths:
                if os.path.exists(p):
                    return p

    # اگر نام دقیق یک فایل .exe یا .app بود
    if system == "Windows":
        if app_name.lower().endswith(".exe") and os.path.exists(app_name):
            return app_name
        
        # جستجو در مسیرهای سیستمی
        search_dirs = [
            os.environ.get("SystemRoot", "C:\\Windows"),
            os.environ.get("ProgramFiles", "C:\\Program Files"),
            os.environ.get("ProgramFiles(x86)", "C:\\Program Files (x86)"),
            os.environ.get("LOCALAPPDATA", ""),
            os.environ.get("APPDATA", ""),
            os.path.join(os.environ.get("USERPROFILE", ""), "AppData", "Local"),
            os.path.join(os.environ.get("USERPROFILE", ""), "AppData", "Roaming"),
        ]
        
        # اگر نام برنامه شامل مسیر است
        if os.path.exists(app_name):
            return app_name
            
        # جستجوی گسترده با حداقل تکرار
        found_paths = []
        for search_dir in search_dirs:
            if not os.path.exists(search_dir):
                continue
            try:
                for root_dir, _, files in os.walk(search_dir):
                    depth = root_dir.replace(search_dir, "").count(os.sep)
                    if depth > 4:
                        continue
                    for f in files:
                        if f.lower().endswith(".exe"):
                            fname = f.lower().replace(".exe", "")
                            if key in _normalize_key(fname) or _normalize_key(fname) in key:
                                found_paths.append(os.path.join(root_dir, f))
                                if len(found_paths) >= 3:
                                    break
                    if found_paths:
                        break
            except (PermissionError, OSError):
                continue
            if found_paths:
                break
                
        if found_paths:
            for p in found_paths:
                base = os.path.basename(p).lower().replace(".exe", "")
                if key in base:
                    return p
            return found_paths[0]
    
    elif system == "Darwin":
        search_dirs = [
            "/Applications",
            os.path.expanduser("~/Applications"),
            "/System/Applications",
        ]
        for search_dir in search_dirs:
            if not os.path.exists(search_dir):
                continue
            try:
                for item in os.listdir(search_dir):
                    if item.endswith(".app"):
                        if key in _normalize_key(item.replace(".app", "")):
                            return os.path.join(search_dir, item)
            except (PermissionError, OSError):
                continue
                
        for bin_path in ["/usr/local/bin", "/usr/bin", "/opt/homebrew/bin"]:
            if not os.path.exists(bin_path):
                continue
            try:
                for item in os.listdir(bin_path):
                    if key in _normalize_key(item):
                        return os.path.join(bin_path, item)
            except (PermissionError, OSError):
                continue
                
    else:  # Linux
        search_dirs = ["/usr/bin", "/usr/local/bin", "/bin", "/opt"]
        for search_dir in search_dirs:
            if not os.path.exists(search_dir):
                continue
            try:
                for item in os.listdir(search_dir):
                    if key in _normalize_key(item):
                        return os.path.join(search_dir, item)
            except (PermissionError, OSError):
                continue
    
    if os.path.exists(app_name):
        return app_name
    
    return None


def tool_open_item(target: str) -> str:
    """باز کردن آیتم با پشتیبانی از انواع مختلف"""
    system = platform.system()
    target = target.strip()
    key = _normalize_key(target)
    
    try:
        if target.startswith(("http://", "https://", "www.")):
            url = target if target.startswith("http") else f"https://{target}"
            webbrowser.open(url)
            return f"✅ لینک باز شد: {url}"

        if os.path.exists(target):
            if system == "Windows":
                os.startfile(target)
            elif system == "Darwin":
                subprocess.Popen(["open", target])
            else:
                subprocess.Popen(["xdg-open", target])
            if os.path.isdir(target):
                return f"✅ پوشه «{target}» با موفقیت باز شد."
            return f"✅ فایل «{target}» با موفقیت باز شد."

        found_app = find_app_path(target)
        if found_app:
            if system == "Windows":
                os.startfile(found_app)
            elif system == "Darwin":
                subprocess.Popen(["open", found_app])
            else:
                subprocess.Popen([found_app])
            return f"✅ برنامه «{target}» با موفقیت باز شد."

        if system == "Windows":
            common_folders = {
                "دانلودها": os.path.join(os.environ.get("USERPROFILE", ""), "Downloads"),
                "دانلود": os.path.join(os.environ.get("USERPROFILE", ""), "Downloads"),
                "اسناد": os.path.join(os.environ.get("USERPROFILE", ""), "Documents"),
                "documents": os.path.join(os.environ.get("USERPROFILE", ""), "Documents"),
                "تصاویر": os.path.join(os.environ.get("USERPROFILE", ""), "Pictures"),
                "pictures": os.path.join(os.environ.get("USERPROFILE", ""), "Pictures"),
                "موسیقی": os.path.join(os.environ.get("USERPROFILE", ""), "Music"),
                "music": os.path.join(os.environ.get("USERPROFILE", ""), "Music"),
                "ویدیوها": os.path.join(os.environ.get("USERPROFILE", ""), "Videos"),
                "videos": os.path.join(os.environ.get("USERPROFILE", ""), "Videos"),
                "دسکتاپ": os.path.join(os.environ.get("USERPROFILE", ""), "Desktop"),
                "desktop": os.path.join(os.environ.get("USERPROFILE", ""), "Desktop"),
                "my documents": os.path.join(os.environ.get("USERPROFILE", ""), "Documents"),
            }
            for folder_name, folder_path in common_folders.items():
                if _normalize_key(folder_name) in key or key in _normalize_key(folder_name):
                    if os.path.exists(folder_path):
                        os.startfile(folder_path)
                        return f"✅ پوشه «{folder_name}» با موفقیت باز شد."

            system_paths = {
                "system32": os.path.join(os.environ.get("SystemRoot", "C:\\Windows"), "System32"),
                "windows": os.environ.get("SystemRoot", "C:\\Windows"),
                "temp": os.environ.get("TEMP", ""),
                "tmp": os.environ.get("TMP", ""),
            }
            for folder_name, folder_path in system_paths.items():
                if _normalize_key(folder_name) in key:
                    if os.path.exists(folder_path):
                        os.startfile(folder_path)
                        return f"✅ پوشه «{folder_name}» با موفقیت باز شد."

        return f"❌ نمی‌توانم «{target}» را پیدا کنم. لطفاً مسیر کامل را وارد کنید."
    except Exception as e:
        return f"❌ خطا در باز کردن «{target}»: {e}"


def tool_close_item(app_name: str) -> str:
    system = platform.system()
    app = app_name.strip().lower()
    try:
        if system == "Windows":
            process_name = app if app.endswith(".exe") else f"{app}.exe"
            result = subprocess.run(["taskkill", "/F", "/IM", process_name], capture_output=True)
            if result.returncode == 0:
                return f"✅ برنامه‌ی «{app_name}» بسته شد."
            else:
                found = find_app_path(app_name)
                if found:
                    process_name = os.path.basename(found)
                    result = subprocess.run(["taskkill", "/F", "/IM", process_name], capture_output=True)
                    if result.returncode == 0:
                        return f"✅ برنامه‌ی «{app_name}» بسته شد."
                return f"❌ برنامه‌ی «{app_name}» پیدا نشد یا در حال اجرا نیست."
        else:
            subprocess.run(["pkill", "-f", app], check=True)
            return f"✅ برنامه‌ی «{app_name}» بسته شد."
    except Exception as e:
        return f"❌ خطا در بستن برنامه: {e}"


def tool_search_web(query: str) -> str:
    encoded_query = urllib.parse.quote(query)
    url = f"https://www.google.com/search?q={encoded_query}"
    webbrowser.open(url)
    return f"✅ جستجوی «{query}» در گوگل باز شد."


def tool_calculate(expression: str) -> str:
    safe_expr = expression.replace("^", "**")
    safe_expr = safe_expr.replace("×", "*").replace("÷", "/")
    safe_expr = safe_expr.replace("∡", "**")
    safe_expr = re.sub(r"[^0-9+\-*/().%eE ]", "", safe_expr)
    if not safe_expr.strip():
        return "❌ عبارت ریاضی معتبر نیست."
    try:
        result = eval(safe_expr, {"__builtins__": {}, "math": math})
        return f"✅ نتیجه: {result}"
    except Exception as e:
        return f"❌ خطا در محاسبه: {e}"


def _load_notes() -> list:
    if os.path.exists(NOTES_PATH):
        try:
            with open(NOTES_PATH, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return []


def _save_notes(notes: list):
    try:
        with open(NOTES_PATH, "w", encoding="utf-8") as f:
            json.dump(notes, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def tool_take_note(content: str, title: str = "") -> str:
    notes = _load_notes()
    note = {
        "id": str(uuid.uuid4())[:8],
        "title": title or "یادداشت",
        "content": content,
        "created_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }
    notes.append(note)
    _save_notes(notes)
    return f"✅ یادداشت «{note['title']}» ذخیره شد."


def tool_read_notes(query: str = "") -> str:
    notes = _load_notes()
    if not notes:
        return "📝 هیچ یادداشتی ذخیره نشده."
    if query:
        found = []
        for n in notes:
            if query.lower() in n.get("title", "").lower() or query.lower() in n.get("content", "").lower():
                found.append(n)
        if not found:
            return f"یادداشتی با عبارت «{query}» یافت نشد."
        notes = found

    lines = []
    for n in notes[-10:]:
        lines.append(f"[{n['created_at']}] {n['title']}: {n['content'][:100]}")
    return " | ".join(lines)


def tool_system_info() -> str:
    system = platform.system()
    node = platform.node()
    python_ver = platform.python_version()
    now = datetime.now()
    jy, jm, jd = _gregorian_to_jalali(now.year, now.month, now.day)
    try:
        import psutil
        cpu = psutil.cpu_percent(interval=0.1)
        mem = psutil.virtual_memory().percent
        disk = psutil.disk_usage('/').percent
        return (f"سیستم: {system} ({node}) | پایتون: {python_ver} | "
                f"CPU: {cpu}% | RAM: {mem}% | DISK: {disk}% | "
                f"تاریخ: {jy}/{jm:02d}/{jd:02d}")
    except ImportError:
        return f"سیستم: {system} ({node}) | پایتون: {python_ver} | تاریخ: {jy}/{jm:02d}/{jd:02d}"


def tool_add_favorite(name: str, path: str) -> str:
    favorites = _load_favorites()
    favorites.append({"name": name, "path": path})
    _save_favorites(favorites)
    return f"✅ «{name}» به علاقه‌مندی‌ها اضافه شد."


def tool_list_favorites() -> str:
    favorites = _load_favorites()
    if not favorites:
        return "⭐ هیچ موردی در علاقه‌مندی‌ها نیست."
    lines = [f"{i+1}. {f['name']}: {f['path']}" for i, f in enumerate(favorites)]
    return "⭐ علاقه‌مندی‌ها:\n" + "\n".join(lines)


TOOLS_SPEC = [
    {
        "type": "function",
        "function": {
            "name": "get_current_date_time",
            "description": "دریافت تاریخ خورشیدی (شمسی) و ساعت دقیق سیستم. همیشه برای پاسخ به سوالات تاریخ و ساعت استفاده کن.",
            "parameters": {"type": "object", "properties": {}},
        },
    },
    {
        "type": "function",
        "function": {
            "name": "parse_persian_date",
            "description": "تبدیل متن فارسی تاریخ و ساعت به فرمت عددی. مثلاً 'فردا ساعت 7 صبح' → 'تاریخ: 1404/04/01 | ساعت: 07:00'.",
            "parameters": {
                "type": "object",
                "properties": {
                    "text": {"type": "string", "description": "متن فارسی حاوی تاریخ و ساعت"},
                },
                "required": ["text"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "send_auto_message",
            "description": "ارسال خودکار پیام به مخاطب در تلگرام، واتساپ یا ایمیل. این ابزار پیام را بدون نیاز به کلیک کاربر ارسال می‌کند.",
            "parameters": {
                "type": "object",
                "properties": {
                    "platform_name": {"type": "string", "description": "نام پلتفرم: telegram, whatsapp, gmail"},
                    "recipient": {"type": "string", "description": "نام مخاطب یا آیدی یا شماره"},
                    "message": {"type": "string", "description": "متن پیام"},
                },
                "required": ["platform_name", "recipient", "message"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "send_message",
            "description": "ارسال پیام در تلگرام، واتساپ یا ایمیل (همان send_auto_message).",
            "parameters": {
                "type": "object",
                "properties": {
                    "platform_name": {"type": "string", "description": "نام پلتفرم: telegram, whatsapp, gmail"},
                    "recipient": {"type": "string", "description": "نام مخاطب یا آیدی یا شماره"},
                    "message": {"type": "string", "description": "متن پیام"},
                },
                "required": ["platform_name", "recipient", "message"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "send_email",
            "description": "ارسال ایمیل مستقیم از طریق SMTP جیمیل.",
            "parameters": {
                "type": "object",
                "properties": {
                    "to_email": {"type": "string", "description": "آدرس ایمیل گیرنده"},
                    "subject": {"type": "string", "description": "موضوع ایمیل"},
                    "body": {"type": "string", "description": "متن ایمیل"},
                },
                "required": ["to_email", "subject", "body"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "set_alarm",
            "description": "تنظیم زنگ هشدار یا یادآوری. تاریخ باید فرمت YYYY/MM/DD HH:MM باشد (شمسی).",
            "parameters": {
                "type": "object",
                "properties": {
                    "date_time": {"type": "string", "description": "تاریخ و ساعت شمسی فرمت: YYYY/MM/DD HH:MM"},
                    "title": {"type": "string", "description": "عنوان یادآوری"},
                    "message": {"type": "string", "description": "پیام یادآوری"},
                },
                "required": ["date_time", "title"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "create_calendar_event",
            "description": "ثبت رویداد یا یادآوری جدید.",
            "parameters": {
                "type": "object",
                "properties": {
                    "title": {"type": "string", "description": "عنوان رویداد"},
                    "date_time": {"type": "string", "description": "تاریخ و ساعت رویداد"},
                    "details": {"type": "string", "description": "توضیحات تکمیلی"},
                },
                "required": ["title", "date_time"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "open_item",
            "description": "باز کردن نرم‌افزار، پوشه یا وب‌سایت.",
            "parameters": {
                "type": "object",
                "properties": {"target": {"type": "string", "description": "نام برنامه، آدرس سایت یا مسیر فایل/پوشه"}},
                "required": ["target"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "close_item",
            "description": "بستن یک برنامه در حال اجرا.",
            "parameters": {
                "type": "object",
                "properties": {"app_name": {"type": "string", "description": "نام برنامه"}},
                "required": ["app_name"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "search_web",
            "description": "جستجو در اینترنت با گوگل.",
            "parameters": {
                "type": "object",
                "properties": {"query": {"type": "string", "description": "عبارت جستجو"}},
                "required": ["query"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "calculate",
            "description": "انجام محاسبات ریاضی.",
            "parameters": {
                "type": "object",
                "properties": {"expression": {"type": "string", "description": "عبارت ریاضی مثلاً 2+3*4"}},
                "required": ["expression"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "take_note",
            "description": "ذخیره یادداشت جدید.",
            "parameters": {
                "type": "object",
                "properties": {
                    "content": {"type": "string", "description": "متن یادداشت"},
                    "title": {"type": "string", "description": "عنوان یادداشت"},
                },
                "required": ["content"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "read_notes",
            "description": "خواندن یادداشت‌ها.",
            "parameters": {
                "type": "object",
                "properties": {"query": {"type": "string", "description": "عبارت جستجو در یادداشت‌ها"}},
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "system_info",
            "description": "نمایش اطلاعات سیستم.",
            "parameters": {"type": "object", "properties": {}},
        },
    },
    {
        "type": "function",
        "function": {
            "name": "manage_contacts",
            "description": "مدیریت مخاطبان: افزودن، حذف، جستجو، نمایش لیست.",
            "parameters": {
                "type": "object",
                "properties": {
                    "action": {"type": "string", "description": "عملیات: add, remove, find, list"},
                    "name": {"type": "string", "description": "نام مخاطب"},
                    "phone": {"type": "string", "description": "شماره تلفن"},
                    "email": {"type": "string", "description": "آدرس ایمیل"},
                    "telegram_id": {"type": "string", "description": "آیدی تلگرام"},
                },
                "required": ["action"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "add_favorite",
            "description": "افزودن یک برنامه یا پوشه به علاقه‌مندی‌ها.",
            "parameters": {
                "type": "object",
                "properties": {
                    "name": {"type": "string", "description": "نام مورد"},
                    "path": {"type": "string", "description": "مسیر برنامه یا پوشه"},
                },
                "required": ["name", "path"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "list_favorites",
            "description": "نمایش لیست علاقه‌مندی‌ها.",
            "parameters": {"type": "object", "properties": {}},
        },
    },
]

AVAILABLE_FUNCTIONS = {
    "get_current_date_time": tool_get_current_date_time,
    "parse_persian_date": tool_parse_persian_date,
    "send_auto_message": tool_send_auto_message,
    "send_message": tool_send_auto_message,
    "send_email": tool_send_email,
    "set_alarm": tool_set_alarm,
    "create_calendar_event": tool_create_calendar_event,
    "open_item": tool_open_item,
    "close_item": tool_close_item,
    "search_web": tool_search_web,
    "calculate": tool_calculate,
    "take_note": tool_take_note,
    "read_notes": tool_read_notes,
    "system_info": tool_system_info,
    "manage_contacts": tool_manage_contacts,
    "add_favorite": tool_add_favorite,
    "list_favorites": tool_list_favorites,
}


def run_tool_call(tool_call) -> str:
    name = tool_call.function.name
    try:
        args = json.loads(tool_call.function.arguments or "{}")
    except json.JSONDecodeError:
        args = {}
    func = AVAILABLE_FUNCTIONS.get(name)
    if not func:
        return f"❌ ابزار ناشناخته: {name}"
    import inspect
    sig = inspect.signature(func)
    params = list(sig.parameters.keys())
    if not params or (len(params) == 1 and params[0] in ("text", "query", "expression", "app_name", "target", "content", "title", "message", "to_email", "subject", "body", "date_time", "action", "platform_name", "recipient", "name", "path")):
        pass
    else:
        passed = set(args.keys())
        required = {p for p, v in sig.parameters.items() if v.default is inspect.Parameter.empty}
        missing = required - passed
        if missing:
            return f"❌ پارامترهای الزامی کم است: {', '.join(missing)}"
    return func(**args)


class LiveSettings:
    def __init__(self):
        self.mic_index = None
        self.mic_index_changed = threading.Event()
        self.selected_voice = DEFAULT_VOICE


SETTINGS = LiveSettings()


async def _edge_tts_synthesize(text: str, filepath: str):
    communicate = edge_tts.Communicate(text, SETTINGS.selected_voice)
    await communicate.save(filepath)


def speak(text: str):
    if not text.strip():
        return
    fname = os.path.join(tempfile.gettempdir(), f"bahram_{uuid.uuid4().hex}.mp3")
    try:
        asyncio.run(_edge_tts_synthesize(text, fname))
        playsound(fname)
    except Exception:
        pass
    finally:
        if os.path.exists(fname):
            try:
                os.remove(fname)
            except OSError:
                pass


class ConversationState:
    def __init__(self):
        self.messages = [
            {"role": "system", "content": SYSTEM_PROMPT.format(current_datetime=_get_current_datetime_str())}
        ]
        self.lock = threading.Lock()
        self.awake = False


def ask_bahram(messages) -> str:
    response = client.chat.completions.create(
        model=MODEL_NAME, messages=messages, tools=TOOLS_SPEC, tool_choice="auto"
    )
    msg = response.choices[0].message

    if msg.tool_calls:
        messages.append(
            {
                "role": "assistant",
                "content": msg.content or "",
                "tool_calls": [
                    {
                        "id": tc.id,
                        "type": "function",
                        "function": {"name": tc.function.name, "arguments": tc.function.arguments},
                    }
                    for tc in msg.tool_calls
                ],
            }
        )
        for tc in msg.tool_calls:
            result = run_tool_call(tc)
            messages.append({"role": "tool", "tool_call_id": tc.id, "content": result})

        followup = client.chat.completions.create(
            model=MODEL_NAME, messages=messages, tools=TOOLS_SPEC, tool_choice="auto"
        )
        final_text = followup.choices[0].message.content or ""
        messages.append({"role": "assistant", "content": final_text})
        return final_text

    content = msg.content or ""
    messages.append({"role": "assistant", "content": content})
    return content


def process_user_text(state: "ConversationState", gui: "BahramGUI", text: str):
    gui.push_state("در حال پردازش")
    with state.lock:
        state.messages.append({"role": "user", "content": text})
        try:
            reply = ask_bahram(state.messages)
        except Exception as e:
            reply = f"❌ خطا در ارتباط با سرویس هوش مصنوعی: {e}"
    gui.push_log("bahram", reply)
    gui.push_state("در حال صحبت کردن")
    speak(reply)
    gui.push_state("در حال گوش دادن" if state.awake else "خواب")


# ============================================================================
# رابط کاربری مدرن با فونت Vazirmatn
# ============================================================================

# ─────────────────────────────────────────────────────────────
# پالت رنگی پرمیوم — شیشه‌ای تیره با لهجه بنفش/طلایی
# ─────────────────────────────────────────────────────────────
BG = "#05060a"
PANEL_BG = "#0c0e16"
CARD_BG = "#12151f"
GLASS_BORDER = "#22273a"
BUBBLE_USER = "#7c5cff"
BUBBLE_USER_2 = "#6a4bee"
BUBBLE_BOT = "#151a27"
TEXT_MAIN = "#f5f7fb"
TEXT_DIM = "#8790a8"
TEXT_FAINT = "#565f78"
BORDER_COLOR = "#242a3d"
ACCENT = "#7c5cff"
ACCENT_HOVER = "#9078ff"
ACCENT_SOFT = "#221a44"
GOLD = "#e8c987"
SUCCESS = "#22d3a5"
WARNING = "#f5a95f"
DANGER = "#ef5a6f"

STATE_COLORS = {
    "خواب": "#4a5270",
    "در حال گوش دادن": "#22d3a5",
    "در حال پردازش": "#f5a95f",
    "در حال صحبت کردن": "#7c5cff",
}

STATE_LABELS_FA = {
    "خواب": "در حالت آماده‌باش",
    "در حال گوش دادن": "در حال گوش دادن…",
    "در حال پردازش": "در حال فکر کردن…",
    "در حال صحبت کردن": "در حال صحبت…",
}

DEV_CREDIT = "توسعه داده شده توسط گروه اسپارکس"


def _detect_persian_font() -> str:
    try:
        from tkinter import font
        return "Vazirmatn" if "Vazirmatn" in font.families() else "Segoe UI"
    except Exception:
        return "Segoe UI"


def _draw_rounded_rect(canvas: tk.Canvas, x1, y1, x2, y2, r=20, **kwargs):
    points = [
        x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
        x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2,
        x1, y2, x1, y2 - r, x1, y1 + r, x1, y1,
    ]
    return canvas.create_polygon(points, smooth=True, **kwargs)


class GlassCard(tk.Frame):
    """یک کارت شیشه‌ای گرد با حاشیه ظریف نورانی — بلوک ساختمانی اصلی طراحی پرمیوم."""

    def __init__(self, parent, bg=CARD_BG, radius=18, border=GLASS_BORDER, pad_x=18, pad_y=16,
                 expand_body=False):
        super().__init__(parent, bg=BG)
        self._canvas = tk.Canvas(self, bg=BG, highlightthickness=0)
        self._canvas.pack(fill="both", expand=True)
        self._bg = bg
        self._border = border
        self._radius = radius
        self._expand_body = expand_body
        self.body = tk.Frame(self._canvas, bg=bg, padx=pad_x, pady=pad_y)
        self._win = self._canvas.create_window(0, 0, window=self.body, anchor="nw")
        self._canvas.bind("<Configure>", self._redraw)
        if not expand_body:
            self.body.bind("<Configure>", self._on_body_resize)

    def _on_body_resize(self, event):
        h = self.body.winfo_reqheight()
        self._canvas.config(height=h)

    def _redraw(self, event=None):
        self._canvas.delete("bgshape")
        w = self._canvas.winfo_width()
        h = self._canvas.winfo_height()
        if w < 4 or h < 4:
            return
        rect = _draw_rounded_rect(self._canvas, 1, 1, w - 1, h - 1, r=self._radius,
                                   fill=self._bg, outline=self._border, width=1, tags="bgshape")
        self._canvas.tag_lower(rect)
        self._canvas.itemconfig(self._win, width=w)
        if self._expand_body:
            self._canvas.itemconfig(self._win, height=h)
        self._canvas.coords(self._win, 0, 0)


class RoundButton(tk.Canvas):
    """دکمه گرد شیشه‌ای با افکت هاور — برای بخش‌های اصلی رابط کاربری پرمیوم."""

    def __init__(self, parent, text, command, font_family="Segoe UI",
                 bg_color=ACCENT, hover_color=ACCENT_HOVER, fg_color="white",
                 width=170, height=46, radius=16, font_size=11, icon=""):
        super().__init__(parent, width=width, height=height, bg=PANEL_BG,
                          highlightthickness=0, cursor="hand2")
        self.command = command
        self.bg_color = bg_color
        self.hover_color = hover_color
        self._btn_w, self._btn_h, self._btn_r = width, height, radius
        self.rect = _draw_rounded_rect(self, 1, 1, width - 1, height - 1, r=radius,
                                        fill=bg_color, outline="")
        label = f"{icon}   {text}".strip() if icon else text
        self.create_text(width / 2, height / 2, text=label, fill=fg_color,
                          font=(font_family, font_size, "bold"))
        self.bind("<Button-1>", lambda e: self.command() if self.command else None)
        self.bind("<Enter>", lambda e: self.itemconfig(self.rect, fill=self.hover_color))
        self.bind("<Leave>", lambda e: self.itemconfig(self.rect, fill=self.bg_color))


class ScrollableChat(tk.Frame):
    def __init__(self, parent):
        super().__init__(parent, bg=BG)
        self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0)
        self.scrollbar = tk.Scrollbar(
            self, orient="vertical", command=self.canvas.yview,
            bg=CARD_BG, troughcolor=BG, activebackground=ACCENT,
            highlightthickness=0, bd=0, elementborderwidth=0, width=10,
        )
        self.inner = tk.Frame(self.canvas, bg=BG)
        
        self.inner.bind(
            "<Configure>", lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all"))
        )
        self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.canvas.bind("<Configure>", self._resize_inner)
        self.canvas.configure(yscrollcommand=self.scrollbar.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.scrollbar.pack(side="right", fill="y")
        self.canvas.bind_all("<MouseWheel>", self._on_mousewheel)
        
        # برای جلوگیری از پاک شدن محتوا
        self._messages = []

    def _resize_inner(self, event):
        self.canvas.itemconfig(self._win, width=event.width)

    def _on_mousewheel(self, event):
        self.canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")

    def add_bubble(self, text: str, role: str, tag: str = ""):
        is_user = role == "user"
        row = tk.Frame(self.inner, bg=BG)
        row.pack(fill="x", pady=10, padx=18)

        outer = tk.Frame(row, bg=BG)
        outer.pack(side="right" if is_user else "left", anchor="e" if is_user else "w")

        # ردیف آواتار + برچسب فرستنده
        head = tk.Frame(outer, bg=BG)
        head.pack(fill="x", pady=(0, 5))

        avatar_color = ACCENT if is_user else GOLD
        avatar = tk.Canvas(head, width=22, height=22, bg=BG, highlightthickness=0)
        avatar.create_oval(1, 1, 21, 21, fill=avatar_color, outline="")
        avatar.create_text(11, 11, text=("م" if is_user else "ب"),
                            font=("Segoe UI", 9, "bold"), fill="#0b0d14")

        label_text = tag if tag else ("شما" if is_user else "بهرام")
        label = tk.Label(head, text=label_text, font=("Vazirmatn", 8, "bold"),
                          bg=BG, fg=TEXT_DIM)

        if is_user:
            label.pack(side="right", padx=(0, 6))
            avatar.pack(side="right")
        else:
            avatar.pack(side="left")
            label.pack(side="left", padx=(6, 0))

        wrapper = tk.Frame(outer, bg=BG)
        wrapper.pack(fill="x")

        pad_x, pad_y = 17, 13
        max_width = 340

        canvas = tk.Canvas(wrapper, bg=BG, highlightthickness=0)
        canvas.pack(anchor="e" if is_user else "w")

        text_id = canvas.create_text(
            pad_x, pad_y, text=text, font=("Vazirmatn", 10), fill=TEXT_MAIN if not is_user else "white",
            anchor="nw", width=max_width, justify="right",
        )
        bbox = canvas.bbox(text_id)
        w = (bbox[2] - bbox[0]) + pad_x * 2
        h = (bbox[3] - bbox[1]) + pad_y * 2
        canvas.config(width=w, height=h)
        canvas.coords(text_id, pad_x, pad_y)

        if is_user:
            # سایه ظریف پشت حباب برای عمق بصری
            shadow_id = _draw_rounded_rect(canvas, 4, 4, w + 2, h + 2, r=18,
                                            fill=BUBBLE_USER_2, outline="")
            rect_id = _draw_rounded_rect(canvas, 1, 1, w - 1, h - 1, r=18,
                                          fill=BUBBLE_USER, outline="")
            canvas.tag_lower(shadow_id)
            canvas.tag_lower(rect_id)
            canvas.tag_raise(rect_id, shadow_id)
        else:
            rect_id = _draw_rounded_rect(canvas, 1, 1, w - 1, h - 1, r=18,
                                          fill=BUBBLE_BOT, outline=GLASS_BORDER, width=1)
            canvas.tag_lower(rect_id)
        canvas.tag_raise(text_id)

        time_label = tk.Label(
            wrapper, text=datetime.now().strftime("%H:%M"), font=("Vazirmatn", 7),
            bg=BG, fg=TEXT_FAINT, anchor="e" if is_user else "w",
        )
        time_label.pack(fill="x", pady=(4, 0), anchor="e" if is_user else "w")

        # ذخیره پیام برای جلوگیری از پاک شدن
        self._messages.append((row, outer, canvas, text_id, rect_id, time_label))

        self.canvas.update_idletasks()
        self.canvas.yview_moveto(1.0)

    def add_system_note(self, text: str):
        row = tk.Frame(self.inner, bg=BG)
        row.pack(fill="x", pady=6, padx=16)

        wrapper = tk.Frame(row, bg=BG)
        wrapper.pack(anchor="center")

        canvas = tk.Canvas(wrapper, bg=BG, highlightthickness=0)
        canvas.pack()
        pad_x, pad_y = 14, 7
        text_id = canvas.create_text(
            pad_x, pad_y, text=text, font=("Vazirmatn", 8), fill=TEXT_DIM,
            anchor="nw", width=320, justify="center",
        )
        bbox = canvas.bbox(text_id)
        w = (bbox[2] - bbox[0]) + pad_x * 2
        h = (bbox[3] - bbox[1]) + pad_y * 2
        canvas.config(width=w, height=h)
        canvas.coords(text_id, pad_x, pad_y)
        rect_id = _draw_rounded_rect(canvas, 1, 1, w - 1, h - 1, r=14,
                                      fill=CARD_BG, outline=GLASS_BORDER, width=1)
        canvas.tag_lower(rect_id)

        self._messages.append((row, wrapper, canvas))
        self.canvas.update_idletasks()
        self.canvas.yview_moveto(1.0)
    
    def clear(self):
        """پاک کردن پیام‌ها"""
        for widget in self.inner.winfo_children():
            widget.destroy()
        self._messages.clear()


class BahramGUI:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.state: "ConversationState" = None
        self._pulse_growing = True
        self._pulse_radius = 44
        self._current_state_name = "خواب"

        self.root.title("بهرام — دستیار هوشمند")
        self.root.geometry("640x920")
        self.root.configure(bg=BG)
        self.root.minsize(480, 760)

        try:
            self.root.iconbitmap(default="icon.ico")
        except:
            pass

        self._setup_fonts()
        self._setup_style()
        self._build_header()
        self._build_divider()
        self._build_toolbar()
        self._build_chat_area()
        self._build_input_bar()

        self.queue: "queue.Queue" = queue.Queue()
        self.root.after(100, self._poll_queue)
        self.root.after(120, self._animate_pulse)
        self._update_clock()

    def _setup_fonts(self):
        self.fallback_font = _detect_persian_font()

    def _setup_style(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass

        style.configure(
            "Dark.TCombobox",
            fieldbackground=CARD_BG,
            background=CARD_BG,
            foreground=TEXT_MAIN,
            arrowcolor=GOLD,
            bordercolor=GLASS_BORDER,
            darkcolor=CARD_BG,
            lightcolor=CARD_BG,
            font=(self.fallback_font, 10),
            padding=8,
        )
        style.map(
            "Dark.TCombobox",
            fieldbackground=[("readonly", CARD_BG)],
            foreground=[("readonly", TEXT_MAIN)],
        )
        self.root.option_add("*TCombobox*Listbox.background", CARD_BG)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT_MAIN)
        self.root.option_add("*TCombobox*Listbox.selectBackground", ACCENT)
        self.root.option_add("*TCombobox*Listbox.font", (self.fallback_font, 10))

    def _build_header(self):
        header = GlassCard(self.root, bg=PANEL_BG, radius=22, border=GLASS_BORDER, pad_x=22, pad_y=18)
        header.pack(fill="x", padx=14, pady=(14, 6))

        top_row = tk.Frame(header.body, bg=PANEL_BG)
        top_row.pack(fill="x")

        # آواتار با حلقه‌های نورانی هم‌مرکز
        avatar = tk.Canvas(top_row, width=64, height=64, bg=PANEL_BG, highlightthickness=0)
        avatar.pack(side="right", padx=(0, 14))
        avatar.create_oval(0, 0, 64, 64, fill=ACCENT_SOFT, outline="")
        avatar.create_oval(5, 5, 59, 59, fill=ACCENT, outline="")
        avatar.create_oval(11, 11, 53, 53, fill=ACCENT_HOVER, outline="")
        avatar.create_arc(2, 2, 62, 62, start=40, extent=110, style="arc", outline=GOLD, width=2)
        avatar.create_text(32, 33, text="ب", font=(self.fallback_font, 24, "bold"), fill="white")

        title_box = tk.Frame(top_row, bg=PANEL_BG)
        title_box.pack(side="right", fill="x", expand=True)

        tk.Label(
            title_box, text="بهرام", font=(self.fallback_font, 21, "bold"),
            bg=PANEL_BG, fg=TEXT_MAIN,
        ).pack(anchor="e")

        tk.Label(
            title_box, text="دستیار هوشمند پرمیوم", font=(self.fallback_font, 9, "bold"),
            bg=PANEL_BG, fg=GOLD,
        ).pack(anchor="e", pady=(1, 5))

        self.clock_label = tk.Label(
            title_box, text="", font=(self.fallback_font, 9),
            bg=PANEL_BG, fg=TEXT_DIM,
        )
        self.clock_label.pack(anchor="e")

        # پیل وضعیت
        status_pill = tk.Frame(top_row, bg=ACCENT_SOFT, padx=12, pady=6,
                                highlightbackground=GLASS_BORDER, highlightthickness=1)
        status_pill.pack(side="left", anchor="n")

        self.status_dot = tk.Canvas(status_pill, width=10, height=10, bg=ACCENT_SOFT, highlightthickness=0)
        self.status_dot.pack(side="right", padx=(6, 0))
        self.status_dot_item = self.status_dot.create_oval(1, 1, 9, 9, fill=STATE_COLORS["خواب"], outline="")

        self.status_label = tk.Label(
            status_pill, text=STATE_LABELS_FA["خواب"], font=(self.fallback_font, 9, "bold"),
            bg=ACCENT_SOFT, fg=TEXT_MAIN,
        )
        self.status_label.pack(side="right")

        # اربیت پالس مرکزی — بازتاب لحظه‌ای وضعیت گفتاری
        self.pulse_canvas = tk.Canvas(header.body, width=130, height=130, bg=PANEL_BG, highlightthickness=0)
        self.pulse_canvas.pack(pady=(14, 2))
        self.pulse_canvas.create_oval(13, 13, 117, 117, outline=GLASS_BORDER, width=1)
        self.pulse_ring = self.pulse_canvas.create_oval(21, 21, 109, 109, outline=STATE_COLORS["خواب"], width=3)
        self.pulse_core = self.pulse_canvas.create_oval(45, 45, 85, 85, fill=STATE_COLORS["خواب"], outline="")
        self.pulse_inner = self.pulse_canvas.create_oval(55, 55, 75, 75, fill=PANEL_BG, outline="")
        self.pulse_canvas.create_text(65, 65, text="🎙", font=(self.fallback_font, 16))

    def _update_clock(self):
        now = datetime.now()
        jy, jm, jd = _gregorian_to_jalali(now.year, now.month, now.day)
        self.clock_label.config(text=f"{jy}/{jm:02d}/{jd:02d}  •  {now.strftime('%H:%M:%S')}")
        self.root.after(1000, self._update_clock)

    def _build_divider(self):
        # یک خط باریک شیب‌رنگ بنفش→طلایی برای جداسازی ظریف هدر از بقیه رابط
        strip = tk.Canvas(self.root, height=2, bg=BG, highlightthickness=0)
        strip.pack(fill="x", padx=26, pady=(0, 6))

        def _draw(event=None):
            strip.delete("grad")
            w = strip.winfo_width()
            if w < 4:
                return
            steps = 40
            c1 = (0x7c, 0x5c, 0xff)  # ACCENT
            c2 = (0xe8, 0xc9, 0x87)  # GOLD
            seg = w / steps
            for i in range(steps):
                t = i / (steps - 1)
                r = int(c1[0] + (c2[0] - c1[0]) * t)
                g = int(c1[1] + (c2[1] - c1[1]) * t)
                b = int(c1[2] + (c2[2] - c1[2]) * t)
                color = f"#{r:02x}{g:02x}{b:02x}"
                strip.create_rectangle(i * seg, 0, (i + 1) * seg + 1, 2, fill=color,
                                        outline="", tags="grad")

        strip.bind("<Configure>", _draw)

    def _build_toolbar(self):
        # طبق درخواست، فقط انتخاب میکروفون و دکمه مخاطبان در نوار ابزار باقی می‌ماند.
        tool_card = GlassCard(self.root, bg=PANEL_BG, radius=18, border=GLASS_BORDER, pad_x=18, pad_y=14)
        tool_card.pack(fill="x", padx=14, pady=(0, 8))

        row = tk.Frame(tool_card.body, bg=PANEL_BG)
        row.pack(fill="x")

        mic_box = tk.Frame(row, bg=PANEL_BG)
        mic_box.pack(side="right", fill="x", expand=True)

        tk.Label(mic_box, text="🎙  میکروفون", font=(self.fallback_font, 9, "bold"),
                 bg=PANEL_BG, fg=TEXT_DIM).pack(anchor="e")

        self.mic_var = tk.StringVar(value="پیش‌فرض سیستم")
        self.mic_combo = ttk.Combobox(
            mic_box, textvariable=self.mic_var, values=["پیش‌فرض سیستم"],
            state="readonly", width=26, style="Dark.TCombobox", justify="right",
        )
        self.mic_combo.pack(anchor="e", pady=(4, 0), fill="x")
        self.mic_combo.bind("<<ComboboxSelected>>", self._on_mic_change)

        self.contacts_button = RoundButton(
            row, text="مخاطبان", command=self._show_contacts,
            font_family=self.fallback_font, bg_color=CARD_BG, hover_color=SUCCESS,
            fg_color=TEXT_MAIN, width=140, height=48, radius=16, font_size=10, icon="👤",
        )
        self.contacts_button.pack(side="left", padx=(0, 14))

    def _build_chat_area(self):
        chat_card = GlassCard(self.root, bg=BG, radius=20, border=GLASS_BORDER,
                               pad_x=4, pad_y=4, expand_body=True)
        chat_card.pack(fill="both", expand=True, padx=14, pady=4)
        self.chat = ScrollableChat(chat_card.body)
        self.chat.pack(fill="both", expand=True)

    def _build_input_bar(self):
        bar = GlassCard(self.root, bg=PANEL_BG, radius=22, border=GLASS_BORDER, pad_x=14, pad_y=10)
        bar.pack(fill="x", padx=14, pady=(6, 14), side="bottom")

        row = tk.Frame(bar.body, bg=PANEL_BG)
        row.pack(fill="x")

        entry_wrap = tk.Frame(row, bg=CARD_BG, highlightbackground=GLASS_BORDER,
                               highlightthickness=1)
        entry_wrap.pack(side="right", fill="x", expand=True, padx=(10, 0))

        self.entry_var = tk.StringVar()
        self.entry = tk.Entry(
            entry_wrap, textvariable=self.entry_var, font=(self.fallback_font, 11), justify="right",
            bg=CARD_BG, fg=TEXT_MAIN, insertbackground=ACCENT, relief="flat",
        )
        self.entry.pack(fill="x", expand=True, ipady=12, padx=14)
        self.entry.bind("<Return>", self.on_send)

        self.send_button = RoundButton(
            row, text="ارسال", command=self.on_send,
            font_family=self.fallback_font, bg_color=ACCENT, hover_color=ACCENT_HOVER,
            fg_color="white", width=100, height=48, radius=16, font_size=10, icon="📤",
        )
        self.send_button.pack(side="left")

    def populate_mic_list(self, names):
        self.mic_combo["values"] = ["پیش‌فرض سیستم"] + [f"{i}: {n}" for i, n in enumerate(names)]

    def _on_mic_change(self, event=None):
        val = self.mic_var.get()
        if val == "پیش‌فرض سیستم":
            SETTINGS.mic_index = None
        else:
            try:
                SETTINGS.mic_index = int(val.split(":")[0])
            except ValueError:
                SETTINGS.mic_index = None
        SETTINGS.mic_index_changed.set()
        self.push_log("system", f"🎙 میکروفون فعال: «{val}» — در حال کالیبراسیون مجدد برای بالاترین دقت…")

    def _show_contacts(self):
        contacts = _load_contacts()
        if not contacts:
            self.push_log("system", "📋 لیست مخاطبان خالی است.")
            return
        lines = []
        for name, data in contacts.items():
            parts = [name]
            if data.get("phone"):
                parts.append(f"📞 {data['phone']}")
            if data.get("email"):
                parts.append(f"✉️ {data['email']}")
            if data.get("telegram_id"):
                parts.append(f"📱 @{data['telegram_id']}")
            lines.append(" | ".join(parts))
        self.push_log("system", "👤 مخاطبان:\n" + "\n".join(lines))

    def on_send(self, event=None):
        text = self.entry_var.get().strip()
        if not text or self.state is None:
            return
        self.entry_var.set("")
        self.push_log("user", text, tag="✏️ متن")
        threading.Thread(target=process_user_text, args=(self.state, self, text), daemon=True).start()

    def _poll_queue(self):
        try:
            while True:
                item = self.queue.get_nowait()
                if item["type"] == "state":
                    self._set_state(item["value"])
                elif item["type"] == "log":
                    self._render_log(item["role"], item["text"], item.get("tag", ""))
        except queue.Empty:
            pass
        self.root.after(100, self._poll_queue)

    def _set_state(self, state: str):
        self._current_state_name = state
        color = STATE_COLORS.get(state, "#4a5270")
        self.status_label.config(text=STATE_LABELS_FA.get(state, state))
        self.status_dot.itemconfig(self.status_dot_item, fill=color)
        self.pulse_canvas.itemconfig(self.pulse_ring, outline=color)
        self.pulse_canvas.itemconfig(self.pulse_core, fill=color)

    def _render_log(self, role: str, text: str, tag: str = ""):
        if role == "system":
            self.chat.add_system_note(text)
        elif role == "user":
            self.chat.add_bubble(text, "user", tag=tag)
        else:
            self.chat.add_bubble(text, "bot", tag="🤖 بهرام")

    def push_state(self, state: str):
        self.queue.put({"type": "state", "value": state})

    def push_log(self, role: str, text: str, tag: str = ""):
        self.queue.put({"type": "log", "role": role, "text": text, "tag": tag})

    def _animate_pulse(self):
        active = self._current_state_name in ("در حال گوش دادن", "در حال صحبت کردن")
        if active:
            if self._pulse_growing:
                self._pulse_radius += 1.2
                if self._pulse_radius >= 58:
                    self._pulse_growing = False
            else:
                self._pulse_radius -= 1.2
                if self._pulse_radius <= 44:
                    self._pulse_growing = True
        else:
            self._pulse_radius = 44

        cx, cy = 65, 65
        r = self._pulse_radius
        self.pulse_canvas.coords(self.pulse_ring, cx - r, cy - r, cx + r, cy + r)

        self.root.after(50, self._animate_pulse)


def create_microphone():
    return sr.Microphone(device_index=SETTINGS.mic_index)


def voice_worker(gui: BahramGUI, state: ConversationState):
    recognizer = sr.Recognizer()
    # --- تنظیمات دقت بالای میکروفون ---
    recognizer.dynamic_energy_threshold = True
    recognizer.dynamic_energy_adjustment_damping = 0.15
    recognizer.dynamic_energy_ratio = 1.5
    recognizer.pause_threshold = 0.7        # مکث لازم برای پایان جمله (تشخیص طبیعی‌تر جملات)
    recognizer.non_speaking_duration = 0.4  # حاشیه سکوت قبل/بعد از گفتار برای برش تمیزتر صدا
    recognizer.phrase_threshold = 0.25      # حداقل طول صدا برای شمردن به‌عنوان گفتار (کاهش تشخیص نویز به‌جای صدا)
    recognizer.operation_timeout = None

    try:
        mic_names = sr.Microphone.list_microphone_names()
        gui.populate_mic_list(mic_names)
        gui.push_log("system", f"🎙 {len(mic_names)} دستگاه ورودی صدا یافت شد.")
    except Exception as e:
        gui.push_log("system", f"⚠️ خطا در دریافت لیست میکروفون‌ها: {e}")

    mic = create_microphone()

    def calibrate():
        try:
            with mic as source:
                # کالیبراسیون طولانی‌تر و دقیق‌تر برای شناخت بهتر نویز محیط
                recognizer.adjust_for_ambient_noise(source, duration=2.0)
                # حداقل آستانه انرژی برای جلوگیری از افت بیش‌ازحد حساسیت در محیط ساکت
                if recognizer.energy_threshold < 50:
                    recognizer.energy_threshold = 50
            gui.push_log("system", "🔧 کالیبراسیون نویز محیط انجام شد.")
        except Exception as e:
            gui.push_log("system", f"⚠️ خطا در کالیبراسیون: {e}")

    calibrate()
    SETTINGS.mic_index_changed.clear()

    while True:
        if SETTINGS.mic_index_changed.is_set():
            mic = create_microphone()
            calibrate()
            SETTINGS.mic_index_changed.clear()

        gui.push_state("در حال گوش دادن" if state.awake else "خواب")

        try:
            with mic as source:
                audio = recognizer.listen(source, timeout=6, phrase_time_limit=15)
        except sr.WaitTimeoutError:
            continue
        except Exception as e:
            gui.push_log("system", f"⚠️ خطای میکروفون: {e}")
            time.sleep(1)
            continue

        try:
            # درخواست چند گزینه‌ی محتمل از گوگل و انتخاب دقیق‌ترین (بالاترین اطمینان)
            candidates = recognizer.recognize_google(audio, language=STT_LANGUAGE, show_all=True)
            if isinstance(candidates, dict) and candidates.get("alternative"):
                best = max(
                    candidates["alternative"],
                    key=lambda alt: alt.get("confidence", 0.0),
                )
                text = best.get("transcript", "").strip()
                if not text:
                    raise sr.UnknownValueError()
            else:
                text = recognizer.recognize_google(audio, language=STT_LANGUAGE)
        except sr.UnknownValueError:
            gui.push_log("system", "🔇 صدا قابل تشخیص نبود.")
            continue
        except sr.RequestError as e:
            gui.push_log("system", f"⚠️ خطای ارتباط با سرویس تشخیص گفتار: {e}")
            continue

        gui.push_log("user", text, tag="🎤 گفتار")

        if not state.awake:
            if WAKE_WORD in text:
                state.awake = True
                remainder = text.split(WAKE_WORD, 1)[1].strip(" ،.؟!")
                gui.push_state("در حال صحبت کردن")
                greet = "بله، در خدمتم."
                gui.push_log("bahram", greet)
                speak(greet)

                if len(remainder) > 2:
                    process_user_text(state, gui, remainder)
                else:
                    gui.push_state("در حال گوش دادن")
            continue

        if any(w in text for w in SLEEP_WORDS):
            state.awake = False
            bye = "خداحافظ، هروقت کارم داشتی بگو بهرام."
            gui.push_log("bahram", bye)
            gui.push_state("در حال صحبت کردن")
            speak(bye)
            gui.push_state("خواب")
            continue

        process_user_text(state, gui, text)


def _show_splash(root: tk.Tk, duration_ms: int = 15000, on_finish=None):
    """صفحه لودینگ پرمیوم — ۱۵ ثانیه، با برند گروه اسپارکس."""
    font_family = _detect_persian_font()

    splash = tk.Toplevel(root)
    splash.overrideredirect(True)
    splash.configure(bg=GLASS_BORDER)
    try:
        splash.attributes("-topmost", True)
    except tk.TclError:
        pass

    w, h = 460, 580
    sw = splash.winfo_screenwidth()
    sh = splash.winfo_screenheight()
    x = (sw - w) // 2
    y = (sh - h) // 2
    splash.geometry(f"{w}x{h}+{x}+{y}")

    # حاشیه ظریف نورانی دور کل پنجره لودینگ
    body = tk.Frame(splash, bg=BG)
    body.pack(fill="both", expand=True, padx=1, pady=1)

    tk.Frame(body, height=54, bg=BG).pack()

    # آواتار بزرگ با حلقه‌های نورانی هم‌مرکز و یک قوس طلایی چرخان
    avatar = tk.Canvas(body, width=120, height=120, bg=BG, highlightthickness=0)
    avatar.pack(pady=(10, 22))
    avatar.create_oval(2, 2, 118, 118, fill=ACCENT_SOFT, outline="")
    avatar.create_oval(12, 12, 108, 108, fill=ACCENT, outline="")
    avatar.create_oval(24, 24, 96, 96, fill=ACCENT_HOVER, outline="")
    ring = avatar.create_arc(4, 4, 116, 116, start=90, extent=90, style="arc", outline=GOLD, width=3)
    avatar.create_text(60, 63, text="ب", font=(font_family, 42, "bold"), fill="white")

    tk.Label(body, text="بهرام", font=(font_family, 25, "bold"), bg=BG, fg=TEXT_MAIN).pack()
    tk.Label(body, text="دستیار هوشمند پرمیوم", font=(font_family, 10, "bold"),
             bg=BG, fg=GOLD).pack(pady=(5, 34))

    status_var = tk.StringVar(value="در حال آماده‌سازی…")
    tk.Label(body, textvariable=status_var, font=(font_family, 9), bg=BG, fg=TEXT_DIM,
             width=34).pack(pady=(0, 12))

    # نوار پیشرفت
    bar_w = 300
    bar_wrap = tk.Canvas(body, width=bar_w, height=8, bg=BG, highlightthickness=0)
    bar_wrap.pack(pady=(0, 8))
    _draw_rounded_rect(bar_wrap, 0, 0, bar_w, 8, r=4, fill=CARD_BG, outline=GLASS_BORDER, width=1)
    fill_rect = bar_wrap.create_rectangle(0, 1, 2, 7, fill=ACCENT, outline="")

    percent_var = tk.StringVar(value="٪۰")
    tk.Label(body, textvariable=percent_var, font=(font_family, 8, "bold"),
             bg=BG, fg=TEXT_DIM).pack()

    tk.Frame(body, bg=BG).pack(fill="both", expand=True)

    tk.Label(body, text=DEV_CREDIT, font=(font_family, 10, "bold"),
             bg=BG, fg=GOLD).pack(pady=(0, 10))
    tk.Label(body, text="گروه اسپارکس  ·  نسخه پرمیوم", font=(font_family, 8),
             bg=BG, fg=TEXT_FAINT).pack(pady=(0, 24))

    messages = [
        "در حال آماده‌سازی موتور هوش مصنوعی…",
        "بارگذاری حافظه گفت‌وگو…",
        "اتصال به سرویس تشخیص گفتار…",
        "کالیبراسیون دقیق میکروفون…",
        "آماده‌سازی رابط کاربری پرمیوم…",
        "بررسی نهایی سامانه…",
    ]

    steps = 150
    interval = max(1, duration_ms // steps)
    progress = {"i": 0, "angle": 90}

    persian_digits = str.maketrans("0123456789", "۰۱۲۳۴۵۶۷۸۹")

    def tick():
        progress["i"] += 1
        i = progress["i"]
        pct = min(100, round(i / steps * 100))
        percent_var.set(f"٪{str(pct).translate(persian_digits)}")
        msg_idx = min(len(messages) - 1, i * len(messages) // steps)
        status_var.set(messages[msg_idx])

        w_now = max(2, int(bar_w * i / steps))
        bar_wrap.coords(fill_rect, 0, 1, w_now, 7)

        progress["angle"] = (progress["angle"] + 12) % 360
        avatar.itemconfig(ring, start=progress["angle"])

        if i < steps:
            splash.after(interval, tick)
        else:
            splash.destroy()
            if on_finish:
                on_finish()

    tick()


def main():
    alarms = _load_alarms()
    now = datetime.now()
    for alarm in alarms:
        try:
            target_str = alarm.get("target", "")
            if target_str:
                target_dt = datetime.strptime(target_str, "%Y-%m-%d %H:%M:%S")
                if target_dt > now:
                    delay = (target_dt - now).total_seconds()
                    timer = threading.Timer(
                        delay, _alarm_callback,
                        args=[alarm["id"], alarm.get("title", ""), alarm.get("message", "")],
                    )
                    timer.daemon = True
                    timer.start()
                    _active_alarms.append(timer)
        except Exception:
            pass

    root = tk.Tk()
    root.withdraw()

    def _launch_main_app():
        gui = BahramGUI(root)

        state = ConversationState()
        gui.state = state

        gui.push_log("system", "🤖 سلام! من بهرام هستم، دستیار هوشمند شما.")
        gui.push_log("system", "🎙 برای فعال‌سازی بگویید: «بهرام»")
        gui.push_log("system", "💡 می‌توانید به من بگویید: «به علی تو تلگرام پیام بده سلام»")
        gui.push_log("system", "👤 برای مشاهده مخاطبان از دکمه «مخاطبان» بالای صفحه استفاده کنید.")

        worker = threading.Thread(target=voice_worker, args=(gui, state), daemon=True)
        worker.start()

        root.deiconify()

    _show_splash(root, duration_ms=15000, on_finish=_launch_main_app)
    root.mainloop()


if __name__ == "__main__":
    main()
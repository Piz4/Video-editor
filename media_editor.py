#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
VideoEditor (Windows向け)
- 動画: 切り抜き / 速度 / fps圧縮+フレームブレンドブラー / 解像度 / 音量 / GIF・WebM変換
- DaVinci Resolve タイムライン読み込み (FCP7 XML / FCPXML / OTIO) して書き出し
- 画像: リサイズ / クロップ / 回転 / 色調整 / ぼかし / 文字入れ / 形式変換
UIは質素・シンプル優先。処理は ffmpeg (imageio-ffmpeg 同梱バイナリ) と Pillow。
"""
import copy
import json
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import webbrowser
import tkinter as tk
import urllib.parse
import xml.etree.ElementTree as ET
from tkinter import filedialog, messagebox, ttk

try:
    from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageTk
except ImportError:  # start.bat が入れる想定。無い場合は案内して終了
    root = tk.Tk(); root.withdraw()
    messagebox.showerror("不足しています",
                         "Pillow が入っていません。\nコマンドプロンプトで次を実行してください:\n"
                         "python -m pip install Pillow imageio-ffmpeg")
    sys.exit(1)

RELEASE = 4  # 公開配布のたびに +1 する (旧Release 20までがプレリリース)
APP_NAME = f"VideoEditor Release {RELEASE}"
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


# exe化 (PyInstaller) した場合は exe のあるフォルダを基準にする
APP_DIR = (os.path.dirname(os.path.abspath(sys.executable))
           if getattr(sys, "frozen", False)
           else os.path.dirname(os.path.abspath(__file__)))


def ffmpeg_exe():
    # アプリフォルダに ffmpeg.exe を置いた場合はそちらを優先する
    # (同梱版が新しすぎてNVENCがドライバと合わない場合の差し替え用)
    for cand in (os.path.join(APP_DIR, "ffmpeg.exe"),
                 os.path.join(APP_DIR, "ffmpeg", "bin", "ffmpeg.exe")):
        if os.path.isfile(cand):
            return cand
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return shutil.which("ffmpeg") or "ffmpeg"


FFMPEG = ffmpeg_exe()
_probe_cache = {}


# ---------------------------------------------------------------- 設定
CONFIG_PATH = os.path.join(APP_DIR,
                           "media_editor_config.json")
CONFIG_DEFAULTS = {
    "temp_folder": "",              # 空 = OSの一時フォルダ (%TEMP%)
    "download_folder": "",          # 空 = アプリ内の downloads/
    "rife_path": "",                # 空 = 自動検出
    "ffmpeg_path": "",              # 空 = アプリ内ffmpeg.exe優先、無ければ同梱版
    "open_folder": "",              # 動画を開くダイアログの初期フォルダ
    "export_folder": "",            # 書き出しダイアログの初期フォルダ
    "frame_format": "JPEG 高画質",
    "encoder": "CPU (x264)",
    "blend_count": "自動",
    "blur_mode": "均等",          # 均等 / ブラーモード (残像)
    "blur_decay": "標準",         # ブラーモードの減衰: 弱い / 標準 / 強い
    "blur_fps": "なし",
    "download_height": "1080",      # URLダウンロードの最大高さ (0=制限なし)
    "open_folder_on_done": False,
    "keep_temp": False,             # デバッグ用: 一時ファイルを消さない
    "timeline_zoom": 30,            # タイムライン初期ズーム (px/秒)
    "resolution": "元のまま",       # 書き出し解像度の初期値
}


def load_config():
    cfg = dict(CONFIG_DEFAULTS)
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            cfg.update({k: v for k, v in data.items() if k in CONFIG_DEFAULTS})
    except Exception:
        pass
    return cfg


def save_config():
    try:
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(CONFIG, f, ensure_ascii=False, indent=2)
        return True
    except Exception:
        return False


CONFIG = load_config()
if (CONFIG.get("ffmpeg_path") or "").strip() and \
        os.path.isfile(CONFIG["ffmpeg_path"].strip()):
    FFMPEG = CONFIG["ffmpeg_path"].strip()


def dialog_dir(key, fallback_path=""):
    """ファイルダイアログの初期フォルダ。設定があれば優先し、
    無ければ fallback_path のフォルダ、それも無ければホーム。"""
    configured = (CONFIG.get(key) or "").strip()
    if configured and os.path.isdir(configured):
        return configured
    if fallback_path:
        folder = os.path.dirname(os.path.abspath(fallback_path))
        if os.path.isdir(folder):
            return folder
    return os.path.expanduser("~")


def make_temp_dir(prefix):
    """設定された一時フォルダ (無ければOS標準) に作業フォルダを作る。"""
    base = (CONFIG.get("temp_folder") or "").strip()
    if base:
        try:
            os.makedirs(base, exist_ok=True)
            return tempfile.mkdtemp(prefix=prefix, dir=base)
        except Exception:
            pass
    return tempfile.mkdtemp(prefix=prefix)


def cleanup_temp_dir(path):
    if path and not CONFIG.get("keep_temp"):
        shutil.rmtree(path, ignore_errors=True)



# ---------------------------------------------------------------- 共通ヘルパー
def parse_time_input(s, default=0.0):
    """'90' '1:30' '1:30.5' '0:01:30' を秒に。失敗したら default。"""
    if s is None:
        return default
    s = str(s).strip()
    if not s:
        return default
    try:
        parts = s.split(":")
        if len(parts) == 1:
            return float(parts[0])
        sec = 0.0
        for p in parts:
            sec = sec * 60 + float(p)
        return sec
    except ValueError:
        return default


def fmt_time(sec):
    sec = max(0.0, float(sec))
    m, s = divmod(sec, 60)
    h, m = divmod(int(m), 60)
    if h:
        return f"{h}:{m:02d}:{s:05.2f}"
    return f"{m}:{s:05.2f}"


def parse_rational(s, default=0.0):
    """FCPXML の '1001/24000s' '5s' '0s' を秒(float)に。"""
    if s is None:
        return default
    s = str(s).strip().rstrip("s")
    if not s:
        return default
    try:
        if "/" in s:
            a, b = s.split("/", 1)
            return float(a) / float(b)
        return float(s)
    except (ValueError, ZeroDivisionError):
        return default


def probe_media(path):
    """ffmpeg -i の出力から duration/fps/解像度/音声有無を読む。"""
    if path in _probe_cache:
        return _probe_cache[path]
    info = {"duration": 0.0, "fps": 0.0, "width": 0, "height": 0, "has_audio": False}
    try:
        p = subprocess.run([FFMPEG, "-hide_banner", "-i", path],
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace", creationflags=CREATE_NO_WINDOW, timeout=30)
        text = p.stderr or ""
    except Exception:
        _probe_cache[path] = info
        return info
    m = re.search(r"Duration:\s*(\d+):(\d+):([\d.]+)", text)
    if m:
        info["duration"] = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
    for line in text.splitlines():
        if "Video:" in line and not info["width"]:
            m = re.search(r"(\d{2,5})x(\d{2,5})", line)
            if m:
                info["width"], info["height"] = int(m.group(1)), int(m.group(2))
            m = re.search(r"([\d.]+)\s*fps", line) or re.search(r"([\d.]+)\s*tbr", line)
            if m:
                info["fps"] = float(m.group(1))
        if "Audio:" in line:
            info["has_audio"] = True
    _probe_cache[path] = info
    return info


def atempo_chain(speed):
    """atempo は 0.5〜2.0 までなのでチェーン化する。"""
    parts = []
    s = float(speed)
    while s > 2.0:
        parts.append("atempo=2.0"); s /= 2.0
    while s < 0.5:
        parts.append("atempo=0.5"); s /= 0.5
    if abs(s - 1.0) > 1e-6:
        parts.append(f"atempo={s:.6f}")
    return parts


def blend_frames(src_fps, out_fps, speed, blur, blend_count=0):
    """出力1フレームあたり何枚の元フレームを混ぜるか。
    blend_count=0 は自動 (間引く枚数ぶん)。指定すればその枚数を混ぜる。
    例: 240fps→60fps は step=4 → 自動で4枚。60fpsを2倍速(出力60)も2枚。"""
    step = speed * src_fps / out_fps if out_fps else 1.0
    if not blur or src_fps <= 0 or out_fps <= 0:
        return 1, step
    n = blend_count if blend_count and blend_count > 0 else int(round(step))
    return max(1, min(64, n)), step


def tmix_weights(n, blur_mode="equal", blur_decay=2.5):
    """tmix の weights 文字列 (古いフレーム → 新しいフレームの順)。
    equal: 全フレーム均等。decay (ブラーモード): 最新を一番濃くし、
    古いフレームほど指数的に薄くして残像にする。本体の動きは最新
    フレームが支配するので、fps感を落とさずに尾だけ付けられる。
    blur_decay は最古/最新の重み比を決める係数 (大きいほど減衰が強い)。"""
    if n < 2:
        return "1"
    if blur_mode != "decay":
        return " ".join(["1"] * n)
    k = max(0.1, min(8.0, float(blur_decay or 2.5)))
    return " ".join(f"{math.exp(-k * (n - 1 - i) / (n - 1)):.6g}"
                    for i in range(n))


def interp_filter_part(eff_fps, step, interp):
    """コマが足りない (step<1: 出力fps > 元fps×速度) ときの補完フィルタ。
    interp: none=複製 / blend=前後ブレンド / mci=モーション補完(ffmpeg) /
            rife=AI補完 (別パイプラインで処理するのでここでは複製)"""
    if step >= 0.99 or interp in ("none", "rife"):
        return f"fps={eff_fps:.3f}"
    if interp == "mci":
        return (f"minterpolate=fps={eff_fps:.3f}:mi_mode=mci:"
                f"me_mode=bidir:vsbmc=1")
    return f"minterpolate=fps={eff_fps:.3f}:mi_mode=blend"



def blur_via_interp_parts(src_fps, eff_fps, speed, blur, blend_count, blur_fps,
                          interp, setpts_part, blur_mode="equal",
                          blur_decay=2.5):
    """低fps素材を一度中間fpsまで補完してから混ぜて戻すブラー。
    例: 60fps素材を240fpsに補完 → 4フレーム混ぜて60fpsに戻すと
    シャッターブラーのような残像が付く。不要な条件では None。
    戻り値: (フィルタ部品リスト, 混ぜる枚数)"""
    if not blur or not blur_fps or eff_fps <= 0:
        return None
    if blur_fps <= eff_fps * 1.01 or blur_fps <= src_fps * speed * 1.01:
        return None  # 既にコマが足りている場合は通常のtmixで十分
    n = max(1, min(64, blend_count if blend_count and blend_count > 0
                   else int(round(blur_fps / eff_fps))))
    parts = []
    if setpts_part:
        parts.append(setpts_part)
    if interp == "mci":
        parts.append(f"minterpolate=fps={blur_fps:.3f}:mi_mode=mci:"
                     f"me_mode=bidir:vsbmc=1")
    else:  # blend / none / rife(タイムラインではブレンドに落とす)
        parts.append(f"minterpolate=fps={blur_fps:.3f}:mi_mode=blend")
    if n >= 2:
        weights = tmix_weights(n, blur_mode, blur_decay)
        parts.append(f"tmix=frames={n}:weights='{weights}'")
    parts.append(f"fps={eff_fps:.3f}")
    return parts, n

def build_video_filter(src_fps, out_fps, speed=1.0, blur=True, blend_count=0,
                       width=0, crop="", fmt="mp4", target_size=None,
                       interp="blend", blur_fps=0, blur_mode="equal",
                       blur_decay=2.5):
    """単体動画用の -vf 文字列と情報を返す。
    順序: クロップ/スケール → tmix(ブラー) → setpts(速度) → fps(圧縮)"""
    eff_fps = out_fps if out_fps and out_fps > 0 else (src_fps or 30.0)
    if fmt == "gif":
        eff_fps = min(eff_fps, 50.0)
    parts = []
    if crop:
        a, b = crop.split(":")
        parts.append(f"crop='min(iw,ih*{a}/{b})':'min(ih,iw*{b}/{a})'")
    if target_size and target_size[0] and target_size[1]:
        tw, th = target_size
        parts.append(f"scale={tw}:{th}:force_original_aspect_ratio=decrease")
        parts.append(f"pad={tw}:{th}:(ow-iw)/2:(oh-ih)/2")
    elif width:
        parts.append(f"scale={width}:-2")
    n, step = blend_frames(src_fps, eff_fps, speed, blur, blend_count)
    setpts_part = f"setpts=PTS/{speed:.6f}" if abs(speed - 1.0) > 1e-6 else None
    via = blur_via_interp_parts(src_fps, eff_fps, speed, blur, blend_count,
                                blur_fps, interp, setpts_part,
                                blur_mode, blur_decay)
    if via:
        via_parts, n = via
        parts += via_parts
    else:
        if n >= 2:
            weights = tmix_weights(n, blur_mode, blur_decay)
            parts.append(f"tmix=frames={n}:weights='{weights}'")
        if setpts_part:
            parts.append(setpts_part)
        # 出力fpsが高い/スローでコマが足りない場合は補完して生成する
        parts.append(interp_filter_part(eff_fps, step, interp))
    parts.append("scale=trunc(iw/2)*2:trunc(ih/2)*2")
    parts.append("setsar=1")
    return ",".join(parts), {"blend": n, "step": step, "out_fps": eff_fps,
                             "blur_via": blur_fps if via else 0}




# NVENC は ffmpeg/ドライバの組み合わせで使える引数が違うため、実際に
# 小さいテストエンコードを試して、通る方式を1つ選ぶ。全部ダメならCPUに落とす。
_NVENC_VARIANTS = [
    ("p5-vbr-cq", lambda crf: ["-preset", "p5", "-rc", "vbr",
                                "-cq", str(crf), "-b:v", "0"]),
    ("p5-constqp", lambda crf: ["-preset", "p5", "-rc", "constqp",
                                "-qp", str(crf)]),
    ("medium-vbr-cq", lambda crf: ["-preset", "medium", "-rc", "vbr",
                                   "-cq", str(crf), "-b:v", "0"]),
    ("p4-bitrate", lambda crf: ["-preset", "p4",
                                "-b:v", f"{max(2, 40 - crf)}M",
                                "-maxrate", f"{max(3, 48 - crf)}M",
                                "-bufsize", f"{max(6, 96 - 2 * crf)}M"]),
]
_nvenc_probe_cache = {"done": False, "variant": None, "detail": ""}


def probe_nvenc():
    """使えるNVENC方式名を返す。使えなければ None。結果はキャッシュ。"""
    if _nvenc_probe_cache["done"]:
        return _nvenc_probe_cache["variant"]
    _nvenc_probe_cache["done"] = True
    tmp = make_temp_dir("media_editor_nvenc_probe_")
    try:
        for name, make_args in _NVENC_VARIANTS:
            out = os.path.join(tmp, "probe.mp4")
            cmd = [FFMPEG, "-hide_banner", "-y",
                   "-f", "lavfi", "-i", "testsrc2=s=320x240:r=30:d=0.34",
                   "-c:v", "h264_nvenc"] + make_args(21) + \
                  ["-pix_fmt", "yuv420p", "-an", out]
            try:
                p = subprocess.run(cmd, capture_output=True, text=True,
                                   encoding="utf-8", errors="replace",
                                   creationflags=CREATE_NO_WINDOW, timeout=30)
            except Exception as e:
                _nvenc_probe_cache["detail"] = str(e)
                continue
            if p.returncode == 0 and os.path.exists(out) and \
                    os.path.getsize(out) > 1000:
                _nvenc_probe_cache["variant"] = name
                return name
            lines = [ln for ln in p.stderr.splitlines() if ln.strip()]
            picked = [ln for ln in lines
                      if any(k in ln.lower() for k in
                             ("nvenc", "driver", "error", "invalid"))]
            detail = []
            for ln in picked[-5:] + lines[-3:]:
                if ln not in detail:
                    detail.append(ln)
            _nvenc_probe_cache["detail"] = "\n".join(detail)
    finally:
        cleanup_temp_dir(tmp)
    return None


def nvenc_probe_detail():
    return _nvenc_probe_cache.get("detail", "")


def reprobe_nvenc():
    _nvenc_probe_cache.update(done=False, variant=None, detail="")
    return probe_nvenc()


def refresh_ffmpeg():
    """設定/配置の変更を反映して使用ffmpegを選び直す。"""
    global FFMPEG
    configured = (CONFIG.get("ffmpeg_path") or "").strip()
    FFMPEG = configured if configured and os.path.isfile(configured) \
        else ffmpeg_exe()
    _probe_cache.clear()
    _nvenc_probe_cache.update(done=False, variant=None, detail="")
    return FFMPEG


def ffmpeg_version_line():
    try:
        p = subprocess.run([FFMPEG, "-hide_banner", "-version"],
                           capture_output=True, text=True,
                           encoding="utf-8", errors="replace",
                           creationflags=CREATE_NO_WINDOW, timeout=15)
        lines = [ln for ln in p.stdout.splitlines() if ln.strip()]
        return lines[0] if lines else "(取得できませんでした)"
    except Exception as e:
        return f"(取得失敗: {e})"


def _nvenc_codec_args(crf):
    variant = probe_nvenc()
    if variant is None:
        return None
    make_args = dict(_NVENC_VARIANTS)[variant]
    return ["-c:v", "h264_nvenc"] + make_args(crf) + \
           ["-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "192k",
            "-movflags", "+faststart"]


def video_codec_args(fmt, crf, encoder="cpu"):
    """映像+音声コーデック引数。encoder=nvenc ならGPU (RTX等) でH.264圧縮。
    デコードとフィルタ (ブラー/補完) はCPUのまま。webm/gifは常にCPU。"""
    if fmt == "webm":
        return ["-c:v", "libvpx-vp9", "-crf", str(crf), "-b:v", "0",
                "-pix_fmt", "yuv420p", "-c:a", "libopus", "-b:a", "160k"]
    if encoder == "nvenc":
        args = _nvenc_codec_args(crf)
        if args:
            return args
        # NVENCが使えない環境では自動でCPU圧縮に落とす
    return ["-c:v", "libx264", "-preset", "medium", "-crf", str(crf),
            "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "192k",
            "-movflags", "+faststart"]

def build_single_cmd(src, dst, start, end, speed, out_fps, blur, blend_count,
                     width, crop, volume, mute, crf, fmt, src_info, interp="blend",
                     blur_fps=0, encoder="cpu", blur_mode="equal",
                     blur_decay=2.5):
    target = width if isinstance(width, tuple) else (width, 0)
    vf, info = build_video_filter(src_info.get("fps", 0), out_fps, speed, blur,
                                  blend_count, target[0], crop, fmt,
                                  target_size=target, interp=interp, blur_fps=blur_fps,
                                  blur_mode=blur_mode, blur_decay=blur_decay)
    cmd = [FFMPEG, "-hide_banner", "-y"]
    if start > 0:
        cmd += ["-ss", f"{start:.3f}"]
    if end and end > start:
        cmd += ["-t", f"{end - start:.3f}"]
    cmd += ["-i", src]
    if fmt == "gif":
        cmd += ["-filter_complex",
                f"[0:v]{vf},split[a][b];[a]palettegen[p];[b][p]paletteuse",
                "-loop", "0", dst]
        return cmd, info
    cmd += ["-vf", vf]
    if mute or not src_info.get("has_audio"):
        cmd += ["-an"]
    else:
        af = atempo_chain(speed)
        if abs(volume - 1.0) > 1e-6:
            af.append(f"volume={volume:.3f}")
        if af:
            cmd += ["-af", ",".join(af)]
    cmd += video_codec_args(fmt, crf, encoder)
    cmd.append(dst)
    return cmd, info



# ---------------------------------------------------------------- AI補完 (RIFE)
# FlowFrames と同じ RIFE を rife-ncnn-vulkan (Vulkan GPU、CUDA不要) で使う。
# 本体は大きいので同梱せず、アプリのフォルダに置いてもらう方式:
#   media-editor/rife/rife-ncnn-vulkan.exe (+ rife-v4.6 フォルダ)
#   または解凍したフォルダごと media-editor/ の中に入れる
RIFE_RELEASES_URL = "https://github.com/nihui/rife-ncnn-vulkan/releases"


def find_rife():
    """(exeパス, モデルフォルダ or None) を返す。見つからなければ (None, None)。"""
    base = APP_DIR
    candidates = []
    configured = (CONFIG.get("rife_path") or "").strip()
    if configured:
        if os.path.isdir(configured):
            candidates += [os.path.join(configured, "rife-ncnn-vulkan.exe"),
                           os.path.join(configured, "rife", "rife-ncnn-vulkan.exe")]
        else:
            candidates.append(configured)
    for root in (base, os.getcwd()):
        candidates += [os.path.join(root, "rife", "rife-ncnn-vulkan.exe"),
                       os.path.join(root, "rife-ncnn-vulkan.exe")]
        try:
            for name in os.listdir(root):
                p = os.path.join(root, name)
                if os.path.isdir(p) and "rife" in name.lower():
                    candidates.append(os.path.join(p, "rife-ncnn-vulkan.exe"))
                    candidates.append(os.path.join(p, "rife", "rife-ncnn-vulkan.exe"))
        except OSError:
            pass
    exe = next((c for c in candidates if os.path.exists(c)), None)
    if not exe:
        exe = shutil.which("rife-ncnn-vulkan") or shutil.which("rife-ncnn-vulkan.exe")
    if not exe:
        return None, None
    model = os.path.join(os.path.dirname(exe), "rife-v4.6")
    return exe, (model if os.path.isdir(model) else None)


def rife_ratio(src_fps, out_fps, speed):
    """必要な補完倍率。1以下なら補完不要 (0を返す)。
    例: 60fpsを0.25倍速で60fps出力 → 4倍。30fps→120fps → 4倍。"""
    if src_fps <= 0:
        return 0.0
    eff_out = out_fps if out_fps and out_fps > 0 else src_fps
    ratio = eff_out / (src_fps * speed)
    return ratio if ratio > 1.01 else 0.0


def _error_tail(lines):
    keys = ("error", "invalid", "driver", "not support", "failed",
            "could not", "no capable", "incompatible")
    picked = [ln for ln in lines
              if any(k in ln.lower() for k in keys)]
    out = []
    for ln in picked[-4:] + lines[-5:]:
        if ln not in out:
            out.append(ln)
    return "\n".join(out)


def write_error_log(title, detail="", cmd=None, returncode=None, tail=None):
    """書き出し失敗の詳細をアプリフォルダの export_error.log に追記する。
    問い合わせ対応用。書けなければ空文字を返す (本処理は止めない)。"""
    path = os.path.join(APP_DIR, "export_error.log")
    try:
        lines = ["", "=" * 72,
                 f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] {APP_NAME}",
                 f"stage: {title}"]
        if returncode is not None:
            lines.append(f"returncode: {returncode}")
        lines.append(f"python: {sys.version.split()[0]} ({sys.executable})")
        lines.append(f"app_dir: {APP_DIR}")
        lines.append(f"ffmpeg: {FFMPEG}")
        lines.append(f"temp_folder config: {CONFIG.get('temp_folder', '')!r}")
        lines.append(f"frame_format config: {CONFIG.get('frame_format', '')!r}")
        for label, folder in (("app_dir", APP_DIR),
                              ("temp_base", (CONFIG.get("temp_folder") or "").strip()
                               or tempfile.gettempdir())):
            try:
                usage = shutil.disk_usage(folder)
                lines.append(f"disk {label}: free {usage.free / 1e9:.1f}GB / "
                             f"total {usage.total / 1e9:.1f}GB ({folder})")
            except Exception:
                pass
        if cmd:
            lines.append("command: " + " ".join(str(a) for a in cmd))
        if detail:
            lines.append("detail:\n" + str(detail))
        if tail:
            lines.append("--- output tail ---")
            lines.extend(tail[-200:])
        with open(path, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        return path
    except Exception:
        return ""


def _logged_error(title, detail, cmd=None, returncode=None, tail=None):
    path = write_error_log(title, detail, cmd, returncode, tail)
    msg = str(detail) if detail else f"終了コード {returncode}"
    if path:
        msg += f"\n詳細ログ: {path}"
    err = RuntimeError(msg)
    err._logged = True
    err.returncode = returncode
    return err


def _fmt_eta(sec):
    if sec is None or sec < 0 or sec != sec or sec == float("inf"):
        return ""
    sec = int(round(sec))
    if sec < 60:
        return f"残り約{sec}秒"
    return f"残り約{sec // 60}分{sec % 60:02d}秒"


def _parse_ffmpeg_stats(line):
    stats = {}
    m = re.search(r"frame=\s*(\d+)", line)
    if m:
        stats["frame"] = int(m.group(1))
    m = re.search(r"fps=\s*([\d.]+)", line)
    if m:
        stats["fps"] = float(m.group(1))
    m = re.search(r"time=(\d+):(\d+):([\d.]+)", line)
    if m:
        stats["time"] = (int(m.group(1)) * 3600 + int(m.group(2)) * 60
                         + float(m.group(3)))
    m = re.search(r"speed=\s*([\d.]+)x", line)
    if m:
        stats["speed"] = float(m.group(1))
    return stats


def _stage_status(label, frac, frame=0, total_frames=0, speed=0.0,
                  eta_sec=None):
    parts = [label] if label else []
    if total_frames:
        parts.append(f"{frame}/{int(total_frames)}フレーム")
    elif frame:
        parts.append(f"{frame}フレーム")
    if frac is not None:
        parts.append(f"{min(100.0, max(0.0, frac * 100)):.0f}%")
    if speed:
        parts.append(f"{speed:.2f}x")
    eta = _fmt_eta(eta_sec)
    if eta:
        parts.append(eta)
    return " ".join(parts)


def _with_stats_period(cmd):
    if cmd and os.path.basename(str(cmd[0])).lower().startswith("ffmpeg") \
            and "-stats_period" not in cmd:
        return [cmd[0], "-stats_period", "0.25"] + list(cmd[1:])
    return cmd


def _run_stage(cmd, register, progress_cb=None, base=0.0, span=0.0,
               total_sec=0.0, status_cb=None, label="", total_frames=0,
               _retry=True):
    cmd = _with_stats_period(cmd)
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                            text=True, encoding="utf-8", errors="replace",
                            creationflags=CREATE_NO_WINDOW)
    register(proc)
    tail = []
    started = time.time()
    last_status = 0.0
    for line in proc.stderr:
        tail.append(line.rstrip()); tail = tail[-200:]
        stats = _parse_ffmpeg_stats(line)
        if not stats:
            continue
        frac = None
        if total_frames and stats.get("frame"):
            frac = stats["frame"] / total_frames
        elif total_sec > 0 and stats.get("time") is not None:
            frac = stats["time"] / total_sec
        if frac is not None:
            frac = min(1.0, max(0.0, frac))
            if progress_cb:
                progress_cb(base + span * frac)
        now = time.time()
        if status_cb and label and now - last_status >= 0.25:
            last_status = now
            eta = None
            if stats.get("speed") and total_sec > 0 \
                    and stats.get("time") is not None:
                eta = max(0.0, total_sec - stats["time"]) / stats["speed"]
            elif frac and frac > 0.02:
                eta = (now - started) * (1.0 - frac) / frac
            status_cb(_stage_status(label, frac, stats.get("frame", 0),
                                    total_frames, stats.get("speed", 0.0),
                                    eta))
    rc = proc.wait()
    register(None)
    if rc in (3221225477, -1073741819) and _retry and "-threads" not in cmd:
        # 一部環境で ffmpeg 9.0.2 が多スレッド処理中にアクセス違反で落ちる。
        # 分解・結合など全工程で、単一スレッドで1回だけやり直す。
        write_error_log(label or "ffmpeg stage",
                        "アクセス違反のため単一スレッドで再試行します",
                        cmd, rc, tail)
        if status_cb:
            status_cb("ffmpegがクラッシュしたため単一スレッドで再試行中…")
        retry_cmd = [cmd[0], "-threads", "1", "-filter_threads", "1"] + list(cmd[1:])
        return _run_stage(retry_cmd, register, progress_cb, base, span,
                          total_sec, status_cb, label, total_frames,
                          _retry=False)
    if rc != 0:
        raise _logged_error(label or "ffmpeg stage",
                            _error_tail(tail) or f"終了コード {rc}",
                            cmd, rc, tail)
    return rc


def _run_extract_stage(cmd, in_dir, register, progress_cb=None, base=0.0,
                       span=0.0, total_sec=0.0, status_cb=None, label="",
                       total_frames=0):
    """RIFE用のフレーム分解。ffmpegがアクセス違反 (0xC0000005) で落ちた
    環境向けに、途中フレームを消して単一スレッドで1回だけ再試行する。"""
    try:
        return _run_stage(cmd, register, progress_cb, base, span, total_sec,
                          status_cb, label, total_frames)
    except RuntimeError as e:
        if getattr(e, "returncode", None) not in (3221225477, -1073741819):
            raise
        if status_cb:
            status_cb("フレーム分解がクラッシュしたため単一スレッドで再試行中…")
        for path in list_frames(in_dir):
            try:
                os.remove(path)
            except OSError:
                pass
        retry_cmd = [cmd[0], "-threads", "1", "-filter_threads", "1"] + list(cmd[1:])
        return _run_stage(retry_cmd, register, progress_cb, base, span,
                          total_sec, status_cb, label, total_frames)


def count_frames(folder):
    try:
        return sum(1 for e in os.scandir(folder)
                   if e.name.lower().endswith(
                       (".png", ".jpg", ".jpeg", ".webp")))
    except OSError:
        return 0



# 補完フレームの形式: (拡張子, ffmpeg -q:v)  q:v は小さいほど高画質
FRAME_FORMATS = {
    "PNG (最高画質・大容量)": ("png", None),
    "JPEG 高画質": ("jpg", 2),
    "JPEG 標準": ("jpg", 5),
    "JPEG 軽量": ("jpg", 10),
}


def list_frames(folder):
    exts = (".png", ".jpg", ".jpeg", ".webp")
    return sorted(os.path.join(folder, f) for f in os.listdir(folder)
                  if f.lower().endswith(exts))


def _run_rife(exe, model, in_dir, out_dir, target, register,
              progress_cb, base, span, status_cb=None, label="AI補完中"):
    cmd = [exe, "-i", in_dir, "-o", out_dir, "-n", str(target)]
    if model:
        cmd += ["-m", model]
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL,
                            creationflags=CREATE_NO_WINDOW)
    register(proc)
    started = time.time()
    while proc.poll() is None:
        done = count_frames(out_dir)
        frac = min(1.0, done / max(1, target))
        progress_cb(base + span * frac)
        if status_cb:
            elapsed = max(0.01, time.time() - started)
            rate = done / elapsed
            eta = (target - done) / rate if rate > 0 and done else None
            status_cb(_stage_status(label, frac, done, target, 0.0, eta)
                      + (f" ({rate:.0f}フレーム/秒)" if done else ""))
        time.sleep(0.25)
    register(None)
    if proc.returncode != 0:
        raise _logged_error(
            label or "RIFE",
            f"RIFE が終了コード {proc.returncode} で失敗しました。"
            "GPUドライバが古いと落ちることがあります。\n"
            f"input frames: {count_frames(in_dir)}, "
            f"output frames: {count_frames(out_dir)}, target: {target}",
            cmd, proc.returncode)
    if status_cb:
        status_cb(_stage_status(label, 1.0, target, target))


def _frame_concat_list(frames, fps, list_path):
    with open(list_path, "w", encoding="utf-8") as f:
        for p in frames:
            f.write("file '" + p.replace("'", "'\\''") + "'\n")
            f.write(f"duration {1.0 / fps:.6f}\n")
        if frames:  # concat demuxer は最後の duration を無視するので繰り返す
            f.write("file '" + frames[-1].replace("'", "'\\''") + "'\n")
    return list_path


def parse_twitch_timestamp(url):
    """Twitch VOD URL の ?t=1h2m3s を秒に。無ければ None。"""
    m = re.search(r"[?&]t=(?:(\d+)h)?(?:(\d+)m)?(\d+)s", url)
    if not m:
        m2 = re.search(r"[?&]t=(\d+)(?:&|$)", url)
        return int(m2.group(1)) if m2 else None
    return int(m.group(1) or 0) * 3600 + int(m.group(2) or 0) * 60 + int(m.group(3))


def download_url_clip(url, dest_dir=None):
    """Twitchクリップ等のURLを yt-dlp でダウンロードしてファイルパスを返す。
    VOD URLに ?t= がある場合はその位置から60秒だけ取得する。"""
    try:
        import yt_dlp
    except ImportError:
        raise RuntimeError(
            "yt-dlp が入っていません。start.bat を新しいものに差し替えて起動するか、"
            "コマンドプロンプトで  python -m pip install yt-dlp  を実行してください。")
    if dest_dir is None:
        dest_dir = (CONFIG.get("download_folder") or "").strip()
        if not dest_dir:
            base = APP_DIR
            dest_dir = os.path.join(base, "downloads")
    os.makedirs(dest_dir, exist_ok=True)
    try:
        max_h = int(CONFIG.get("download_height") or 1080)
    except (TypeError, ValueError):
        max_h = 1080
    fmt = (f"bv*[height<={max_h}]+ba/b[height<={max_h}]/b"
           if max_h > 0 else "bv*+ba/b")
    opts = {
        "format": fmt,
        "merge_output_format": "mp4",
        "outtmpl": os.path.join(dest_dir, "%(title).80s-%(id)s.%(ext)s"),
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "restrictfilenames": True,
    }
    ts = parse_twitch_timestamp(url)
    is_clip = "/clip/" in url or "clips.twitch.tv" in url
    if ts is not None and not is_clip:
        # VOD全体は巨大なので、指定位置から60秒だけ
        from yt_dlp.utils import download_range_func
        opts["download_ranges"] = download_range_func(None, [(ts, ts + 60)])
        opts["force_keyframes_at_cuts"] = True
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=True)
        downloads = info.get("requested_downloads") or []
        if downloads and downloads[0].get("filepath"):
            return downloads[0]["filepath"]
        path = ydl.prepare_filename(info)
        if not os.path.exists(path):
            path = os.path.splitext(path)[0] + ".mp4"
        return path


def run_rife_export(src, dst, start, end, speed, out_fps, width, crop,
                    volume, mute, crf, fmt, src_info,
                    progress_cb, status_cb, register,
                    blur=True, blend_count=0, blur_fps=0, encoder="cpu",
                    frame_format="JPEG 高画質", blur_mode="equal",
                    blur_decay=2.5):
    """フレーム分解 → RIFEで生成 → 再結合。単体動画専用。
    blur_fps 指定時は中間fpsまで補完してから混ぜて出力fpsに戻す (ブラー)。"""
    exe, model = find_rife()
    if not exe:
        raise RuntimeError("rife-ncnn-vulkan が見つかりません")
    src_fps = src_info.get("fps") or 30.0
    eff_out = out_fps if out_fps and out_fps > 0 else src_fps
    if fmt == "gif":
        eff_out = min(eff_out, 50.0)
    via_blur = bool(blur and blur_fps and blur_fps > eff_out * 1.01
                    and blur_fps > src_fps * speed * 1.01)
    inter_fps = blur_fps if via_blur else eff_out
    ratio = inter_fps / (src_fps * speed)
    blend_n = (max(1, min(64, blend_count if blend_count and blend_count > 0
                           else int(round(blur_fps / eff_out))))
               if via_blur else 1)
    dur = end - start
    tmp = make_temp_dir("media_editor_rife_")
    try:
        in_dir = os.path.join(tmp, "in"); out_dir = os.path.join(tmp, "out")
        os.makedirs(in_dir); os.makedirs(out_dir)
        vf_parts = []
        if crop:
            a, b = crop.split(":")
            vf_parts.append(f"crop='min(iw,ih*{a}/{b})':'min(ih,iw*{b}/{a})'")
        res = width if isinstance(width, tuple) else (width, 0)
        if res[0] and res[1]:
            vf_parts.append(f"scale={res[0]}:{res[1]}:force_original_aspect_ratio=decrease")
            vf_parts.append(f"pad={res[0]}:{res[1]}:(ow-iw)/2:(oh-ih)/2")
        elif res[0]:
            vf_parts.append(f"scale={res[0]}:-2")
        vf_parts.append("scale=trunc(iw/2)*2:trunc(ih/2)*2")
        ext, qv = FRAME_FORMATS.get(frame_format, ("jpg", 2))
        status_cb("1/3 フレームに分解中…")
        extract_cmd = [FFMPEG, "-hide_banner", "-y", "-ss", f"{start:.3f}",
                       "-t", f"{dur:.3f}", "-i", src, "-vf", ",".join(vf_parts)]
        if qv is not None:
            extract_cmd += ["-q:v", str(qv)]
        extract_cmd.append(os.path.join(in_dir, "%08d." + ext))
        _run_extract_stage(extract_cmd, in_dir, register, progress_cb, 0, 15,
                           dur, status_cb=status_cb,
                           label="1/3 フレームに分解中…",
                           total_frames=int(dur * src_fps))
        frames = len(list_frames(in_dir))
        if frames < 2:
            raise RuntimeError("フレームが少なすぎます")
        target = max(frames + 1, int(round(frames * ratio)))
        status_cb(f"2/3 AI補完中… {frames} → {target} フレーム (GPU使用)")
        _run_rife(exe, model, in_dir, out_dir, target, register,
                  progress_cb, 15, 65, status_cb=status_cb,
                  label=f"2/3 AI補完中… {frames}→{target} (GPU)")
        made_frames = list_frames(out_dir)
        if len(made_frames) < 2:
            raise RuntimeError("RIFE の出力フレームがありません")
        status_cb("3/3 動画に結合中…")
        out_dur = dur / speed
        list_path = _frame_concat_list(made_frames, inter_fps,
                                       os.path.join(tmp, "frames.txt"))
        cmd = [FFMPEG, "-hide_banner", "-y",
               "-f", "concat", "-safe", "0", "-i", list_path,
               "-ss", f"{start:.3f}", "-t", f"{dur:.3f}", "-i", src]
        # concat入力は既定25fpsのタイムスタンプになるため、生成フレーム数から
        # 中間fpsの時刻を付け直す。これが無いと出力が240fpsでも動きは約25fpsになる。
        down_parts = ["settb=AVTB", f"setpts=N/({inter_fps:.3f}*TB)"]
        if via_blur and blend_n >= 2:
            weights = tmix_weights(blend_n, blur_mode, blur_decay)
            down_parts.append(f"tmix=frames={blend_n}:weights='{weights}'")
        down_parts.append(f"fps={eff_out:.3f}")
        if fmt == "gif":
            chain = ",".join(down_parts + ["split[a][b]"]) if down_parts else "split[a][b]"
            cmd += ["-filter_complex",
                    f"[0:v]{chain};[a]palettegen[p];[b][p]paletteuse",
                    "-loop", "0", "-t", f"{out_dur:.3f}", dst]
        else:
            cmd += ["-map", "0:v"]
            if down_parts:
                cmd += ["-vf", ",".join(down_parts)]
            if mute or not src_info.get("has_audio"):
                cmd += ["-an"]
            else:
                cmd += ["-map", "1:a"]
                af = atempo_chain(speed)
                if abs(volume - 1.0) > 1e-6:
                    af.append(f"volume={volume:.3f}")
                if af:
                    cmd += ["-af", ",".join(af)]
            cmd += video_codec_args(fmt, crf, encoder)
            cmd += ["-t", f"{out_dur:.3f}", dst]
        try:
            _run_stage(cmd, register, progress_cb, 80, 19, out_dur,
                       status_cb=status_cb, label="3/3 動画に結合中…",
                       total_frames=int(out_dur * eff_out))
        except RuntimeError:
            fallback = nvenc_fallback_cmd(cmd)
            if not fallback:
                raise
            if os.path.exists(dst):
                os.remove(dst)
            _run_stage(fallback, register, progress_cb, 80, 19, out_dur,
                       status_cb=status_cb,
                       label="3/3 結合中… (GPU失敗のためCPU圧縮)",
                       total_frames=int(out_dur * eff_out))
        progress_cb(100)
    finally:
        cleanup_temp_dir(tmp)


# ---------------------------------------------------------------- 画像処理
_FONT_CANDIDATES = [
    r"C:\Windows\Fonts\meiryo.ttc", r"C:\Windows\Fonts\YuGothM.ttc",
    r"C:\Windows\Fonts\msgothic.ttc", r"C:\Windows\Fonts\arial.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
]
TEXT_COLORS = {"白": (255, 255, 255), "黒": (0, 0, 0), "赤": (230, 30, 30),
               "黄": (255, 220, 0), "青": (40, 120, 255)}


def load_font(size):
    for p in _FONT_CANDIDATES:
        if os.path.exists(p):
            try:
                return ImageFont.truetype(p, max(8, int(size)))
            except Exception:
                pass
    return ImageFont.load_default()


def apply_image_ops(img, rotate=0, flip_h=False, flip_v=False, crop_ratio="",
                    brightness=1.0, contrast=1.0, saturation=1.0, sharpness=1.0,
                    blur_radius=0.0, grayscale=False, text="", text_size=48,
                    text_color="白", text_pos="下中央", scale_factor=1.0):
    im = img.convert("RGB")
    if crop_ratio:
        a, b = (float(x) for x in crop_ratio.split(":"))
        w, h = im.size
        cw = min(w, int(h * a / b)); ch = min(h, int(w * b / a))
        x = (w - cw) // 2; y = (h - ch) // 2
        im = im.crop((x, y, x + cw, y + ch))
    if rotate:
        im = im.rotate(-rotate, expand=True)  # 正の値=時計回り
    if flip_h:
        im = im.transpose(Image.FLIP_LEFT_RIGHT)
    if flip_v:
        im = im.transpose(Image.FLIP_TOP_BOTTOM)
    if abs(brightness - 1) > 1e-6:
        im = ImageEnhance.Brightness(im).enhance(brightness)
    if abs(contrast - 1) > 1e-6:
        im = ImageEnhance.Contrast(im).enhance(contrast)
    if abs(saturation - 1) > 1e-6:
        im = ImageEnhance.Color(im).enhance(saturation)
    if abs(sharpness - 1) > 1e-6:
        im = ImageEnhance.Sharpness(im).enhance(sharpness)
    if blur_radius > 0:
        im = im.filter(ImageFilter.GaussianBlur(blur_radius * scale_factor))
    if grayscale:
        im = im.convert("L").convert("RGB")
    if text.strip():
        size = max(8, int(text_size * scale_factor))
        font = load_font(size)
        d = ImageDraw.Draw(im)
        bbox = d.textbbox((0, 0), text, font=font)
        tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
        margin = max(6, int(16 * scale_factor))
        pos_map = {
            "左上": (margin, margin), "上中央": ((im.width - tw) // 2, margin),
            "右上": (im.width - tw - margin, margin),
            "中央": ((im.width - tw) // 2, (im.height - th) // 2),
            "左下": (margin, im.height - th - margin),
            "下中央": ((im.width - tw) // 2, im.height - th - margin),
            "右下": (im.width - tw - margin, im.height - th - margin),
        }
        x, y = pos_map.get(text_pos, pos_map["下中央"])
        color = TEXT_COLORS.get(text_color, (255, 255, 255))
        stroke = (0, 0, 0) if color != (0, 0, 0) else (255, 255, 255)
        d.text((x - bbox[0], y - bbox[1]), text, font=font, fill=color,
               stroke_width=max(1, size // 14), stroke_fill=stroke)
    return im


# ---------------------------------------------------------------- Resolveタイムライン
# .drp 本体は非公開形式(中身の編集情報は未公開のバイナリ)なので直接は読めない。
# 代わりに Resolve の File > Export > Timeline で出せる交換形式を読む:
#   FCP 7 XML (.xml) / Final Cut Pro X XML (.fcpxml) / OpenTimelineIO (.otio)
# 読めるのは「V1トラックのクリップ列・イン/アウト・速度・ギャップ」まで。
# カラーグレード / Fusion / タイトル / トランジション / 別トラックの音声は再現しない。
# クリップ自身の音声はそのまま使う。

def _path_from_url(url):
    if not url:
        return ""
    u = urllib.parse.unquote(str(url).strip())
    u = re.sub(r"^file://localhost", "", u)
    u = re.sub(r"^file://", "", u)
    if re.match(r"^/[A-Za-z]:", u):  # /C:/... -> C:/...
        u = u[1:]
    return u.replace("/", os.sep) if os.name == "nt" else u


def _clip(path, src_in, duration, speed=1.0, name=""):
    return {"path": path, "in": max(0.0, src_in), "duration": max(0.0, duration),
            "speed": speed if speed and speed > 0 else 1.0,
            "name": name or os.path.basename(path or ""), "gap": 0.0}


def parse_xmeml(path):
    """FCP7 XML (Resolve/Premiere が出す .xml)。フレーム数はシーケンスのレート基準。"""
    tree = ET.parse(path)
    root = tree.getroot()
    seq = root.find(".//sequence")
    if seq is None:
        raise ValueError("sequence が見つかりません")
    fps = 30.0
    rate = seq.find("rate")
    if rate is not None:
        tb = rate.findtext("timebase")
        if tb:
            fps = float(tb)
            if (rate.findtext("ntsc") or "").upper() == "TRUE":
                fps = fps * 1000.0 / 1001.0
    width = height = 0
    sc = seq.find(".//samplecharacteristics")
    if sc is not None:
        width = int(sc.findtext("width") or 0)
        height = int(sc.findtext("height") or 0)
    # file id -> pathurl (2回目以降のクリップは id 参照だけのことがある)
    file_paths = {}
    for f in root.iter("file"):
        pu = f.findtext("pathurl")
        if pu and f.get("id"):
            file_paths[f.get("id")] = _path_from_url(pu)
    video_tracks = seq.findall(".//media/video/track")
    if not video_tracks:
        raise ValueError("ビデオトラックが見つかりません")
    items = []
    for ci in video_tracks[0].findall("clipitem"):
        f = ci.find("file")
        p = ""
        if f is not None:
            p = _path_from_url(f.findtext("pathurl") or "") or file_paths.get(f.get("id"), "")
        start = int(ci.findtext("start") or 0)
        end = int(ci.findtext("end") or 0)
        cin = int(ci.findtext("in") or 0)
        speed = 1.0
        for eff in ci.findall(".//effect"):
            if (eff.findtext("effectid") or "") == "timeremap":
                for param in eff.findall("parameter"):
                    if (param.findtext("parameterid") or "") == "speed":
                        try:
                            # FCP7 XML の speed は % 表記 (242 なら 2.42倍)
                            speed = float(param.findtext("value") or 100.0) / 100.0
                        except ValueError:
                            pass
        if end > start:
            items.append((start, _clip(p, cin / fps, (end - start) / fps, speed,
                                       ci.findtext("name") or "")))
    items.sort(key=lambda x: x[0])
    clips, cursor = [], 0.0
    for start_f, c in items:
        gap = start_f / fps - cursor
        if gap > 0.04:
            clips.append({"path": "", "in": 0, "duration": gap, "speed": 1.0,
                          "name": "(空白)", "gap": gap})
            cursor += gap
        clips.append(c)
        cursor += c["duration"]
    return {"clips": clips, "fps": fps, "width": width, "height": height,
            "name": seq.findtext("name") or ""}


def parse_fcpxml(path):
    tree = ET.parse(path)
    root = tree.getroot()
    assets, formats = {}, {}
    for fmt in root.iter("format"):
        formats[fmt.get("id")] = (int(fmt.get("width") or 0), int(fmt.get("height") or 0),
                                  parse_rational(fmt.get("frameDuration")))
    for asset in root.iter("asset"):
        src = asset.get("src") or ""
        if not src:
            rep = asset.find("media-rep")
            if rep is not None:
                src = rep.get("src") or ""
        assets[asset.get("id")] = _path_from_url(src)
    seq = root.find(".//sequence")
    if seq is None:
        raise ValueError("sequence が見つかりません")
    width = height = 0
    fps = 0.0
    fmt = formats.get(seq.get("format"))
    if fmt:
        width, height, fd = fmt
        fps = 1.0 / fd if fd > 0 else 0.0
    spine = seq.find("spine")
    if spine is None:
        raise ValueError("spine が見つかりません")
    clips, cursor = [], None
    for el in list(spine):
        if el.tag == "gap":
            dur = parse_rational(el.get("duration"))
            if dur > 0.04:
                clips.append({"path": "", "in": 0, "duration": dur, "speed": 1.0,
                              "name": "(空白)", "gap": dur})
            offset = parse_rational(el.get("offset"))
            cursor = offset + dur if offset else (cursor or 0.0) + dur
            continue
        if el.tag not in ("asset-clip", "clip", "ref-clip"):
            continue  # transition などは無視 (ハードカットになる)
        dur = parse_rational(el.get("duration"))
        if dur <= 0:
            continue
        src_in = parse_rational(el.get("start"))
        speed = 1.0
        tm = el.find("timeMap")
        if tm is not None:
            pts = tm.findall("timept")
            if len(pts) >= 2:
                dv = parse_rational(pts[-1].get("value")) - parse_rational(pts[0].get("value"))
                dt = parse_rational(pts[-1].get("time")) - parse_rational(pts[0].get("time"))
                if dt > 0:
                    speed = dv / dt
        p = assets.get(el.get("ref"), "")
        if not p:  # clip の中に asset が入っている形
            a = el.find(".//asset")
            if a is not None:
                p = _path_from_url(a.get("src") or "")
        offset = parse_rational(el.get("offset"))
        if offset - (cursor or 0.0) > 0.04:
            g = offset - (cursor or 0.0)
            clips.append({"path": "", "in": 0, "duration": g, "speed": 1.0,
                          "name": "(空白)", "gap": g})
        clips.append(_clip(p, src_in, dur, speed, el.get("name") or ""))
        cursor = offset + dur
    return {"clips": clips, "fps": fps, "width": width, "height": height, "name": ""}


def parse_otio(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)

    def rt(t):
        if not t:
            return 0.0
        return float(t.get("value", 0)) / float(t.get("rate", 1) or 1)

    tracks = (data.get("tracks") or {}).get("children") or []
    vtrack = None
    for t in tracks:
        if (t.get("kind") or "").lower() == "video":
            vtrack = t
            break
    if vtrack is None and tracks:
        vtrack = tracks[0]
    if vtrack is None:
        raise ValueError("トラックが見つかりません")
    clips = []
    for item in vtrack.get("children") or []:
        schema = item.get("OTIO_SCHEMA") or ""
        sr = item.get("source_range") or {}
        dur = rt(sr.get("duration"))
        if "Gap" in schema:
            if dur > 0.04:
                clips.append({"path": "", "in": 0, "duration": dur, "speed": 1.0,
                              "name": "(空白)", "gap": dur})
            continue
        if "Clip" not in schema or dur <= 0:
            continue
        ref = item.get("media_reference") or {}
        if not ref.get("target_url"):
            refs = item.get("media_references") or {}
            for r in refs.values():
                if r.get("target_url"):
                    ref = r
                    break
        speed = 1.0
        for eff in item.get("effects") or []:
            if "LinearTimeWarp" in (eff.get("OTIO_SCHEMA") or ""):
                speed = float(eff.get("time_scalar") or 1.0)
        clips.append(_clip(_path_from_url(ref.get("target_url") or ""),
                           rt(sr.get("start_time")), dur, speed,
                           item.get("name") or ""))
    return {"clips": clips, "fps": 0.0, "width": 0, "height": 0,
            "name": data.get("name") or ""}


def parse_timeline(path):
    ext = os.path.splitext(path)[1].lower()
    if ext == ".otio":
        return parse_otio(path)
    if ext == ".fcpxml":
        return parse_fcpxml(path)
    if ext == ".xml":
        # 中身で判定 (fcpxml が .xml で来ることもある)
        with open(path, encoding="utf-8", errors="replace") as f:
            head = f.read(4096)
        if "<fcpxml" in head:
            return parse_fcpxml(path)
        return parse_xmeml(path)
    raise ValueError("対応形式は .xml (FCP7 XML) / .fcpxml / .otio です。\n"
                     ".drp は非公開形式のため直接読めません。Resolve で\n"
                     "ファイル > 書き出し > タイムライン から XML 等を出してください。")


def build_timeline_cmd(timeline, dst, out_fps, blur, blend_count, width,
                       volume, crf, fmt="mp4", interp="blend", blur_fps=0,
                       encoder="cpu", blur_mode="equal", blur_decay=2.5):
    """タイムラインのクリップ列を1本に連結して書き出す ffmpeg コマンド。
    各クリップに速度・fps圧縮・フレームブレンドブラーを個別適用する。"""
    clips = [c for c in timeline["clips"] if c["duration"] > 0]
    if not clips:
        raise ValueError("クリップがありません")
    # 出力サイズ: タイムライン設定 > 最初の実クリップ。width 指定があれば縮小
    tw, th = timeline.get("width") or 0, timeline.get("height") or 0
    first = next((c for c in clips if c["path"]), None)
    if (not tw or not th) and first:
        info = probe_media(first["path"])
        tw, th = info["width"] or 1920, info["height"] or 1080
    res = width if isinstance(width, tuple) else (width, 0)
    if res[0] and res[1]:
        tw, th = res
    elif res[0] and tw != res[0]:
        th = int(round(th * res[0] / tw / 2) * 2)
        tw = res[0]
    tw = max(2, tw - tw % 2); th = max(2, th - th % 2)
    eff_fps = out_fps if out_fps and out_fps > 0 else (timeline.get("fps") or 60.0)
    if fmt == "gif":
        eff_fps = min(eff_fps, 50.0)

    cmd = [FFMPEG, "-hide_banner", "-y"]
    inputs = []  # (kind, clip) kind: file / black / silence
    for c in clips:
        if c["gap"] or not c["path"]:
            cmd += ["-f", "lavfi", "-t", f"{c['duration']:.3f}",
                    "-i", f"color=c=black:s={tw}x{th}:r={eff_fps:.3f}"]
            inputs.append(("black", c))
            cmd += ["-f", "lavfi", "-t", f"{c['duration']:.3f}",
                    "-i", "anullsrc=channel_layout=stereo:sample_rate=48000"]
            inputs.append(("silence", c))
        else:
            cmd += ["-i", c["path"]]
            inputs.append(("file", c))
            if not probe_media(c["path"])["has_audio"]:
                cmd += ["-f", "lavfi", "-t", f"{c['duration']:.3f}",
                        "-i", "anullsrc=channel_layout=stereo:sample_rate=48000"]
                inputs.append(("silence", c))

    filters, concat_labels = [], []
    idx, seg = 0, 0
    total = 0.0
    while idx < len(inputs):
        kind, c = inputs[idx]
        dur = c["duration"]; total += dur
        if kind == "black":
            filters.append(f"[{idx}:v]fps={eff_fps:.3f},format=yuv420p,setsar=1[v{seg}]")
            filters.append(f"[{idx+1}:a]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo[a{seg}]")
            idx += 2
        else:
            info = probe_media(c["path"])
            src_fps = info["fps"] or eff_fps
            speed = c["speed"]
            src_dur = dur * speed
            n, step = blend_frames(src_fps, eff_fps, speed, blur, blend_count)
            vparts = [f"trim=start={c['in']:.3f}:end={c['in'] + src_dur:.3f}",
                      f"scale={tw}:{th}:force_original_aspect_ratio=decrease",
                      f"pad={tw}:{th}:(ow-iw)/2:(oh-ih)/2"]
            via = blur_via_interp_parts(
                src_fps, eff_fps, speed, blur, blend_count, blur_fps, interp,
                f"setpts=(PTS-STARTPTS)/{speed:.6f}", blur_mode, blur_decay)
            if via:
                vparts += via[0]
            else:
                if n >= 2:
                    weights = tmix_weights(n, blur_mode, blur_decay)
                    vparts.append(f"tmix=frames={n}:weights='{weights}'")
                vparts.append(f"setpts=(PTS-STARTPTS)/{speed:.6f}")
                vparts.append(interp_filter_part(eff_fps, step, interp))
            vparts += ["format=yuv420p", "setsar=1"]
            filters.append(f"[{idx}:v]" + ",".join(vparts) + f"[v{seg}]")
            if info["has_audio"]:
                aparts = [f"atrim=start={c['in']:.3f}:end={c['in'] + src_dur:.3f}",
                          "asetpts=PTS-STARTPTS"] + atempo_chain(speed)
                if abs(volume - 1.0) > 1e-6:
                    aparts.append(f"volume={volume:.3f}")
                aparts.append("aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo")
                filters.append(f"[{idx}:a]" + ",".join(aparts) + f"[a{seg}]")
                idx += 1
            else:
                filters.append(f"[{idx+1}:a]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo[a{seg}]")
                idx += 2
        concat_labels.append(f"[v{seg}][a{seg}]")
        seg += 1
    filters.append("".join(concat_labels) +
                   f"concat=n={seg}:v=1:a=1[vout][aout]")
    cmd += ["-filter_complex", ";".join(filters)]
    if fmt == "gif":
        cmd += ["-map", "[vout]", "-loop", "0", dst]
    else:
        cmd += ["-map", "[vout]", "-map", "[aout]"] + video_codec_args(fmt, crf, encoder) + [dst]
    return cmd, {"total": total, "out_fps": eff_fps, "size": (tw, th), "segments": seg}




def nvenc_fallback_cmd(cmd):
    """h264_nvenc を含むコマンドを libx264 版に変換する (GPU失敗時の再試行用)。"""
    if "h264_nvenc" not in cmd:
        return None
    out, i, crf = [], 0, "18"
    while i < len(cmd):
        a = cmd[i]
        if a == "h264_nvenc":
            out.append("libx264"); i += 1
        elif a in ("-preset", "-rc", "-b:v", "-maxrate", "-bufsize"):
            i += 2
        elif a in ("-cq", "-qp"):
            crf = cmd[i + 1]; i += 2
        else:
            out.append(a); i += 1
    # -c:v libx264 の直後に preset/crf を差し込む
    j = out.index("libx264")
    out[j + 1:j + 1] = ["-preset", "medium", "-crf", crf]
    return out


def _timeline_dims(timeline, width, fmt, out_fps):
    clips = [c for c in timeline["clips"] if c["duration"] > 0]
    if not clips:
        raise ValueError("クリップがありません")
    tw, th = timeline.get("width") or 0, timeline.get("height") or 0
    first = next((c for c in clips if c["path"]), None)
    if (not tw or not th) and first:
        info = probe_media(first["path"])
        tw, th = info["width"] or 1920, info["height"] or 1080
    res = width if isinstance(width, tuple) else (width, 0)
    if res[0] and res[1]:
        tw, th = res
    elif res[0] and tw != res[0]:
        th = int(round(th * res[0] / tw / 2) * 2)
        tw = res[0]
    tw = max(2, tw - tw % 2); th = max(2, th - th % 2)
    eff_fps = out_fps if out_fps and out_fps > 0 else (timeline.get("fps") or 60.0)
    if fmt == "gif":
        eff_fps = min(eff_fps, 50.0)
    return clips, tw, th, eff_fps


def build_segment_cmd(clip, seg_path, tw, th, eff_fps, blur, blend_count,
                      volume, crf, interp, blur_fps, encoder,
                      blur_mode="equal", blur_decay=2.5):
    """1クリップ分だけを書き出すコマンド。入力シークで必要部分だけ読む。"""
    dur = clip["duration"]
    cmd = [FFMPEG, "-hide_banner", "-y"]
    if clip["gap"] or not clip["path"]:
        cmd += ["-f", "lavfi", "-t", f"{dur:.3f}",
                "-i", f"color=c=black:s={tw}x{th}:r={eff_fps:.3f}",
                "-f", "lavfi", "-t", f"{dur:.3f}",
                "-i", "anullsrc=channel_layout=stereo:sample_rate=48000"]
        vf = f"fps={eff_fps:.3f},format=yuv420p,setsar=1"
        af = "aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo"
        cmd += ["-filter_complex", f"[0:v]{vf}[v];[1:a]{af}[a]",
                "-map", "[v]", "-map", "[a]"]
    else:
        info = probe_media(clip["path"])
        src_fps = info["fps"] or eff_fps
        speed = clip["speed"]
        src_dur = dur * speed
        # 末尾フレーム不足に備えて少し長めに読み、後段で正確に切る
        cmd += ["-ss", f"{clip['in']:.3f}", "-t", f"{src_dur + 0.5:.3f}",
                "-i", clip["path"]]
        if not info["has_audio"]:
            cmd += ["-f", "lavfi", "-t", f"{dur:.3f}",
                    "-i", "anullsrc=channel_layout=stereo:sample_rate=48000"]
        n, step = blend_frames(src_fps, eff_fps, speed, blur, blend_count)
        vparts = [f"scale={tw}:{th}:force_original_aspect_ratio=decrease",
                  f"pad={tw}:{th}:(ow-iw)/2:(oh-ih)/2"]
        via = blur_via_interp_parts(
            src_fps, eff_fps, speed, blur, blend_count, blur_fps, interp,
            f"setpts=(PTS-STARTPTS)/{speed:.6f}", blur_mode, blur_decay)
        if via:
            vparts += via[0]
        else:
            if n >= 2:
                weights = tmix_weights(n, blur_mode, blur_decay)
                vparts.append(f"tmix=frames={n}:weights='{weights}'")
            vparts.append(f"setpts=(PTS-STARTPTS)/{speed:.6f}")
            vparts.append(interp_filter_part(eff_fps, step, interp))
        vparts += ["format=yuv420p", "setsar=1",
                   "tpad=stop_mode=clone:stop=-1",
                   f"trim=end={dur:.3f}", "setpts=PTS-STARTPTS"]
        if info["has_audio"]:
            aparts = ["asetpts=PTS-STARTPTS"] + atempo_chain(speed)
            if abs(volume - 1.0) > 1e-6:
                aparts.append(f"volume={volume:.3f}")
            aparts.append("aresample=48000,"
                          "aformat=sample_fmts=fltp:channel_layouts=stereo")
            aparts.append(f"apad=whole_dur={dur:.3f},atrim=end={dur:.3f}")
            cmd += ["-filter_complex",
                    f"[0:v]{','.join(vparts)}[v];[0:a]{','.join(aparts)}[a]",
                    "-map", "[v]", "-map", "[a]"]
        else:
            af = "aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo"
            cmd += ["-filter_complex",
                    f"[0:v]{','.join(vparts)}[v];[1:a]{af}[a]",
                    "-map", "[v]", "-map", "[a]"]
    # 中間ファイルは二重圧縮の劣化を避けるため少し高画質に
    cmd += video_codec_args("mp4", min(crf, 16), encoder)
    cmd += ["-video_track_timescale", "90000", "-t", f"{dur:.3f}", seg_path]
    return cmd




def run_rife_segment(clip, seg_path, tw, th, eff_fps, blur, blend_count,
                     volume, crf, blur_fps, encoder, frame_format,
                     progress_cb, base, span, status_cb, register, work_dir,
                     blur_mode="equal", blur_decay=2.5):
    """1クリップをRIFE補完してセグメント動画にする。使ったエンコーダーを返す。
    補完が不要なクリップ (高速再生でコマが足りている等) は通常処理に落とす。"""
    exe, model = find_rife()
    if not exe:
        raise RuntimeError("rife-ncnn-vulkan が見つかりません")
    info = probe_media(clip["path"])
    src_fps = info["fps"] or eff_fps
    speed, dur = clip["speed"], clip["duration"]
    via_blur = bool(blur and blur_fps and blur_fps > eff_fps * 1.01
                    and blur_fps > src_fps * speed * 1.01)
    inter_fps = blur_fps if via_blur else eff_fps
    if inter_fps <= src_fps * speed * 1.01:
        cmd = build_segment_cmd(clip, seg_path, tw, th, eff_fps, blur,
                                blend_count, volume, crf, "blend", blur_fps,
                                encoder, blur_mode, blur_decay)
        try:
            _run_stage(cmd, register, progress_cb, base, span, dur,
                       status_cb=status_cb,
                       label=f"{clip['name']} 書き出し中…",
                       total_frames=int(dur * eff_fps))
        except RuntimeError:
            fallback = nvenc_fallback_cmd(cmd)
            if not fallback:
                raise
            _run_stage(fallback, register, progress_cb, base, span, dur,
                       status_cb=status_cb,
                       label=f"{clip['name']} 書き出し中… (CPU圧縮)",
                       total_frames=int(dur * eff_fps))
            return "cpu"
        return encoder
    blend_n = (max(1, min(64, blend_count if blend_count and blend_count > 0
                           else int(round(blur_fps / eff_fps))))
               if via_blur else 1)
    src_dur = dur * speed
    in_dir = os.path.join(work_dir, "in")
    out_dir = os.path.join(work_dir, "out")
    os.makedirs(in_dir, exist_ok=True)
    os.makedirs(out_dir, exist_ok=True)
    ext, qv = FRAME_FORMATS.get(frame_format, ("jpg", 2))
    vf = (f"scale={tw}:{th}:force_original_aspect_ratio=decrease,"
          f"pad={tw}:{th}:(ow-iw)/2:(oh-ih)/2,fps={src_fps:.3f},format=yuv420p")
    extract_cmd = [FFMPEG, "-hide_banner", "-y",
                   "-ss", f"{clip['in']:.3f}", "-t", f"{src_dur:.3f}",
                   "-i", clip["path"], "-vf", vf]
    if qv is not None:
        extract_cmd += ["-q:v", str(qv)]
    extract_cmd.append(os.path.join(in_dir, "%08d." + ext))
    _run_extract_stage(extract_cmd, in_dir, register, progress_cb, base,
                       span * 0.15, src_dur, status_cb=status_cb,
                       label=f"{clip['name']} フレームに分解中…",
                       total_frames=int(src_dur * src_fps))
    frames = len(list_frames(in_dir))
    if frames < 2:
        raise RuntimeError(f"クリップ {clip['name']} のフレームが少なすぎます")
    target = max(frames + 1, int(round(dur * inter_fps)))
    status_cb(f"AI補完中… {clip['name']} ({frames} → {target} フレーム)")
    _run_rife(exe, model, in_dir, out_dir, target, register,
              progress_cb, base + span * 0.15, span * 0.65,
              status_cb=status_cb,
              label=f"AI補完中… {clip['name']} {frames}→{target}")
    made = list_frames(out_dir)
    if len(made) < 2:
        raise RuntimeError("RIFE の出力フレームがありません")
    list_path = _frame_concat_list(made, inter_fps,
                                   os.path.join(work_dir, "frames.txt"))
    cmd = [FFMPEG, "-hide_banner", "-y",
           "-f", "concat", "-safe", "0", "-i", list_path]
    if info["has_audio"]:
        cmd += ["-ss", f"{clip['in']:.3f}", "-t", f"{src_dur:.3f}",
                "-i", clip["path"]]
    else:
        cmd += ["-f", "lavfi", "-t", f"{dur:.3f}",
                "-i", "anullsrc=channel_layout=stereo:sample_rate=48000"]
    vparts = ["settb=AVTB", f"setpts=N/({inter_fps:.3f}*TB)"]
    if via_blur and blend_n >= 2:
        weights = tmix_weights(blend_n, blur_mode, blur_decay)
        vparts.append(f"tmix=frames={blend_n}:weights='{weights}'")
    vparts += [f"fps={eff_fps:.3f}", "format=yuv420p", "setsar=1",
               "tpad=stop_mode=clone:stop=-1",
               f"trim=end={dur:.3f}", "setpts=PTS-STARTPTS"]
    if info["has_audio"]:
        aparts = ["asetpts=PTS-STARTPTS"] + atempo_chain(speed)
        if abs(volume - 1.0) > 1e-6:
            aparts.append(f"volume={volume:.3f}")
        aparts.append("aresample=48000,"
                      "aformat=sample_fmts=fltp:channel_layouts=stereo")
        aparts.append(f"apad=whole_dur={dur:.3f},atrim=end={dur:.3f}")
        af = ",".join(aparts)
    else:
        af = "aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo"
    cmd += ["-filter_complex",
            f"[0:v]{','.join(vparts)}[v];[1:a]{af}[a]",
            "-map", "[v]", "-map", "[a]"]
    cmd += video_codec_args("mp4", min(crf, 16), encoder)
    cmd += ["-video_track_timescale", "90000", "-t", f"{dur:.3f}", seg_path]
    try:
        _run_stage(cmd, register, progress_cb,
                   base + span * 0.8, span * 0.2, dur,
                   status_cb=status_cb,
                   label=f"{clip['name']} 結合中…",
                   total_frames=int(dur * eff_fps))
    except RuntimeError:
        fallback = nvenc_fallback_cmd(cmd)
        if not fallback:
            raise
        _run_stage(fallback, register, progress_cb,
                   base + span * 0.8, span * 0.2, dur,
                   status_cb=status_cb,
                   label=f"{clip['name']} 結合中… (CPU圧縮)",
                   total_frames=int(dur * eff_fps))
        return "cpu"
    return encoder


def run_timeline_export(timeline, dst, out_fps, blur, blend_count, width,
                        volume, crf, fmt, interp, blur_fps, encoder,
                        progress_cb, status_cb, register,
                        frame_format="JPEG 高画質", blur_mode="equal",
                        blur_decay=2.5):
    """クリップを1つずつ順番に書き出してから連結する。
    全クリップを1つのフィルタグラフに載せると、49クリップ級では
    同時デコードと補完でメモリ/スレッドが破綻して落ちるため。"""
    clips, tw, th, eff_fps = _timeline_dims(timeline, width, fmt, out_fps)
    total = sum(c["duration"] for c in clips)
    tmp = make_temp_dir("media_editor_tl_")
    use_encoder = encoder
    try:
        seg_paths, done = [], 0.0
        for i, clip in enumerate(clips, 1):
            seg_path = os.path.join(tmp, f"seg{i:04d}.mp4")
            status_cb(f"クリップ {i}/{len(clips)} 書き出し中… {clip['name']}")
            base = done / total * 95.0
            span = clip["duration"] / total * 95.0
            if interp == "rife" and clip["path"] and not clip["gap"]:
                work_dir = os.path.join(tmp, f"rife{i:04d}")
                os.makedirs(work_dir, exist_ok=True)
                try:
                    use_encoder = run_rife_segment(
                        clip, seg_path, tw, th, eff_fps, blur, blend_count,
                        volume, crf, blur_fps, use_encoder, frame_format,
                        progress_cb, base, span, status_cb, register, work_dir,
                        blur_mode, blur_decay)
                finally:
                    shutil.rmtree(work_dir, ignore_errors=True)
            else:
                cmd = build_segment_cmd(
                    clip, seg_path, tw, th, eff_fps, blur, blend_count,
                    volume, crf, "blend" if interp == "rife" else interp,
                    blur_fps, use_encoder, blur_mode, blur_decay)
                try:
                    _run_stage(cmd, register, progress_cb, base, span,
                               clip["duration"], status_cb=status_cb,
                               label=(f"クリップ {i}/{len(clips)} "
                                      f"{clip['name']} 書き出し中…"),
                               total_frames=int(clip["duration"] * eff_fps))
                except RuntimeError:
                    fallback = nvenc_fallback_cmd(cmd)
                    if not fallback:
                        raise
                    use_encoder = "cpu"
                    _run_stage(fallback, register, progress_cb, base, span,
                               clip["duration"], status_cb=status_cb,
                               label=(f"クリップ {i}/{len(clips)} "
                                      f"{clip['name']} 書き出し中… (CPU圧縮)"),
                               total_frames=int(clip["duration"] * eff_fps))
            seg_paths.append(seg_path)
            done += clip["duration"]
            progress_cb(done / total * 95.0)
        status_cb("クリップを連結中…")
        list_path = os.path.join(tmp, "list.txt")
        with open(list_path, "w", encoding="utf-8") as f:
            for p in seg_paths:
                f.write("file '" + p.replace("'", "'\\''") + "'\n")
        if fmt == "gif":
            cmd = [FFMPEG, "-hide_banner", "-y", "-f", "concat", "-safe", "0",
                   "-i", list_path, "-filter_complex",
                   "[0:v]split[a][b];[a]palettegen[p];[b][p]paletteuse",
                   "-loop", "0", dst]
            _run_stage(cmd, register, progress_cb, 95, 5, total,
                       status_cb=status_cb, label="クリップを連結中…",
                       total_frames=int(total * eff_fps))
        elif fmt == "webm":
            cmd = [FFMPEG, "-hide_banner", "-y", "-f", "concat", "-safe", "0",
                   "-i", list_path] + video_codec_args("webm", crf, "cpu") + [dst]
            _run_stage(cmd, register, progress_cb, 95, 5, total,
                       status_cb=status_cb, label="クリップを連結中…",
                       total_frames=int(total * eff_fps))
        else:
            cmd = [FFMPEG, "-hide_banner", "-y", "-f", "concat", "-safe", "0",
                   "-i", list_path, "-c", "copy",
                   "-movflags", "+faststart", dst]
            try:
                _run_stage(cmd, register, progress_cb, 95, 5, total,
                       status_cb=status_cb, label="クリップを連結中…",
                       total_frames=int(total * eff_fps))
            except RuntimeError:
                cmd = [FFMPEG, "-hide_banner", "-y", "-f", "concat", "-safe", "0",
                       "-i", list_path] + video_codec_args("mp4", crf, use_encoder) + [dst]
                try:
                    _run_stage(cmd, register, progress_cb, 95, 5, total,
                       status_cb=status_cb, label="クリップを連結中…",
                       total_frames=int(total * eff_fps))
                except RuntimeError:
                    fallback = nvenc_fallback_cmd(cmd)
                    if not fallback:
                        raise
                    _run_stage(fallback, register, progress_cb, 95, 5, total,
                               status_cb=status_cb,
                               label="クリップを連結中… (CPU圧縮)",
                               total_frames=int(total * eff_fps))
        progress_cb(100)
    finally:
        cleanup_temp_dir(tmp)


# ---------------------------------------------------------------- GUI 共通
INTERP_MODES = {"ブレンド補完": "blend", "モーション補完": "mci",
                "AI補完 (RIFE)": "rife", "補完なし": "none"}
BLUR_MODES = {"均等": "equal", "ブラーモード": "decay"}
BLUR_DECAYS = {"弱い": 1.6, "標準": 2.5, "強い": 3.6}
VIDEO_TYPES = [("動画", "*.mp4 *.mov *.mkv *.webm *.avi *.m4v *.ts *.wmv"),
               ("すべて", "*.*")]
IMAGE_TYPES = [("画像", "*.png *.jpg *.jpeg *.webp *.bmp *.gif"), ("すべて", "*.*")]


def parse_fps_var(s):
    s = str(s).strip()
    if not s or "まま" in s or "通り" in s:
        return 0.0
    try:
        return float(s)
    except ValueError:
        return 0.0


def parse_blend_count(s):
    s = str(s).strip()
    if not s or "自動" in s:
        return 0
    try:
        return max(1, min(64, int(float(s))))
    except ValueError:
        return 0


def parse_width_var(s):
    s = str(s).strip()
    if not s or "まま" in s:
        return 0
    try:
        return int(float(s))
    except ValueError:
        return 0


RESOLUTION_PRESETS = ["元のまま", "3840x2160 (4K)", "2560x1440 (QHD)",
                      "1920x1080 (FHD)", "1600x900", "1280x720 (HD)",
                      "960x540", "854x480", "640x360", "426x240", "カスタム"]


def _even_dim(value, limit):
    try:
        v = int(float(value))
    except (TypeError, ValueError):
        return 0
    v = max(16, min(limit, v))
    return v - v % 2


def parse_resolution(s, custom_w="", custom_h=""):
    """解像度指定を (幅, 高さ) に。元のままは (0, 0)。
    カスタムで高さ空欄なら幅だけ (高さは比率維持)。"""
    s = str(s).strip()
    if not s or "まま" in s:
        return (0, 0)
    if "カスタム" in s:
        w = _even_dim(custom_w, 7680) if str(custom_w).strip() else 0
        h = _even_dim(custom_h, 4320) if str(custom_h).strip() else 0
        return (w, h)
    m = re.match(r"(\d+)x(\d+)", s)
    if m:
        return (_even_dim(m.group(1), 7680), _even_dim(m.group(2), 4320))
    w = parse_width_var(s)
    return (w, 0) if w else (0, 0)


class ExportMixin:
    """ffmpeg を別スレッドで回し、進捗をキュー経由でUIに返す。"""
    def init_export(self):
        self.ui_queue = queue.Queue()
        self.proc = None
        self.exporting = False
        self._cancelled = False
        self.after(100, self._poll_queue)

    def _poll_queue(self):
        try:
            while True:
                kind, payload = self.ui_queue.get_nowait()
                if kind == "progress":
                    self.progress["value"] = payload
                elif kind == "status":
                    self.status_var.set(payload)
                elif kind == "done":
                    ok, msg, dst = payload
                    self.exporting = False
                    self.export_btn.config(state="normal")
                    self.cancel_btn.config(state="disabled")
                    self.progress["value"] = 100 if ok else 0
                    self.status_var.set(msg)
                    if ok:
                        if CONFIG.get("open_folder_on_done"):
                            try:
                                os.startfile(os.path.dirname(os.path.abspath(dst)))
                            except Exception:
                                pass
                        messagebox.showinfo("完了", f"書き出しました:\n{dst}")
                    elif msg != "キャンセルしました":
                        messagebox.showerror("書き出し失敗", msg)
                elif hasattr(self, "on_queue_msg"):
                    self.on_queue_msg(kind, payload)
        except queue.Empty:
            pass
        self.after(100, self._poll_queue)

    def _begin(self):
        if self.exporting:
            return False
        self.exporting = True
        self._cancelled = False
        self.export_btn.config(state="disabled")
        self.cancel_btn.config(state="normal")
        self.progress["value"] = 0
        self.status_var.set("書き出し中…")
        return True

    def _resolve_encoder(self, encoder):
        if encoder == "nvenc" and probe_nvenc() is None:
            self.status_var.set(
                "NVENCが使えない環境のためCPU圧縮で書き出します"
                " (GPUドライバ更新で直る場合があります)")
            return "cpu"
        return encoder

    def start_export(self, cmd, total_sec, dst):
        if self._begin():
            threading.Thread(target=self._run_ffmpeg, args=(cmd, total_sec, dst),
                             daemon=True).start()

    def start_job(self, job_fn, dst):
        """複数工程のジョブ (RIFE補完など)。job_fn(progress, status, register)"""
        if self._begin():
            threading.Thread(target=self._run_job, args=(job_fn, dst),
                             daemon=True).start()

    @staticmethod
    def _prepare_output(dst):
        """既存の出力先を退避する。キャンセル/失敗時に元へ戻すため。"""
        if dst and os.path.exists(dst):
            backup = f"{dst}.bak{os.getpid()}"
            try:
                os.replace(dst, backup)
                return backup
            except OSError:
                return None
        return None

    @staticmethod
    def _finish_output(dst, backup, ok):
        """成功: 退避を消す。失敗/キャンセル: 途中ファイルを消して退避を戻す。"""
        try:
            if ok:
                if backup and os.path.exists(backup):
                    os.remove(backup)
            else:
                if dst and os.path.exists(dst):
                    os.remove(dst)
                if backup and os.path.exists(backup):
                    os.replace(backup, dst)
        except OSError:
            pass

    def _run_job(self, job_fn, dst):
        backup = self._prepare_output(dst)
        ok = False
        try:
            job_fn(lambda p: self.ui_queue.put(("progress", p)),
                   lambda t: self.ui_queue.put(("status", t)),
                   lambda proc: setattr(self, "proc", proc))
            if self._cancelled:
                self.ui_queue.put(("done", (False, "キャンセルしました", dst)))
            elif os.path.exists(dst):
                ok = True
                self.ui_queue.put(("done", (True, "完了しました", dst)))
            else:
                self.ui_queue.put(("done", (False, "出力ファイルができませんでした", dst)))
        except Exception as e:
            if self._cancelled:
                msg = "キャンセルしました"
            elif getattr(e, "_logged", False):
                msg = str(e)
            else:
                path = write_error_log("export job", traceback.format_exc())
                msg = str(e) + (f"\n詳細ログ: {path}" if path else "")
            self.ui_queue.put(("done", (False, msg, dst)))
        finally:
            self._finish_output(dst, backup, ok)
            self.proc = None

    def _run_ffmpeg(self, cmd, total_sec, dst):
        backup = self._prepare_output(dst)
        attempts = [cmd]
        fallback = nvenc_fallback_cmd(cmd)
        if fallback:
            attempts.append(fallback)
        for attempt, cur in enumerate(attempts):
            tail = []
            try:
                if attempt:
                    self.ui_queue.put(("status", "GPU圧縮に失敗したためCPU圧縮で再試行中…"))
                    self.ui_queue.put(("progress", 0))
                started = time.time()
                last_status = 0.0
                self.proc = subprocess.Popen(
                    _with_stats_period(cur),
                    stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                    text=True, encoding="utf-8", errors="replace",
                    creationflags=CREATE_NO_WINDOW)
                for line in self.proc.stderr:
                    tail.append(line.rstrip())
                    tail = tail[-200:]
                    stats = _parse_ffmpeg_stats(line)
                    if stats and total_sec > 0 and stats.get("time") is not None:
                        frac = min(0.99, stats["time"] / total_sec)
                        self.ui_queue.put(("progress", frac * 100))
                        now = time.time()
                        if now - last_status >= 0.25:
                            last_status = now
                            eta = None
                            if stats.get("speed"):
                                eta = max(0.0, total_sec - stats["time"]) / stats["speed"]
                            elif frac > 0.02:
                                eta = (now - started) * (1 - frac) / frac
                            label = ("書き出し中… (CPU圧縮で再試行)"
                                     if attempt else "書き出し中…")
                            self.ui_queue.put(("status", _stage_status(
                                label, frac, stats.get("frame", 0), 0,
                                stats.get("speed", 0.0), eta)))
                rc = self.proc.wait()
                if rc == 0 and os.path.exists(dst):
                    self._finish_output(dst, backup, True)
                    self.ui_queue.put(("done", (True, "完了しました", dst)))
                    return
                if self._cancelled or rc in (-15, -9):
                    self._finish_output(dst, backup, False)
                    self.ui_queue.put(("done", (False, "キャンセルしました", dst)))
                    return
                if attempt + 1 < len(attempts):
                    # GPU失敗の途中ファイルを消してからCPUで再試行
                    if os.path.exists(dst):
                        os.remove(dst)
                    continue
                self._finish_output(dst, backup, False)
                msg = str(_logged_error(
                    "ffmpeg export",
                    _error_tail(tail) or f"ffmpeg が終了コード {rc} で失敗しました",
                    cur, rc, tail))
                self.ui_queue.put(("done", (False, msg, dst)))
                return
            except Exception as e:
                if attempt + 1 < len(attempts) and not self._cancelled:
                    if os.path.exists(dst):
                        os.remove(dst)
                    continue
                self._finish_output(dst, backup, False)
                if self._cancelled:
                    msg = "キャンセルしました"
                else:
                    path = write_error_log("ffmpeg export",
                                           traceback.format_exc(), cur)
                    msg = str(e) + (f"\n詳細ログ: {path}" if path else "")
                self.ui_queue.put(("done", (False, msg, dst)))
                return
            finally:
                self.proc = None

    def cancel_export(self):
        self._cancelled = True
        if self.proc:
            self.proc.terminate()
            self.status_var.set("キャンセル中…")


def add_settings(parent, row, fps_values, with_speed=False, with_crop=False):
    """速度/fps/ブラー/解像度/音量/画質/形式 の共通設定行。vars dict を返す。"""
    v = {}
    def label(r, text):
        ttk.Label(parent, text=text).grid(row=r, column=0, sticky="w", pady=2)
    if with_speed:
        label(row, "速度")
        v["speed"] = tk.StringVar(value="1.0")
        ttk.Combobox(parent, textvariable=v["speed"], width=10,
                     values=["0.25", "0.5", "0.75", "1.0", "1.25", "1.5", "2.0", "3.0", "4.0"]
                     ).grid(row=row, column=1, sticky="w", pady=2)
        ttk.Label(parent, text="倍 (2倍速+ブラーも可)").grid(row=row, column=2, sticky="w")
        row += 1
    label(row, "出力fps")
    v["fps"] = tk.StringVar(value=fps_values[0])
    ttk.Combobox(parent, textvariable=v["fps"], width=10, values=fps_values
                 ).grid(row=row, column=1, sticky="w", pady=2)
    ttk.Label(parent, text="例: 240→60 に圧縮").grid(row=row, column=2, sticky="w")
    row += 1
    label(row, "ブラー")
    v["blur"] = tk.BooleanVar(value=True)
    ttk.Checkbutton(parent, text="フレームを混ぜる", variable=v["blur"]
                    ).grid(row=row, column=1, sticky="w", pady=2)
    v["blend_count"] = tk.StringVar(value=str(CONFIG.get("blend_count", "自動")))
    ttk.Combobox(parent, textvariable=v["blend_count"], width=8,
                 values=["自動", "2", "3", "4", "6", "8", "12", "16", "24", "32", "48", "64"]
                 ).grid(row=row, column=2, sticky="w")
    ttk.Label(parent, text="枚ブレンド").grid(row=row, column=3, sticky="w")
    row += 1
    label(row, "ブラー方式")
    default_mode = str(CONFIG.get("blur_mode", "均等"))
    v["blur_mode"] = tk.StringVar(
        value=default_mode if default_mode in BLUR_MODES else "均等")
    ttk.Combobox(parent, textvariable=v["blur_mode"], width=14,
                 state="readonly", values=list(BLUR_MODES)
                 ).grid(row=row, column=1, sticky="w", pady=2)
    default_decay = str(CONFIG.get("blur_decay", "標準"))
    v["blur_decay"] = tk.StringVar(
        value=default_decay if default_decay in BLUR_DECAYS else "標準")
    ttk.Combobox(parent, textvariable=v["blur_decay"], width=8,
                 state="readonly", values=list(BLUR_DECAYS)
                 ).grid(row=row, column=2, sticky="w", pady=2)
    ttk.Label(parent, text="ブラーモード=残像 (減衰の強さ)").grid(
        row=row, column=3, sticky="w")
    row += 1
    label(row, "コマ補完")
    v["interp"] = tk.StringVar(value="ブレンド補完")
    ttk.Combobox(parent, textvariable=v["interp"], width=14, state="readonly",
                 values=list(INTERP_MODES)).grid(row=row, column=1, sticky="w", pady=2)
    ttk.Label(parent, text="fpsを上げる/スロー時に生成").grid(row=row, column=2, sticky="w")
    row += 1
    label(row, "中間fps")
    v["blur_fps"] = tk.StringVar(value=str(CONFIG.get("blur_fps", "なし")))
    ttk.Combobox(parent, textvariable=v["blur_fps"], width=14,
                 values=["なし", "120", "240", "480", "960"]
                 ).grid(row=row, column=1, sticky="w", pady=2)
    ttk.Label(parent, text="補完→混ぜて戻すブラー用").grid(row=row, column=2, sticky="w")
    row += 1
    label(row, "補完フレーム")
    v["frame_format"] = tk.StringVar(value=str(CONFIG.get("frame_format", "JPEG 高画質")))
    ttk.Combobox(parent, textvariable=v["frame_format"], width=20, state="readonly",
                 values=list(FRAME_FORMATS)).grid(row=row, column=1, columnspan=2,
                                                  sticky="w", pady=2)
    ttk.Label(parent, text="RIFE用・容量と画質").grid(row=row, column=3, sticky="w")
    row += 1
    label(row, "解像度")
    default_res = str(CONFIG.get("resolution", "元のまま"))
    v["resolution"] = tk.StringVar(
        value=default_res if default_res in RESOLUTION_PRESETS else "元のまま")
    ttk.Combobox(parent, textvariable=v["resolution"], width=16, state="readonly",
                 values=RESOLUTION_PRESETS).grid(row=row, column=1, sticky="w", pady=2)
    custom_frame = ttk.Frame(parent)
    custom_frame.grid(row=row, column=2, columnspan=2, sticky="w")
    v["custom_w"] = tk.StringVar(value="1280")
    v["custom_h"] = tk.StringVar(value="720")
    ttk.Entry(custom_frame, textvariable=v["custom_w"], width=7).pack(side="left")
    ttk.Label(custom_frame, text=" x ").pack(side="left")
    ttk.Entry(custom_frame, textvariable=v["custom_h"], width=7).pack(side="left")
    ttk.Label(custom_frame, text=" (カスタム時・高さ空欄で比率維持)",
              foreground="#555555").pack(side="left")
    row += 1
    if with_crop:
        label(row, "クロップ")
        v["crop"] = tk.StringVar(value="なし")
        ttk.Combobox(parent, textvariable=v["crop"], width=8, state="readonly",
                     values=["なし", "9:16", "1:1", "16:9", "4:3"]
                     ).grid(row=row, column=1, sticky="w", pady=2)
        ttk.Label(parent, text="解像度指定時は収まるよう黒帯が付きます",
                  foreground="#555555").grid(row=row, column=2, columnspan=2, sticky="w")
        row += 1
    label(row, "音量")
    v["volume"] = tk.DoubleVar(value=100)
    ttk.Scale(parent, from_=0, to=200, variable=v["volume"], length=140
              ).grid(row=row, column=1, sticky="w", pady=2)
    v["volume_label"] = ttk.Label(parent, text="100%")
    v["volume_label"].grid(row=row, column=2, sticky="w")
    v["volume"].trace_add("write", lambda *_: v["volume_label"].config(
        text=f"{int(v['volume'].get())}%"))
    if with_speed:
        v["mute"] = tk.BooleanVar(value=False)
        ttk.Checkbutton(parent, text="ミュート", variable=v["mute"]
                        ).grid(row=row, column=3, sticky="w")
    row += 1
    label(row, "画質(CRF)")
    v["crf"] = tk.DoubleVar(value=18)
    ttk.Scale(parent, from_=14, to=32, variable=v["crf"], length=140
              ).grid(row=row, column=1, sticky="w", pady=2)
    v["crf_label"] = ttk.Label(parent, text="18 (小さいほど高画質・大容量)")
    v["crf_label"].grid(row=row, column=2, columnspan=2, sticky="w")
    v["crf"].trace_add("write", lambda *_: v["crf_label"].config(
        text=f"{int(v['crf'].get())} (小さいほど高画質・大容量)"))
    row += 1
    label(row, "形式")
    v["fmt"] = tk.StringVar(value="mp4")
    fmt_frame = ttk.Frame(parent)
    fmt_frame.grid(row=row, column=1, columnspan=3, sticky="w")
    for f in ("mp4", "gif", "webm"):
        ttk.Radiobutton(fmt_frame, text=f, variable=v["fmt"], value=f).pack(side="left")
    row += 1
    label(row, "圧縮")
    v["encoder"] = tk.StringVar(value=str(CONFIG.get("encoder", "CPU (x264)")))
    ttk.Combobox(parent, textvariable=v["encoder"], width=14, state="readonly",
                 values=["CPU (x264)", "GPU (NVENC)"]
                 ).grid(row=row, column=1, sticky="w", pady=2)
    ttk.Label(parent, text="mp4のみGPU可・高速").grid(row=row, column=2, sticky="w")
    row += 1
    return v, row


def add_export_row(parent, row):
    export_btn = ttk.Button(parent, text="書き出し")
    export_btn.grid(row=row, column=0, pady=6, sticky="w")
    cancel_btn = ttk.Button(parent, text="キャンセル", state="disabled")
    cancel_btn.grid(row=row, column=1, pady=6, sticky="w")
    progress = ttk.Progressbar(parent, maximum=100, length=220)
    progress.grid(row=row, column=2, columnspan=2, pady=6, sticky="w")
    row += 1
    status_var = tk.StringVar(value="")
    ttk.Label(parent, textvariable=status_var, wraplength=420).grid(
        row=row, column=0, columnspan=4, sticky="w")
    return export_btn, cancel_btn, progress, status_var, row + 1




def trim_clip_edge(clip, edge, delta_sec, src_duration=0.0):
    """クリップ端のドラッグ用トリム。delta_sec はタイムライン上の移動量(秒)。
    edge='left' は開始位置、'right' は終了位置を動かす。成功したら True。"""
    speed = clip["speed"]
    if edge == "left":
        new_in = clip["in"] + delta_sec * speed
        max_in = clip["in"] + clip["duration"] * speed - 0.1 * speed
        new_in = max(0.0, min(new_in, max_in))
        clip["duration"] -= (new_in - clip["in"]) / speed
        clip["in"] = new_in
        return True
    if edge == "right":
        new_dur = clip["duration"] + delta_sec
        if src_duration:
            new_dur = min(new_dur, (src_duration - clip["in"]) / speed)
        clip["duration"] = max(0.1, new_dur)
        return True
    return False


class ClipEditorPanel(ttk.Frame):
    """横スクロール型タイムライン編集パネル (動画タブ/Resolveタブ共用)。
    クリップをドラッグで入れ替え、端をドラッグでカット、ルーラークリックで
    再生位置移動。追加 (ファイル/URL)・複製・削除・分割もできる。"""
    RULER_H = 24
    TRACK_Y = 32
    TRACK_H = 58

    def __init__(self, master, on_change=None, on_preview=None):
        super().__init__(master)
        self.clips = []
        self.on_change = on_change
        self.on_preview = on_preview   # (path, 時刻) を受け取るコールバック
        self._queue = queue.Queue()
        self._downloading = False
        self.selected = None
        self.playhead = 0.0            # タイムライン上の秒
        try:
            self.zoom = float(CONFIG.get("timeline_zoom") or 30)
        except (TypeError, ValueError):
            self.zoom = 30.0
        self._drag = None
        self._undo_stack = []
        self._redo_stack = []

        btns = ttk.Frame(self); btns.pack(fill="x")
        ttk.Button(btns, text="動画を追加", command=self.add_files,
                   takefocus=0).pack(side="left")
        ttk.Button(btns, text="削除", command=self.delete_selected,
                   takefocus=0).pack(side="left", padx=2)
        ttk.Button(btns, text="複製", command=self.duplicate_selected,
                   takefocus=0).pack(side="left", padx=2)
        ttk.Button(btns, text="再生位置で分割", command=self.split_at_playhead,
                   takefocus=0).pack(side="left", padx=2)
        self.undo_btn = ttk.Button(btns, text="↩ 戻す", command=self.undo,
                                   takefocus=0, state="disabled")
        self.undo_btn.pack(side="left", padx=(10, 2))
        self.redo_btn = ttk.Button(btns, text="やり直し ↪", command=self.redo,
                                   takefocus=0, state="disabled")
        self.redo_btn.pack(side="left", padx=2)
        ttk.Button(btns, text="タイムライン保存", command=self.save_timeline,
                   takefocus=0).pack(side="left", padx=(10, 2))
        ttk.Button(btns, text="開く", command=self.load_timeline,
                   takefocus=0).pack(side="left", padx=2)
        ttk.Label(btns, text="ズーム").pack(side="left", padx=(10, 2))
        self.zoom_var = tk.DoubleVar(value=self.zoom)
        ttk.Scale(btns, from_=3, to=200, variable=self.zoom_var, length=140,
                  command=self._on_zoom).pack(side="left")
        ttk.Button(btns, text="全体表示", command=self.fit_zoom,
                   takefocus=0).pack(side="left", padx=2)
        self.total_var = tk.StringVar(value="合計 0:00.00 / 0クリップ")
        ttk.Label(btns, textvariable=self.total_var).pack(side="right")

        url_row = ttk.Frame(self); url_row.pack(fill="x", pady=(4, 0))
        ttk.Label(url_row, text="URL").pack(side="left")
        self.url_var = tk.StringVar(value="")
        ttk.Entry(url_row, textvariable=self.url_var).pack(
            side="left", fill="x", expand=True, padx=4)
        self.url_btn = ttk.Button(url_row, text="URLから追加",
                                  command=self.add_from_url, takefocus=0)
        self.url_btn.pack(side="left")
        ttk.Label(url_row, text="Twitchクリップ等 (VODは ?t= から60秒)",
                  foreground="#555555").pack(side="left", padx=6)
        self.status_var = tk.StringVar(value="")
        ttk.Label(self, textvariable=self.status_var, foreground="#555555",
                  wraplength=900).pack(anchor="w")

        canvas_frame = ttk.Frame(self)
        canvas_frame.pack(fill="both", expand=True, pady=(2, 0))
        self.canvas = tk.Canvas(canvas_frame, height=self.TRACK_Y + self.TRACK_H + 8,
                                background="#2b2b2b", highlightthickness=0)
        self.hscroll = ttk.Scrollbar(canvas_frame, orient="horizontal",
                                     command=self.canvas.xview)
        self.canvas.config(xscrollcommand=self.hscroll.set)
        self.canvas.pack(fill="both", expand=True)
        self.hscroll.pack(fill="x")
        self.canvas.bind("<ButtonPress-1>", self._on_press)
        self.canvas.bind("<B1-Motion>", self._on_motion)
        self.canvas.bind("<ButtonRelease-1>", self._on_release)
        self.canvas.bind("<MouseWheel>", self._on_wheel)
        self.canvas.bind("<Shift-MouseWheel>", self._on_wheel)
        self.canvas.bind("<Control-MouseWheel>", self._on_wheel)
        self.bind_all("<Control-KeyPress-z>", self._on_undo_key, add="+")
        self.bind_all("<Control-KeyPress-Z>", self._on_undo_key, add="+")
        self.bind_all("<Control-KeyPress-y>", self._on_undo_key, add="+")
        self.canvas.bind("<Configure>", lambda _e: self.draw())

        edit = ttk.Frame(self); edit.pack(fill="x", pady=(4, 0))
        ttk.Label(edit, text="選択クリップ 開始").grid(row=0, column=0, sticky="w")
        self.in_var = tk.StringVar(value="0:00.00")
        ttk.Entry(edit, textvariable=self.in_var, width=10).grid(row=0, column=1)
        ttk.Label(edit, text="終了").grid(row=0, column=2, sticky="e")
        self.out_var = tk.StringVar(value="0:00.00")
        ttk.Entry(edit, textvariable=self.out_var, width=10).grid(row=0, column=3)
        ttk.Label(edit, text="速度").grid(row=0, column=4, sticky="e")
        self.clip_speed = tk.StringVar(value="1.0")
        ttk.Combobox(edit, textvariable=self.clip_speed, width=7,
                     values=["0.25", "0.5", "1.0", "1.5", "2.0", "3.0", "4.0"]
                     ).grid(row=0, column=5)
        ttk.Button(edit, text="適用", command=self.apply_clip,
                   takefocus=0).grid(
            row=0, column=6, padx=4)
        ttk.Label(edit, text="ドラッグ: 本体=入れ替え / 左右の端=カット / "
                             "ルーラー=再生位置",
                  foreground="#555555").grid(row=0, column=7, sticky="w", padx=8)
        self.after(150, self._poll)


    # ---- Undo/Redo ----
    def _snapshot(self):
        return (copy.deepcopy(self.clips), self.selected, self.playhead)

    def _push_undo(self, snapshot=None):
        self._undo_stack.append(snapshot or self._snapshot())
        self._undo_stack = self._undo_stack[-50:]
        self._redo_stack.clear()
        self._update_history_buttons()

    def _update_history_buttons(self):
        if hasattr(self, "undo_btn"):
            self.undo_btn.config(
                state="normal" if self._undo_stack else "disabled")
            self.redo_btn.config(
                state="normal" if self._redo_stack else "disabled")

    def _restore(self, snapshot):
        clips, selected, playhead = snapshot
        self.clips[:] = copy.deepcopy(clips)  # リストの同一性を保つ
        self.selected = selected if self.clips else None
        if self.selected is not None:
            self.selected = max(0, min(self.selected, len(self.clips) - 1))
        self.playhead = max(0.0, min(playhead, self.total_duration()))
        self.refresh()
        self._preview_at_playhead()
        self._update_history_buttons()

    def undo(self):
        if not self._undo_stack:
            return
        self._redo_stack.append(self._snapshot())
        self._restore(self._undo_stack.pop())
        self.status_var.set("戻しました (Ctrl+Yでやり直し)")

    def redo(self):
        if not self._redo_stack:
            return
        self._undo_stack.append(self._snapshot())
        self._restore(self._redo_stack.pop())
        self.status_var.set("やり直しました")

    def _on_undo_key(self, event):
        if not self.winfo_ismapped():
            return None
        focus = self.focus_get()
        if focus is not None and focus.winfo_class() in (
                "Entry", "TEntry", "Text"):
            return None
        if event.keysym.lower() == "y" or (event.state & 0x0001):
            self.redo()
        else:
            self.undo()
        return "break"

    # ---- タイムライン保存/読み込み ----
    def save_timeline(self):
        if not self.clips:
            messagebox.showwarning("保存できません", "クリップがありません")
            return
        dst = filedialog.asksaveasfilename(
            title="タイムラインを保存",
            initialfile="timeline.vetimeline.json",
            initialdir=dialog_dir("export_folder"),
            defaultextension=".json",
            filetypes=[("VideoEditorタイムライン", "*.vetimeline.json"),
                       ("JSON", "*.json"), ("すべて", "*.*")])
        if not dst:
            return
        data = {
            "app": "VideoEditor", "kind": "timeline", "version": 1,
            "playhead": self.playhead, "zoom": self.zoom,
            "selected": self.selected,
            "clips": [{k: c.get(k) for k in
                       ("name", "path", "in", "duration", "speed", "gap")}
                      for c in self.clips],
        }
        try:
            with open(dst, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=1)
            self.status_var.set(f"タイムラインを保存しました: {os.path.basename(dst)}")
        except Exception as e:
            messagebox.showerror("保存失敗", str(e))

    def load_timeline(self):
        src = filedialog.askopenfilename(
            title="タイムラインを開く",
            initialdir=dialog_dir("open_folder"),
            filetypes=[("VideoEditorタイムライン", "*.vetimeline.json *.json"),
                       ("すべて", "*.*")])
        if not src:
            return
        try:
            with open(src, encoding="utf-8") as f:
                data = json.load(f)
            raw_clips = data["clips"]
        except Exception as e:
            messagebox.showerror("読み込み失敗",
                                 f"タイムラインファイルを読めませんでした:\n{e}")
            return
        folder = os.path.dirname(os.path.abspath(src))
        clips, missing = [], 0
        for raw in raw_clips:
            path = raw.get("path") or ""
            if path and not os.path.exists(path):
                # プロジェクトと同じフォルダ / downloads から名前で探す
                for cand_dir in (folder, os.path.join(folder, "downloads"),
                                 os.path.join(APP_DIR, "downloads")):
                    cand = os.path.join(cand_dir, os.path.basename(path))
                    if os.path.exists(cand):
                        path = cand
                        break
            if path and not os.path.exists(path) and not raw.get("gap"):
                missing += 1
            clips.append({
                "name": raw.get("name") or os.path.basename(path) or "(空白)",
                "path": path,
                "in": float(raw.get("in") or 0.0),
                "duration": max(0.01, float(raw.get("duration") or 0.01)),
                "speed": float(raw.get("speed") or 1.0),
                "gap": bool(raw.get("gap")),
            })
        self._push_undo()
        self.clips[:] = clips
        self.selected = data.get("selected")
        if self.selected is None or not (0 <= self.selected < len(clips)):
            self.selected = 0 if clips else None
        self.playhead = max(0.0, min(float(data.get("playhead") or 0.0),
                                     self.total_duration()))
        if data.get("zoom"):
            self.zoom = max(3.0, min(200.0, float(data["zoom"])))
            self.zoom_var.set(self.zoom)
        self.refresh()
        self._preview_at_playhead()
        self.status_var.set(
            f"タイムラインを読み込みました: {len(clips)}クリップ"
            + (f" / 素材なし {missing}件 (赤表示)" if missing else ""))

    # ---- 外部API ----
    def set_clips(self, clips):
        self.clips = clips
        self._undo_stack.clear()
        self._redo_stack.clear()
        self._update_history_buttons()
        self.selected = 0 if clips else None
        self.playhead = 0.0
        self.refresh()
        self._preview_at_playhead()

    def add_clip(self, clip):
        self._push_undo()
        self.clips.append(clip)
        self.selected = len(self.clips) - 1
        self.playhead = self._clip_start(self.selected)
        self.refresh()
        self._preview_at_playhead()

    def refresh(self):
        total = sum(c["duration"] for c in self.clips)
        self.total_var.set(f"合計 {fmt_time(total)} / {len(self.clips)}クリップ"
                           f"  再生位置 {fmt_time(self.playhead)}")
        self._sync_edit_fields()
        self._update_history_buttons()
        self.draw()
        if self.on_change:
            self.on_change()

    # ---- 描画 ----
    def _clip_start(self, index):
        return sum(c["duration"] for c in self.clips[:index])

    def total_duration(self):
        return sum(c["duration"] for c in self.clips)

    def draw(self):
        cv = self.canvas
        cv.delete("all")
        total = self.total_duration()
        width = max(cv.winfo_width(), int(total * self.zoom) + 80)
        cv.config(scrollregion=(0, 0, width, self.TRACK_Y + self.TRACK_H + 8))
        # ルーラー
        step = 1
        while step * self.zoom < 70:
            step *= 2 if step < 10 else 5
            if step > 3600:
                break
        t = 0.0
        while t <= total + step:
            x = t * self.zoom
            cv.create_line(x, self.RULER_H - 8, x, self.RULER_H, fill="#888888")
            cv.create_text(x + 3, 4, text=fmt_time(t), anchor="nw",
                           fill="#bbbbbb", font=("Consolas", 8))
            t += step
        cv.create_line(0, self.RULER_H, width, self.RULER_H, fill="#555555")
        # クリップ
        colors = ["#3a6ea5", "#4a7c59", "#7c5a8a", "#a56a3a", "#3a8a8a"]
        x = 0.0
        for i, c in enumerate(self.clips):
            w = max(4.0, c["duration"] * self.zoom)
            y0, y1 = self.TRACK_Y, self.TRACK_Y + self.TRACK_H
            if c["gap"] or not c["path"]:
                fill, label = "#444444", "(空白)"
            else:
                fill = colors[i % len(colors)]
                label = c["name"]
                if not os.path.exists(c["path"]):
                    fill = "#8a3a3a"
                    label += " [素材なし]"
            outline = "#ffd94a" if i == self.selected else "#1a1a1a"
            ow = 3 if i == self.selected else 1
            cv.create_rectangle(x, y0, x + w, y1, fill=fill,
                                outline=outline, width=ow)
            # 端のトリムハンドル
            for hx in (x, x + w):
                cv.create_line(hx, y0, hx, y1, fill="#dddddd", width=2)
            if w > 34:
                speed = f" {c['speed']:g}倍速" if abs(c["speed"] - 1) > 1e-6 else ""
                cv.create_text(x + 5, y0 + 5, anchor="nw", fill="white",
                               font=("", 9), width=max(10, w - 10),
                               text=f"{i + 1}. {label}")
                cv.create_text(x + 5, y1 - 18, anchor="nw", fill="#e8e8e8",
                               font=("Consolas", 8),
                               text=f"{c['duration']:.2f}秒{speed}")
            x += w
        if not self.clips:
            cv.create_text(12, self.TRACK_Y + 18, anchor="nw", fill="#999999",
                           text="クリップがありません。「動画を追加」かURLから追加してください")
        # ドラッグ中の挿入位置
        if self._drag and self._drag.get("kind") == "move" and \
                self._drag.get("insert_x") is not None:
            ix = self._drag["insert_x"]
            cv.create_line(ix, self.RULER_H, ix, self.TRACK_Y + self.TRACK_H,
                           fill="#ffd94a", width=3)
        # 再生位置
        px = self.playhead * self.zoom
        cv.create_line(px, 0, px, self.TRACK_Y + self.TRACK_H + 4,
                       fill="#ff4a4a", width=2)
        cv.create_polygon(px - 6, 0, px + 6, 0, px, 9, fill="#ff4a4a")

    def _set_zoom(self, new_zoom):
        """再生バーの画面上の位置を保ったままズームする。
        再生バーが画面外なら中央に寄せる。"""
        new_zoom = max(3.0, min(200.0, new_zoom))
        if abs(new_zoom - self.zoom) < 1e-9:
            return
        cw = max(50, self.canvas.winfo_width())
        view_left = self.canvas.canvasx(0)
        screen_x = self.playhead * self.zoom - view_left
        if screen_x < 0 or screen_x > cw:
            screen_x = cw / 2
        self.zoom = new_zoom
        self.zoom_var.set(self.zoom)
        self.draw()
        total_w = max(cw, int(self.total_duration() * self.zoom) + 80)
        target_left = self.playhead * self.zoom - screen_x
        self.canvas.xview_moveto(max(0.0, min(1.0, target_left / total_w)))

    def _on_zoom(self, _=None):
        self._set_zoom(self.zoom_var.get())

    def fit_zoom(self):
        total = self.total_duration()
        w = max(200, self.canvas.winfo_width() - 20)
        if total > 0:
            self.zoom = max(3.0, min(200.0, w / total))
            self.zoom_var.set(self.zoom)
            self.canvas.xview_moveto(0)
            self.draw()

    def _on_wheel(self, event):
        if event.state & 0x0005:  # Ctrl or Shift: 再生バー基準ズーム
            factor = 1.15 if event.delta > 0 else 1 / 1.15
            self._set_zoom(self.zoom * factor)
            return "break"
        self.canvas.xview_scroll(-1 if event.delta > 0 else 1, "units")

    # ---- マウス操作 ----
    def _pos(self, event):
        return self.canvas.canvasx(event.x), event.y

    def _clip_at(self, x):
        acc = 0.0
        for i, c in enumerate(self.clips):
            w = c["duration"] * self.zoom
            if acc <= x < acc + w:
                return i, x - acc, w
            acc += w
        return None, 0, 0

    def _insertion(self, x):
        """ドラッグ先の挿入インデックスと表示x座標。"""
        acc = 0.0
        for i, c in enumerate(self.clips):
            w = c["duration"] * self.zoom
            if x < acc + w / 2:
                return i, acc
            acc += w
        return len(self.clips), acc

    def _on_press(self, event):
        x, y = self._pos(event)
        if y <= self.RULER_H:
            self._drag = {"kind": "playhead"}
            self._set_playhead(x / self.zoom)
            return
        i, offset, w = self._clip_at(x)
        if i is None:
            self._drag = {"kind": "playhead"}
            self._set_playhead(x / self.zoom)
            return
        self.selected = i
        c = self.clips[i]
        edge = None
        if offset <= 7:
            edge = "left"
        elif offset >= w - 7:
            edge = "right"
        if edge and c["path"] and not c["gap"]:
            src_dur = c.get("_src_dur") or probe_media(c["path"])["duration"]
            c["_src_dur"] = src_dur
            self._drag = {"kind": "trim", "index": i, "edge": edge,
                          "start_x": x, "orig": dict(c), "src_dur": src_dur,
                          "undo": self._snapshot()}
        else:
            self._drag = {"kind": "move", "index": i, "start_x": x,
                          "insert": i, "insert_x": None, "moved": False,
                          "undo": self._snapshot()}
            self._set_playhead(self._clip_start(i) + offset / self.zoom,
                               preview=False)
        self.refresh()
        self._preview_at_playhead()

    def _on_motion(self, event):
        if not self._drag:
            return
        x, _y = self._pos(event)
        kind = self._drag["kind"]
        if kind == "playhead":
            self._set_playhead(x / self.zoom)
        elif kind == "trim":
            c = self.clips[self._drag["index"]]
            orig = self._drag["orig"]
            c["in"], c["duration"] = orig["in"], orig["duration"]
            trim_clip_edge(c, self._drag["edge"],
                           (x - self._drag["start_x"]) / self.zoom,
                           self._drag["src_dur"])
            self.playhead = self._clip_start(self._drag["index"])
            self.refresh()
        elif kind == "move":
            if abs(x - self._drag["start_x"]) > 4:
                self._drag["moved"] = True
            insert, insert_x = self._insertion(x)
            self._drag["insert"], self._drag["insert_x"] = insert, insert_x
            self.draw()

    def _on_release(self, _event):
        if not self._drag:
            return
        drag, self._drag = self._drag, None
        if drag["kind"] == "move" and drag.get("moved"):
            i, insert = drag["index"], drag["insert"]
            if insert > i:
                insert -= 1
            if insert != i:
                self._push_undo(drag.get("undo"))
            clip = self.clips.pop(i)
            self.clips.insert(insert, clip)
            self.selected = insert
            self.playhead = self._clip_start(insert)
            self.status_var.set(f"クリップ {i + 1} を {insert + 1} 番目へ移動しました")
        elif drag["kind"] == "trim":
            c = self.clips[drag["index"]]
            if (abs(c["in"] - drag["orig"]["in"]) > 1e-9
                    or abs(c["duration"] - drag["orig"]["duration"]) > 1e-9):
                self._push_undo(drag.get("undo"))
            self._preview_at_playhead()
        self.refresh()

    def _set_playhead(self, sec, preview=True):
        self.playhead = max(0.0, min(sec, self.total_duration()))
        # 再生位置のあるクリップを選択状態にする
        acc = 0.0
        for i, c in enumerate(self.clips):
            if acc <= self.playhead < acc + c["duration"]:
                self.selected = i
                break
            acc += c["duration"]
        self.refresh()
        if preview:
            self._preview_at_playhead()

    def _preview_at_playhead(self):
        if not self.on_preview or not self.clips:
            return
        acc = 0.0
        for c in self.clips:
            if acc <= self.playhead < acc + c["duration"] or c is self.clips[-1]:
                if c["path"] and not c["gap"]:
                    t = c["in"] + (self.playhead - acc) * c["speed"]
                    self.on_preview(c["path"], max(0.0, t))
                return
            acc += c["duration"]

    # ---- 編集操作 ----
    def _sync_edit_fields(self):
        if self.selected is not None and 0 <= self.selected < len(self.clips):
            c = self.clips[self.selected]
            self.in_var.set(fmt_time(c["in"]))
            self.out_var.set(fmt_time(c["in"] + c["duration"] * c["speed"]))
            self.clip_speed.set(f"{c['speed']:g}")

    def add_files(self):
        paths = filedialog.askopenfilenames(
            title="動画を追加", filetypes=VIDEO_TYPES,
            initialdir=dialog_dir("open_folder"))
        new_clips = []
        for p in paths:
            info = probe_media(p)
            if info["duration"] > 0:
                clip = _clip(p, 0.0, info["duration"], 1.0, os.path.basename(p))
                clip["_src_dur"] = info["duration"]
                new_clips.append(clip)
        if new_clips:
            self._push_undo()
            self.clips.extend(new_clips)
        if paths:
            self.selected = len(self.clips) - 1
            self.playhead = self._clip_start(self.selected)
            self.refresh()
            self._preview_at_playhead()

    def add_from_url(self):
        url = self.url_var.get().strip()
        if not url or self._downloading:
            return
        self._downloading = True
        self.url_btn.config(state="disabled")
        self.status_var.set("ダウンロード中… (終わるまで待ってね)")
        def work():
            try:
                self._queue.put(("ok", download_url_clip(url)))
            except Exception as e:
                self._queue.put(("error", str(e)))
        threading.Thread(target=work, daemon=True).start()

    def _poll(self):
        try:
            while True:
                kind, payload = self._queue.get_nowait()
                self._downloading = False
                self.url_btn.config(state="normal")
                if kind == "ok":
                    info = probe_media(payload)
                    if info["duration"] > 0:
                        self.status_var.set(f"追加しました: {os.path.basename(payload)}")
                        self.url_var.set("")
                        clip = _clip(payload, 0.0, info["duration"], 1.0,
                                     os.path.basename(payload))
                        clip["_src_dur"] = info["duration"]
                        self.add_clip(clip)
                    else:
                        self.status_var.set("ダウンロードしたファイルを読めませんでした")
                else:
                    self.status_var.set("")
                    messagebox.showerror("ダウンロード失敗", payload)
        except queue.Empty:
            pass
        self.after(150, self._poll)

    def delete_selected(self):
        if self.selected is not None and self.clips:
            self._push_undo()
            del self.clips[self.selected]
            self.selected = min(self.selected, len(self.clips) - 1) \
                if self.clips else None
            self.playhead = min(self.playhead, self.total_duration())
            self.refresh()
            self._preview_at_playhead()

    def duplicate_selected(self):
        if self.selected is not None and self.clips:
            self._push_undo()
            self.clips.insert(self.selected + 1,
                              copy.deepcopy(self.clips[self.selected]))
            self.selected += 1
            self.refresh()

    def apply_clip(self):
        if self.selected is None or not self.clips:
            return
        c = self.clips[self.selected]
        if c["gap"] or not c["path"]:
            messagebox.showwarning("編集できません", "空白クリップは編集できません")
            return
        info = probe_media(c["path"])
        c["_src_dur"] = info["duration"]
        start = max(0.0, parse_time_input(self.in_var.get(), c["in"]))
        end = parse_time_input(self.out_var.get(),
                               c["in"] + c["duration"] * c["speed"])
        speed = parse_time_input(self.clip_speed.get(), 1.0) or 1.0
        speed = min(16.0, max(0.05, speed))
        if info["duration"]:
            end = min(end, info["duration"])
            start = min(start, max(0.0, info["duration"] - 0.05))
        if end <= start:
            messagebox.showwarning("範囲エラー", "終了は開始より後にしてください")
            return
        self._push_undo()
        c["in"], c["speed"] = start, speed
        c["duration"] = (end - start) / speed
        self.refresh()
        self._preview_at_playhead()

    def split_at_playhead(self):
        acc = 0.0
        for i, c in enumerate(self.clips):
            if acc < self.playhead < acc + c["duration"]:
                result = split_clip(self.clips, i, self.playhead - acc)
                if result is not None:
                    self._push_undo()
                    self.clips[:] = result
                    self.selected = i + 1
                    self.status_var.set("再生位置で分割しました")
                    self.refresh()
                    return
            acc += c["duration"]
        messagebox.showwarning("分割できません",
                               "再生位置をクリップの内側に置いてください")



def timeline_play_segments(clips, pos, fps=30, width=960, height=540,
                           volume=1.0):
    """再生位置から末尾までの再生区間リスト (空白/素材なしは黒画面)。"""
    if not clips:
        return []
    total = sum(c["duration"] for c in clips)
    if pos >= total - 0.05:
        pos = 0.0
    segments = []
    acc = 0.0
    for c in clips:
        end = acc + c["duration"]
        if end <= pos:
            acc = end
            continue
        offset = max(0.0, pos - acc)
        segments.append({
            "path": None if c["gap"] else c["path"],
            "start": c["in"] + offset * c["speed"],
            "duration": c["duration"] - offset,
            "speed": c["speed"],
            "timeline_start": acc + offset,
            "fps": fps or 30, "width": width or 960, "height": height or 540,
            "volume": volume,
        })
        acc = end
    return segments


class ZoomPreview(ttk.Frame):
    """拡大・パンできるプレビュー。ホイールで拡大縮小、ドラッグで移動、
    ダブルクリックでフィット⇔100%切替。"""
    def __init__(self, master, on_play=None):
        super().__init__(master)
        bar = ttk.Frame(self); bar.pack(fill="x", pady=(0, 4))
        self.play_btn = ttk.Button(bar, text="▶ 再生 (Space)",
                                   command=on_play, takefocus=0)
        self.play_btn.pack(side="left")
        ttk.Button(bar, text="フィット", command=self.set_fit,
                   takefocus=0).pack(
            side="left", padx=(10, 2))
        ttk.Button(bar, text="－", width=3, takefocus=0,
                   command=lambda: self.zoom_by(1 / 1.25)).pack(side="left")
        self.zoom_var = tk.StringVar(value="フィット")
        ttk.Label(bar, textvariable=self.zoom_var, width=9,
                  anchor="center").pack(side="left")
        ttk.Button(bar, text="＋", width=3, takefocus=0,
                   command=lambda: self.zoom_by(1.25)).pack(side="left")
        ttk.Button(bar, text="100%", takefocus=0,
                   command=lambda: self.set_zoom(1.0)).pack(
            side="left", padx=2)
        ttk.Label(bar, text="ホイール: 拡大縮小 / ドラッグ: 移動",
                  foreground="#555555").pack(side="left", padx=8)
        self.fps_var = tk.StringVar(value="")
        ttk.Label(bar, textvariable=self.fps_var,
                  foreground="#555555").pack(side="right", padx=4)
        body = ttk.Frame(self); body.pack(fill="both", expand=True)
        self.canvas = tk.Canvas(body, bg="#111111", highlightthickness=0)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        vsb = ttk.Scrollbar(body, orient="vertical",
                            command=self.canvas.yview)
        vsb.grid(row=0, column=1, sticky="ns")
        hsb = ttk.Scrollbar(body, orient="horizontal",
                            command=self.canvas.xview)
        hsb.grid(row=1, column=0, sticky="ew")
        self.canvas.config(xscrollcommand=hsb.set, yscrollcommand=vsb.set)
        body.columnconfigure(0, weight=1)
        body.rowconfigure(0, weight=1)
        self._image = None
        self._photo = None
        self._item = None
        self._last_size = None
        self._fps_count = 0
        self._fps_since = time.monotonic()
        self.zoom = None          # None = フィット、それ以外は原寸比
        self._resize_after = None
        self.canvas.bind("<Configure>", self._on_configure)
        self.canvas.bind("<MouseWheel>", self._on_wheel)
        self.canvas.bind("<Button-4>", lambda e: self.zoom_by(1.1))
        self.canvas.bind("<Button-5>", lambda e: self.zoom_by(1 / 1.1))
        self.canvas.bind("<ButtonPress-1>",
                         lambda e: (self.canvas.focus_set(),
                                    self.canvas.scan_mark(e.x, e.y)))
        self.canvas.bind("<B1-Motion>",
                         lambda e: self.canvas.scan_dragto(e.x, e.y, gain=1))
        self.canvas.bind("<Double-Button-1>", self._toggle_fit)

    def set_playing(self, playing):
        self.play_btn.config(text="⏸ 一時停止 (Space)" if playing
                             else "▶ 再生 (Space)")
        self._fps_count = 0
        self._fps_since = time.monotonic()
        if not playing:
            self.fps_var.set("")

    def set_image(self, image, fast=False):
        self._image = image
        if fast:
            self._fps_count += 1
            now = time.monotonic()
            if now - self._fps_since >= 0.5:
                fps = self._fps_count / (now - self._fps_since)
                self.fps_var.set(f"表示 {fps:.0f}fps")
                self._fps_count = 0
                self._fps_since = now
        self._render(fast=fast)

    def _fit_scale(self):
        if not self._image:
            return 1.0
        cw = max(50, self.canvas.winfo_width())
        ch = max(50, self.canvas.winfo_height())
        return min(cw / self._image.width, ch / self._image.height)

    def _render(self, fast=False):
        if not self._image:
            return
        scale = self._fit_scale() if self.zoom is None else self.zoom
        dw = max(1, int(self._image.width * scale))
        dh = max(1, int(self._image.height * scale))
        if (dw, dh) != self._image.size:
            im = self._image.resize(
                (dw, dh), Image.BILINEAR if fast else Image.LANCZOS)
        else:
            im = self._image
        self._photo = ImageTk.PhotoImage(im)
        cw = max(50, self.canvas.winfo_width())
        ch = max(50, self.canvas.winfo_height())
        x = max(0, (cw - dw) // 2)
        y = max(0, (ch - dh) // 2)
        if self._item is None:
            self._item = self.canvas.create_image(
                x, y, anchor="nw", image=self._photo)
        else:
            self.canvas.itemconfig(self._item, image=self._photo)
            self.canvas.coords(self._item, x, y)
        size = (max(dw, cw), max(dh, ch))
        if size != self._last_size:
            self._last_size = size
            self.canvas.config(scrollregion=(0, 0, size[0], size[1]))
        self.zoom_var.set("フィット" if self.zoom is None
                          else f"{self.zoom * 100:.0f}%")

    def set_fit(self):
        self.zoom = None
        self._render()
        self.canvas.xview_moveto(0); self.canvas.yview_moveto(0)

    def set_zoom(self, zoom):
        self.zoom = max(0.05, min(8.0, zoom))
        self._render()

    def zoom_by(self, factor):
        current = self._fit_scale() if self.zoom is None else self.zoom
        self.set_zoom(current * factor)

    def _toggle_fit(self, _event=None):
        if self.zoom is None:
            self.set_zoom(1.0)
        else:
            self.set_fit()

    def _on_wheel(self, event):
        self.zoom_by(1.1 if event.delta > 0 else 1 / 1.1)
        return "break"

    def _on_configure(self, _event=None):
        if self.zoom is None and self._image:
            if self._resize_after:
                self.after_cancel(self._resize_after)
            self._resize_after = self.after(60, self._render)


class PreviewPlaybackMixin:
    """補完なしのプレビュー再生 (音声付き)。
    使う側は _play_segments() で区間リストを返し、self.preview を持つ。"""
    def init_playback(self):
        self._play_queue = queue.Queue()
        self._playing = False
        self._play_proc = None
        self._audio_proc = None
        self._play_stop = threading.Event()
        self.bind_all("<KeyPress-space>", self._on_space_key, add="+")
        self.bind_all("<KeyRelease-space>", self._on_space_release, add="+")
        self.bind_all("<ButtonRelease-1>", self._on_any_click, add="+")
        self.after(8, self._poll_play_queue)

    def _space_is_playback(self):
        if not self.winfo_ismapped():
            return False
        focus = self.focus_get()
        return not (focus is not None and focus.winfo_class() in (
            "Entry", "TEntry", "Text", "Spinbox", "TSpinbox"))

    def _on_any_click(self, event):
        # ボタンクリック後にフォーカスをプレビューへ移し、
        # スペースでそのボタンが再実行されないようにする
        if not self.winfo_ismapped():
            return None
        try:
            cls = event.widget.winfo_class()
        except Exception:
            return None
        if cls in ("TButton", "Button", "TCheckbutton", "Checkbutton",
                   "TRadiobutton", "Radiobutton"):
            self.after_idle(lambda: self.preview.canvas.focus_set())
        return None

    def _on_space_release(self, _event=None):
        # フォーカス中のボタンがスペース解放で実行されるのを防ぐ
        return "break" if self._space_is_playback() else None

    def _on_space_key(self, _event=None):
        if not self._space_is_playback():
            return None
        self.toggle_play()
        return "break"

    def toggle_play(self):
        if self._playing:
            self.stop_playback()
            return
        segments = self._play_segments()
        if not segments:
            if hasattr(self, "status_var"):
                self.status_var.set(
                    "再生できません: 先に動画を開くか、"
                    "タイムラインにクリップを追加してください")
            return
        self._play_stop.clear()
        self._playing = True
        self.preview.set_playing(True)
        threading.Thread(target=self._play_thread, args=(segments,),
                         daemon=True).start()

    def stop_playback(self):
        self._play_stop.set()
        self._playing = False
        self._stop_audio()
        if self._play_proc is not None:
            try:
                self._play_proc.kill()
            except Exception:
                pass
        if hasattr(self, "preview"):
            self.preview.set_playing(False)

    def _poll_play_queue(self):
        latest = None
        ended = False
        play_error = None
        try:
            while True:
                item = self._play_queue.get_nowait()
                if item[0] == "frame":
                    latest = item
                elif item[0] == "ended":
                    ended = True
                elif item[0] == "play_error":
                    play_error = item[1]
        except queue.Empty:
            pass
        if play_error:
            self._playing = False
            self.preview.set_playing(False)
            if hasattr(self, "status_var"):
                self.status_var.set("プレビュー再生エラー (詳細はダイアログ)")
            messagebox.showerror("プレビュー再生エラー", play_error)
        if latest is not None and self._playing:
            _kind, image, pos = latest
            self.preview.set_image(image, fast=True)
            self._on_play_position(pos)
        if ended:
            self._playing = False
            self.preview.set_playing(False)
            self._on_play_finished()
        self.after(8, self._poll_play_queue)

    def _on_play_position(self, _pos):
        pass

    def _on_play_finished(self):
        pass

    def _prepare_segment_audio(self, seg, out_path):
        """区間の音声をwavに切り出す。無音区間は None。"""
        volume = seg.get("volume", 1.0)
        path = seg.get("path")
        if volume <= 0 or not path or not os.path.exists(path):
            return None
        if not probe_media(path).get("has_audio"):
            return None
        duration = max(0.01, seg["duration"])
        speed = seg.get("speed") or 1.0
        af = atempo_chain(speed)
        if abs(volume - 1.0) > 1e-6:
            af.append(f"volume={volume:.3f}")
        af += ["aresample=48000", f"apad=whole_dur={duration:.3f}",
               f"atrim=end={duration:.3f}"]
        cmd = [FFMPEG, "-hide_banner", "-loglevel", "error", "-y",
               "-ss", f"{seg.get('start', 0):.3f}",
               "-t", f"{duration * speed:.3f}", "-i", path,
               "-vn", "-af", ",".join(af), "-ac", "2",
               "-c:a", "pcm_s16le", out_path]
        try:
            p = subprocess.run(cmd, capture_output=True, timeout=120,
                               creationflags=CREATE_NO_WINDOW)
        except Exception:
            return None
        if p.returncode == 0 and os.path.exists(out_path) \
                and os.path.getsize(out_path) > 1000:
            return out_path
        return None

    def _start_audio(self, path):
        if not path:
            return
        try:
            if sys.platform.startswith("win"):
                import winsound
                winsound.PlaySound(path, winsound.SND_FILENAME
                                   | winsound.SND_ASYNC)
            elif sys.platform == "darwin":
                self._audio_proc = subprocess.Popen(
                    ["afplay", path], stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL)
            elif shutil.which("ffplay"):
                self._audio_proc = subprocess.Popen(
                    ["ffplay", "-nodisp", "-autoexit", "-loglevel", "error",
                     path], stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL)
        except Exception:
            pass

    def _stop_audio(self):
        try:
            if sys.platform.startswith("win"):
                import winsound
                winsound.PlaySound(None, winsound.SND_PURGE)
        except Exception:
            pass
        if self._audio_proc is not None:
            try:
                self._audio_proc.kill()
            except Exception:
                pass
            self._audio_proc = None

    def _play_thread(self, segments):
        completed = False
        tmp = make_temp_dir("media_editor_preview_")
        try:
            for i, seg in enumerate(segments):
                if self._play_stop.is_set():
                    return
                audio = self._prepare_segment_audio(
                    seg, os.path.join(tmp, f"seg{i:04d}.wav"))
                if self._play_stop.is_set():
                    return
                if not self._play_segment(seg, audio):
                    return
            completed = True
        finally:
            self._stop_audio()
            cleanup_temp_dir(tmp)
            self._play_proc = None
            if completed and not self._play_stop.is_set():
                self._play_queue.put(("ended",))

    def _play_segment(self, seg, audio_path=None):
        fps = max(1.0, min(60.0, seg.get("fps") or 30.0))
        src_w = seg.get("width") or 960
        src_h = seg.get("height") or 540
        width = min(768, src_w)
        height = max(2, int(width * src_h / max(1, src_w)) // 2 * 2)
        if height > 432:
            height = 432
            width = max(2, int(height * src_w / max(1, src_h)) // 2 * 2)
        duration = max(0.01, seg["duration"])
        speed = seg.get("speed") or 1.0
        if seg.get("path") and os.path.exists(seg["path"]):
            vf = (f"fps={fps:.3f},setpts=PTS/{speed:.4f},"
                  f"scale={width}:{height}:force_original_aspect_ratio=decrease,"
                  f"pad={width}:{height}:(ow-iw)/2:(oh-ih)/2,format=rgb24")
            cmd = [FFMPEG, "-hide_banner", "-loglevel", "error",
                   "-ss", f"{seg.get('start', 0):.3f}",
                   "-t", f"{duration * speed:.3f}", "-i", seg["path"],
                   "-vf", vf, "-an", "-f", "rawvideo", "-"]
        else:
            cmd = [FFMPEG, "-hide_banner", "-loglevel", "error",
                   "-f", "lavfi",
                   "-i", f"color=black:s={width}x{height}:r={fps:.3f}:d={duration:.3f}",
                   "-vf", "format=rgb24", "-an", "-f", "rawvideo", "-"]
        err_file = tempfile.TemporaryFile()
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE,
                                stderr=err_file,
                                creationflags=CREATE_NO_WINDOW)
        self._play_proc = proc
        frame_bytes = width * height * 3
        index = 0
        self._start_audio(audio_path)
        started = time.monotonic()
        try:
            while not self._play_stop.is_set():
                data = proc.stdout.read(frame_bytes)
                if not data or len(data) < frame_bytes:
                    break
                image = Image.frombytes("RGB", (width, height), data)
                pos = seg.get("timeline_start", 0.0) + index / fps
                self._play_queue.put(("frame", image, pos))
                index += 1
                deadline = started + index / fps
                wait = deadline - time.monotonic()
                if wait > 0.002:
                    time.sleep(wait)
                elif wait < -0.5:
                    started = time.monotonic() - index / fps
        finally:
            self._stop_audio()
            try:
                proc.kill()
            except Exception:
                pass
            self._play_proc = None
        if index == 0 and not self._play_stop.is_set():
            try:
                err_file.seek(0)
                tail = err_file.read().decode("utf-8", "replace")[-1200:]
            except Exception:
                tail = ""
            self._play_queue.put(("play_error",
                                  "プレビューのフレームを取得できませんでした。\n"
                                  f"対象: {seg.get('path') or '(空白)'}\n"
                                  f"開始 {seg.get('start', 0):.2f}秒 / "
                                  f"長さ {duration:.2f}秒\n\n{tail}"))
            err_file.close()
            return False
        err_file.close()
        return not self._play_stop.is_set()



class VideoTab(ttk.Frame, ExportMixin, PreviewPlaybackMixin):
    def __init__(self, master):
        super().__init__(master, padding=8)
        self.path = ""
        self.info = {}
        self._preview_token = 0
        self._preview_after = None
        self._photo = None

        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        left = ttk.Frame(self); left.grid(row=0, column=0, sticky="ns")
        right = ttk.Frame(self); right.grid(row=0, column=1, sticky="nsew", padx=(12, 0))

        ttk.Button(left, text="動画を開く", command=self.open_file).grid(
            row=0, column=0, sticky="w", pady=2)
        self.file_var = tk.StringVar(value="(未選択)")
        ttk.Label(left, textvariable=self.file_var, wraplength=300).grid(
            row=0, column=1, columnspan=3, sticky="w")
        self.info_var = tk.StringVar(value="")
        ttk.Label(left, textvariable=self.info_var).grid(
            row=1, column=0, columnspan=4, sticky="w", pady=2)

        ttk.Label(left, text="開始").grid(row=2, column=0, sticky="w", pady=2)
        self.start_var = tk.StringVar(value="0:00.00")
        ttk.Entry(left, textvariable=self.start_var, width=10).grid(row=2, column=1, sticky="w")
        ttk.Button(left, text="現在位置", command=lambda: self._set_time(self.start_var)
                   ).grid(row=2, column=2, sticky="w")
        ttk.Label(left, text="終了").grid(row=3, column=0, sticky="w", pady=2)
        self.end_var = tk.StringVar(value="0:00.00")
        ttk.Entry(left, textvariable=self.end_var, width=10).grid(row=3, column=1, sticky="w")
        ttk.Button(left, text="現在位置", command=lambda: self._set_time(self.end_var)
                   ).grid(row=3, column=2, sticky="w")
        ttk.Label(left, text="(秒 or 分:秒)").grid(row=3, column=3, sticky="w")

        self.vars, row = add_settings(
            left, 4, ["元のまま", "240", "120", "60", "30", "24"],
            with_speed=True, with_crop=True)
        self.estimate_var = tk.StringVar(value="")
        ttk.Label(left, textvariable=self.estimate_var, wraplength=380,
                  foreground="#555555").grid(row=row, column=0, columnspan=4, sticky="w", pady=4)
        row += 1
        (self.export_btn, self.cancel_btn, self.progress,
         self.status_var, row) = add_export_row(left, row)
        self.export_btn.config(command=self.export)
        self.cancel_btn.config(command=self.cancel_export)
        ttk.Button(left, text="現在の範囲をタイムラインに追加",
                   command=self.add_current_to_timeline).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=2)
        ttk.Button(left, text="タイムラインを書き出し",
                   command=self.export_timeline).grid(
            row=row, column=2, columnspan=2, sticky="w", pady=2)
        row += 1

        self.preview = ZoomPreview(right, on_play=self.toggle_play)
        self.preview.pack(fill="both", expand=True)
        self.scrub = tk.DoubleVar(value=0)
        self.scrub_scale = ttk.Scale(right, from_=0, to=1, variable=self.scrub,
                                     command=self._on_scrub)
        self.scrub_scale.pack(fill="x", pady=(6, 0))
        self.time_var = tk.StringVar(value="0:00.00")
        ttk.Label(right, textvariable=self.time_var).pack(anchor="w")
        ttk.Label(self, text="タイムライン (左から右へ連結)").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(8, 2))
        self.clip_panel = ClipEditorPanel(
            self, on_preview=lambda path, t: self._extract_preview_at(path, t))
        self.clip_panel.grid(row=2, column=0, columnspan=2, sticky="ew")

        for key in ("speed", "fps", "blur", "blend_count", "fmt", "interp", "blur_fps"):
            self.vars[key].trace_add("write", lambda *_: self._update_estimate())
        self.init_export()
        self.init_playback()

    def open_file(self):
        p = filedialog.askopenfilename(
            title="動画を開く", filetypes=VIDEO_TYPES,
            initialdir=dialog_dir("open_folder", self.path))
        if not p:
            return
        self.stop_playback()
        self.path = p
        self.info = probe_media(p)
        self.file_var.set(os.path.basename(p))
        fps = self.info["fps"]
        self.info_var.set(f"{self.info['width']}x{self.info['height']} / "
                          f"{fps:g}fps / {fmt_time(self.info['duration'])}"
                          + ("" if self.info["has_audio"] else " / 音声なし"))
        self.start_var.set("0:00.00")
        self.end_var.set(fmt_time(self.info["duration"]))
        self.scrub_scale.config(to=max(1.0, self.info["duration"]))
        self.scrub.set(0)
        self.time_var.set("0:00.00")
        self._extract_preview(0.0)
        self._update_estimate()

    def _play_segments(self):
        if not self.path:
            self._play_mode = "timeline"
            return timeline_play_segments(
                self.clip_panel.clips, self.clip_panel.playhead,
                volume=(0.0 if self.vars["mute"].get()
                        else self.vars["volume"].get() / 100.0))
        self._play_mode = "single"
        start = parse_time_input(self.start_var.get(), 0.0)
        end = parse_time_input(self.end_var.get(),
                               self.info.get("duration", 0))
        pos = self.scrub.get()
        if pos < start or pos >= end - 0.05:
            pos = start
        if end - pos <= 0.01:
            return []
        return [{"path": self.path, "start": pos, "duration": end - pos,
                 "speed": 1.0, "timeline_start": pos,
                 "fps": self.info.get("fps") or 30,
                 "width": self.info.get("width") or 960,
                 "height": self.info.get("height") or 540,
                 "volume": (0.0 if self.vars["mute"].get()
                            else self.vars["volume"].get() / 100.0)}]

    def _on_play_position(self, pos):
        if getattr(self, "_play_mode", "single") == "timeline":
            now = time.time()
            if now - getattr(self, "_last_playhead_refresh", 0) >= 0.1:
                self._last_playhead_refresh = now
                self.clip_panel._set_playhead(pos, preview=False)
            else:
                self.clip_panel.playhead = pos
            return
        self.scrub.set(pos)
        self.time_var.set(fmt_time(pos))

    def _set_time(self, var):
        var.set(fmt_time(self.scrub.get()))

    def _on_scrub(self, _=None):
        if getattr(self, "_playing", False):
            self.stop_playback()
        self.time_var.set(fmt_time(self.scrub.get()))
        if self._preview_after:
            self.after_cancel(self._preview_after)
        self._preview_after = self.after(350, lambda: self._extract_preview(self.scrub.get()))

    def _extract_preview(self, t):
        self._extract_preview_at(self.path, t)

    def _extract_preview_at(self, path, t):
        if not path:
            return
        self._preview_token += 1
        token = self._preview_token
        def work():
            tmp = os.path.join(tempfile.gettempdir(), f"media_editor_prev_{token}.jpg")
            try:
                subprocess.run([FFMPEG, "-hide_banner", "-y", "-ss", f"{t:.3f}",
                                "-i", path, "-frames:v", "1",
                                "-vf", "scale=1600:-2", tmp],
                               capture_output=True, creationflags=CREATE_NO_WINDOW,
                               timeout=30)
                if os.path.exists(tmp):
                    self.ui_queue.put(("preview", (token, tmp)))
            except Exception:
                pass
        threading.Thread(target=work, daemon=True).start()

    def on_queue_msg(self, kind, payload):
        if kind == "preview":
            token, tmp = payload
            if token != self._preview_token:
                return
            try:
                im = Image.open(tmp)
                im.load()
                self.preview.set_image(im.copy())
            except Exception:
                pass

    def _params(self):
        speed = parse_time_input(self.vars["speed"].get(), 1.0) or 1.0
        return {
            "speed": min(16.0, max(0.05, speed)),
            "out_fps": parse_fps_var(self.vars["fps"].get()),
            "blur": self.vars["blur"].get(),
            "blend_count": parse_blend_count(self.vars["blend_count"].get()),
            "resolution": parse_resolution(self.vars["resolution"].get(),
                                       self.vars["custom_w"].get(),
                                       self.vars["custom_h"].get()),
            "crop": "" if self.vars["crop"].get() == "なし" else self.vars["crop"].get(),
            "volume": self.vars["volume"].get() / 100.0,
            "mute": self.vars["mute"].get(),
            "crf": int(self.vars["crf"].get()),
            "fmt": self.vars["fmt"].get(),
            "interp": INTERP_MODES[self.vars["interp"].get()],
            "blur_mode": BLUR_MODES[self.vars["blur_mode"].get()],
            "blur_decay": BLUR_DECAYS[self.vars["blur_decay"].get()],
            "blur_fps": parse_fps_var(self.vars["blur_fps"].get()),
            "encoder": "nvenc" if "NVENC" in self.vars["encoder"].get() else "cpu",
            "frame_format": self.vars["frame_format"].get(),
        }

    def _update_estimate(self):
        if not self.path:
            self.estimate_var.set("")
            return
        p = self._params()
        src_fps = self.info.get("fps", 0)
        eff = p["out_fps"] or src_fps
        n, step = blend_frames(src_fps, eff, p["speed"], p["blur"], p["blend_count"])
        via = blur_via_interp_parts(src_fps, eff, p["speed"], p["blur"],
                                    p["blend_count"], p["blur_fps"], p["interp"], None,
                                    p["blur_mode"], p["blur_decay"])
        if via:
            mode = {"blend": "ブレンド補完", "mci": "モーション補完",
                    "rife": "RIFE (AI) 補完", "none": "補完なし(複製・効果薄い)"}[p["interp"]]
            extra = ""
            if p["interp"] == "rife" and not find_rife()[0]:
                extra = " ※rife-ncnn-vulkan が未配置です (書き出し時に案内します)"
            way = "ブラーモード (残像)" if p["blur_mode"] == "decay" else "均等ブレンド"
            self.estimate_var.set(
                f"{src_fps:g}fps × {p['speed']:g}倍速 → 中間{p['blur_fps']:g}fpsに{mode}"
                f" → {via[1]}フレームを{way}で混ぜて{eff:g}fpsに戻す (1回で完了){extra}")
        elif n >= 2:
            self.estimate_var.set(
                f"{src_fps:g}fps × {p['speed']:g}倍速 → {eff:g}fps: "
                f"出力1フレームに元{n}フレームを混ぜてブラーをかけます")
        elif step < 0.99:
            ratio = 1.0 / step if step > 0 else 0
            mode = {"blend": "前後フレームのブレンドで補完します (軽い・少し二重像)",
                    "mci": "モーション補完で生成します (そこそこ綺麗・CPUで重い)",
                    "rife": "RIFE (AI) で生成します (一番綺麗・GPU使用)",
                    "none": "補完なし: 同じコマの複製になります"}[p["interp"]]
            extra = ""
            if p["interp"] == "rife" and not find_rife()[0]:
                extra = " ※rife-ncnn-vulkan が未配置です (書き出し時に案内します)"
            self.estimate_var.set(
                f"{src_fps:g}fps × {p['speed']:g}倍速 → {eff:g}fps: "
                f"約{ratio:.1f}倍のコマが必要です。{mode}{extra}")
        else:
            self.estimate_var.set(f"{src_fps:g}fps × {p['speed']:g}倍速 → {eff:g}fps "
                                  "(ブラーなし: フレームを間引くだけ)")

    def add_current_to_timeline(self):
        if not self.path:
            messagebox.showwarning("未選択", "先に動画を開いてください")
            return
        p = self._params()
        start = max(0.0, parse_time_input(self.start_var.get(), 0.0))
        end = parse_time_input(self.end_var.get(), self.info.get("duration", 0))
        if end <= start:
            messagebox.showwarning("範囲エラー", "終了は開始より後にしてください")
            return
        self.clip_panel.add_clip(_clip(
            self.path, start, (end - start) / p["speed"], p["speed"],
            os.path.basename(self.path)))
        self.status_var.set("タイムラインに追加しました")

    def export_timeline(self):
        clips = self.clip_panel.clips
        if not clips:
            messagebox.showwarning("未選択", "先にクリップをタイムラインに追加してください")
            return
        missing = [c for c in clips if c["path"] and not os.path.exists(c["path"])]
        if missing:
            messagebox.showwarning("素材が見つかりません",
                                   f"{len(missing)}件の素材が見つかりません")
            return
        fmt = self.vars["fmt"].get()
        dst = filedialog.asksaveasfilename(
            title="タイムライン書き出し先", initialfile="timeline_edited." + fmt,
            initialdir=dialog_dir("export_folder", getattr(self, "path", "")),
            defaultextension="." + fmt,
            filetypes=[(fmt.upper(), "*." + fmt), ("すべて", "*.*")])
        if not dst:
            return
        first = next((c for c in clips if c["path"]), None)
        info = probe_media(first["path"]) if first else {}
        timeline = {"clips": [dict(c) for c in clips],
                    "fps": info.get("fps", 60), "width": info.get("width", 0),
                    "height": info.get("height", 0), "name": "timeline"}
        p = self._params()
        p["encoder"] = self._resolve_encoder(p["encoder"])
        args = (timeline, dst, p["out_fps"], p["blur"], p["blend_count"],
                p["resolution"], p["volume"], p["crf"], fmt, p["interp"],
                p["blur_fps"], p["encoder"])
        ff = p["frame_format"]
        bm, bd = p["blur_mode"], p["blur_decay"]
        self.start_job(lambda progress, status, register:
                       run_timeline_export(*args, progress, status, register,
                                           frame_format=ff, blur_mode=bm,
                                           blur_decay=bd), dst)

    def export(self):
        if not self.path:
            messagebox.showwarning("未選択", "先に動画を開いてください")
            return
        start = parse_time_input(self.start_var.get(), 0.0)
        end = parse_time_input(self.end_var.get(), self.info["duration"])
        if end <= start:
            messagebox.showwarning("範囲エラー", "終了は開始より後にしてください")
            return
        p = self._params()
        p["encoder"] = self._resolve_encoder(p["encoder"])
        base, _ = os.path.splitext(self.path)
        dst = filedialog.asksaveasfilename(
            title="書き出し先", initialfile=os.path.basename(base) + "_edited." + p["fmt"],
            initialdir=dialog_dir("export_folder", self.path),
            defaultextension="." + p["fmt"],
            filetypes=[(p["fmt"].upper(), "*." + p["fmt"]), ("すべて", "*.*")])
        if not dst:
            return
        eff_out = p["out_fps"] or self.info.get("fps", 0)
        via_blur = bool(p["blur"] and p["blur_fps"]
                        and p["blur_fps"] > eff_out * 1.01
                        and p["blur_fps"] > self.info.get("fps", 0) * p["speed"] * 1.01)
        if p["interp"] == "rife" and (via_blur or rife_ratio(
                self.info.get("fps", 0), p["out_fps"], p["speed"]) > 0):
            if not find_rife()[0]:
                if messagebox.askyesno(
                        "RIFE が未配置です",
                        "AI補完には rife-ncnn-vulkan (FlowFramesと同じRIFE) が必要です。\n\n"
                        "1. 開くページから Windows 版 zip をダウンロード\n"
                        "2. 解凍したフォルダを、このアプリのフォルダの中に入れる\n"
                        "   (rife-ncnn-vulkan.exe と rife-v4.6 フォルダが入っているもの)\n"
                        "3. もう一度書き出し\n\n"
                        "ダウンロードページを開きますか?"):
                    webbrowser.open(RIFE_RELEASES_URL)
                return
            src, info = self.path, self.info
            self.start_job(
                lambda progress, status, register: run_rife_export(
                    src, dst, start, end, p["speed"], p["out_fps"], p["resolution"],
                    p["crop"], p["volume"], p["mute"], p["crf"], p["fmt"], info,
                    progress, status, register,
                    blur=p["blur"], blend_count=p["blend_count"],
                    blur_fps=p["blur_fps"], encoder=p["encoder"],
                    frame_format=p["frame_format"], blur_mode=p["blur_mode"],
                    blur_decay=p["blur_decay"]), dst)
            return
        cmd, _info = build_single_cmd(
            self.path, dst, start, end, p["speed"], p["out_fps"], p["blur"],
            p["blend_count"], p["resolution"], p["crop"], p["volume"], p["mute"],
            p["crf"], p["fmt"], self.info, interp=p["interp"],
            blur_fps=p["blur_fps"], encoder=p["encoder"],
            blur_mode=p["blur_mode"], blur_decay=p["blur_decay"])
        self.start_export(cmd, (end - start) / p["speed"], dst)


class ResolveTab(ttk.Frame, ExportMixin, PreviewPlaybackMixin):
    def __init__(self, master):
        super().__init__(master, padding=8)
        self.timeline = None
        self.timeline_path = ""

        self._preview_token = 0
        self._photo = None
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        left = ttk.Frame(self); left.grid(row=0, column=0, sticky="ns")
        right = ttk.Frame(self); right.grid(row=0, column=1, sticky="nsew", padx=(12, 0))

        ttk.Button(left, text="タイムラインを開く", command=self.open_file).grid(
            row=0, column=0, sticky="w", pady=2)
        self.file_var = tk.StringVar(value="(未選択)")
        ttk.Label(left, textvariable=self.file_var, wraplength=300).grid(
            row=0, column=1, columnspan=3, sticky="w")
        ttk.Label(left, wraplength=400, foreground="#555555", text=(
            "Resolve で ファイル > 書き出し > タイムライン から "
            "FCP 7 XML / Final Cut Pro X XML / OTIO を出して開いてください。"
            ".drp は非公開形式のため直接読めません。\n"
            "読めるのは V1 のクリップ列・イン/アウト・速度・空白まで。"
            "カラー/Fusion/タイトル/トランジション/別トラック音声は再現されません"
            "(クリップ自身の音声は使います)。")
        ).grid(row=1, column=0, columnspan=4, sticky="w", pady=4)
        ttk.Button(left, text="素材フォルダを指定して再リンク",
                   command=self.relink).grid(row=2, column=0, columnspan=2, sticky="w", pady=2)
        self.info_var = tk.StringVar(value="")
        ttk.Label(left, textvariable=self.info_var, wraplength=400).grid(
            row=3, column=0, columnspan=4, sticky="w", pady=2)

        self.vars, row = add_settings(
            left, 4, ["タイムライン通り", "240", "120", "60", "30", "24"])
        (self.export_btn, self.cancel_btn, self.progress,
         self.status_var, row) = add_export_row(left, row)
        self.export_btn.config(command=self.export)
        self.cancel_btn.config(command=self.cancel_export)

        self.preview = ZoomPreview(right, on_play=self.toggle_play)
        self.preview.pack(fill="both", expand=True)
        ttk.Label(self, text="タイムライン (V1) — ドラッグで入れ替え・カット、"
                             "クリップ追加もできます").grid(
            row=1, column=0, columnspan=2, sticky="w", pady=(8, 2))
        self.clip_panel = ClipEditorPanel(
            self, on_change=self._update_info,
            on_preview=lambda path, t: self._extract_preview_at(path, t))
        self.clip_panel.grid(row=2, column=0, columnspan=2, sticky="ew")
        self.init_export()
        self.init_playback()
        self._last_playhead_refresh = 0.0

    def _play_segments(self):
        tl = self.timeline or {}
        return timeline_play_segments(
            self.clip_panel.clips, self.clip_panel.playhead,
            fps=tl.get("fps") or 30, width=tl.get("width") or 960,
            height=tl.get("height") or 540,
            volume=self.vars["volume"].get() / 100.0)

    def _on_play_position(self, pos):
        now = time.time()
        if now - self._last_playhead_refresh >= 0.1:
            self._last_playhead_refresh = now
            self.clip_panel._set_playhead(pos, preview=False)
        else:
            self.clip_panel.playhead = pos

    def _extract_preview_at(self, path, t):
        if not path or not os.path.exists(path):
            return
        self._preview_token += 1
        token = self._preview_token
        def work():
            tmp = os.path.join(tempfile.gettempdir(),
                               f"media_editor_prev_r{token}.jpg")
            try:
                subprocess.run([FFMPEG, "-hide_banner", "-y", "-ss", f"{t:.3f}",
                                "-i", path, "-frames:v", "1",
                                "-vf", "scale=1600:-2", tmp],
                               capture_output=True, creationflags=CREATE_NO_WINDOW,
                               timeout=30)
                if os.path.exists(tmp):
                    self.ui_queue.put(("preview", (token, tmp)))
            except Exception:
                pass
        threading.Thread(target=work, daemon=True).start()

    def on_queue_msg(self, kind, payload):
        if kind == "preview":
            token, tmp = payload
            if token != self._preview_token:
                return
            try:
                im = Image.open(tmp)
                im.load()
                self.preview.set_image(im.copy())
            except Exception:
                pass

    def open_file(self):
        p = filedialog.askopenfilename(
            title="Resolve タイムラインを開く",
            initialdir=dialog_dir("open_folder", self.timeline_path),
            filetypes=[("タイムライン", "*.xml *.fcpxml *.otio"), ("すべて", "*.*")])
        if not p:
            return
        try:
            self.timeline = parse_timeline(p)
        except Exception as e:
            messagebox.showerror("読み込み失敗", str(e))
            return
        self.timeline_path = p
        self.file_var.set(os.path.basename(p))
        self._refresh_list()

    def _refresh_list(self):
        if not self.timeline:
            return
        self.clip_panel.set_clips(self.timeline["clips"])

    def _update_info(self):
        if not self.timeline:
            return
        clips = self.timeline["clips"]
        total = sum(c["duration"] for c in clips)
        missing = sum(1 for c in clips
                      if c["path"] and not os.path.exists(c["path"]))
        tl = self.timeline
        size = f"{tl['width']}x{tl['height']}" if tl["width"] else "素材サイズ"
        fps = f"{tl['fps']:g}fps" if tl["fps"] else "fps不明"
        self.info_var.set(f"{len(clips)}クリップ / 合計 {fmt_time(total)} / "
                          f"{size} / {fps}" +
                          (f" / 素材なし {missing}件 (再リンクしてください)" if missing else ""))

    def relink(self):
        if not self.timeline:
            messagebox.showwarning("未選択", "先にタイムラインを開いてください")
            return
        folder = filedialog.askdirectory(
            title="素材が入っているフォルダ",
            initialdir=dialog_dir("open_folder", self.timeline_path))
        if not folder:
            return
        found = {}
        for dirpath, _dirs, files in os.walk(folder):
            for fn in files:
                found.setdefault(fn.lower(), os.path.join(dirpath, fn))
        fixed = 0
        for c in self.timeline["clips"]:
            if c["path"] and not os.path.exists(c["path"]):
                hit = found.get(os.path.basename(c["path"]).lower())
                if hit:
                    c["path"] = hit
                    fixed += 1
        self._refresh_list()
        messagebox.showinfo("再リンク", f"{fixed}件の素材を再リンクしました")

    def export(self):
        if not self.timeline:
            messagebox.showwarning("未選択", "先にタイムラインを開いてください")
            return
        missing = [c for c in self.timeline["clips"]
                   if c["path"] and not os.path.exists(c["path"])]
        if missing:
            messagebox.showwarning(
                "素材が見つかりません",
                f"{len(missing)}件の素材が見つかりません。\n"
                "「素材フォルダを指定して再リンク」で直してください。")
            return
        fmt = self.vars["fmt"].get()
        base = os.path.splitext(os.path.basename(self.timeline_path))[0] or "timeline"
        dst = filedialog.asksaveasfilename(
            title="書き出し先", initialfile=base + "_edited." + fmt,
            initialdir=dialog_dir("export_folder", self.timeline_path),
            defaultextension="." + fmt,
            filetypes=[(fmt.upper(), "*." + fmt), ("すべて", "*.*")])
        if not dst:
            return
        interp = INTERP_MODES[self.vars["interp"].get()]
        args = (self.timeline, dst, parse_fps_var(self.vars["fps"].get()),
                self.vars["blur"].get(),
                parse_blend_count(self.vars["blend_count"].get()),
                parse_resolution(self.vars["resolution"].get(),
                                 self.vars["custom_w"].get(),
                                 self.vars["custom_h"].get()),
                self.vars["volume"].get() / 100.0,
                int(self.vars["crf"].get()), fmt,
                interp,
                parse_fps_var(self.vars["blur_fps"].get()),
                self._resolve_encoder(
                    "nvenc" if "NVENC" in self.vars["encoder"].get() else "cpu"))
        ff = self.vars["frame_format"].get()
        bm = BLUR_MODES[self.vars["blur_mode"].get()]
        bd = BLUR_DECAYS[self.vars["blur_decay"].get()]
        if interp == "rife" and not find_rife()[0]:
            if messagebox.askyesno(
                    "RIFE が未配置です",
                    "AI補完には rife-ncnn-vulkan が必要です。\n"
                    "解凍したフォルダをアプリのフォルダに入れてください。\n\n"
                    "ダウンロードページを開きますか?"):
                webbrowser.open(RIFE_RELEASES_URL)
            return
        self.start_job(lambda progress, status, register:
                       run_timeline_export(*args, progress, status, register,
                                           frame_format=ff, blur_mode=bm,
                                           blur_decay=bd), dst)




def split_clip(clips, index, offset):
    """クリップを先頭から offset 秒の位置で2つに割る。成功したら新しいリスト。"""
    if not (0 <= index < len(clips)):
        return None
    c = clips[index]
    if offset <= 0.01 or offset >= c["duration"] - 0.01:
        return None
    first = dict(c, duration=offset)
    second = dict(c, duration=c["duration"] - offset,
                  **{"in": c["in"] + offset * c["speed"]})
    return clips[:index] + [first, second] + clips[index + 1:]



class SettingsTab(ttk.Frame):
    """アプリ全体の設定。media_editor_config.json に保存される。"""
    def __init__(self, master):
        super().__init__(master, padding=12)
        self.vars = {}
        row = 0
        ttk.Label(self, text="設定は変更すると自動で保存され、次回起動時にも使われます。"
                             "初期値系はアプリ再起動後に各タブへ反映されます。",
                  foreground="#555555").grid(row=row, column=0, columnspan=4,
                                             sticky="w", pady=(0, 10))
        row += 1
        row = self._folder_row(row, "一時フォルダ", "temp_folder",
                               "補完フレームや中間動画の置き場。空欄 = Windows標準 (%TEMP%)。"
                               "Cドライブがキツい場合は別ドライブを指定")
        row = self._folder_row(row, "ダウンロード保存先", "download_folder",
                               "URLから追加した動画の保存先。空欄 = アプリ内の downloads/")
        row = self._folder_row(row, "動画を開くフォルダ", "open_folder",
                               "「動画を開く」「動画を追加」等の初期フォルダ。"
                               "空欄 = 素材の場所 / ホーム")
        row = self._folder_row(row, "書き出しフォルダ", "export_folder",
                               "書き出し先ダイアログの初期フォルダ。"
                               "空欄 = 素材と同じ場所")
        row = self._folder_row(row, "ffmpegの場所", "ffmpeg_path",
                               "空欄 = アプリフォルダの ffmpeg.exe を優先、"
                               "無ければ同梱版。NVENCが合わない場合に"
                               "古いffmpeg.exeを指定/配置", file_ok=True)
        row = self._folder_row(row, "RIFEの場所", "rife_path",
                               "rife-ncnn-vulkan.exe か、それが入ったフォルダ。"
                               "空欄 = 自動検出", file_ok=True)
        row = self._combo_row(row, "補完フレーム初期値", "frame_format",
                              list(FRAME_FORMATS),
                              "RIFE処理中の一時フレーム形式。JPEG高画質がおすすめ")
        row = self._combo_row(row, "圧縮の初期値", "encoder",
                              ["CPU (x264)", "GPU (NVENC)"], "mp4書き出しの圧縮方式")
        row = self._combo_row(row, "ブレンド枚数初期値", "blend_count",
                              ["自動", "2", "3", "4", "6", "8", "12", "16", "24", "32", "48", "64"],
                              "モーションブラーで混ぜるフレーム数")
        row = self._combo_row(row, "ブラー方式初期値", "blur_mode",
                              list(BLUR_MODES),
                              "ブラーモードは最新を濃く、古いほど薄い残像")
        row = self._combo_row(row, "残像の減衰初期値", "blur_decay",
                              list(BLUR_DECAYS),
                              "ブラーモードで古いフレームが薄くなる速さ")
        row = self._combo_row(row, "中間fps初期値", "blur_fps",
                              ["なし", "120", "240", "480", "960"],
                              "補完→混ぜて戻すブラー用")
        row = self._combo_row(row, "書き出し解像度の初期値", "resolution",
                              RESOLUTION_PRESETS,
                              "下げるほど書き出しが速くなります")
        row = self._combo_row(row, "URLダウンロード最大解像度", "download_height",
                              ["720", "1080", "1440", "2160", "0"],
                              "縦のピクセル数。0 = 制限なし (元画質)")
        row = self._check_row(row, "書き出し完了時に保存先フォルダを開く",
                              "open_folder_on_done")
        row = self._check_row(row, "一時ファイルを消さない (デバッグ用)", "keep_temp")
        ttk.Label(self, text="タイムライン初期ズーム (px/秒)").grid(
            row=row, column=0, sticky="w", pady=4)
        self.vars["timeline_zoom"] = tk.StringVar(
            value=str(CONFIG.get("timeline_zoom", 30)))
        ttk.Entry(self, textvariable=self.vars["timeline_zoom"], width=10).grid(
            row=row, column=1, sticky="w")
        self.vars["timeline_zoom"].trace_add("write", lambda *_: self._save())
        row += 1
        ttk.Button(self, text="NVENC診断 (GPU圧縮が使えるかテスト)",
                   command=self._diagnose_nvenc).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=6)
        row += 1
        self.status_var = tk.StringVar(value="")
        ttk.Label(self, textvariable=self.status_var,
                  foreground="#555555", wraplength=900).grid(
            row=row, column=0, columnspan=4, sticky="w", pady=8)
        self._update_rife_status()

    def _diagnose_nvenc(self):
        self.status_var.set("NVENCをテスト中…")
        def work():
            variant = reprobe_nvenc()
            detail = nvenc_probe_detail()
            version = ffmpeg_version_line()
            if variant:
                msg = f"NVENC使用可能 (方式: {variant})\n{version}"
            else:
                msg = ("NVENC使用不可。GPUドライバの更新で直る場合があります。\n"
                       f"{version}\n--- ffmpegのエラー ---\n{detail}")
            self.after(0, lambda: self.status_var.set(msg))
        threading.Thread(target=work, daemon=True).start()

    def _label(self, row, text, note):
        ttk.Label(self, text=text).grid(row=row, column=0, sticky="w", pady=4)
        if note:
            ttk.Label(self, text=note, foreground="#555555",
                      wraplength=560).grid(row=row, column=3, sticky="w", padx=10)

    def _folder_row(self, row, label, key, note, file_ok=False):
        self._label(row, label, note)
        var = tk.StringVar(value=str(CONFIG.get(key, "")))
        self.vars[key] = var
        ttk.Entry(self, textvariable=var, width=52).grid(row=row, column=1, sticky="w")
        def browse():
            if file_ok:
                p = filedialog.askopenfilename(
                    title=label, filetypes=[("実行ファイル", "*.exe"), ("すべて", "*.*")])
                if not p:
                    p = filedialog.askdirectory(title=label + " (フォルダ)")
            else:
                p = filedialog.askdirectory(title=label)
            if p:
                var.set(p)
        ttk.Button(self, text="参照…", command=browse).grid(row=row, column=2, padx=4)
        var.trace_add("write", lambda *_: self._save())
        return row + 1

    def _combo_row(self, row, label, key, values, note):
        self._label(row, label, note)
        var = tk.StringVar(value=str(CONFIG.get(key, values[0])))
        self.vars[key] = var
        ttk.Combobox(self, textvariable=var, width=24, state="readonly",
                     values=values).grid(row=row, column=1, sticky="w")
        var.trace_add("write", lambda *_: self._save())
        return row + 1

    def _check_row(self, row, label, key):
        var = tk.BooleanVar(value=bool(CONFIG.get(key, False)))
        self.vars[key] = var
        ttk.Checkbutton(self, text=label, variable=var).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=4)
        var.trace_add("write", lambda *_: self._save())
        return row + 1

    def _save(self):
        for key, var in self.vars.items():
            value = var.get()
            if key == "timeline_zoom":
                try:
                    value = max(3.0, min(200.0, float(value)))
                except (TypeError, ValueError):
                    continue
            CONFIG[key] = value
        ok = save_config()
        refresh_ffmpeg()
        self.status_var.set(("保存しました" if ok else "保存に失敗しました")
                            + f"  ffmpeg: {FFMPEG}")
        self._update_rife_status()

    def _update_rife_status(self):
        exe, _model = find_rife()
        self.status_var.set(
            (self.status_var.get() + "  " if self.status_var.get() else "") +
            (f"RIFE検出: {exe}" if exe else "RIFE未検出 (AI補完を使う場合は配置してください)"))


class ImageTab(ttk.Frame):
    def __init__(self, master):
        super().__init__(master, padding=8)
        self.path = ""
        self.original = None
        self._photo = None
        self._refresh_after = None

        left = ttk.Frame(self); left.pack(side="left", fill="y", anchor="n")
        right = ttk.Frame(self); right.pack(side="left", fill="both", expand=True, padx=(12, 0))

        ttk.Button(left, text="画像を開く", command=self.open_file).grid(
            row=0, column=0, sticky="w", pady=2)
        self.file_var = tk.StringVar(value="(未選択)")
        ttk.Label(left, textvariable=self.file_var, wraplength=280).grid(
            row=0, column=1, columnspan=3, sticky="w")
        self.info_var = tk.StringVar(value="")
        ttk.Label(left, textvariable=self.info_var).grid(
            row=1, column=0, columnspan=4, sticky="w", pady=2)

        row = 2
        ttk.Label(left, text="クロップ").grid(row=row, column=0, sticky="w", pady=2)
        self.crop_var = tk.StringVar(value="なし")
        ttk.Combobox(left, textvariable=self.crop_var, width=10, state="readonly",
                     values=["なし", "1:1", "4:3", "3:4", "16:9", "9:16"]
                     ).grid(row=row, column=1, sticky="w")
        ttk.Label(left, text="回転").grid(row=row, column=2, sticky="e")
        self.rotate_var = tk.StringVar(value="0")
        ttk.Combobox(left, textvariable=self.rotate_var, width=8, state="readonly",
                     values=["0", "90", "180", "270"]).grid(row=row, column=3, sticky="w")
        row += 1
        self.flip_h = tk.BooleanVar(value=False)
        self.flip_v = tk.BooleanVar(value=False)
        self.gray = tk.BooleanVar(value=False)
        ttk.Checkbutton(left, text="左右反転", variable=self.flip_h).grid(row=row, column=0, sticky="w")
        ttk.Checkbutton(left, text="上下反転", variable=self.flip_v).grid(row=row, column=1, sticky="w")
        ttk.Checkbutton(left, text="白黒", variable=self.gray).grid(row=row, column=2, sticky="w")
        row += 1

        self.sliders = {}
        for key, label, lo, hi, default in [
                ("brightness", "明るさ", 0, 200, 100), ("contrast", "コントラスト", 0, 200, 100),
                ("saturation", "彩度", 0, 200, 100), ("sharpness", "シャープ", 0, 300, 100),
                ("blur", "ぼかし", 0, 20, 0)]:
            ttk.Label(left, text=label).grid(row=row, column=0, sticky="w", pady=2)
            var = tk.DoubleVar(value=default)
            ttk.Scale(left, from_=lo, to=hi, variable=var, length=150).grid(
                row=row, column=1, columnspan=2, sticky="w")
            val = ttk.Label(left, text=str(default))
            val.grid(row=row, column=3, sticky="w")
            var.trace_add("write", lambda *_a, v=var, l=val: l.config(text=str(int(v.get()))))
            self.sliders[key] = var
            row += 1

        ttk.Label(left, text="文字").grid(row=row, column=0, sticky="w", pady=2)
        self.text_var = tk.StringVar(value="")
        ttk.Entry(left, textvariable=self.text_var, width=24).grid(
            row=row, column=1, columnspan=3, sticky="w")
        row += 1
        ttk.Label(left, text="文字サイズ").grid(row=row, column=0, sticky="w", pady=2)
        self.text_size = tk.DoubleVar(value=48)
        ttk.Scale(left, from_=12, to=200, variable=self.text_size, length=120).grid(
            row=row, column=1, sticky="w")
        self.text_color = tk.StringVar(value="白")
        ttk.Combobox(left, textvariable=self.text_color, width=6, state="readonly",
                     values=list(TEXT_COLORS)).grid(row=row, column=2, sticky="w")
        self.text_pos = tk.StringVar(value="下中央")
        ttk.Combobox(left, textvariable=self.text_pos, width=8, state="readonly",
                     values=["左上", "上中央", "右上", "中央", "左下", "下中央", "右下"]
                     ).grid(row=row, column=3, sticky="w")
        row += 1
        ttk.Label(left, text="出力横幅").grid(row=row, column=0, sticky="w", pady=2)
        self.out_width = tk.StringVar(value="")
        ttk.Entry(left, textvariable=self.out_width, width=10).grid(row=row, column=1, sticky="w")
        ttk.Label(left, text="px (空欄=元のまま、縦は自動)").grid(
            row=row, column=2, columnspan=2, sticky="w")
        row += 1
        ttk.Button(left, text="リセット", command=self.reset).grid(
            row=row, column=0, sticky="w", pady=6)
        ttk.Button(left, text="名前を付けて保存", command=self.save).grid(
            row=row, column=1, columnspan=2, sticky="w", pady=6)
        self.status_var = tk.StringVar(value="")
        ttk.Label(left, textvariable=self.status_var, wraplength=380).grid(
            row=row + 1, column=0, columnspan=4, sticky="w")

        self.preview_label = ttk.Label(right, text="プレビュー", anchor="center",
                                       relief="sunken")
        self.preview_label.pack(fill="both", expand=True)

        for var in [self.crop_var, self.rotate_var, self.flip_h, self.flip_v,
                    self.gray, self.text_var, self.text_size, self.text_color,
                    self.text_pos, *self.sliders.values()]:
            var.trace_add("write", lambda *_: self._schedule_refresh())

    def open_file(self):
        p = filedialog.askopenfilename(title="画像を開く", filetypes=IMAGE_TYPES)
        if not p:
            return
        try:
            im = Image.open(p)
            im.load()
        except Exception as e:
            messagebox.showerror("読み込み失敗", str(e))
            return
        self.path, self.original = p, im
        self.file_var.set(os.path.basename(p))
        self.info_var.set(f"{im.width}x{im.height}")
        self._refresh_preview()

    def _ops_kwargs(self, scale_factor=1.0):
        return dict(
            rotate=int(self.rotate_var.get()), flip_h=self.flip_h.get(),
            flip_v=self.flip_v.get(),
            crop_ratio="" if self.crop_var.get() == "なし" else self.crop_var.get(),
            brightness=self.sliders["brightness"].get() / 100.0,
            contrast=self.sliders["contrast"].get() / 100.0,
            saturation=self.sliders["saturation"].get() / 100.0,
            sharpness=self.sliders["sharpness"].get() / 100.0,
            blur_radius=self.sliders["blur"].get(),
            grayscale=self.gray.get(), text=self.text_var.get(),
            text_size=self.text_size.get(), text_color=self.text_color.get(),
            text_pos=self.text_pos.get(), scale_factor=scale_factor)

    def _schedule_refresh(self):
        if self._refresh_after:
            self.after_cancel(self._refresh_after)
        self._refresh_after = self.after(150, self._refresh_preview)

    def _refresh_preview(self):
        if self.original is None:
            return
        preview_src = self.original.copy()
        preview_src.thumbnail((900, 900))
        scale = preview_src.width / self.original.width if self.original.width else 1.0
        im = apply_image_ops(preview_src, **self._ops_kwargs(scale_factor=scale))
        im.thumbnail((640, 560))
        self._photo = ImageTk.PhotoImage(im)
        self.preview_label.config(image=self._photo, text="")

    def reset(self):
        self.crop_var.set("なし"); self.rotate_var.set("0")
        self.flip_h.set(False); self.flip_v.set(False); self.gray.set(False)
        for key, default in [("brightness", 100), ("contrast", 100),
                             ("saturation", 100), ("sharpness", 100), ("blur", 0)]:
            self.sliders[key].set(default)
        self.text_var.set(""); self.out_width.set("")

    def save(self):
        if self.original is None:
            messagebox.showwarning("未選択", "先に画像を開いてください")
            return
        base, _ = os.path.splitext(self.path)
        dst = filedialog.asksaveasfilename(
            title="保存先", initialfile=os.path.basename(base) + "_edited.png",
            initialdir=dialog_dir("export_folder", self.path),
            defaultextension=".png",
            filetypes=[("PNG", "*.png"), ("JPEG", "*.jpg"), ("WebP", "*.webp"),
                       ("すべて", "*.*")])
        if not dst:
            return
        im = apply_image_ops(self.original, **self._ops_kwargs())
        w = parse_width_var(self.out_width.get())
        if w and w != im.width:
            im = im.resize((w, max(1, round(im.height * w / im.width))),
                           Image.LANCZOS)
        ext = os.path.splitext(dst)[1].lower()
        try:
            if ext in (".jpg", ".jpeg"):
                im.save(dst, quality=92)
            elif ext == ".webp":
                im.save(dst, quality=90)
            else:
                im.save(dst)
        except Exception as e:
            messagebox.showerror("保存失敗", str(e))
            return
        self.status_var.set(f"保存しました: {dst} ({im.width}x{im.height})")


def main():
    root = tk.Tk()
    root.title(APP_NAME)
    root.geometry("1600x900")
    root.minsize(1100, 700)
    try:
        root.state("zoomed")  # Windows: 最大化して起動
    except Exception:
        pass
    notebook = ttk.Notebook(root)
    notebook.pack(fill="both", expand=True)
    notebook.add(VideoTab(notebook), text="動画")
    notebook.add(ResolveTab(notebook), text="Resolveタイムライン")
    notebook.add(ImageTab(notebook), text="画像")
    notebook.add(SettingsTab(notebook), text="設定")
    root.mainloop()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        # pythonw 起動ではコンソールが無いので、エラーをファイルとダイアログで知らせる
        import traceback
        detail = traceback.format_exc()
        try:
            log_path = os.path.join(APP_DIR,
                                    "crash_log.txt")
            with open(log_path, "a", encoding="utf-8") as f:
                f.write(f"\n[{time.strftime('%Y-%m-%d %H:%M:%S')}] {APP_NAME}\n")
                f.write(detail)
        except Exception:
            pass
        try:
            _root = tk.Tk(); _root.withdraw()
            messagebox.showerror(
                APP_NAME,
                "起動中にエラーが発生しました。\n"
                "アプリのフォルダの crash_log.txt を確認してください。\n\n"
                + detail[-800:])
        except Exception:
            pass

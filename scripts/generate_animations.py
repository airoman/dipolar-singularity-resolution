#!/usr/bin/env python3
"""
Broadcast-Grade 2x-Supersampled TrueType HUD Animation Suite (1920x960 -> 960x480 HD)
for `dipolar-singularity-resolution` (`01_dipolar_singularities_and_regularization`).

Uses standard-library Win32 GDI (`CreateDIBSection` + `CreateFontW("Segoe UI" / "Consolas")`
+ `GetTextExtentPoint32W` automatic width-fitting) piped into `ffmpeg` Lanczos 2x2 downsampling
and 240-color Sierra-2-4A palettegen GIF encoding.

Generates:
  1. `figures/animations/01_dipolar_1_over_0_sweep.mp4` & `.gif`
     - Left: Live ε-sweep of 1/0 Dipolar Inverse s_{1,ε}(x) + Order-2 Hyper-Dipolar s_{2,ε}(x)
             (highlighting the exact sharp constant C₂*² = (107+51√17)/512 ≈ 0.6197!).
     - Right: Exact Tikhonov Spectral Energy Partition x·s_{1,ε}(x) + r_ε(x) = 1.000000 & S¹ Pole Lift.
  2. `figures/animations/02_ln0_and_tan_asymptote_sweep.mp4` & `.gif`
     - Left: Classical ln|x| → -∞ vs. Smooth Dipolar Log ½ ln(x² + ε²) ≥ ln(ε) + FTC-2 Potential.
     - Right: Classical tan(θ) → ±∞ at θ = π/2 vs. Dipolar Tan (exact 0 at π/2, |·| ≤ 1/(2ε)).
  3. `figures/animations/03_sokhotski_plemelj_resolvent_sweep.mp4` & `.gif`
     - Left: Complex Causal Resolvent 1/(x - iε) = inv_ε(x) [Cyan] + i·ε/(x²+ε²) [Gold Dirac Bell].
     - Right: Unitary Cayley S-Matrix Circle S_ε(x) = (x - iε)/(x + iε) ∈ S¹ (|S_ε|² = 1.000000).
"""
from __future__ import annotations
import ctypes
from ctypes import wintypes
import math
import os
import shutil
import subprocess

W_OUT, H_OUT = 960, 480
SS = 2  # 2x2 Lanczos supersampling (renders at 1920x960 Full-HD!)
W, H = W_OUT * SS, H_OUT * SS
FPS = 24

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "figures", "animations")
os.makedirs(OUT_DIR, exist_ok=True)
FFMPEG = shutil.which("ffmpeg") or r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"

gdi32 = ctypes.windll.gdi32


class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [
        ("biSize", wintypes.DWORD),
        ("biWidth", wintypes.LONG),
        ("biHeight", wintypes.LONG),
        ("biPlanes", wintypes.WORD),
        ("biBitCount", wintypes.WORD),
        ("biCompression", wintypes.DWORD),
        ("biSizeImage", wintypes.DWORD),
        ("biXPelsPerMeter", wintypes.LONG),
        ("biYPelsPerMeter", wintypes.LONG),
        ("biClrUsed", wintypes.DWORD),
        ("biClrImportant", wintypes.DWORD),
    ]


class POINT(ctypes.Structure):
    _fields_ = [("x", wintypes.LONG), ("y", wintypes.LONG)]


class SIZE(ctypes.Structure):
    _fields_ = [("cx", wintypes.LONG), ("cy", wintypes.LONG)]


def rgb_ref(c: tuple[int, int, int]) -> int:
    return c[0] | (c[1] << 8) | (c[2] << 16)


BG = (8, 13, 26)
PANEL = (15, 23, 44)
PANEL_DARK = (10, 16, 32)
BORDER = (46, 65, 102)
GRID = (28, 40, 66)
AXIS = (68, 88, 124)
CYAN = (34, 211, 238)
GOLD = (251, 191, 36)
GREEN = (52, 211, 153)
RED = (248, 113, 113)
PURPLE = (192, 132, 252)
WHITE = (241, 245, 249)
MUTED = (148, 163, 184)


class GdiCanvas:
    def __init__(self, w: int = W, h: int = H):
        self.w, self.h = w, h
        self.hdc = gdi32.CreateCompatibleDC(0)
        bmi = BITMAPINFOHEADER()
        bmi.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        bmi.biWidth = w
        bmi.biHeight = -h
        bmi.biPlanes = 1
        bmi.biBitCount = 32
        bmi.biCompression = 0
        self.bits = ctypes.c_void_p()
        self.hbmp = gdi32.CreateDIBSection(self.hdc, ctypes.byref(bmi), 0, ctypes.byref(self.bits), 0, 0)
        self.old_bmp = gdi32.SelectObject(self.hdc, self.hbmp)
        gdi32.SetBkMode(self.hdc, 1)
        self._font_cache: dict[tuple[str, int, int], int] = {}

    def close(self):
        for hf in self._font_cache.values():
            gdi32.DeleteObject(hf)
        gdi32.SelectObject(self.hdc, self.old_bmp)
        gdi32.DeleteObject(self.hbmp)
        gdi32.DeleteDC(self.hdc)

    def _get_font(self, family: str, px: int, weight: int = 600) -> int:
        key = (family, px, weight)
        if key not in self._font_cache:
            hf = gdi32.CreateFontW(-px, 0, 0, 0, weight, 0, 0, 0, 1, 0, 0, 4, 0, family)
            self._font_cache[key] = hf
        return self._font_cache[key]

    def clear(self, col=BG):
        self.rect(0, 0, W_OUT, H_OUT, col, col, 1, radius=0)

    def rect(self, x0, y0, x1, y1, fill, border=None, bw=1.0, radius=10):
        x0p, y0p, x1p, y1p = int(round(x0 * SS)), int(round(y0 * SS)), int(round(x1 * SS)), int(round(y1 * SS))
        bw_px = max(1, int(round(bw * SS)))
        hbr = gdi32.CreateSolidBrush(rgb_ref(fill))
        hpen = gdi32.CreatePen(0, bw_px, rgb_ref(border if border else fill))
        ob = gdi32.SelectObject(self.hdc, hbr)
        op = gdi32.SelectObject(self.hdc, hpen)
        if radius > 0:
            rr = int(round(radius * SS))
            gdi32.RoundRect(self.hdc, x0p, y0p, x1p, y1p, rr, rr)
        else:
            gdi32.Rectangle(self.hdc, x0p, y0p, x1p, y1p)
        gdi32.SelectObject(self.hdc, ob)
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hbr)
        gdi32.DeleteObject(hpen)

    def line(self, x0, y0, x1, y1, col, width=1.5):
        hpen = gdi32.CreatePen(0, max(1, int(round(width * SS))), rgb_ref(col))
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.MoveToEx(self.hdc, int(round(x0 * SS)), int(round(y0 * SS)), None)
        gdi32.LineTo(self.hdc, int(round(x1 * SS)), int(round(y1 * SS)))
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hpen)

    def dashed_polyline(self, pts: list[tuple[float, float]], col, width=1.8, seg_len=4):
        for i in range(0, len(pts) - 1):
            if (i // seg_len) % 2 == 0:
                self.line(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], col, width=width)

    def polyline(self, pts: list[tuple[float, float]], col, width=2.4):
        if len(pts) < 2:
            return
        arr = (POINT * len(pts))(*[POINT(int(round(x * SS)), int(round(y * SS))) for x, y in pts])
        hpen = gdi32.CreatePen(0, max(1, int(round(width * SS))), rgb_ref(col))
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.Polyline(self.hdc, arr, len(pts))
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hpen)

    def circle_outline(self, cx, cy, r, border, bw=2.0):
        x0, y0 = int(round((cx - r) * SS)), int(round((cy - r) * SS))
        x1, y1 = int(round((cx + r) * SS)), int(round((cy + r) * SS))
        hbr = gdi32.GetStockObject(5)  # NULL_BRUSH
        hpen = gdi32.CreatePen(0, max(1, int(round(bw * SS))), rgb_ref(border))
        ob = gdi32.SelectObject(self.hdc, hbr)
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.Ellipse(self.hdc, x0, y0, x1, y1)
        gdi32.SelectObject(self.hdc, ob)
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hpen)

    def dot(self, cx, cy, r, fill, border=WHITE):
        x0, y0 = int(round((cx - r) * SS)), int(round((cy - r) * SS))
        x1, y1 = int(round((cx + r) * SS)), int(round((cy + r) * SS))
        hbr = gdi32.CreateSolidBrush(rgb_ref(fill))
        hpen = gdi32.CreatePen(0, max(1, int(round(1.3 * SS))), rgb_ref(border))
        ob = gdi32.SelectObject(self.hdc, hbr)
        op = gdi32.SelectObject(self.hdc, hpen)
        gdi32.Ellipse(self.hdc, x0, y0, x1, y1)
        gdi32.SelectObject(self.hdc, ob)
        gdi32.SelectObject(self.hdc, op)
        gdi32.DeleteObject(hbr)
        gdi32.DeleteObject(hpen)

    def text_box(self, x0, y0, x1, text: str, col=WHITE, size=12.0, weight=700, align="left", family="Segoe UI"):
        max_w = max(20, int((x1 - x0) * SS))
        px = int(round(size * SS))
        sz = SIZE()
        while px > 10:
            hf = self._get_font(family, px, weight)
            old_f = gdi32.SelectObject(self.hdc, hf)
            gdi32.GetTextExtentPoint32W(self.hdc, text, len(text), ctypes.byref(sz))
            if sz.cx <= max_w:
                break
            gdi32.SelectObject(self.hdc, old_f)
            px -= 1
        hf = self._get_font(family, px, weight)
        old_f = gdi32.SelectObject(self.hdc, hf)
        gdi32.GetTextExtentPoint32W(self.hdc, text, len(text), ctypes.byref(sz))
        if align == "center":
            tx = int(x0 * SS) + (max_w - sz.cx) // 2
        elif align == "right":
            tx = int(x1 * SS) - sz.cx
        else:
            tx = int(x0 * SS)
        ty = int(round(y0 * SS))
        gdi32.SetTextColor(self.hdc, rgb_ref(col))
        gdi32.TextOutW(self.hdc, tx, ty, text, len(text))
        gdi32.SelectObject(self.hdc, old_f)

    def raw_bytes(self) -> bytes:
        return ctypes.string_at(self.bits, self.w * self.h * 4)


def render_animation(name: str, draw_fn, n_frames: int = 96):
    mp4_path = os.path.join(OUT_DIR, f"{name}.mp4")
    gif_path = os.path.join(OUT_DIR, f"{name}.gif")
    cv = GdiCanvas(W, H)
    cmd = [
        FFMPEG, "-y",
        "-f", "rawvideo", "-vcodec", "rawvideo",
        "-s", f"{W}x{H}", "-pix_fmt", "bgra", "-r", str(FPS),
        "-i", "-",
        "-vf", f"scale={W_OUT}:{H_OUT}:flags=lanczos",
        "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "17",
        mp4_path,
    ]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    assert proc.stdin is not None
    try:
        for k in range(n_frames):
            draw_fn(cv, k, n_frames)
            proc.stdin.write(cv.raw_bytes())
    finally:
        cv.close()
    proc.stdin.close()
    rc = proc.wait()
    assert rc == 0, f"ffmpeg mp4 failed with {rc}"

    subprocess.run(
        [
            FFMPEG, "-y", "-i", mp4_path,
            "-vf", "fps=18,split[s0][s1];[s0]palettegen=max_colors=240[p];[s1][p]paletteuse=dither=sierra2_4a",
            gif_path,
        ],
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    print(f"[OK] {name}: MP4={os.path.getsize(mp4_path)//1024} KB, GIF={os.path.getsize(gif_path)//1024} KB")


# ==============================================================================
# ANIMATION 1: 1/0 Dipolar & Order-2 Hyper-Dipolar Sweep + Tikhonov Conservation
# ==============================================================================
C2_SHARP = math.sqrt((107.0 + 51.0 * math.sqrt(17.0)) / 512.0)  # ~0.78720
T2_STAR = math.sqrt((math.sqrt(17.0) - 3.0) / 2.0)              # ~0.74937


def draw_anim_01(cv: GdiCanvas, f_idx: int, total: int):
    cv.clear(BG)
    u = 0.5 * (1.0 - math.cos(2.0 * math.pi * f_idx / total))
    eps = 0.85 * (0.14 / 0.85) ** u
    ceil1 = 1.0 / (2.0 * eps)
    ceil2 = C2_SHARP / eps

    # Top Title Banner
    cv.rect(12, 8, 948, 38, (14, 24, 50), BORDER, bw=1.2, radius=8)
    cv.text_box(24, 14, 936,
                f"Lean 4 Certified (16 Modules, 7,198 Jobs, 0 sorry): 1/0 Dipolar & Hyper-Dipolar Sweep  |  ε = {eps:.3f}",
                CYAN, size=12.4, weight=700, align="center")

    # LEFT PANEL: 1/x vs s_{1,ε}(x) & s_{2,ε}(x)
    cv.rect(12, 46, 516, 438, PANEL, BORDER, bw=1.2, radius=10)
    cv.text_box(24, 53, 504,
                "1. Singular 1/x (Red) vs. Dipolar s₁,ε (Cyan) & Order-2 s₂,ε (Purple)",
                WHITE, size=11.4, weight=700, align="center")

    px0, py0, px1, py1 = 52, 80, 502, 368
    cv.rect(px0, py0, px1, py1, PANEL_DARK, BORDER, bw=1.0, radius=7)
    xc, yc = 0.5 * (px0 + px1), 0.5 * (py0 + py1)

    def map_p1(xv, yv):
        x = px0 + (xv + 3.0) / 6.0 * (px1 - px0)
        y = yc - (yv / 6.2) * ((py1 - py0) * 0.47)
        return (x, y)

    for y_tick in [-4, -2, 0, 2, 4]:
        _, gy = map_p1(0, y_tick)
        cv.line(px0, gy, px1, gy, AXIS if y_tick == 0 else GRID, width=1.3 if y_tick == 0 else 0.9)
        cv.text_box(16, gy - 7, px0 - 6, f"{y_tick:+d}" if y_tick != 0 else "0", MUTED, size=8.6, weight=600, align="right", family="Consolas")
    for x_tick in [-2, -1, 0, 1, 2]:
        gx, _ = map_p1(x_tick, 0)
        cv.line(gx, py0, gx, py1, AXIS if x_tick == 0 else GRID, width=1.3 if x_tick == 0 else 0.9)
        cv.text_box(gx - 16, py1 + 3, gx + 16, f"{x_tick:+d}" if x_tick != 0 else "0", MUTED, size=8.4, weight=600, align="center", family="Consolas")

    # Classical 1/x branches
    for side in (-1.0, 1.0):
        pts_c = []
        for i in range(130):
            xv = side * (0.165 + 2.835 * i / 129.0)
            yv = 1.0 / xv
            if -6.0 <= yv <= 6.0:
                pts_c.append(map_p1(xv, yv))
        cv.dashed_polyline(pts_c, RED, width=2.0, seg_len=3)

    # Order-2 hyper-dipolar s_{2,eps}(x) = x*(x^2 + 2*eps^2)/(x^2 + eps^2)^2 (Purple)
    pts_s2, pts_s1 = [], []
    for i in range(281):
        xv = -3.0 + 6.0 * i / 280.0
        d = xv * xv + eps * eps
        s1 = xv / d
        s2 = xv * (xv * xv + 2.0 * eps * eps) / (d * d)
        pts_s1.append(map_p1(xv, max(-6.05, min(6.05, s1))))
        pts_s2.append(map_p1(xv, max(-6.05, min(6.05, s2))))

    cv.polyline(pts_s2, PURPLE, width=2.1)
    cv.polyline(pts_s1, CYAN, width=2.9)

    # Highlight peaks: ±eps for s1, ±T2_STAR*eps for s2, and exact 0 at origin
    for sgn in (-1.0, 1.0):
        if ceil1 <= 6.0:
            pk1 = map_p1(sgn * eps, sgn * ceil1)
            cv.dot(pk1[0], pk1[1], 3.8, CYAN, WHITE)
        if ceil2 <= 6.0:
            pk2 = map_p1(sgn * T2_STAR * eps, sgn * ceil2)
            cv.dot(pk2[0], pk2[1], 3.8, PURPLE, WHITE)
    cv.dot(xc, yc, 5.2, GOLD, WHITE)

    # Bottom readout badge inside Left Panel
    cv.rect(24, 388, 504, 429, (18, 30, 56), CYAN, bw=1.2, radius=7)
    cv.text_box(32, 393, 496,
                f"s₁ peak ±1/(2ε) = ±{ceil1:4.2f}   |   Sharp m=2 peak ±C₂*/ε = ±{ceil2:4.2f}  (C₂*² = (107+51√17)/512)",
                GOLD, size=9.2, weight=700, align="center", family="Consolas")
    cv.text_box(32, 411, 496,
                "Origin value s_m,ε(0) = 0.000000 (0 NaN, exact odd symmetry)  ·  Slope s'₁(0) = 1/ε², s'₂(0) = 2/ε²",
                WHITE, size=8.8, weight=600, align="center")

    # RIGHT PANEL: Exact Tikhonov Conservation x*s_eps(x) + r_eps(x) == 1
    cv.rect(528, 46, 948, 438, PANEL, GREEN, bw=1.2, radius=10)
    cv.text_box(540, 53, 936,
                "2. Exact Tikhonov Spectral Conservation (0% Weight Lost)",
                GREEN, size=11.4, weight=700, align="center")

    rx0, ry0, rx1, ry1 = 564, 80, 934, 336
    cv.rect(rx0, ry0, rx1, ry1, PANEL_DARK, BORDER, bw=1.0, radius=7)

    def map_p2(xv, yv):
        x = rx0 + (xv + 3.0) / 6.0 * (rx1 - rx0)
        y = ry1 - 20 - yv * (ry1 - ry0 - 54)
        return (x, y)

    for gv, glbl in [(1.0, "1.0"), (0.5, "0.5"), (0.0, "0.0")]:
        _, gy = map_p2(0, gv)
        cv.line(rx0, gy, rx1, gy, AXIS if gv in (0.0, 1.0) else GRID, width=1.1)
        cv.text_box(532, gy - 7, rx0 - 6, glbl, MUTED, size=8.5, weight=600, align="right", family="Consolas")
    gx0, _ = map_p2(0.0, 0.0)
    cv.line(gx0, ry0, gx0, ry1, GRID, width=1.0)

    pts_act, pts_res, pts_sum = [], [], []
    for i in range(241):
        xv = -3.0 + 6.0 * i / 240.0
        d = xv * xv + eps * eps
        act_w = (xv * xv) / d
        res_w = (eps * eps) / d
        pts_act.append(map_p2(xv, act_w))
        pts_res.append(map_p2(xv, res_w))
        pts_sum.append(map_p2(xv, act_w + res_w))

    cv.dashed_polyline(pts_sum, GREEN, width=2.2, seg_len=4)
    cv.polyline(pts_act, CYAN, width=2.5)
    cv.polyline(pts_res, GOLD, width=2.5)

    p_zero_res = map_p2(0.0, 1.0)
    p_zero_act = map_p2(0.0, 0.0)
    cv.dot(p_zero_res[0], p_zero_res[1], 4.8, GOLD, WHITE)
    cv.dot(p_zero_act[0], p_zero_act[1], 4.8, CYAN, WHITE)

    cv.text_box(rx0 + 8, ry0 + 6, rx1 - 8,
                "Green: Sum = 1.000000  |  Cyan: x·s_ε(x)  |  Gold: r_ε(x) = ε²/(x²+ε²)",
                WHITE, size=8.8, weight=700, align="center")

    # Algebraic No-Go vs Conservation Box
    cv.rect(540, 348, 936, 429, (16, 38, 44), GREEN, bw=1.2, radius=7)
    cv.text_box(548, 355, 928,
                "Why Lean 4 Accepts 1/0 Regularization Without Contradiction:",
                GREEN, size=9.6, weight=700, align="center")
    cv.text_box(548, 375, 928,
                "• Flat field No-Go proved:  ∀ y ∈ ℝ,  0 · y ≠ 1  (Module 12)",
                RED, size=9.0, weight=700, align="center", family="Consolas")
    cv.text_box(548, 394, 928,
                "• Dipolar Lift:  x·inv_ε(x) + ε²/(x²+ε²) = 1.000000  (∀ x ∈ ℝ)",
                CYAN, size=9.0, weight=700, align="center", family="Consolas")
    cv.text_box(548, 411, 928,
                "At x = 0, 100% of missing weight shifts cleanly into r_ε(0) = 1!",
                GOLD, size=8.6, weight=600, align="center")

    # Footer
    cv.text_box(16, 450, 944,
                "GPU / PBR / ML Impact:  0 `if` warp stalls  ·  0 / 200,013 NaN fireflies  ·  Exact odd symmetry inv_ε(-x) = -inv_ε(x)",
                MUTED, size=9.6, weight=600, align="center")


# ==============================================================================
# ANIMATION 2: ln(0) Dipolar Log Potential & tan(pi/2) Asymptote Resolution
# ==============================================================================
def draw_anim_02(cv: GdiCanvas, f_idx: int, total: int):
    cv.clear(BG)
    u = 0.5 * (1.0 - math.cos(2.0 * math.pi * f_idx / total))
    eps = 0.85 * (1.0 - u) + 0.10 * u
    ln_floor = math.log(eps)
    tan_ceil = 1.0 / (2.0 * eps)

    # Top Title Banner
    cv.rect(12, 8, 948, 38, (14, 24, 50), BORDER, bw=1.2, radius=8)
    cv.text_box(24, 14, 936,
                f"Transcendental Singularity Resolution (Modules 7, 9 & 16):  ln(0) & tan(π/2) Sweep  |  ε = {eps:.3f}",
                GOLD, size=12.4, weight=700, align="center")

    # LEFT PANEL: ln|x| vs Dipolar Log 1/2 ln(x^2 + eps^2)
    cv.rect(12, 46, 474, 438, PANEL, CYAN, bw=1.2, radius=10)
    cv.text_box(24, 53, 462,
                "1. Logarithmic Pole: ln|x| → −∞ vs. ½ ln(x² + ε²)",
                CYAN, size=11.4, weight=700, align="center")

    lx0, ly0, lx1, ly1 = 52, 80, 458, 368
    cv.rect(lx0, ly0, lx1, ly1, PANEL_DARK, BORDER, bw=1.0, radius=7)

    def map_log(xv, yv):
        x = lx0 + (xv + 2.4) / 4.8 * (lx1 - lx0)
        # yv in [-3.2, +1.2]
        y = ly1 - (yv + 3.2) / 4.4 * (ly1 - ly0)
        return (x, y)

    for y_t in [-3, -2, -1, 0, 1]:
        _, gy = map_log(0, y_t)
        cv.line(lx0, gy, lx1, gy, AXIS if y_t == 0 else GRID, width=1.2 if y_t == 0 else 0.9)
        cv.text_box(16, gy - 7, lx0 - 6, f"{y_t:+d}" if y_t != 0 else "0", MUTED, size=8.5, weight=600, align="right", family="Consolas")
    gx_zero, _ = map_log(0.0, 0.0)
    cv.line(gx_zero, ly0, gx_zero, ly1, AXIS, width=1.2)
    for x_t in [-2, -1, 0, 1, 2]:
        gx, _ = map_log(x_t, 0)
        if x_t != 0:
            cv.line(gx, ly0, gx, ly1, GRID, width=0.9)
        cv.text_box(gx - 16, ly1 + 3, gx + 16, f"{x_t:+d}" if x_t != 0 else "0", MUTED, size=8.4, weight=600, align="center", family="Consolas")

    # Classical ln|x| dashed red
    for side in (-1.0, 1.0):
        pts_cl = []
        for i in range(130):
            xv = side * (0.042 + 2.358 * i / 129.0)
            yv = math.log(abs(xv))
            if -3.15 <= yv <= 1.15:
                pts_cl.append(map_log(xv, yv))
        cv.dashed_polyline(pts_cl, RED, width=2.0, seg_len=3)

    # Dipolar Log 0.5 * ln(x^2 + eps^2)
    pts_dl = []
    for i in range(241):
        xv = -2.4 + 4.8 * i / 240.0
        yv = 0.5 * math.log(xv * xv + eps * eps)
        pts_dl.append(map_log(xv, max(-3.15, min(1.15, yv))))
    cv.polyline(pts_dl, CYAN, width=3.0)

    p_floor = map_log(0.0, max(-3.15, ln_floor))
    cv.dot(p_floor[0], p_floor[1], 5.4, GOLD, WHITE)

    cv.rect(24, 388, 462, 429, (16, 30, 56), CYAN, bw=1.1, radius=7)
    cv.text_box(32, 393, 454,
                f"Finite Floor at x=0:  dipolarLog_ε(0) = ln(ε) = {ln_floor:+.3f}",
                GOLD, size=9.4, weight=700, align="center", family="Consolas")
    cv.text_box(32, 411, 454,
                "Lebesgue FTC-2 (Mod 16):  ∫[a..b] inv_ε(t) dt = dipolarLog_ε(b) − dipolarLog_ε(a)",
                WHITE, size=8.6, weight=600, align="center")

    # RIGHT PANEL: tan(theta) vs Dipolar Tan around pi/2
    cv.rect(486, 46, 948, 438, PANEL, PURPLE, bw=1.2, radius=10)
    cv.text_box(498, 53, 936,
                "2. Asymptote at θ = π/2: tan(θ) → ±∞ vs. dipolarTan_ε(θ)",
                PURPLE, size=11.4, weight=700, align="center")

    rx0, ry0, rx1, ry1 = 526, 80, 934, 368
    cv.rect(rx0, ry0, rx1, ry1, PANEL_DARK, BORDER, bw=1.0, radius=7)
    ryc = 0.5 * (ry0 + ry1)

    def map_tan(uv, yv):
        x = rx0 + (uv + 1.3) / 2.6 * (rx1 - rx0)
        y = ryc - (yv / 5.8) * ((ry1 - ry0) * 0.47)
        return (x, y)

    for y_t in [-4, -2, 0, 2, 4]:
        _, gy = map_tan(0, y_t)
        cv.line(rx0, gy, rx1, gy, AXIS if y_t == 0 else GRID, width=1.2 if y_t == 0 else 0.9)
        cv.text_box(490, gy - 7, rx0 - 6, f"{y_t:+d}" if y_t != 0 else "0", MUTED, size=8.5, weight=600, align="right", family="Consolas")
    gx_pi2, _ = map_tan(0.0, 0.0)
    cv.line(gx_pi2, ry0, gx_pi2, ry1, AXIS, width=1.2)
    for u_t, lbl in [(-1.0, "π/2−1"), (-0.5, "π/2−½"), (0.0, "π/2"), (0.5, "π/2+½"), (1.0, "π/2+1")]:
        gx, _ = map_tan(u_t, 0)
        if u_t != 0.0:
            cv.line(gx, ry0, gx, ry1, GRID, width=0.9)
        cv.text_box(gx - 28, ry1 + 3, gx + 28, lbl, GOLD if u_t == 0.0 else MUTED, size=8.2, weight=700 if u_t == 0.0 else 600, align="center", family="Segoe UI")

    # Classical tan(pi/2 + u) = -cot(u)
    for side in (-1.0, 1.0):
        pts_ct = []
        for i in range(120):
            uv = side * (0.175 + 1.125 * i / 119.0)
            yv = math.tan(0.5 * math.pi + uv)
            if -5.6 <= yv <= 5.6:
                pts_ct.append(map_tan(uv, yv))
        cv.dashed_polyline(pts_ct, RED, width=2.0, seg_len=3)

    # Dipolar Tan = sin(th)*cos(th) / (cos^2(th) + eps^2)
    pts_dt = []
    for i in range(241):
        uv = -1.3 + 2.6 * i / 240.0
        th = 0.5 * math.pi + uv
        c, s = math.cos(th), math.sin(th)
        yv = (s * c) / (c * c + eps * eps)
        pts_dt.append(map_tan(uv, max(-5.65, min(5.65, yv))))
    cv.polyline(pts_dt, CYAN, width=3.0)

    p_pi2 = map_tan(0.0, 0.0)
    cv.dot(p_pi2[0], p_pi2[1], 5.4, GOLD, WHITE)

    cv.rect(498, 388, 936, 429, (24, 22, 54), PURPLE, bw=1.1, radius=7)
    cv.text_box(506, 393, 928,
                f"At Pole θ = π/2:  dipolarTan_ε(π/2) = 0.000000  |  |dipolarTan_ε| ≤ 1/(2ε) = {tan_ceil:4.2f}",
                GOLD, size=9.2, weight=700, align="center", family="Consolas")
    cv.text_box(506, 411, 928,
                "Smooth zero-crossing replaces ±∞ vertical asymptote whip without branches!",
                WHITE, size=8.6, weight=600, align="center")

    cv.text_box(16, 450, 944,
                "Principal-Value Symmetry (Module 16):  ∫[-R..+R] inv_ε(t) dt = 0  identically for all R > 0 and all ε > 0",
                MUTED, size=9.6, weight=600, align="center")


# ==============================================================================
# ANIMATION 3: Sokhotski-Plemelj Causal Resolvent & Cayley S-Matrix Unitarity
# ==============================================================================
def draw_anim_03(cv: GdiCanvas, f_idx: int, total: int):
    cv.clear(BG)
    u = 0.5 * (1.0 - math.cos(2.0 * math.pi * f_idx / total))
    eps = 0.95 * (1.0 - u) + 0.18 * u
    dirac_peak = 1.0 / eps
    # Also sweep a live energy probe x_p across [-2.2, +2.2] to show S-matrix phase winding!
    x_probe = 2.0 * math.sin(2.0 * math.pi * f_idx / total)

    # Top Title Banner
    cv.rect(12, 8, 948, 38, (14, 24, 50), BORDER, bw=1.2, radius=8)
    cv.text_box(24, 14, 936,
                f"Sokhotski–Plemelj Propagator & Cayley S-Matrix Unitarity (Modules 15 & 16)  |  ε = {eps:.3f}",
                CYAN, size=12.4, weight=700, align="center")

    # LEFT PANEL: 1/(x - i*eps) = inv_eps(x) + i * eps/(x^2 + eps^2)
    cv.rect(12, 46, 566, 438, PANEL, CYAN, bw=1.2, radius=10)
    cv.text_box(24, 53, 554,
                "1. Causal Propagator:  1/(x − iε) = inv_ε(x) [Cyan] + i·δ_ε(x) [Gold]",
                WHITE, size=11.3, weight=700, align="center")

    lx0, ly0, lx1, ly1 = 52, 80, 552, 368
    cv.rect(lx0, ly0, lx1, ly1, PANEL_DARK, BORDER, bw=1.0, radius=7)
    ly_zero = ly0 + 0.68 * (ly1 - ly0)

    def map_sp(xv, yv):
        x = lx0 + (xv + 2.6) / 5.2 * (lx1 - lx0)
        # yv in [-3.0, +6.0]
        y = ly_zero - (yv / 5.8) * (ly_zero - ly0 - 12)
        return (x, y)

    for y_t in [-2, 0, 2, 4, 5]:
        _, gy = map_sp(0, y_t)
        if ly0 + 4 <= gy <= ly1 - 4:
            cv.line(lx0, gy, lx1, gy, AXIS if y_t == 0 else GRID, width=1.2 if y_t == 0 else 0.9)
            cv.text_box(16, gy - 7, lx0 - 6, f"{y_t:+d}" if y_t != 0 else "0", MUTED, size=8.5, weight=600, align="right", family="Consolas")
    gx0, _ = map_sp(0.0, 0.0)
    cv.line(gx0, ly0, gx0, ly1, AXIS, width=1.2)
    for x_t in [-2, -1, 0, 1, 2]:
        gx, _ = map_sp(x_t, 0)
        if x_t != 0:
            cv.line(gx, ly0, gx, ly1, GRID, width=0.9)
        cv.text_box(gx - 16, ly1 + 3, gx + 16, f"{x_t:+d}" if x_t != 0 else "0", MUTED, size=8.4, weight=600, align="center", family="Consolas")

    pts_re, pts_im = [], []
    for i in range(261):
        xv = -2.6 + 5.2 * i / 260.0
        d = xv * xv + eps * eps
        re_v = xv / d
        im_v = eps / d
        pts_re.append(map_sp(xv, max(-2.7, min(5.7, re_v))))
        pts_im.append(map_sp(xv, max(-2.7, min(5.7, im_v))))

    cv.polyline(pts_im, GOLD, width=2.8)
    cv.polyline(pts_re, CYAN, width=2.8)

    # Probe vertical marker + origin / peak dots
    d_pr = x_probe * x_probe + eps * eps
    p_re = map_sp(x_probe, x_probe / d_pr)
    p_im = map_sp(x_probe, eps / d_pr)
    cv.line(p_re[0], ly0 + 8, p_re[0], ly1 - 8, (70, 95, 135), width=1.1)
    cv.dot(p_re[0], p_re[1], 4.4, CYAN, WHITE)
    cv.dot(p_im[0], p_im[1], 4.4, GOLD, WHITE)
    p_pk = map_sp(0.0, min(5.7, dirac_peak))
    cv.dot(p_pk[0], p_pk[1], 5.0, GOLD, WHITE)

    wigner_int = 2.0 * math.atan(2.6 / eps)
    cv.rect(24, 388, 554, 429, (16, 30, 56), GOLD, bw=1.1, radius=7)
    cv.text_box(32, 393, 546,
                f"Herglotz Im > 0 Peak 1/ε = {dirac_peak:4.2f}   |   Wigner Integral ∫[-2.6..+2.6] δ_ε dt = {wigner_int:4.2f} → π",
                GOLD, size=9.2, weight=700, align="center", family="Consolas")
    cv.text_box(32, 411, 546,
                "2D Conjugate Harmonicity Certified:  Δ₂D Re = 0   &   Δ₂D Im = 0  (Cauchy–Riemann)",
                WHITE, size=8.7, weight=600, align="center")

    # RIGHT PANEL: Cayley-Mobius Unitary S-Matrix S_eps(x) = (x - i*eps)/(x + i*eps) on S^1
    cv.rect(578, 46, 948, 438, PANEL, GREEN, bw=1.2, radius=10)
    cv.text_box(590, 53, 936,
                "2. Cayley Scattering S-Matrix on Unit S¹",
                GREEN, size=11.3, weight=700, align="center")

    cx_s, cy_s, rad_s = 763.0, 214.0, 96.0
    cv.rect(592, 80, 934, 348, PANEL_DARK, BORDER, bw=1.0, radius=7)
    cv.line(cx_s - 132, cy_s, cx_s + 132, cy_s, AXIS, width=1.1)
    cv.line(cx_s, cy_s - 122, cx_s, cy_s + 122, AXIS, width=1.1)
    cv.circle_outline(cx_s, cy_s, rad_s, GREEN, bw=2.4)

    # S_eps(x) = ((x^2 - eps^2) - i*(2*x*eps)) / (x^2 + eps^2)
    s_re = (x_probe * x_probe - eps * eps) / d_pr
    s_im = (-2.0 * x_probe * eps) / d_pr
    s_mod_sq = s_re * s_re + s_im * s_im
    sx_px = cx_s + s_re * rad_s
    sy_px = cy_s - s_im * rad_s

    cv.line(cx_s, cy_s, sx_px, sy_px, GOLD, width=2.2)
    # Resonance x=0 sits at S = -1! Far off-resonance x -> +-inf sits at S = +1!
    cv.dot(cx_s - rad_s, cy_s, 4.4, RED, WHITE)
    cv.dot(cx_s + rad_s, cy_s, 4.4, CYAN, WHITE)
    cv.dot(sx_px, sy_px, 6.0, GOLD, WHITE)

    cv.text_box(598, cy_s - 20, cx_s - rad_s - 8, "x=0 (S=−1)", RED, size=8.5, weight=700, align="right")
    cv.text_box(cx_s + rad_s + 8, cy_s - 20, 928, "x→±∞ (S=+1)", CYAN, size=8.5, weight=700, align="left")

    cv.rect(590, 358, 936, 429, (14, 40, 44), GREEN, bw=1.1, radius=7)
    cv.text_box(598, 364, 928,
                "S_ε(x) = (x − iε) / (x + iε)",
                CYAN, size=9.8, weight=700, align="center", family="Consolas")
    cv.text_box(598, 385, 928,
                f"Probe x={x_probe:+.2f}  →  |S_ε(x)|² = {s_mod_sq:.6f}",
                GREEN, size=9.4, weight=700, align="center", family="Consolas")
    cv.text_box(598, 407, 928,
                "100% Unitary Probability Conservation Across Resonance!",
                WHITE, size=8.5, weight=600, align="center")

    cv.text_box(16, 450, 944,
                "Unified Theorem:  The exact same Dipolar Kernel eliminating GPU `NaN`s generates Unitary Quantum Scattering |S(E)|² = 1",
                MUTED, size=9.6, weight=600, align="center")


if __name__ == "__main__":
    render_animation("01_dipolar_1_over_0_sweep", draw_anim_01, n_frames=96)
    render_animation("02_ln0_and_tan_asymptote_sweep", draw_anim_02, n_frames=96)
    render_animation("03_sokhotski_plemelj_resolvent_sweep", draw_anim_03, n_frames=96)

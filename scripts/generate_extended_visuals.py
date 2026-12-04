#!/usr/bin/env python3
"""
Pure-Python Extended Visuals Generator for dipolar-singularity-resolution:
  1. figures/fig4_sokhotski_plemelj_and_gpu.svg
     (Sokhotski-Plemelj real/imag split + GPU naive vs clamp vs branchless dipolar comparison)
  2. figures/animations/02_ln0_and_tan_asymptote_sweep.mp4 & .gif
     (Live ε-sweep comparing classical ln|x| & tan(θ) blow-ups vs smooth Dipolar Log & Tan)
  3. figures/animations/03_sokhotski_plemelj_resolvent_sweep.mp4 & .gif
     (Live ε-sweep of complex causal resolvent 1/(x - iε) = dipolarInv(x) + i*ε/(x²+ε²))
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
ANIM_DIR = os.path.join(FIG_DIR, "animations")
os.makedirs(ANIM_DIR, exist_ok=True)
FFMPEG = r"C:\ProgramData\chocolatey\bin\ffmpeg.exe"


def generate_fig4_svg():
    W, H = 940, 410
    eps = 0.28
    re_pts, im_pts = [], []
    for i in range(121):
        x = -2.4 + 4.8 * i / 120.0
        px = 55 + 370 * i / 120.0
        r_val = x / (x * x + eps * eps)
        im_val = eps / (x * x + eps * eps)
        # y center at 235; scale 34 px per unit
        re_pts.append(f"{px:.1f},{235 - r_val * 34:.1f}")
        im_pts.append(f"{px:.1f},{235 - im_val * 34:.1f}")

    # Right panel: GPU comparison near x = 0 (x in [-0.6, 0.6])
    # Naive 1/x (clipped), Asymmetric clamp 1/max(x, 0.15) (breaks odd symmetry!), Dipolar x/(x^2+0.15^2)
    e_gpu = 0.15
    dip_pts, clamp_pts, naive_pos, naive_neg = [], [], [], []
    for i in range(121):
        x = -0.6 + 1.2 * i / 120.0
        px = 505 + 380 * i / 120.0
        d_val = x / (x * x + e_gpu * e_gpu)
        c_val = 1.0 / max(x, e_gpu) if x >= 0 else 1.0 / min(x, -e_gpu)
        # Classic single-sided clamp used in shaders: 1 / max(x, e_gpu) -> completely wrong for x < 0!
        c_asym = 1.0 / max(x, e_gpu)
        dip_pts.append(f"{px:.1f},{225 - d_val * 26:.1f}")
        clamp_pts.append(f"{px:.1f},{max(95, min(330, 225 - c_asym * 18)):.1f}")
        if x > 0.08:
            y_n = 225 - (1.0 / x) * 18
            if 95 <= y_n <= 335:
                naive_pos.append(f"{px:.1f},{y_n:.1f}")
        elif x < -0.08:
            y_n = 225 - (1.0 / x) * 18
            if 95 <= y_n <= 335:
                naive_neg.append(f"{px:.1f},{y_n:.1f}")

    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">
  <rect width="{W}" height="{H}" fill="#0d1117"/>
  <text x="470" y="30" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="17" font-weight="bold" text-anchor="middle">Sokhotski–Plemelj Complex Resolvent &amp; Branchless GPU Shader Comparison</text>

  <!-- Left Panel: Sokhotski-Plemelj -->
  <rect x="35" y="50" width="410" height="305" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="55" y1="235" x2="425" y2="235" stroke="#484f58" stroke-width="1"/>
  <line x1="240" y1="85" x2="240" y2="335" stroke="#484f58" stroke-dasharray="3,3" stroke-width="1"/>
  <polyline fill="none" stroke="#58a6ff" stroke-width="2.8" points="{' '.join(re_pts)}"/>
  <polyline fill="none" stroke="#f2cc60" stroke-width="2.8" points="{' '.join(im_pts)}"/>
  <circle cx="240" cy="235" r="4.5" fill="#58a6ff"/>
  <circle cx="240" cy="{235 - (1.0/eps)*34:.1f}" r="4.5" fill="#f2cc60"/>
  <text x="240" y="72" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">1/(x − iε) = inv_ε(x) [Cyan] + i·ε/(x²+ε²) [Gold]</text>
  <text x="240" y="346" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Exact Cauchy Principal Value + Lorentzian Dirac Delta (Modules 15 &amp; 16)</text>

  <!-- Right Panel: GPU Shader Comparison -->
  <rect x="485" y="50" width="420" height="305" fill="#161b22" stroke="#30363d" rx="6"/>
  <line x1="505" y1="225" x2="885" y2="225" stroke="#484f58" stroke-width="1"/>
  <line x1="695" y1="85" x2="695" y2="335" stroke="#484f58" stroke-dasharray="3,3" stroke-width="1"/>
  <polyline fill="none" stroke="#f85149" stroke-dasharray="5,4" stroke-width="2" points="{' '.join(naive_pos)}"/>
  <polyline fill="none" stroke="#f85149" stroke-dasharray="5,4" stroke-width="2" points="{' '.join(naive_neg)}"/>
  <polyline fill="none" stroke="#d29922" stroke-dasharray="3,3" stroke-width="2" points="{' '.join(clamp_pts)}"/>
  <polyline fill="none" stroke="#3fb950" stroke-width="3" points="{' '.join(dip_pts)}"/>
  <circle cx="695" cy="225" r="4.5" fill="#3fb950"/>
  <text x="695" y="72" fill="#f0f6fc" font-family="Segoe UI, Arial, sans-serif" font-size="13" font-weight="bold" text-anchor="middle">GPU Shaders: Naive 1/x vs. max(x,ε) vs. dipolarInv</text>
  <text x="695" y="346" fill="#c9d1d9" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Red: NaN/Inf fireflies · Amber: clamp breaks sign · Green: branchless odd symmetry</text>

  <text x="470" y="388" fill="#8b949e" font-family="Segoe UI, Arial, sans-serif" font-size="11" text-anchor="middle">Machine-Verified in Lean 4 (16 Modules, 7,198 Lake jobs, 0 sorry) — dipolar-singularity-resolution</text>
</svg>
"""
    out = os.path.join(FIG_DIR, "fig4_sokhotski_plemelj_and_gpu.svg")
    with open(out, "w", encoding="utf-8") as f:
        f.write(svg)
    print(f"Generated SVG: {out}")


def _set_px(buf, W, H, x, y, r, g, b):
    if 0 <= x < W and 0 <= y < H:
        i = (y * W + x) * 3
        buf[i], buf[i + 1], buf[i + 2] = r, g, b


def _disc(buf, W, H, cx, cy, rad, r, g, b):
    for dy in range(-rad, rad + 1):
        for dx in range(-rad, rad + 1):
            if dx * dx + dy * dy <= rad * rad:
                _set_px(buf, W, H, cx + dx, cy + dy, r, g, b)


def _encode(mp4_path, gif_path, W, H, FPS, frames):
    if not os.path.exists(FFMPEG):
        return
    proc = subprocess.Popen(
        [
            FFMPEG, "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", str(FPS),
            "-i", "-", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    for buf in frames:
        proc.stdin.write(buf)
    proc.stdin.close()
    proc.wait()
    subprocess.run(
        [FFMPEG, "-y", "-i", mp4_path, "-vf", "fps=16,scale=520:-1:flags=lanczos", gif_path],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True,
    )
    print(f"Generated animation: {mp4_path} & {gif_path}")


def generate_anim2_ln0_and_tan():
    """Side-by-side live ε-sweep: Left = ln(0) vs Dipolar Log; Right = tan(π/2) vs Dipolar Tan."""
    W, H, FPS, N = 640, 320, 24, 96
    bg = bytearray(W * H * 3)
    for y in range(H):
        for x in range(W):
            i = (y * W + x) * 3
            bg[i], bg[i + 1], bg[i + 2] = 13, 17, 23
    # Panel axes
    for x in range(25, 305):
        _set_px(bg, W, H, x, 130, 55, 65, 80)  # y=0 on left panel
    for y in range(25, 295):
        _set_px(bg, W, H, 165, y, 55, 65, 80)  # x=0 on left panel
    for x in range(335, 615):
        _set_px(bg, W, H, x, 160, 55, 65, 80)  # y=0 on right panel
    for y in range(25, 295):
        _set_px(bg, W, H, 475, y, 55, 65, 80)  # θ=π/2 on right panel

    # Draw static classical blow-ups (crimson dashed)
    # Left: ln|x| for x in [-2.2, 2.2]
    for k in range(280):
        if (k // 4) % 2 == 1:
            continue
        x = -2.2 + 4.4 * k / 279.0
        if abs(x) > 0.04:
            lv = math.log(abs(x))
            py = int(130 - lv * 48)
            if 25 <= py <= 295:
                _disc(bg, W, H, 25 + k, py, 1, 248, 81, 73)
    # Right: tan(θ) for θ around π/2: θ = π/2 + u, u in [-1.2, 1.2]
    for k in range(280):
        if (k // 4) % 2 == 1:
            continue
        u = -1.2 + 2.4 * k / 279.0
        if abs(u) > 0.14:
            tv = math.tan(0.5 * math.pi + u)
            py = int(160 - tv * 20)
            if 25 <= py <= 295:
                _disc(bg, W, H, 335 + k, py, 1, 248, 81, 73)

    frames = []
    for f in range(N):
        buf = bytearray(bg)
        t = 0.5 * (1.0 - math.cos(2.0 * math.pi * f / N))
        eps = 0.85 * (1.0 - t) + 0.08 * t
        # Left: Dipolar Log 0.5 * ln(x^2 + eps^2)
        for k in range(280):
            x = -2.2 + 4.4 * k / 279.0
            lv = 0.5 * math.log(x * x + eps * eps)
            py = int(130 - lv * 48)
            if 25 <= py <= 295:
                _disc(buf, W, H, 25 + k, py, 1, 88, 166, 255)
        y0_log = max(28, min(292, int(130 - math.log(eps) * 48)))
        _disc(buf, W, H, 165, y0_log, 5, 242, 204, 96)  # Gold finite floor at x=0

        # Right: Dipolar Tan = sin(θ) * cos(θ) / (cos(θ)^2 + eps^2)
        for k in range(280):
            u = -1.2 + 2.4 * k / 279.0
            th = 0.5 * math.pi + u
            c, s = math.cos(th), math.sin(th)
            dt = s * c / (c * c + eps * eps)
            py = int(160 - dt * 20)
            if 25 <= py <= 295:
                _disc(buf, W, H, 335 + k, py, 1, 88, 166, 255)
        _disc(buf, W, H, 475, 160, 5, 242, 204, 96)  # Gold exact 0 at θ=π/2
        frames.append(buf)

    _encode(
        os.path.join(ANIM_DIR, "02_ln0_and_tan_asymptote_sweep.mp4"),
        os.path.join(ANIM_DIR, "02_ln0_and_tan_asymptote_sweep.gif"),
        W, H, FPS, frames,
    )


def generate_anim3_sokhotski_plemelj():
    """Live ε-sweep of Sokhotski-Plemelj: Re = dipolarInv (cyan) + Im = Lorentzian Dirac (gold)."""
    W, H, FPS, N = 640, 320, 24, 96
    bg = bytearray(W * H * 3)
    for y in range(H):
        for x in range(W):
            i = (y * W + x) * 3
            bg[i], bg[i + 1], bg[i + 2] = 13, 17, 23
    for x in range(30, 610):
        _set_px(bg, W, H, x, 200, 60, 70, 85)
    for y in range(25, 295):
        _set_px(bg, W, H, 320, y, 60, 70, 85)

    frames = []
    for f in range(N):
        buf = bytearray(bg)
        t = 0.5 * (1.0 - math.cos(2.0 * math.pi * f / N))
        eps = 1.0 * (1.0 - t) + 0.18 * t
        for k in range(580):
            x = -2.6 + 5.2 * k / 579.0
            re_v = x / (x * x + eps * eps)
            im_v = eps / (x * x + eps * eps)
            yr = int(200 - re_v * 32)
            yi = int(200 - im_v * 32)
            if 22 <= yr <= 298:
                _disc(buf, W, H, 30 + k, yr, 1, 88, 166, 255)   # Cyan Re = dipolarInv
            if 22 <= yi <= 298:
                _disc(buf, W, H, 30 + k, yi, 1, 242, 204, 96)   # Gold Im = Dirac/Poisson
        _disc(buf, W, H, 320, 200, 5, 88, 166, 255)
        y_peak = max(25, int(200 - (1.0 / eps) * 32))
        _disc(buf, W, H, 320, y_peak, 5, 242, 204, 96)
        frames.append(buf)

    _encode(
        os.path.join(ANIM_DIR, "03_sokhotski_plemelj_resolvent_sweep.mp4"),
        os.path.join(ANIM_DIR, "03_sokhotski_plemelj_resolvent_sweep.gif"),
        W, H, FPS, frames,
    )


if __name__ == "__main__":
    generate_fig4_svg()
    from generate_animations import render_animation, draw_anim_02, draw_anim_03
    render_animation("02_ln0_and_tan_asymptote_sweep", draw_anim_02, n_frames=96)
    render_animation("03_sokhotski_plemelj_resolvent_sweep", draw_anim_03, n_frames=96)

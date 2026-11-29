#!/usr/bin/env python3
"""
Pure-Python + ffmpeg HD animation generator for Paper #1:
Live ε-sweep of the dipolar regularized inverse x/(x^2 + ε^2) vs. classical 1/x.
Produces both .mp4 and .gif in figures/animations/.
"""
import math
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(ROOT, "figures", "animations")
os.makedirs(OUT_DIR, exist_ok=True)

W, H = 640, 360
FRAMES = 72


def draw_line(buf, x0, y0, x1, y1, r, g, b):
    dx, dy = abs(x1 - x0), abs(y1 - y0)
    sx = 1 if x0 < x1 else -1
    sy = 1 if y0 < y1 else -1
    err = dx - dy
    while True:
        if 0 <= x0 < W and 0 <= y0 < H:
            idx = (y0 * W + x0) * 3
            buf[idx] = r; buf[idx + 1] = g; buf[idx + 2] = b
        if x0 == x1 and y0 == y1:
            break
        e2 = 2 * err
        if e2 > -dy:
            err -= dy; x0 += sx
        if e2 < dx:
            err += dx; y0 += sy


def render_frame(frame_idx):
    # Dark slate background (#0f172a)
    buf = bytearray([15, 23, 42] * (W * H))
    # Axes
    cx, cy = W // 2, H // 2
    draw_line(buf, 30, cy, W - 30, cy, 71, 85, 105)
    draw_line(buf, cx, 25, cx, H - 25, 71, 85, 105)

    # Classical 1/x (crimson dashed-like)
    for side in (-1, 1):
        prev = None
        for i in range(140):
            x = side * (0.16 + 2.84 * i / 139.0)
            y = 1.0 / x
            if -6.0 <= y <= 6.0:
                px = int(30 + (x + 3.0) / 6.0 * (W - 60))
                py = int(H - 25 - (y + 6.0) / 12.0 * (H - 50))
                if prev is not None and (i % 3 != 0):
                    draw_line(buf, prev[0], prev[1], px, py, 239, 68, 68)
                prev = (px, py)

    # Smooth oscillating eps in [0.08, 0.85]
    t = 0.5 * (1.0 - math.cos(2.0 * math.pi * frame_idx / FRAMES))
    eps = 0.85 * (0.08 / 0.85) ** t

    # Dipolar inverse x/(x^2 + eps^2) in bright cyan (#22d3ee)
    prev = None
    for i in range(360):
        x = -3.0 + 6.0 * i / 359.0
        y = x / (x * x + eps * eps)
        y_clamped = max(-6.0, min(6.0, y))
        px = int(30 + (x + 3.0) / 6.0 * (W - 60))
        py = int(H - 25 - (y_clamped + 6.0) / 12.0 * (H - 50))
        if prev is not None:
            draw_line(buf, prev[0], prev[1], px, py, 34, 211, 238)
            draw_line(buf, prev[0], max(0, prev[1] - 1), px, max(0, py - 1), 34, 211, 238)
        prev = (px, py)

    # Origin dot (exact value 0) in gold (#facc15)
    for dy in range(-3, 4):
        for dx in range(-3, 4):
            if dx * dx + dy * dy <= 9:
                idx = ((cy + dy) * W + (cx + dx)) * 3
                buf[idx] = 250; buf[idx + 1] = 204; buf[idx + 2] = 21
    return bytes(buf)


def main():
    mp4_path = os.path.join(OUT_DIR, "01_dipolar_1_over_0_sweep.mp4")
    gif_path = os.path.join(OUT_DIR, "01_dipolar_1_over_0_sweep.gif")
    proc = subprocess.Popen(
        [
            "ffmpeg", "-y", "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{W}x{H}", "-pix_fmt", "rgb24", "-r", "24", "-i", "-",
            "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", mp4_path,
        ],
        stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    for i in range(FRAMES):
        proc.stdin.write(render_frame(i))
    proc.stdin.close()
    proc.wait()

    subprocess.run(
        ["ffmpeg", "-y", "-i", mp4_path, "-vf", "fps=18,scale=640:-1:flags=lanczos", gif_path],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    print("Generated Paper #1 animations:", mp4_path, gif_path)


if __name__ == "__main__":
    main()

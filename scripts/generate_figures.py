#!/usr/bin/env python3
"""
Zero-dependency pure-Python vector SVG figure generator comparing classical
indeterminacies (1/0, 0/0, ∞-∞, 0·∞, 0^0, 1^∞, ∞^0, ln 0, UV divergence)
against their Lean 4 machine-verified dipolar regularizations.
"""
import math
import os

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
os.makedirs(OUT_DIR, exist_ok=True)


def polyline(points, color, width=2.0, dash=""):
    pts = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    d = f' stroke-dasharray="{dash}"' if dash else ""
    return f'<polyline fill="none" stroke="{color}" stroke-width="{width}"{d} points="{pts}"/>'


def panel_frame(ox, oy, w, h, title, xlabel, ylabel):
    return f"""
  <rect x="{ox}" y="{oy}" width="{w}" height="{h}" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.2" rx="6"/>
  <text x="{ox + w/2:.1f}" y="{oy - 10}" text-anchor="middle" font-family="Georgia, serif" font-size="13" font-weight="bold" fill="#0f172a">{title}</text>
  <text x="{ox + w/2:.1f}" y="{oy + h + 24}" text-anchor="middle" font-family="Georgia, serif" font-size="11" fill="#334155">{xlabel}</text>
  <text x="{ox - 28}" y="{oy + h/2:.1f}" text-anchor="middle" font-family="Georgia, serif" font-size="11" fill="#334155" transform="rotate(-90 {ox - 28} {oy + h/2:.1f})">{ylabel}</text>
"""


def map_pt(x, y, xmin, xmax, ymin, ymax, ox, oy, w, h):
    px = ox + (x - xmin) / (xmax - xmin) * w
    py = oy + h - (y - ymin) / (ymax - ymin) * h
    return px, py


def make_fig1():
    W, H = 1200, 390
    pw, ph = 340, 260
    oy = 70
    oxs = [45, 435, 825]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="#f8fafc"/>',
        f'<text x="{W/2}" y="30" text-anchor="middle" font-family="Georgia, serif" font-size="16" font-weight="bold" fill="#0f172a">Figure 1: Classical Blow-Ups (1/0, ln 0) vs. Lean-Verified Dipolar Regularizations</text>',
    ]

    # Panel A: 1/x vs x/(x^2 + eps^2)
    ox = oxs[0]
    parts.append(panel_frame(ox, oy, pw, ph, "(a) 1/0 Dipolar Inverse: x / (x² + ε²)", "x", "f(x)"))
    # Axes
    x0, y0 = map_pt(0, 0, -3, 3, -6, 6, ox, oy, pw, ph)
    parts.append(f'<line x1="{ox}" y1="{y0:.1f}" x2="{ox+pw}" y2="{y0:.1f}" stroke="#94a3b8" stroke-width="0.8"/>')
    parts.append(f'<line x1="{x0:.1f}" y1="{oy}" x2="{x0:.1f}" y2="{oy+ph}" stroke="#94a3b8" stroke-width="0.8"/>')
    # Classical 1/x
    for side in (-1, 1):
        pts = []
        for i in range(180):
            x = side * (0.17 + 2.83 * i / 179.0)
            y = 1.0 / x
            if -6 <= y <= 6:
                pts.append(map_pt(x, y, -3, 3, -6, 6, ox, oy, pw, ph))
        parts.append(polyline(pts, "#dc2626", 1.5, "5,4"))
    for eps, col in [(0.5, "#2563eb"), (0.2, "#0d9488"), (0.1, "#7c3aed")]:
        pts = [map_pt(-3 + 6 * i / 300.0, (-3 + 6 * i / 300.0) / ((-3 + 6 * i / 300.0) ** 2 + eps ** 2),
                      -3, 3, -6, 6, ox, oy, pw, ph) for i in range(301)]
        parts.append(polyline(pts, col, 2.0))
    parts.append(f'<circle cx="{x0:.1f}" cy="{y0:.1f}" r="4" fill="#0f172a"/>')
    parts.append(f'<text x="{ox+12}" y="{oy+20}" font-family="sans-serif" font-size="10" fill="#dc2626">-- Classical 1/x (blow-up)</text>')
    parts.append(f'<text x="{ox+12}" y="{oy+35}" font-family="sans-serif" font-size="10" fill="#0d9488">— Dipolar bounded |f| ≤ 1/(2ε)</text>')

    # Panel B: ln|x| vs (1/2) ln(x^2 + eps^2)
    ox = oxs[1]
    parts.append(panel_frame(ox, oy, pw, ph, "(b) ln(0) Dipolar Log: ½ ln(x² + ε²)", "x", "g(x)"))
    x0, y0 = map_pt(0, 0, -3, 3, -3.5, 1.5, ox, oy, pw, ph)
    parts.append(f'<line x1="{ox}" y1="{y0:.1f}" x2="{ox+pw}" y2="{y0:.1f}" stroke="#94a3b8" stroke-width="0.8"/>')
    parts.append(f'<line x1="{x0:.1f}" y1="{oy}" x2="{x0:.1f}" y2="{oy+ph}" stroke="#94a3b8" stroke-width="0.8"/>')
    for side in (-1, 1):
        pts = []
        for i in range(180):
            x = side * (0.04 + 2.96 * i / 179.0)
            y = math.log(abs(x))
            if -3.5 <= y <= 1.5:
                pts.append(map_pt(x, y, -3, 3, -3.5, 1.5, ox, oy, pw, ph))
        parts.append(polyline(pts, "#dc2626", 1.5, "5,4"))
    for eps, col in [(0.5, "#2563eb"), (0.2, "#0d9488"), (0.06, "#7c3aed")]:
        pts = [map_pt(-3 + 6 * i / 300.0, 0.5 * math.log((-3 + 6 * i / 300.0) ** 2 + eps ** 2),
                      -3, 3, -3.5, 1.5, ox, oy, pw, ph) for i in range(301)]
        parts.append(polyline(pts, col, 2.0))
    parts.append(f'<text x="{ox+12}" y="{oy+225}" font-family="sans-serif" font-size="10" fill="#dc2626">-- Classical ln|x| → -∞</text>')
    parts.append(f'<text x="{ox+12}" y="{oy+240}" font-family="sans-serif" font-size="10" fill="#0d9488">— Dipolar min = ln(ε) (finite)</text>')

    # Panel C: Stereographic S^1
    ox = oxs[2]
    parts.append(panel_frame(ox, oy, pw, ph, "(c) Stereographic S¹: x ↦ 1/x = Reflection", "cos θ = (1-x²)/(1+x²)", "sin θ = 2x/(1+x²)"))
    cx, cy = ox + pw / 2, oy + ph / 2
    rad = 95
    parts.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{rad}" fill="none" stroke="#1e293b" stroke-width="2"/>')
    parts.append(f'<line x1="{cx-rad-20}" y1="{cy}" x2="{cx+rad+20}" y2="{cy}" stroke="#94a3b8" stroke-width="0.8"/>')
    parts.append(f'<line x1="{cx}" y1="{cy-rad-20}" x2="{cx}" y2="{cy+rad+20}" stroke="#94a3b8" stroke-width="0.8"/>')
    for v, lbl in [(0, "x=0"), (1, "x=1"), (-1, "x=-1")]:
        sx = (1 - v * v) / (1 + v * v)
        sy = (2 * v) / (1 + v * v)
        px, py = cx + rad * sx, cy - rad * sy
        parts.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="4.5" fill="#2563eb"/>')
        parts.append(f'<text x="{px+8:.1f}" y="{py-6:.1f}" font-family="sans-serif" font-size="10" fill="#1e293b">{lbl}</text>')
    # North Pole (-1, 0)
    parts.append(f'<circle cx="{cx-rad:.1f}" cy="{cy:.1f}" r="6" fill="#dc2626"/>')
    parts.append(f'<text x="{cx-rad-36:.1f}" y="{cy-10:.1f}" font-family="sans-serif" font-size="11" font-weight="bold" fill="#dc2626">±∞ Pole</text>')

    parts.append("</svg>")
    with open(os.path.join(OUT_DIR, "fig1_division_and_log_regularization.svg"), "w", encoding="utf-8") as f:
        f.write("\n".join(parts))


def make_fig2():
    W, H = 1200, 390
    pw, ph = 340, 260
    oy = 70
    oxs = [45, 435, 825]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="#f8fafc"/>',
        f'<text x="{W/2}" y="30" text-anchor="middle" font-family="Georgia, serif" font-size="16" font-weight="bold" fill="#0f172a">Figure 2: Resolution of 0/0, 0·∞, and Dual 0⁰ ↔ ∞⁰ Logarithmic Fibers</text>',
    ]

    # Panel A: Rotor psi / (psi + eps)
    ox = oxs[0]
    parts.append(panel_frame(ox, oy, pw, ph, "(a) 0/0 Phase Rotor: ψ / (ψ + ε)", "ψ ≥ 0", "rotorReg(ψ)"))
    _, y1 = map_pt(0, 1, 0, 2, 0, 1.15, ox, oy, pw, ph)
    parts.append(f'<line x1="{ox}" y1="{y1:.1f}" x2="{ox+pw}" y2="{y1:.1f}" stroke="#dc2626" stroke-width="1.2" stroke-dasharray="5,4"/>')
    for eps, col in [(0.3, "#2563eb"), (0.08, "#0d9488"), (0.015, "#7c3aed")]:
        pts = [map_pt(2 * i / 250.0, (2 * i / 250.0) / (2 * i / 250.0 + eps), 0, 2, 0, 1.15, ox, oy, pw, ph) for i in range(251)]
        parts.append(polyline(pts, col, 2.0))
    parts.append(f'<text x="{ox+120}" y="{oy+225}" font-family="sans-serif" font-size="10" fill="#7c3aed">Exact at ψ=0: 0; lim → 1 for ψ&gt;0</text>')

    # Panel B: 0 * infinity -> x^2 / (x^2 + eps^2)
    ox = oxs[1]
    parts.append(panel_frame(ox, oy, pw, ph, "(b) 0 · ∞ Balance: x² / (x² + ε²)", "x", "x · dipolarInv(x)"))
    _, y1 = map_pt(0, 1, -2.5, 2.5, 0, 1.15, ox, oy, pw, ph)
    parts.append(f'<line x1="{ox}" y1="{y1:.1f}" x2="{ox+pw}" y2="{y1:.1f}" stroke="#dc2626" stroke-width="1.2" stroke-dasharray="5,4"/>')
    for eps, col in [(0.5, "#2563eb"), (0.15, "#0d9488"), (0.04, "#7c3aed")]:
        pts = [map_pt(-2.5 + 5 * i / 300.0, ((-2.5 + 5 * i / 300.0) ** 2) / ((-2.5 + 5 * i / 300.0) ** 2 + eps ** 2),
                      -2.5, 2.5, 0, 1.15, ox, oy, pw, ph) for i in range(301)]
        parts.append(polyline(pts, col, 2.0))
    parts.append(f'<text x="{ox+90}" y="{oy+225}" font-family="sans-serif" font-size="10" fill="#0d9488">Strictly bounded in [0, 1) → 1</text>')

    # Panel C: 0^0 <-> inf^0 fiber e^c
    ox = oxs[2]
    parts.append(panel_frame(ox, oy, pw, ph, "(c) Dual 0⁰ ↔ ∞⁰ Fiber: x^(c/ln x) = eᶜ", "Logarithmic rate c", "Fiber value eᶜ"))
    pts = [map_pt(-2 + 4 * i / 200.0, math.exp(-2 + 4 * i / 200.0), -2, 2, 0, 7.6, ox, oy, pw, ph) for i in range(201)]
    parts.append(polyline(pts, "#0d9488", 2.4))
    px, py = map_pt(0, 1, -2, 2, 0, 7.6, ox, oy, pw, ph)
    parts.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="5" fill="#dc2626"/>')
    parts.append(f'<text x="{px+10:.1f}" y="{py-6:.1f}" font-family="sans-serif" font-size="10" font-weight="bold" fill="#dc2626">Ground state c=0 → 1</text>')

    parts.append("</svg>")
    with open(os.path.join(OUT_DIR, "fig2_zero_over_zero_and_power_fibers.svg"), "w", encoding="utf-8") as f:
        f.write("\n".join(parts))


def make_fig3():
    W, H = 1200, 390
    pw, ph = 340, 260
    oy = 70
    oxs = [45, 435, 825]
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="#f8fafc"/>',
        f'<text x="{W/2}" y="30" text-anchor="middle" font-family="Georgia, serif" font-size="16" font-weight="bold" fill="#0f172a">Figure 3: Split-Complex Null Cone (j²=1), Clifford Torus T² &amp; UV Phase Cutoff</text>',
    ]

    # Panel A: Null Cone j^2 = 1
    ox = oxs[0]
    parts.append(panel_frame(ox, oy, pw, ph, "(a) Split-Complex j²=1 &amp; Null Cone", "Real axis a", "Hyperbolic axis b (j)"))
    p1 = map_pt(-2.5, -2.5, -2.5, 2.5, -2.5, 2.5, ox, oy, pw, ph)
    p2 = map_pt(2.5, 2.5, -2.5, 2.5, -2.5, 2.5, ox, oy, pw, ph)
    p3 = map_pt(-2.5, 2.5, -2.5, 2.5, -2.5, 2.5, ox, oy, pw, ph)
    p4 = map_pt(2.5, -2.5, -2.5, 2.5, -2.5, 2.5, ox, oy, pw, ph)
    parts.append(f'<line x1="{p1[0]:.1f}" y1="{p1[1]:.1f}" x2="{p2[0]:.1f}" y2="{p2[1]:.1f}" stroke="#dc2626" stroke-width="2.2"/>')
    parts.append(f'<line x1="{p3[0]:.1f}" y1="{p3[1]:.1f}" x2="{p4[0]:.1f}" y2="{p4[1]:.1f}" stroke="#7c3aed" stroke-width="2.2"/>')
    for k in (0.7, 1.3):
        for sgn in (-1, 1):
            pts = [map_pt(sgn * k * math.cosh(-1.2 + 2.4 * i / 100.0), k * math.sinh(-1.2 + 2.4 * i / 100.0),
                          -2.5, 2.5, -2.5, 2.5, ox, oy, pw, ph) for i in range(101)]
            parts.append(polyline(pts, "#2563eb", 1.3))
    parts.append(f'<text x="{ox+12}" y="{oy+20}" font-family="sans-serif" font-size="10" fill="#dc2626">e₊: a = b (N=0)</text>')
    parts.append(f'<text x="{ox+12}" y="{oy+35}" font-family="sans-serif" font-size="10" fill="#7c3aed">e₋: a = -b (N=0)</text>')

    # Panel B: Projected Clifford Torus T^2 in S^3
    ox = oxs[1]
    parts.append(panel_frame(ox, oy, pw, ph, "(b) Clifford Torus T² ⊂ S³ Compact Lift", "Projected X", "Projected Y"))
    cx, cy = ox + pw / 2, oy + ph / 2
    R, r = 72.0, 32.0
    for k in range(18):
        u = 2 * math.pi * k / 18.0
        pts = []
        for i in range(61):
            v = 2 * math.pi * i / 60.0
            x3 = (R + r * math.cos(v)) * math.cos(u)
            y3 = (R + r * math.cos(v)) * math.sin(u) * 0.55 + r * math.sin(v) * 0.8
            pts.append((cx + x3, cy - y3))
        parts.append(polyline(pts, "#93c5fd", 0.9))
    # Bounded golden geodesic on T^2
    pts = []
    for i in range(400):
        t = 6 * math.pi * i / 399.0
        u, v = t, 1.6180339887 * t
        x3 = (R + r * math.cos(v)) * math.cos(u)
        y3 = (R + r * math.cos(v)) * math.sin(u) * 0.55 + r * math.sin(v) * 0.8
        pts.append((cx + x3, cy - y3))
    parts.append(polyline(pts, "#ea580c", 1.8))
    parts.append(f'<text x="{ox+55}" y="{oy+245}" font-family="sans-serif" font-size="10" fill="#ea580c">Exact unit S³ norm = 1 ∀ (x,y) ∈ ℝ²</text>')

    # Panel C: UV Phase Cutoff
    ox = oxs[2]
    parts.append(panel_frame(ox, oy, pw, ph, "(c) UV Cutoff: ω e^(-ω/ω_c) ≤ ω_c / e", "Frequency ω ≥ 0", "Spectral Density"))
    pts_c = [map_pt(w, w, 0, 10, 0, 2.2, ox, oy, pw, ph) for w in [0, 2.2]]
    parts.append(polyline(pts_c, "#dc2626", 1.5, "5,4"))
    for wc, col in [(1.5, "#2563eb"), (3.0, "#0d9488")]:
        pts = [map_pt(10 * i / 250.0, (10 * i / 250.0) * math.exp(-(10 * i / 250.0) / wc),
                      0, 10, 0, 2.2, ox, oy, pw, ph) for i in range(251)]
        parts.append(polyline(pts, col, 2.2))
    parts.append(f'<text x="{ox+120}" y="{oy+25}" font-family="sans-serif" font-size="10" fill="#dc2626">-- Classical UV ω → ∞</text>')
    parts.append(f'<text x="{ox+120}" y="{oy+40}" font-family="sans-serif" font-size="10" fill="#0d9488">— Bounded ≤ ω_c / e</text>')

    parts.append("</svg>")
    with open(os.path.join(OUT_DIR, "fig3_clifford_torus_and_uv_cutoff.svg"), "w", encoding="utf-8") as f:
        f.write("\n".join(parts))


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 pure-Python vector SVG figures in:", OUT_DIR)

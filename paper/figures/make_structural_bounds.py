#!/usr/bin/env python3
"""Generate structural bounds figure for Theorem 3 (block histogram + 1793 window escape)."""

from __future__ import annotations

import argparse
from math import isqrt
from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A10"
RED = "#A62626"
TINT = "#DCE9F4"
MUTED = "#4A5568"
INK = "#1A1A1A"

ROOT3 = 3.0**0.5
L_WIN = -2.0 * (ROOT3 - 1.0) / 3.0  # -0.48803387...
U_WIN = 1.0 - 2.0 / ROOT3           # -0.15470054...


def frac_root3_float(v: int) -> float:
    scale = 10**18
    rem = isqrt(3 * v * v * scale * scale) % scale
    return rem / scale


def main() -> int:
    ap = argparse.ArgumentParser(description="Build structural_bounds.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "structural_bounds.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.2,
        "axes.edgecolor": "#8AA0B0",
        "axes.linewidth": 0.7,
    })

    # Exact counts from recompute.py (verified over all 2,000,000 odd v <= 4,000,000)
    ks = [0, 1, 2, 3, 4, 5]
    counts = [1422649, 494016, 72669, 9693, 973, 0]

    # Exact chain from 1793: 1793 -> 2689 -> 4033 -> 6049 -> 9073
    chain = [1793, 2689, 4033, 6049]
    ds = [frac_root3_float(v) - (ROOT3 - 1.0) for v in chain]

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 2.25),
        gridspec_kw={"width_ratios": [1.0, 1.25], "wspace": 0.25},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: Exact block-count histogram ----
    ax1.bar(ks[:5], counts[:5], width=0.62, color=NAVY, edgecolor=DARK_NAVY, lw=0.6, zorder=3)
    ax1.bar([5], [0.75], width=0.62, color="none", edgecolor=RED, ls="--", lw=1.0, zorder=3)
    ax1.set_yscale("log")
    ax1.set_ylim(0.5, 1.1e7)
    ax1.set_xlim(-0.78, 5.65)
    ax1.set_xticks(ks)
    ax1.set_xticklabels(["0", "1", "2", "3", "4", "5"])
    ax1.set_xlabel("Consecutive 3v − 1 blocks starting at odd v", color=INK)
    ax1.set_ylabel("Count of odd v ≤ 4×10⁶ (log)", color=INK)
    ax1.set_title("A. Exact block census (2×10⁶ odd starts)", fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)
    for k, c in zip(ks, counts):
        y_pos = max(c, 0.85) * 1.45
        lbl = f"{c:,}" if c > 0 else "0\n(Thm. 3)"
        col = INK if c > 0 else RED
        fw = "normal" if c > 0 else "bold"
        ax1.text(k, y_pos, lbl, ha="center", va="bottom", fontsize=6.9, color=col, fontweight=fw)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Panel B: Window escape for v0 = 1793 ----
    ax2.axvspan(L_WIN, U_WIN, color=TINT, zorder=1)
    ax2.axvline(L_WIN, color=NAVY, ls="--", lw=0.9, zorder=2)
    ax2.axvline(U_WIN, color=NAVY, ls="--", lw=0.9, zorder=2)
    ax2.axvline(0.0, color=MUTED, ls=":", lw=0.7, zorder=2)

    y_pts = 0.48
    offsets = [(0.02, 0.10, "left"), (-0.005, 0.10, "center"), (0.0, 0.10, "center"), (0.0, 0.10, "center")]
    for j, (v, d) in enumerate(zip(chain, ds)):
        inside = L_WIN < d < U_WIN
        col = NAVY if inside else RED
        fc = NAVY if inside else "white"
        ax2.scatter([d], [y_pts], s=52, facecolor=fc, edgecolor=col, lw=1.5, zorder=4)
        dx, dy, ha = offsets[j]
        if j == 0:
            ax2.text(d + 0.015, y_pts + 0.10, f"d₀\n({v})", ha="left", va="bottom",
                     fontsize=7.2, color=col, fontweight="bold", zorder=5)
        elif j == 1:
            ax2.text(d - 0.008, y_pts + 0.10, f"d₁\n({v})", ha="center", va="bottom",
                     fontsize=7.2, color=col, fontweight="bold", zorder=5)
        else:
            sub = "₂" if j == 2 else "₃"
            ax2.text(d, y_pts + 0.10, f"d{sub}\n({v})", ha="center", va="bottom",
                     fontsize=7.2, color=col, fontweight="bold", zorder=5)
        if j + 1 < len(ds):
            ax2.annotate(
                "", xy=(ds[j + 1] + 0.015, y_pts - 0.06), xytext=(d - 0.015, y_pts - 0.06),
                arrowprops=dict(arrowstyle="->", color=INK, lw=0.9, connectionstyle="arc3,rad=0.28"),
                zorder=3,
            )

    ax2.text((L_WIN + U_WIN) / 2.0, 0.94, "continuation window (L, U)\nratio L / U = 2 + 2/√3 ≈ 3.155",
             ha="center", va="top", fontsize=7.3, color=DARK_NAVY, fontweight="bold",
             bbox=dict(facecolor=TINT, edgecolor="none", pad=1.4, alpha=0.92), zorder=6)
    ax2.text(-0.32, 0.17, "between consecutive block starts: dⱼ₊₁ = (3/2)·dⱼ  ⇒  d₃ = (27/8)·d₀ < L",
             ha="center", va="center", fontsize=6.7, color=INK,
             bbox=dict(facecolor="white", edgecolor="none", pad=1.6, alpha=0.92), zorder=6)
    ax2.text(L_WIN - 0.01, 0.03, "L ≈ −0.488", ha="right", va="bottom", fontsize=6.9, color=NAVY)
    ax2.text(U_WIN + 0.01, 0.03, "U ≈ −0.155", ha="left", va="bottom", fontsize=6.9, color=NAVY)
    ax2.set_xlim(-0.68, 0.06)
    ax2.set_ylim(0.0, 1.0)
    ax2.set_yticks([])
    ax2.set_xlabel(r"Shifted fractional part  $d = \{v\sqrt{3}\} - (\sqrt{3} - 1)$", color=INK)
    ax2.set_title("B. Window escape at v₀ = 1,793 (Thm. 3)", fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.spines["left"].set_visible(False)

    fig.subplots_adjust(left=0.095, right=0.985, top=0.87, bottom=0.21, wspace=0.18)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.25 in @ 300 DPI); L={L_WIN:.6f}, U={U_WIN:.6f}, ds={[round(x, 6) for x in ds]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

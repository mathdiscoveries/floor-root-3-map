#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero figure at 1:1 print scale (6.5in x 1.62in, 300 DPI)."""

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
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"
PANEL = "#F2F4F6"
TINT = "#EDF3F7"


def T3(n: int) -> int:
    return n // 2 if n % 2 == 0 else isqrt(3 * n * n)


def T2(n: int) -> int:
    return n // 2 if n % 2 == 0 else isqrt(2 * n * n)


def orbit(n: int, step) -> list[int]:
    xs = [n]
    while xs[-1] != 1:
        xs.append(step(xs[-1]))
    return xs


def main() -> int:
    ap = argparse.ArgumentParser(description="Build hero_floor_root_3_map.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "hero_floor_root_3_map.png"),
        help="Output PNG path",
    )
    args = ap.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "font.size": 8.0,
        "axes.edgecolor": "#8AA0B0",
        "axes.linewidth": 0.7,
    })

    # 1:1 print scale: 6.50 in x 1.55 in (aspect 4.19:1)
    fig, axes = plt.subplots(
        1, 3,
        figsize=(6.50, 1.55),
        gridspec_kw={"width_ratios": [1.05, 1.05, 1.25], "wspace": 0.30},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: floor(n*sqrt(2)) descent from 11 ----
    ax = axes[0]
    o2 = orbit(11, T2)[:11]  # 11..5 (10 steps)
    steps2 = np.arange(len(o2))
    ax.axhline(11, color=MUTED, ls="--", lw=0.7, zorder=1)
    ax.plot(steps2, o2, color=GREEN, lw=1.4, zorder=2)
    odd2 = [i for i, v in enumerate(o2) if v % 2 == 1]
    evn2 = [i for i, v in enumerate(o2) if v % 2 == 0]
    ax.scatter(odd2, [o2[i] for i in odd2], s=18, color=GREEN, zorder=3)
    ax.scatter(evn2, [o2[i] for i in evn2], s=18, facecolors="white", edgecolors=GREEN, lw=1.0, zorder=3)
    ax.set_yscale("log")
    ax.set_ylim(3.5, 150)
    ax.set_xlim(-0.4, 10.5)
    ax.set_yticks([5, 10, 40, 80])
    ax.set_yticklabels(["5", "10", "40", "80"], fontsize=7.5)
    ax.set_xticks([0, 3, 6, 9])
    ax.set_xticklabels(["0", "3", "6", "9"], fontsize=7.5)
    ax.set_xlabel("Step", fontsize=8.0, labelpad=1.5, color=INK)
    ax.set_ylabel("Value (log)", fontsize=8.0, labelpad=1.5, color=INK)
    ax.set_title(r"$\lfloor n\sqrt{2}\rfloor$: proved descent", fontsize=8.5, fontweight="bold", color=GREEN, loc="left", pad=3)
    ax.annotate("80 = 8×10", xy=(6, 80), xytext=(1.3, 95), fontsize=7.5, color=GREEN, fontweight="bold")
    ax.annotate("10 < 11", xy=(9, 10), xytext=(5.7, 4.4), fontsize=7.5, color=INK,
                arrowprops=dict(arrowstyle="->", color=INK, lw=0.6, shrinkA=1, shrinkB=2))
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel B: floor(n*sqrt(3)) from 9 (hidden 3n-1/3n-2) ----
    ax = axes[1]
    o9 = orbit(9, T3)  # 13 values, steps 0..12
    steps9 = np.arange(len(o9))
    ax.axhline(9, color=MUTED, ls="--", lw=0.7, zorder=1)
    ax.plot(steps9, o9, color=NAVY, lw=1.4, zorder=2)
    odd9 = [i for i, v in enumerate(o9) if v % 2 == 1]
    evn9 = [i for i, v in enumerate(o9) if v % 2 == 0]
    ax.scatter(odd9, [o9[i] for i in odd9], s=18, color=NAVY, zorder=3)
    ax.scatter(evn9, [o9[i] for i in evn9], s=18, facecolors="white", edgecolors=NAVY, lw=1.0, zorder=3)
    ax.set_yscale("log")
    ax.set_ylim(0.7, 150)
    ax.set_xlim(-0.4, 12.5)
    ax.set_yticks([1, 9, 37, 74])
    ax.set_yticklabels(["1", "9", "37", "74"], fontsize=7.5)
    ax.set_xticks([0, 4, 8, 12])
    ax.set_xticklabels(["0", "4", "8", "12"], fontsize=7.5)
    ax.set_xlabel("Step", fontsize=8.0, labelpad=1.5, color=INK)
    ax.set_title(r"$\lfloor n\sqrt{3}\rfloor$: hidden $3n-1$", fontsize=8.5, fontweight="bold", color=NAVY, loc="left", pad=3)
    ax.annotate("74 = 3·25−1", xy=(4, 74), xytext=(0.4, 96), fontsize=7.3, color=NAVY, fontweight="bold")
    ax.annotate("37 > 9", xy=(5, 37), xytext=(7.2, 52), fontsize=7.5, color=RED, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=RED, lw=0.6, shrinkA=1, shrinkB=2))
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    # ---- Panel C: Slow start 31 (89 steps, peak 3836) ----
    ax = axes[2]
    o31 = orbit(31, T3)  # 90 values, steps 0..89
    steps31 = np.arange(len(o31))
    ax.plot(steps31, o31, color=DARK_NAVY, lw=1.15, zorder=2, label="n = 31 (89 steps)")
    ax.plot(steps9, o9, color=GOLD, lw=1.2, zorder=3, label="n = 9 (12 steps)")
    peak_i = o31.index(max(o31))
    ax.scatter([peak_i], [max(o31)], s=22, color=RED, zorder=4)
    ax.set_yscale("log")
    ax.set_ylim(0.7, 11000)
    ax.set_xlim(-2, 92)
    ax.set_yticks([1, 31, 500, 3836])
    ax.set_yticklabels(["1", "31", "500", "3836"], fontsize=7.5)
    ax.set_xticks([0, 36, 70, 89])
    ax.set_xticklabels(["0", "36", "70", "89"], fontsize=7.5)
    ax.set_xlabel("Step", fontsize=8.0, labelpad=1.5, color=INK)
    ax.set_title("Long excursion: 31 vs. 9", fontsize=8.5, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)
    ax.annotate("peak 3836", xy=(peak_i, 3836), xytext=(47, 4100), fontsize=7.5, color=RED, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=RED, lw=0.6, shrinkA=1, shrinkB=2))
    ax.legend(loc="lower left", frameon=False, fontsize=7.2, handlelength=1.2, borderpad=0.1, labelspacing=0.15)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.84, bottom=0.23, wspace=0.33)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (6.50x1.55 in @ 300 DPI); len(o2)={len(o2)}, len(o9)={len(o9)}, len(o31)={len(o31)}, peak31={max(o31)}@{peak_i}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

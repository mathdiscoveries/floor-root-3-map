#!/usr/bin/env python3
"""Generate body figure comparing sqrt(2) vs sqrt(3) orbits and the slow orbit of 31."""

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
    ap = argparse.ArgumentParser(description="Build orbits_and_contrast.png")
    ap.add_argument(
        "-o",
        "--out",
        default=str(Path(__file__).resolve().parent / "orbits_and_contrast.png"),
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

    o2 = orbit(11, T2)  # 19 values (18 steps)
    o9 = orbit(9, T3)   # 13 values (12 steps)
    o31 = orbit(31, T3) # 90 values (89 steps)

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.0, 2.95),
        gridspec_kw={"width_ratios": [1.0, 1.25], "wspace": 0.25},
    )
    fig.patch.set_facecolor("white")

    # ---- Panel A: sqrt(2) from 11 vs sqrt(3) from 9 ----
    s2 = np.arange(len(o2[:11]))  # steps 0..10 (11 -> ... -> 10 -> 5)
    s9 = np.arange(len(o9))       # steps 0..12
    ax1.plot(s2, o2[:11], color=GREEN, lw=1.6, marker="o", ms=4.2, label=r"$\lfloor n\sqrt{2}\rfloor$ from 11 (Thm. 4)")
    ax1.plot(s9, o9, color=NAVY, lw=1.6, marker="s", ms=4.0, label=r"$\lfloor n\sqrt{3}\rfloor$ from 9 (12 steps)")
    ax1.axhline(11, color=GREEN, ls=":", lw=0.75, alpha=0.7)
    ax1.axhline(9, color=NAVY, ls="--", lw=0.75, alpha=0.6)
    ax1.set_yscale("log")
    ax1.set_ylim(0.7, 220)
    ax1.set_xlim(-0.5, 12.6)
    ax1.set_yticks([1, 5, 10, 25, 74, 150])
    ax1.set_yticklabels(["1", "5", "10", "25", "74", "150"])
    ax1.set_xticks([0, 2, 4, 6, 8, 10, 12])
    ax1.set_xlabel("Iteration step", color=INK)
    ax1.set_ylabel("Iterate value (log scale)", color=INK)
    ax1.set_title("A. √2 descent (11) vs. √3 climb (9)", fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)

    ax1.annotate("80 = 2³·10\nhalves to 10 < 11", xy=(6, 80), xytext=(6.4, 112),
                 fontsize=7.2, color=GREEN, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.7))
    ax1.annotate("74 = 3·25 − 1", xy=(4, 74), xytext=(0.3, 122),
                 fontsize=7.2, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.7))
    ax1.annotate("37 > 9\n(single halving)", xy=(5, 37), xytext=(0.25, 3.0),
                 fontsize=7.2, color=RED,
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.7, connectionstyle="arc3,rad=0.15"))
    ax1.legend(loc="lower right", frameon=True, facecolor="white", edgecolor="#D0DCE5", fontsize=7.1)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # ---- Panel B: Orbit of 31 (89 steps, peak 3836) ----
    s31 = np.arange(len(o31))
    odd_idx = [i for i, v in enumerate(o31[:-1]) if v % 2 == 1]
    evn_idx = [i for i, v in enumerate(o31[:-1]) if v % 2 == 0]
    ax2.plot(s31, o31, color=DARK_NAVY, lw=1.2, zorder=2)
    ax2.scatter(odd_idx, [o31[i] for i in odd_idx], s=14, color=NAVY, zorder=3, label="Odd step (47)")
    ax2.scatter(evn_idx, [o31[i] for i in evn_idx], s=14, facecolors="white", edgecolors=GOLD, lw=1.0, zorder=3, label="Halving step (42)")
    ax2.axhline(31, color=MUTED, ls="--", lw=0.75, zorder=1)
    peak_i = o31.index(max(o31))
    idx_27 = o31.index(27)
    ax2.scatter([peak_i], [3836], s=30, color=RED, zorder=4)
    ax2.scatter([idx_27], [27], s=26, color=GREEN, zorder=4)
    ax2.set_yscale("log")
    ax2.set_ylim(0.7, 9500)
    ax2.set_xlim(-2, 92)
    ax2.set_yticks([1, 10, 31, 100, 1000, 3836])
    ax2.set_yticklabels(["1", "10", "31", "100", "1,000", "3,836"])
    ax2.set_xticks([0, 15, 36, 55, 70, 89])
    ax2.set_xlabel("Iteration step", color=INK)
    ax2.set_title("B. Orbit of 31 (89 steps, peak 3,836)", fontsize=8.6, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)

    ax2.annotate("peak 3,836\n(step 36)", xy=(peak_i, 3836), xytext=(51, 3300),
                 fontsize=7.5, color=RED, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.7))
    ax2.annotate(f"drops below 31\nat 27 (step {idx_27})", xy=(idx_27, 27), xytext=(39, 3.4),
                 fontsize=7.2, color=GREEN, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=GREEN, lw=0.7))
    ax2.annotate("64 → 32 → ... → 1", xy=(83, 64), xytext=(69, 640),
                 fontsize=7.1, color=MUTED,
                 arrowprops=dict(arrowstyle="->", color=MUTED, lw=0.65))
    ax2.legend(loc="lower left", frameon=True, facecolor="white", edgecolor="#D0DCE5", fontsize=7.1)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.subplots_adjust(left=0.08, right=0.985, top=0.89, bottom=0.16, wspace=0.25)
    out = Path(args.out)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.00x2.95 in @ 300 DPI); idx_27={idx_27}, peak31={max(o31)}@{peak_i}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

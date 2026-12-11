"""Generate two mathematical-linguistics theorem figures in Peter's lagstyle house style.
Illustrates machine-checked theorems from LingMath (Dispersion, Keyness, Agreement, Laws).
Zero label overlaps; exports both PNG (220 dpi) and vector PDF.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, r"C:\Users\mwp5a\claude\papers\figstyle\lagstyle")
from style import head, C1, C2, C3, INK, MUTE, GRID, SQ, BAND, BANDTX, WARM, WARMTX  # noqa: E402

OUT_DIR = Path(r"F:\MovedFromC\claude\ling_verify\figures")
OUT_DIR.mkdir(parents=True, exist_ok=True)


def build_fig5_paradox_and_dp() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.4, 5.2))
    plt.subplots_adjust(left=0.07, right=0.97, top=0.76, bottom=0.17, wspace=0.25)

    # Panel A: Feinstein-Cicchetti prevalence paradox + Gwet AC1 + Bias effect at p_o = 0.90
    po = 0.90
    p = np.linspace(0.02, 0.98, 500)
    pe_sym = p**2 + (1.0 - p)**2
    kappa_sym = (po - pe_sym) / (1.0 - pe_sym)
    ac1_sym = (po - 2.0 * p * (1.0 - p)) / (1.0 - 2.0 * p * (1.0 - p))

    # Biased raters around mean prevalence m=p (delta = 0.08 clipped to feasible [0,1])
    delta = np.minimum(0.08, np.minimum(p, 1.0 - p) * 0.85)
    p1 = p + delta
    p2 = p - delta
    pe_biased = p1 * p2 + (1.0 - p1) * (1.0 - p2)
    kappa_biased = (po - pe_biased) / (1.0 - pe_biased)

    ax1.axhspan(-1.0, 0.0, color=WARM, alpha=0.55, zorder=0)
    ax1.axhline(0.0, color="#999999", lw=1.0, ls="--", zorder=1)
    ax1.plot(p, ac1_sym, color=C2, lw=2.3, label="Gwet AC1 (always >= 2*p_o - 1)", zorder=3)
    ax1.plot(p, kappa_biased, color=SQ, lw=1.8, ls="--", label="Cohen kappa (rater bias delta = 0.08 >= Scott pi)", zorder=3)
    ax1.plot(p, kappa_sym, color=C1, lw=2.4, label="Cohen kappa = Scott pi (unbiased marginals)", zorder=4)

    # Threshold p_crit where 2*p*(1-p) = 1 - p_o => p*(1-p) = 0.05
    p_crit = (1.0 - np.sqrt(1.0 - 2.0 * (1.0 - po))) / 2.0
    ax1.scatter([0.50, p_crit, 1.0 - p_crit], [2 * po - 1, 0.0, 0.0],
                color=[C1, C3, C3], s=55, zorder=5, edgecolors="white", linewidths=1.2)

    ax1.annotate("Unique peak at p = 0.50\n(kappa = 2*p_o - 1 = 0.80)",
                 xy=(0.50, 0.80), xytext=(0.50, 0.44),
                 ha="center", va="top", fontsize=8.4, color=INK,
                 arrowprops=dict(arrowstyle="->", color=INK, lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", lw=0.8))

    ax1.annotate(f"Paradox region (kappa < 0)\nwhen 2p(1-p) < 1 - p_o\n(p < {p_crit:.3f} or p > {1-p_crit:.3f})",
                 xy=(0.04, -0.42), xytext=(0.14, -0.58),
                 ha="left", va="center", fontsize=8.3, color=WARMTX,
                 arrowprops=dict(arrowstyle="->", color=WARMTX, lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#e2b494", lw=0.8))

    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.95, 1.05)
    ax1.set_xlabel("Marginal category prevalence p")
    ax1.set_ylabel("Chance-corrected agreement (at fixed p_o = 0.90)")
    ax1.set_title("A. Prevalence & bias theorems in Agreement.lean", loc="left", fontsize=11.2, fontweight="bold", pad=10)
    ax1.grid(True)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1,
               frameon=True, facecolor="white", edgecolor="#e0e0e0", fontsize=8.2)

    # Panel B: Gries DP Sharp Ceiling (DP <= 1 - min s_i) + Normalized DP_norm
    m = np.linspace(0.01, 0.50, 300)
    ceil_dp = 1.0 - m
    ax2.fill_between(m, ceil_dp, 1.05, color=WARM, alpha=0.55, zorder=0)
    ax2.plot(m, ceil_dp, color=C1, lw=2.5, label="Sharp ceiling DP <= 1 - min s_i (attained)", zorder=4)
    ax2.axhline(1.0, color=C2, lw=2.0, ls="--", label="Normalized DP_norm max = 1.00 across all m", zorder=3)

    # Illustrative comparison between Corpus A (m=0.05, raw DP=0.76 -> norm=0.80) and Corpus B (m=0.30, raw DP=0.66 -> norm=0.943)
    mA, dpA = 0.05, 0.76
    mB, dpB = 0.30, 0.66
    ax2.scatter([mA, mB], [dpA, dpB], s=80, color=[C3, SQ], zorder=5, edgecolors="white", linewidths=1.4)
    ax2.plot([mA, mA], [dpA, 1.0 - mA], color=C3, lw=1.2, ls=":", zorder=2)
    ax2.plot([mB, mB], [dpB, 1.0 - mB], color=SQ, lw=1.2, ls=":", zorder=2)

    ax2.annotate("Impossible region\n(DP > 1 - min s_i)",
                 xy=(0.36, 0.84), ha="center", va="center", fontsize=8.8, fontweight="bold", color=WARMTX)
    ax2.annotate("Word in skewed corpus\nm = 0.05, DP = 0.76\n(DP_norm = 0.80)",
                 xy=(mA, dpA), xytext=(0.14, 0.54),
                 ha="left", va="center", fontsize=8.2, color=C3,
                 arrowprops=dict(arrowstyle="->", color=C3, lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#cccccc", lw=0.8))
    ax2.annotate("Word in 3-part corpus\nm = 0.30, DP = 0.66\n(DP_norm = 0.94: reversed rank)",
                 xy=(mB, dpB), xytext=(0.24, 0.25),
                 ha="left", va="center", fontsize=8.2, color=SQ,
                 arrowprops=dict(arrowstyle="->", color=SQ, lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#cccccc", lw=0.8))

    ax2.set_xlim(0.0, 0.52)
    ax2.set_ylim(0.0, 1.08)
    ax2.set_xlabel("Smallest corpus-part share m = min s_i")
    ax2.set_ylabel("Dispersion value")
    ax2.set_title("B. Sharp dispersion ceiling & rank-reversal zone in Dispersion.lean", loc="left", fontsize=11.2, fontweight="bold", pad=10)
    ax2.grid(True)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1,
               frameon=True, facecolor="white", edgecolor="#e0e0e0", fontsize=8.2)

    head(fig,
         "Exact parameter bounds explain agreement paradoxes and dispersion rank reversals",
         "Analytic curves proved cleanly in LingMath.Agreement and LingMath.Dispersion (zero sorry)",
         "Left fixed at observed agreement p_o = 0.90; right marks the sharp Gries DP ceiling 1 - m",
         ys=(0.945, 0.892, 0.850))

    for ext in ("png", "pdf"):
        p_out = OUT_DIR / f"fig5_paradox_dispersion_laws.{ext}"
        fig.savefig(str(p_out))
    plt.close(fig)


def build_fig6_scaling_laws() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.4, 5.1))
    plt.subplots_adjust(left=0.07, right=0.97, top=0.76, bottom=0.17, wspace=0.25)

    # Panel A: Heaps' law subadditivity & implied TTR decay
    N = np.linspace(100, 10000, 300)
    K, beta = 10.0, 0.60
    V = K * (N ** beta)
    N_split = N / 2.0
    V_sum_two = 2.0 * K * (N_split ** beta)  # V(N/2) + V(N/2) = 2^(1-beta) * V(N)

    ax1.plot(N, V_sum_two, color=WARMTX, lw=2.1, ls="--", label="Sum of two half-corpora: 2 * V(N/2)")
    ax1.plot(N, V, color=C1, lw=2.5, label="Merged corpus: V(N) = K * N^0.60")
    ax1.fill_between(N, V, V_sum_two, color=BAND, alpha=0.6, zorder=0)

    n_mark = 7000
    v_mark = K * (n_mark ** beta)
    v_sum_mark = 2.0 * K * ((n_mark / 2.0) ** beta)
    v_mid = (v_mark + v_sum_mark) / 2.0
    ax1.annotate("", xy=(n_mark, v_mark), xytext=(n_mark, v_sum_mark),
                 arrowprops=dict(arrowstyle="<->", color=BANDTX, lw=1.4))
    ax1.annotate("Strict subadditivity\nV(N1+N2) < V(N1)+V(N2)\n(2^(1-beta) - 1 = 32.0% overlap)",
                 xy=(n_mark, v_mid), xytext=(6400, 680),
                 ha="center", va="center", fontsize=8.2, color=BANDTX,
                 arrowprops=dict(arrowstyle="->", color=BANDTX, lw=1.0),
                 bbox=dict(boxstyle="round,pad=0.28", fc="white", ec="#a8d5a2", lw=0.8))

    ax1.set_xlim(0, 10300)
    ax1.set_ylim(0, 3500)
    ax1.set_xlabel("Corpus token count N")
    ax1.set_ylabel("Predicted vocabulary types V")
    ax1.set_title("A. Heaps' subadditivity & TTR decay in Laws.lean", loc="left", fontsize=11.2, fontweight="bold", pad=10)
    ax1.grid(True)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1,
               frameon=True, facecolor="white", edgecolor="#e0e0e0", fontsize=8.2)

    # Panel B: Association scaling with corpus multiplier c (1x to 10x)
    c = np.linspace(1.0, 10.0, 200)
    ax2.plot(c, c, color=C1, lw=2.5, label="Dunning G^2(c * counts) = c * G^2 (linear scaling)")
    ax2.plot(c, np.ones_like(c), color=C2, lw=2.5, label="Rychly logDice & Hardie Log Ratio (exact invariance = 1.0x)")
    ax2.plot(c, np.log2(8 * np.ones_like(c)) * 0 + 1.0, alpha=0)  # no-op spacer

    ax2.annotate("At 10x larger corpus with\nidentical token proportions:\nG^2 grows 10.0x",
                 xy=(10.0, 10.0), xytext=(5.2, 8.1),
                 ha="center", va="center", fontsize=8.4, color=C1,
                 arrowprops=dict(arrowstyle="->", color=C1, lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", lw=0.8))
    ax2.annotate("Effect-size metrics stay\nidentical across corpus scales\n(proven for every c > 0)",
                 xy=(7.0, 1.0), xytext=(5.5, 3.0),
                 ha="center", va="center", fontsize=8.4, color=BANDTX,
                 arrowprops=dict(arrowstyle="->", color=C2, lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#a8d5a2", lw=0.8))

    ax2.set_xlim(0.8, 10.4)
    ax2.set_ylim(0.0, 10.8)
    ax2.set_xlabel("Proportional corpus-size multiplier c")
    ax2.set_ylabel("Statistic ratio relative to base corpus (c = 1)")
    ax2.set_title("B. Corpus-size scaling laws in Keyness.lean", loc="left", fontsize=11.2, fontweight="bold", pad=10)
    ax2.grid(True)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.50, -0.17), ncol=1,
               frameon=True, facecolor="white", edgecolor="#e0e0e0", fontsize=8.2)

    head(fig,
         "Scaling laws distinguish vocabulary growth and sample-size effect vs. scale invariance",
         "Machine-checked asymptotic and proportional scaling identities in LingMath.Laws and LingMath.Keyness",
         "Left: K = 10, beta = 0.60; right: proportional count multiplier c > 0 holding rates constant",
         ys=(0.945, 0.892, 0.850))

    for ext in ("png", "pdf"):
        p_out = OUT_DIR / f"fig6_heaps_keyness_scaling.{ext}"
        fig.savefig(str(p_out))
    plt.close(fig)


if __name__ == "__main__":
    build_fig5_paradox_and_dp()
    build_fig6_scaling_laws()
    print("Generated fig5 and fig6 cleanly.", flush=True)

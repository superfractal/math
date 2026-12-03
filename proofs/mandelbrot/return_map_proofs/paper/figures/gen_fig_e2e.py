#!/usr/bin/env python3
"""Generate Figure 3 (End-to-End Runtime Comparison, Log Scale) from paper/data CSVs."""
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "legend.frameon": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.18,
    "grid.linestyle": "--",
})

OUT_DIR = Path(__file__).resolve().parent

labels = [
    "15-mini\n(W1, FP64)",
    "16-mini\n(W1, FP64)",
    "38-AT\n(W1, FP64)",
    "30-iter\n(W3, FP32)",
    "37-p6e10†\n(W3, FP32)",
    "05-deep\n(W4, FP32)",
    "34-ssss\n(W4, FP32)",
]
# Updated after direct E2E measurement with adaptive 106-bit EFT AT (ms, median of R=3..5 warmed trials)
base_ms = [252.0, 419.0, 1688.0, 322.0, 6938516.0, 296.0, 146.0]
noat_ms = [259.0, 417.0, 1524.0, 200.0, 1591.0, 261.0, 152.0]
full_ms = [188.0, 364.0, 833.0, 218.0, 1538.0, 261.0, 152.0]

x = np.arange(len(labels))
w = 0.26
fig, ax = plt.subplots(figsize=(6.8, 2.7))
ax.bar(x - w, base_ms, w, label="Baseline (Seq. GMP, O(U) MPA, AT OFF)", color="#9FB3BE", edgecolor="#264653", lw=0.7)
ax.bar(x, noat_ms, w, label="RFF_Ultra (RM + O(log U), AT OFF)", color="#2A9D8F", edgecolor="#1D6F65", lw=0.7)
bars = ax.bar(x + w, full_ms, w, label="RFF_Ultra Full (RM + O(log U) + AT ON)", color="#E76F51", edgecolor="#A8432A", lw=0.7)

ax.set_yscale("log")
ax.set_ylim(40, 2.2e7)
ax.set_xticks(x)
ax.set_xticklabels(labels, fontsize=8)
ax.set_ylabel("End-to-End Time (ms, log)")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, 1.18), ncol=3, fontsize=7.8)

for i, (b, bm, fm) in enumerate(zip(bars, base_ms, full_ms)):
    sp = bm / fm
    txt = f"~{sp:,.0f}×†" if i == 4 else f"{sp:.2f}×"
    ax.text(b.get_x() + b.get_width() / 2, fm * 1.18, txt, ha="center", va="bottom",
            fontsize=7.2, fontweight="bold" if sp >= 1.1 else "normal",
            color="#C84B31" if sp >= 1.1 else "#264653")

fig.savefig(OUT_DIR / "fig_e2e.pdf")
fig.savefig(OUT_DIR / "fig_e2e.png", dpi=300)
print("Saved fig_e2e.pdf and fig_e2e.png")

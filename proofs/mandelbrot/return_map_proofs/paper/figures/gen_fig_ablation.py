#!/usr/bin/env python3
"""Generate Figure 4 (4-Panel Component-Wise Ablation Study E1-E4) from paper/data CSVs."""
import csv
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 9,
    "axes.titlesize": 9.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.5,
    "legend.fontsize": 7.5,
    "legend.frameon": True,
    "legend.facecolor": "white",
    "legend.framealpha": 0.85,
    "legend.edgecolor": "none",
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
DATA = OUT_DIR.parent / "data"

def load(name):
    with (DATA / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))

fig, axs = plt.subplots(2, 2, figsize=(6.9, 4.8))
plt.subplots_adjust(wspace=0.28, hspace=0.45)

# (a) E1 Ref Ablation
ax = axs[0, 0]
e1 = {r["loc"]: r for r in load("e1_ref_ablation.csv")}
order = ["28-iter-p15248-1e57.rfl", "29-iter-p121984-1e66.rfl", "05-deep-1.2e148.rfl",
         "30-iter-p951094-1e68.rfl", "38-AT.rfl", "37-period_6e10.rfl"]
lbls = ["28-it", "29-it", "05-dp", "30-it", "38-AT", "37-p6e10†"]
gmp = [6937000.0 if k == "37-period_6e10.rfl" else float(e1[k]["gmp_ms_med"]) for k in order]
rm1 = [float(e1[k]["rm1_ms_med"]) for k in order]
u16 = [float(e1[k]["ultra16_ms_med"]) for k in order]
x = np.arange(len(order))
w = 0.26
ax.bar(x - w, gmp, w, label="Seq. GMP", color="#9FB3BE", edgecolor="#264653", lw=0.6)
ax.bar(x, rm1, w, label="+RM (1T)", color="#E9C46A", edgecolor="#9B771E", lw=0.6)
ax.bar(x + w, u16, w, label="+Par. Jet (16T)", color="#E76F51", edgecolor="#A8432A", lw=0.6)
ax.set_yscale("log"); ax.set_ylim(1, 2e7)
ax.set_xticks(x); ax.set_xticklabels(lbls, fontsize=7.5, rotation=12, ha="right")
ax.set_ylabel("Time (ms, log)")
ax.set_title("(a) E1: Reference Build Ablation")
ax.legend(loc="upper left")

# (b) E2 Compressed MPA Build
ax = axs[0, 1]
e2 = load("e2_mpa_build.csv")
e2_sel = [r for r in e2 if int(r["pulled_mpa_units"]) > 0]
e2_sel.sort(key=lambda r: (int(r["pulled_mpa_units"]), float(r["lin1_ms_med"])))
lbls_b = [f"{r['loc'].split('-')[0]}\n{r['compress']}\n(U={int(r['pulled_mpa_units']):,})" for r in e2_sel]
x = np.arange(len(e2_sel))
ax.bar(x - w, [float(r["lin1_ms_med"]) for r in e2_sel], w, label="O(U) Linear (1T)", color="#9FB3BE", edgecolor="#264653", lw=0.6)
ax.bar(x, [float(r["log1_ms_med"]) for r in e2_sel], w, label="O(log U) Exact (1T)", color="#2A9D8F", edgecolor="#1D6F65", lw=0.6)
ax.bar(x + w, [float(r["log16_ms_med"]) for r in e2_sel], w, label="O(log U) + Par (16T)", color="#E76F51", edgecolor="#A8432A", lw=0.6)
ax.set_yscale("log"); ax.set_ylim(0.8, 3e4)
ax.set_xticks(x); ax.set_xticklabels(lbls_b, fontsize=7)
ax.set_ylabel("Time (ms, log)")
ax.set_title("(b) E2: Compressed MPA Build")
ax.legend(loc="upper left")

# (c) E3 Minibrot Locator
ax = axs[1, 0]
e3 = {r["loc"]: r for r in load("e3_locator.csv")}
ord3 = ["28-iter-p15248-1e57.rfl", "29-iter-p121984-1e66.rfl", "30-iter-p951094-1e68.rfl",
        "05-deep-1.2e148.rfl", "16-mini-p41722-1e3000.rfl"]
lbl3 = ["28-it", "29-it", "30-it", "05-dp", "16-mini\n(no RM)"]
x = np.arange(len(ord3))
w2 = 0.34
ax.bar(x - w2/2, [float(e3[k]["raw_ms_med"]) for k in ord3], w2, label="Raw STMS/GMP", color="#9FB3BE", edgecolor="#264653", lw=0.6)
ax.bar(x + w2/2, [float(e3[k]["rm_ms_med"]) for k in ord3], w2, label="RM Locator", color="#E76F51", edgecolor="#A8432A", lw=0.6)
ax.set_yscale("log"); ax.set_ylim(0.5, 250)
ax.set_xticks(x); ax.set_xticklabels(lbl3, fontsize=7.5)
ax.set_ylabel("Locate Time (ms, log)")
ax.set_title("(c) E3: Minibrot Locator")
ax.legend(loc="upper left")

# (d) E4 MPA-Coupled Adaptive 106-bit AT
ax = axs[1, 1]
lbl4 = ["15-m\nGPU 1kp", "16-m\nGPU 1kp", "38-AT\nGPU 100p", "38-AT\nCPU 1kp", "05-dp\nW4 100p", "34-ss\nW4 100p"]
off4 = [295, 297, 1442, 23108, 317, 238]
on4 = [198, 207, 755, 12724, 318, 238]
x = np.arange(len(lbl4))
ax.bar(x - w2/2, off4, w2, label="AT OFF", color="#9FB3BE", edgecolor="#264653", lw=0.6)
ax.bar(x + w2/2, on4, w2, label="AT ON", color="#E76F51", edgecolor="#A8432A", lw=0.6)
ax.set_yscale("log"); ax.set_ylim(50, 5e4)
ax.set_xticks(x); ax.set_xticklabels(lbl4, fontsize=7)
ax.set_ylabel("Pixel Time (ms, log)")
ax.set_title("(d) E4: MPA-Coupled AT (W1 & W4)")
ax.legend(loc="upper right")

fig.savefig(OUT_DIR / "fig_ablation.pdf")
fig.savefig(OUT_DIR / "fig_ablation.png", dpi=300)
print("Saved fig_ablation.pdf and fig_ablation.png")

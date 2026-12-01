#!/usr/bin/env python3
"""Generate Figure 5 (SRPC Lookup U-Scaling and Parallel Jet Thread Scaling) from paper/data CSVs."""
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

fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(3.4, 4.6))
plt.subplots_adjust(hspace=0.45)

s = load("e2_srpc_scaling.csv")
U = [int(r["U"]) for r in s]
lin = [float(r["linear_ns_median"]) for r in s]
log = [float(r["log_ns_median"]) for r in s]
ax1.loglog(U, lin, "s-", color="#264653", ms=4, lw=1.5, label="O(U) Linear (slope 0.98)")
ax1.loglog(U, log, "o-", color="#E76F51", ms=4.5, lw=1.6, label="O(log U) Binary (slope 0.25)")
ax1.set_xlabel("SRPC Compression Units U (log)")
ax1.set_ylabel("ns / lookup (log)")
ax1.set_title("(a) SRPC Lookup Latency vs. U")
ax1.legend(loc="upper left")

ts = load("e1_thread_scaling.csv")
th = np.array([int(r["threads"]) for r in ts], dtype=float)
sp = np.array([float(r["speedup_vs_1t"]) for r in ts], dtype=float)
amdahl = 1.0 / ((1.0 - 0.78) + 0.78 / th)
ax2.plot(th, sp, "o-", color="#E76F51", ms=5, lw=1.6, label="Measured Parallel Jet")
ax2.plot(th, amdahl, "--", color="#2A9D8F", lw=1.3, label="Amdahl Fit (f_par = 0.78)")
ax2.set_xticks([1, 2, 4, 8, 16])
ax2.set_ylim(0, 4.0)
ax2.set_xlabel("CPU Threads (Ryzen 7 9700X, 8C/16T)")
ax2.set_ylabel("Speedup vs. 1T")
ax2.set_title("(b) Parallel Jet Scaling (37-period_6e10)")
ax2.legend(loc="upper left")

fig.savefig(OUT_DIR / "fig_scalability.pdf")
fig.savefig(OUT_DIR / "fig_scalability.png", dpi=300)
print("Saved fig_scalability.pdf and fig_scalability.png")

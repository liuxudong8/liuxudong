# -*- coding: utf-8 -*-
"""M6d-38 图：泛函 vs N。左：rho/同N随机（越小越好）；右：V/Vball（越大越好）。"""
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

matplotlib.rcParams["axes.unicode_minus"] = False
OUT = r"H:\lean\work\bh_entropy_benchmark\output"
d = np.load(os.path.join(OUT, "M6d-38_polytopes.npz"))
names = [str(s).replace("3D ", "").replace("4D ", "") for s in d["names"]]
N, dim = d["N"], d["d"]
rho_r, vf, ts = d["rho_rel"], d["volfrac"], d["tstar"]
short = {"tetra(A4)": "tetra", "cube(Oh)": "cube", "octa(Oh)": "octa",
         "icosa(Ih)": "icosa", "dodeca(Ih)": "dodeca", "5cell(A4)": "5-cell",
         "8cell(B4)": "8-cell", "16cell(B4)": "16-cell", "24cell(F4)": "24-cell",
         "600cell(H4)": "600-cell"}

fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.4))
for a, y, ttl, col in ((ax[0], rho_r, r"$\rho/\rho_{\rm random}$  (lower = better)", "C3"),
                       (ax[1], vf, r"$V/V_{\rm ball}$  (higher = closer to ball)", "C0")):
    for i in range(len(N)):
        mk = "o" if dim[i] == 3 else "s"
        a.plot(N[i], y[i], mk, color="C1" if dim[i] == 3 else "C0", ms=7)
        a.annotate(short[names[i]], (N[i], y[i]), fontsize=7.5,
                   xytext=(5, 4), textcoords="offset points")
    a.set_xscale("log")
    a.set_xlabel("N (log)")
    a.set_title(ttl, fontsize=9)
    a.grid(alpha=0.3)
ax[0].axhline(1.0, color="k", ls="--", lw=0.8)
ax[0].annotate("random baseline = 1.0", (4.0, 1.012), fontsize=7)
ax[0].annotate("3D (circles) / 4D (squares)", (4.2, 0.95), fontsize=7)
ax[1].annotate("5-cell = 0.0295 (lowest by 4.6x)", (7.5, 0.045), fontsize=8, color="C0")
fig.suptitle("M6d-38  regular polytopes: no functional selects the 4-simplex", fontsize=10)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "M6d-38_polytopes.png"), dpi=150)
print("saved", os.path.join(OUT, "M6d-38_polytopes.png"))
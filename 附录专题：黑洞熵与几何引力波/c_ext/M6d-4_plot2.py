# -*- coding: utf-8 -*-
"""M6d-4 配图 2：1/j 收敛性 + 相位偏移的窗口稳定性。"""
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
THETA, OM = 1.2296, 10 * np.arccos(-0.25)
PHI_OM = OM % (2 * np.pi)


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
    return j, A * j ** 6


def fit(y, j, freqs, order):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        for f in freqs:
            cols.append(w * np.exp(1j * f * j))
    M = np.stack(cols, 1)
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    return np.sqrt(np.mean(abs(r) ** 2) / np.mean(abs(y) ** 2))


j, y = load()
fig, ax = plt.subplots(1, 2, figsize=(10.4, 3.8))

a = ax[0]
orders = [0, 1, 2, 3]
free, fixed = [], []
for o in orders:
    best = min(fit(y, j, [p, p + THETA], o)
               for p in np.linspace(0, 2 * np.pi, 700, endpoint=False))
    free.append(best)
    fixed.append(fit(y, j, [PHI_OM, PHI_OM + THETA], o))
a.semilogy(orders, free, "o-", color="C0", label=r"$\phi$ free")
a.semilogy(orders, fixed, "s--", color="C3", label=r"$\phi=\omega\ \mathrm{mod}\ 2\pi$")
a.set_xticks(orders)
a.set_xlabel("Laplace order  (terms $j^{-k}$)")
a.set_ylabel("relative residual")
a.set_title("A  $1/j$ absorbs the 21%, not the 0.044")
a.legend(fontsize=8); a.grid(alpha=0.3, which="both")

a = ax[1]
j0s = [1, 3, 5, 7, 9, 11]
phis = []
for j0 in j0s:
    sel = j >= j0
    yy, jj = y[sel], j[sel]
    b = min(((fit(yy, jj, [p, p + THETA], 1)), p)
            for p in np.linspace(0, 2 * np.pi, 900, endpoint=False))
    phis.append(b[1])
a.plot(j0s, phis, "o-", color="C0", label=r"$\phi^*$")
a.axhline(PHI_OM, color="C3", ls="--", label=r"$\omega\ \mathrm{mod}\ 2\pi$")
a.set_xlabel("window start $j_0$")
a.set_ylabel(r"best global phase $\phi^*$")
a.set_ylim(PHI_OM - 0.02, max(phis) + 0.02)
a.set_title(r"B  offset 0.045 is window-stable")
a.legend(fontsize=8); a.grid(alpha=0.3)

fig.tight_layout()
p = os.path.join(OUT, "nextorder_check.png")
fig.savefig(p, dpi=160)
print("saved", p)
print("free:", [f"{v:.2%}" for v in free])
print("fixed:", [f"{v:.2%}" for v in fixed])
print("phi*:", [f"{v:.4f}" for v in phis])

# -*- coding: utf-8 -*-
"""M6d-4 配图：判级账目 + 预算排除 + 两模块干涉。"""
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
plt.rcParams.update({"font.size": 9})

inv = np.load(os.path.join(OUT, "saddle_inventory.npz"))
S, det = inv["S"], inv["det"]
d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
j = np.asarray(d["js"], float)
A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
y = A * j ** 6

det0 = 11.493
pref = np.sqrt(det0 / np.abs(det))
lev = S.real
d20 = pref * np.exp(20 * lev)
d10 = pref * np.exp(10 * lev)

fig, ax = plt.subplots(2, 2, figsize=(10.2, 7.2))

# A: 预算排除
a = ax[0, 0]
a.semilogy(lev, np.maximum(d20, 1e-40), "o", ms=6, color="C3")
a.axhline(0.4, color="k", ls="--", lw=1.2)
a.text(-6.4, 4.0, "required repair  $\\Delta r\\approx0.4$", fontsize=8)
a.axhline(1, color="gray", lw=0.6)
a.set_xlabel("level  L = Re S")
a.set_ylabel(r"max $|\Delta r|$ at j=20")
a.set_title("A  Budget: secondary saddles cannot repair r")
a.grid(alpha=0.3)
a.set_ylim(1e-40, 1e4)

# B: level–frequency 账目
a = ax[0, 1]
for L, I, p in zip(lev, S.imag / (2 * np.pi) % 1, pref):
    a.scatter(I, L, s=25 * min(p, 3) ** 2, color="C0", alpha=0.75,
              edgecolor="k", linewidth=0.4)
f_om = (10 * np.arccos(-0.25)) % (2 * np.pi) / (2 * np.pi)
a.axvline(f_om, color="C2", ls=":", lw=1.2)
a.text(f_om + 0.01, -6.2, r"$f=\omega/2\pi$", color="C2", fontsize=8)
a.set_xlabel(r"$f=\mathrm{Im}\,S/2\pi \ (\mathrm{mod}\ 1)$")
a.set_ylabel(r"level  $\mathrm{Re}\,S$")
a.set_title("B  Saddle ledger (size $\\propto$ prefactor)")
a.grid(alpha=0.3)

# C: 两模块 vs 单余弦
a = ax[1, 0]
K, om, ph = 9.35211e-4, 10 * np.arccos(-0.25), 0.324306
den = K * np.cos(om * j + ph)
M = np.exp(1j * np.outer(j, [5.711415, 5.711415 + 1.2296]))
c, *_ = np.linalg.lstsq(M, y, rcond=None)
mod = M @ c
jj = j[j >= 8]
a.plot(jj, (y.real / den)[j >= 8], "o-", ms=4, color="C3", label="measured r(j)")
a.plot(jj, (mod.real / den)[j >= 8], "s--", ms=4, color="C0",
       label="two equal modules")
a.axhline(1.0, color="gray", lw=0.8, ls=":")
a.set_xlabel("j"); a.set_ylabel(r"$r=\mathrm{Re}(A j^6)/[K\cos(\omega j+\phi)]$")
a.set_title("C  The 'drift' is interference, not a signature")
a.legend(fontsize=7.5); a.grid(alpha=0.3)

# D: |A|j^6
a = ax[1, 1]
a.plot(j, np.abs(y), "o", ms=4, color="C3", label="data $|A|j^6$")
a.plot(j, np.abs(mod), "s--", ms=3.5, color="C0", label="|two modules|")
a.set_xlabel("j"); a.set_ylabel(r"$|A(j)|\,j^6$")
a.set_title("D  Bounded $\\Rightarrow$ strictly level 0")
a.legend(fontsize=7.5); a.grid(alpha=0.3)

fig.tight_layout()
fig.savefig(os.path.join(OUT, "saddle_budget.png"), dpi=160)
print("saved", os.path.join(OUT, "saddle_budget.png"))
print("|c1|/|c2| =", abs(c[0]) / abs(c[1]))

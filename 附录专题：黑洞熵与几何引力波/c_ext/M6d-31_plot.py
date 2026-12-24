# -*- coding: utf-8 -*-
"""M6d-31: 图 —— 上：|R(j)| 与符号 + 拟合；下：零点漂移 z_n-5n"""
import json, sys, numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
F = r"output\pentagon_Y_1_40.jsonl"
NT = 5
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1]); theta = float(np.median(d[d > 0]))
R = (A*np.exp(-1j*theta*js)).real
m = js >= 6
j = js[m]; r = R[m]; w = 1/np.abs(r)
def chi(P, ph):
    s = np.sin(np.pi*(j-ph)/P)
    X = np.vstack([j**(-k)*s for k in range(NT)]).T
    c, *_ = np.linalg.lstsq(X*w[:, None], r*w, rcond=None)
    return float((((r-X@c)*w)**2).sum()), c
best = None
for P in np.arange(5.02, 5.20, 5e-4):
    for ph in np.arange(3.00, 3.30, 2e-3):
        c, _ = chi(P, ph)
        if best is None or c < best[0]: best = (c, P, ph)
P0, ph0 = best[1], best[2]
dP, dph = 1e-4, 1e-3
for _ in range(5):
    best = None
    for P in np.arange(P0-5*dP, P0+5*dP, dP):
        for ph in np.arange(ph0-5*dph, ph0+5*dph, dph):
            c, _ = chi(P, ph)
            if best is None or c < best[0]: best = (c, P, ph)
    P0, ph0 = best[1], best[2]
    dP /= 5; dph /= 5
cc = chi(P0, ph0)[1]
jj = np.linspace(4, js[-1], 4000)
s = np.sin(np.pi*(jj-ph0)/P0)
e = np.vstack([jj**(-k)*s for k in range(NT)]).T@cc

fig, ax = plt.subplots(2, 1, figsize=(9.6, 8.0),
                       gridspec_kw=dict(height_ratios=[1.35, 1]))
ax[0].semilogy(js[R > 0], np.abs(R[R > 0]), "o", ms=6, mfc="none", color="C0", label="R>0")
ax[0].semilogy(js[R < 0], np.abs(R[R < 0]), "x", ms=6, color="C3", label="R<0")
ax[0].semilogy(jj, np.abs(e), "-", lw=1.0, color="k", alpha=0.55,
               label="fit  P=%.4f  phi=%.3f" % (P0, ph0))
for f in [3, 8, 13, 18, 23, 28, 33]:
    ax[0].axvline(f+0.5, color="0.7", ls=":", lw=0.8)
ax[0].set_xlabel("j"); ax[0].set_ylabel(r"$|R(j)|$")
ax[0].set_title(r"$A(j)=R(j)e^{i\theta j}$,  $\theta=%.6f$ (exact, scatter $10^{-14}$)" % theta)
ax[0].legend(fontsize=8, loc="lower left", ncol=3); ax[0].grid(alpha=0.25, which="both")

n = np.arange(8)
zn = ph0 + n*P0
ax[1].plot(n, zn - 5.0*n, "o-", color="C2", ms=5, label=r"$z_n-5n$ (fit)")
ax[1].axhline(ph0, color="C2", ls="-", lw=0.8, alpha=0.6)
ax[1].axhline(np.mod(3.0795, 5.0), color="C1", ls="--", lw=1.0,
              label=r"$(\pi+\Phi_g-\Phi_0)/\mathrm{Im}S=%.4f$" % 3.0795)
ax[1].axhline(np.mod(3.0795+5.110025*0, 5), color="C4", ls=":", lw=1.0)
ax[1].plot(n, 3.0795 + n*5.110025 - 5.0*n, ":", color="C4", lw=1.0,
           label=r"nodes of $2\pi/\mathrm{Im}S=5.110025$")
ax[1].set_xlabel("node index n"); ax[1].set_ylabel(r"$z_n-5n$")
ax[1].set_title("node positions: fit $P=%.5f$ vs $2\\pi/\\mathrm{Im}S=5.110025$" % P0)
ax[1].legend(fontsize=8); ax[1].grid(alpha=0.25)
plt.tight_layout()
plt.savefig(r"output\pentagon_R_1_40.png", dpi=150)
print("saved  output\\pentagon_R_1_40.png   P=%.5f phi=%.5f" % (P0, ph0))
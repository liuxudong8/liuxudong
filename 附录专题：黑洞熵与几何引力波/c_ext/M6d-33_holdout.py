# -*- coding: utf-8 -*-
"""M6d-33 留出检验：只在 j<=JC 上定 S，外推到 JC+1..40"""
import json
import numpy as np
from scipy.optimize import least_squares

d = [json.loads(s) for s in open(r"output\pentagon_Y_1_40.jsonl")]
d.sort(key=lambda r: r["j"])
J = np.array([r["j"] for r in d], float)
LA = np.log(np.array([r["absA"] for r in d]))
A = np.array([r["absA"] for r in d])
a = np.arccos(0.25); OM = (10*a - 6*np.pi) % (2*np.pi); IMS = 2*OM

def shape(Phi, rho):
    return 0.5*np.log(np.maximum((1+rho)**2 - 4*rho*np.sin(Phi/2)**2, 1e-300))

def m(p, jj):
    Phi = p[0]*jj + p[1] + p[3]/jj + p[4]/jj**2 + p[5]/jj**3
    E = p[6] + p[7]/jj + p[8]/jj**2 + p[9]/jj**3
    return -6*np.log(jj) + E + shape(Phi, p[2])

def seed(S, jj, tg, ph0):
    off = shape(S*jj + ph0, 1.0)
    X = np.vstack([1/jj**k for k in range(4)]).T
    u, *_ = np.linalg.lstsq(X, tg + 6*np.log(jj) - off, rcond=None)
    return np.array([S, ph0, 1.0, 0.0, 0.0, 0.0] + list(u))

print(" JC   n_tr  S_train          (S-ImS)/ImS   rms_tr     n_te  幅度|model/A-1| 中位 / 最大")
for JC in (20, 24, 28):
    mtr = J <= JC; mte = J > JC
    jj, tg = J[mtr], LA[mtr]
    best = None
    for S0 in (IMS, 2*np.pi/5):
        for ph0 in np.arange(0, 2*np.pi, np.pi/4):
            try:
                r = least_squares(lambda p: m(p, jj) - tg, seed(S0, jj, tg, ph0),
                                  method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
            except Exception:
                continue
            if best is None or r.cost < best.cost:
                best = r
    rtr = float(np.sqrt(np.mean((m(best.x, jj) - tg)**2)))
    rel = np.abs(np.exp(m(best.x, J[mte]) - LA[mte]) - 1)
    print(" %3d  %4d  %.12f  %+.2e  %.2e   %3d  %8.4f%% / %8.4f%%"
          % (JC, mtr.sum(), best.x[0], (best.x[0]-IMS)/IMS, rtr, mte.sum(),
             100*np.median(rel), 100*rel.max()))
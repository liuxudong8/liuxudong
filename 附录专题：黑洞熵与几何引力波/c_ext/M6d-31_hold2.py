# -*- coding: utf-8 -*-
"""M6d-31: 符号敏感拟合的留出检验（训练 j<=JC 预测 j>JC，看幅度与符号）"""
import json, sys, numpy as np
F = sys.argv[1] if len(sys.argv) > 1 else r"output\pentagon_Y_1_40.jsonl"
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1]); theta = float(np.median(d[d > 0]))
R = (A*np.exp(-1j*theta*js)).real

def fit(jm, jM, nt):
    m = (js >= jm) & (js <= jM)
    j = js[m]; r = R[m]; w = 1/np.abs(r)
    def chi(P, ph):
        s = np.sin(np.pi*(j-ph)/P)
        X = np.vstack([j**(-k)*s for k in range(nt)]).T
        c, *_ = np.linalg.lstsq(X*w[:, None], r*w, rcond=None)
        return float((((r - X@c)*w)**2).sum()), c
    best = None
    for P in np.arange(5.02, 5.20, 5e-4):
        for ph in np.arange(3.0, 3.30, 2e-3):
            c, _ = chi(P, ph)
            if best is None or c < best[0]: best = (c, P, ph)
    c0, P0, ph0 = best
    dP, dph = 1e-4, 1e-3
    for _ in range(5):
        best = None
        for P in np.arange(P0-5*dP, P0+5*dP, dP):
            for ph in np.arange(ph0-5*dph, ph0+5*dph, dph):
                c, _ = chi(P, ph)
                if best is None or c < best[0]: best = (c, P, ph)
        c0, P0, ph0 = best
        dP /= 5; dph /= 5
    ch, cc = chi(P0, ph0); return P0, ph0, ch, len(j), cc

print("JC  nt  训练  rms    P        phi    | 外推：符号一致率  幅度中位误差  最大")
for JC in (22, 25, 28, 30):
    for nt in (4, 5):
        P, ph, chv, n, coef = fit(6, JC, nt)
        m = js > JC
        jj = js[m]
        s = np.sin(np.pi*(jj-ph)/P)
        e = np.vstack([jj**(-k)*s for k in range(nt)]).T@coef
        ok = np.mean(np.sign(e) == np.sign(R[m]))
        er = np.abs(e/R[m]-1)
        print("%2d  %d  %2d  %.4f  %.5f  %.4f  |   %3.0f%%      %.1f%%      %.1f%%"
              % (JC, nt, n, np.sqrt(chv/n), P, ph, 100*ok, 100*np.median(er), 100*er.max()))
    print()
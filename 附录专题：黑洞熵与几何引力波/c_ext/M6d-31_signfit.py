# -*- coding: utf-8 -*-
"""M6d-31: 带符号 + 相对权重，扫 jmin / nt（这是唯一能看住符号的拟合）"""
import json, sys, numpy as np
F = sys.argv[1] if len(sys.argv) > 1 else r"output\pentagon_Y_1_40.jsonl"
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1]); theta = float(np.median(d[d > 0]))
R = (A*np.exp(-1j*theta*js)).real

def run(jm, jM, nt):
    m = (js >= jm) & (js <= jM)
    j = js[m]; r = R[m]; w = 1/np.abs(r)
    def chi(P, ph):
        s = np.sin(np.pi*(j-ph)/P)
        X = np.vstack([j**(-k)*s for k in range(nt)]).T * w[:, None]
        c, *_ = np.linalg.lstsq(X, r*w, rcond=None)
        res = (r - np.vstack([j**(-k)*np.sin(np.pi*(j-ph)/P) for k in range(nt)]).T@c)*w
        return float(res@res), c
    best = None
    for P in np.arange(5.02, 5.20, 5e-4):
        for ph in np.arange(3.0, 3.75, 2e-3):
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
    return P0, ph0, np.sqrt(c0/len(j)), len(j), chi(P0, ph0)[1]

print(" jmin nt   n      P        phi    rms(rel)  2pi/P    vs ImS   符号")
for jm in (3, 6, 8, 10, 12):
    for nt in (3, 4, 5):
        P, ph, rms, n, coef = run(jm, 99, nt)
        jj = js[(js >= jm)]
        s = np.sin(np.pi*(jj-ph)/P)
        e = np.vstack([jj**(-k)*s for k in range(nt)]).T@coef
        ok = np.mean(np.sign(e) == np.sign(R[js >= jm]))
        print("  %2d  %d  %2d  %.5f  %.4f   %.4f   %.5f  %+.4f%%   %3.0f%%"
              % (jm, nt, n, P, ph, rms, 2*np.pi/P, (2*np.pi/P/1.229580-1)*100, 100*ok))
    print()
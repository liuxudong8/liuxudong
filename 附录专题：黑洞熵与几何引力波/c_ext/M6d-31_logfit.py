# -*- coding: utf-8 -*-
"""M6d-31: 对数域全局拟合 log|R| = e0+e1/j+e2/j^2 + log|sin(pi(j-phi)/P)|"""
import json, sys, numpy as np
F = sys.argv[1] if len(sys.argv) > 1 else r"output\pentagon_Y_1_40.jsonl"
J0 = float(sys.argv[2]) if len(sys.argv) > 2 else 3.0
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1]); theta = float(np.median(d[d > 0]))
R = (A*np.exp(-1j*theta*js)).real
m = js >= J0
j = js[m]; y = np.log(np.abs(R[m]))
X = np.vstack([np.ones_like(j), 1/j, 1/j**2]).T

def chi2(P, ph):
    s = np.sin(np.pi*(j-ph)/P)
    if np.any(np.abs(s) < 1e-12): return 1e9
    r = y - np.log(np.abs(s))
    c, *_ = np.linalg.lstsq(X, r, rcond=None)
    res = r - X@c
    return float(res@res)

best = None
for P in np.arange(5.00, 5.20, 1e-3):
    for ph in np.arange(2.9, 3.8, 1e-2):
        c = chi2(P, ph)
        if best is None or c < best[0]: best = (c, P, ph)
c0, P0, ph0 = best
for _ in range(4):
    dP = (5.20-5.00)/1e3 if _ == 0 else dP/5
    dph = 0.9/100 if _ == 0 else dph/5
    best = None
    for P in np.arange(P0-5*dP, P0+5*dP, dP):
        for ph in np.arange(ph0-5*dph, ph0+5*dph, dph):
            c = chi2(P, ph)
            if best is None or c < best[0]: best = (c, P, ph)
    c0, P0, ph0 = best
rms = np.sqrt(c0/len(j))
print("j=%.0f..%.0f  n=%d   theta=%.9f" % (j[0], j[-1], len(j), theta))
print("最佳 P = %.6f   phi = %.4f   rms(log) = %.4f" % (P0, ph0, rms))
print("2pi/P = %.6f   ImS = 1.229580   相对差 %+.4f%%"
      % (2*np.pi/P0, (2*np.pi/P0/1.229580-1)*100))
print("固定 P=5.110025: chi2=%.3e (rms %.4f)" % (chi2(5.110025, ph0), np.sqrt(chi2(5.110025, ph0)/len(j))))
b2 = None
for ph in np.arange(2.9, 3.8, 1e-4):
    c = chi2(5.110025, ph)
    if b2 is None or c < b2[0]: b2 = (c, ph)
print("  该 P 下最佳 phi=%.4f rms=%.4f" % (b2[1], np.sqrt(b2[0]/len(j))))
print("固定 P=5.000000: rms %.4f" % np.sqrt(min(chi2(5.0, p) for p in np.arange(2.9,3.8,1e-3))/len(j)))
print("\n零点预测（P=%.6f, phi=%.4f）:" % (P0, ph0))
for n in range(8):
    print("  z_%d = %.4f" % (n+1, ph0+n*P0))
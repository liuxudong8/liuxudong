# -*- coding: utf-8 -*-
"""M6d-30 零点拟合：Y = E(j) sin^2(pi (j-phi)/P)，E = a + b/j (+c/j^2)"""
import json, numpy as np
rec = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"] + 1j*r["im"] for r in rec]); Y = np.abs(A)*js**6

def fit(P, phi, env):
    s2 = np.sin(np.pi*(js-phi)/P)**2
    cols = [s2]
    if env >= 1: cols.append(s2/js)
    if env >= 2: cols.append(s2/js**2)
    M = np.column_stack(cols)
    c, *_ = np.linalg.lstsq(M, Y, rcond=None)
    r = Y - M@c
    return float(r@r), c

best = None
for env in (0,1,2):
    for P in np.arange(4.8, 5.6, 5e-4):
        for phi in np.arange(2.0, 4.2, 0.002):
            chi, c = fit(P, phi, env)
            if best is None or chi < best[0]:
                best = (chi, P, phi, env, c)
chi, P, phi, env, c = best
print("最优: env=%d  P=%.4f  phi=%.3f  rms=%.3e" % (env, P, phi, np.sqrt(chi)))
print("零点 j_n = phi + n*P :", ["%.3f" % (phi+n*P) for n in range(5)])
print("观测 pi 翻转区间:", "(3,4) (8,9) (13,14) (18,19) (23,24)")
print("2pi/P = %.6f   vs ImS = 1.229580" % (2*np.pi/P))
print("|A| 谷 观测: 3 8 13 18 24 ; 模型谷位置(取 sin^2 极小的最近整点):",
      [int(round(phi+n*P)) for n in range(5)])

# 细化: 固定 env 后扫 P,phi 网格更细
sub = None
for P in np.arange(P-0.06, P+0.06, 1e-4):
    for phi in np.arange(phi-0.05, phi+0.05, 1e-4):
        chi, c = fit(P, phi, env)
        if sub is None or chi < sub[0]:
            sub = (chi, P, phi, c)
chi, P2, phi2, c = sub
print("\n细化: P=%.4f  phi=%.4f  rms=%.3e" % (P2, phi2, np.sqrt(chi)))
print("零点:", ["%.3f" % (phi2+n*P2) for n in range(5)])
print("2pi/P = %.6f" % (2*np.pi/P2))
print("E 系数:", ["%.4e" % x for x in c])
for Ptest in (5.0, 5.110025, 5.110179):
    b = None
    for phi in np.arange(2.0, 4.2, 0.002):
        ch, cc = fit(Ptest, phi, env)
        if b is None or ch < b[0]: b = (ch, phi, cc)
    print("  固定 P=%.6f: 最优 phi=%.3f rms=%.3e" % (Ptest, b[1], np.sqrt(b[0])))
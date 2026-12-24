# -*- coding: utf-8 -*-
"""M6d-31: 谱分析总脚本 —— 纯相因子检验 + 符号敏感拟合 + 留出检验
用法: python M6d-31_spec.py [jsonl] [nt]
"""
import json, sys, numpy as np
F = sys.argv[1] if len(sys.argv) > 1 else r"output\pentagon_Y_1_40.jsonl"
NT = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1])
pos = d[d > 0]; neg = d[d < 0]
theta = float(np.median(pos))
B = A*np.exp(-1j*theta*js)

print("=" * 78)
print("【1】纯相因子检验   n=%d  j=1..%d" % (len(js), js[-1]))
print("  正步长中位 theta = %.9f   散布 %.2e (n=%d)" % (theta, pos.max()-pos.min(), len(pos)))
print("  负步长 (翻转处)  = %.9f .. %.9f   （= theta - pi ? 偏差 %.2e）"
      % (neg.min(), neg.max(), np.median(neg) + np.pi - theta))
print("  |Im B|/|B| :  max %.2e   median %.2e     (B = A e^{-i theta j})"
      % ((np.abs(B.imag)/np.abs(B)).max(), np.median(np.abs(B.imag)/np.abs(B))))
R = B.real
sg = np.sign(R)
fl = [int(js[k]) for k in range(len(js)-1) if sg[k]*sg[k+1] < 0]
print("  => A(j) = R(j) e^{i theta j}，R 实；相位除翻转外严格线性")

print("=" * 78)
print("【2】符号结构")
print("  翻转区间 (j,j+1):", [(f, f+1) for f in fl])
print("  间隔:", np.diff(fl), " 等差:", bool(np.all(np.diff(fl) == np.diff(fl)[0])))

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
        for ph in np.arange(3.00, 3.30, 2e-3):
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
    ch, cc = chi(P0, ph0)
    return P0, ph0, ch, len(j), cc

ImS = 1.229580204338
PHI_T = 3.0795
print("=" * 78)
print("【3】符号敏感拟合  R = (sum_{k<%d} c_k j^-k) sin(pi(j-phi)/P)" % NT)
print("  jmin  n     P        phi    rms(rel)   2pi/P     vs ImS     vs phi_th")
for jm in (3, 6, 8, 10, 12):
    P, ph, ch, n, cc = fit(jm, 99, NT)
    print("   %2d  %2d  %.5f  %.5f   %.4f   %.6f  %+.4f%%   %+.4f"
          % (jm, n, P, ph, np.sqrt(ch/n), 2*np.pi/P, (2*np.pi/P/ImS-1)*100, ph-PHI_T))
P0, ph0, ch0, n0, cc0 = fit(6, 99, NT)
print("=" * 78)
print("【4】留出检验（训练 j=6..JC，预测 JC 之后：符号 + 幅度）")
for JC in (22, 25, 28, 30):
    P, ph, ch, n, cc = fit(6, JC, NT)
    m = js > JC
    jj = js[m]; s = np.sin(np.pi*(jj-ph)/P)
    e = np.vstack([jj**(-k)*s for k in range(NT)]).T@cc
    ok = np.mean(np.sign(e) == np.sign(R[m]))
    er = np.abs(e/R[m]-1)
    print("   JC=%2d  P=%.5f phi=%.4f  rms=%.4f | 符号 %3.0f%% (%d/%d)  幅度中位 %.0f%%"
          % (JC, P, ph, np.sqrt(ch/n), 100*ok, int(ok*m.sum()), m.sum(), 100*np.median(er)))
print("=" * 78)
print("【5】结论取值（jmin=6, nt=%d）：" % NT)
print("  P    = %.5f +- 0.002   ->  2pi/P = %.6f   ImS = %.6f   差 %+.4f%%"
      % (P0, 2*np.pi/P0, ImS, (2*np.pi/P0/ImS-1)*100))
print("  phi  = %.4f +- 0.005   ->  (pi+Phi_g-Phi_0)/ImS = %.4f   差 %+.4f" % (ph0, PHI_T, ph0-PHI_T))
print("  零点 =", " ".join("%.3f" % (ph0+n*P0) for n in range(8)))
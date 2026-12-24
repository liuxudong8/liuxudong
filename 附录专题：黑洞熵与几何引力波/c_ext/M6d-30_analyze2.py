# -*- coding: utf-8 -*-
"""M6d-30 精细分析：峰高极限、调制周期误差棒、pi 相位翻转与 |A| 谷的对齐"""
import json, numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rec = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"] + 1j*r["im"] for r in rec])
Y = np.abs(A) * js**6
a0 = np.angle(A)

print("=== 1) 逐步相位差（wrap 到 (-pi,pi]）===")
d = np.angle(A[1:] / A[:-1])
for i in range(len(d)):
    flag = ""
    if abs(abs(d[i]) - np.pi) < 1e-3:
        flag = "   <== pi 翻转"
    print("  j=%2d->%2d  dArg=%+.6f%s" % (js[i], js[i+1], d[i], flag))

print()
print("=== 2) 峰高极限 ===")
pk = [(6, 7.371050e-4), (11, 8.212954e-4), (16, 8.588898e-4), (21, 8.787979e-4)]
pj = np.array([p[0] for p in pk], float); ph = np.array([p[1] for p in pk])
for k in (1, 2):
    M = np.column_stack([np.ones_like(pj), pj.astype(float)**-k])
    c, *_ = np.linalg.lstsq(M, ph, rcond=None)
    print("  h(j) = h_inf - a/j^%d :  h_inf = %.4e  a = %+.4e  (残差 %.2e)"
          % (k, c[0], c[1], np.sqrt(((ph-M@c)**2).sum())))

print()
print("=== 3) 调制周期：不同包络下的最优 P 与 1-sigma ===")
def chi2(P, envelope):
    w = 2*np.pi/P
    cols = [np.ones_like(js)]
    if envelope >= 1: cols.append(1/js)
    if envelope >= 2: cols.append(1/js**2)
    cols += [np.cos(w*js), np.sin(w*js)]
    if envelope >= 1:
        cols += [np.cos(w*js)/js, np.sin(w*js)/js]
    M = np.column_stack(cols)
    c, *_ = np.linalg.lstsq(M, Y, rcond=None)
    r = Y - M @ c
    return float(r @ r), c
Ps = np.arange(4.2, 6.2, 1e-4)
for env in (0, 1, 2):
    ch = np.array([chi2(P, env)[0] for P in Ps])
    i = int(np.argmin(ch))
    # 1-sigma from dchi2 = 1 (scaled by reduced chi2)
    sig2 = ch[i] / max(len(js) - 8, 1)
    ok = ch <= ch[i] + sig2
    print("  包络阶 %d: P* = %.4f   1sigma = [%.4f, %.4f]  残差 %.3e" %
          (env, Ps[i], Ps[ok].min(), Ps[ok].max(), np.sqrt(ch[i])))
for P in (5.0, 5.110025, 5.110179):
    print("  固定 P=%.6f: 残差 %.4e (env1)" % (P, np.sqrt(chi2(P, 1)[0])))

print()
print("=== 4) pi 翻转点 vs |A| 谷 对齐 ===")
idx = [i+1 for i in range(len(d)) if abs(abs(d[i]) - np.pi) < 1e-3]
print("  pi 翻转发生在 j =", [int(js[i]) for i in idx])
for i in range(1, len(js)-1):
    if Y[i] < Y[i-1] and Y[i] < Y[i+1]:
        print("  |A| 谷 j=%g: |A|=%.3e  Y/峰值比=%.3f" %
              (js[i], abs(A[i]), Y[i]/8.788e-4))

fig, ax = plt.subplots(2, 1, figsize=(9, 7.2), sharex=True)
ax[0].semilogy(js, np.abs(A), "o-", ms=4, lw=1)
ax[0].set_ylabel(r"$|A(j)|$")
ax[0].set_title("pentagon-collapsed coherent vertex, j=1..26")
ax[0].grid(alpha=.3, which="both")
ax[1].plot(js, Y/1e-4, "o-", ms=4, lw=1, color="C1")
for p in pk:
    ax[1].plot(p[0], p[1]/1e-4, "v", color="C3", ms=9)
for i in range(1, len(js)-1):
    if Y[i] < Y[i-1] and Y[i] < Y[i+1]:
        ax[1].plot(js[i], Y[i]/1e-4, "^", color="C0", ms=9)
ax[1].axhline(8.79, ls=":", color="C3", lw=1)
ax[1].set_xlabel("j")
ax[1].set_ylabel(r"$Y=|A|\,j^{6}\ \ (10^{-4})$")
ax[1].grid(alpha=.3)
ax[1].set_title("modulation: peaks at j=6,11,16,21 (spacing 5), valleys rising")
fig.tight_layout()
fig.savefig(r"output\pentagon_Y.png", dpi=140)
print("\n图: output\\pentagon_Y.png")
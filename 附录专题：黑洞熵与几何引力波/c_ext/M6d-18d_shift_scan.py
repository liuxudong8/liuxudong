# -*- coding: utf-8 -*-
"""M6d-18d：包络峰的 1/j 亏欠，是不是"前因子里的 j 该换成 j+a"？

数据：峰包络 = P_inf (1 - 1.153/j)，即 j=5.79 处低 24.3%，j=15.89 处低 12.2%。
c1 只能给 0.43%/0.16%（差 57-78 倍）。
若前因子是 (2pi/(j+a))^6，则 |A|(j+a)^6 的峰应当变平；M6d-11 已证 PR 变量是 L=j+1/2，
所以 a=1/2 是一个有理由的候选。这里直接扫 a，看哪个 a 让峰变平。
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import least_squares
z = np.load(r"H:\lean\work\bh_entropy_benchmark\output\c1_nextorder.npz")
d = np.load(r"H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz")
js = np.asarray(d["js"],float); A = np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
absA = np.abs(A)

def peaks(a):
    Y = absA*(js+a)**6
    cs = CubicSpline(js, Y)
    tt = np.linspace(1.0, 20.0, 200001); yy = cs(tt)
    return [(tt[i], yy[i]) for i in range(1,len(tt)-1) if yy[i]>yy[i-1] and yy[i]>yy[i+1] and tt[i]>3.0]

def c1fit(a):
    pk = peaks(a); jj = np.array([p[0] for p in pk]); vv = np.array([p[1] for p in pk])
    r = least_squares(lambda p: p[0]*(1-p[1]/jj)-vv, [vv[-1]*1.2, 0.0])
    res = np.linalg.norm(r.x[0]*(1-r.x[1]/jj)-vv)/np.linalg.norm(vv)
    return r.x[1], res, pk

print("[1] 扫 a：让峰包络的 1/j 系数归零的 a")
print("     a      c(1/j)     残差      峰数")
best=None
for a in np.arange(0.0, 0.61, 0.05):
    c, r, pk = c1fit(a)
    print(f"    {a:4.2f}  {c:+.4f}   {r:.2e}   {len(pk)}")
    if best is None or abs(c)<abs(best[1]): best=(a,c)
print(f"    → 最近零：a={best[0]:.2f}, c={best[1]:+.4f}")

# 细化
lo,hi=0.0,0.6
for _ in range(40):
    m1=lo+(hi-lo)/3; m2=hi-(hi-lo)/3
    if abs(c1fit(m1)[0])<abs(c1fit(m2)[0]): hi=m2
    else: lo=m1
a_star=0.5*(lo+hi)
c,r,pk=c1fit(a_star)
print(f"\n[2] 细化：a* = {a_star:.4f}，此时 c = {c:+.5f}，残差 {r:.2e}")
print("    参考：M6d-11 的 PR 变量 L = j+1/2 ⇒ a=0.5；测得 a* 与它的差 = %+.4f" % (a_star-0.5))
print("    峰表（a=a*）：" + "  ".join(f"({j:.2f},{v:.4e})" for j,v in pk))
print("    峰表（a=0）：   " + "  ".join(f"({j:.2f},{v:.4e})" for j,v in peaks(0.0)))
print("    峰表（a=0.5）： " + "  ".join(f"({j:.2f},{v:.4e})" for j,v in peaks(0.5)))

print("\n[3] 另一种写法：等价幂次。若 (2pi/j)^6 → (2pi/j)^{6-e}，则 |A|j^6 ~ j^{-e}")
print("    log 斜率（j>=6）= -5.895 ⇒ e = 0.105；作为对照 1-1.153/j 在 j=6..16 等价于 e_eff≈%.3f"
      % (np.log(1/(1-1.153/11))/np.log(11/1)*1.0))
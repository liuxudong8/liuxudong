# -*- coding: utf-8 -*-
"""M6d-17c：把比较基准定成唯一一个与相位约定无关的量——|A(j)| 的极小。

理由：两模相消的条件是 2*omega*j - (Phi_g-Phi_0) = pi + 2pi n，只含相对相位，
与 psi（j=1 处的绝对相位约定）无关。所以
    理论：j_n = (pi + Phi_g - Phi_0 + 2pi n)/ImS      （M6d-14 公式）
    数据：|A(j)| 的极小
两者都不依赖 psi。上一轮拿 Re[A j^6 e^{-i psi j}] 的过零点去比，是拿约定依赖的量
比约定无关的量，z1 的 +0.020 有一半是这个错配造成的。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = complex(d16["c10"]); c1g = complex(d16["c1g"])
A0 = abs(complex(d16["det0"])); Ag = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0
dPhi = Phig - Phi0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float)
absA = np.hypot(np.asarray(d["re"], float), np.asarray(d["im"], float))

def interp_deriv_roots(x, y, deg):
    """对 log|A| 做局部 Lagrange 插值，求导数的实根（极小点）。log 把 j^6 之类的包络变成缓变。"""
    n = len(x); res = []
    ly = np.log(y)
    for i in range(n-1):
        if not (y[i] < y[i-1] and y[i] < y[i+1]) if 0 < i < n-1 else False:
            continue
        need = deg+1; left = (need-2)//2
        lo = i-left; hi = lo+need-1
        if lo < 0: lo, hi = 0, need-1
        if hi > n-1: hi, lo = n-1, hi-need+1
        if lo < 0: continue
        c = 0.5*(x[lo]+x[hi]); u = x[lo:hi+1]-c
        p = np.polyfit(u, ly[lo:hi+1], deg)
        dp = np.polyder(p); r = np.roots(dp)
        cand = [t.real+c for t in r if abs(t.imag) < 1e-6 and x[i]-0.35 < t.real+c < x[i+1]+0.35]
        if cand: res.append(min(cand, key=lambda t: abs(t-(x[i]+x[i+1])/2)))
    return np.array(res)

print("[1] 数据的 |A| 极小 vs 插值阶数")
tab = {}
for deg in range(3, 10):
    z = interp_deriv_roots(js, absA, deg)
    tab[deg] = z
    print(f"    d={deg}: " + " ".join(f"{v:.6f}" for v in z))

print("\n[2] 收敛后的数据极小（d=9，误差 = |d9-d8|）")
z9 = tab[9]; z8 = tab[8]
err = np.abs(z9 - z8)

print("\n[3] 理论：j_n = (pi + (Phi_g-Phi_0) + 2pi n)/ImS")
zt = np.array([(np.pi + dPhi + 2*np.pi*n)/wS for n in range(len(z9))])
print("    " + " ".join(f"{v:.6f}" for v in zt))
print("\n    裸公式（等价形式）(pi/2+delta)/omega 展开：delta=(Phi_g-Phi_0)/2 -> z_n=zt 一致")

# 加上 c1 旋转后的理论极小（数值求，|A|极小，零自由参数）
def Amodel(jj, use):
    a = A0**-0.5*np.exp(-1j*Phi0); b = Ag**-0.5*np.exp(-1j*Phig)*np.exp(1j*jj*wS)
    if use: a = a*(1+c10/jj); b = b*(1+c1g/jj)
    return a+b
def golden(use, j0, hw=0.25):
    f = lambda t: abs(Amodel(t, use))
    lo, hi = j0-hw, j0+hw
    for _ in range(120):
        m1 = lo+(hi-lo)/3; m2 = hi-(hi-lo)/3
        if f(m1) < f(m2): hi = m2
        else: lo = m1
    return 0.5*(lo+hi)
zc1 = np.array([golden(True, j0) for j0 in zt])

print("\n     n   数据(d=9)         误差      理论lead      理论+c1      data-lead     data-c1")
for n in range(len(z9)):
    print(f"     {n+1}  {z9[n]:.6f}  {err[n]:.1e}  {zt[n]:.6f}  {zc1[n]:.6f}   "
          f"{z9[n]-zt[n]:+.5f}   {z9[n]-zc1[n]:+.5f}")

print("\n[4] 从数据极小反解相对相位 (Phi_g-Phi_0)_data = ImS*z_n - pi - 2 pi n")
print("    理论值 %.6f" % dPhi)
for n in range(len(z9)):
    print(f"    n={n+1}: {wS*z9[n] - np.pi - 2*np.pi*n:.6f}   偏离 {wS*z9[n]-np.pi-2*np.pi*n-dPhi:+.6f}")

print("\n[5] 数据间距 vs 理论")
for n in range(1, len(z9)):
    print(f"    D{n} = {z9[n]-z9[n-1]:.6f}   2pi/ImS = {2*np.pi/wS:.6f}   差 {z9[n]-z9[n-1]-2*np.pi/wS:+.6f}")

print("\n[6] 用 |A|j^6 而不是 |A| 求极小的差别（检验包络依赖）")
absG = absA*js**6
zg = interp_deriv_roots(js, absG, 9)
for n in range(min(len(zg), len(z9))):
    print(f"    n={n+1}: |A| {z9[n]:.6f}   |A|j^6 {zg[n]:.6f}   差 {zg[n]-z9[n]:+.6f}")
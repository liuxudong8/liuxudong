# -*- coding: utf-8 -*-
"""M6d-17b：把零点差写成相位差；并做 apples-to-apples（模型也用同一个泛函求过零点）。"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = complex(d16["c10"]); c1g = complex(d16["c1g"])
A0 = abs(complex(d16["det0"])); Ag = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS / 2.0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); A = np.asarray(d["re"], float) + 1j*np.asarray(d["im"], float)
psi = np.angle(A[0]); G = (A*np.exp(-1j*psi*js)).real*js**6

def root_lagrange(x, y, lo, hi):
    c = 0.5*(lo+hi); u = x-c
    p = np.polyfit(u, y, len(u)-1); r = np.roots(p)
    out = [t.real+c for t in r if abs(t.imag) < 1e-8 and lo < t.real+c < hi]
    return min(out, key=lambda t: abs(t-c)) if out else np.nan

def crossings(js_, G_, deg=9):
    n = len(js_); res = []
    for i in range(n-1):
        if G_[i]*G_[i+1] >= 0: continue
        need = deg+1; left = (need-2)//2
        lo = i-left; hi = lo+need-1
        if lo < 0: lo, hi = 0, need-1
        if hi > n-1: hi, lo = n-1, hi-need+1
        if lo < 0: continue
        res.append(root_lagrange(js_[lo:hi+1], G_[lo:hi+1], js_[i], js_[i+1]))
    return np.array(res)

zd = crossings(js, G)
print("[1] 数据零点（h=1，Lagrange d=9）：" + " ".join(f"{x:.6f}" for x in zd))

def Amodel(jj, use, c10_=c10, c1g_=c1g):
    a = A0**-0.5*np.exp(-1j*Phi0)
    b = Ag**-0.5*np.exp(-1j*Phig)*np.exp(1j*jj*wS)
    if use: a = a*(1+c10_/jj); b = b*(1+c1g_/jj)
    return a+b

# apples-to-apples：模型也走  Re[A j^6 e^{-i psi_m j}] 这一条路，psi_m 由模型自己在 j=1 定
grid = np.arange(1.0, 20.01, 1.0)
out = {}
for use in (False, True):
    Am = Amodel(grid, use); psi_m = np.angle(Am[0])
    Gm = (Am*np.exp(-1j*psi_m*grid)).real*grid**6
    out[use] = crossings(grid, Gm)
    print(f"[2] 模型过零点(use_c1={use}, psi_m={psi_m:+.15f})： " + " ".join(f"{x:.6f}" for x in out[use]))

# 相位差语言：delta_n = 2*omega*z_n - 2*pi*n - pi
def defects(z):
    return np.array([2*omega*z[n] - 2*np.pi*(n+1) - np.pi for n in range(len(z))])
print("\n[3] 相位差 delta_n = 2*omega*z_n - 2*pi*n - pi  （理论 Phi_g-Phi_0 = %.9f）" % (Phig-Phi0))
print("    n   数据          模型lead      模型+c1       data-lead     data-c1")
dd, dl, dc = defects(zd), defects(out[False]), defects(out[True])
for n in range(len(zd)):
    print(f"    {n+1}  {dd[n]:.6f}    {dl[n]:.6f}    {dc[n]:.6f}    {dd[n]-dl[n]:+.6f}   {dd[n]-dc[n]:+.6f}")

print("\n[4] 零点差（数据 - 模型），绝对值")
print("    n   z_data      z_lead      z_c1        data-lead   data-c1")
for n in range(min(len(zd), len(out[False]), len(out[True]))):
    print(f"    {n+1}  {zd[n]:.6f}  {out[False][n]:.6f}  {out[True][n]:.6f}   {zd[n]-out[False][n]:+.5f}   {zd[n]-out[True][n]:+.5f}")

print("\n[5] 间距")
for n in range(1, len(zd)):
    print(f"    D{n} = {zd[n]-zd[n-1]:.6f}   2pi/ImS = {2*np.pi/wS:.6f}   差 {zd[n]-zd[n-1]-2*np.pi/wS:+.6f}")

print("\n[6] 局部极小深度 |A|j^6（看 dip 深浅，判 z1 是否异常）")
for n in range(len(zd)):
    j0 = zd[n]
    f = lambda t: abs(Amodel(t, False))*t**6
    print(f"    z{n+1}={j0:.4f}: 模型 |A|j^6 在零点处 = {f(j0):.4e}；附近极大 ≈ {max(f(j0-2.5),f(j0+2.5)):.4e}；"
          f"深度比 {f(j0)/max(f(j0-2.5),f(j0+2.5)):.4f}")
    k = np.argmin(np.abs(js-j0)); print(f"          数据 |G| 最小两点: j={js[k]:.0f} {abs(G[k]):.4e}, j={js[k+1]:.0f} {abs(G[k+1]):.4e}")
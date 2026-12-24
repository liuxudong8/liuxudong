# -*- coding: utf-8 -*-
"""M6d-17：零点提取的阶数收敛（不是加采样点，而是把插值阶数提上去）。

关键认识：A(j)=a(j)+b(j)e^{i*omega*j}，只有两个频率（0 与 omega=0.61479），
omega*h=0.615<1 ⇒ 带限、每个周期 10.2 点。多项式的收敛是几何式的，
所以"线性/二次/三次散布 0.01"是阶数不够，不是数据不够。
本脚本对数阶 d=3..9 求同一括号内的零点，看收敛到哪一位。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT

d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = d16["c10"]; c1g = d16["c1g"]
det0 = abs(complex(d16["det0"])); detg = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
assert abs(0.5*np.angle(complex(d16["det0"]))-Phi0)<1e-9
omega = wS / 2.0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float)
A = np.asarray(d["re"], float) + 1j * np.asarray(d["im"], float)
psi = np.angle(A[0])
G = (A * np.exp(-1j * psi * js)).real * js**6

h = np.load(os.path.join(ROOT, "output", "halfint_run.npz"))
hj = np.asarray(h["js"], float)
hA = np.asarray(h["re"], float) + 1j * np.asarray(h["im"], float)
hPsi = np.angle(hA[0])
hG = (hA * np.exp(-1j * hPsi * hj)).real * hj**6
print("[0] 两套数据的 psi: 整数 %.15f  半整数 %.15f  差 %.2e"
      % (psi, hPsi, abs(psi - hPsi)))

def root_lagrange(x, y, lo, hi):
    """在 [lo,hi] 内求 Lagrange 插值多项式的实根（局部变量 u=x-center 防病态）。"""
    c = 0.5 * (lo + hi)
    u = x - c
    p = np.polyfit(u, y, len(u) - 1)
    r = np.roots(p)
    out = [t.real + c for t in r if abs(t.imag) < 1e-8 and lo < t.real + c < hi]
    return min(out, key=lambda t: abs(t - c)) if out else np.nan

def zeros_at_order(js_, G_, dmax=9):
    """返回 {括号下标 i: {d: z}}。括号 i 指 js_[i]<z<js_[i+1]。"""
    n = len(js_)
    idx = [i for i in range(n - 1) if G_[i] * G_[i + 1] < 0]
    res = {}
    for i in idx:
        res[i] = {}
        for deg in range(3, dmax + 1):
            need = deg + 1
            # 居中取点：优先对称
            left = (need - 2) // 2
            lo = i - left
            hi = lo + need - 1
            if lo < 0:
                lo = 0; hi = need - 1
            if hi > n - 1:
                hi = n - 1; lo = hi - need + 1
            if lo < 0:
                continue
            res[i][deg] = root_lagrange(js_[lo:hi + 1], G_[lo:hi + 1], js_[i], js_[i + 1])
    return res

print("\n[1] 整数数据（h=1）：零点随插值阶数的收敛")
R1 = zeros_at_order(js, G)
hdr = "    括号      " + "".join(f"d={k:<10d}" for k in range(3, 10))
print(hdr)
for i in sorted(R1):
    row = f"    [{js[i]:.0f},{js[i+1]:.0f}]   "
    for k in range(3, 10):
        v = R1[i].get(k, np.nan)
        row += f"{v:12.6f}" if np.isfinite(v) else f"{'-':>12}"
    print(row)

print("\n[2] 若用 h=0.5 的数据（[1,8.5] 段）：零点随阶数收敛")
R2 = zeros_at_order(hj, hG)
print(hdr)
for i in sorted(R2):
    row = f"    [{hj[i]:.1f},{hj[i+1]:.1f}] "
    for k in range(3, 10):
        v = R2[i].get(k, np.nan)
        row += f"{v:12.6f}" if np.isfinite(v) else f"{'-':>12}"
    print(row)

# 模型零点
def model(jj, use):
    a = (det0 ** -0.5) * np.exp(-1j * Phi0)
    b = (detg ** -0.5) * np.exp(-1j * Phig) * np.exp(1j * jj * wS)
    if use:
        a = a * (1 + c10 / jj); b = b * (1 + c1g / jj)
    return np.abs(a + b)

def minima(use, lo=1.0, hi=20.0, n=200000):
    jj = np.linspace(lo, hi, n); Am = model(jj, use)
    ii = [i for i in range(1, n - 1) if Am[i] < Am[i-1] and Am[i] < Am[i+1]]
    out = []
    for i in ii:
        l, r = jj[i] - 0.02, jj[i] + 0.02
        for _ in range(80):
            m1 = l + (r - l) / 3; m2 = r - (r - l) / 3
            if model(m1, use) < model(m2, use): r = m2
            else: l = m1
        out.append(0.5 * (l + r))
    return np.array(out)

z0 = minima(False); z1c = minima(True)
print("\n[3] 模型零点（零自由参数）")
print("    leading: " + " ".join(f"{x:.6f}" for x in z0))
print("    含 c1  : " + " ".join(f"{x:.6f}" for x in z1c))

print("\n[4] 数据零点（取 h=1, d=9；误差估计 = |d9-d8|）vs 模型")
for k, i in enumerate(sorted(R1)):
    z9 = R1[i].get(9, np.nan); z8 = R1[i].get(8, np.nan)
    if not (np.isfinite(z9) and np.isfinite(z8)):
        continue
    err = abs(z9 - z8)
    print(f"    z{k+1}: {z9:.6f} +- {err:.1e}   lead {z0[k] if k<len(z0) else np.nan:.6f} "
          f"(差 {z9-(z0[k] if k<len(z0) else np.nan):+.4f})   "
          f"含c1 {z1c[k] if k<len(z1c) else np.nan:.6f} "
          f"(差 {z9-(z1c[k] if k<len(z1c) else np.nan):+.4f})")

print("\n[5] 观测到的零点间距（d=9）")
zz = [R1[i].get(9) for i in sorted(R1) if np.isfinite(R1[i].get(9, np.nan))]
for k in range(1, len(zz)):
    print(f"    D{k} = {zz[k]-zz[k-1]:.6f}   理论 2pi/ImS = {2*np.pi/wS:.6f}   差 {zz[k]-zz[k-1]-2*np.pi/wS:+.5f}")
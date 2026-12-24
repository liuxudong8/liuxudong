# -*- coding: utf-8 -*-
"""M6d-17d：二模全局拟合 —— 唯一干净的比较器。

A(j) j^6 = P + Q e^{i 2 omega j}   （omega=ImS/2 由作用量固定，不拟合）
自由度：P,Q 各 1 复 = 4 实；数据 20 复 = 40 实。拟合结果直接给出
    (Phi_g-Phi_0)_data = arg Q - arg P   （比理论 0.644852080）
    |Q|/|P|                              （比理论 0.996102 = sqrt(det0/detg)）
    尖点位置 j_n = (pi + arg Q - arg P + 2 pi n)/(2 omega)
全部与 psi、与整体归一化无关。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
A0 = abs(complex(d16["det0"])); Ag = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0; dPhi_th = Phig - Phi0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); A = np.asarray(d["re"], float)+1j*np.asarray(d["im"], float)
Gd = A*js**6

def fit(jj, yy, with_j1=False):
    cols = [np.ones_like(jj), np.exp(1j*2*omega*jj)]
    if with_j1: cols += [np.exp(1j*2*omega*jj)/jj, 1.0/jj]
    M = np.vstack(cols).T
    coef, *_ = np.linalg.lstsq(M, yy, rcond=None)
    res = yy - M@coef
    return coef, res

for lo, jj in (("全部 j>=1", js), ("j>=3", js[js>=3]), ("j>=5", js[js>=5]), ("j<=12", js[js<=12])):
    coef, res = fit(jj, Gd[np.isin(js, jj)])
    P, Q = coef[0], coef[1]
    r = np.linalg.norm(res)/np.linalg.norm(Gd[np.isin(js, jj)])
    print(f"\n[{lo}]  相对残差 {r:.3e}")
    print(f"    P = {P:.6e}  |P|={abs(P):.6e}  arg P={np.angle(P):+.9f}")
    print(f"    Q = {Q:.6e}  |Q|={abs(Q):.6e}  arg Q={np.angle(Q):+.9f}")
    print(f"    arg Q - arg P = {np.angle(Q)-np.angle(P):+.9f}   理论 {dPhi_th:+.9f}   差 {np.angle(Q)-np.angle(P)-dPhi_th:+.6f}")
    print(f"    |Q|/|P| = {abs(Q)/abs(P):.6f}   理论 sqrt(det0/detg) = {np.sqrt(A0/Ag):.6f}")

print("\n[2] 加 1/j 修正项的拟合（含 arg Q, arg P 的次阶旋转）")
coef, res = fit(js, Gd, with_j1=True)
P = coef[0]+coef[3]/1.0  # not meaningful directly; report coefficients
print(f"    相对残差 {np.linalg.norm(res)/np.linalg.norm(Gd):.3e}")
print("    系数: " + "  ".join(f"{c:.5e}" for c in coef))

print("\n[3] 逐窗口拟合（每 5 点一窗，omega 固定）：看 arg Q-arg P 是否稳定")
for c0 in range(0, len(js)-4, 3):
    jj = js[c0:c0+5]
    if len(jj) < 5: break
    coef, res = fit(jj, Gd[c0:c0+5])
    P, Q = coef[0], coef[1]
    r = np.linalg.norm(res)/np.linalg.norm(Gd[c0:c0+5])
    print(f"    j={jj[0]:.0f}-{jj[-1]:.0f}: argQ-argP={np.angle(Q)-np.angle(P):+.6f}  |Q|/|P|={abs(Q)/abs(P):.5f}  res={r:.2e}")

print("\n[4] 用二模拟合给出的相位算尖点位置")
coef, _ = fit(js, Gd)
P, Q = coef[0], coef[1]
dphi_fit = np.mod(np.angle(Q)-np.angle(P), 2*np.pi)
print(f"    dphi_fit = {dphi_fit:.9f}")
zt = np.array([(np.pi + dPhi_th + 2*np.pi*n)/wS for n in range(4)])
zf = np.array([(np.pi + dphi_fit + 2*np.pi*n)/wS for n in range(4)])
for n in range(4):
    print(f"    n={n+1}: 理论 {zt[n]:.6f}   数据拟合 {zf[n]:.6f}   差 {zf[n]-zt[n]:+.6f}")
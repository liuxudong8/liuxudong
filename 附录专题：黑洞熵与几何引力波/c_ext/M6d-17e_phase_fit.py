# -*- coding: utf-8 -*-
"""M6d-17e：|A|^2 j^12 的三参数傅立叶拟合 —— 相位差唯一可辨识的组合。

两模下 |A|^2 j^12 = |P|^2+|Q|^2 + 2 Re( conj(P) Q e^{i 2 omega j} )
                = a0 + a1 cos(2 omega j) + a2 sin(2 omega j)
其中 a1 = 2|P||Q| cos(phi), a2 = -2|P||Q| sin(phi),  phi = arg Q - arg P。
尖点（两模相消，|A| 极小）在 2 omega j + phi = pi  mod 2 pi。
   理论 phi = Phi_g - Phi_0 = 0.644852080
   相位差变化 eps 会把零点整体平移 eps/(2 omega) = eps/ImS
这一步与 psi 无关、与整体归一化无关，是判定"零点被预言到几位"的正确尺子。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
A0 = abs(complex(d16["det0"])); Ag = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0; phi_th = Phig - Phi0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); A = np.asarray(d["re"], float)+1j*np.asarray(d["im"], float)
y = (np.abs(A)**2)*js**12

def fit(jj, yy):
    M = np.vstack([np.ones_like(jj), np.cos(2*omega*jj), np.sin(2*omega*jj)]).T
    c, *_ = np.linalg.lstsq(M, yy, rcond=None)
    res = yy - M@c
    return c, res

def report(tag, jj, yy):
    c, res = fit(jj, yy)
    a0, a1, a2 = c
    amp = np.hypot(a1, a2)
    phi = np.arctan2(-a2, a1)          # in (-pi,pi]
    rel = np.linalg.norm(res)/np.linalg.norm(yy)
    # |P|,|Q|：a0=|P|^2+|Q|^2, amp=2|P||Q|
    s = np.sqrt(max(a0**2-amp**2, 0.0))
    Pm = np.sqrt(max((a0+s)/2, 0)); Qm = np.sqrt(max((a0-s)/2, 0))
    print(f"\n[{tag}]  n={len(jj)}  相对残差 {rel:.3e}")
    print(f"    a0={a0:.6e} a1={a1:.6e} a2={a2:.6e}   amp={amp:.6e}")
    print(f"    phi = {phi:+.9f}   理论 {phi_th:+.9f}   差 {phi-phi_th:+.6f}")
    print(f"    |Q|/|P| = {Qm/Pm:.6f}   （理论 {np.sqrt(A0/Ag):.6f}）")
    print(f"    零点整体平移 = (phi-phi_th)/ImS = {(phi-phi_th)/wS:+.6f}")
    return phi, rel, Qm/Pm

print("[1] 不同区间")
for tag, jj in (("全部 j=1..20", js), ("j>=3", js[js>=3]), ("j>=5", js[js>=5]),
                ("j>=8", js[js>=8]), ("偶数集", js[js%2==0]), ("j=1..12", js[js<=12])):
    report(tag, jj, y[np.isin(js, jj)])

print("\n[2] 逐窗口（6 点一窗，步长 1）")
for c0 in range(0, len(js)-5):
    jj = js[c0:c0+6]
    c, res = fit(jj, y[c0:c0+6])
    a0, a1, a2 = c; phi = np.arctan2(-a2, a1)
    rel = np.linalg.norm(res)/np.linalg.norm(y[c0:c0+6])
    print(f"    j={jj[0]:.0f}-{jj[-1]:.0f}: phi={phi:+.6f}  dphi={phi-phi_th:+.6f}  res={rel:.2e}")

print("\n[3] 零点平移一旦定成常量 eps，各 n 的偏差就都是 eps/ImS：")
c, res = fit(js, y)
phi = np.arctan2(-c[2], c[1]); eps = phi - phi_th
print(f"    eps = {eps:+.6f} rad  ->  Δz = {eps/wS:+.6f}（对所有 n 相同）")
zt = np.array([(np.pi + phi_th + 2*np.pi*n)/wS for n in range(4)])
for n in range(4):
    print(f"    n={n+1}: 理论 {zt[n]:.6f}  此拟合预言 {zt[n]+eps/wS:.6f}   差 {eps/wS:+.6f}")
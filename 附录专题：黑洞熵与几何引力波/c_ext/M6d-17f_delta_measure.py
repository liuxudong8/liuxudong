# -*- coding: utf-8 -*-
"""M6d-17f：把 1/j 项显式放进基，直接测“相位差的次阶系数”。

模型：|A|^2 j^12 = a0 + A cos(2 omega j + phi(j)),  phi(j) = phi0 + delta/j
展开到 1/j：y = a0 + a1 cos + a2 sin + b1 cos/j + b2 sin/j
其中 a1 = A cos phi0, a2 = -A sin phi0, b1 = a2*delta, b2 = -a1*delta
⇒ delta = b1/a2 = -b2/a1（两条互相校验，是本次的主要自检）
理论：phi0 = Phi_0 - Phi_g = -0.644852080
      delta = Im(c1_0) - Im(c1_g) = 0.0767154 - (-0.0355968) = +0.1123122
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = complex(d16["c10"]); c1g = complex(d16["c1g"])
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0
phi0_th = Phi0 - Phig
delta_th = c10.imag - c1g.imag
print("[0] 理论：phi0 = %+.9f   delta = %+.9f" % (phi0_th, delta_th))

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); A = np.asarray(d["re"], float)+1j*np.asarray(d["im"], float)
y = (np.abs(A)**2)*js**12
th = 2*omega*js

def fit(sel, deg=1):
    jj, yy, tt = js[sel], y[sel], th[sel]
    cols = [np.ones_like(jj), np.cos(tt), np.sin(tt)]
    for k in range(1, deg+1):
        cols += [np.cos(tt)/jj**k, np.sin(tt)/jj**k]
    M = np.vstack(cols).T
    c, *_ = np.linalg.lstsq(M, yy, rcond=None)
    res = yy - M@c
    rel = np.linalg.norm(res)/np.linalg.norm(yy)
    return c, rel

print("\n[1] 3 参数（无 1/j）与 5 参数（含 1/j）的对比")
for tag, sel in (("全部", np.ones(len(js), bool)), ("j>=3", js>=3), ("j>=5", js>=5), ("j>=8", js>=8)):
    c3, r3 = fit(sel, 0)
    c5, r5 = fit(sel, 1)
    phi3 = np.arctan2(-c3[2], c3[1])
    a1, a2, b1, b2 = c5[1], c5[2], c5[3], c5[4]
    phi5 = np.arctan2(-a2, a1)
    dA = b1/a2 if abs(a2) > 0 else np.nan
    dB = -b2/a1 if abs(a1) > 0 else np.nan
    print(f"    {tag}: 3p res={r3:.3e} phi={phi3:+.6f} | 5p res={r5:.3e} phi0={phi5:+.6f} "
          f"delta(b1/a2)={dA:+.5f} delta(-b2/a1)={dB:+.5f}")

print("\n[2] 加 1/j^2 腿（7 参数）看 delta 是否稳")
for tag, sel in (("全部", np.ones(len(js), bool)), ("j>=3", js>=3), ("j>=5", js>=5)):
    c7, r7 = fit(sel, 2)
    a1, a2, b1, b2 = c7[1], c7[2], c7[3], c7[4]
    print(f"    {tag}: res={r7:.3e} phi0={np.arctan2(-a2,a1):+.6f} "
          f"delta={b1/a2:+.5f}/{(-b2/a1):+.5f}")

print("\n[3] 只用整数 j>=8（13 点）5 参数：这是最干净的一段")
c5, r5 = fit(js>=8, 1)
print(f"    res={r5:.3e}")
print(f"    phi0 = {np.arctan2(-c5[2], c5[1]):+.6f}   理论 {phi0_th:+.6f}   差 {np.arctan2(-c5[2],c5[1])-phi0_th:+.6f}")
print(f"    delta = {c5[3]/c5[2]:+.5f} / {-c5[4]/c5[1]:+.5f}   理论 {delta_th:+.5f}")

print("\n[4] 若把 c1 贡献显式扣掉，看残差是否下降（c1 是否真的在数据里）")
jj, yy, tt = js, y, th
base = lambda jj_, tt_: np.vstack([np.ones_like(jj_), np.cos(tt_), np.sin(tt_)]).T
c3, *_ = np.linalg.lstsq(base(jj, tt), yy, rcond=None)
r_before = np.linalg.norm(yy - base(jj, tt)@c3)
M4 = np.vstack([np.ones_like(jj), np.cos(tt), np.sin(tt), np.cos(tt)/jj, np.sin(tt)/jj]).T
c5, *_ = np.linalg.lstsq(M4, yy, rcond=None)
r_after = np.linalg.norm(yy - M4@c5)
print(f"    无 1/j: 残差范数 {r_before:.4e}   含 1/j: {r_after:.4e}   降 {100*(1-r_after/r_before):.1f}%")
print(f"    拟合出的 delta={c5[3]/c5[2]:+.5f}，理论 {delta_th:+.5f}，"
      f"差 {c5[3]/c5[2]-delta_th:+.5f}（相当于 phi 在 j=8 偏 {abs(c5[3]/c5[2]-delta_th)/8:.5f} rad）")
# -*- coding: utf-8 -*-
"""M6d-18：把「a1/a0 = -1.288 vs c1 = 0.09」这笔 14 倍账查清。

判据很硬：拿同一个拟合器（M6d-15 的基与窗口）去拟合**模型自己的 G**。
  - 若 c1=0 的模型也给出 a1/a0 ≈ -1.288 ⇒ a1/a0 根本不是 c1，
    这 14 倍是"基里 cos/j 与 cos 近共线 + |cos| 尖点"的记账产物，不是物理债。
  - 若 c1=0 给 0、含 c1 给 -0.09 ⇒ a1/a0 确实是 c1，那才要查 14 倍从哪来。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = complex(d16["c10"]); c1g = complex(d16["c1g"])
P0 = abs(complex(d16["det0"])); Q0 = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float)
Ad = np.asarray(d["re"], float)+1j*np.asarray(d["im"], float)

def Gof(A, jj):
    psi = np.angle(A[0])
    return (A*np.exp(-1j*psi*jj)).real*jj**6

Gd = Gof(Ad, js)

def Amodel(jj, f=1.0):
    a = P0**-0.5*np.exp(-1j*Phi0)*(1+f*c10/np.asarray(jj, float))
    b = Q0**-0.5*np.exp(-1j*Phig)*(1+f*c1g/np.asarray(jj, float))*np.exp(1j*np.asarray(jj, float)*wS)
    return a+b

def build(w, x, K):
    cols = [np.ones_like(x)]
    c = np.cos(w*x); s = np.sin(w*x)
    for k in range(K+1):
        cols.append(c/x**k); cols.append(s/x**k)
    return np.vstack(cols).T

def fitbasis(g, K, w=omega, sel=None):
    x = js if sel is None else js[sel]; gg = g if sel is None else g[sel]
    B = build(w, x, K)
    sol, *_ = np.linalg.lstsq(B, gg, rcond=None)
    rms = np.sqrt(np.mean((gg-B@sol)**2))/np.sqrt(np.mean(gg**2))
    a0 = sol[1]
    out = {"rms": rms, "a0": a0}
    if K >= 1:
        out["a1/a0"] = sol[3]/a0; out["b1/a0"] = sol[4]/a0
    if K >= 2:
        out["a2/a0"] = sol[5]/a0; out["b2/a0"] = sol[6]/a0
    out["cond"] = np.linalg.cond(B)
    return out

print("[0] 三条曲线：data / model(c1=0) / model(c1 计算值)")
Gm0 = Gof(Amodel(js, 0.0), js)
Gm1 = Gof(Amodel(js, 1.0), js)
print("    |G| 量级 data %.3e  model0 %.3e  model1 %.3e" % (np.abs(Gd).max(), np.abs(Gm0).max(), np.abs(Gm1).max()))

print("\n[1] 同一个拟合器，K=1（只扣 1/j），窗口 j>=1 与 j>=6")
print("    数据源       窗口   K   rms       a1/a0      b1/a0     cond(B)")
for tag, g in (("data", Gd), ("model c1=0", Gm0), ("model c1=算", Gm1)):
    for j0 in (1, 6):
        sel = js >= j0
        for K in (1, 2):
            r = fitbasis(g, K, sel=sel)
            print(f"    {tag:12s} j>={j0:2d}  {K}  {r['rms']:.3e}  {r['a1/a0']:+.5f}  {r['b1/a0']:+.5f}  {r['cond']:8.1f}")

print("\n[2] K=6（高阶层，让 1/j 腿尽量不吸收尖点）")
for tag, g in (("data", Gd), ("model c1=0", Gm0), ("model c1=算", Gm1)):
    for j0 in (1, 6):
        r = fitbasis(g, 6, sel=(js >= j0))
        print(f"    {tag:12s} j>={j0:2d}  K=6  rms={r['rms']:.3e}  a1/a0={r['a1/a0']:+.5f}  b1/a0={r['b1/a0']:+.5f} cond={r['cond']:.1e}")

print("\n[3] 关键判别：把 c1 乘标度因子 f，看 a1/a0 如何随 f 变（K=1, j>=1）")
for f in (0.0, 0.5, 1.0, 2.0, 5.0, 14.0):
    g = Gof(Amodel(js, f), js)
    r = fitbasis(g, 1)
    print(f"    f={f:5.1f}: a1/a0={r['a1/a0']:+.5f}  b1/a0={r['b1/a0']:+.5f}  rms={r['rms']:.3e}")
print(f"    目标（数据）：a1/a0={fitbasis(Gd,1)['a1/a0']:+.5f}")

print("\n[4] 共线性诊断：cos/j 在 span{1, cos wj, sin wj} 上的投影残差占比")
x = js
B0 = build(omega, x, 0)
v = np.cos(omega*x)/x
proj, *_ = np.linalg.lstsq(B0, v, rcond=None)
print(f"    ||v||={np.linalg.norm(v):.3e}  投影后残差={np.linalg.norm(v-B0@proj):.3e}  占比 {np.linalg.norm(v-B0@proj)/np.linalg.norm(v):.4f}")
print("    （占比越小 ⇒ cos/j 几乎就是 1、cos、sin 的组合 ⇒ a1 越不可辨识）")
for j0 in (6, 8, 10):
    s2 = js >= j0; x2 = js[s2]; v2 = np.cos(omega*x2)/x2
    B2 = build(omega, x2, 0); p2, *_ = np.linalg.lstsq(B2, v2, rcond=None)
    print(f"    j>={j0}: 占比 {np.linalg.norm(v2-B2@p2)/np.linalg.norm(v2):.4f}")

print("\n[5] 直接量尖点深度（两模等幅的可测后果）")
print("    |A|j^6 序列：")
for i in range(len(js)):
    print(f"     j={int(js[i]):2d}  data {abs(Gd[i]):.4e}   model0 {abs(Gm0[i]):.4e}   model1 {abs(Gm1[i]):.4e}")
print("    数据 dip/peak: %.5f" % (np.abs(Gd).min()/np.abs(Gd).max()))
print("    model0 dip/peak: %.5f" % (np.abs(Gm0).min()/np.abs(Gm0).max()))
print("    model1 dip/peak: %.5f" % (np.abs(Gm1).min()/np.abs(Gm1).max()))
# -*- coding: utf-8 -*-
"""M6d-18b：补上 (2pi/j)^6 前因子后，同拟合器重跑。

正确结构：A(j) = (2pi/j)^6 [ a(1+c_a/j) + b(1+c_b/j) e^{i 2 omega j} ]
  ⇒ Y(j) := A(j) j^6 = (2pi)^6 [ a(1+c_a/j) + b(1+c_b/j) e^{i 2 omega j} ]   有界
  ⇒ G(j) := Re[Y e^{-i psi j}]，psi = arg A(1)
M6d-18 里模型漏了 (2pi/j)^6，|G| 随风长到 3e7，所以那张表的 model 行全部作废（本脚本取代它）。
"""
import numpy as np, os, cx_action as cx
ROOT = cx.sa.ROOT
d16 = np.load(os.path.join(ROOT, "output", "c1_nextorder.npz"))
c10 = complex(d16["c10"]); c1g = complex(d16["c1g"])
P0 = abs(complex(d16["det0"])); Q0 = abs(complex(d16["detg"]))
Phi0 = float(np.real(d16["Phi0"])); Phig = float(np.real(d16["Phig"])); wS = float(np.real(d16["ImS"]))
omega = wS/2.0

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); Ad = np.asarray(d["re"], float)+1j*np.asarray(d["im"], float)
Yd = Ad*js**6                      # 有界
psi_d = np.angle(Ad[0])
Gd = (Yd*np.exp(-1j*psi_d*js)).real

def Ymodel(jj, f=1.0):
    a = P0**-0.5*np.exp(-1j*Phi0)*(1+f*c10/jj)
    b = Q0**-0.5*np.exp(-1j*Phig)*(1+f*c1g/jj)*np.exp(1j*2*omega*jj)
    return a+b                      # (2pi)^6 是常数，不影响 a1/a0

def Gmodel(jj, f=1.0):
    Y = Ymodel(jj, f); psi = np.angle(Ymodel(np.array([1.0]), f)[0])
    return (Y*np.exp(-1j*psi*jj)).real

print("[0] 有界性检查")
print("    |Y_data| 范围 %.3e .. %.3e" % (np.abs(Yd).min(), np.abs(Yd).max()))
for f in (0.0, 1.0):
    Ym = Ymodel(js, f)
    print(f"    f={f}: |Y_model| 范围 {np.abs(Ym).min():.3e} .. {np.abs(Ym).max():.3e}   psi={np.angle(Ymodel(np.array([1.0]),f)[0]):+.6f}")

def build(w, x, K):
    cols = [np.ones_like(x)]; c = np.cos(w*x); s = np.sin(w*x)
    for k in range(K+1):
        cols += [c/x**k, s/x**k]
    return np.vstack(cols).T
def fb(g, K, j0):
    sel = js >= j0; B = build(omega, js[sel], K)
    sol, *_ = np.linalg.lstsq(B, g[sel], rcond=None)
    rms = np.linalg.norm(g[sel]-B@sol)/np.linalg.norm(g[sel])
    r = {"rms": rms, "a1/a0": sol[3]/sol[1], "b1/a0": sol[4]/sol[1]}
    if K >= 2: r["a2/a0"] = sol[5]/sol[1]; r["b2/a0"] = sol[6]/sol[1]
    return r

print("\n[1] 同拟合器（K=2）：data / model(f=0) / model(f=1)")
print("    源           j0   rms       a1/a0      b1/a0")
for tag, g in (("data", Gd), ("model f=0", Gmodel(js,0.0)), ("model f=1", Gmodel(js,1.0))):
    for j0 in (1, 6):
        r = fb(g, 2, j0)
        print(f"    {tag:12s} {j0:3d}  {r['rms']:.3e}  {r['a1/a0']:+.5f}  {r['b1/a0']:+.5f}")

print("\n[2] 直接看包络：|A|j^6 = (2pi)^6 |a+be^{i2wj}|，取每个周期的真峰（细查）")
jj = np.linspace(1, 20, 40001); Em = np.abs(Ymodel(jj, 0.0))
from scipy.signal import argrelextrema
import warnings; warnings.filterwarnings("ignore")
mx = argrelextrema(Em, np.greater)[0]
mn = argrelextrema(Em, np.less)[0]
print("    模型包络峰（(2pi)^6 归一前）：")
for i in mx[:8]:
    print(f"       j={jj[i]:.2f}  峰 {Em[i]:.4e}")
print("    模型包络谷：")
for i in mn[:6]:
    print(f"       j={jj[i]:.2f}  谷 {Em[i]:.4e}")
print("    峰/谷 = %.4f  （两模等幅 ⇒ 谷→0）" % (Em[mn[0]]/Em[mx[0]]))

print("\n[3] 数据侧：每个周期的真峰/真谷（三次样条在 |Y| 上）")
from scipy.interpolate import CubicSpline
cs = CubicSpline(js, np.abs(Yd))
tt = np.linspace(1, 20, 40001); yy = cs(tt)
mx2 = argrelextrema(yy, np.greater)[0]; mn2 = argrelextrema(yy, np.less)[0]
print("    数据峰：")
for i in mx2[:8]: print(f"       j={tt[i]:.2f}  峰 {yy[i]:.4e}")
print("    数据谷：")
for i in mn2[:8]: print(f"       j={tt[i]:.2f}  谷 {yy[i]:.4e}")

print("\n[4] 数据的峰序列是否随 j 掉？（1/j 包络斜率的直接读数）")
pk = [(tt[i], yy[i]) for i in mx2]
for a,b in zip(pk, pk[1:]):
    if b[1] > 0:
        pass
print("    峰列表： " + "  ".join(f"({j:.1f},{v:.3e})" for j,v in pk))
if len(pk) >= 3:
    lj = np.log([p[0] for p in pk]); lv = np.log([p[1] for p in pk])
    sl = np.polyfit(lj, lv, 1)[0]
    print(f"    幂律指数 fit: |Y|_peak ∝ j^{sl:+.3f}（=0 表示包络不随风漂）")
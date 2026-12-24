# -*- coding: utf-8 -*-
"""M6d-18c：包络峰序列的干净读数（避开尖点/样条伪影，只比光滑的峰）。

峰的可靠性：峰是光滑极值，三次样条穿过整数采样点即可定到 ~1%；
谷是线性尖点，同样方法必然高估，不能用（M6d-17c 已证）。
"""
import numpy as np
from scipy.interpolate import CubicSpline
d = np.load(r"H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz")
js = np.asarray(d["js"],float); A = np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
Y = np.abs(A)*js**6
cs = CubicSpline(js, Y)
tt = np.linspace(1.0, 20.0, 200001); yy = cs(tt)
# 找内部极大
pk=[]
for i in range(1,len(tt)-1):
    if yy[i]>yy[i-1] and yy[i]>yy[i+1]: pk.append((tt[i],yy[i]))
print("[1] 数据包络峰（三次样条，|A|j^6）")
for j,v in pk: print(f"    j={j:.2f}  {v:.5e}")

# 只用三个内部干净峰（丢掉 j<3 的边缘峰）
pk2=[(j,v) for j,v in pk if j>3.0]
print("\n[2] 三种包络律拟合（P_inf, 参数）")
jj=np.array([p[0] for p in pk2]); vv=np.array([p[1] for p in pk2])
def lsq(f, x0):
    from scipy.optimize import least_squares
    r=least_squares(lambda p: f(p,jj)-vv, x0)
    res=np.linalg.norm(f(r.x,jj)-vv)/np.linalg.norm(vv)
    return r.x,res
for name,f,x0 in (("1 - a/j", lambda p,x: p[0]*(1-p[1]/x), [9e-4,1.0]),
                  ("j^-delta",  lambda p,x: p[0]*x**(-p[1]), [9e-4,0.1]),
                  ("1 - a/j^2", lambda p,x: p[0]*(1-p[1]/x**2), [9e-4,10.0])):
    p,r=lsq(f,x0); print(f"    {name:10s}: P_inf={p[0]:.5e}  a/delta={p[1]:.4f}  相对残差 {r:.3e}")

# 理论（模型）在这些 j 的峰：|a|+|b|，且 c1 修正是解析的
P0=abs(complex(np.load(r"H:\lean\work\bh_entropy_benchmark\output\c1_nextorder.npz")["det0"]))**-0.5
Q0=abs(complex(np.load(r"H:\lean\work\bh_entropy_benchmark\output\c1_nextorder.npz")["detg"]))**-0.5
z=np.load(r"H:\lean\work\bh_entropy_benchmark\output\c1_nextorder.npz")
c10=complex(z["c10"]); c1g=complex(z["c1g"])
print("\n[3] 模型预言：峰 = |a(1+c_a/j)| + |b(1+c_b/j)|，只取模长修正（相位不改变峰）")
print("    j      数据峰        模型峰        deficit_data   deficit_model   倍数")
Pinf=None
for j,v in pk2:
    mp = P0*abs(1+c10/j) + Q0*abs(1+c1g/j)
    ds = np.abs(1+c10/j)  # 原点模长的相对偏移
    dg = np.abs(1+c1g/j)
    if Pinf is None: Pinf = (P0+Q0)*1.0
    # 数据相对其渐近值：用 [2] 里 1-a/j 的 P_inf
    print(f"    {j:5.2f}  {v:.5e}   {mp:.5e}")
print("\n[4] 把两边都归一化到同一渐近值（模型 P0+Q0 = %.6f）后比 deficit" % (P0+Q0))
p_inf=9.8e-4  # 由 [2] 得
for j,v in pk2:
    d_data = 1 - v/p_inf
    d_model = 1 - (P0*abs(1+c10/j)+Q0*abs(1+c1g/j))/(P0+Q0)
    print(f"    j={j:5.2f}: deficit 数据 {d_data:+.4f}   模型(含c1) {d_model:+.4f}   倍数 {d_data/d_model if abs(d_model)>1e-12 else np.nan:+.1f}")
print("\n[5] 量纲/约定自检：|A| 的对数斜率（看是否刚好 -6）")
m = js>=6
p = np.polyfit(np.log(js[m]), np.log(np.abs(A[m])), 1)
print(f"    log|A| vs log j（j>=6，20 点全用）：斜率 {p[0]:+.4f}   （预测 -6）")
print(f"    若斜率偏差全部来自 (2pi/j)^p 的 p：p_eff = {-p[0]:.4f}")
# -*- coding: utf-8 -*-
"""M6d-28  群形式积分的 1/j 系数：其实早就有了（cx_action 的 12 维 Hessian）
核对 det(-2 hess) 在原点、并算 a_pref
"""
import numpy as np, sys, os
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark\c_ext")
import cx_action as cx
d=np.load(r"H:\lean\work\bh_entropy_benchmark\output\c1_nextorder.npz")
print("npz 键:", list(d.keys()))
det0=complex(d["det0"]); detg=complex(d["detg"]); Phi0=float(np.real(d["Phi0"])); Phig=float(np.real(d["Phig"]))
ImS=float(np.real(d["ImS"])); c10=complex(d["c10"]); c1g=complex(d["c1g"])
print(f"  存档: det0={det0:.6f}  detg={detg:.6f}")
print(f"        Phi0={Phi0:+.9f}  Phig={Phig:+.9f}  ImS={ImS:.12f}")
print(f"        c10={c10:+.6f}  c1g={c1g:+.6f}")

print("\n[自检] 原点处用 cx.hess_at 重算 det(-2 hess)")
m0=np.zeros(12, dtype=complex)
H=cx.hess_at(m0)   # M6d-36: h 取默认 1e-4；h=1e-6 即使中心差分仍有 1.4e-3 舍入误差
val=np.linalg.det(-2.0*H)
print(f"  det(-2*hess_at(0)) = {val:+.6f}   模 = {abs(val):.9f}   辐角 = {np.angle(val):+.9f}")
print(f"  存档 det0 模 = {abs(det0):.9f}  (相对差 {abs(abs(val)-abs(det0))/abs(det0):.2e})")

print("\n[1/j 系数]  两鞍贡献的包络  P = P_inf (1 + a_pref/j)")
aa=1.0/np.sqrt(abs(det0)); bb=1.0/np.sqrt(abs(detg))
a_pref = (aa*np.real(c10)+bb*np.real(c1g))/(aa+bb)
print(f"  |a|=1/sqrt|det0| = {aa:.6f}   |b|=1/sqrt|detg| = {bb:.6f}")
print(f"  Re c10 = {np.real(c10):+.6f}   Re c1g = {np.real(c1g):+.6f}")
print(f"  a_pref = {a_pref:+.6f}")
print(f"\n  对比拟合值 a_fit = 1.1543 (+-0.25)   比值 = {1.1543/a_pref:.1f}")
print(f"  对比 2/sqrt3     = {2/np.sqrt(3):.6f}      比值 = {2/np.sqrt(3)/a_pref:.1f}")
print(f"  -> 前因子层只解释 {100*a_pref/1.1543:.2f}% 的 a")
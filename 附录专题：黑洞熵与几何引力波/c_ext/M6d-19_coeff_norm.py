# -*- coding: utf-8 -*-
"""M6d-19 系数层的 j 依赖：N(j)=sum_k |c_k|^2 的幂与 1/j 残差（单节点，j=1..8）"""
import os, numpy as np, importlib.util
HERE = r"H:\lean\work\bh_entropy_benchmark"
def load(n,f):
    s=importlib.util.spec_from_file_location(n,os.path.join(HERE,f))
    m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
cv=load("cv","coherent_vertex.py"); ci=cv.ci; geom=cv.geom
pts=geom.regular_4simplex(1.0)
def nl(a):
    nrm=cv.node_face_normals(pts,a); others=[b for b in range(5) if b!=a]
    return [ci.vec_to_angles(nrm[b]) for b in others]

# 对称性检验：j=2 时 node0 与 node1 的 |c| 是否同分布
c0=ci.analytic_coefficients([2.0]*4,nl(0)); c1=ci.analytic_coefficients([2.0]*4,nl(1))
v0=np.array([abs(c0[k]) for k in sorted(c0)]); v1=np.array([abs(c1[k]) for k in sorted(c1)])
print(f"对称性检验 j=2: max| |c0|-|c1| | = {np.max(np.abs(v0-v1)):.3e},  norm0={np.linalg.norm(v0):.8f}, norm1={np.linalg.norm(v1):.8f}")

print(f"\n{'j':>3} {'N=sum|c|^2':>14} {'N*j^1.5':>11} {'1-N/Nasy':>11} {'j*(that)':>10} {'c(k=j)':>12} {'|c(k=j)|^2/N':>12}")
rows=[]
for j in [1,2,3,4,5,6,7,8]:
    c=ci.analytic_coefficients([float(j)]*4,nl(0))
    ks=np.array(sorted(c)); cs=np.array([c[k] for k in ks])
    N=float(np.sum(np.abs(cs)**2))
    Nasy=0.125*j**-1.5
    d1=1-N/Nasy
    cj=c.get(float(j),0.0)
    rows.append((j,N))
    print(f"{j:3d} {N:14.10f} {N*j**1.5:11.6f} {d1:11.6f} {j*d1:10.4f} {cj:+12.6e} {abs(cj)**2/N:12.4f}")

# 拟合 N = a*j^-1.5 * (1 - c/j + d/j^2)
import itertools
from numpy.linalg import lstsq
js=np.array([r[0] for r in rows],float); Ns=np.array([r[1] for r in rows])
for lo in [1,2,3]:
    m=js>=lo
    X=np.vstack([js[m]**-1.5, -js[m]**-2.5, js[m]**-3.5]).T
    sol,res,*_=lstsq(X,Ns[m],rcond=None)
    pred=X@sol
    print(f"\n[拟合 j>={lo}]  N = {sol[0]:.6f} j^-1.5 + {sol[1]:.6f} j^-2.5 + {sol[2]:.6f} j^-3.5")
    print(f"           a={sol[0]:.6f}  c={sol[1]/sol[0]:+.5f}  d={sol[2]/sol[0]:+.5f}   max相对残差={np.max(np.abs(pred/Ns[m]-1)):.2e}")
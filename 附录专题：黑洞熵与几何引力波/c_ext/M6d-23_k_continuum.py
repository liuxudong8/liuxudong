# -*- coding: utf-8 -*-
"""M6d-23  内面标签 k5 的微观→宏观字典
=====================================================================
问题：sum_{k5} v(k5) 要在大 j 读常数，必须先把离散的 k5 连续化。
本条只查一件最便宜、也最基础的事：

  (1) 相干态在 k5 上的分布 |c5(k)|^2 的中心 k* 和宽度 sigma 如何随 j 标度？
  (2) 若 sigma^2 prop j，则 Poisson 别名修正 ~ exp(-2 pi^2 sigma^2) 随 j 指数小，
      离散求和可用积分替代且是"指数好"，不是"近似"。

几何预言（regular 四面体、四面积相等）：
  面积矢量 A_a = sqrt(j(j+1)) n_a, sum A_a = 0, 任意两法向夹角 arccos(-1/3)
  =>  |A_1+A_2| = sqrt(j(j+1)) * |n_1+n_2| = sqrt(j(j+1)) * 2/sqrt3
  而  |A_1+A_2| = sqrt(k(k+1))      （k 是 (12)(34) 配对的中间自旋）
  =>  k(k+1) = (4/3) j(j+1)                    ← 精确式 (F3)
  =>  k+1/2 = (2/sqrt3)(j+1/2) (领头)          ← (F2)
"""
import numpy as np, importlib.util, os, sys
HERE = r"H:\lean\work\bh_entropy_benchmark"
if HERE not in sys.path: sys.path.insert(0, HERE)
def load(n, f):
    s = importlib.util.spec_from_file_location(n, os.path.join(HERE, f))
    m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
ci = load("ci", "coherent_intertwiner.py"); geom = load("geom", "simplex_geometry.py")
cv = load("cv", "coherent_vertex.py")

def dist(j):
    """节点 5（0-based 4）的相干系数分布"""
    pts = geom.regular_4simplex(1.0)
    nrm = cv.node_face_normals(pts, 4)
    others = [b for b in range(5) if b != 4]
    c = ci.analytic_coefficients([float(j)]*4, [ci.vec_to_angles(nrm[b]) for b in others])
    ks = np.array(sorted(k for k in c if abs(c[k]) > 1e-14))
    w  = np.array([abs(c[k])**2 for k in ks])
    return ks, w/w.sum(), c

def moments(ks, p):
    m1 = (p*ks).sum(); m2 = (p*ks*ks).sum()
    return m1, np.sqrt(max(m2-m1*m1, 0.0))

rows=[]
for j in [float(x) for x in (sys.argv[1:] or ['1','2','3','4'])]:
    ks, p, c = dist(j)
    m, s = moments(ks, p)
    kpk = m + 0.5
    F2 = (2/np.sqrt(3))*(j+0.5)
    # F3 精确解
    F3 = np.sqrt((4/3)*j*(j+1) + 0.25)          # = k+1/2
    kb  = ks[np.argmax(p)] + 0.5
    print(f"j={j:4.1f}  k+1/2: 均值={kpk:7.4f}  峰={kb:6.1f}  |  F2={F2:7.4f}  F3={F3:7.4f}"
          f"  |  偏差(均值-F3)={kpk-F3:+7.4f}  |  sigma_k={s:6.4f}  sigma^2/j={s*s/j:6.4f}"
          f"  |  k 个数={len(ks)}  max p={p.max():.3f}")
    rows.append((j, m, s, F2, F3, kb, p.max()))

rows=np.array(rows); j=rows[:,0]
print("\n-- 标度拟合 --")
if len(j) >= 3:
    A = np.vstack([j, np.ones_like(j)]).T
    sol, *_ = np.linalg.lstsq(A, rows[:,2]**2, rcond=None)
    print(f"  sigma^2 = {sol[0]:.5f} j + {sol[1]:+.5f}      （若斜率 O(1) 则 ansatz 成立）")
    sol2, *_ = np.linalg.lstsq(A, rows[:,1]+0.5, rcond=None)
    print(f"  k+1/2   = {sol2[0]:.5f} j + {sol2[1]:+.5f}      （几何预言 2/sqrt3 = {2/np.sqrt(3):.6f}, 截距 1/sqrt3 = {1/np.sqrt(3):.6f}）")
    for m in (1,):
        aa = (2/np.sqrt(3))*(j+0.5)
        print(f"  F2 逐点相对偏差: " + "  ".join(f"{100*(rows[i,1]+0.5-aa[i])/aa[i]:+.2f}%" for i in range(len(j))))
print("\n-- 别名抑制 exp(-2 pi^2 sigma^2) --")
for r in rows:
    print(f"  j={r[0]:4.1f}  sigma^2={r[2]**2:7.4f}  exp(-2pi^2 sigma^2)={np.exp(-2*np.pi**2*r[2]**2):.3e}")
np.savez(os.path.join(HERE,"output","k_continuum.npz"), rows=rows)
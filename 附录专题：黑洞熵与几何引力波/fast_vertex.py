# -*- coding: utf-8 -*-
"""
fast_vertex  —— 相干顶点的可复用快路径（float 闭式 small_d + 可选 15j 引擎）
==========================================================================
三件东西：
  node_amps(face_j)      五节点的振幅向量（small_d_fast，缓存 d 矩阵）
  coeffs_fast(...)       与 ci.analytic_coefficients 逐运算次序相同的快版
  vertex_from(...)       5 重求和，engine='n15' 或 'raw'（raw 需乘 sqrt(prod(2k+1))）

与 sympy 版的一致性：J=1..8 顶点 |A| 相对差 <= 1.6e-15，j=7 逐位相同。
"""
import os
import sys
import itertools
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import coherent_intertwiner as ci
import dense_lambda_run as dlr
import small_d_fast as sdf

fj, geom, eng = dlr.fj, dlr.geom, dlr.eng
cv = dlr.__dict__["cv"]

_spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "wigner_15j_fast.py"))
wf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(wf)


def node_amps(face_j):
    """五节点的振幅向量（快版），以及每节点的 (j_list, n_list)。"""
    pts = geom.regular_4simplex(1.0)
    amps, jl, nl = [], [], []
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        j_list = [face_j] * 4
        amps.append([sdf.coherent_amp(j, n) for j, n in zip(j_list, n_list)])
        jl.append(j_list)
        nl.append(n_list)
    return amps, jl, nl


def coeffs_fast(face_j, amps, jl, nl):
    """与 ci.analytic_coefficients 完全相同的循环与求和次序，只换振幅来源。"""
    out = []
    for node in range(5):
        j_list, A = jl[node], amps[node]
        off = [int(j) for j in j_list]
        coeffs = {}
        for k in fj.spin_values(2 * j_list[0]):
            s = 0.0
            for q in fj.mvals(k):
                left = 0.0
                for m1 in fj.mvals(j_list[0]):
                    for m2 in fj.mvals(j_list[1]):
                        c12 = fj.cg(j_list[0], m1, j_list[1], m2, k, q)
                        if c12:
                            left += (c12 * A[0][int(m1 + off[0])]
                                     * A[1][int(m2 + off[1])])
                right = 0.0
                for m3 in fj.mvals(j_list[2]):
                    for m4 in fj.mvals(j_list[3]):
                        c34 = fj.cg(j_list[2], m3, j_list[3], m4, k, -q)
                        if c34:
                            right += (c34 * A[2][int(m3 + off[2])]
                                      * A[3][int(m4 + off[3])])
                sg = 1.0 if int(round(2 * (k - q))) % 4 == 0 else -1.0
                s += sg * left * right
            coeffs[k] = s / np.sqrt(2 * k + 1)
        out.append(coeffs)
    return out


def select_labels(coeffs, ncut=None, floor=1e-12):
    """标签集：默认只按 |c|>floor；给 ncut 时再按 |k-k*|<=ncut*sqrt(lam/3) 截。"""
    out = []
    for c in coeffs:
        ks = [k for k in c if abs(c[k]) > floor]
        if ncut is not None:
            kc = max(c, key=lambda k: abs(c[k]))
            sig = np.sqrt(max(kc, 1.0) / 3.0)
            ks = [k for k in ks if abs(k - kc) <= ncut * sig]
        out.append(sorted(ks))
    return out


def vertex_from(coeffs, face_j, engine="raw", labels=None):
    ks = labels if labels is not None else select_labels(coeffs)
    es = {e: face_j for e in fj.EDGES}
    tot = 0.0 + 0.0j
    n = 0
    for combo in itertools.product(*ks):
        nk = {a + 1: combo[a] for a in range(5)}
        cp = 1.0
        for a in range(5):
            cp *= coeffs[a][combo[a]]
        if engine == "n15":
            tot += cp * eng.n15(es, nk)
        else:
            sp = np.sqrt(np.prod([2 * k + 1 for k in combo]))
            tot += cp * sp * wf.fast_15j_raw(es, nk)
        n += 1
    return tot, n, [len(x) for x in ks]


def amplitude(face_j, engine="raw", ncut=None):
    """一步到位：返回 (A, 组合数, 每节点标签数, 系数耗时, 求和耗时)。"""
    import time
    t0 = time.perf_counter()
    amps, jl, nl = node_amps(float(face_j))
    co = coeffs_fast(float(face_j), amps, jl, nl)
    t_c = time.perf_counter() - t0
    labs = select_labels(co, ncut)
    A, n, sizes = vertex_from(co, float(face_j), engine, labs)
    return A, n, sizes, t_c, time.perf_counter() - t0 - t_c


if __name__ == "__main__":
    for j in (1, 2, 3):
        A, n, sizes, tc, ts = amplitude(j)
        print(f"j={j}: |A|={abs(A):.6e} 组合 {n} 标签 {sizes} "
              f"系数 {tc:.2f}s 求和 {ts:.2f}s")
# -*- coding: utf-8 -*-
"""最小裁决实验（一锤定音）。

系数：正确 d（wn，不转置）+ 数值 CG（wig3jj）得到精确归一基系数 a_k=<e_k|t>。
同一组 combo、同一份 C 的 A4，一次枚举同时累加三个口径：
  A 口径：无因子 + 归一基 a         —— 错误地把 A4 当归一基矩阵元
  B 口径：sqrt(prod d) + 归一基 a    —— dense / coherent_vertex_c 现口径
  C 口径：无因子 + 4jm 基 c=sqrt(d)a —— 15j 符号的定义口径
代数上 B == C 恒等（prod c = sqrt(prod d) prod a），数值应机器精度闭合。

两条不依赖论文的硬校验：
  (i)  a_k 对显式归一 intertwiner e_k（sympy CG 独立构造）与 t 的直接内积，
       两条独立 CG 路线应 ~1e-15 闭合，钉死系数本身正确。
  (ii) |B-C| 相对偏差 ~ 1e-15，钉死 sqrt(prod d) 是基变换而非任意添加。

注：4 腿相干态直积 t 不是 SU(2) 单态，sum_k |a_k|^2 = ||P_singlet t||^2 < 1
是正常的（j=1 时精确为 8/81），不能拿它当归一性判据。
"""
import os
import sys
import math
import itertools
import importlib.util

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import j15core_ext as ext
from corrected_vertex import correct_coefficients, correct_component

lib, ffi = ext.lib, ext.ffi
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)


def load(name, fname):
    s = importlib.util.spec_from_file_location(name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
geom = cv.geom
fj = load("fj", "fifteen_j_4simplex.py")

lib.wig_table_init(400, 9)
lib.wig_temp_init(400)


def node_data(face_j, a):
    pts = geom.regular_4simplex(1.0)
    normals = cv.node_face_normals(pts, a)
    others = [b for b in range(5) if b != a]
    n_list = [cv.ci.vec_to_angles(normals[b]) for b in others]
    a_k = correct_coefficients(face_j, n_list)           # 路线1：wig3jj CG
    ks = [k for k in a_k if abs(a_k[k]) > 1e-12]

    # 硬校验(i)：路线2 显式 e_k（sympy CG）与 t 的直接内积
    comp_vecs = [np.array([correct_component(face_j, n_list[i], m)
                           for m in fj.mvals(face_j)])
                 for i in range(4)]
    t_flat = comp_vecs[0]
    for v in comp_vecs[1:]:
        t_flat = np.multiply.outer(t_flat, v)
    t_flat = t_flat.flatten()
    edge = {e: face_j for e in fj.EDGES}
    legs = fj.NODE_LEGS[a + 1]
    gap = 0.0
    for k in ks:
        e_tensor = fj.normalized_intertwiner(edge, legs, k).flatten()
        direct = complex(np.vdot(e_tensor, t_flat))
        gap = max(gap, abs(a_k[k] - direct))
    return ks, a_k, gap


def run(face_j):
    data = [node_data(face_j, a) for a in range(5)]
    coef_gap = max(d[2] for d in data)
    two_face = int(2 * face_j)
    v_a = v_b = v_c = 0.0 + 0j
    n_combo = 0
    for combo in itertools.product(*[d[0] for d in data]):
        edges = ffi.new("int[10]", [two_face] * 10)
        ks = ffi.new("int[5]", [int(2 * combo[a]) for a in range(5)])
        a4 = lib.j15_irreducible(edges, ks)
        sum_two = 10 * two_face + sum(int(2 * combo[a]) for a in range(5))
        g = -1.0 if (sum_two // 2) & 1 else 1.0
        f = a4 * g

        prod_a = np.prod([data[a][1][combo[a]] for a in range(5)])
        dims = [2 * combo[a] + 1 for a in range(5)]
        nf = math.sqrt(np.prod(dims))
        prod_c = np.prod([math.sqrt(dims[a]) * data[a][1][combo[a]]
                          for a in range(5)])

        v_a += prod_a * f          # A：无因子 + 归一基
        v_b += prod_a * nf * f     # B：sqrt(prod d) + 归一基
        v_c += prod_c * f          # C：无因子 + 4jm 基
        n_combo += 1
    return v_a, v_b, v_c, coef_gap, n_combo


if __name__ == "__main__":
    K = 9.35211e-4
    om = 10 * np.arccos(-0.25)
    ph = 0.324306
    print("硬校验(i)  a_k 对显式 e_k 直接内积（两条独立 CG 路线）")
    for j in (1, 2, 3, 4, 5):
        va, vb, vc, coef_gap, ncombo = run(float(j))
        analytic = K * np.cos(om * j + ph)
        bc_gap = abs(vb - vc) / max(abs(vb), 1e-300)
        print(f"\n--- j={j}  combos={ncombo}")
        print(f"  硬校验(i) max|a_k - <e_k|t>| = {coef_gap:.2e}")
        print(f"  A 无因子(归一基) : Re={va.real:+.4e}  j^6比={va.real*j**6/analytic:+.4f}")
        print(f"  B sqrt(prod d)  : Re={vb.real:+.4e}  j^6比={vb.real*j**6/analytic:+.4f}")
        print(f"  C 4jm基 c       : Re={vc.real:+.4e}  j^6比={vc.real*j**6/analytic:+.4f}")
        print(f"  硬校验(ii) |B-C|/|B| = {bc_gap:.2e}")

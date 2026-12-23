# -*- coding: utf-8 -*-
"""决定性实验：仅把相干分量从 ci 的 d^T 口径换成正确 d（标准 Perelomov
D(α,β,0)|j,j⟩ 最高权列），CG 收缩结构与 C 的 15j 完全不变，看振幅比。"""
import os
import sys
import itertools
import importlib.util

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import j15core_ext as ext
import wigner_d_num as wn
from coherent_intertwiner_num import cg_num

lib, ffi = ext.lib, ext.ffi
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)


def load(name, fname):
    s = importlib.util.spec_from_file_location(
        name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
geom = cv.geom
fj = load("fj", "fifteen_j_4simplex.py")

lib.wig_table_init(400, 9)
lib.wig_temp_init(400)


def correct_component(j, n, m):
    """正确 Perelomov：e^{-imα} d_{m,j}(β)，wn 升序最高权列。"""
    alpha, beta = n
    d = wn.wigner_d(int(j), beta)
    return np.exp(-1j * m * alpha) * d[int(m + j), int(2 * j)]


def correct_coefficients(j, n_list):
    coeffs = {}
    j_list = [j] * 4
    for k in fj.spin_values(2 * j):
        s = 0.0
        for q in fj.mvals(k):
            left = 0.0
            for m1 in fj.mvals(j):
                for m2 in fj.mvals(j):
                    c12 = cg_num(j, m1, j, m2, k, q)
                    if c12:
                        left += c12 * correct_component(j, n_list[0], m1) \
                            * correct_component(j, n_list[1], m2)
            right = 0.0
            for m3 in fj.mvals(j):
                for m4 in fj.mvals(j):
                    c34 = cg_num(j, m3, j, m4, k, -q)
                    if c34:
                        right += c34 * correct_component(j, n_list[2], m3) \
                            * correct_component(j, n_list[3], m4)
            s += (-1) ** (k - q) * left * right
        coeffs[k] = s / np.sqrt(2 * k + 1)
    return coeffs


def corrected_vertex(face_j):
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [cv.ci.vec_to_angles(normals[b]) for b in others]
        coeffs = correct_coefficients(face_j, n_list)
        node_ks[a] = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_coeffs[a] = coeffs
    two_face = int(2 * face_j)
    total = 0.0 + 0j
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        edges = ffi.new("int[10]", [two_face] * 10)
        ks = ffi.new("int[5]", [int(2 * combo[a]) for a in range(5)])
        A4 = lib.j15_irreducible(edges, ks)
        sum_two = 10 * two_face + sum(int(2 * combo[a]) for a in range(5))
        g = -1.0 if (sum_two // 2) & 1 else 1.0
        F = A4 * g
        nf = np.sqrt(np.prod([2 * combo[a] + 1 for a in range(5)]))
        cprod = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        total += cprod * nf * F
    return total


if __name__ == "__main__":
    K = 9.35211e-4
    om = 10 * np.arccos(-0.25)
    ph = 0.324306
    for j in (3, 4, 5):
        A = corrected_vertex(float(j))
        a = K * np.cos(om * j + ph)
        print(f"j={j}: 正确d口径 Re={A.real:+.4e} 比值={A.real*j**6/a:.4f}")

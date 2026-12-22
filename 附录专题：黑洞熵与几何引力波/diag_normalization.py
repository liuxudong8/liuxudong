# -*- coding: utf-8 -*-
"""
归一化诊断：三种权重（无 d / ∏d / √∏d）下的相干顶点 λ^6 平台。
d_{i_a}=2i_a+1。1708 图1 等边形 λ^6 平台 ~1e-3（峰值）。
"""
import os
import itertools
import numpy as np
import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
cv = load("cv", os.path.join(HERE, "coherent_vertex.py"))
fj = cv.fj
fast = cv.fast
ci = cv.ci
geom = cv.geom


def node_data(face_j):
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients([face_j] * 4, n_list)
        ks = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_ks[a] = ks
        node_coeffs[a] = coeffs
    return node_ks, node_coeffs


def vertex(face_j, mode):
    node_ks, node_coeffs = node_data(face_j)
    total = 0.0 + 0.0j
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a + 1: combo[a] for a in range(5)}
        edge_spins = {e: face_j for e in fj.EDGES}
        s15 = fast.fast_15j_raw(edge_spins, nk)
        cprod = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        dprod = np.prod([2 * combo[a] + 1 for a in range(5)])
        if mode == "none":
            w = 1.0
        elif mode == "d":
            w = dprod
        elif mode == "sqrt_d":
            w = np.sqrt(dprod)
        total += cprod * s15 * w
    return total


print(f"{'j':>3} | {'无d: A*j^6':>14} | {'∏d: A*j^6':>14} | {'√∏d: A*j^6':>14}")
for j in (1, 2, 3, 4, 5, 6):
    r = {}
    for mode in ("none", "d", "sqrt_d"):
        A = vertex(j, mode)
        r[mode] = A * j ** 6
    print(f"{j:>3} | {r['none'].real:>+14.3e} | {r['d'].real:>+14.3e} "
          f"| {r['sqrt_d'].real:>+14.3e}")

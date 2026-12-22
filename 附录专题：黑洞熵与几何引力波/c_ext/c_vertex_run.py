# -*- coding: utf-8 -*-
"""C 扩展驱动相干顶点：补偿 A4 全局 sign 还原 F，验证与 dense 完全一致。"""
import os
import sys
import time
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import j15core_ext as ext
lib, ffi = ext.lib, ext.ffi

ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import importlib.util


def load(name, fname):
    s = importlib.util.spec_from_file_location(
        name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
ci = cv.ci
geom = cv.geom

lib.wig_table_init(400, 9)
lib.wig_temp_init(400)


def node_data(face_j):
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients([face_j] * 4, n_list)
        node_ks[a] = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_coeffs[a] = coeffs
    return node_ks, node_coeffs


def c_vertex(face_j):
    node_ks, node_coeffs = node_data(face_j)
    two_face = int(2 * face_j)
    total = 0.0 + 0.0j
    n = 0
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        edges = ffi.new("int[10]", [two_face] * 10)
        ks = ffi.new("int[5]", [int(2 * combo[a]) for a in range(5)])
        A4 = lib.j15_irreducible(edges, ks)
        # 还原 F：F = A4 × (-1)^(Σl+Σk)，2j 口径
        sum_two = 10 * two_face + sum(int(2 * combo[a]) for a in range(5) )
        g = -1.0 if (sum_two // 2) & 1 else 1.0
        F = A4 * g
        nf = np.sqrt(np.prod([2 * combo[a] + 1 for a in range(5)]))
        cprod = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        total += cprod * nf * F
        n += 1
    return total, n


if __name__ == "__main__":
    d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
    dense = {int(j): (r, im) for j, r, im in zip(d["js"], d["re"], d["im"])}
    for j in (1, 2, 3, 4):
        t0 = time.perf_counter()
        A, n = c_vertex(float(j))
        dt = time.perf_counter() - t0
        r0, i0 = dense[j]
        print(f"j={j}: C Re={A.real:+.4e} dense Re={r0:+.4e} "
              f"偏差={abs(A.real-r0):.2e} combo={n} {dt*1000:.0f}ms")

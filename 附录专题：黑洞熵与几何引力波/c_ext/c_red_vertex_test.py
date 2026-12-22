# -*- coding: utf-8 -*-
"""可约基整顶点 coherent_vertex_reducible_c 对拍 dense + 计时。"""
import os
import sys
import time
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


def coeff_arrays(face_j):
    pts = geom.regular_4simplex(1.0)
    nlab = 2 * face_j + 1
    cre = np.zeros((5, nlab))
    cim = np.zeros((5, nlab))
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients([float(face_j)] * 4, n_list)
        for k in range(nlab):
            v = coeffs.get(float(k), 0)
            cre[a, k] = complex(v).real
            cim[a, k] = complex(v).imag
    return cre, cim


def run(face_j):
    cre, cim = coeff_arrays(face_j)
    nlab = 2 * face_j + 1
    c_re = ffi.new("double[]", list(cre.flatten()))
    c_im = ffi.new("double[]", list(cim.flatten()))
    o_re = ffi.new("double*")
    o_im = ffi.new("double*")
    t0 = time.perf_counter()
    lib.coherent_vertex_reducible_c(int(2 * face_j), nlab,
                                   c_re, c_im, o_re, o_im)
    dt = time.perf_counter() - t0
    return o_re[0], o_im[0], dt


if __name__ == "__main__":
    d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
    dense = {int(j): (r, im) for j, r, im in zip(d["js"], d["re"], d["im"])}
    for j in (1, 2, 3, 4):
        r, im, dt = run(j)
        r0, i0 = dense[j]
        print(f"j={j}: 可约C Re={r:+.4e} dense Re={r0:+.4e} "
              f"偏差={abs(r-r0):.2e} 耗时{dt*1000:.1f}ms")

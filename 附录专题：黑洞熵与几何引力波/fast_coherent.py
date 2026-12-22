# -*- coding: utf-8 -*-
"""向量化相干 intertwinner 系数（einsum 收缩磁指标），与解析版对拍。"""
import os
import numpy as np
import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))
ci = load("ci", os.path.join(HERE, "coherent_intertwiner.py"))


def fast_coefficients(j_list, n_list):
    """向量化 c(i)，返回 dict i -> 复系数。"""
    j1, j2, j3, j4 = j_list
    a1 = np.array([ci.coherent_component(j1, n_list[0], m)
                   for m in fj.mvals(j1)], complex)
    a2 = np.array([ci.coherent_component(j2, n_list[1], m)
                   for m in fj.mvals(j2)], complex)
    a3 = np.array([ci.coherent_component(j3, n_list[2], m)
                   for m in fj.mvals(j3)], complex)
    a4 = np.array([ci.coherent_component(j4, n_list[3], m)
                   for m in fj.mvals(j4)], complex)

    out = {}
    for i in fj.spin_values(j1 + j2):
        qs = fj.mvals(i)
        # CG12[q,m1,m2]，CG34[q,m3,m4]
        CG12 = np.zeros((len(qs), len(a1), len(a2)))
        CG34 = np.zeros((len(qs), len(a3), len(a4)))
        for qi, q in enumerate(qs):
            for x, m1 in enumerate(fj.mvals(j1)):
                for y, m2 in enumerate(fj.mvals(j2)):
                    CG12[qi, x, y] = fj.cg(j1, m1, j2, m2, i, q)
            for x, m3 in enumerate(fj.mvals(j3)):
                for y, m4 in enumerate(fj.mvals(j4)):
                    CG34[qi, x, y] = fj.cg(j3, m3, j4, m4, i, -q)
        L = np.einsum("qab,a,b->q", CG12, a1, a2)
        R = np.einsum("qcd,c,d->q", CG34, a3, a4)
        signs = np.array([(-1) ** (i - q) for q in qs])
        out[i] = np.sum(signs * L * R) / np.sqrt(2 * i + 1)
    return out


if __name__ == "__main__":
    import time
    n_list = [ci.vec_to_angles(n) for n in ci.tetra_normals()]
    for j in (2, 4):
        jl = [float(j)] * 4
        t0 = time.time()
        f = fast_coefficients(jl, n_list)
        t1 = time.time()
        a = ci.analytic_coefficients(jl, n_list)
        worst = max(abs(f[i] - a[i]) / max(abs(a[i]), 1e-12)
                    for i in f)
        print(f"j={j}: 向量化耗时{t1-t0:.2f}s，对解析版最大相对差={worst:.2e}")

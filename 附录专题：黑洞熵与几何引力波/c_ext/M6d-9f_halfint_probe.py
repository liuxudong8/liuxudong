# -*- coding: utf-8 -*-
"""半整数自旋可用性测试：j=1.0 与 j=1.5 能否算、量级是否连贯。"""
import os, sys, time, importlib.util
import numpy as np

HERE = r"H:\lean\work\bh_entropy_benchmark"
def load(name, fname):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fname))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

cv = load("cv", "coherent_vertex.py")
eng = load("eng", "wigxjpf_engine.py")
ci = cv.ci; geom = cv.geom; fj = cv.fj

def node_data(face_j):
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients([face_j]*4, n_list)
        node_ks[a] = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_coeffs[a] = coeffs
    return node_ks, node_coeffs

def amp(face_j):
    node_ks, node_coeffs = node_data(face_j)
    nks_all = [len(node_ks[a]) for a in range(5)]
    import itertools
    tot = 0.0+0.0j; n = 0
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a+1: combo[a] for a in range(5)}
        edge = {e: face_j for e in fj.EDGES}
        cp = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        tot += cp*eng.n15(edge, nk); n += 1
    return tot, n, nks_all

for j in [1.0, 1.5]:
    t0 = time.perf_counter()
    try:
        A, n, ks = amp(j)
        print("j=%.1f  |A|=%.6e  arg=%+.6f  combos=%d  ks=%s  用时 %.1fs"
              % (j, abs(A), np.angle(A), n, ks, time.perf_counter()-t0))
    except Exception as e:
        print("j=%.1f  失败: %s: %s" % (j, type(e).__name__, e))

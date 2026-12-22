# -*- coding: utf-8 -*-
"""
快速相干顶点 λ 序列（wigxjpf 引擎，归一化 15j_N）
================================================
A_v(j) = Σ_{i_1..i_5} (∏ c_{i_a}) · 15j_N，15j_N 由 wigxjpf 引擎给出。
逐整数面自旋 j 计算，断点存 npz，可后台续跑。
"""
import os
import time
import itertools
import numpy as np
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, fname):
    spec = importlib.util.spec_from_file_location(
        name, os.path.join(HERE, fname))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
eng = load("eng", "wigxjpf_engine.py")
ci = cv.ci
geom = cv.geom
fj = cv.fj

OUT = os.path.join(HERE, "output", "dense_lambda_run.npz")
JMAX = 12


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


def coherent_vertex(face_j, verbose=False):
    node_ks, node_coeffs = node_data(face_j)
    total = 0.0 + 0.0j
    n = 0
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a + 1: combo[a] for a in range(5)}
        edge_spins = {e: face_j for e in fj.EDGES}
        cprod = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        total += cprod * eng.n15(edge_spins, nk)
        n += 1
    if verbose:
        print(f"  combo 数 {n}")
    return total


def main():
    js, re, im, ts = [], [], [], []
    if os.path.exists(OUT):
        d = np.load(OUT)
        js, re, im, ts = list(d["js"]), list(d["re"]), list(d["im"]), \
            list(d["ts"])
    done = set(int(x) for x in js)
    for j in range(1, JMAX + 1):
        if j in done:
            continue
        t0 = time.perf_counter()
        A = coherent_vertex(j)
        dt = time.perf_counter() - t0
        js.append(j)
        re.append(A.real)
        im.append(A.imag)
        ts.append(dt)
        np.savez(OUT, js=js, re=re, im=im, ts=ts)
        print(f"j={j:2d}: Re={A.real:+.4e} Im={A.imag:+.4e} "
              f"|A|={abs(A):.3e} 耗时{dt:.1f}s", flush=True)


if __name__ == "__main__":
    main()

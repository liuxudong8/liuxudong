# -*- coding: utf-8 -*-
"""
M6d-3 精确 λ 序列（不裁剪）
==========================
fast_coherent 算相干 intertwinner 系数（向量化，对 analytic 1e-16），
表驱动 15j 纯查表，完整遍历节点标签 (2j+1)^5，不做边缘裁剪。
逐 j 断点存盘到 exact_lambda_run.npz。
"""
import os
import time
import itertools
import numpy as np
import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))
td = load("td", os.path.join(HERE, "table_driven_15j.py"))
fc = load("fc", os.path.join(HERE, "fast_coherent.py"))
ci = load("ci", os.path.join(HERE, "coherent_intertwiner.py"))
geom = load("geom", os.path.join(HERE, "simplex_geometry.py"))

DATA = os.path.join(HERE, "output", "exact_lambda_run.npz")
J_LIST = [1, 2, 3, 4, 5, 6, 7, 8]
THETA = np.arccos(-0.25)


def node_coeffs_fast(face_j):
    cvmod = load("cvmod", os.path.join(HERE, "coherent_vertex.py"))
    pts = geom.regular_4simplex(1.0)
    out = {}
    for a in range(5):
        nd = cvmod.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(nd[b]) for b in others]
        out[a] = fc.fast_coefficients([float(face_j)] * 4, n_list)
    return out


def exact_vertex(face_j):
    table = td.build_table(face_j)
    coeffs = node_coeffs_fast(face_j)
    j = int(face_j)
    tot = 0j
    cnt = 0
    for combo in itertools.product(range(0, 2 * j + 1), repeat=5):
        nk = {n + 1: combo[n] for n in range(5)}
        cp = 1.0
        for a in range(5):
            cp *= coeffs[a][combo[a]]
        tot += cp * td.table_15j(face_j, nk, table)
        cnt += 1
    return tot, cnt


def main():
    if os.path.exists(DATA):
        d = np.load(DATA)
        js = list(d["js"]); re = list(d["real"]); im = list(d["imag"])
    else:
        js, re, im = [], [], []
    for j in J_LIST:
        if j in js:
            continue
        t0 = time.time()
        val, cnt = exact_vertex(j)
        js.append(j); re.append(np.real(val)); im.append(np.imag(val))
        np.savez(DATA, js=np.array(js), real=np.array(re), imag=np.array(im))
        print(f"j={j}: A={val:+.4e}，项{cnt}，S_R={10*j*THETA:.2f}，"
              f"耗时{time.time()-t0:.0f}s", flush=True)
    print("完成。")


if __name__ == "__main__":
    main()

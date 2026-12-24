# -*- coding: utf-8 -*-
"""M6d-4 步骤15：0.57 相位溯源（几何约定 / 配对约定）。

两件事：
  (1) 组装不变性检查：把 cx（=su2_action）的那套法向做成角度，重建组装。
      若与 coherent_vertex 自己那套的 A(j=1) 完全相同，则"每节点整体旋转
      不改变组装"，0.57 不可能来自几何约定。
  (2) 配对约定：MC 直算同向量 / 交叉（<psi_ab|G|psi_ba>）两种积分，
      看相位落在哪。
"""
import os
import sys
import itertools
import numpy as np

import cx_action as cx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = cx.sa.ROOT
for p in (HERE, ROOT):
    if p not in sys.path:
        sys.path.insert(0, p)

import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ci = load("ci", os.path.join(ROOT, "coherent_intertwiner.py"))
eng = load("eng", os.path.join(ROOT, "wigxjpf_engine.py"))
cv = load("cv", os.path.join(ROOT, "coherent_vertex.py"))
fj = cv.fj

FACE_J = 1


def assembly(angles_of_node):
    """angles_of_node: a -> [(alpha,beta)]*4（相邻节点顺序 = 除 a 外升序）。"""
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        coeffs = ci.analytic_coefficients([FACE_J] * 4, angles_of_node[a])
        node_ks[a] = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_coeffs[a] = coeffs
    total = 0.0 + 0.0j
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a + 1: combo[a] for a in range(5)}
        edge_spins = {e: FACE_J for e in fj.EDGES}
        cprod = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        total += cprod * eng.n15(edge_spins, nk)
    return total


def main():
    # --- (1) 组装不变性 ---
    pts = cv.geom.regular_4simplex(1.0)
    ang_code = {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        ang_code[a] = [ci.vec_to_angles(normals[b]) for b in others]

    ang_cx = {}
    for a in range(5):
        others = [b for b in range(5) if b != a]
        ang_cx[a] = [ci.vec_to_angles(cx.sa.NORM[a][b]) for b in others]

    A_code = assembly(ang_code)
    A_cx = assembly(ang_cx)
    d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
    A_exact = d["re"][0] + 1j * d["im"][0]
    print(f"A(code normals) = {A_code:+.8e}")
    print(f"A(cx  normals)  = {A_cx:+.8e}")
    print(f"A(npz, j=1)     = {A_exact:+.8e}")
    print(f"|A_code-A_exact| = {abs(A_code-A_exact):.2e}")
    print(f"|A_cx/A_code| = {abs(A_cx/A_code):.6f}  "
          f"arg(A_cx/A_code) = {np.angle(A_cx/A_code):+.6f}")

    # 法向两套的直接比对（同节点内，看是否只差一个整体旋转）
    print("\n每节点 f 的 |f| 与 arg f（cx 法向，g=I 附近无意义，改比几何）")
    for a in range(1, 5):
        n1 = [cv.node_face_normals(pts, a)[b] for b in
              [x for x in range(5) if x != a]]
        n2 = [cx.sa.NORM[a][b] for b in [x for x in range(5) if x != a]]
        G = np.array([[np.dot(p, q) for q in n2] for p in n1])
        # 若只差整体旋转，G 的奇异值应全为 1
        s = np.linalg.svd(G, compute_uv=False)
        print(f"  node {a}: 交叉 Gram 奇异值 {np.round(s,6)}  "
              f"det={np.linalg.det(G):+.6f}")


if __name__ == "__main__":
    main()

# -*- coding: utf-8 -*-
"""
相干 4-simplex 顶点组装：A_v = Σ_{k_1..k_5} ∏_a c_a(k_a) · 15j(k; j)
=====================================================================

规则 4-simplex：
  - 每个节点 a 的边界是一个四面体，4 个面的外法向 n_{ab}（b 为相邻节点）；
  - 由法向与面自旋 j 得每节点相干 intertwinner 的解析系数 c_a(k)；
  - 对 5 个节点标签求和，每个 15j 用高效 6j 环。
"""
import numpy as np
import itertools
import importlib.util
import os


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))
fast = load("fast", os.path.join(HERE, "wigner_15j_fast.py"))
ci = load("ci", os.path.join(HERE, "coherent_intertwiner.py"))
geom = load("geom", os.path.join(HERE, "simplex_geometry.py"))


def node_face_normals(pts, a):
    """节点 a 对应边界四面体 T_a=conv(除 a 外4点) 的4个面外法向。

    返回 dict: b -> 3D 单位外法向（在 T_a 的局部 3D 坐标中），b 为相邻节点。
    """
    others = [b for b in range(5) if b != a]
    tetra = pts[others]                       # T_a 的4个顶点
    origin = tetra[0]
    # 局部 3D 正交基（R^4 超平面内）
    raw = [tetra[i] - origin for i in range(1, 4)]
    e1 = raw[0] / np.linalg.norm(raw[0])
    e2 = raw[1] - np.dot(raw[1], e1) * e1
    e2 = e2 / np.linalg.norm(e2)
    e3 = raw[2] - np.dot(raw[2], e1) * e1 - np.dot(raw[2], e2) * e2
    e3 = e3 / np.linalg.norm(e3)

    def co(x):
        return np.array([np.dot(x - origin, e1), np.dot(x - origin, e2),
                         np.dot(x - origin, e3)])

    cpts = [co(p) for p in tetra]
    normals = {}
    for idx, b in enumerate(others):
        face = [cpts[i] for i in range(4) if i != idx]   # 不含 b 的面
        u, v = face[1] - face[0], face[2] - face[0]
        n = np.cross(u, v)
        n = n / np.linalg.norm(n)
        # 外法向：远离第四个顶点 cpts[idx]
        if np.dot(n, cpts[idx] - face[0]) > 0:
            n = -n
        normals[b] = n
    return normals


def coherent_vertex(face_j, verbose=False):
    """规则 4-simplex 相干顶点，面自旋均匀 face_j（整数）。"""
    pts = geom.regular_4simplex(1.0)
    # 每节点的合法 intertwinner 标签与系数
    node_ks = {}
    node_coeffs = {}
    for a in range(5):
        normals = node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        j_list = [face_j] * 4
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients(j_list, n_list)
        ks = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_ks[a] = ks
        node_coeffs[a] = coeffs

    total = 0.0 + 0.0j
    count = 0
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a + 1: combo[a] for a in range(5)}
        edge_spins = {e: face_j for e in fj.EDGES}
        s15 = fast.fast_15j_raw(edge_spins, nk)
        cprod = 1.0
        for a in range(5):
            cprod *= node_coeffs[a][combo[a]]
        total += cprod * s15
        count += 1
    if verbose:
        print(f"  求和项数 {count}")
    return total


if __name__ == "__main__":
    for j in (1, 2):
        A = coherent_vertex(j, verbose=True)
        print(f"面 j={j}: A_v = {A:+.8e}, |A_v|={abs(A):.3e}")

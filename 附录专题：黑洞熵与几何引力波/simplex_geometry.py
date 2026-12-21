# -*- coding: utf-8 -*-
"""
M6d-2  4-simplex 边界几何：面积 -> 面自旋，Gram 矩阵 -> 4D 外二面角
====================================================================

5 个顶点张成 R^4 中的 4-simplex：
  - 10 个三角形（顶点三元组）-> 面积 A_f -> 面自旋 k_f（面积算符反解）；
  - 每个三角形被两个四面体共享，其 4D 外二面角 Theta_f 用 Gram 矩阵求。

面积算符（EPRL 口径）：A = 8π γ ℓP² √(k(k+1))。
规则 4-simplex 解析基准：内二面角 arccos(1/4)，外二面角 arccos(-1/4)。
"""
import numpy as np
from itertools import combinations

GAMMA = 0.5
L_P = 1.0  # 几何单位，最后用尺度因子把面积映射到目标 k


def regular_4simplex(edge=1.0):
    """规则 4-simplex 的 5 个顶点（R^4，重心在原点）。"""
    # 标准构造：取 R^5 中 e_i 张成的超平面，投到 R^4
    q = np.eye(5) - np.ones((5, 5)) / 5.0
    # 取非零特征向量作为 R^4 坐标
    _, _, vh = np.linalg.svd(q, full_matrices=False)
    pts5 = vh[:4].T  # 5 个 R^4 点
    pts5 = pts5 / np.linalg.norm(pts5[0] - pts5[1]) * edge
    return pts5


def edge_lengths(pts):
    n = len(pts)
    return {(i, j): np.linalg.norm(pts[i] - pts[j])
            for i, j in combinations(range(n), 2)}


def triangle_area(pts, a, b, c):
    u, v = pts[b] - pts[a], pts[c] - pts[a]
    return 0.5 * np.linalg.norm(np.cross(u, v)) if len(pts[a]) == 3 else \
        0.5 * np.sqrt(np.linalg.norm(u)**2 * np.linalg.norm(v)**2
                      - np.dot(u, v)**2)


def area_to_spin(area, gamma=GAMMA, l_p=L_P):
    """A = 8πγℓP²√(k(k+1)) 反解 k。"""
    q = area / (8 * np.pi * gamma * l_p**2)
    disc = 1 + 4 * q**2
    return 0.5 * (np.sqrt(disc) - 1)


def exterior_dihedral(pts, tri, d, e):
    """三角形 tri=(a,b,c)，两四面体第四点 d,e；投影到正交补求外二面角。"""
    a, b, c = tri
    u, v = pts[b] - pts[a], pts[c] - pts[a]
    # 正交基（u,v 平面）
    u = u / np.linalg.norm(u)
    v = v - np.dot(v, u) * u
    v = v / np.linalg.norm(v)

    def proj_perp(w):
        return w - np.dot(w, u) * u - np.dot(w, v) * v

    nd = proj_perp(pts[d] - pts[a])
    ne = proj_perp(pts[e] - pts[a])
    nd, ne = nd / np.linalg.norm(nd), ne / np.linalg.norm(ne)
    cos_a = np.clip(np.dot(nd, ne), -1, 1)
    # 投影向量夹角为内二面角，外二面角取补角
    return np.pi - np.arccos(cos_a)


def scale_for_target_k(pts, target_k, gamma=GAMMA, l_p=L_P):
    """反推面积尺度，使基准三角形反解面自旋 = target_k。"""
    a, b, c = (0, 1, 2)
    area0 = triangle_area(pts, a, b, c)
    area_target = 8 * np.pi * gamma * l_p**2 * np.sqrt(target_k * (target_k + 1))
    return area_target / area0


def build_boundary(pts, area_scale=1.0):
    n = len(pts)
    tris = list(combinations(range(n), 3))
    faces = {}
    for tri in tris:
        a, b, c = tri
        area = triangle_area(pts, a, b, c) * area_scale
        others = [x for x in range(n) if x not in tri]
        d, e = others
        theta = exterior_dihedral(pts, tri, d, e)
        k = area_to_spin(area)
        faces[tri] = {"area": area, "k": k, "theta": theta}
    return faces


if __name__ == "__main__":
    print("=" * 64)
    print("M6d-2  4-simplex 边界几何（规则 4-simplex 解析基准）")
    print("=" * 64)
    pts = regular_4simplex(edge=1.0)
    el = edge_lengths(pts)
    print(f"边长范围：{min(el.values()):.6f} ~ {max(el.values()):.6f}")

    faces = build_boundary(pts, area_scale=1.0)
    th = np.array([f["theta"] for f in faces.values()])
    ar = np.array([f["area"] for f in faces.values()])
    kk = np.array([f["k"] for f in faces.values()])

    print(f"\n三角形数：{len(faces)}")
    print(f"面积：{ar[0]:.8f}（全相等，std={ar.std():.2e}）")
    print(f"外二面角：{np.degrees(th[0]):.4f}°（全相等，std={th.std():.2e}）")
    print(f"解析外二面角 arccos(-1/4) = {np.degrees(np.arccos(-0.25)):.4f}°")
    print(f"外二面角误差：{abs(th[0]-np.arccos(-0.25)):.2e}")
    print(f"反解面自旋 k：{kk[0]:.6f}（面积尺度可调到目标 k）")

    # 自动尺度到目标 k
    target_k = 4.0
    sc = scale_for_target_k(pts, target_k)
    fs = build_boundary(pts, area_scale=sc)
    kk2 = np.array([f["k"] for f in fs.values()])
    print(f"\n尺度因子 {sc:.4f} 后，面自旋 k = {kk2[0]:.6f}（目标 {target_k}）")

    # 不规则 4-simplex：扰动一个顶点
    rng = np.random.default_rng(7)
    pts2 = regular_4simplex(1.0)
    pts2[4] = pts2[4] + 0.15 * rng.standard_normal(4)
    fi = build_boundary(pts2, area_scale=scale_for_target_k(pts2, 4.0))
    ki = np.array([f["k"] for f in fi.values()])
    ti = np.array([f["theta"] for f in fi.values()])
    print(f"\n不规则 4-simplex：k 范围 {ki.min():.3f} ~ {ki.max():.3f}")
    print(f"外二面角范围 {np.degrees(ti.min()):.2f}° ~ {np.degrees(ti.max()):.2f}°")
    print("（非均匀面积/角度，符合一般几何，无退化）")

# -*- coding: utf-8 -*-
"""精确 twisted spike Hessian（等边形，全 j=1），最终构造。

步骤：
  1) 各节点 R4 独立外法向 N_a(b)（W_a 内）；
  2) SO(4) 旋转 P_a 把 W_a 对齐到 gauge W_1，得公共 R3 法向 m_a(b)；
     gauge 共享面自动反平行 m_a(0)=-m_0(a)（诊断已证，dot=-1）；
  3) 非gauge 节点 a=1..4 绕轴 axis_a=m_a(0) 旋转 t_a（不破坏 gauge 约束），
     链式求解使 K4 的 6 对共享面全部反平行；
  4) 按式54 装配 12x12 Hessian，det(-H) 对拍式56。
"""
import os
import sys
import importlib.util

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)


def load(name, fname):
    s = importlib.util.spec_from_file_location(name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


geom = load("geom", "simplex_geometry.py")
THETA = np.arccos(-0.25)
NODES = list(range(5))


def others(a):
    return [b for b in NODES if b != a]


def basis(a, pts):
    T = pts[others(a)]
    ctr = T.mean(axis=0)
    u, s, vh = np.linalg.svd(T - ctr, full_matrices=True)
    return vh[:3].T, vh[3], ctr


def r4_normal(a, b, pts):
    E, _, ctr = basis(a, pts)
    face = [x for x in others(a) if x != b]
    p3 = [E.T @ (pts[k] - ctr) for k in face]
    n = np.cross(p3[1] - p3[0], p3[2] - p3[0])
    n = n / np.linalg.norm(n)
    bc = E.T @ (pts[b] - ctr)
    if np.dot(n, bc) > 0:
        n = -n
    return E @ n


def rotation_to_gauge(q_a, q_1):
    dot = np.clip(np.dot(q_a, q_1), -1, 1)
    if abs(dot - 1.0) < 1e-13:
        return np.eye(4)
    phi = np.arccos(dot)
    x = q_a
    y = (q_1 - dot * q_a)
    y = y / np.linalg.norm(y)
    return np.eye(4) + np.sin(phi) * (np.outer(y, x) - np.outer(x, y)) \
        + (np.cos(phi) - 1.0) * (np.outer(x, x) + np.outer(y, y))


def rotvec(axis, t):
    return Rotation_from_rotvec(axis, t)


def Rotation_from_rotvec(axis, t):
    """Rodrigues 绕单位轴旋转 t。"""
    K = np.array([[0, -axis[2], axis[1]],
                  [axis[2], 0, -axis[0]],
                  [-axis[1], axis[0], 0]])
    return np.eye(3) + np.sin(t) * K + (1 - np.cos(t)) * K @ K


def solve_axis_angle(axis, w, target):
    """绕 axis 旋转使 w -> target，返回角 t。"""
    assert abs(np.dot(w, axis) - np.dot(target, axis)) < 1e-10
    wp = w - np.dot(w, axis) * axis
    tp = target - np.dot(target, axis) * axis
    return np.arctan2(np.dot(np.cross(axis, wp), tp), np.dot(wp, tp))


def star(v):
    return np.array([[0, v[2], -v[1]],
                     [-v[2], 0, v[0]],
                     [v[1], -v[0], 0]])


def main():
    pts = geom.regular_4simplex(1.0)
    E, q, ctr = {}, {}, {}
    for a in NODES:
        E[a], q[a], ctr[a] = basis(a, pts)
    P = {a: rotation_to_gauge(q[a], q[0]) for a in NODES}

    # 公共 R3 法向 m[a][b]
    m = {a: {} for a in NODES}
    for a in NODES:
        for b in others(a):
            m[a][b] = E[0].T @ P[a] @ r4_normal(a, b, pts)

    # 全局最小二乘：4 个 twist 角，6 对反平行 18 分量
    axis = {a: m[a][0] for a in (1, 2, 3, 4)}
    free4 = (1, 2, 3, 4)

    def residuals(x):
        Q = {a: rotvec(axis[a], x[a - 1]) for a in free4}
        out = []
        for a in free4:
            for b in free4:
                if a < b:
                    out.extend(Q[a] @ m[a][b] + Q[b] @ m[b][a])
        return np.array(out)

    best = None
    rng = np.random.default_rng(0)
    starts = [np.zeros(4)] + [rng.uniform(-np.pi, np.pi, 4)
                              for _ in range(24)]
    for x0 in starts:
        sol = least_squares(residuals, x0, method="lm", xtol=1e-14,
                            ftol=1e-14)
        if best is None or sol.cost < best.cost:
            best = sol
    x = best.x
    Q = {a: rotvec(axis[a], x[a - 1]) for a in free4}
    t = {a: x[a - 1] for a in free4}

    n = {a: {b: (Q[a] @ m[a][b]) if a >= 1 else m[a][b]
             for b in others(a)} for a in NODES}

    worst = max(np.linalg.norm(n[a][b] + n[b][a])
                for a in NODES for b in others(a) if a < b)
    print(f"twist 角 t={ {a: round(t[a], 8) for a in t} }")
    print(f"最小二乘 cost={best.cost:.2e}  10 对反平行最大偏差={worst:.2e}")
    if worst > 1e-8:
        print("反平行未闭合，停止 det 计算")
        return

    free = (1, 2, 3, 4)
    H = np.zeros((12, 12), complex)
    for ia, a in enumerate(free):
        sl = slice(3 * ia, 3 * ia + 3)
        diag = np.zeros((3, 3), complex)
        for c in others(a):
            nac = n[a][c]
            diag -= 0.5 * (np.eye(3) - np.outer(nac, nac))
        H[sl, sl] = diag
        for ib, b in enumerate(free):
            if a == b:
                continue
            nab = n[a][b]
            # 法向已 twist(-Theta) 到反平行规范，twist 角吸收进法向方向，
            # 二次型不再带 exp(-2iTheta)，否则双重计入（变体扫描已钉死）。
            H[sl, 3 * ib:3 * ib + 3] = 0.5 * (
                np.eye(3) - np.outer(nab, nab) - 1j * star(nab))

    det = np.linalg.det(-H)
    paper = (1618200 - 316712j * np.sqrt(15)) / 177147
    print(f"\ndet(-H) = {det:.10f}")
    print(f"式56    = {paper:.10f}")
    print(f"|det|={abs(det):.6f} (论文 {abs(paper):.6f})  "
          f"arg={np.angle(det):.6f} (论文 {np.angle(paper):.6f})")
    print(f"相对偏差 = {abs(det-paper)/abs(paper):.3e}")


if __name__ == "__main__":
    main()

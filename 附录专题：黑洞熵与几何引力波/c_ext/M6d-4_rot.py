# -*- coding: utf-8 -*-
"""M6d-4 步骤16：analytic_coefficients 的旋转协变性（因为它决定 1/7 与 0.57）。

若 c(k) 在"同节点 4 个法向整体旋转"下不变（it 应不变：|k> 是旋转不变的），
则 A 与帧选取无关；若变，则 A_exact 依赖任意帧，1/7 就是该 bug 的表现。
对照：数值群平均 group_average 是显式协变的。
"""
import os
import sys
import numpy as np

import cx_action as cx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = cx.sa.ROOT


def load(name, path):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ci = load("ci", os.path.join(ROOT, "coherent_intertwiner.py"))
cv = load("cv", os.path.join(ROOT, "coherent_vertex.py"))


def rot(ax, th):
    ax = ax / np.linalg.norm(ax)
    K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
    return np.eye(3) + np.sin(th) * K + (1 - np.cos(th)) * K @ K


def ck(angles, j=1.0):
    c = ci.analytic_coefficients([j] * 4, angles)
    return c


def show(tag, c):
    ks = sorted(c)
    print(f"  {tag}: " + "  ".join(f"k={k:.0f}:{c[k]:+.8f}" for k in ks))


def main():
    pts = cv.geom.regular_4simplex(1.0)
    a = 0
    normals = cv.node_face_normals(pts, a)
    others = [b for b in range(5) if b != a]
    N = np.array([normals[b] for b in others])          # 4x3
    print("节点 0 的 4 个法向范数:", np.round(np.linalg.norm(N, axis=1), 12))
    print("和:", np.round(N.sum(axis=0), 12))
    print("两两点积:\n", np.round(N @ N.T, 6))

    c0 = ck([ci.vec_to_angles(n) for n in N])
    show("原帧      ", c0)

    rng = np.random.default_rng(11)
    for t in range(3):
        R = rot(rng.normal(size=3), rng.uniform(0.4, 2.0))
        Nr = N @ R.T
        c1 = ck([ci.vec_to_angles(n) for n in Nr])
        show(f"旋转 {t + 1}    ", c1)
        d = max(abs(c1[k] - c0[k]) for k in c0)
        print(f"            max|c' - c| = {d:.3e}")

    # 显式协变的对照：数值群平均投影
    print("\n数值群平均（对照，显式协变）:")
    for tag, NN in (("原帧", N), ("旋转1", N @ rot(rng.normal(size=3),
                                               1.1).T)):
        t = ci.group_average([1.0] * 4, [ci.vec_to_angles(n) for n in NN],
                             n_alpha=16, n_beta=14, n_gamma=16)
        print(f"  {tag}: ‖tensor‖ = {np.linalg.norm(t):.8f}")


if __name__ == "__main__":
    main()

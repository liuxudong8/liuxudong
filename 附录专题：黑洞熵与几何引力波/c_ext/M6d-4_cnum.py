# -*- coding: utf-8 -*-
"""M6d-4 步骤17：analytic_coefficients vs 数值群平均（同一 bra）。

tensor = ∫dg ⊗_i D^{j}(g)|j n_i⟩                      （显式协变）
c_num(k) = Σ_q (-1)^{k-q} Σ_m CG·CG·tensor            （与 code 同一 bra 结构）
c_an(k)  = ci.analytic_coefficients(...)
tensor 协变而 c_an 不协变 -> c_an 的 CG 因子分解有 bug。
"""
import os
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
fj = ci.fj
cv = load("cv", os.path.join(ROOT, "coherent_vertex.py"))

J = 1.0


def rot(ax, th):
    ax = ax / np.linalg.norm(ax)
    K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]],
                  [-ax[1], ax[0], 0]])
    return np.eye(3) + np.sin(th) * K + (1 - np.cos(th)) * K @ K


def c_num(tensor):
    n = int(2 * J + 1)
    out = {}
    for k in fj.spin_values(2 * J):
        if k < 0:
            continue
        s = 0.0
        for q in fj.mvals(k):
            acc = 0.0
            for m1 in fj.mvals(J):
                for m2 in fj.mvals(J):
                    c12 = fj.cg(J, m1, J, m2, k, q)
                    if not c12:
                        continue
                    for m3 in fj.mvals(J):
                        for m4 in fj.mvals(J):
                            c34 = fj.cg(J, m3, J, m4, k, -q)
                            if not c34:
                                continue
                            acc += c12 * c34 * tensor[
                                int(m1 + J), int(m2 + J),
                                int(m3 + J), int(m4 + J)]
            s += (-1) ** (k - q) * acc
        out[k] = s / np.sqrt(2 * k + 1)
    return out


def main():
    pts = cv.geom.regular_4simplex(1.0)
    normals = cv.node_face_normals(pts, 0)
    others = [b for b in range(5) if b != 0]
    N = np.array([normals[b] for b in others])

    frames = [("原帧", N),
              ("旋转1", N @ rot(np.array([0.3, -0.7, 0.5]), 1.1).T),
              ("旋转2", N @ rot(np.array([-0.2, 0.4, 0.9]), 2.3).T)]

    store = {}
    for tag, NN in frames:
        ang = [ci.vec_to_angles(n) for n in NN]
        t = ci.group_average([J] * 4, ang, n_alpha=18, n_beta=16, n_gamma=18)
        can = ci.analytic_coefficients([J] * 4, ang)
        cnu = c_num(t)
        store[tag] = (can, cnu)
        print(f"{tag}:  ‖tensor‖ = {np.linalg.norm(t):.6f}")
        for k in sorted(can):
            if abs(can[k]) < 1e-12 and abs(cnu[k]) < 1e-12:
                continue
            print(f"   k={k:.0f}  c_an={can[k]:+.6f} ({abs(can[k]):.6f}"
                  f"∠{np.angle(can[k]):+.3f})   "
                  f"c_num={cnu[k]:+.6f} ({abs(cnu[k]):.6f}"
                  f"∠{np.angle(cnu[k]):+.3f})")

    print("\n相对第一帧的变化（max|c-c0|）:")
    for tag in ("旋转1", "旋转2"):
        d_an = max(abs(store[tag][0][k] - store["原帧"][0][k])
                   for k in store["原帧"][0])
        d_nu = max(abs(store[tag][1][k] - store["原帧"][1][k])
                   for k in store["原帧"][1])
        print(f"  {tag}:  c_an {d_an:.4e}    c_num {d_nu:.4e}")


if __name__ == "__main__":
    main()

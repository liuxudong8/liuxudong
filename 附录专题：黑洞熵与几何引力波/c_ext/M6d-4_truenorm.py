# -*- coding: utf-8 -*-
"""M6d-4 步骤6：改用**真实** 4-simplex 外法向重建作用量，找临界点。

被检验的假设：su2_action.NORM（twisted_spike_hessian 里每节点额外绕轴
旋转 -arccos(-1/4)）与相干顶点实际使用的几何（coherent_vertex.
node_face_normals，真实四面体外法向）不是同一个作用量。若成立，则
M6d-3 的驻点/Hessian 全部分析是在另一个积分上做的。
"""
import importlib.util
import itertools
import os

import numpy as np

import cx_action as cx

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def load(name, fname):
    p = fname if os.path.isabs(fname) else os.path.join(ROOT, fname)
    s = importlib.util.spec_from_file_location(name, p)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
geom = cv.geom

pts = geom.regular_4simplex(1.0)
NORM2 = {}
for a in range(5):
    nrm = cv.node_face_normals(pts, a)
    for b in range(5):
        if a != b:
            NORM2[(a, b)] = np.asarray(nrm[b], float)

# 反平行检查
print("反平行检查（应 = -1）:")
for a in range(4):
    for b in range(a + 1, 5):
        print(f"  n_{a}{b}.n_{b}{a} = {np.dot(NORM2[(a,b)], NORM2[(b,a)]):+.6f}")

# 用真实法向替换 cx 模块的 PSI
PSI2 = {p: cx.sa.ket(-NORM2[p]) for p in cx.PAIRS}
cx.PSI = PSI2


def grad(m):
    return cx.grad_W(m)


def newton(m0):
    return cx.newton(m0)


def main(n_starts=1200, seed=5):
    rng = np.random.default_rng(seed)
    st = [np.zeros(cx.N)]
    # 结构化猜测：每节点绕 n_{a0} 轴转 ±alpha
    al = np.arccos(-0.25)
    for signs in itertools.product([1, -1], repeat=4):
        m = np.zeros(cx.N, complex)
        for i, a in enumerate(cx.FREE):
            u = NORM2[(a, 0)] / np.linalg.norm(NORM2[(a, 0)])
            m[3 * (a - 1):3 * a] = signs[i] * al * u
        st.append(m)
    for _ in range(n_starts):
        m = np.zeros(cx.N, complex)
        for a in cx.FREE:
            v = rng.normal(size=3)
            v = v / np.linalg.norm(v) * (np.pi * rng.random() ** (1 / 3))
            m[3 * (a - 1):3 * a] = v
        st.append(m)

    print(f"\n起点 {len(st)}")
    found = []
    for x0 in st:
        try:
            m, ok, res = newton(x0)
            if ok and np.abs(grad(m)).max() < 1e-9:
                found.append(m)
        except Exception:
            pass
    print(f"收敛 {len(found)}")

    # 按 S 值聚类（mod 4*pi*i），只报告 Re S >= -0.5 的层
    cl = []
    for m in found:
        S = cx.S(m)
        for (u, Su) in cl:
            dS = (S - Su) / (4j * np.pi)
            if abs(dS.real - round(dS.real)) < 1e-5 and abs(dS.imag) < 1e-5:
                break
        else:
            cl.append((m, S))

    print(f"不同 S 层 {len(cl)}")
    rows = sorted(cl, key=lambda r: -r[1].real)
    print("\n  Re S      Im S     Im S/(2pi)   |det|     min|eig|  节点角")
    for (m, S) in rows[:40]:
        Hs = 2.0 * cx.hess_W(m)
        ev = np.linalg.eigvals(Hs)
        ang = [round(float(np.linalg.norm(m[3 * (a - 1):3 * a])), 2)
               for a in cx.FREE]
        print(f" {S.real:+9.4f} {S.imag:+9.4f} {S.imag/(2*np.pi):+9.4f} "
              f"{abs(np.linalg.det(-Hs)):9.3e} {np.abs(ev).min():8.2e}  {ang}")

    np.savez(os.path.join(cx.sa.ROOT, "output", "saddles_truenorm.npz"),
             m=np.array([r[0] for r in rows]),
             S=np.array([r[1] for r in rows]))


if __name__ == "__main__":
    main()

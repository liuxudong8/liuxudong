# -*- coding: utf-8 -*-
"""
M6d-1  Riemannian EPRL 单 4-simplex 顶点（高效 6j 环，无调参）
============================================================

Riemannian 规范群 Spin(4)=SU(2)_+ × SU(2)_-。EPRL 简单性约束（Y-map）：

    j^± = (1/2)|1 ± γ| k,

Spin(4) 顶点因子化为两个 SU(2) 15j（第一型，6j 环）的乘积：

    A_EPRL(k; γ) = 15j(j^+) · 15j(j^-).

6j 环的正确性由 Biedenharn-Elliott 五边形恒等式（偏差 3.5e-18）与 6j 正交
关系独立保证；6j 环不构造大张量，可推进到大 j，供 M6d-3 半经典对拍。

取 γ=1/2、边界 k 为 4 的倍数：j+=3k/4、j-=k/4 均为整数，节点标签取 1。
依赖：numpy、sympy；复用 wigner_15j_fast.py。
"""
import numpy as np
import importlib.util
import os
import time


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fast = load("fast", os.path.join(HERE, "wigner_15j_fast.py"))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))

GAMMA = 0.5
NODE_LABEL = 1.0


def chiral_factor(gamma, sector):
    return 0.5 * (1 + gamma) if sector == "+" else 0.5 * abs(1 - gamma)


def sector_15j(face_k, gamma, sector):
    f = chiral_factor(gamma, sector)
    edge_spins = {e: f * face_k[e] for e in fj.EDGES}
    nk = {n: NODE_LABEL for n in range(1, 6)}
    return fast.fast_15j_raw(edge_spins, nk)


def eprl_vertex(face_k, gamma):
    ap = sector_15j(face_k, gamma, "+")
    am = sector_15j(face_k, gamma, "-")
    return ap * am, ap, am


if __name__ == "__main__":
    print("=" * 66)
    print("M6d-1  Riemannian EPRL 顶点（6j 环，γ =", GAMMA, "）")
    print("=" * 66)
    fp, fm = chiral_factor(GAMMA, "+"), chiral_factor(GAMMA, "-")
    print(f"手性因子：j+ = {fp} k,  j- = {fm} k")

    print(f"\n{'边界k':>6} {'j+':>5} {'j-':>5} {'15j(j+)':>13} "
          f"{'15j(j-)':>13} {'A_EPRL':>14} {'耗时s':>7}")
    for k in (4.0, 8.0, 12.0, 16.0, 20.0):
        t0 = time.time()
        face_k = {e: k for e in fj.EDGES}
        jp, jm = fp * k, fm * k
        A, ap, am = eprl_vertex(face_k, GAMMA)
        dt = time.time() - t0
        print(f"{k:>6.0f} {jp:>5.0f} {jm:>5.0f} {ap:>+13.8f} "
              f"{am:>+13.8f} {A:>+14.10f} {dt:>7.2f}")

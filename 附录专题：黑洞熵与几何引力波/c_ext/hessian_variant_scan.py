# -*- coding: utf-8 -*-
"""Hessian 变体扫描：定位 det(-H) 与式56 (11.4626) 的差异来源。
几何（R4 法向、反平行、twist=-Theta）固定，只改非对角块约定。"""
import os
import sys
import importlib.util

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import twisted_spike_hessian as T


def load(name, fname):
    s = importlib.util.spec_from_file_location(name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


geom = load("geom", "simplex_geometry.py")
THETA = np.arccos(-0.25)
NODES = list(range(5))
free4 = (1, 2, 3, 4)


def build_geometry():
    pts = geom.regular_4simplex(1.0)
    E, q = {}, {}
    for a in NODES:
        E[a], q[a], _ = T.basis(a, pts)
    P = {a: T.rotation_to_gauge(q[a], q[0]) for a in NODES}
    m = {a: {} for a in NODES}
    for a in NODES:
        for b in T.others(a):
            m[a][b] = E[0].T @ P[a] @ T.r4_normal(a, b, pts)
    return m


def apply_twist(m, tval):
    axis = {a: m[a][0] for a in free4}
    n = {}
    for a in NODES:
        n[a] = {}
        for b in T.others(a):
            n[a][b] = T.rotvec(axis[a], tval) @ m[a][b] if a >= 1 else m[a][b]
    return n


def hessian(n, exp_sign, star_sign, overall_sign, use_exp):
    H = np.zeros((12, 12), complex)
    for ia, a in enumerate(free4):
        sl = slice(3 * ia, 3 * ia + 3)
        diag = np.zeros((3, 3), complex)
        for c in T.others(a):
            nac = n[a][c]
            diag -= 0.5 * (np.eye(3) - np.outer(nac, nac))
        H[sl, sl] = diag
        for ib, b in enumerate(free4):
            if a == b:
                continue
            nab = n[a][b]
            e = np.exp(exp_sign * 2j * THETA) if use_exp else 1.0
            block = 0.5 * e * (np.eye(3) - np.outer(nab, nab)
                               + star_sign * 1j * T.star(nab))
            H[sl, 3 * ib:3 * ib + 3] = overall_sign * block
    return H


def main():
    m = build_geometry()
    paper = (1618200 - 316712j * np.sqrt(15)) / 177147
    variants = [
        ("现口径 tw=-Theta,exp(-),star(-)", -1, -1, +1, True, -THETA),
        ("tw=-Theta, 无exp,star(-)", 0, -1, +1, False, -THETA),
        ("tw=-Theta,exp(+),star(+)", +1, +1, +1, True, -THETA),
        ("tw=0,exp(-),star(-)", -1, -1, +1, True, 0.0),
        ("tw=0,无exp,star(-)", 0, -1, +1, False, 0.0),
        ("tw=-Theta,exp(-),整体负", -1, -1, -1, True, -THETA),
    ]
    for name, es, ss, os_, ue, tv in variants:
        n = apply_twist(m, tv)
        d = np.linalg.det(-hessian(n, es, ss, os_, ue))
        print(f"{name:34s} |det|={abs(d):9.4f} arg={np.angle(d):+.4f} "
              f"目标|11.4626|  gap={abs(d-paper)/abs(paper):.3f}")


if __name__ == "__main__":
    main()

# -*- coding: utf-8 -*-
"""连续 SU(2) 作用量（反平行规范，saddle 在 m=0、g=I）。

作用量（式35/49，去掉常数相位）：
  S(m) = 2j * sum_{a<b} log < -n_ab | g_a^{-1} g_b | -n_ab >,
g_a = exp(i m_a·sigma/2)，gauge 节点 m_0=0；反平行 n_ba=-n_ab。
本模块只依赖 12 向量 m（free 节点 1..4 各 3 分量）。
验证：S(0)=0；数值 Hessian 对拍 twisted_spike 的已知 H。
"""
import os
import sys
import importlib.util

import numpy as np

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
NODES = list(range(5))
FREE = (1, 2, 3, 4)

SIG1 = np.array([[0, 1], [1, 0]], complex)
SIG2 = np.array([[0, -1j], [1j, 0]], complex)
SIG3 = np.array([[1, 0], [0, -1]], complex)
PAULI = (SIG1, SIG2, SIG3)
EYE = np.eye(2, dtype=complex)


def build_normals():
    """复用 twisted_spike_hessian 的几何，返回公共 R3 反平行法向 n[a][b]。"""
    T = load("T", os.path.join(HERE, "twisted_spike_hessian.py"))
    pts = geom.regular_4simplex(1.0)
    E, q = {}, {}
    for a in NODES:
        E[a], q[a], _ = T.basis(a, pts)
    P = {a: T.rotation_to_gauge(q[a], q[0]) for a in NODES}
    m0 = {a: {} for a in NODES}
    for a in NODES:
        for b in T.others(a):
            m0[a][b] = E[0].T @ P[a] @ T.r4_normal(a, b, pts)
    axis = {a: m0[a][0] for a in FREE}
    n = {a: {} for a in NODES}
    for a in NODES:
        for b in (T.others(a)):
            n[a][b] = T.rotvec(axis[a], -np.arccos(-0.25)) @ m0[a][b] \
                if a >= 1 else m0[a][b]
    return n


NORM = build_normals()


def ket(vec):
    """Bloch 单位向量 -> 自旋 1/2 旋量（z 基）。"""
    x, y, z = vec
    beta = np.arccos(np.clip(z, -1, 1))
    alpha = np.arctan2(y, x)
    return np.array([np.cos(beta / 2),
                     np.exp(1j * alpha) * np.sin(beta / 2)], complex)


def su2(v):
    """exp(i v·sigma/2)。"""
    t = np.linalg.norm(v)
    if t < 1e-14:
        return EYE.copy()
    n = v / t
    bm = sum(n[k] * PAULI[k] for k in range(3))
    c, s = np.cos(t / 2), np.sin(t / 2)
    return c * EYE + 1j * s * bm


def split_m(m):
    d = {0: np.zeros(3)}
    for a in FREE:
        d[a] = np.asarray(m[3 * (a - 1):3 * (a - 1) + 3], float)
    return d


def action(m):
    d = split_m(np.asarray(m, float))
    total = 0.0 + 0j
    for a in NODES:
        for b in NODES:
            if a < b:
                n_ab = NORM[a][b]
                right = ket(-n_ab)
                h = su2(-d[a]) @ su2(d[b])
                link = right.conj() @ h @ right
                total += 2.0 * np.log(link)
    return total


def num_hessian(f, x, h=2e-5):
    n = len(x)
    H = np.zeros((n, n), complex)
    x = np.asarray(x, float)
    for i in range(n):
        for j in range(n):
            xp = x.copy(); xp[i] += h; xp[j] += h
            xij = xp.copy()
            a = x.copy(); a[i] += h
            b = x.copy(); b[j] += h
            H[i, j] = (f(xij) - f(a) - f(b) + f(x)) / h ** 2
    return H


if __name__ == "__main__":
    print("S(0) =", action(np.zeros(12)))
    H = num_hessian(action, np.zeros(12))
    np.set_printoptions(precision=4, suppress=True)
    print("作用量数值 Hessian 对角块标量（应 -4/3=-1.333）：")
    for a in range(4):
        block = H[3 * a:3 * a + 3, 3 * a:3 * a + 3]
        print("  node", a + 1, "diag=", np.diag(block).round(4))
    print("H 形状", H.shape, " 对称偏差", np.abs(H - H.T).max())

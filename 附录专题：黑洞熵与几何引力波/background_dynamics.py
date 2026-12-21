# -*- coding: utf-8 -*-
"""
background_dynamics.py  (M6a：背景无关的 6j 局部动力学)
========================================================
在 Ponzano-Regge（3D 离散量子引力，与我们的 CS/结内核同源）框架下，
证明局部重连（2-3 Pachner move）的背景无关一致性，并验证半经典恢复。
全程无调参。

[1] 局部 move 振幅 = Wigner 6j。一致性由两条代数恒等式保证：
    (a) 正交关系：recoupling 幺正、概率守恒；
    (b) Biedenharn-Elliott 三项递推（与五边形 sum rule 等价）：
        局部重连路径无关。多组非对称数据残差为机器零。

[2] 半经典恢复：固定形状、整体放大的四面体，边长 l_e = j_e + 1/2，
    Ponzano-Regge 渐近
        {6j} ~ 1/sqrt(12 pi V) cos( sum_e l_e theta_e + pi/4 )，
    V 为四面体体积、theta_e 为内二面角，相位即 Regge 作用量。
    随 j 增大，精确 6j 与渐近预测趋于一致。
"""

import os
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sympy import Rational
from sympy.physics.wigner import wigner_6j

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


# ---------------- 6j（非法构型返回 0） ----------------
def s6(a, b, c, d, e, f):
    try:
        return wigner_6j(a, b, c, d, e, f)
    except ValueError:
        return Rational(0)


# ---------------- Biedenharn-Elliott 三项递推 ----------------
def _A0(j1, j2, j3, j4, j5, j6):
    p1 = (-1) ** int(j2 + j4 + j6) * s6(j2, j2, 1, j6, j6, j4)
    base = int(2 * j1 + j2 + j3 + j5 + j6)
    p2 = ((-1) ** base * (2 * j1 + 1) * s6(j1, j1, 1, j2, j2, j3)
          * s6(j1, j1, 1, j6, j6, j5))
    return p1 + p2


def _Apm(sign, j1, j2, j3, j4, j5, j6):
    jp = j1 + sign
    phase = int(2 * j1 + j2 + j3 + j5 + j6 + 1)
    return ((-1) ** phase * (2 * jp + 1)
            * s6(jp, j1, 1, j2, j2, j3)
            * s6(jp, j1, 1, j6, j6, j5))


def be_residual(j1, j2, j3, j4, j5, j6):
    return (_Apm(1, j1, j2, j3, j4, j5, j6) * s6(j1 + 1, j2, j3, j4, j5, j6)
            + _A0(j1, j2, j3, j4, j5, j6) * s6(j1, j2, j3, j4, j5, j6)
            + _Apm(-1, j1, j2, j3, j4, j5, j6)
            * s6(j1 - 1, j2, j3, j4, j5, j6))


# ---------------- 四面体几何 ----------------
def embed_tetra(edges):
    l12, l13, l14 = edges[12], edges[13], edges[14]
    l23, l24, l34 = edges[23], edges[24], edges[34]
    p1 = np.zeros(3)
    p2 = np.array([l12, 0.0, 0])
    x3 = (l12 ** 2 + l13 ** 2 - l23 ** 2) / (2 * l12)
    y3 = np.sqrt(l13 ** 2 - x3 ** 2)
    p3 = np.array([x3, y3, 0])
    x4 = (l12 ** 2 + l14 ** 2 - l24 ** 2) / (2 * l12)
    y4 = (l13 ** 2 - l34 ** 2 - 2 * x3 * x4 + l14 ** 2) / (2 * y3)
    z4 = np.sqrt(max(l14 ** 2 - x4 ** 2 - y4 ** 2, 0.0))
    p4 = np.array([x4, y4, z4])
    return [p1, p2, p3, p4]


def tetra_volume(p):
    return abs(np.linalg.det(np.vstack([p[1] - p[0], p[2] - p[0],
                                       p[3] - p[0]]))) / 6


def dihedral_angles(p):
    faces_of_edge = {
        12: ((1, 2, 3), (1, 2, 4)),
        13: ((1, 3, 2), (1, 3, 4)),
        14: ((1, 4, 2), (1, 4, 3)),
        23: ((2, 3, 1), (2, 3, 4)),
        24: ((2, 4, 1), (2, 4, 3)),
        34: ((3, 4, 1), (3, 4, 2)),
    }

    def normal(tri):
        a, b, c = [p[i - 1] for i in tri]
        return np.cross(b - a, c - a)

    out = {}
    for e, (f1, f2) in faces_of_edge.items():
        n1, n2 = normal(f1), normal(f2)
        c = np.dot(n1, n2) / (np.linalg.norm(n1) * np.linalg.norm(n2))
        out[e] = np.arccos(np.clip(c, -1, 1))
    return out


# 6j 位置 -> 边键（23,13,12,14,24,34）
EDGE_KEYS = [23, 13, 12, 14, 24, 34]


def regge_asymptotic(j_tuple):
    """给定 6 个整数自旋，返回 (渐近预测, 包络, 体积)。"""
    edges = {ek: float(j) + 0.5 for ek, j in zip(EDGE_KEYS, j_tuple)}
    p = embed_tetra(edges)
    V = tetra_volume(p)
    theta = dihedral_angles(p)
    # Ponzano-Regge 用外二面角 phi = pi - 内角，相位即 Regge 作用量
    S = sum(edges[ek] * (np.pi - theta[ek]) for ek in EDGE_KEYS)
    env = 1.0 / np.sqrt(12 * np.pi * V)
    return env * np.cos(S + np.pi / 4), env, V


def main():
    print("=" * 66)
    print("M6a 背景无关 6j 局部动力学（无调参）")
    print("=" * 66)

    # (a) 正交关系
    j1, j2, j3, j4 = 2, 1, 2, 1
    xmax = j1 + j2 + j3 + j4 + 2
    orth_ok = True
    for ja in (1, 2):
        for jb in (1, 2):
            lhs = Rational(0)
            for xn in range(0, 2 * xmax + 1):
                x = Rational(xn, 2)
                lhs += (2 * x + 1) * s6(j1, j2, x, j3, j4, ja) * s6(
                    j1, j2, x, j3, j4, jb)
            expect = Rational(1, 2 * ja + 1) if ja == jb else 0
            orth_ok &= (lhs == expect)
    print(f"[1a] 正交关系（recoupling 幺正、概率守恒）成立 = {orth_ok}")

    # (b) BE 三项递推
    be_tests = [(2, 1, 1, 1, 2, 1), (3, 2, 1, 2, 3, 1), (2, 2, 2, 2, 2, 2)]
    be_worst = max(abs(float(be_residual(*t))) for t in be_tests)
    print(f"[1b] Biedenharn-Elliott 递推最大残差 = {be_worst:.2e}"
          f"（局部重连路径无关）")

    # [2] 半经典恢复：固定形状整体放大
    base = (3, 2, 2, 2, 3, 2)
    K = range(0, 13)
    exact, asym, envs, ks = [], [], [], []
    for k in K:
        jt = tuple(b + k for b in base)
        e = float(s6(*jt))
        a, env, V = regge_asymptotic(jt)
        exact.append(e)
        asym.append(a)
        envs.append(env)
        ks.append(k)
    exact, asym, envs = map(np.array, (exact, asym, envs))
    # 包络误差：精确值应被 1/sqrt(12pi V) 包络约束
    env_violation = np.max(np.maximum(np.abs(exact) - envs * 1.05, 0))
    # 振荡一致性：精确与渐近的符号相关
    corr = np.corrcoef(exact, asym)[0, 1]
    print(f"[2] 半经典：精确6j与Regge渐近振荡相关系数 = {corr:.5f}")
    print(f"    包络超界量 = {env_violation:.2e}（应≈0）")
    print(f"    最大 j = {base[0]+max(K)}，体积随尺度增大、包络衰减。")

    # ---------------- 出图 ----------------
    fig, ax = plt.subplots(1, 2, figsize=(12, 5))
    ax[0].plot(ks, exact, "o-", color="#c0504d", label="精确 6j")
    ax[0].plot(ks, asym, "--", color="#3b6ea5", label="Regge 渐近")
    ax[0].plot(ks, envs, ":", color="gray", label="包络 $1/\\sqrt{12\\pi V}$")
    ax[0].plot(ks, -envs, ":", color="gray")
    ax[0].set_xlabel("放大步长 k")
    ax[0].set_ylabel("6j 振幅")
    ax[0].set_title("半经典恢复：6j 振荡 vs Regge 作用量")
    ax[0].legend(fontsize=8)

    # 包络标度：|6j| 整体被 V^-1/2 约束并随其衰减
    ax[1].semilogy(ks, np.maximum(np.abs(exact), 1e-6), "o",
                   color="#8064a2", ms=5, label="|精确 6j|")
    ax[1].semilogy(ks, envs, "--", color="#3b6ea5",
                   label="包络 $1/\\sqrt{12\\pi V}$")
    ax[1].set_xlabel("放大步长 k")
    ax[1].set_ylabel("振幅（对数）")
    ax[1].set_title("大 j 振幅的几何衰减标度")
    ax[1].legend(fontsize=8)

    fig.tight_layout()
    f1 = os.path.join(OUT, "background_dynamics.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)
    print(f"\n已输出：{f1}")


if __name__ == "__main__":
    main()

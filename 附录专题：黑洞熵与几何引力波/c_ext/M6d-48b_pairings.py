# -*- coding: utf-8 -*-
"""M6d-48b  三套配对 -> S3 -> Z3 -> 傅里叶矩阵
  4 价顶点有三个配对 P1=(12)(34), P2=(13)(24), P3=(14)(23)，
  各自给同一 3 维空间的一个正交基。两两重叠 U^{PQ}_ab = <A^P_a|A^Q_b> 是反射。
  两个反射之积 Omega 应是 2 平面上的 120 度旋转 + 民主方向的恒等。
  对角化 Omega 的幺正矩阵 = 傅里叶矩阵；报 |U|^2。
"""
import numpy as np
import sympy as sp
from sympy.physics.wigner import wigner_3j

def cg(j1, m1, j2, m2, J, M):
    if abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return sp.Integer(0)
    return sp.sqrt(2 * J + 1) * (-1) ** (j1 - j2 + M) * wigner_3j(j1, j2, J, m1, m2, -M)

def mvals(j):
    n = int(2 * j) + 1
    return [sp.Rational(-int(2 * j) + 2 * i, 2) for i in range(n)]

def state(j, a, pair):
    i1, i2, i3, i4 = pair
    vec = {}
    for m1 in mvals(j):
        for m2 in mvals(j):
            c12 = cg(j, m1, j, m2, a, m1 + m2)
            if c12 == 0:
                continue
            for m3 in mvals(j):
                for m4 in mvals(j):
                    if m1 + m2 + m3 + m4 != 0:
                        continue
                    c34 = cg(j, m3, j, m4, a, -(m1 + m2))
                    if c34 == 0:
                        continue
                    legs = [None] * 4
                    legs[i1] = m1; legs[i2] = m2; legs[i3] = m3; legs[i4] = m4
                    vec[tuple(legs)] = vec.get(tuple(legs), 0) + (-1) ** (a - (m1 + m2)) * c12 * c34
    s = sp.sqrt(2 * a + 1)
    return {k: sp.simplify(v / s) for k, v in vec.items() if sp.simplify(v) != 0}

J = sp.Integer(1)
MS = [1, 0, -1]
IDX = {m: i for i, m in enumerate(MS)}

def to_np(vec):
    arr = np.zeros((3, 3, 3, 3), dtype=complex)
    for k, v in vec.items():
        arr[IDX[int(k[0])], IDX[int(k[1])], IDX[int(k[2])], IDX[int(k[3])]] = complex(v)
    return arr

PAIRS = {"P1=(12)(34)": (0, 1, 2, 3),
         "P2=(13)(24)": (0, 2, 1, 3),
         "P3=(14)(23)": (0, 3, 1, 2)}   # 组内小标在前，保相位约定一致
BASES = {nm: [to_np(state(J, sp.Rational(a), p)) for a in range(3)] for nm, p in PAIRS.items()}
NAMES = list(PAIRS)

def overlap(B, C):
    return np.array([[np.vdot(B[a], C[b]) for b in range(3)] for a in range(3)])

print("--- 三个配对基的自正交性 ---")
for nm in NAMES:
    g = overlap(BASES[nm], BASES[nm])
    print("  %s : ||G-I|| = %.2e" % (nm, np.abs(g - np.eye(3)).max()))

print("\n--- 两两重耦合（应都是反射：对称、正交、平方=I）---")
Us = {}
for i in range(3):
    for k in range(i + 1, 3):
        U = overlap(BASES[NAMES[i]], BASES[NAMES[k]])
        Us[(i, k)] = U
        real = np.abs(U.imag).max() < 1e-12
        print("  %s -> %s : 实=%s 对称=%.1e 正交=%.1e U^2-I=%.1e 迹=%.4f 本征值=%s"
              % (NAMES[i], NAMES[k], real,
                 np.abs(U - U.T).max(), np.abs(U.conj().T @ U - np.eye(3)).max(),
                 np.abs(U @ U - np.eye(3)).max(), float(np.trace(U).real),
                 np.round(np.linalg.eigvalsh((U + U.conj().T) / 2), 6)))

U12, U13, U23 = Us[(0, 1)], Us[(0, 2)], Us[(1, 2)]
for nm, Om in (("U12 U13", U12 @ U13), ("U12 U23", U12 @ U23), ("U13 U23", U13 @ U23)):
    ev = np.linalg.eigvals(Om)
    print("\n  Omega = %s : 迹=%.6f  阶3? ||Omega^3-I||=%.2e  本征值=%s"
          % (nm, float(np.trace(Om).real), np.abs(Om @ Om @ Om - np.eye(3)).max(),
             np.round(ev, 6)))

Om = U12 @ U23
print("\n--- 取 Omega = U12 U23，求把它对角化的幺正矩阵 ---")
ev, EV = np.linalg.eig(Om)
order = np.argsort(np.angle(ev))
EV = EV[:, order]; ev = ev[order]
print("  本征值（按相位排序）:", np.round(ev, 9))
print("  本征向量矩阵 |.|^2:")
P = np.abs(EV) ** 2
for r in P:
    print("   ", np.round(r, 9))
print("  与 1/3 的最大偏差 =", np.abs(P - 1 / 3).max())
print("  幺正性 =", np.abs(EV.conj().T @ EV - np.eye(3)).max())
print("  EV:", np.round(EV, 6))
print("\n  傅里叶矩阵对照 |F_ij|^2 = 1/3 : 偏差 =", np.abs(P - 1 / 3).max())
print("\n  对应角度 arcsin|.| (deg):")
for r in np.degrees(np.arcsin(np.clip(np.sqrt(P), 0, 1))):
    print("   ", np.round(r, 4))
print("\n注：三个 Omega 的本征向量互为 Fourier 型；民主向量 (1,1,1)/sqrt3 是 Omega 的 +1 本征向量。")

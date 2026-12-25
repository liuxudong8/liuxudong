# -*- coding: utf-8 -*-
"""M6d-48 v2  把"一条方向"补成 3x3
  v1 的教训：用自旋旋转 U(g) 生成三条态是退化的 —— R = <A_a|U(g)|A_b> = I（精确）。
  原因是个普适事实：不变子空间的态都是 J=0，任何旋转在 J=0 上作用为恒等。
  所以必须**转法向**（法向对腿作 C3 置换），得到三条不同的态。
  C_k = |C(g^k . n)>,  g 绕 n0 转 120 度: (n1 n2 n3) 循环。
  M_{a k} = <A_a | C_k>;  U = M (M^dag M)^{-1/2}（Löwdin）。
  模方 |U| 对"每腿整体相位"不变（可证：M->M D 给出 U->U D），故报模方。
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

A = [to_np(state(J, sp.Rational(a), (0, 1, 2, 3))) for a in range(3)]

def d1(theta):
    c, s = np.cos(theta), np.sin(theta)
    return np.array([[(1 + c) / 2, -s / np.sqrt(2), (1 - c) / 2],
                     [s / np.sqrt(2), c, -s / np.sqrt(2)],
                     [(1 - c) / 2, s / np.sqrt(2), (1 + c) / 2]], dtype=complex)

def leg_vec(n):
    n = np.asarray(n, float); n = n / np.linalg.norm(n)
    theta = np.arccos(np.clip(n[2], -1, 1)); phi = np.arctan2(n[1], n[0])
    D = d1(theta)[:, 2]
    return np.array([np.exp(-1j * m * phi) * D[IDX[m]] for m in MS])

TET = [np.array(v, float) / np.sqrt(3) for v in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]

def product_state(normals):
    v = np.zeros((3, 3, 3, 3), dtype=complex)
    L = [leg_vec(n) for n in normals]
    for i in range(3):
        for k in range(3):
            for l in range(3):
                for q in range(3):
                    v[i, k, l, q] = L[0][i] * L[1][k] * L[2][l] * L[3][q]
    return v

def overlaps(v):
    return np.array([np.vdot(A[a], v) for a in range(3)])

# ---------- 三条态：法向做 C3 循环（n0 固定，(n1 n2 n3)） ----------
CY = [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)]
C = [product_state([TET[i] for i in p]) for p in CY]
M = np.column_stack([overlaps(c) for c in C])
print("M = <A_a|C_k>（列 = 三条态）:")
for r in M:
    print("   ", np.round(r, 6))
print("\n各列模（应全同，因模方对法向-腿配对不变）:")
print("   ", np.round(np.linalg.norm(M, axis=0), 9))
print("各列 |x_a|^2 归一化:")
for k in range(3):
    p = np.abs(M[:, k]) ** 2 / np.sum(np.abs(M[:, k]) ** 2)
    print("   k=%d : %s" % (k, np.round(p, 9)))

G = M.conj().T @ M
print("\nG = M^dag M（模，应循环）:")
for r in G:
    print("   ", np.round(r, 6))
print("G 行列式 =", np.linalg.det(G), "  本征值 =", np.round(np.linalg.eigvalsh(G), 9))

w, V = np.linalg.eigh(G)
if np.min(w) < 1e-14:
    print("!! G 奇异 -> 三条态线性相关，构造退化")
else:
    Gm = V @ np.diag(w ** -0.5) @ V.conj().T
    U = M @ Gm
    P = np.abs(U) ** 2
    print("\nU = M G^{-1/2}:")
    for r in U:
        print("   ", np.round(r, 6))
    print("幺正性 ||U^dag U - I|| =", np.abs(U.conj().T @ U - np.eye(3)).max())
    print("\n|U_ij|^2:")
    for r in P:
        print("   ", np.round(r, 9))
    print("行和:", np.round(P.sum(axis=1), 12), " 列和:", np.round(P.sum(axis=0), 12))
    print("与 1/3 的最大偏差 =", np.abs(P - 1 / 3).max())
    print("\narcsin|U_ij| (deg):")
    for r in np.degrees(np.arcsin(np.clip(np.sqrt(P), 0, 1))):
        print("   ", np.round(r, 4))
    print("\n相位(deg):")
    for r in np.degrees(np.angle(U)):
        print("   ", np.round(r, 3))
    # 相位约定的不变性检验：给每列乘随机相位，看 |U| 是否不动
    rng = np.random.default_rng(0)
    ch = np.exp(2j * np.pi * rng.random(3))
    M2 = M * ch
    G2 = M2.conj().T @ M2
    w2, V2 = np.linalg.eigh(G2)
    U2 = M2 @ (V2 @ np.diag(w2 ** -0.5) @ V2.conj().T)
    print("\n[规范检验] 每列乘随机相位后 |U|^2 的最大变化 =", np.abs(np.abs(U2) ** 2 - P).max())

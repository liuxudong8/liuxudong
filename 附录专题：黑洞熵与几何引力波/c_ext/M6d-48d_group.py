# -*- coding: utf-8 -*-
"""M6d-48d  三个重叠的群关系、行列式、以及 Z3 是否生成 S3"""
import sympy as sp
from sympy.physics.wigner import wigner_3j

def cg(j1, m1, j2, m2, J, M):
    if abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return sp.Integer(0)
    return sp.sqrt(2 * J + 1) * (-1) ** (j1 - j2 + M) * wigner_3j(j1, j2, J, m1, m2, -M)

j = sp.Integer(1)
MV = [sp.Integer(1), sp.Integer(0), sp.Integer(-1)]

def state(a, pair):
    i1, i2, i3, i4 = pair
    vec = {}
    for m1 in MV:
        for m2 in MV:
            c12 = cg(j, m1, j, m2, a, m1 + m2)
            if c12 == 0:
                continue
            for m3 in MV:
                for m4 in MV:
                    if m1 + m2 + m3 + m4 != 0:
                        continue
                    c34 = cg(j, m3, j, m4, a, -(m1 + m2))
                    if c34 == 0:
                        continue
                    L = [None] * 4
                    L[i1] = m1; L[i2] = m2; L[i3] = m3; L[i4] = m4
                    vec[tuple(L)] = vec.get(tuple(L), 0) + (-1) ** (a - (m1 + m2)) * c12 * c34
    s = sp.sqrt(2 * a + 1)
    return {k: sp.simplify(v / s) for k, v in vec.items() if sp.simplify(v) != 0}

def to_col(vec):
    keys = [(m1, m2, m3, m4) for m1 in MV for m2 in MV for m3 in MV for m4 in MV]
    return sp.Matrix([vec.get(k, sp.Integer(0)) for k in keys])

PAIRS = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]
B = [[to_col(state(sp.Integer(a), p)) for a in range(3)] for p in PAIRS]

def ov(i, k):
    return sp.Matrix(3, 3, lambda a, b: sp.simplify((B[i][a].T * B[k][b])[0]))

U = {(i, k): ov(i, k) for i in range(3) for k in range(3)}
D = sp.diag(1, -1, 1)

print("行列式与迹:")
for key, M in U.items():
    if key[0] != key[1]:
        print("  U%d%d : det = %s  tr = %s" % (key[0] + 1, key[1] + 1,
              sp.simplify(M.det()), sp.simplify(sp.trace(M))))

print("\n关系:")
print("  U23 == D U12 D ?", sp.simplify(U[1, 2] - D * U[0, 1] * D) == sp.zeros(3, 3))
print("  U13 == D U12   ?", sp.simplify(U[0, 2] - D * U[0, 1]) == sp.zeros(3, 3))
print("  U13 == U12 U23 ?", sp.simplify(U[0, 2] - U[0, 1] * U[1, 2]) == sp.zeros(3, 3))
print("  U13 == (U12 U23)^-1 ?", sp.simplify(U[0, 2] - (U[0, 1] * U[1, 2]).inv()) == sp.zeros(3, 3))

Om = sp.simplify(U[0, 1] * U[1, 2])
print("\nOmega = U12 U23 : 阶 =", sp.simplify(Om ** 3) == sp.eye(3), " det =", sp.simplify(Om.det()))
print("  Omega == U13 :", sp.simplify(Om - U[0, 2]) == sp.zeros(3, 3))
print("  Omega 与 U12 生成的群阶:", len({sp.simplify(M) for M in [sp.eye(3), Om, Om**2]}))

# 是否 S3：U12 Om U12 = Omega^2 ?
print("  U12 Omega U12 == Omega^-1 ?", sp.simplify(U[0, 1] * Om * U[0, 1] - Om.inv()) == sp.zeros(3, 3))
S3 = {sp.simplify(sp.eye(3))}
for gen in (U[0, 1], Om):
    cur = {sp.simplify(sp.eye(3))}
    for _ in range(6):
        cur = {sp.simplify(a * b) for a in cur for b in list(cur) + [sp.simplify(gen)]}
    S3 |= cur
print("  由 U12 与 Omega 生成的不同矩阵数 =", len(S3), "（S3=6, Z3=3, 含反射的6阶）")

# lambda=1 本征向量（Z3 不变的民主方向？）
ns = (Om - sp.eye(3)).nullspace()
print("\n(Omega - I) 零空间:", [sp.simplify(v.T) for v in ns])
P1 = sp.simplify((Om ** 2 + Om + sp.eye(3)) / 3)
print("P_1 =")
print(P1)
print("P_1 的像方向归一化:", [sp.simplify((v / v.norm()).T) for v in P1.columnspace()])

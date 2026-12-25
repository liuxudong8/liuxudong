# -*- coding: utf-8 -*-
"""M6d-48c  精确核验（sympy）：三配对 Z3、Omega^3=I、|U|^2 的精确值、与 w 的一致性"""
import sympy as sp
from sympy.physics.wigner import wigner_3j

def cg(j1, m1, j2, m2, J, M):
    if abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return sp.Integer(0)
    return sp.sqrt(2 * J + 1) * (-1) ** (j1 - j2 + M) * wigner_3j(j1, j2, J, m1, m2, -M)

j = sp.Integer(1)
MV = [sp.Integer(1), sp.Integer(0), sp.Integer(-1)]
IDX = {m: i for i, m in enumerate(MV)}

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

# 状态用 (m1,m2,m3,m4) 的键代表基矢，转成 81 维列向量
def to_col(vec):
    keys = []
    for m1 in MV:
        for m2 in MV:
            for m3 in MV:
                for m4 in MV:
                    keys.append((m1, m2, m3, m4))
    return sp.Matrix([vec.get(k, sp.Integer(0)) for k in keys])

PAIRS = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]
B = [[to_col(state(sp.Integer(a), p)) for a in range(3)] for p in PAIRS]

print("--- 三个基的正交性（精确）---")
for i in range(3):
    G = sp.Matrix(3, 3, lambda a, b: sp.simplify((B[i][a].T * B[i][b])[0]))
    print("   基%d : G = I ? %s" % (i + 1, sp.simplify(G - sp.eye(3)) == sp.zeros(3, 3)))

def ov(i, k):
    return sp.Matrix(3, 3, lambda a, b: sp.simplify((B[i][a].T * B[k][b])[0]))

U12, U13, U23 = ov(0, 1), ov(0, 2), ov(1, 2)
for nm, U in (("U12", U12), ("U13", U13), ("U23", U23)):
    print("\n%s =" % nm)
    print(sp.simplify(U))
    print("  对称? %s  正交? %s  U^2=I? %s  迹=%s"
          % (sp.simplify(U - U.T) == sp.zeros(3, 3),
             sp.simplify(U.T * U - sp.eye(3)) == sp.zeros(3, 3),
             sp.simplify(U * U - sp.eye(3)) == sp.zeros(3, 3),
             sp.simplify(sp.trace(U))))

Om = sp.simplify(U12 * U23)
print("\nOmega = U12 U23 =")
print(sp.simplify(Om))
print("Omega^3 = I ? %s" % (sp.simplify(Om ** 3 - sp.eye(3)) == sp.zeros(3, 3)))
lam = sp.symbols('lam')
print("特征多项式 =", sp.factor(sp.expand((lam * sp.eye(3) - Om).det())))

# Z3 投影 P1 = (Om^2 + Om + I)/3
P1 = sp.simplify((Om ** 2 + Om + sp.eye(3)) / 3)
print("\nP_1 = (Om^2+Om+I)/3 =")
print(sp.simplify(P1))
p = [sp.simplify(P1[i, i]) for i in range(3)]
print("对角 p_i =", p)

# |U|^2 的精确结构：lambda=1 列 = p_i；共轭对每列 = (1-p_i)/2
Pmat = sp.Matrix(3, 3, lambda i, c: p[i] if c == 1 else sp.simplify((1 - p[i]) / 2))
print("\n|U|^2 (列序 ω^2, 1, ω) =")
print(sp.simplify(Pmat))
print("行和 =", [sp.simplify(sum(Pmat[i, c] for c in range(3))) for i in range(3)])
print("列和 =", [sp.simplify(sum(Pmat[i, c] for i in range(3))) for c in range(3)])

# lambda=omega 的本征向量，与 M6d-47 的 w 比
w3 = sp.sqrt(3)
om = sp.Rational(-1, 2) + sp.I * w3 / 2
Aom = sp.simplify(Om - om * sp.eye(3))
# 取零空间
ns = Aom.nullspace()
print("\n(Om - omega I) 的零空间维数 =", len(ns))
if ns:
    v = sp.simplify(ns[0])
    v = v / v[0]
    print("归一化到首元 = 1 的本征向量 =", sp.simplify(v))
    wref = sp.Matrix([sp.Rational(2, 3), -sp.I, -sp.sqrt(5) / 3])
    wref = wref / wref[0]
    print("M6d-47 的 w (首元=1)     =", sp.simplify(wref))
    print("比值 =", [sp.simplify(v[i] / wref[i]) for i in range(3)])

print("\n角度 arcsin 精确值:")
for i in range(3):
    for c in range(3):
        val = sp.nsimplify(Pmat[i, c]) if False else Pmat[i, c]
        print("   [%d,%d] |U|^2=%s  |U|=%s  arcsin=%.6f deg"
              % (i, c, val, sp.sqrt(val), float(sp.asin(sp.sqrt(val)) * 180 / sp.pi)))

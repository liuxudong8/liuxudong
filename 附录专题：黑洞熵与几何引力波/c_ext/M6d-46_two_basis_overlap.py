# -*- coding: utf-8 -*-
"""M6d-46  v2：不猜 9j 公式，直接从 CG 系数显式构造 4 价顶点的两种耦合基，算重叠。

  basis A: |(12)a , (34)a ; 00>     basis B: |(13)b , (24)b ; 00>
  两者都是同一 4 价 intertwiner 空间的正交基；U_ab = <A_a|B_b> 是纯数重耦合矩阵。
  j=1 时 a,b in {0,1,2} -> 3 维 = 三代。无任何自由参数、无味对称假设。
"""
import sympy as sp
from sympy.physics.wigner import wigner_3j, wigner_9j

def cg(j1, m1, j2, m2, J, M):
    if abs(m1) > j1 or abs(m2) > j2 or abs(M) > J:
        return sp.Integer(0)
    return sp.sqrt(2 * J + 1) * (-1) ** (j1 - j2 + M) * wigner_3j(j1, j2, J, m1, m2, -M)

def mvals(j):
    n = int(2 * j) + 1
    return [sp.Rational(-int(2 * j) + 2 * i, 2) for i in range(n)]

def state(j, a, pair):
    """|(i1 i2)a, (i3 i4)a; 00>,  pair=(i1,i2,i3,i4) 给出腿的角色分配"""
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
                    key = tuple(legs)
                    # (a M)(a -M) -> 00 的相位 (-1)^(a-M)，M = m1+m2
                    ph = (-1) ** (a - (m1 + m2))
                    vec[key] = vec.get(key, 0) + ph * c12 * c34
    # 耦合 (a M)(a -M) -> 00 的系数
    s = sp.sqrt(2 * a + 1)
    return {k: sp.nsimplify(sp.simplify(v / s)) for k, v in vec.items() if sp.simplify(v) != 0}

def inner(u, v):
    tot = sp.Integer(0)
    for k in set(u) | set(v):
        tot += u.get(k, 0) * v.get(k, 0)
    return sp.simplify(tot)

for j in [sp.Rational(1, 2), sp.Integer(1), sp.Rational(3, 2)]:
    amax = int(2 * j)
    As = {a: state(j, sp.Rational(a), (0, 1, 2, 3)) for a in range(amax + 1)}
    Bs = {a: state(j, sp.Rational(a), (0, 2, 1, 3)) for a in range(amax + 1)}
    n = amax + 1
    print("=" * 74)
    print("j = %s   维数 = %d" % (j, n))
    gA = sp.Matrix(n, n, lambda i, k: inner(As[i], As[k]))
    gB = sp.Matrix(n, n, lambda i, k: inner(Bs[i], Bs[k]))
    print("  A 基 Gram - I 最大元:", max(abs(gA[i, k] - (1 if i == k else 0)) for i in range(n) for k in range(n)))
    print("  B 基 Gram - I 最大元:", max(abs(gB[i, k] - (1 if i == k else 0)) for i in range(n) for k in range(n)))
    U = sp.Matrix(n, n, lambda i, k: inner(As[i], Bs[k]))
    O = sp.simplify(U * U.T)
    err = max(abs(O[i, k] - (1 if i == k else 0)) for i in range(n) for k in range(n))
    print("  ||U U^T - I||_max =", err)
    print("  U =")
    for i in range(n):
        print("     ", [sp.nsimplify(U[i, k]) for k in range(n)])
    print("  |U_ij|^2 (精确, 排序):", sorted({sp.nsimplify(sp.simplify(U[i, k] ** 2)) for i in range(n) for k in range(n)}, key=lambda x: float(x)))
    # 与 9j 公式对照，确定正确归一化
    print("  9j 公式对照 (a,b) -> U/9j 之比:")
    for i in range(n):
        for k in range(n):
            nine = wigner_9j(j, j, sp.Rational(i), j, j, sp.Rational(i), sp.Rational(k), sp.Rational(k), 0)
            if nine != 0:
                r = sp.nsimplify(sp.simplify(U[i, k] / nine))
                print("     a=%d b=%d : U=%s  9j=%s  U/9j=%s" % (i, k, sp.nsimplify(U[i, k]), nine, r))

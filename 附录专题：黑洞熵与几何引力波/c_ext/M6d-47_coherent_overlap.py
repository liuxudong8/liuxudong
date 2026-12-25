# -*- coding: utf-8 -*-
"""M6d-47  相干态基 vs 耦合基：<a|j,n> 三个数
  j=1，4 腿，法向取正四面体外向法向（两两点积 = -1/3）。
  LS 相干态：|C> = P_0 (x)_i |j n_i>,  P_0 = 投影到 J=0
  系数 x_a = <A_a|C>,  A_a 是 (12)(34) 耦合基（M6d-46 显式构造）
把 24 种“法向->腿”的配对全部枚举，看模方三元组是否唯一。
"""
import numpy as np, itertools
import sympy as sp
from sympy.physics.wigner import wigner_3j

# ---------- 1. 耦合基 A_a（sympy 精确） ----------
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
MS = [1, 0, -1]                      # m 列表
IDX = {m: i for i, m in enumerate(MS)}   # m -> 0,1,2

def to_np(vec):
    arr = np.zeros((3, 3, 3, 3), dtype=complex)
    for k, v in vec.items():
        arr[IDX[int(k[0])], IDX[int(k[1])], IDX[int(k[2])], IDX[int(k[3])]] = complex(v)
    return arr

A = [to_np(state(J, sp.Rational(a), (0, 1, 2, 3))) for a in range(3)]

# ---------- 2. LS 相干态 ----------
def d1(theta):
    """d^1_{m,m'}(theta)，行列按 m=1,0,-1"""
    c, s = np.cos(theta), np.sin(theta)
    return np.array([[(1 + c) / 2, -s / np.sqrt(2), (1 - c) / 2],
                     [s / np.sqrt(2), c, -s / np.sqrt(2)],
                     [(1 - c) / 2, s / np.sqrt(2), (1 + c) / 2]], dtype=complex)

def leg_vec(n):
    """<j m | j n> = e^{-i m phi} d^1_{m,1}(theta)，返回按 m=1,0,-1 的 3 向量"""
    n = np.asarray(n, dtype=float)
    n = n / np.linalg.norm(n)
    theta = np.arccos(np.clip(n[2], -1, 1))
    phi = np.arctan2(n[1], n[0])
    D = d1(theta)[:, 2]              # m' = +1 那一列
    return np.array([np.exp(-1j * m * phi) * D[IDX[m]] for m in MS])

TET = [np.array(v, dtype=float) / np.sqrt(3) for v in
       [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
print("四面体法向两两点积：", sorted({round(float(np.dot(TET[i], TET[j])), 9)
                                     for i in range(4) for j in range(4) if i != j}))
print("对应夹角 =", round(float(np.degrees(np.arccos(-1/3))), 4), "deg")

def product_state(normals):
    v = np.zeros((3, 3, 3, 3), dtype=complex)
    L = [leg_vec(n) for n in normals]
    for i, mi in enumerate(MS):
        for k, mk in enumerate(MS):
            for l, ml in enumerate(MS):
                for q, mq in enumerate(MS):
                    v[i, k, l, q] = L[0][i] * L[1][k] * L[2][l] * L[3][q]
    return v

def overlaps(v):
    return np.array([np.vdot(A[a], v) for a in range(3)])

# ---------- 3. 枚举 24 种配对 ----------
results = {}
for perm in itertools.permutations(range(4)):
    normals = [TET[perm[i]] for i in range(4)]
    v = product_state(normals)
    x = overlaps(v)
    nrm = np.linalg.norm(x)
    p = np.abs(x) ** 2 / nrm ** 2
    key = tuple(np.round(np.sort(p), 6))
    results.setdefault(key, []).append((perm, p, np.linalg.norm(v)))

print("\n--- 24 种配对下 |x_a|^2 的不同结果 ---")
for key, lst in sorted(results.items(), key=lambda kv: -len(kv[1])):
    print("  %d 种配对 -> |x|^2(排序) = %s" % (len(lst), key))
    for perm, p, nv in lst[:2]:
        print("      例 perm=%s  p=%s  |v|=%s" % (perm, np.round(p, 6), round(float(nv), 6)))

print("\n--- 候选对账 ---")
CANDS = {
    "3/10": 0.3,
    "sin^2_12 脚本版": 0.306524758,
    "E-05 反解": (24 * np.pi / 137.035999177) ** 2,
    "GR 1/(2+phi)": 1 / (2 + (1 + 5 ** 0.5) / 2),
    "TBM 1/3": 1 / 3,
    "1/4": 0.25,
}
allp = sorted({round(float(x), 6) for lst in results.values() for _, p, _ in lst for x in p})
print("  出现的全部 |x|^2 值:", allp)
for nm, c in CANDS.items():
    for val in allp:
        if abs(val - c) < 2e-3:
            print("   命中: %s = %.6f  vs  %s = %.6f   d=%.2e" % (val, val, nm, c, abs(val - c)))

# -*- coding: utf-8 -*-
"""B' 断点: λ⁻ 锚 (11 值, KEY_FACTS verbatim) 做 fit + 分布关系 + σ 值级检验.
判别: λ⁻ 过而 λ⁺ 挂 ⟹ plus 投影/σ 问题; 都挂 ⟹ 求值层 (w3/类坐标/配对) 系统错."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, heilbronn_cremona)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

def fit_from(anchors):
    """正规方程精确解: A^t A φ = A^t b (Fraction 高斯)."""
    rows, bv = [], []
    for r, a in anchors.items():
        rows.append(w3(r)); bv.append(a)
    m = len(rows)
    A = [[sum(rows[k][i] * rows[k][j] for k in range(m)) for j in range(d3)] for i in range(d3)]
    bb = [sum(rows[k][i] * bv[k] for k in range(m)) for i in range(d3)]
    aug = [A[i] + [bb[i]] for i in range(d3)]
    ech = gaussian(aug)
    phi = [F(0)] * d3
    for row in reversed(ech):
        pv = next((c for c in range(d3 + 1) if row[c] != 0), None)
        if pv is None or pv == d3:
            continue
        s = sum(row[j] * phi[j] for j in range(pv + 1, d3))
        phi[pv] = (row[d3] - s) / row[pv]
    return phi

def lv(phi, r):
    w = w3(r)
    return sum(phi[k] * w[k] for k in range(d3))

# λ⁻ 锚: [0,0,1/2,1/2,0,0,-1/2,-1/2,0,0,0] for i=1..11 (r=1 → 0)
anch_minus = {}
vals = [F(0), F(0), F(1, 2), F(1, 2), F(0), F(0), F(-1, 2), F(-1, 2), F(0), F(0), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i)
    r = F(r.numerator % r.denominator, r.denominator)
    anch_minus[r] = v

phi_m = fit_from(anch_minus)
print("λ⁻ 锚 fit φ⁻ (free3 基) =", phi_m, "  (KEY_FACTS 记录 φ⁻ = [−1/2, 0, 0])")

# 1) 锚残差
bad = 0
for r, a in anch_minus.items():
    if lv(phi_m, r) != a:
        bad += 1
print("λ⁻ 锚残差非零数:", bad, " (应 0)")

# 2) 分布关系 (直接推导形式): a_p·λ(r) = λ(pr) + Σ_k λ((r+k)/p)
p, ap = 3, -1
print("\n分布关系 a_p·λ⁻(r) = λ⁻(pr) + Σλ⁻((r+k)/p):")
for r in [F(1, 2), F(1, 3), F(0), F(1, 9), F(2, 3)]:
    lhs = ap * lv(phi_m, r)
    rhs = lv(phi_m, p * r) + sum(lv(phi_m, (r + F(k)) / p) for k in range(p))
    print("  r=%s: a_p·λ⁻=%s  Σ=%s  一致: %s" % (r, lhs, rhs, lhs == rhs))

# 3) σ 值级特征: sign=−1 ⟹ λ⁻(σx) = −λ⁻(x); σ(r) 在路径 {∞,r} 上 = (c:d)→(−c:d) 置换
#    对"有理点 r"的链: σ{∞,r} = {∞, σ(r)}? 直接数值检查 λ⁻(−r) vs λ⁻(r)
print("\nσ 值级 (sign=−1): λ⁻(−1/3) ?= −λ⁻(1/3):",
      lv(phi_m, F(-1, 3)), "vs", -lv(phi_m, F(1, 3)))
print("  λ⁻(−1/2) ?= −λ⁻(1/2):", lv(phi_m, F(-1, 2)), "vs", -lv(phi_m, F(1, 2)))

# 4) 联合求解: λ⁻ 锚 + 分布 (增广秩)
rows, bvec = [], []
for r, a in anch_minus.items():
    rows.append(w3(r)); bvec.append(a)
for r in [F(1, 2), F(1, 3), F(0)]:
    coeff = [ap * w3(r)[k] - w3(p * r)[k] - sum(w3((r + F(k)) / p)[k] for k in range(p))
             for k in range(d3)]
    rows.append(coeff); bvec.append(F(0))
aug = [rows[i] + [bvec[i]] for i in range(len(rows))]
echj = gaussian(aug)
rk = sum(1 for row in echj if any(c != 0 for c in row))
inc = any(all(c == 0 for c in row[:-1]) and row[-1] != 0 for row in echj)
print("\n联合 (λ⁻锚+分布) 增广秩:", rk, " 一致:", not inc)

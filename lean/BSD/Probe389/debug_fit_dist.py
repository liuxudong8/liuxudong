# -*- coding: utf-8 -*-
"""联合求解: 锚方程 + 分布关系方程 (都是 φ⁺ 的线性约束).
若存在唯一解 ⟹ fit 或实现有 bug; 若无解 ⟹ 锚与分布矛盾 (锚错/公式错)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords, expand_path)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

p = 3
ap = -1
anchors = {F(1, i): a for i, a in zip(
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
     F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)])}
# 注意: 锚键 r=1 实为 0 (mod 1)
anchors[F(0)] = anchors[F(1)]

# 建立方程 A·φ = b:
#  锚: w3(r)·φ = 锚(r)
#  分布: (a_p·w3(r) − w3(p·r) − Σ_k w3((r+k)/p))·φ = 0
rows, bvec = [], []
for r, a in anchors.items():
    rows.append(w3(r)); bvec.append(a)
dist_rs = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 5)]
for r in dist_rs:
    coeff = [ap * w3(r)[k] - w3(p * r)[k] - sum(w3((r + F(k)) / p)[k] for k in range(p))
             for k in range(d3)]
    rows.append(coeff); bvec.append(F(0))

print("方程数:", len(rows), " 未知数:", d3)
# 高斯消元看秩与一致性
aug = [rows[i] + [bvec[i]] for i in range(len(rows))]
ech = gaussian(aug)
rk = sum(1 for row in ech if any(c != 0 for c in row))
print("增广矩阵秩:", rk)
# 检查一致性: 若有 0 行且 RHS ≠ 0 → 矛盾
inconsistent = False
for row in ech:
    if all(c == 0 for c in row[:-1]) and row[-1] != 0:
        inconsistent = True
        print("  矛盾行:", row)
print("系统一致:", not inconsistent)
# 解空间 (若秩=3 唯一解)
if rk == d3:
    phi = [F(0)] * d3
    for row in reversed(ech):
        pivot = next((c for c in range(d3 + 1) if row[c] != 0), None)
        if pivot is None or pivot == d3:
            continue
        s = sum(row[j] * phi[j] for j in range(pivot + 1, d3))
        phi[pivot] = (row[d3] - s) / row[pivot]
    print("联合解 φ⁺ =", phi, " (锚拟合解 = [−1/2, −1, 1/5])")
    # 残差
    for r in dist_rs:
        rhs_dist = sum(phi[k] * (ap * w3(r)[k] - w3(p * r)[k] - sum(w3((r + F(kk)) / p)[k] for kk in range(p))) for k in range(d3))
        print("  分布残差 r=%s: %s" % (r, rhs_dist))
    bad = 0
    for r, a in anchors.items():
        v = sum(phi[k] * w3(r)[k] for k in range(d3))
        if v != a:
            bad += 1
    print("  锚残差非零数:", bad)

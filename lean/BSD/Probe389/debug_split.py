# -*- coding: utf-8 -*-
"""分而治之: 归一化 + p=2 分布 vs 归一化 + p=3 分布 — 各自秩与一致性."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

def solve(rows, bvec):
    aug = [rows[i] + [bvec[i]] for i in range(len(rows))]
    ech = gaussian(aug)
    rk = sum(1 for row in ech if any(c != 0 for c in row))
    inc = any(all(c == 0 for c in row[:-1]) and row[-1] != 0 for row in ech)
    phi = None
    if rk == d3 and not inc:
        phi = [F(0)] * d3
        for row in reversed(ech):
            pv = next((c for c in range(d3 + 1) if row[c] != 0), None)
            if pv is None or pv == d3:
                continue
            s = sum(row[j] * phi[j] for j in range(pv + 1, d3))
            phi[pv] = (row[d3] - s) / row[pv]
    return rk, inc, phi

# 基准: 归一化
base_rows = [w3(F(0))]
base_b = [F(1, 5)]
for p, ap in [(2, -2), (3, -1)]:
    rs = [list(r) for r in base_rows]; bs = list(base_b)
    for r in [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9)]:
        coeff = [ap * w3(r)[j] - w3(p * r)[j] - sum(w3((r + F(m)) / p)[j] for m in range(p))
                 for j in range(d3)]
        rs.append(coeff); bs.append(F(0))
    rk, inc, phi = solve(rs, bs)
    print("归一化 + p=%d 分布 (%d 方程): 秩 %d, 一致 %s, 解 %s" % (p, len(rs), rk, not inc, phi))

# 纯分布 (无归一化) 各 p — 看秩 (Hecke 特征空间)
for p, ap in [(2, -2), (3, -1)]:
    rs, bs = [], []
    for r in [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5)]:
        coeff = [ap * w3(r)[j] - w3(p * r)[j] - sum(w3((r + F(m)) / p)[j] for m in range(p))
                 for j in range(d3)]
        rs.append(coeff); bs.append(F(0))
    rk, inc, phi = solve(rs, bs)
    print("纯 p=%d 分布: 秩 %d, 一致 %s, 解 %s" % (p, rk, not inc, phi))

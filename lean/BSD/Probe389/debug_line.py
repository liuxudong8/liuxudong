# -*- coding: utf-8 -*-
"""特征线检验: 纯分布解空间 (1 维) 的基 φ₀, 与 11 锚值的比例模式.
若 φ₀·w3(1/i) = c·锚(i) 对所有 i ⟹ 分布公式对、锚对, 归一化由 c 定;
若比例不齐 ⟹ 分布公式/w3 错."""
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

anch = {}
vals = [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
        F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch[r] = v

# 纯 p=2 + p=3 分布联合解空间
rows = []
for p, ap in [(2, -2), (3, -1)]:
    for r in [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5)]:
        coeff = [ap * w3(r)[j] - w3(p * r)[j] - sum(w3((r + F(m)) / p)[j] for m in range(p))
                 for j in range(d3)]
        rows.append(coeff)
ech = gaussian(rows)
# 解空间基
free = [c for c in range(d3) if all(row[c] == 0 for row in ech)]
print("分布方程 (p=2,3 联合) 秩:", sum(1 for row in ech if any(c != 0 for c in row)))
print("自由变量:", free)
# 构造解 φ₀: 设自由变量 = 1
phi0 = [F(0)] * d3
phi0[free[0]] = F(1)
for row in reversed(ech):
    pv = next((c for c in range(d3) if row[c] != 0), None)
    if pv is None or pv in free:
        continue
    s = sum(row[j] * phi0[j] for j in range(d3))
    phi0[pv] = -s / row[pv]
print("特征线基 φ₀ =", phi0)

# 比例模式: φ₀·w3(1/i) / 锚(i) — 对所有锚
print("\n比例检验 (φ₀·w3(r) = c·锚(r) ?):")
c_vals = []
for r, v in anch.items():
    val = sum(phi0[j] * w3(r)[j] for j in range(d3))
    c = None if v == 0 else val / v
    c_vals.append(c)
    print("  r=%-5s 锚=%-6s φ₀·w3=%-7s 比=%-7s" % (r, v, val, c))
cs = [c for c in c_vals if c is not None]
print("\n非零比例集合:", cs)
print("比例全部相等:", all(c == cs[0] for c in cs))

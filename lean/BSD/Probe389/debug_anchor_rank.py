# -*- coding: utf-8 -*-
"""锚点秩 + σ 链等价 + 联合求解 (修正分布公式, 无遮蔽 bug):
1. 11 个 λ⁺ 锚点 (w3 向量) 的秩 — 若 <3, fit 解不唯一, φ⁺ 可能 ≠ 真 λ⁺
2. σ·expand({∞,1/3}) 类坐标 vs expand({∞,−1/3}) — σ 值级关系的正确形式
3. 锚+分布(修正)+σ 联合求解 λ⁺ — 唯一性 + 锚匹配"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, sigma_matrix)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)
n = len(reps)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

# 1) 锚点秩
anch_p = {}
vals = [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
        F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch_p[r] = v
rows = [w3(r) for r in anch_p]
ech = gaussian(rows)
rk_anchor = sum(1 for row in ech if any(c != 0 for c in row))
print("λ⁺ 锚点 w3 向量秩:", rk_anchor, " (11 点, 3 维空间)")

# 2) σ·chain vs chain'
def sig_chain_cc(r):
    """σ·expand({∞,r}) 的类坐标: (c:d)→(−c:d) 置换后约化."""
    chain = expand_path(None, r, reps, Nv)          # n 维
    sgn = [F(0)] * n
    for j, c in enumerate(chain):
        if c == 0:
            continue
        g = reps[j]                                  # (c0:d0)
        c0, d0 = g
        nc = (-c0) % Nv
        nd = d0 % Nv
        if nd == 0:
            ng = (1, 0)
        else:
            ng = (nc, 1) if False else (nc, 1)
        # norm 归一化到代表元
        inv = pow(nd, -1, Nv)
        ng = ((nc * inv) % Nv, 1)
        sgn[idx[ng]] += c
    return class_coords(sgn, ech3, free3)

for r in [F(1, 3), F(1, 2), F(0)]:
    a = sig_chain_cc(r)
    b = w3(F(-1) * r)
    print("r=%s: σ·chain cc=%s  chain(−r) cc=%s  相等: %s" % (r, a, b, a == b))

# 3) 联合求解 (修正分布公式 + σ 值级方程)
rows_j, bvec = [], []
for r, v in anch_p.items():
    rows_j.append(w3(r)); bvec.append(v)
p, ap = 3, -1
for r in [F(1, 2), F(1, 3), F(0), F(1, 9), F(2, 3)]:
    coeff = [ap * w3(r)[j] - w3(p * r)[j] - sum(w3((r + F(m)) / p)[j] for m in range(p))
             for j in range(d3)]
    rows_j.append(coeff); bvec.append(F(0))
# σ 值级 (若 σ·chain ≡ chain(−r)): φ⁺·(w3(1/3) − w3(−1/3)) = 0
for r in [F(1, 3), F(1, 2)]:
    sig_eq = [w3(r)[j] - w3(F(-1) * r)[j] for j in range(d3)]
    rows_j.append(sig_eq); bvec.append(F(0))

aug = [rows_j[i] + [bvec[i]] for i in range(len(rows_j))]
echj = gaussian(aug)
rk = sum(1 for row in echj if any(c != 0 for c in row))
inc = any(all(c == 0 for c in row[:-1]) and row[-1] != 0 for row in echj)
print("\n联合 (锚+分布+σ) 增广秩:", rk, " 一致:", not inc)
if rk == d3 and not inc:
    phi = [F(0)] * d3
    for row in reversed(echj):
        pv = next((c for c in range(d3 + 1) if row[c] != 0), None)
        if pv is None or pv == d3:
            continue
        s = sum(row[j] * phi[j] for j in range(pv + 1, d3))
        phi[pv] = (row[d3] - s) / row[pv]
    print("联合解 φ⁺* =", phi, " (旧 fit φ⁺ = [−1/2, −1, 1/5])")
    # 锚匹配检验
    bad = [r for r, v in anch_p.items() if sum(phi[j] * w3(r)[j] for j in range(d3)) != v]
    print("新 φ⁺* 锚匹配失败点数:", len(bad), bad[:5])

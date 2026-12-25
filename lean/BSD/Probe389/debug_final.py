# -*- coding: utf-8 -*-
"""决定性: 用公理 (非锚拟合) 解 λ⁺ 泛函.
约束: ① Hecke 分布 p=2,3 (a₂=−2, a₃=−1): a_p·φ·w3(r) = φ·w3(pr) + Σ_m φ·w3((r+m)/p)
      ② σ 链级特征: φ·(w3(σ·chain(r)) − w3(chain(r))) = 0
      ③ 归一化: φ·w3(0) = 1/5  (λ⁺(0) = L(E,1)/Ω, 锚 i=1)
解唯一性 + 是否匹配其余 10 个锚 ⟹ 区分"锚错"与"fit 基/配对错"."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords, expand_path)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)
n = len(reps)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

def sig_cc(chain):
    """σ·chain 的类坐标: (c:d)→(−c:d) 置换后约化."""
    sgn = [F(0)] * n
    for j, c in enumerate(chain):
        if c == 0:
            continue
        c0, d0 = reps[j]
        if d0 % Nv == 0:
            ng = (1, 0)
        else:
            inv = pow(d0, -1, Nv)
            ng = (((-c0) % Nv) * inv % Nv, 1)
        sgn[idx[ng]] += c
    return class_coords(sgn, ech3, free3)

# 锚 (10 个归一化检验点, 去掉 i=1 的归一化)
anch = {}
vals = [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
        F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch[r] = v

rows, bvec = [], []
# ③ 归一化
rows.append(w3(F(0))); bvec.append(F(1, 5))
# ① 分布 p=2,3
for p, ap in [(2, -2), (3, -1)]:
    for r in [F(1, 2), F(1, 3), F(0), F(1, 4)]:
        coeff = [ap * w3(r)[j] - w3(p * r)[j] - sum(w3((r + F(m)) / p)[j] for m in range(p))
                 for j in range(d3)]
        rows.append(coeff); bvec.append(F(0))
# ② σ 链级 (r=1/3, 1/2, 0) — 单独检验 (暂不入联合)
sig_check = []
for r in [F(1, 3), F(1, 2), F(0)]:
    chain = expand_path(None, r, reps, Nv)
    sc = sig_cc(chain)
    w = w3(r)
    sig_eq = [sc[j] - w[j] for j in range(d3)]
    sig_check.append(sig_eq)
    print("σ 链级方程 r=%s: 系数 %s" % (r, sig_eq))

aug = [rows[i] + [bvec[i]] for i in range(len(rows))]
ech = gaussian(aug)
rk = sum(1 for row in ech if any(c != 0 for c in row))
inc = any(all(c == 0 for c in row[:-1]) and row[-1] != 0 for row in ech)
print("公理系统: 方程 %d 个, 增广秩 %d, 一致: %s" % (len(rows), rk, not inc))
phi0 = [F(-1, 2), F(-1, 1), F(1, 5)]   # 旧 fit λ⁺
phi0m = [F(-1, 2), F(0), F(0)]          # fit λ⁻
print("σ 链级方程被 φ⁺(旧fit) 满足:",
      [sum(phi0[j]*e[j] for j in range(d3)) for e in sig_check])
print("σ 链级方程被 φ⁻ 满足:",
      [sum(phi0m[j]*e[j] for j in range(d3)) for e in sig_check])
print("矛盾行:")
for row in ech:
    if all(c == 0 for c in row[:-1]) and row[-1] != 0:
        print("  ", row)
if rk == d3 and not inc:
    phi = [F(0)] * d3
    for row in reversed(ech):
        pv = next((c for c in range(d3 + 1) if row[c] != 0), None)
        if pv is None or pv == d3:
            continue
        s = sum(row[j] * phi[j] for j in range(pv + 1, d3))
        phi[pv] = (row[d3] - s) / row[pv]
    print("公理解 φ⁺* =", phi, " (锚 fit φ⁺ = [−1/2, −1, 1/5])")
    # 检验分布 (值级, 独立复核)
    okd = True
    for p, ap in [(2, -2), (3, -1)]:
        for r in [F(1, 2), F(1, 3), F(0), F(1, 9)]:
            lhs = ap * sum(phi[j] * w3(r)[j] for j in range(d3))
            rhs = sum(phi[j] * w3(p * r)[j] for j in range(d3)) + sum(
                sum(phi[j] * w3((r + F(m)) / p)[j] for j in range(d3)) for m in range(p))
            if lhs != rhs:
                okd = False
                print("  分布 p=%d r=%s 失败: %s vs %s" % (p, r, lhs, rhs))
    print("公理解值级分布复核:", "全过" if okd else "有失败")
    # 锚匹配
    miss = []
    for r, v in anch.items():
        val = sum(phi[j] * w3(r)[j] for j in range(d3))
        if val != v:
            miss.append((r, v, val))
    print("锚匹配失败点数:", len(miss), " (共 11)")
    for r, v, val in miss[:8]:
        print("  r=%s 锚=%s 公理值=%s" % (r, v, val))

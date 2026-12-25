# -*- coding: utf-8 -*-
"""决定性: 修正链缺项检验.
Cremona (2.1.8): {0,α} = Σ_{j=−1}^k (M_j) 含 j=−1,j=0 两项 (1:0) 类 ⟹ {∞,r} 正确
= 我的 expand_path + 2·(1:0). 在 free3 类坐标: 常数偏移 [0,0,2].
重新 fit λ⁺ (修正 w3), 检验放大分布."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def w3m(r):
    """我的 (未修正) 类坐标."""
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

# (1:0) 的类坐标: (1:0) = −(0:1) (2-term), (0:1) 类坐标 = [0,0,−1] ⟹ (1:0) = [0,0,1]
c10 = [F(0), F(0), F(1)]
print("常数偏移 2(1:0) 类坐标 =", [2 * v for v in c10])

def w3f(r):
    """修正类坐标: 我的 + 2(1:0)."""
    w = w3m(r)
    return [w[j] + 2 * c10[j] for j in range(d3)]

def fit_from(wfunc, anchors):
    rows, bv = [], []
    for r, a in anchors.items():
        rows.append(wfunc(r)); bv.append(a)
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

anch = {}
vals = [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
        F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch[r] = v

for name, wf in [("未修正", w3m), ("修正(+2(1:0))", w3f)]:
    phi = fit_from(wf, anch)
    print("\n===== %s =====" % name)
    print("φ =", phi)
    # 锚复验
    bad = sum(1 for r, v in anch.items()
              if sum(phi[j] * wf(r)[j] for j in range(d3)) != v)
    print("锚失败:", bad)
    # 放大分布
    pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5), F(2, 3), F(5, 6), F(1, 7)]
    db = 0
    for p, ap in [(2, -2), (3, -1)]:
        for r in pts:
            lhs = ap * sum(phi[j] * wf(r)[j] for j in range(d3))
            rhs = sum(phi[j] * wf(p * r)[j] for j in range(d3)) + sum(
                sum(phi[j] * wf((r + F(m)) / p)[j] for j in range(d3)) for m in range(p))
            if lhs != rhs:
                db += 1
                print("  分布挂 p=%d r=%s: %s vs %s" % (p, r, lhs, rhs))
    print("放大分布失败:", db, "/ 18")

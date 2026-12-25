# -*- coding: utf-8 -*-
"""λ⁺ 锚 fit 复验: 用 debug_minus_dist 的 fit_from (正规方程) 解 φ⁺, 打印 11 锚值."""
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

def fit_from(anchors):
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

anch = {}
vals = [F(1, 5), F(-4, 5), F(-3, 10), F(7, 10), F(6, 5), F(6, 5),
        F(7, 10), F(-3, 10), F(-4, 5), F(1, 5), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch[r] = v

phi = fit_from(anch)
print("fit φ⁺ =", phi)
print("\n11 锚值复验 (r, 锚, 求值, 差):")
bad = 0
for r in [F(0)] + [F(1, i) for i in range(2, 12)]:
    val = sum(phi[j] * w3(r)[j] for j in range(d3))
    ok = val == anch[r]
    if not ok:
        bad += 1
    print("  r=%-5s 锚=%-6s 求值=%-6s %s" % (r, anch[r], val, "✓" if ok else "✗"))
print("失败数:", bad)

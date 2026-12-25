# -*- coding: utf-8 -*-
"""调试: λ⁻ 联合求解秩 4 之谜 — 直接验证 φ⁻ 是否满足所有行."""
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

# φ⁻ (已 fit)
phi_m = [F(-1, 2), F(0), F(0)]

# 锚行
anch = {}
vals = [F(0), F(0), F(1, 2), F(1, 2), F(0), F(0), F(-1, 2), F(-1, 2), F(0), F(0), F(0)]
for i, v in zip(range(1, 12), vals):
    r = F(1, i); r = F(r.numerator % r.denominator, r.denominator)
    anch[r] = v

rows, bvec = [], []
for r, a in anch.items():
    rows.append(w3(r)); bvec.append(a)
p, ap = 3, -1
# 逐项打印 r=1/2 的分布展开 (定位 1 的来源)
r = F(1, 2)
print("r=1/2 逐项: lv(1/2)=", sum(phi_m[k]*w3(r)[k] for k in range(d3)))
print("  lv(3/2)=", sum(phi_m[k]*w3(p*r)[k] for k in range(d3)))
for k in range(p):
    rr = (r + F(k)) / p
    print("  lv((%s+%d)/3)=lv(%s)=" % (r, k, rr), sum(phi_m[k2]*w3(rr)[k2] for k2 in range(d3)))
print("  w3(3/2)=", w3(p * r), " w3(1/2)=", w3(r), " 差:", [w3(p*r)[i]-w3(r)[i] for i in range(d3)])
print("  w3((1:1)) 类坐标:", w3(F(1, 1)))
print("  直接打印 w3(1/6)=", w3(F(1, 6)), " w3(5/6)=", w3(F(5, 6)))
# coeff 手工展开
rr6 = (r + F(0)) / p; rr2 = (r + F(1)) / p; rr56 = (r + F(2)) / p
w6 = w3(rr6); w2 = w3(rr2); w56 = w3(rr56)
print("  手工 coeff[0] = ap·w3(r)[0] − w3(pr)[0] − (w6[0]+w2[0]+w56[0]) =",
      ap*w3(r)[0] - w3(p*r)[0] - (w6[0]+w2[0]+w56[0]))
print("  其中 w6=", w6, " w2=", w2, " w56=", w56)
for r in [F(1, 2), F(1, 3), F(0)]:
    coeff = [ap * w3(r)[k] - w3(p * r)[k] - sum(w3((r + F(k)) / p)[k] for k in range(p)) for k in range(d3)]
    print("coeff(r=%s) = %s   coeff·φ⁻ = %s" % (r, coeff, sum(phi_m[k]*coeff[k] for k in range(d3))))
    rows.append(coeff); bvec.append(F(0))

print("逐行验证 φ⁻:")
for i, (row, b) in enumerate(zip(rows, bvec)):
    val = sum(phi_m[k] * row[k] for k in range(d3))
    print("  行%d: φ⁻·row = %s  RHS = %s  满足: %s" % (i, val, b, val == b))

aug = [rows[i] + [bvec[i]] for i in range(len(rows))]
ech = gaussian(aug)
print("\n消元后各行:")
for row in ech:
    print("  ", row)
rk = sum(1 for row in ech if any(c != 0 for c in row))
print("秩:", rk)
inc = any(all(c == 0 for c in row[:-1]) and row[-1] != 0 for row in ech)
print("不一致:", inc)

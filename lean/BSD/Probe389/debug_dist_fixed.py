# -*- coding: utf-8 -*-
"""分布关系正确检验 (无 list 遮蔽 bug): a_p·λ(r) = λ(pr) + Σ_m λ((r+m)/p)
每一项都是完整内积 φ·w3(...). 对 φ⁺ 与 φ⁻."""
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

def lv(phi, r):
    return sum(phi[j] * w3(r)[j] for j in range(d3))

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]
phi_m = [F(-1, 2), F(0), F(0)]
pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5), F(2, 3), F(5, 6), F(1, 7)]

for name, phi in [("λ⁺", phi_p), ("λ⁻", phi_m)]:
    print("=====", name, "=====")
    allok = True
    for p, ap in [(2, -2), (3, -1)]:
        for r in pts:
            lhs = ap * lv(phi, r)
            rhs = lv(phi, p * r) + sum(lv(phi, (r + F(m)) / p) for m in range(p))
            ok = lhs == rhs
            if not ok:
                allok = False
                print("  挂 p=%d r=%-5s: %s vs %s" % (p, r, lhs, rhs))
    print("  全部通过" if allok else "  有失败")

# -*- coding: utf-8 -*-
"""验证 λ⁺ 泛函的周期-1 性质: λ⁺((1:1)) 应 = 0 (∫_0^1 f dz = 0 同余闭路)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path, expand0

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
n = len(reps)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, n)

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

w11 = class_coords(expand0(F(1), reps, Nv), ech3, free3)   # {0,1} = (1:1)
print("(1:1) 的 free3 坐标:", w11)
print("λ⁺((1:1)) = ⟨φ⁺, (1:1)⟩ =", sum(phi_p[k] * w11[k] for k in range(3)))

# 周期检验: λ⁺(1+1/27) vs λ⁺(1/27)
r1 = F(1, 27)
r2 = r1 + 1
w1 = class_coords(expand_path(None, r1, reps, Nv), ech3, free3)
w2 = class_coords(expand_path(None, r2, reps, Nv), ech3, free3)
lv1 = sum(phi_p[k] * w1[k] for k in range(3))
lv2 = sum(phi_p[k] * w2[k] for k in range(3))
print("λ⁺(1/27) =", lv1, "  λ⁺(1+1/27) =", lv2, "  差 =", lv2 - lv1)

# Sage 的 mod-1 归约: f(b/27) 用 b mod 27 → 检查 b=28 的情形
b = 28
print("λ⁺(28/27) [我的展开] =", sum(phi_p[k] * class_coords(expand_path(None, F(b, 27), reps, Nv), ech3, free3)[k] for k in range(3)))
print("λ⁺(1/27) [Sage mod-1] =", lv1)

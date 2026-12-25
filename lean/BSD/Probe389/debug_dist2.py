# -*- coding: utf-8 -*-
"""分布关系方向变体: 直接/逆/转置 Möbius, 含/不含 M·∞ 项.
找到使 a_p·λ⁺(r) = Σ_M (λ⁺(γ·r) − λ⁺(γ·∞)) 成立的 γ 形式."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, heilbronn_cremona)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lv(r):
    w = class_coords(expand_path(None, r, reps, Nv), ech3, free3)
    return sum(phi_p[k] * w[k] for k in range(3))

p = 3
ap = -1
H = heilbronn_cremona(p)

def minv(M):
    a, b, c, d = M
    det = a * d - b * c
    return (d // det, -b // det, -c // det, a // det)

def mobius(r, M):
    a, b, c, d = M
    return (a * r + b) / (c * r + d)

# 变体集:
#   V1: Σ_M λ(M·r)                       (直接, 无 ∞ 项)
#   V2: Σ_M (λ(M·r) − λ(M·∞))            (直接, 含 ∞ 项)
#   V3: Σ_M λ(M^{-1}·r)                  (逆, 无 ∞ 项)
#   V4: Σ_M (λ(M^{-1}·r) − λ(M^{-1}·∞))  (逆, 含 ∞ 项)
# 检查: a_p·λ(r) ?= 变体(r)
tests = [F(1, 2), F(1, 3), F(0), F(1, 9)]
variants = {
    "V1 直接无∞": lambda r, M: lv(mobius(r, M)),
    "V2 直接含∞": lambda r, M: lv(mobius(r, M)) - lv(mobius(F("inf"), M) if False else mobius(r, M) * 0 + 0),
    "V3 逆无∞": lambda r, M: lv(mobius(r, minv(M))),
    "V4 逆含∞": lambda r, M: lv(mobius(r, minv(M))),
}
# 手工实现 ∞ 项: λ(M·∞) = λ(a/c) (∞ 映射到 a/c)
def vin(r, M):   # 直接含 ∞
    a, b, c, d = M
    Mo = None if c == 0 else F(a, c)
    l = lv(mobius(r, M))
    if Mo is not None:
        l = l - lv(Mo)
    return l

def v4(r, M):    # 逆含 ∞
    a, b, c, d = minv(M)
    Mo = None if c == 0 else F(a, c)
    l = lv(mobius(r, M))
    if Mo is not None:
        l = l - lv(Mo)
    return l

variant_fns = {"V1": lambda r: sum(lv(mobius(r, M)) for M in H),
               "V2": lambda r: sum(vin(r, M) for M in H),
               "V3": lambda r: sum(lv(mobius(r, minv(M))) for M in H),
               "V4": lambda r: sum(v4(r, M) for M in H)}

for name, fn in variant_fns.items():
    ok = True
    for r in tests:
        lhs = ap * lv(r)
        rhs = fn(r)
        if lhs != rhs:
            ok = False
        print("%s r=%s: a_p·λ⁺=%s  Σ=%s  %s" % (name, r, lhs, rhs, "✓" if lhs == rhs else "✗"))
    print("%s 全部一致: %s" % (name, ok))
    print()

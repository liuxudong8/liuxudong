# -*- coding: utf-8 -*-
"""389a1 |Sel2| 三次域复算 — 第 2 阶段 (C): κ 类枚举 + 16 候选局部判定
E: y^2 = g(x),  g(x) = 4x^3 + 4x^2 - 8x + 1   (theta = beta/2 是 g 的根)
kappa(x) = [x - beta/2]  (A = Q(beta), beta 基)
res_p(delta) = 0  <=>  ∃ x ∈ E(Qp)/2 的好点:  s = delta/(x-beta/2) ∈ (A⊗Qp)*²
"""
from fractions import Fraction as Fr
import sel2_local as S

def g(x):
    return 4*x**3 + 4*x**2 - 8*x + 1

def mul_s(p, q):
    return S.mul(p, q)

def inv_el(z):
    return S.inv_frac(z)

# ---------- 16 候选 (与 sel2_candidates.py 一致) ----------
def build_candidates():
    def mul(p, q):
        c = [0]*5
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                c[i+j] += a*b
        c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
        c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
        return [c[0], c[1], c[2]]
    beta2 = mul([0,1,0],[0,1,0])
    gamma = mul([-19,16,5], [-3,-40,23])
    units = [(1,0,0), (-7,2,1), (-3,10,4), (1,-4,1)]
    cands = []
    for a in range(2):
        for b in range(2):
            for u in units:
                d = mul(mul(beta2 if a else [1,0,0], gamma if b else [1,0,0]), list(u))
                cands.append(tuple(d))
    return cands

CAND = build_candidates()
assert len(CAND) == 16, len(CAND)

# ---------- κ 类枚举 ----------
# p=389 好点: x in [0,389), g(x) != 0 mod 389, Legendre(g(x))=1
X389 = []
for x in range(389):
    gx = g(x) % 389
    if gx != 0 and S.legendre(gx, 389) == 1:
        X389.append(x)
print(f"p=389 好点 x 数: {len(X389)}")

# p=2 好点: x in Z2, g(x) ≡ 1 mod 8 (恒真) => x mod 2^K2 枚举 (kappa 类对高阶不敏感)
X2 = list(range(16))
print(f"p=2 好点 x 数: {len(X2)}")

# ---------- 判定 ----------
def res_ok(delta, p, xs):
    deltaF = [Fr(x) for x in delta]
    for x in xs:
        xb = [Fr(x), Fr(-1, 2), Fr(0)]      # x - beta/2
        inv = inv_el(xb)
        s = mul_s(deltaF, inv)
        if p == 389:
            ok = S.is_square_389(s)
        else:
            ok = S.is_square_2(s)
        if ok:
            return True
    return False

print("\n== 16 候选局部判定 ==")
sel = []
for i, d in enumerate(CAND):
    ok2 = res_ok(d, 2, X2)
    ok389 = res_ok(d, 389, X389)
    mark = ""
    if ok2 and ok389:
        sel.append(d)
        mark = "  <<< Sel2"
    print(f"  #{i:2d} delta={d}: p=2 {'OK' if ok2 else '--'}, p=389 {'OK' if ok389 else '--'}{mark}")

print(f"\n== |Sel2| 候选计数 = {len(sel)} (含平凡类 (1,0,0)? {'是' if (1,0,0) in sel else '否'}) ==")
for d in sel:
    print("   ", d)

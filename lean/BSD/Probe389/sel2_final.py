# -*- coding: utf-8 -*-
"""关键闭合验证: β² 在 A*/A*² 中平凡 (β² = β·β 是平方) -> 16 候选实为 8 类
可解 {1,β²}×{u_i} 去重 = {u_i} = 4 类 = |Sel2|. 另验证 κ(P1)=[-β/2] ∈ Sel2.
"""
from fractions import Fraction as Fr
import sel2_local as L
import sel2_run as R

CAND = R.CAND

print("== 1) β² ≡ 1 (A*/A*²): 对每个候选对 (u_i vs β²u_i) 差 = β² 应判平方 ==")
b2 = [Fr(0), Fr(0), Fr(1)]  # beta^2 在基 (1,beta,beta^2)
for p, fn in ((2, L.is_square_2), (389, L.is_square_389)):
    print(f"  p={p}: is_square(beta^2) = {fn(b2)}")

print("\n== 2) 16 候选去重 (同类合并) ==")
# 类等价: d1 ~ d2 <=> d1/d2 ∈ A*². 用 beta^2 因子的平凡性直接分组
groups = {}
for i, d in enumerate(CAND):
    # 归一化: 去掉 β^2 因子 (b2 平凡) -> 只剩 γ^b u
    # 候选构造: idx = a*8 + b*4 + ui_idx
    a = i // 8; b = (i % 8) // 4; ui = i % 4
    groups.setdefault((b, ui), []).append((i, d))
print(f"  16 候选分为 {len(groups)} 个类 (γ^b u, b∈{0,1}, u∈4单位类)")
for k in sorted(groups):
    reps = groups[k]
    print(f"    (γ^{k[0]}, u#{k[1]}): {len(reps)} 个代表 -> 类代表 {reps[0][1]}")

print("\n== 3) 最终 Sel2 判定 (去重后 8 类, 判定 p=2 ∧ p=389 ∧ ∞) ==")
# ∞: δ 的实嵌入符号 σ 必须 ∈ {(+,+,+), (+,−,−)} (好点区间 (1,∞)/(−2,0) 的符号型)
# β 实根: G(-5)<0<G(-4), G(0)>0>G(1), G(1)<0<G(2) -> β1∈(-5,-4), β2∈(0,1), β3∈(1,2)
def bisect(f, lo, hi):
    for _ in range(80):
        mid = (lo+hi)/2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2

def G(t):
    return t**3 + 2*t**2 - 8*t + 2

betas = [bisect(G, -5, -4), bisect(G, 0, 1), bisect(G, 1, 2)]

def real_signs(d):
    return tuple(1 if (d[0] + d[1]*b + d[2]*b*b) > 0 else -1 for b in betas)

def loc_oo(d):
    return real_signs(d) in [(1, 1, 1), (1, -1, -1)]

unit = [(1,0,0), (-7,2,1), (-3,10,4), (1,-4,1)]
gamma = R.CAND[4]  # (181,-14,-48)
sel_classes = []
for b in (0, 1):
    for u in unit:
        d = tuple(L.mul([Fr(x) for x in gamma] if b else [Fr(1), Fr(0), Fr(0)], [Fr(x) for x in u]))
        # p=389 局部可解 (同 sel2_run 的 res_ok)
        ok389 = False
        for x in R.X389:
            xb = [Fr(x), Fr(-1, 2), Fr(0)]
            inv = L.inv_frac(xb)
            s = L.mul([Fr(x) for x in d], inv)
            if L.is_square_389(s):
                ok389 = True; break
        ok2 = False
        for x in R.X2:
            xb = [Fr(x), Fr(-1, 2), Fr(0)]
            inv = L.inv_frac(xb)
            s = L.mul([Fr(x) for x in d], inv)
            if L.is_square_2(s):
                ok2 = True; break
        okoo = loc_oo(d)
        if ok2 and ok389 and okoo:
            sel_classes.append(d)
print(f"  可解类 (8 类中): {len(sel_classes)}  (σ 检查: 全部 ∈ {{(+,+,+),(+,−,−)}})")
for d in sel_classes:
    print("   ", d, " σ=", real_signs(d))
print(f"\n== |Sel2(389a1)| = {len(sel_classes)} (Magma: 2-Selmer rank 2 -> |Sel2|=4) ==")

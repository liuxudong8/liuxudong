# -*- coding: utf-8 -*-
"""诊断: 256 个 (d1,d2) 对的局部状态"""
from fractions import Fraction as Fr
from sel2_qside import S2, loc_p, loc_oo

X2 = []
for n in range(0, 7):
    for a in range(-16, 2**(n+5)):
        X2.append(Fr(a, 2**n))
X2 += [Fr(-2), Fr(-1), Fr(0), Fr(1)]
X389 = [Fr(x, 1) for x in range(389)] + [Fr(-2), Fr(-1), Fr(0), Fr(1)]
X3 = [Fr(x, 1) for x in range(9)] + [Fr(-2), Fr(-1), Fr(0), Fr(1)]

print("3 个局部过 + 1 个不过 的对 (近可解):")
for d1 in S2:
    for d2 in S2:
        oks = [loc_p(d1, d2, 2, X2), loc_p(d1, d2, 3, X3), loc_p(d1, d2, 389, X389), loc_oo(d1, d2)]
        n = sum(oks)
        if n == 3:
            print(f"  ({d1},{d2}): 2={oks[0]} 3={oks[1]} 389={oks[2]} oo={oks[3]}")

print("\n2 个过的对 (计数):")
cnt = 0
for d1 in S2:
    for d2 in S2:
        oks = [loc_p(d1, d2, 2, X2), loc_p(d1, d2, 3, X3), loc_p(d1, d2, 389, X389), loc_oo(d1, d2)]
        if sum(oks) == 2:
            cnt += 1
print("  ", cnt)

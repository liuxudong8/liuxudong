# -*- coding: utf-8 -*-
"""暴力枚举判定器 (参数化 K) — 测 s = delta/(x-beta/2) 的平方性稳定性"""
from fractions import Fraction as Fr
import sel2_local as L
import sel2_run as R

def brute_sq_2(z, K):
    """暴力枚举 y ∈ Z2[beta]/2^K: y^2 ≡ z mod 2^K"""
    vs = [L.v_p_frac(c, 2) for c in z]
    m0 = 0
    for v in vs:
        if v is not None and v < 0 and -v > m0:
            m0 = -v
    zp = [c * Fr(2)**m0 for c in z]
    vp = None
    for i, c in enumerate(zp):
        v2 = L.v_p_frac(c, 2)
        if v2 is None:
            continue
        cand = 3*v2 + i
        if vp is None or cand < vp:
            vp = cand
    if vp is None:
        return False
    if m0 % 2 == 1 or vp % 2 == 1:
        return False
    b = [Fr(0), Fr(1), Fr(0)]
    binv = L.inv_frac(b)
    w = z
    for _ in range(vp):
        w = L.mul(w, binv)
    m = 2**K
    for c0 in range(1, m, 2):
        for c1 in range(m):
            for c2 in range(m):
                y2 = L.mul([Fr(c0), Fr(c1), Fr(c2)], [Fr(c0), Fr(c1), Fr(c2)])
                if L.congruent(y2, w, 2, K):
                    return True
    return False

# 关键 s: 候选 #0 (delta=1) 与 #8 (beta^2), 各取几个 x
tests = []
CAND = R.CAND
for idx in (0, 8, 1, 9):
    d = CAND[idx]
    deltaF = [Fr(x) for x in d]
    for x in (0, 1, 2, 5):
        xb = [Fr(x), Fr(-1, 2), Fr(0)]
        inv = L.inv_frac(xb)
        s = L.mul(deltaF, inv)
        tests.append((f"#{idx} x={x}", s))

print("== 暴力枚举 K 稳定性 (p=2) ==")
for name, s in tests:
    rs = [brute_sq_2(s, K) for K in (5, 6, 7)]
    stable = "稳定" if rs[0] == rs[1] == rs[2] else "变化!"
    print(f"  {name}: K5={rs[0]} K6={rs[1]} K7={rs[2]}  {stable}")

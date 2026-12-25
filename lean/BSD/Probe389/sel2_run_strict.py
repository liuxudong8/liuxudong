# -*- coding: utf-8 -*-
"""16 候选严格判定 (sel2_strict) — 对比 sel2_run 结果"""
from fractions import Fraction as Fr
import sel2_local as S
import sel2_strict as T
import sel2_run as R

def g(x):
    return R.g(x)

def res_ok_strict(delta, p, xs, use_strict=True):
    deltaF = [Fr(x) for x in delta]
    for x in xs:
        xb = [Fr(x), Fr(-1, 2), Fr(0)]      # x - beta/2
        inv = S.inv_frac(xb)
        s = S.mul(deltaF, inv)
        if p == 389:
            ok = T.is_square_389_strict(s) if use_strict else S.is_square_389(s)
        else:
            ok = T.is_square_2_strict(s) if use_strict else S.is_square_2(s)
        if ok:
            return True
    return False

X389 = R.X389
X2 = R.X2
CAND = R.CAND

print("== 16 候选: 严格 vs 旧 判定 ==")
for i, d in enumerate(CAND):
    ok2s = res_ok_strict(d, 2, X2, True)
    ok2o = res_ok_strict(d, 2, X2, False)
    ok389s = res_ok_strict(d, 389, X389, True)
    ok389o = res_ok_strict(d, 389, X389, False)
    diff = (ok2s != ok2o) or (ok389s != ok389o)
    mark = "  <-- 差异!" if diff else ""
    print(f"  #{i:2d} delta={d}: p=2 strict={ok2s} old={ok2o} | p=389 strict={ok389s} old={ok389o}{mark}")

sel = [d for d in CAND if res_ok_strict(d, 2, X2, True) and res_ok_strict(d, 389, X389, True)]
print(f"\n== 严格判定可解数 = {len(sel)} ==")
for d in sel:
    print("   ", d)

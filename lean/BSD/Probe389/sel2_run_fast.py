# -*- coding: utf-8 -*-
"""sq2_fast 完整判定 16 候选 (p=2) + p=389 复核 — 输出到文件"""
from fractions import Fraction as Fr
import sel2_local as L
import sel2_run as R
from diag_hens import sq2_fast
import sys

def res_ok(delta, p, xs, mode):
    deltaF = [Fr(x) for x in delta]
    for x in xs:
        xb = [Fr(x), Fr(-1, 2), Fr(0)]
        inv = L.inv_frac(xb)
        s = L.mul(deltaF, inv)
        if p == 2:
            ok = sq2_fast(s, K=7) if mode == "fast" else L.is_square_2(s)
        else:
            ok = L.is_square_389(s, K=4) if mode == "389K4" else L.is_square_389(s)
        if ok:
            return True
    return False

CAND = R.CAND
X2 = R.X2
X389 = R.X389

out = []
out.append("== 16 候选: sq2_fast(K7) vs 旧 == p=389: K4 vs 旧 K3 ==")
for i, d in enumerate(CAND):
    ok2f = res_ok(d, 2, X2, "fast")
    ok2o = res_ok(d, 2, X2, "old")
    ok389k4 = res_ok(d, 389, X389, "389K4")
    ok389o = res_ok(d, 389, X389, "old")
    out.append(f"  #{i:2d} delta={d}: p2 fast={ok2f} old={ok2o} | p389 K4={ok389k4} old={ok389o}")

sel = [d for d in CAND if res_ok(d, 2, X2, "fast") and res_ok(d, 389, X389, "389K4")]
out.append(f"\n== fast(K7)+389K4 可解数 = {len(sel)} ==")
for d in sel:
    out.append("   " + str(d))

# 也试: p389 K4 + p2 old
sel2 = [d for d in CAND if res_ok(d, 2, X2, "old") and res_ok(d, 389, X389, "389K4")]
out.append(f"\n== p2 old + p389 K4 可解数 = {len(sel2)} ==")
for d in sel2:
    out.append("   " + str(d))

with open("sel2_run_fast_out.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out))
print("done, wrote sel2_run_fast_out.txt")

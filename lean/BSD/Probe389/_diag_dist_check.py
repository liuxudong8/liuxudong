# -*- coding: utf-8 -*-
"""诊断: 分布恒等式对 p=13 具体点: a_p·f(c/169) = Σ_{m=0}^{12} f((c+m·169)/2197) + f(c/13).
PARI 点已齐 (pari_w: c/169, pari_d: (c+m*169)/2197, dist13: c/13).
若对全部 c 成立 ⟹ L1^(3)=0 推导成立 ⟹ 矛盾在别处; 若不成立 ⟹ PARI v 违反分布恒等式.
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F

p, ap = 13, -3
pd, pw = p ** 3, p ** 2
pari_d, pari_w, dist_p = {}, {}, {}
with open(r"C:\proj2\BSD\Probe389\ms389a1_series%d_out.txt" % p, encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line.strip())
        if m:
            r = F(int(m.group(4)), int(m.group(5)))
            val = F(m.group(6))
            (pari_d if m.group(3) == str(pd) else pari_w)[r] = val
with open(r"C:\proj2\BSD\Probe389\_diag_dist%d_out.txt" % p, encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"c=(\d+)/(\d+):\s*([^\s]+)", line.strip())
        if m:
            dist_p[F(int(m.group(1)), int(m.group(2)))] = F(m.group(3))

bad, total = 0, 0
for c in sorted(pari_w.keys()):
    if c.denominator != pw:
        continue
    cc = c.numerator
    r = F(cc, pw)
    lhs = ap * pari_w[r]
    terms = [pari_d.get(F((cc + m * pw) % pd, pd)) for m in range(p)]
    extra = dist_p.get(F(cc % p, p))
    if any(t is None for t in terms) or extra is None:
        continue
    total += 1
    rhs = sum(terms) + extra
    if lhs != rhs:
        bad += 1
        if bad <= 5:
            print("c=%s: lhs=%s | rhs=%s | MISMATCH" % (cc, lhs, rhs))
print("p=%d 分布恒等式 (分母 %d 全部单位点): %d/%d 通过" % (p, pw, total - bad, total))

# -*- coding: utf-8 -*-
"""诊断: p=13 全体点的 M⁺ 对称性 f(c/p³) vs f((p³-c)/p³) + 打印 c=35,102 的分布项.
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

# 对称性: f(c/pd) vs f((pd-c)/pd) 对全部 c
asym = 0
for r, val in sorted(pari_d.items()):
    c = r.numerator
    r2 = F(pd - c, pd)
    if r2 in pari_d and pari_d[r2] != val:
        asym += 1
        if asym <= 6:
            print("ASYM: f(%d/%d)=%s vs f(%d/%d)=%s" % (c, pd, val, pd - c, pd, pari_d[r2]))
print("p=%d 对称性 (分母 %d): 不对称点 = %d" % (p, pd, asym))

# c=35, 102 的分布项明细
for cc in (35, 102):
    print("\n--- c=%d ---" % cc)
    print("f(%d/%d) = %s | a_p*f = %s" % (cc, pw, pari_w.get(F(cc, pw)), ap * pari_w.get(F(cc, pw), F(0))))
    s = 0
    for m in range(p):
        t = F((cc + m * pw) % pd, pd)
        v = pari_d.get(t)
        s += v if v is not None else F(0)
        if m < 4 or m >= p - 3:
            print("  m=%d: (%d+%d*%d)/%d -> %s" % (m, cc, m, pw, pd, v))
    extra = dist_p.get(F(cc % p, p))
    print("Σ_m = %s | f(%d/%d) = %s | rhs = %s" % (s, cc % p, p, extra, s + extra))

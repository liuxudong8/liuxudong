# -*- coding: utf-8 -*-
"""诊断: 全体单位点模符号和恒等式 L1 - alpha^-1*L2 ≡ 0? (rank 2 ⟹ L(E,1)=0).
L1 = Σ_{c∈(ℤ/p³)×} f(c/p³)   (pari_d 全体)
L2 = Σ_{c∈(ℤ/p²)×} f(c/p²)   (pari_w 全体)
数学预期: L1 - alpha^-1*L2 ≡ 0 mod p^k (若 measure 恒等式精确).
对比 p=7 (series 对) 与 p=13 (series 错).
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import modinv, alpha_ordinary

for p, ap in [(7, -5), (13, -3), (17, -6), (19, 5)]:
    padic_prec = 7
    pk = p ** padic_prec
    pd, pw = p ** 3, p ** 2
    pari_d, pari_w = {}, {}
    with open(r"C:\proj2\BSD\Probe389\ms389a1_series%d_out.txt" % p, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line)
            if m:
                r = F(int(m.group(4)), int(m.group(5)))
                val = F(m.group(6))
                (pari_d if m.group(3) == str(pd) else pari_w)[r] = val
    alpha = alpha_ordinary(ap, p, padic_prec)
    ai = modinv(alpha, pk)
    L1 = sum(pari_d.values()) % pk
    L2 = sum(pari_w.values()) % pk
    diff = (L1 - ai * L2) % pk
    print("p=%d: alpha=%d mod p=%d | L1=%d | L2=%d | L1-a^-1*L2=%d mod %d | ≡0? %s" % (
        p, alpha, alpha % p, L1, L2, diff, pk, diff == 0))

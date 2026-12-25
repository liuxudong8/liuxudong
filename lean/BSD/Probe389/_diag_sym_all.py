# -*- coding: utf-8 -*-
"""诊断: 全部素数 series 点集的 M⁺ 对称性 f(c/p³) vs f((p³-c)/p³).
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F

for p in [3, 5, 7, 11, 13, 17, 19]:
    pd = p ** 3
    pari_d = {}
    fname = r"C:\proj2\BSD\Probe389\ms389a1_series%d_out.txt" % p
    try:
        with open(fname, encoding="utf-8") as fh:
            for line in fh:
                m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line.strip())
                if m and m.group(3) == str(pd):
                    r = F(int(m.group(4)), int(m.group(5)))
                    pari_d[r] = F(m.group(6))
    except FileNotFoundError:
        # p=11 用 series11 输出 (分母 121)
        pd = p ** 2
        with open(r"C:\proj2\BSD\Probe389\ms389a1_series_out.txt", encoding="utf-8") as fh:
            for line in fh:
                m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line.strip())
                if m and m.group(3) == str(pd):
                    r = F(int(m.group(4)), int(m.group(5)))
                    pari_d[r] = F(m.group(6))
    asym = [(c, v, pari_d.get(F(pd - c, pd))) for (r, v) in pari_d.items()
            for c in [r.numerator] if F(pd - c, pd) in pari_d and pari_d[F(pd - c, pd)] != v]
    seen = set()
    uniq = []
    for (c, v, v2) in asym:
        key = (min(c, pd - c),)
        if key not in seen:
            seen.add(key)
            uniq.append((c, v, v2))
    print("p=%d (分母 %d): 不对称点对数 = %d | 样例: %s" % (p, pd, len(uniq), uniq[:4]))

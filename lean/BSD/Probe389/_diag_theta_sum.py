# -*- coding: utf-8 -*-
"""决定性检验: M^+ 模符号全单位求和应成对消为 0. 算整数级 Σ f2, Σ f3."""
import re
from collections import Counter

f2, f3 = {}, {}
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_out.txt", encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
        if m:
            i, a, lvl, c, d, val = map(int, m.groups())
            (f2 if lvl == 2 else f3)[(i, a)] = val

S2 = sum(f2.values())
S3 = sum(f3.values())
print("Σ f2 (整数) =", S2, "  mod 121 =", S2 % 121)
print("Σ f3 (整数) =", S3, "  mod 121 =", S3 % 121)
print("差分和 = α·Σf2 − Σf3 =", (29 * S2 - S3) % 121)

# 成对消检查: x3 = c 与 1331-c 的 f3 值
p3 = 1331
pairs = {}
for (i, a), v in f3.items():
    c = (a * pow(12, i, p3)) % p3
    pairs.setdefault(min(c, p3 - c), []).append((c, v))
bad = 0
for k, lst in pairs.items():
    # 应两两配对 c 与 p3-c, 值互为相反数
    d = {}
    for c, v in lst:
        d[c] = v
    for c, v in d.items():
        w = d.get(p3 - c)
        if w is not None and v + w != 0:
            bad += 1
print("成对消违反数 (f3):", bad)
# 样本: 找违反点
for k, lst in sorted(pairs.items())[:3]:
    print("  k=%d:" % k, sorted(lst))

# -*- coding: utf-8 -*-
"""诊断 theta 复刻未命中的数据层问题: 差分分布、Σ、f2/f3 值域. p=11, n=2."""
import re
from collections import Counter

p, n = 11, 2
p2, p3 = p ** 2, p ** 3
alpha = 29  # alpha mod 121

f2, f3 = {}, {}
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_out.txt", encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
        if m:
            i, a, lvl, c, d, val = map(int, m.groups())
            (f2 if lvl == 2 else f3)[(i, a)] = val

print("f2 值分布:", Counter(f2.values()))
print("f3 值分布:", Counter(f3.values()))

# 差分
diffs = [(i, a, (alpha * f2[(i, a)] - f3[(i, a)]) % (p * p)) for (i, a) in f2]
dc = Counter(d for (_, _, d) in diffs)
print("\n差分 (alpha*f2-f3) mod 121 分布:", dict(sorted(dc.items())))
print("差分和 mod 121:", sum(d for (_, _, d) in diffs) % (p * p))

# 按 a 分组
for a in range(1, p):
    sa = sum((alpha * f2[(i, a)] - f3[(i, a)]) % (p * p) for i in range(p ** n)) % (p * p)
    print("a=%d 差分和 mod 121 = %d" % (a, sa))

# 按 x2 分组: x2 = a*12^i mod 121 的值(110 个单位), 看差分是否只依赖 x2
byx = {}
for (i, a), _ in f2.items():
    x2 = (a * (12 ** i)) % p2
    byx.setdefault(x2, []).append((i, a, (alpha * f2[(i, a)] - f3[(i, a)]) % (p * p)))
print("\nx2 不同值个数:", len(byx))
same = all(len(set(d for _, _, d in v)) == 1 for v in byx.values())
print("差分只依赖 x2 (同 x2 差分相同)?", same)
if not same:
    for x2, v in sorted(byx.items()):
        ds = set(d for _, _, d in v)
        if len(ds) > 1:
            print("  x2=%d 差分多样:" % x2, [(i, a, d) for (i, a, d) in v[:6]])
            break

# 检查 x2 与 x3 的对应: 同 (i,a) 下 x3 = a*12^i mod 1331, 是否 x3 mod 121 == x2?
mism = 0
for (i, a), _ in f2.items():
    x3 = (a * (12 ** i)) % p3
    if x3 % p2 != (a * (12 ** i)) % p2:
        mism += 1
print("\nx3 mod 121 != x2 的个数:", mism)

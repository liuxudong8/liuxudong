# -*- coding: utf-8 -*-
"""检查 P_2 层 (分母 121) 与 P_1 层 (分母 11) 的成对消 (M^+ 模符号性质)."""
import re

def load(path, lvls):
    d = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
            if m:
                i, a, lvl, c, d2, val = map(int, m.groups())
                if lvl in lvls:
                    d[(lvl, i, a)] = (c, d2, val)
    return d

# n=1 输出: P_1 (分母 11), P_2 (分母 121)
d1 = load(r"C:\proj2\BSD\Probe389\theta_389a1_11_n1_out.txt", {1, 2})

# P_2 成对消: 同 (i,a) 下 x2 与 121-x2 的值和
p2 = 121
pairs = {}
for (lvl, i, a), (c, d2, v) in d1.items():
    if lvl == 2:
        pairs.setdefault(i, {})[c] = v
bad2 = 0
for i, m in pairs.items():
    for c, v in m.items():
        w = m.get(p2 - c)
        if w is not None and v + w != 0:
            bad2 += 1
print("P_2 层 (121) 成对消违反数:", bad2, "  Σ f2 =", sum(v for _, (c, d2, v) in d1.items() if _ == 2))

# P_1 成对消: 分母 11
p1 = 11
pairs1 = {}
for (lvl, i, a), (c, d2, v) in d1.items():
    if lvl == 1:
        pairs1.setdefault(i, {})[c] = v
bad1 = 0
for i, m in pairs1.items():
    for c, v in m.items():
        w = m.get(p1 - c)
        if w is not None and v + w != 0:
            bad1 += 1
print("P_1 层 (11) 成对消违反数:", bad1, "  Σ f1 =", sum(v for _, (c, d2, v) in d1.items() if _ == 1))

# P_1 层样本: i=0
print("\nP_1 层 i=0 样本 (c, v):")
for (lvl, i, a), (c, d2, v) in sorted(d1.items()):
    if lvl == 1 and i == 0:
        print("  c=%d v=%d" % (c, v))

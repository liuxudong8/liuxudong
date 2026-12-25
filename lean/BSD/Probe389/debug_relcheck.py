# -*- coding: utf-8 -*-
"""商坐标自洽性: 逐条验证 2-term/3-term 关系在 free3 类坐标下 = 0.
若全部成立 ⟹ w3 商基自洽, 矛盾在分布公式/归一化/锚;
若有失败 ⟹ 关系实现错 (找到具体 (c:d))."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, norm

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def cc(vec):
    return class_coords(vec, ech3, free3)

# 1) 2-term: (c:d) + (−d:c) = 0
bad2 = 0
for i, (c, d) in enumerate(reps):
    v = [F(0)] * len(reps)
    v[i] += F(1)
    j = idx[norm(-d, c, Nv)]
    v[j] += F(1)
    if cc(v) != [F(0)] * d3:
        bad2 += 1
print("2-term 关系在类坐标下失败数:", bad2)

# 2) 3-term: (c:d) + (c+d:−c) + (d:−c−d) = 0
bad3 = 0
for i, (c, d) in enumerate(reps):
    v = [F(0)] * len(reps)
    v[i] += F(1)
    j = idx[norm(c + d, -c, Nv)]
    k = idx[norm(d, -c - d, Nv)]
    v[j] += F(1)
    v[k] += F(1)
    if cc(v) != [F(0)] * d3:
        bad3 += 1
        if bad3 <= 5:
            print("  3-term 失败 (c,d)=%s: cc=%s" % ((c, d), cc(v)))
print("3-term 关系在类坐标下失败数:", bad3)

# 3) 商维复核: rel_rows3 的秩
echR = gaussian(rel_rows)
rkR = sum(1 for row in echR if any(c != 0 for c in row))
print("关系行秩:", rkR, " (12−3 = 9 期望)")

# 4) 边界基: (0:1) 的类坐标 (归一化点依赖)
print("w3(0) = 类坐标((0:1)) =", cc([F(1) if idx[norm(0, 1, Nv)] == j else F(0) for j in range(len(reps))]))
print("free3 基索引:", free3)

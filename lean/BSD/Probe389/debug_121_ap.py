# -*- coding: utf-8 -*-
"""121b1 (y²+11y = x³+11x²+33x, a1=0 a3=11 a2=11 a4=33 a6=0) 数点算 a_p."""
def count_ap(a1, a2, a3, a4, a6, p):
    cnt = 1  # 无穷远点
    for x in range(p):
        for y in range(p):
            lhs = (y * y + a1 * x * y + a3 * y) % p
            rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
            if lhs == rhs:
                cnt += 1
    return p + 1 - cnt

# 121b1: y² + 11y = x³ + 11x² + 33x
a1, a2, a3, a4, a6 = 0, 11, 11, 33, 0
for p in [2, 3, 5, 7, 11]:
    print("a_%d = %d" % (p, count_ap(a1, a2, a3, a4, a6, p)))

# 对照: 121a1? (Cremona p.256 相邻) 若模型不同列出
# 121b1 的 LMFDB: a1=1, a2=11, a3=11, a4=33, a6=0?  (y²+xy+11y = x³+11x²+33x)
# 试另一模型变体
for name, (A1, A2, A3, A4, A6) in {
    "a1=0": (0, 11, 11, 33, 0),
    "a1=1": (1, 11, 11, 33, 0),
}.items():
    print(name, [count_ap(A1, A2, A3, A4, A6, p) for p in [2, 3, 5, 7]])

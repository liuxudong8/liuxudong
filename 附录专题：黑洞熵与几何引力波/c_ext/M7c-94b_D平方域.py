"""
M7c-94b：SU(2)_k 的 D^2(r) 落在哪个二次域（pslq 判定）
A 部分（多面体）已由 M7c-94 完成，结论：体积与二面角 cos 落在 Q(sqrt5) 的
仅正十二面体、正二十面体。
本脚本只做 B：r 取 3..40，用 pslq 判 D^2(r) 是否属于 Q(sqrt d)，d 平方自由。
"""
from mpmath import mp, mpf, pslq, sqrt, pi, sin, nstr
mp.dps = 60

def d2(r):
    return mpf(r) / (2 * sin(pi / r) ** 2)

# 候选平方自由 d
DS = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 51, 53, 55, 57, 58, 59, 61, 62, 65, 66, 69, 70, 71, 73, 74, 77, 78, 79, 82, 83, 85, 86, 87, 89, 91, 93, 94, 95, 97]

def identify(v):
    """返回 (是否落在某二次域, d, a, b)  满足 v = a + b*sqrt(d)"""
    # 先试 Q
    rel = pslq([mpf(1), v], maxcoeff=10**15, maxsteps=2000)
    if rel is not None and rel == [0, 1]:
        pass
    if rel is not None:
        # a + b v = 0  -> v = -a/b
        a, b = rel
        if b != 0:
            cand = -mpf(a)/mpf(b)
            if abs(cand - v) < mpf(10)**(-mp.dps+10):
                return ("Q", 1, cand, mpf(0))
    for d in DS:
        rel = pslq([mpf(1), sqrt(d), v], maxcoeff=10**15, maxsteps=3000)
        if rel is None:
            continue
        a, b, c = rel
        if c == 0:
            continue
        # a + b sqrt(d) + c v = 0 -> v = -(a + b sqrt(d))/c
        pred = -(mpf(a) + mpf(b)*sqrt(d))/mpf(c)
        if abs(pred - v) < mpf(10)**(-mp.dps+12):
            return (f"Q(sqrt({d}))", d, -mpf(a)/mpf(c), -mpf(b)/mpf(c))
    return ("?", 0, mpf(0), mpf(0))

print("=" * 100)
print("SU(2)_k 总量子维数平方 D^2(r) = r/(2 sin^2(pi/r)) 的代数域")
print("=" * 100)
print(f"{'r':>3} {'k':>3} {'D^2':>24} {'域':>14} {'a':>14} {'b':>14}")
print("-" * 100)

hits5 = []
for r in range(3, 41):
    v = d2(r)
    tag, d, a, b = identify(v)
    mk = "  <<< Q(sqrt5)" if d == 5 else ""
    print(f"{r:>3} {r-2:>3} {nstr(v, 18):>24} {tag:>14} {nstr(a, 10):>14} {nstr(b, 10):>14}{mk}")
    if d == 5:
        hits5.append((r, r-2, v, a, b))

print("-" * 100)
print(f"\n落在 Q(sqrt5) 的 r：{[h[0] for h in hits5]}")
print(f"对应 level k=r-2：{[h[1] for h in hits5]}")
print(f"成员数：{len(hits5)}")
if hits5:
    print(f"最小的 r：{hits5[0][0]}  (k={hits5[0][1]})")
    print("\n精确形式：")
    for r, k, v, a, b in hits5:
        print(f"   r={r:>2} (k={k:>2})  D^2 = {nstr(a,12)} + {nstr(b,12)}*sqrt5 = {nstr(v,18)}")

print("\n" + "=" * 100)
print("判决")
print("=" * 100)
if len(hits5) == 1:
    print("   r=5 是 Q(sqrt5) 的唯一成员（在 r<=40 内）。唯一性成立。")
else:
    print(f"   r=5 是「最小的」，不是「唯一的」。r<=40 内共 {len(hits5)} 个成员：{[h[0] for h in hits5]}")
    print("   => 不能靠「域唯一性」把 D^2(5) 锁死；须另有理由排除其它成员。")

# 特别核 r=10 的精确值
print("\n" + "=" * 100)
print("r=10 的精确核验")
print("=" * 100)
v10 = d2(10)
print(f"   D^2(10) = 10/(2 sin^2 18deg) = {nstr(v10, 24)}")
print(f"   30 + 10*sqrt5 = {nstr(30 + 10*sqrt(5), 24)}")
print(f"   差 = {nstr(abs(v10 - (30 + 10*sqrt(5))), 6)}")
print(f"   D^2(10)/D^2(5) = {nstr(v10/d2(5), 18)}")
print(f"   10(3+sqrt5)/(5+sqrt5) = {nstr(10*(3+sqrt(5))/(5+sqrt(5)), 18)}")

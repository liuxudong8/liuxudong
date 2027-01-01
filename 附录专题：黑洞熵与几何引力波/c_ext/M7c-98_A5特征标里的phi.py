# -*- coding: utf-8 -*-
"""M7c-98: A5 特征标表里的 phi —— 份额是不是"半个特征标"
勘误：上一条说「A5 的二维不可约表示」是错的，A5 无 2 维不可约表示，载体应是 3 维
"""
import sympy as sp
from itertools import combinations

s5 = sp.sqrt(5)
phi = (1 + s5) / 2
phi_c = (1 - s5) / 2          # = -1/phi
phi_inv = 1 / phi

print("=" * 100)
print("A 段：A5 的共轭类与不可约表示（勘误：A5 无 2 维不可约表示）")
print("=" * 100)
classes = [
    ("C1  1^5   (e)",        1,  1),
    ("C2  2^2 1 (双对换)",    2, 15),
    ("C3  3 1^2 (3-循环)",    3, 20),
    ("C5a 5     (5-循环)",    5, 12),
    ("C5b 5^2   (5^2-循环)",  5, 12),
]
print(f"{'类':<24} {'元素阶':>6} {'类大小':>6}")
for name, order, size in classes:
    print(f"{name:<24} {order:>6} {size:>6}")
print(f"  合计 = {sum(s for _,_,s in classes)}  (= |A5| = 60)")

print()
print("  不可约表示的维数平方和必须等于 60：")
dims = [1, 3, 3, 4, 5]
print(f"    维数 {dims}  ->  平方和 = {sum(d*d for d in dims)}   {'OK' if sum(d*d for d in dims)==60 else 'FAIL'}")
print()
print("  ==> A5 的不可约表示维数为 1,3,3,4,5 —— 没有 2 维！")
print("  ==> 上一关说法「A5 的二维不可约表示在 5-循环上特征标 = 2cos72 = phi^-1」错误，须作废")
print(f"  ==> 2cos72 = {float(2*sp.cos(2*sp.pi/5)):.10f} = phi^-1 = {float(phi_inv):.10f}")
print("      这个数值仍对，但它是 3 维表示在 5-类上的特征标，不是 2 维表示的")

print()
print("=" * 100)
print("B 段：A5 特征标表（精确）")
print("=" * 100)
chi = {
    "X1 (平凡)":   [1, 1, 1, 1, 1],
    "X3 (3维)":    [3, -1, 0, phi, phi_c],
    "X3'(3维对偶)": [3, -1, 0, phi_c, phi],
    "X4 (4维)":    [4, 0, 1, -1, -1],
    "X5 (5维)":    [5, 1, -1, 0, 0],
}
hdr = f"{'':<14}" + "".join(f"{n.split()[0]:>10}" for n,_,_ in classes)
print(hdr)
for rep, row in chi.items():
    vals = "".join(f"{str(sp.nsimplify(v)):>10}" for v in row)
    print(f"{rep:<14}{vals}")
print()
print("  数值形式：")
for rep, row in chi.items():
    vals = "".join(f"{float(v):>10.6f}" for v in row)
    print(f"{rep:<14}{vals}")

print()
print("=" * 100)
print("C 段：行正交性核验（sum |C| chi_i chi_j* / |G| = delta_ij）")
print("=" * 100)
G = 60
reps = list(chi.keys())
ok = True
for i, ri in enumerate(reps):
    for j, rj in enumerate(reps):
        prod = sum(size * chi[ri][k] * chi[rj][k] for k, (_, _, size) in enumerate(classes))
        val = sp.simplify(prod / G)
        expect = sp.Integer(1) if i == j else sp.Integer(0)
        if sp.simplify(val - expect) != 0:
            ok = False
            print(f"  FAIL  {ri} x {rj} = {val} (expect {expect})")
print(f"  25 个内积全部核验：{'全部通过' if ok else '有失败'}")

print()
print("=" * 100)
print("D 段：phi 在 25 个特征标值里出现几处")
print("=" * 100)
hits = []
for rep, row in chi.items():
    for k, (cname, _, _) in enumerate(classes):
        v = sp.simplify(row[k])
        has = False
        try:
            if sp.simplify(v - phi) == 0: has = True; which = "phi"
            elif sp.simplify(v - phi_c) == 0: has = True; which = "phi' = -1/phi"
            else: which = ""
        except Exception:
            which = ""
        if has:
            hits.append((rep, cname, which, float(v)))
            print(f"  {rep:<14} x {cname:<22} = {which:<14} = {float(v):+.10f}")
print()
print(f"  含 phi 的位置数：{len(hits)} / 25")
print(f"  涉及表示：{sorted(set(h[0] for h in hits))}")
print(f"  涉及类  ：{sorted(set(h[1] for h in hits))}")
print()
print("  ==> phi 只出现在【两个 3 维表示 x 两个 5-类】这个 2x2 角落，其余 21 格全是有理数")
print("  ==> 这是「域数」式的集中，不是「尺寸数」式的到处都有（对照 M7c-96 的 12：4/5 个多面体）")

print()
print("=" * 100)
print("E 段：sqrt5 的唯一出处——两个 3 维表示在 5-类上特征标之差")
print("=" * 100)
d = sp.simplify(chi["X3 (3维)"][3] - chi["X3'(3维对偶)"][3])
print(f"  X3(5) - X3'(5) = phi - phi' = {d}  = {float(d):.12f}")
print(f"  sqrt5 = {float(s5):.12f}   差 = {sp.simplify(d - s5)}   {'OK' if sp.simplify(d-s5)==0 else 'FAIL'}")
print()
sm = sp.simplify(chi["X3 (3维)"][3] + chi["X3'(3维对偶)"][3])
print(f"  X3(5) + X3'(5) = phi + phi' = {sm}  = {float(sm):.12f}")
print(f"  ==> 和 = 1（列正交性给出），差 = sqrt5")
print()
print(f"  1 + sqrt5 = 1 + (X3 - X3') = (X3 + X3') + (X3 - X3') = 2*X3 = 2phi")
print(f"  核验：2*phi = {float(2*phi):.12f}   1+sqrt5 = {float(1+s5):.12f}   差 = {sp.simplify(2*phi-(1+s5))}")

print()
print("=" * 100)
print("F 段：份额与特征标的关系")
print("=" * 100)
Om_m = sp.simplify(1 / (1 + s5))
Om_L = sp.simplify(s5 / (1 + s5))
print(f"  Omega_m = 1/(1+sqrt5) = 1/(2*X3(5)) = {float(Om_m):.12f}")
print(f"  Omega_L = sqrt5/(1+sqrt5) = (X3-X3')/(2*X3) = {float(Om_L):.12f}")
print()
print(f"  比值 Omega_L : Omega_m = sqrt5 : 1 = (X3(5) - X3'(5)) : 1")
print(f"  核验：{float(Om_L/Om_m):.12f}  vs  {float(s5):.12f}   差 = {float(Om_L/Om_m - s5):.3e}")
print()
print("  三种说法的干净程度：")
print("    (a) Omega_m = 1/(2*phi)              —— phi 有 A5 身份，但 2 无解释")
print("    (b) Omega_m = 1/(2*X3(5))            —— 同上，X3(5)=phi 是定义性数据")
print("    (c) Omega_L : Omega_m = (X3-X3') : 1 —— 比值用「两个共轭表示特征标之差」")
print()
print("  (c) 最干净：比 = 两个共轭 3 维表示在 5-循环上的特征标之差，无自由因子")

print()
print("=" * 100)
print("G 段：可凑性检验——A5 特征标表能凑出多少个 Omega 附近的数")
print("=" * 100)
pool = set()
for row in chi.values():
    for v in row:
        pool.add(sp.nsimplify(v))
pool = sorted(pool, key=lambda x: float(x))
print(f"  特征标表的不同取值（{len(pool)} 个）：{[float(p) for p in pool]}")
print()
targets = {"Omega_m": float(Om_m), "Omega_L": float(Om_L)}
print("  所有「两值之比」形式的候选，落在 Omega_m 或 Omega_L 的 +-0.5% 内：")
found = []
pl = list(pool)
for i in range(len(pl)):
    for j in range(len(pl)):
        if abs(float(pl[j])) < 1e-12: continue
        v = float(pl[i] / pl[j])
        for tn, tv in targets.items():
            if tv == 0: continue
            if abs(v - tv) / tv < 0.005 and abs(v) > 0.01:
                found.append((float(pl[i]), float(pl[j]), v, tn))
seen = set()
for a, b, v, tn in found:
    key = (round(a, 9), round(b, 9), tn)
    if key in seen: continue
    seen.add(key)
    print(f"    {a:+.9f} / {b:+.9f} = {v:.9f}   -> {tn}")
print(f"  共 {len(seen)} 条（比值形式）")
print()
print("  ==> 但这些都是「比值」，必须再判：分子分母是否各自有几何身份")
print("  ==> 按纪律 267，能凑出目标值不构成出处；须看结构是否单独选中该组合")

# -*- coding: utf-8 -*-
"""M7c-96: 12 的身份普查——A 路线（8pi/36, 靠 12）的结构支持有多硬"""
import math
from fractions import Fraction

print("=" * 100)
print("A 段：D^2(r) = r/(2 sin^2(pi/r))，r=3..40，标记整数值")
print("=" * 100)
print(f"{'r':>3} {'level k=r-2':>12} {'D^2(r)':>18} {'整数?':>8}  {'= 2r?':>6}")
ints = []
for r in range(3, 41):
    d2 = r / (2 * math.sin(math.pi / r) ** 2)
    is_int = abs(d2 - round(d2)) < 1e-9
    if is_int:
        ints.append((r, round(d2)))
    print(f"{r:>3} {r-2:>12} {d2:>18.10f} {'YES' if is_int else '-':>8}  {'YES' if is_int and round(d2)==2*r else '-':>6}")

print()
print(f"整数值点：{ints}")
print(f"其中 12 出现在 r = {[r for r,v in ints if v==12]}")
print()
print("D^2(r)=2r 的条件：sin^2(pi/r)=1/4  =>  pi/r = pi/6  =>  r=6（唯一）")
print(f"  D^2(6) = {6/(2*math.sin(math.pi/6)**2):.10f} = 2*6")
print()

print("=" * 100)
print("B 段：12 在五种柏拉图多面体里出现几次（作为 V / E / F）")
print("=" * 100)
poly = {
    "正四面体":  (4, 6, 4),
    "立方体":    (8, 12, 6),
    "正八面体":  (6, 12, 8),
    "正十二面体": (20, 30, 12),
    "正二十面体": (12, 30, 20),
}
hits12 = []
for name, (V, E, F) in poly.items():
    roles = []
    if V == 12: roles.append("V")
    if E == 12: roles.append("E")
    if F == 12: roles.append("F")
    if roles: hits12.append((name, roles))
    print(f"  {name:>8}  V={V:>3} E={E:>3} F={F:>3}   12 出现在: {','.join(roles) if roles else '—'}")

print()
n_hit = len(hits12)
print(f"12 出现的多面体数：{n_hit}/5")
for name, roles in hits12:
    print(f"    {name}：{'/'.join(roles)}")
print()
print(f"==> 12 在 {n_hit}/5 个柏拉图多面体里出现，且角色不同（既有 V 也有 E 也有 F）")
print("==> 出处多而不唯一：'12 从哪来'在 3D 里没有单一定向")
print()

print("=" * 100)
print("C 段：对照——sqrt5 在 3D 里出现几次（只看'进入不变量'的层面）")
print("=" * 100)
phi = (1 + 5 ** 0.5) / 2
inv = {
    "正四面体":  {"体积域": "Q(sqrt2)", "二面角cos": 1/3, "顶点域": "Q"},
    "立方体":    {"体积域": "Q",       "二面角cos": 0.0, "顶点域": "Q"},
    "正八面体":  {"体积域": "Q(sqrt2)", "二面角cos": -1/3, "顶点域": "Q"},
    "正十二面体": {"体积域": "Q(sqrt5)", "二面角cos": -1/5**0.5, "顶点域": "Q(sqrt5)"},
    "正二十面体": {"体积域": "Q(sqrt5)", "二面角cos": -(5**0.5)/3, "顶点域": "Q(sqrt5)"},
}
hit5 = []
for name, d in inv.items():
    n = sum(1 for k, v in d.items() if "sqrt5" in str(v))
    if n: hit5.append((name, n))
    print(f"  {name:>8}  体积域={d['体积域']:<10} 二面角cos={d['二面角cos']:>12.10f}  顶点域={d['顶点域']}")
print()
print(f"sqrt5 出现的多面体数：{len(hit5)}/5  -> {[n for n,_ in hit5]}")
print()
print("=" * 100)
print("D 段：判据对照")
print("=" * 100)
print(f"  12   ：出现在 {n_hit}/5 个多面体，角色为 V/E/F 三种不同尺寸量")
print(f"  sqrt5：出现在 {len(hit5)}/5 个多面体（恰为一对对偶），且是【域】层面，不是尺寸数")
print()
print("  ==> 12 是「尺寸」层面的数，3D 里到处都是（4/5 个多面体有）")
print("  ==> sqrt5 是「域」层面的数，3D 里只在十二/二十面体这一对对偶上出现")
print("  ==> 「12 从哪来」在 3D 内没有唯一答案；「sqrt5 从哪来」有（Q(sqrt5) 成员唯一）")
print()
print("=" * 100)
print("E 段：A 路线 vs B 路线——结构判据与 sigma 判据是否同向")
print("=" * 100)
OmL_A = 8 * math.pi / 36
OmL_B = 5**0.5 / (1 + 5**0.5)
print(f"  A：8pi/36   = 2pi/9 = {OmL_A:.10f}   结构钩子 = 12     出处数 4/5 多面体（不唯一）")
print(f"  B：sqrt5/(1+sqrt5) = {OmL_B:.10f}   结构钩子 = sqrt5  出处数 2/5 多面体（唯一一对）")
print()
print(f"  sigma 排序（M7c-91）：A 1.65σ（差）  B 0.37σ（好）")
print(f"  结构排序（本关）：   A 出处不唯一      B 出处唯一")
print()
print("  ==> 两条判据同向：A 弱、B 强。M7c-91 里 A 未被正式降级，本关补上。")

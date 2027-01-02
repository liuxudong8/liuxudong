# -*- coding: utf-8 -*-
"""
M7c-110  4-单形的顶点置换作用是否给出 A5

判据（M7c-109 §4 ④ / §7 开口 1）：
  "5" 的四重身份中 ④「4-单形顶点数」是否与 ①②③ 同一个 5，
  即：4-单形的顶点置换作用是否给出 A5。

五段：
  §1 4-单形：旋转群 = A5（60），全对称群 = S5（120）；棱集 = 10 度单轨道
  §2 取尖：稳定子 A4，棱集 4 | 6，且是唯一的等变非平凡分解
  §3 sqrt5 从同一个 5 来：5-轮换特征多项式 = Phi_5，双旋转 72/144
  §4 同一个 A5：子群计数 + 正规化子，把 5/6/10/12/20/30 绑到同一个群
  §5 边界：SU(2)_3（秩 4）与 Rep(A5)（秩 5）不是同一个范畴
"""

import itertools
import math
import os
from collections import Counter

import numpy as np
import sympy as sp

OUT = r"H:\lean\work\gh_liuxudong\附录专题：黑洞熵与几何引力波\output\M7c-110_4单形顶点置换与A5.txt"

_lines = []


def P(s=""):
    _lines.append(s)
    print(s)


P("=" * 78)
P("M7c-110  4-单形的顶点置换作用是否给出 A5")
P("=" * 78)

n = 5
G = tuple(range(n))

# ============================================================
# §1
# ============================================================
P("")
P("-" * 78)
P("§1  4-单形：5 顶点、10 棱、10 三角面；旋转群与全对称群")
P("-" * 78)

V = np.array([[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]) - 1.0 / n
dists = [np.linalg.norm(V[i] - V[j]) for i in range(n) for j in range(i + 1, n)]
P("[1.1] 10 条棱长 min=%.15f max=%.15f （等距 => 正则 4-单形）" % (min(dists), max(dists)))
P("      棱数 C(5,2)=%d，三角面数 C(5,3)=%d —— 同一个 10 有两种读法。"
  % (math.comb(5, 2), math.comb(5, 3)))

# sum=0 超平面的正交基（4x5），元素全为有理数
Br = sp.zeros(n - 1, n)
for kk in range(1, n):
    for c in range(kk):
        Br[kk - 1, c] = sp.Integer(1)
    Br[kk - 1, kk] = sp.Integer(-kk)
for r in range(n - 1):
    nrm = sp.sqrt(sum(Br[r, c] ** 2 for c in range(n)))
    for c in range(n):
        Br[r, c] = Br[r, c] / nrm
B = np.array([[float(Br[r, c]) for c in range(n)] for r in range(n - 1)])


def perm_mat(p):
    M = np.zeros((n, n))
    for i, pi in enumerate(p):
        M[pi, i] = 1.0
    return M


def perm_mat_exact(p):
    M = sp.zeros(n, n)
    for i, pi in enumerate(p):
        M[pi, i] = 1
    return M


def sgn(p):
    s, p, seen = 1, list(p), [False] * len(p)
    for i in range(len(p)):
        if not seen[i]:
            j, L = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                L += 1
            if L % 2 == 0:
                s = -s
    return s


def order_of(p):
    q, r, k = tuple(p), G, 0
    while True:
        k += 1
        r = tuple(q[i] for i in r)
        if r == G:
            return k


even = [p for p in itertools.permutations(range(n)) if sgn(p) == 1]
odd = [p for p in itertools.permutations(range(n)) if sgn(p) == -1]
P("[1.2] S5 = %d；偶置换 A5 = %d；奇置换 = %d" % (len(even) + len(odd), len(even), len(odd)))

de = [np.linalg.det(B @ perm_mat(p) @ B.T) for p in even]
do = [np.linalg.det(B @ perm_mat(p) @ B.T) for p in odd]
P("      sum=0 超平面上的行列式：偶置换 [%.12f, %.12f]，奇置换 [%.12f, %.12f]"
  % (min(de), max(de), min(do), max(do)))
P("      => 保定向的顶点置换（旋转群）恰为 A5，阶 60；全对称群 S5，阶 120。")

cnt = Counter(order_of(p) for p in even)
P("[1.3] A5 元素阶分布：" + "，".join("%d 阶 %d" % (k, v) for k, v in sorted(cnt.items()))
  + "；合计 %d（类结构 1+15+20+12+12）" % sum(cnt.values()))

edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
orbs, seen = [], set()
for e in edges:
    if e in seen:
        continue
    o = set()
    for p in even:
        a, b = p[e[0]], p[e[1]]
        o.add((min(a, b), max(a, b)))
    seen |= o
    orbs.append(len(o))
P("[1.4] 棱集 |E| = %d；A5 在其上的轨道大小 = %s => 单轨道（传递）" % (len(edges), sorted(orbs)))
P("      故 10 是 A5 的一个 10 度传递置换表示。")

# ============================================================
# §2
# ============================================================
P("")
P("-" * 78)
P("§2  取一个顶点作尖：稳定子 A4，棱集 4 | 6")
P("-" * 78)

stab = [p for p in even if p[0] == 0]
P("[2.1] 尖（顶点 0）稳定子阶 = %d => A4（正四面体旋转群）" % len(stab))

ao, seen = [], set()
for e in edges:
    if e in seen:
        continue
    o = set()
    for p in stab:
        a, b = sorted((p[e[0]], p[e[1]]))
        o.add((a, b))
    seen |= o
    ao.append((len(o), 0 in e))
P("[2.2] A4 在 10 条棱上的轨道：%s" % sorted(ao))
P("      含尖棱 4 条（尖到底面 4 顶点）= 锥/时间侧；底面棱 6 条 = C(4,2) 空间切片侧。")
P("[2.3] 只有两条非平凡轨道 => A4-不变子集只有 ∅、4-轨道、6-轨道、全体；")
P("      故 4|6 是**唯一**的非平凡等变分解。它不是 10 的算术拆分。")

s4 = [p for p in itertools.permutations(range(n)) if p[0] == 0]
inv4 = all((0 in e) == (0 in (lambda a, b: (min(a, b), max(a, b)))(p[e[0]], p[e[1]]))
           for p in s4 for e in edges)
inv5 = all((0 in e) == (0 in (lambda a, b: (min(a, b), max(a, b)))(p[e[0]], p[e[1]]))
           for p in even for e in edges)
P("[2.4] 该 4|6 分解的不动群：S4（阶 %d）保持它 = %s；A5 保持它 = %s"
  % (len(s4), inv4, inv5))
P("      => 取尖 = 破 A5 到 S4，即 3+1 分解把四维旋转群破成四面体群（含反射）。")

tris = list(itertools.combinations(range(n), 3))
P("[2.5] 三角面侧（10 = C(5,3)）：含尖 %d 个、底面 %d 个 —— 是 6|4，与棱侧反序。"
  % (len([c for c in tris if 0 in c]), len([c for c in tris if 0 not in c])))
P("      登记：10 无论读作棱还是 2-面，尖分解的多重集都是 {4,6}；")
P("      但「哪一侧是时间」随读法翻转 —— 本关只取棱侧，这条读法依赖须写明。")

# A4 下的表示分解（真算，不靠断言）
base = {p for p in stab}
P4 = [p for p in stab]
def fixed_on_subsets(p, subsets):
    return sum(1 for s in subsets if {(p[i] for i in s)} == set(s))

set2 = [frozenset([i, j]) for i in range(1, n) for j in range(i + 1, n)]   # 6 条底面棱
set4 = [frozenset([0, i]) for i in range(1, n)]         # 4 条含尖棱（按底面 4 顶点置换）
chi4 = Counter(sum(1 for s in set4 if {p[i] for i in s} == set(s)) for p in stab)
chi6 = Counter(sum(1 for s in set2 if {p[i] for i in s} == set(s)) for p in stab)
P("[2.6] 4 度置换特征标（不动点数 -> 元素数）：%s" % dict(sorted(chi4.items())))
P("      6 度置换特征标：%s" % dict(sorted(chi6.items())))

# A4 的 4 个不可约特征标：1、1'、1''、3
omega = sp.exp(2 * sp.pi * sp.I / 3)
parts = [frozenset([frozenset([1, 2]), frozenset([3, 4])]),
         frozenset([frozenset([1, 3]), frozenset([2, 4])]),
         frozenset([frozenset([1, 4]), frozenset([2, 3])])]


def z3_class(p):
    img = []
    for pt in parts:
        img.append(frozenset(frozenset([p[i] for i in blk]) for blk in pt))
    perm = [parts.index(x) for x in img]
    # 3 个分划上的置换，非恒等时是 3-轮换
    if perm == [0, 1, 2]:
        return 0
    return 1 if perm == [1, 2, 0] else 2


chars = {
    "1":   {p: sp.Integer(1) for p in stab},
    "1'":  {p: omega ** z3_class(p) for p in stab},
    "1''": {p: omega ** (2 * z3_class(p)) for p in stab},
    "3":   {p: sum(1 for i in range(n) if p[i] == i) - 2 for p in stab},
}


def inner(chi_num, chi_irr):
    return sp.nsimplify(sum(chi_num[p] * sp.conjugate(chi_irr[p]) for p in stab) / len(stab))


P("[2.7] 分解（内积实算）：")
for name, ss in (("4 度（含尖棱）", set4), ("6 度（底面棱）", set2)):
    num = {p: sum(1 for s in ss if {p[i] for i in s} == set(s)) for p in stab}
    mult = {k: sp.nsimplify(sp.re(inner(num, ch))) for k, ch in chars.items()}
    mult = {k: int(round(float(v))) for k, v in mult.items() if abs(complex(v)) > 1e-9}
    P("      %s = %s" % (name, " + ".join("%d·%s" % (v, k) if v > 1 else k for k, v in mult.items())))

# ============================================================
# §3
# ============================================================
P("")
P("-" * 78)
P("§3  sqrt5 的来源：5-轮换在 4 维上特征多项式 = Phi_5")
P("-" * 78)

g5 = [p for p in even if order_of(p) == 5][0]
Mg = Br * perm_mat_exact(g5) * Br.T
x = sp.symbols("x")
cp = sp.expand(Mg.charpoly(x).as_expr())
P("[3.1] 5-轮换 %s 在 4 维 sum=0 空间：迹 = %s" % (str(g5), sp.trace(Mg)))
P("      特征多项式 = %s" % sp.factor(cp))
P("      与 Phi_5 = x^4+x^3+x^2+x+1 之差 = %s"
  % sp.simplify(cp - (x ** 4 + x ** 3 + x ** 2 + x + 1)))
ev = np.linalg.eigvals(np.array(B @ perm_mat(g5) @ B.T, dtype=float))
P("      特征值相角（度）= %s => 4 维里是双旋转 72 度 与 144 度"
  % sorted(set(round(abs(np.angle(z)) * 180 / math.pi, 9) for z in ev)))

phi = (1 + sp.sqrt(5)) / 2
P("[3.2] 2cos72 = %s ；phi-1 = %s" % (sp.nsimplify(2 * sp.cos(2 * sp.pi / 5)), sp.simplify(phi - 1)))
P("      2cos144 = %s ；-phi = %s" % (sp.nsimplify(2 * sp.cos(4 * sp.pi / 5)), sp.simplify(-phi)))
P("      迹 = (phi-1) + (-phi) = -1，与 [3.1] 一致。")

D2 = sp.simplify(2 + 2 * phi ** 2)
Om = sp.simplify(2 * sp.sin(sp.pi / 5) ** 2)
P("[3.3] SU(2)_3 的 D^2 = 2 + 2*phi^2 = %s ；5+sqrt5 = %s ；差 = %s"
  % (sp.nsimplify(D2), sp.nsimplify(5 + sp.sqrt(5)), sp.simplify(D2 - 5 - sp.sqrt(5))))
P("      Omega_L = 2 sin^2(36 度) = %s ；(5-sqrt5)/4 = %s ；差 = %s"
  % (sp.nsimplify(Om), sp.nsimplify((5 - sp.sqrt(5)) / 4), sp.simplify(Om - (5 - sp.sqrt(5)) / 4)))
P("      => Phi_5、D^2(5)、Omega_L 同处 Q(sqrt5)；根是同一个 5 阶单位根，不是三个巧合。")

# ============================================================
# §4
# ============================================================
P("")
P("-" * 78)
P("§4  同一个 A5：子群计数 + 正规化子")
P("-" * 78)


def compose(p, q):
    return tuple(p[q[i]] for i in range(n))


def closure(gens):
    S = {G, *gens}
    changed = True
    while changed:
        changed = False
        for a in list(S):
            for b in list(S):
                c = compose(a, b)
                if c not in S:
                    S.add(c)
                    changed = True
    return frozenset(S)


subs = set()
for gg in even:
    subs.add(closure([gg]))
for a, b in itertools.combinations(even, 2):
    subs.add(closure([a, b]))
byord = {}
for s in subs:
    byord.setdefault(len(s), []).append(s)

ident = {60: "A5 全体", 12: "A4（点稳定子）", 10: "D5（五重轴稳定子）",
         6: "D3=S3（三重轴稳定子）", 5: "Z5", 4: "V4", 3: "Z3", 2: "Z2", 1: "平凡"}
P("[4.1] A5 的子群枚举（闭包法；A5 的真子群皆 2-生成，已覆盖）：")
P("      阶   个数   指数   身份")
for o in sorted(byord, reverse=True):
    P("      %2d   %4d   %4d   %s" % (o, len(byord[o]), 60 // o, ident.get(o, "?")))

for target in (12, 10, 6):
    if target not in byord:
        continue
    H = set(byord[target][0])
    norm = [p for p in even if all(compose(compose(p, h), tuple(np.argsort(p))) in H for h in H)]
    P("[4.2] 阶 %d 的样本子群：正规化子阶 = %d => 共轭类大小 = %d（子群总数 %d）%s"
      % (target, len(norm), 60 // len(norm), len(byord[target]),
         "，单一共轭类" if 60 // len(norm) == len(byord[target]) else "，非单一类"))

P("[4.3] 度数 = 指数，与几何对象对应：")
P("      指数 5  <-> 4-单形 5 顶点 / 十二面体内接 5 立方体     （5 个，单类）")
P("      指数 6  <-> 二十面体 6 条五重轴（对顶点）             （6 个，单类）")
P("      指数 10 <-> 4-单形 10 条棱 / 二十面体 10 条三重轴     （10 个，单类）")
P("      指数 12 <-> 二十面体 12 顶点                          （6 个子群 Z5）")
P("      指数 20 <-> 二十面体 20 面                            （10 个子群 Z3）")
P("      指数 30 <-> 二十面体 30 棱 / 15 条二重轴              （15 个子群 Z2）")
P("      指数 15 <-> V4 陪集（5 个子群）")

pc = Counter(sum(1 for e in edges if {(p[e[0]], p[e[1]])} == {e}) for p in even)
P("[4.4] 10 度棱置换表示不动点分布：%s；已知分解 1+4+5，平方和 1+16+25=42"
  % dict(sorted(pc.items())))
P("      校验 sum deg^2 = 1+9+9+16+25 = %d = |A5|" % (1 + 9 + 9 + 16 + 25))

tbl = {"1": [1, 1, 1, 1, 1],
       "3": [3, -1, 0, phi, 1 - phi],
       "3'": [3, -1, 0, 1 - phi, phi],
       "4": [4, 0, 1, -1, -1],
       "5": [5, 1, -1, 0, 0]}
okQ = True
for row in tbl.values():
    for v in row:
        d = sp.expand(v).as_coefficients_dict()
        if sp.simplify(v - (d.get(sp.Integer(1), 0) + d.get(sp.sqrt(5), 0) * sp.sqrt(5))) != 0:
            okQ = False
P("[4.5] A5 特征表全部取值落在 Q(sqrt5)：%s；行平方和（类大小 1,15,20,12,12）= %s"
  % (okQ, [sp.simplify(sum(c * v ** 2 for c, v in zip([1, 15, 20, 12, 12], row))) for row in tbl.values()]))

# ============================================================
# §5
# ============================================================
P("")
P("-" * 78)
P("§5  边界：SU(2)_3 与 Rep(A5) 不是同一个范畴")
P("-" * 78)

k = 3
dims = []
for j2 in range(0, k + 1):
    j = sp.Rational(j2, 2)
    dj = sp.simplify(sp.sin((2 * j + 1) * sp.pi / (k + 2)) / sp.sin(sp.pi / (k + 2)))
    dims.append((j, sp.nsimplify(dj)))
P("[5.1] SU(2)_3（j = 0,1/2,1,3/2）：")
for j, dj in dims:
    P("      j = %-3s d = %s" % (j, dj))
P("      秩 = %d ；D^2 = %s" % (len(dims), sp.nsimplify(sum(dj ** 2 for _, dj in dims))))
P("[5.2] Rep(A5)：秩 5，度数 1,3,3,4,5。秩不同（4 vs 5）=> **不是同一个融合范畴**。")
P("      共享的只有 Phi_5 / Q(sqrt5) / 五边形这一层，不是范畴层。")

# ============================================================
# §6
# ============================================================
P("")
P("=" * 78)
P("§6  判决")
P("=" * 78)
P("J1  4-单形的旋转群就是 A5（60），全对称群 S5（120）。判据成立，不是假设。")
P("J2  10 条棱是 A5 的 10 度单轨道表示；指数-10 子群恰 10 个且单一共轭类，")
P("    故「4-单形棱集」与「二十面体 10 条三重轴」是同一个 A5-集。10 不是两个巧合相等的数。")
P("J3  取尖后 4|6 是 A4 在棱集上的两条非平凡轨道，且是唯一非平凡等变分解；")
P("    4 = C(4,1)（锥/时间侧），6 = C(4,2)（底面/空间侧）。4+6=10 有群论根据。")
P("J4  sqrt5 来自同一个 5：5-轮换特征多项式 = Phi_5，双旋转 72/144，迹 -1；")
P("    D^2(5) = 2+2phi^2 = 5+sqrt5 与 Omega_L 同域。")
P("J5  边界：Rep(A5) 秩 5、SU(2)_3 秩 4，不是同一个范畴 ——「同一个 5」在群/域/度数三层成立，")
P("    在范畴层不成立。判决必须与这条边界一起写。")
P("J6  对 kappa：分母 10 从「计数表里的数」升级为「A5 的 10 度表示度数，其在尖稳定子下的")
P("    4|6 分解即时间|空间」。但分母为何是 10 的**平方**仍无解释（开口）。")

P("")
P("输出完毕。")

os.makedirs(os.path.dirname(OUT), exist_ok=True)
with open(OUT, "w", encoding="utf-8", newline="\n") as f:
    f.write("\n".join(_lines) + "\n")
print("\n[written] %s (%d lines)" % (OUT, len(_lines)))

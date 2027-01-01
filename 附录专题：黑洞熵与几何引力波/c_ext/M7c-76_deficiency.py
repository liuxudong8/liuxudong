# -*- coding: utf-8 -*-
"""
M7c-76　欠定度数在 672 张表上的分布

定义（本关确立）：
    未知数 n = T（每个理想四面体一个复形状参数 z_t）
    秩 rank = 胶合方程组的独立约束数
    欠定度数 def = n - rank
    T=2 时 def ∈ {0, 1, 2}：
      def=0  有限点集（含空集）——刚性
      def=1  1 维复曲线——欠定 1
      def=2  无约束（至少一条棱类角账恒成立）

已知：(6,6) 的 48 张是 def=0（两条独立方程、孤立解 (ω,ω)，M7c-43/48）；
     (4,8) 的 96 张是 def=1（两条塌成一条 z0+z1=1，M7c-75）。
待判：(2,10) 的 336 张。

做法：先按「棱类结构签名」去重（方程只依赖棱类结构，不依赖面配对编号），
     对每个唯一签名用 sympy 构造多项式、算多元 gcd、判维数，再回填统计。

关键一步：必须用 sp.cancel 约掉通分引入的伪因子（Z1 的极点 z=1 会在 numer 里
伪装成因子，M7c-75 的类0 就多带了 (z0-1)(z1-1)）。不约会把 def 判错。
"""

import os
import sys
from itertools import permutations, product
from collections import defaultdict, Counter

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_p = os.path.join(HERE, "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

TYPE = {}
for e, tp in zip([(0, 2), (1, 3), (1, 2), (0, 3), (0, 1), (2, 3)], [0, 0, 1, 1, 2, 2]):
    TYPE[tuple(sorted(e))] = tp


def edge_class_list(fm):
    euf = UF(6 * T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2):
            continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b:
                    continue
                euf.u(6 * t + EIDX[(a, b)], 6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
    d = defaultdict(list)
    for i in range(6 * T):
        d[euf.f(i)].append((i // 6, i % 6))
    return list(d.values())


def Zof_sym(tp, z):
    if tp == 0:
        return z
    if tp == 1:
        return 1 / (1 - z)
    return (z - 1) / z


def signature(EC):
    """棱类结构签名：只依赖价数、棱类型、四面体归属，与面配对编号无关。"""
    parts = []
    for cl in EC:
        parts.append(tuple(sorted((TYPE[EDGES[e]], t) for (t, e) in cl)))
    return tuple(sorted(parts))


def build_polys(EC, zs):
    """构造每条棱类的方程分子（已约掉伪因子）。"""
    out = []
    for cl in EC:
        p = sp.Integer(1)
        for (t, e) in cl:
            p *= Zof_sym(TYPE[EDGES[e]], zs[t])
        p = sp.cancel(p)                      # 先约掉棱内公共因子
        num = sp.numer(sp.cancel(p - 1))      # 再约 p-1，取分子
        out.append(sp.expand(num))
    return out


def deficiency(EC, zs):
    """返回 (def, 说明, polys)。"""
    polys = build_polys(EC, zs)
    nz = [p for p in polys if p != 0]
    if len(nz) == 0:
        return 2, "两条棱类角账均恒成立", polys
    if len(nz) == 1:
        return 1, "只有一条棱类给出实质约束", polys
    # 两条都有内容：判 gcd
    try:
        G = sp.gcd(sp.Poly(nz[0], *zs), sp.Poly(nz[1], *zs)).as_expr()
    except Exception as ex:
        return -9, "gcd 失败: %r" % (ex,), polys
    deg = sp.Poly(G, *zs).total_degree() if G != 0 else -1
    if deg >= 1:
        return 1, "两条方程有非常数公因子（解集正维）", polys
    return 0, "两条方程互素（解集 0 维）", polys


print("=" * 92)
print("M7c-76  欠定度数 def = T - rank 在 672 张表上的分布")
print("=" * 92)
print("")

# ---------- 枚举全部 672 张 ----------
slots = [(t, f) for t in range(T) for f in range(4)]
MATCH = list(matchings(slots))
zs = [sp.Symbol("z%d" % i) for i in range(T)]

tables = []
for mi, mk in enumerate(MATCH):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms):
            continue
        fm, Vc, Ec = build(mk, perms)
        if len(Ec) != T or len(Vc) != 1:
            continue
        if not all(link_ok(fm, set(cl)) for cl in Vc):
            continue
        val = tuple(sorted(len(c) for c in Ec))
        if val not in ((2, 10), (4, 8), (6, 6)):
            continue
        EC = edge_class_list(fm)
        tables.append((mi, perms, val, signature(EC), EC))

print("[A] 枚举")
print("    通过链接三件套的 T=2 单尖点表：%d 张" % len(tables))
cnt_val = Counter(t[2] for t in tables)
for v in sorted(cnt_val):
    print("      价数 %-8s %4d 张" % (str(v), cnt_val[v]))
print("")

sig_by_val = defaultdict(set)
for (mi, perms, val, sig, EC) in tables:
    sig_by_val[val].add(sig)

print("[B] 棱类结构签名去重（方程只依赖签名）")
print("    %-10s %-8s %s" % ("价数", "签名数", "每签名对应表数（最多 5 个）"))
for v in sorted(sig_by_val):
    c = Counter(t[3] for t in tables if t[2] == v)
    top = c.most_common(5)
    print("    %-10s %-8d %s" % (str(v), len(sig_by_val[v]),
                                 ", ".join("%d" % n for _, n in top)))
print("")

# ---------- 对每个唯一签名算 def ----------
print("[C] 逐签名算欠定度数")
print("    %-10s %-4s %-4s %s" % ("价数", "def", "表数", "说明"))
def_of_sig = {}
for v in sorted(sig_by_val):
    for sig in sorted(sig_by_val[v], key=lambda s: -len(s)):
        EC = None
        for (mi, perms, val2, s2, ec2) in tables:
            if val2 == v and s2 == sig:
                EC = ec2
                break
        d, note, polys = deficiency(EC, zs)
        def_of_sig[(v, sig)] = d
        n = sum(1 for t in tables if t[2] == v and t[3] == sig)
        print("    %-10s %-4d %-4d %s" % (str(v), d, n, note))
        for k, p in enumerate(polys):
            print("              类%d: %s" % (k, sp.factor(p) if p != 0 else "0（恒成立）"))
print("")

# ---------- 汇总 ----------
print("[D] 按价数的欠定度数分布")
print("    %-10s %s" % ("价数", "def 分布（表数）"))
grand = defaultdict(int)
for v in sorted(sig_by_val):
    dd = Counter()
    for (mi, perms, val, sig, EC) in tables:
        if val != v:
            continue
        dd[def_of_sig[(v, sig)]] += 1
    line = ", ".join("def=%d: %d 张" % (k, dd[k]) for k in sorted(dd))
    print("    %-10s %s" % (str(v), line))
    for k in dd:
        grand[k] += dd[k]
print("    %-10s %s" % ("合计", ", ".join("def=%d: %d 张" % (k, grand[k]) for k in sorted(grand))))
print("")

# ---------- 同构类内一致性自检（纪律 230） ----------
print("[E] 自检：def 是否对同构类良定义（纪律 230 的换写法检验）")
print("    (4,8) 的 96 张已知只有 1 个同构类，若其 def 全部相同，则该量通过换写法检验。")
ok_all = True
for v in sorted(sig_by_val):
    ds = set(def_of_sig[(v, sig)] for sig in sig_by_val[v])
    flag = "一致" if len(ds) == 1 else "**不一致**"
    if len(ds) != 1:
        ok_all = False
    print("    %-10s 该价数下 def 取值集合 = %s  ⟹ %s" % (str(v), sorted(ds), flag))
print("")

# ---------- 验证定理：两条棱类的 ∏Z 互为倒数 ----------
print("[F] 验证定理：∏(类0) · ∏(类1) ≡ 1")
print("    引理：四面体的 6 条棱按对边分 3 对、每对同一标号，故 6 条棱的乘积 = (z z' z'')²，")
print("          而 z z' z'' = z·(1/(1-z))·((z-1)/z) = (z-1)/(1-z) = -1，故乘积 = (-1)² = 1。")
print("    推论：2 个四面体、2 条棱类时，两类覆盖全部 12 条棱，故 ∏(类0)·∏(类1) = 1。")
print("")
print("    %-10s %-6s %s" % ("价数", "检验", "结果"))
theorem_ok = True
for v in sorted(sig_by_val):
    for sig in sig_by_val[v]:
        EC = None
        for (mi, perms, val2, s2, ec2) in tables:
            if val2 == v and s2 == sig:
                EC = ec2
                break
        ps = []
        for cl in EC:
            p = sp.Integer(1)
            for (t, e) in cl:
                p *= Zof_sym(TYPE[EDGES[e]], zs[t])
            ps.append(sp.cancel(p))
        if len(ps) != 2:
            continue
        prod = sp.cancel(ps[0] * ps[1])
        ok = (sp.simplify(prod - 1) == 0)
        if not ok:
            theorem_ok = False
            print("    %-10s 签名 %s  ⟹ ∏ = %s  **不为 1**" % (str(v), "…", sp.simplify(prod)))
print("    全部 %d 个签名的 ∏(类0)·∏(类1) 是否恒等于 1 ： %s"
      % (sum(len(s) for s in sig_by_val.values()), "是 ✓" if theorem_ok else "否 ✗"))
print("")
print("    ⟹ p_1 = 1/p_0，故 p_1 = 1 ⟺ p_0 = 1：两条棱类的角账恒等价，")
print("      独立条件数恒为 1，与价数无关。这就是 672 张全判 def=1 的原因。")
print("")

# ---------- 判决 ----------
print("=" * 92)
print("[G] 判决")
print("=" * 92)
print("")
print("    ① 原始意图作废。本关本想把 def = T - rank 当作候选分层量，")
print("       预期 (6,6) 给 0、(4,8) 给 1、(2,10) 未知，从而在三个价数类上读出梯度。")
print("       实际结果：672 张全部 def=1。")
print("")
print("    ② 不是数据错，是预期错——而且错在一条定理上。")
print("       每个理想四面体的 6 条棱按对边分 3 对、每对共用同一标号，故 6 条棱的乘积")
print("       恒等于 (z z' z'')² = (-1)² = 1。2 个四面体、2 条棱类时两类覆盖全部 12 条棱，")
print("       于是 ∏(类0)·∏(类1) ≡ 1，即 p_1 = 1/p_0。两条角账恒等价。")
print("       ⟹ T=2 单尖点的棱条件**结构性地**欠定 1，与价数、与签名全无关。")
print("")
print("    ③ m004 为什么仍然是刚性的？因为刚性不来自棱条件，来自 cusp 条件。")
print("       棱条件给 1 维解族，cusp 的周线抛物条件再切一刀，才落到孤立点 z=ω。")
print("       这正是 M7c-43 要走 cusp_mults/corner_tri/sigma 那条路的原因。")
print("")
print("    ④ 因此 def（只算棱条件）**没有区分力，候选作废**。")
print("       作废的理由是**定理级**的（被恒等式锁死、恒为常数），不是「数据不够」或「噪声大」。")
print("       纪律 227 要求区分「结论是否定」与「判据无效」；本例是第三种：")
print("       **判据有效但量恒为常数**——它能算，只是对所有对象给同一个值。")
print("")
print("    ⑤ 若要恢复区分力，只能把 cusp 条件的秩也算进 rank。")
print("       但 cusp 条件是矩阵方程（周线 holonomy 的抛物性），不是多项式，")
print("       其「秩」不像棱条件那样能直接由 gcd 读出。T=3 时棱类数可能 ≥3，")
print("       棱条件本身就可能不再退化成 1 条——那才是 def 真正可能有区分力的地方。")
print("")
if theorem_ok:
    print("    定理在本数据上验证通过，可作为 M7c-76 的正面产出入账。")
else:
    print("    定理验证**未通过**，须先查清反例再谈判决。")


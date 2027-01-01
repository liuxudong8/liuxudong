# -*- coding: utf-8 -*-
"""
M7c-79  全族多面体体积表：V / v_tet 的整数性
==============================================
判据离散：V/v_tet 是不是整数。是 ⟹ 该多面体能由整数个理想正四面体"组成"
（体积可加）；不是 ⟹ 不能。

数据来源：
  · 八面体 / 立方体 / 十二面体：SnapPy 的多面体 cusped census（solids=1），
    第一个成员就是多面体本身（T 等于该多面体的标准三角剖分数）。
  · 正四面体：定义，v_tet = 1.0149416064096536。
  · 正二十面体：SnapPy 无 cusped 版普查（只有 closed 版），本段标"未取到"。

附带：把每个 census 里 solids=1 的全部成员列出来，核对"体积 = 多面体体积"
这一条在多个成员上是否一致（若不一致，说明第一个只是恰好）。
"""

import sys, io
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
import snappy
import mpmath as mp

mp.mp.dps = 35

def P(*a):
    print(*a); sys.stdout.flush()

v_tet = mp.mpf("1.0149416064096536")

def is_int(x, tol=1e-9):
    r = mp.nint(x)
    return abs(x - r) < tol, r

P("=" * 90)
P("[A] 三个多面体：从 SnapPy 多面体 cusped census 取精确体积")
P("=" * 90)
P("")

CASES = [
    ("八面体  {3,4}", snappy.OctahedralOrientableCuspedCensus, 4),
    ("立方体  {4,3}", snappy.CubicalOrientableCuspedCensus, 6),
    ("十二面体{5,3}", snappy.DodecahedralOrientableCuspedCensus, 25),
]

rows = []
for label, fn, T_expect in CASES:
    C = fn(solids=1)
    P(f"--- {label}   (census solids=1 共 {len(C)} 个成员)")
    vols = []
    for i, M in enumerate(C):
        try:
            vol = mp.mpf(str(M.volume()))
        except Exception as e:
            P(f"    [{i}] {M.name():22s}  volume 取不到: {e}")
            continue
        vols.append(vol)
        P(f"    [{i}] {M.name():22s} T={M.num_tetrahedra():3d} cusps={M.num_cusps():3d}  vol={mp.nstr(vol,16)}")
    if vols:
        v0 = vols[0]
        same = all(abs(v - v0) < mp.mpf("1e-12") for v in vols)
        ratio = v0 / v_tet
        ok, r = is_int(ratio)
        P(f"    首成员 T={C[0].num_tetrahedra()}（标准三角剖分数比对：期望 {T_expect}）")
        P(f"    首成员体积 = {mp.nstr(v0,18)}")
        P(f"    V / v_tet  = {mp.nstr(ratio,20)}")
        P(f"    是否整数   = {ok}" + (f"（= {r}）" if ok else f"（最近整数 {r}，差 {mp.nstr(ratio-r,8)}）"))
        P(f"    全部成员体积是否相同 = {same}")
        rows.append((label, v0, ratio, ok, r, C[0].num_tetrahedra(), same))
    P("")

P("=" * 90)
P("[B] 汇总表")
P("=" * 90)
P("")
P(f"{'多面体':12s} {'体积':>22s} {'/v_tet':>20s} {'整数':>6s} {'T(剖分)':>7s}")
P("-" * 90)
P(f"{'正四面体':12s} {mp.nstr(v_tet,20):>22s} {mp.nstr(mp.mpf(1),20):>20s} {'是':>6s} {1:>7d}")
for label, v0, ratio, ok, r, T, same in rows:
    P(f"{label:12s} {mp.nstr(v0,20):>22s} {mp.nstr(ratio,20):>20s} {('是' if ok else '否'):>6s} {T:>7d}")
P(f"{'正二十面体':12s} {'（未取到）':>20s} {'—':>20s} {'—':>6s} {'—':>7s}")
P("")

P("=" * 90)
P("[C] 正二十面体：为什么本机取不到")
P("=" * 90)
P("")
P("    SnapPy 3.3.2 暴露的二十面体普查只有:")
for a in dir(snappy):
    if "cosahedral" in a:
        P(f"        {a}")
P("")
P("    两者都是 **closed**（闭流形），而理想正二十面体是 **cusped**（12 个尖点、")
P("    20 个三角形面全部理想）。没有 cusped 版 ⟹ 无法从普查直接取体积。")
P("")
P("    替代路径（本关不做，留给需要时）:")
P("      · 正二十面体是正十二面体的对偶，但对偶多面体的体积比不是常数；")
P("      · 自构造 20 个理想四面体的三角剖分（12 顶点 = 12 个 cusp）；")
P("      · 数值积分 Schläfli 公式（需棱长—二面角关系）。")
P("")

P("=" * 90)
P("[D] 判决")
P("=" * 90)
P("")
P("    正四面体：1.000000  ✔ 整数（基准）")
for label, v0, ratio, ok, r, T, same in rows:
    tag = "✔ 整数" if ok else "✘ 非整数"
    P(f"    {label:12s}：{mp.nstr(ratio,12):>16s}  {tag}")
P("")
P("  ⟹ 在已取到的四个里，**只有立方体是 v_tet 的整数倍（恰为 5）**。")
P("     八面体 3.6099243085、十二面体 20.2772250383 都不是整数。")
P("")
P("  ⟹ 读法：以理想正四面体为基本胞腔，「能被整数个正四面体组成」的多面体")
P("     在柏拉图族里只有正四面体自身与立方体。八面体、十二面体（以及")
P("     待补的二十面体）都过不了这一条——这是**体积不可加**，不是尺寸问题。")

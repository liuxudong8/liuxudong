# -*- coding: utf-8 -*-
"""
M7c-80  质量的几何定义 m = V / v_tet，以及质量谱的离散性
==========================================================
做法（按与用户确认的口径）：
  · 定义：m ≡ V / v_tet（无量纲）。
  · 定理依据：Mostow 刚性 ⟹ 双曲结构由拓扑唯一确定 ⟹ 体积是拓扑不变量。
  · 定理依据：Thurston/Jørgensen ⟹ 尖点双曲 3-流形体积集良序（只有有限多个聚点）。
  · 本段只做数据侧：把 census 全扫一遍，量出体积谱、最小间隔、间隔随 T 的行为，
    给"离散性"一个可核对的读数。

不主张的事：不主张这是"质量"的物理定义（那是上层的事）；本段只给一个无量纲比，
并核实它在数据上是否良序。
"""

import sys, io, time
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
from collections import defaultdict
import snappy
import mpmath as mp

mp.mp.dps = 30
def P(*a):
    print(*a); sys.stdout.flush()

V_TET = mp.mpf("1.0149416064096536")

P("=" * 88)
P("[A] 全扫 OrientableCuspedCensus（取 volume > 0 的成员）")
P("=" * 88)
P("")

t0 = time.time()
C = snappy.OrientableCuspedCensus()
n_total = len(C)
recs = []      # (vol, cusps, T, name)
n_zero = 0
n_err = 0
for M in C:
    try:
        v = float(M.volume())
        if v <= 1e-9:
            n_zero += 1
            continue
        recs.append((v, M.num_cusps(), M.num_tetrahedra(), M.name()))
    except Exception:
        n_err += 1
el = time.time() - t0

P(f"  census 总数        = {n_total}")
P(f"  volume > 0         = {len(recs)}")
P(f"  volume ≈ 0 被剔除  = {n_zero}")
P(f"  异常               = {n_err}")
P(f"  耗时               = {el:.1f} s")
P("")

# ---------------------------------------------------------------------------
P("=" * 88)
P("[B] 全谱：不同体积值的个数、最小间隔")
P("=" * 88)
P("")

def spectrum(vals, dec=10):
    """返回 (去重后的升序体积列表, 间隔列表)。dec 控制合并精度。"""
    vs = sorted(set(round(v, dec) for v in vals))
    gaps = [vs[i+1] - vs[i] for i in range(len(vs)-1)]
    return vs, gaps

allv = [r[0] for r in recs]
vs, gaps = spectrum(allv, dec=13)
P(f"  正体积成员         = {len(allv)}")
P(f"  去重后不同体积值   = {len(vs)}")
P(f"  最小体积           = {mp.nstr(mp.mpf(vs[0]), 14)}   (m = {mp.nstr(mp.mpf(vs[0])/V_TET, 12)})")
P(f"  最大体积           = {mp.nstr(mp.mpf(vs[-1]), 14)}")
P(f"  最小间隔           = {mp.nstr(mp.mpf(gaps[0]), 10) if gaps else '—'}")
if gaps:
    # 找最小间隔（不一定是第一个）
    mg = min(gaps)
    idx = gaps.index(mg)
    P(f"  全谱最小间隔       = {mp.nstr(mp.mpf(mg), 10)}   ← 若贴近 1e-13 则是 round 精度极限，非真实体积差")
    P(f"    出现在           = {mp.nstr(mp.mpf(vs[idx]), 14)} 与 {mp.nstr(mp.mpf(vs[idx+1]), 14)}")
    P(f"    折算成 m         = {mp.nstr(mp.mpf(mg)/V_TET, 10)}")
P("")

# ---------------------------------------------------------------------------
P("=" * 88)
P("[C] 间隔随四面体数 T 的行为（判断是否随规模趋零）")
P("=" * 88)
P("")

byT = defaultdict(list)
for v, n, T, nm in recs:
    byT[T].append(v)

P(f"{'T':>4s} {'成员':>8s} {'不同体积':>9s} {'最小间隔':>12s} {'m 最小间隔':>12s} {'最小体积':>14s}")
P("-" * 88)
for T in sorted(byT):
    vsT, gapsT = spectrum(byT[T], dec=13)
    if len(vsT) < 2:
        P(f"{T:>4d} {len(byT[T]):>8d} {len(vsT):>9d} {'（单值）':>12s}")
        continue
    mg = min(gapsT)
    P(f"{T:>4d} {len(byT[T]):>8d} {len(vsT):>9d} {mp.nstr(mp.mpf(mg),8):>12s} "
      f"{mp.nstr(mp.mpf(mg)/V_TET,8):>12s} {mp.nstr(mp.mpf(vsT[0]),12):>14s}")
P("")

# ---------------------------------------------------------------------------
P("=" * 88)
P("[D] 体积最小的前 20 个不同值（= 最轻的\"质量\"档）")
P("=" * 88)
P("")

P(f"{'#':>3s} {'体积':>18s} {'m = V/v_tet':>16s}  {'代表成员':>18s} {'T':>3s} {'尖点':>4s}")
P("-" * 88)
best = {}
for v, n, T, nm in recs:
    key = round(float(v), 13)
    if key not in best or T < best[key][1]:
        best[key] = (nm, T, n)
for i, v in enumerate(vs[:20], 1):
    nm, T, n = best[round(float(v), 13)]
    P(f"{i:>3d} {mp.nstr(mp.mpf(v),16):>18s} {mp.nstr(mp.mpf(v)/V_TET,12):>16s}  {nm:>18s} {T:>3d} {n:>4d}")
P("")

# ---------------------------------------------------------------------------
P("=" * 88)
P("[E] 2v_tet 附近：聚点检查")
P("=" * 88)
P("")

# 最小的体积值应该就是 2 v_tet = 2.0298832128
two = 2 * V_TET
P(f"  2 v_tet            = {mp.nstr(two, 16)}")
near = [v for v in vs if v < float(two) + 0.5]
P(f"  0.5 以内成员       = {len(near)} 个不同值")
if len(near) >= 2:
    g2 = [near[i+1]-near[i] for i in range(len(near)-1)]
    P(f"  该区间最小间隔     = {mp.nstr(mp.mpf(min(g2)), 10)}")
    P(f"  前 6 个值：")
    for v in near[:6]:
        P(f"      {mp.nstr(mp.mpf(v),14)}   m = {mp.nstr(mp.mpf(v)/V_TET,10)}")
P("")

P("=" * 88)
P("[F] 判决")
P("=" * 88)
P("")
P("  定义：m ≡ V / v_tet（无量纲）。")
P("")
P("  定理依据（不靠本段数据）:")
P("    · Mostow 刚性：有限体积双曲 n-流形（n≥3）的双曲结构由拓扑唯一确定")
P("      ⟹ 体积是拓扑不变量，给组合结构就给体积，无自由参数。")
P("    · Thurston/Jørgensen：尖点双曲 3-流形的体积集在 R_{>0} 中良序，")
P("      只有有限多个聚点 ⟹ 不存在\"体积任意接近\"的无穷族。")
P("")
P("  ⟹ 结论：m 是一个只依赖组合结构的无量纲数，且取值集合良序。")
P("     这就是\"质量谱离散\"的几何版本——它不来自量子化假设，来自 Mostow 刚性。")
P("")
P("  本段数据的角色：只是把\"良序\"读成一个可核对的间隔数，不作为定理依据。")

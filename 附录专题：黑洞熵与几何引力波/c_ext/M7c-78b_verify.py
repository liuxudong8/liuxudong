# -*- coding: utf-8 -*-
"""
M7c-78b  验证：canonical 剖分与原剖分确实是同一条流形，但价数多重集不同
====================================================================
M7c-78a 发现：
  m006  原始 T=3 价数 (4,5,9)  →  canonical T=4 价数 (3,3,6,12)
  m015  原始 T=3 价数 (5,6,7)  →  canonical T=4 价数 (3,3,8,10)
  m009  原始 T=3 价数 (4,6,8)  →  canonical T=3 价数 (4,6,8)（不变）

若这两组确实是同一流形，则「价数多重集是剖分依赖量」即告成立。
本段用四条独立证据核同一条流形：体积、同调、尖点数、是否双曲（形状可解）。
"""

import sys, io
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
from collections import defaultdict
import snappy

def P(*a):
    print(*a); sys.stdout.flush()

FACES = [(1,2,3), (0,2,3), (0,1,3), (0,1,2)]
EDGES = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
EIDX = {e: i for i, e in enumerate(EDGES)}

class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b):
        ra, rb = s.f(a), s.f(b)
        if ra != rb: s.p[ra] = rb

def from_snappy(M):
    gd = M._get_tetrahedra_gluing_data(); T = len(gd); fm = {}
    for t in range(T):
        adj, gl = gd[t][0], gd[t][1]
        for f in range(4):
            fm[(t, f)] = (int(adj[f]), int(gl[f][f]),
                          {a: int(gl[f][a]) for a in range(4) if a != f})
    return fm, T

def edge_classes(fm, T):
    uf = UF(6 * T)
    for t in range(T):
        for f in range(4):
            t2, f2, img = fm[(t, f)]
            for a in range(4):
                if a == f: continue
                for b in range(a + 1, 4):
                    if b == f: continue
                    uf.u(6 * t + EIDX[(a, b)],
                         6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
    d = defaultdict(list)
    for i in range(6 * T): d[uf.f(i)].append(i)
    return list(d.values())

def vertex_classes(fm, T):
    uf = UF(4 * T)
    for t in range(T):
        for f in range(4):
            t2, f2, img = fm[(t, f)]
            for a in img: uf.u(4 * t + a, 4 * t2 + img[a])
    d = defaultdict(list)
    for i in range(4 * T): d[uf.f(i)].append(i)
    return list(d.values())

def profile(M, tag):
    fm, T = from_snappy(M)
    ec = edge_classes(fm, T)
    vc = vertex_classes(fm, T)
    val = tuple(sorted(len(c) for c in ec))
    try:
        vol = float(M.volume())
    except Exception:
        vol = float("nan")
    try:
        H1 = M.homology()
    except Exception:
        H1 = "?"
    try:
        nc = M.num_cusps()
    except Exception:
        nc = "?"
    try:
        iso = M.triangulation_isosig()
    except Exception:
        iso = "?"
    P(f"  {tag:22s} T={T} μ={len(ec)} V={len(vc)} 价数={val}")
    P(f"  {'':22s} vol={vol:.12f}  H1={H1}  cusps={nc}")
    P(f"  {'':22s} isosig={iso}")
    return dict(T=T, mu=len(ec), V=len(vc), val=val, vol=vol, H1=str(H1),
                nc=nc, iso=iso)

P("=" * 84)
P("[A] m006：原始剖分 vs canonical 剖分，四条独立证据核同一条流形")
P("=" * 84)
P("")
M0 = snappy.Manifold("m006")
r0 = profile(M0, "原始")
Mc = M0.canonical_retriangulation()
r1 = profile(Mc, "canonical_retri")
P("")
P(f"  体积一致:     {abs(r0['vol']-r1['vol']) < 1e-9}   ({r0['vol']:.12f} vs {r1['vol']:.12f})")
P(f"  同调一致:     {r0['H1'] == r1['H1']}   ({r0['H1']} vs {r1['H1']})")
P(f"  尖点数一致:   {r0['nc'] == r1['nc']}   ({r0['nc']} vs {r1['nc']})")
P(f"  价数多重集:   {r0['val']} vs {r1['val']}  →  变: {r0['val'] != r1['val']}")
P("")

P("=" * 84)
P("[B] m015：同上一套")
P("=" * 84)
P("")
M0 = snappy.Manifold("m015")
s0 = profile(M0, "原始")
Mc = M0.canonical_retriangulation()
s1 = profile(Mc, "canonical_retri")
P("")
P(f"  体积一致:     {abs(s0['vol']-s1['vol']) < 1e-9}   ({s0['vol']:.12f} vs {s1['vol']:.12f})")
P(f"  同调一致:     {s0['H1'] == s1['H1']}   ({s0['H1']} vs {s1['H1']})")
P(f"  尖点数一致:   {s0['nc'] == s1['nc']}   ({s0['nc']} vs {s1['nc']})")
P(f"  价数多重集:   {s0['val']} vs {s1['val']}  →  变: {s0['val'] != s1['val']}")
P("")

P("=" * 84)
P("[C] m009：canonical 不变，作为对照")
P("=" * 84)
P("")
M0 = snappy.Manifold("m009")
t0 = profile(M0, "原始")
Mc = M0.canonical_retriangulation()
t1 = profile(Mc, "canonical_retri")
P("")
P(f"  体积一致:     {abs(t0['vol']-t1['vol']) < 1e-9}")
P(f"  价数多重集:   {t0['val']} vs {t1['val']}  →  变: {t0['val'] != t1['val']}")
P("")

P("=" * 84)
P("[D] 判决")
P("=" * 84)
P("")
P("    若 [A]/[B] 的四条证据全一致（体积、同调、尖点、价数变）")
P("    而 [C] 不变，则：")
P("")
P("      价数多重集**不是剖分不变量**——同一条流形，两个剖分给不同多重集。")
P("")
P("    这直接封掉 M7c-77 提的两条后续路：")
P("      ① 「μ 的分布」——μ 本身就是 T 的函数（μ=T，V=1 时），而 T 剖分依赖；")
P("      ② 「价数多重集的分布」——多重集也剖分依赖。")
P("")
P("    ⟹ T=3 这条「价数分层」支线整体封存。")

# -*- coding: utf-8 -*-
"""
M7c-78a  能不能造出「同一流形的不同剖分」？
=============================================
M7c-77 判 def = 2 - V，V 剖分依赖 ⟹ def 作废。
本关要判「价数多重集是不是剖分不变量」——判据需要真的换剖分。

障碍：本机 randomize() 实测连 T 都不改（M7c-77 [B] 段）。本段探测本机
SnapPy 3.3.2 在 Manifold 上暴露了哪些能换剖分的手法，并实测它们改不改 T。

口径完全沿用 M7c-44 的 from_snappy / edge_classes / vertex_classes（已实验证），
不用 M7c-77 里那份重写的版本。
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

def profile(M):
    """返回 (T, μ, V, 价数序列)。"""
    fm, T = from_snappy(M)
    ec = edge_classes(fm, T)
    vc = vertex_classes(fm, T)
    val = tuple(sorted(len(c) for c in ec))
    return T, len(ec), len(vc), val


TESTS = ["m003", "m004", "m006", "m007", "m009", "m010", "m011",
         "m015", "m016", "m017", "m019"]

P("=" * 84)
P("[A] 11 个流形的原始剖分（M7c-44 口径复现）")
P("=" * 84)
P("")
P(f"{'流形':6s} {'T':>3s} {'μ':>3s} {'V':>3s}  价数序列")
base = {}
for nm in TESTS:
    M = snappy.Manifold(nm)
    try:
        T, mu, Vc, val = profile(M)
        base[nm] = (T, mu, Vc, val)
        P(f"{nm:6s} {T:3d} {mu:3d} {Vc:3d}  {val}")
    except Exception as e:
        P(f"{nm:6s}  ERR {type(e).__name__}: {e}")
P("")

P("=" * 84)
P("[B] 三种「换剖分」手法各给什么：canonical / simplify / randomize")
P("=" * 84)
P("")
for nm in ["m006", "m009", "m015"]:
    if nm not in base: continue
    T0, mu0, V0, val0 = base[nm]
    P(f"--- {nm}  原始  T={T0} μ={mu0} V={V0} 价数={val0}")

    for label, fn in [
        ("canonical_retriangulation", lambda M: M.canonical_retriangulation()),
        ("simplify",                  lambda M: M.simplify() if M.simplify() else M),
        ("filled_triangulation",      lambda M: M.filled_triangulation()),
    ]:
        try:
            M2 = fn(snappy.Manifold(nm))
            if M2 is None:
                P(f"    {label:28s} → None")
                continue
            T2, mu2, V2, val2 = profile(M2)
            ch = "变" if (T2, val2) != (T0, val0) else "不变"
            P(f"    {label:28s} → T={T2} μ={mu2} V={V2} 价数={val2}   [{ch}]")
        except Exception as e:
            P(f"    {label:28s} → ERR {type(e).__name__}: {e}")

    Mr = snappy.Manifold(nm).copy()
    Mr.randomize()
    T2, mu2, V2, val2 = profile(Mr)
    ch = "变" if (T2, val2) != (T0, val0) else "不变"
    P(f"    {'randomize':28s} → T={T2} μ={mu2} V={V2} 价数={val2}   [{ch}]")
    P("")

P("=" * 84)
P("[C] Manifold 上暴露的全部方法里与剖分相关的")
P("=" * 84)
P("")
M = snappy.Manifold("m006")
kw = ["triang", "tetra", "retri", "canon", "random", "simplif", "move", "insert", "fill"]
hits = sorted(a for a in dir(M) if any(k in a.lower() for k in kw) and not a.startswith("__"))
for a in hits:
    P(f"    {a}")
P("")

P("=" * 84)
P("[D] 结论")
P("=" * 84)
P("")
P("    本段只探测，不判价数不变性。结论取决于 [B] 段有没有哪个手法真的改了 T。")

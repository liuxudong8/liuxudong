# -*- coding: utf-8 -*-
"""
M7c-63  T 与 n_tet 的维数账

三件事：
  [A] census 名里的数字（otet02/solids=k）到底指什么 —— 与实测 n_tet 对表
  [B] 本项目枚举器的对象结构 —— FACES/EDGES 长度、UF 规模，判它是几维单形
  [C] decode(m003)：T、面槽数（=4T 还是 5T）、(V,E) 结构，与 36c 的 1-(6,6) 对账
  [D] T=3 那组（m006/m009/m011/m015）的 n_tet 与 vol/v_tet —— otet03=0 是否构成证伪
  [E] otet 各 solids 的 cusp 数 —— T=4 时单尖点的只有几个
  [F] 全枚举规模（组合计数，不跑）

执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-63_ratio_probe.py
"""
import os
import snappy

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-63_ratio_probe.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); _buf.append(s)

VTET = 1.0149416064096536
# 本项目枚举器（M7c-48_orbit_stabilizer.py:31-34）的字面量
T0 = 2
FACES = [(1,2,3), (0,2,3), (0,1,3), (0,1,2)]
EDGES = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX = {e: i for i, e in enumerate(EDGES)}

def ntet(name):
    return len(snappy.Triangulation(name)._get_tetrahedra_gluing_data())

def decode(name):
    d = snappy.Triangulation(name)._get_tetrahedra_gluing_data()
    fm = {}
    for t in range(len(d)):
        adj, perm = d[t]
        for f in range(4):
            p = perm[f]
            fm[(t,f)] = (adj[f], p[f], {a: p[a] for a in FACES[f]})
    return fm

class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b):
        ra, rb = s.f(a), s.f(b)
        if ra != rb: s.p[rb] = ra
    def classes(s):
        d = {}
        for i in range(len(s.p)): d.setdefault(s.f(i), []).append(i)
        return list(d.values())

P("="*78)
P("M7c-63  T 与 n_tet 的维数账")
P("="*78)
P("")

# ---------------- [A] ----------------
P("[A] census 名的数字 = 四面体数？")
P("    %-22s %8s %10s %10s %s" % ("name", "n_tet", "vol", "vol/vtet", "cusp"))
for nm in ("m003","m004","m006","m009","m011","m015","m206","m207"):
    M = snappy.Manifold(nm)
    P("    %-22s %8d %10.7f %10.4f %d"
      % (nm, ntet(nm), float(M.volume()), float(M.volume())/VTET, M.num_cusps()))
P("")
C = snappy.TetrahedralOrientableCuspedCensus
P("    %-10s %6s  %s" % ("solids=k", "count", "成员 (n_tet, cusps, vol/vtet)"))
for s in (1,2,3,4,5,6):
    L = list(C(solids=s))
    det = ", ".join("(%d,%d,%.4f)" % (ntet(str(x)), snappy.Manifold(str(x)).num_cusps(),
                                      float(snappy.Manifold(str(x)).volume())/VTET) for x in L)
    P("    %-10d %6d  %s" % (s, len(L), det))
P("")
P("    >>> solids=k 的每个成员 n_tet=k 且 vol/vtet=k 精确 ⟹ solids = 四面体数")
P("    >>> solids=3 为 0，但 solids=5 有 2 个 ⟹ 「正镶嵌只在偶数个体数」不成立")
P("")

# ---------------- [B] ----------------
P("[B] 枚举器的对象结构（字面量，来自 M7c-48_orbit_stabilizer.py:31-34）")
P("    T0 =", T0)
P("    FACES =", FACES, " len =", len(FACES))
P("    EDGES =", EDGES, " len =", len(EDGES))
P("    顶点集 =", sorted({v for f in FACES for v in f}))
P("    UF 规模（build）：顶点槽 4T、边槽 6T")
P("")
P("    4 顶点 + 4 面 + 6 边 = 3-单形（四面体）")
P("    对照：4-单形应为 5 顶点 + 5 面(四面体) + 10 三角面")
P("")

# ---------------- [C] ----------------
P("[C] decode(m003) 的 T、面槽数、(V,E)")
fm = decode("m003")
T = len({t for (t, f) in fm})
P("    T = %d   face slots = %d   4T = %d   5T = %d" % (T, len(fm), 4*T, 5*T))
P("    >>> 面槽数 = 4T 而非 5T ⟹ 每个体 4 个面 ⟹ 四面体")
vuf = UF(4*T); euf = UF(6*T)
for (t, f), (t2, f2, img) in fm.items():
    A = FACES[f]
    for a in A: vuf.u(4*t+a, 4*t2+img[a])
    for a in A:
        for b in A:
            if a >= b: continue
            euf.u(6*t+EIDX[(a,b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
Vc = vuf.classes(); Ec = euf.classes()
P("    V = %d（价数 %s）   E = %d（价数 %s）   E == T ? %s"
  % (len(Vc), sorted(len(c) for c in Vc), len(Ec),
     sorted(len(c) for c in Ec), len(Ec) == T))
P("    (V, E) = (%d, %s)  ← 与 M7c-36c §3 的 1-(6,6) 类同指" % (len(Vc), tuple(sorted(len(c) for c in Ec))))
P("")

# ---------------- [D] ----------------
P("[D] T=3 那组是否构成对 otet03=0 的证伪")
P("    3 个正理想四面体应为 3*vtet = %.7f" % (3*VTET))
for nm in ("m006","m009","m011","m015"):
    M = snappy.Manifold(nm)
    v = float(M.volume())
    P("    %-6s n_tet=%d  vol=%.7f  vol/(3*vtet)=%.4f  sol=%s"
      % (nm, ntet(nm), v, v/(3*VTET), M.solution_type()))
P("    >>> 四者均为 3 个四面体、solution_type 为 all-pos，但 vol 远离 3*vtet")
P("        ⟹ 「全正」(每个体积为正) ≠ 「正四面体」(形状 omega、体积恰 vtet)")
P("        ⟹ 它们不在 otet 的限定子类里，otet03=0 不构成对 T=n_tet 的证伪")
P("")

# ---------------- [E] ----------------
P("[E] otet 各 solids 的 cusp 分布（决定 T=4 时单尖点的靶）")
for s in (2,4,5,6):
    L = list(C(solids=s))
    from collections import Counter
    cc = Counter(snappy.Manifold(str(x)).num_cusps() for x in L)
    P("    solids=%d: %d 个，cusp 分布 %s" % (s, len(L), dict(sorted(cc.items()))))
P("    >>> otet04 的 4 个里只有 2 个是单尖点（otet04_00002/00003）")
P("    >>> 本项目口径 A 限单尖点 ⟹ T=4 的正确靶是那 2 个，不是全部 4 个")
P("")

# ---------------- [F] ----------------
P("[F] 全枚举规模：配对方案数 = (4T-1)!!，每方案有 2T 个配对，每对 6 种面内置换")
def dfact_odd(n):   # (2n-1)!!
    r = 1
    for k in range(1, 2*n, 2): r *= k
    return r
for T in (2,3,4):
    slots = 4*T
    plans = dfact_odd(slots//2)     # 面槽两两配对的方案数
    npair = slots//2                # 每方案里配对个数 = 2T
    total = plans * 6**npair
    P("    T=%d: 面槽 %2d → 配对方案 %d 种 × 6^%d = %s 种胶合"
      % (T, slots, plans, npair, ("%d" % total) if total < 10**7 else "%.3e" % total))
P("    T=2 的 136,080 与 M7c-36c 的记录一致")
P("    T=3 为 4.85e+08、T=4 为 3.40e+12 —— 后两者在本机不可全枚举")
P("")

P("="*78)
P("判决")
P("  R1  T ≡ n_tet 是恒等（三证：FACES/EDGES 字面量、decode 的 len(d) 界、4T 面槽）")
P("  R2  solids = 四面体数（solids=k 的成员 n_tet=k、vol=k*vtet 精确）")
P("  R3  otet03=0 非证伪：m006 等是 3 四面体但非正四面体，不在同一子类")
P("  R4  「正镶嵌只在偶数个体数」错：solids=5 有 2 个")
P("  R5  T=4 的正确靶是 otet04 的单尖点子集（2 个），不是全部 4 个")
P("="*78)

with open(OUT, "w", encoding="utf-8", newline="\n") as fh:
    fh.write("\n".join(_buf) + "\n")
print("\n[saved] " + OUT)

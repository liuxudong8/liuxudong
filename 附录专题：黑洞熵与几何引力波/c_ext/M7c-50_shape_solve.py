# -*- coding: utf-8 -*-
"""
M7c-50  240 张 H1(|K|)=0 的表到底有没有几何结构：直接解边方程

口径（Neumann-Zagier，全 +1）：
    棱类方程   ∏_{该棱类的棱芽 (t,e)}  Zof(tp(t,e), z_t)  =  1
    三型  Zof(0,z)=z,  Zof(1,z)=1/(1-z),  Zof(2,z)=(z-1)/z ；
    自洽：z·z'·z'' = z·1/(1-z)·(z-1)/z = -1（NZ 约定）
    ω = e^{iπ/3} 代入三型全给 ω ⟹ 价数 k 的棱类给 ω^k，故 k≡0 (mod 3) 是 ω 解的必要条件；
    本族 k 全为偶数（k1+k2=12）⟹ k≡0 (mod 3) ⟺ k≡0 (mod 6) —— 与 M7c-47 的价数条件逐字吻合。

解的求法：
    2 条复方程 f_j(z0,z1)=0；多起点 Newton（复步长差分给 Jacobian），两套网格取并集做稳定性核验。
    只要有一个根满足 Im(z0)>0 且 Im(z1)>0，就称该剖分上有 Im>0 解。
    注意：Im>0 解 = 该剖合给出一个（可能不完备的）双曲结构；完备性（cusp holonomy）本关**不**判。

执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-50_shape_solve.py
"""
import os, sys, time
from itertools import permutations, product
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
import snappy

_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-50_shape_solve.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s); _buf.append(s)

TPOF = [0, 1, 2, 2, 1, 0]      # EDGES 序：(0,1),(0,2),(0,3),(1,2),(1,3),(2,3) 的棱型

# ---------------- 方程 ----------------
def zof(tp, z):
    if tp == 0: return z
    if tp == 1: return 1.0 / (1.0 - z)
    return (z - 1.0) / z

def make_sys(ecs):
    """ecs: [ [(t,e),...], ... ] 两条棱类的棱芽表 -> [(germs,)]"""
    return [ [(t, TPOF[e]) for (t, e) in cl] for cl in ecs ]

def F(sysj, z):
    p = 1.0 + 0.0j
    for (t, tp) in sysj:
        p *= zof(tp, z[t])
    return p - 1.0

def jac(sys, z, h=1e-24):
    J = [[0j, 0j], [0j, 0j]]
    for j in range(2):
        for k in range(2):
            zz = list(z); zz[k] = z[k] + 1j*h
            d = F(sys[j], zz)
            J[j][k] = d / (1j*h)
    return J

def newton(sys, z0, iters=40, tol=1e-13):
    z = [complex(z0[0]), complex(z0[1])]
    for it in range(iters):
        f = [F(sys[0], z), F(sys[1], z)]
        n = abs(f[0]) + abs(f[1])
        if n < tol: return z, n
        J = jac(sys, z)
        det = J[0][0]*J[1][1] - J[0][1]*J[1][0]
        if abs(det) < 1e-300: return None, None
        u = [( J[1][1]*f[0] - J[0][1]*f[1]) / det,
             (-J[1][0]*f[0] + J[0][0]*f[1]) / det]
        step = 1.0
        for _ in range(8):
            zn = [z[0] - step*u[0], z[1] - step*u[1]]
            fn = abs(F(sys[0], zn)) + abs(F(sys[1], zn))
            if fn <= n: break
            step *= 0.5
        z = [z[0] - step*u[0], z[1] - step*u[1]]
    z = [complex(z[0]), complex(z[1])]
    n = abs(F(sys[0], z)) + abs(F(sys[1], z))
    return (z, n) if n < 1e-9 else (None, None)

GRID = [complex(a, b) for a in (-2.0, -1.0, -0.35, 0.4, 0.9, 1.6)
                        for b in (-2.0, -1.0, -0.35, 0.4, 0.9, 1.6)]
GRID2 = [complex(a, b) for a in (-1.6, -0.7, 0.05, 0.7, 1.35)
                         for b in (-1.6, -0.7, 0.05, 0.7, 1.35)]

def solve(sys, grid):
    roots = []
    for a in grid:
        for b in grid:
            z, r = newton(sys, (a, b))
            if z is None: continue
            for w in roots:
                if abs(w[0]-z[0]) + abs(w[1]-z[1]) < 1e-6: break
            else:
                roots.append(z)
    return roots

def vol(z):
    return float(sum(BW(mp.mpc(zz.real, zz.imag)) for zz in z))

def BW(z):
    mp.mp.dps = 25
    return mp.im(mp.li(z, 2)) + mp.arg(1 - z) * mp.log(abs(z))

# ---------------- [A] 自洽 ----------------
P("="*84)
P("M7c-50  解边方程：240 张 H1(|K|)=0 的表有没有 Im>0 解")
P("="*84)
P("")
P("[A] 约定自洽")
w = complex(0.5, 3**0.5/2)
P(f"    ω = {w:.12f}")
P(f"    Zof 三型在 ω 处的值：{zof(0,w):.12f}  {zof(1,w):.12f}  {zof(2,w):.12f}")
P(f"    z·z'·z'' = {zof(0,w)*zof(1,w)*zof(2,w):.12f}   （NZ 约定 = -1）")
P(f"    Bloch-Wigner D(ω) = {float(BW(mp.mpc(0.5, 3**0.5/2))):.10f}   （正理想四面体体积 1.0149416064）")
P("")

# ---------------- [B] 正控：m003 / m004 ----------------
P("[B] 正控：m003 / m004（已知 2 个体积 1.01494 的正理想四面体，形状必为 ω）")
REF = {nm: decode(nm) for nm in ("m003", "m004")}
CONTROL = {}
for nm in ("m003", "m004"):
    fm = REF[nm]
    _, _, ecs = None, None, None
    # 用 build 同样的 UF 口径重算棱类
    euf = UF(6*T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2): continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b: continue
                euf.u(6*t+EIDX[(a, b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
    ecs = [[(j//6, j % 6) for j in cl] for cl in euf.classes()]
    sys = make_sys(ecs)
    t0 = time.time()
    rs = solve(sys, GRID)
    P(f"    {nm}: 价数 {[len(c) for c in ecs]}，根数 {len(rs)}（{time.time()-t0:.1f}s）")
    for z in rs:
        tag = "Im>0" if (z[0].imag > 0 and z[1].imag > 0) else "     "
        P(f"        z=({z[0]:.10f}, {z[1]:.10f})  {tag}  V={vol(z):.10f}")
    CONTROL[nm] = rs
P("")

# ---------------- [C] 枚举 + 同构去重 ----------------
P("[C] 枚举（奇置换口径）+ 同构去重（canon = 1152 个重标号里的最小 key）")
slots = [(t, f) for t in range(T) for f in range(4)]
MATCH = list(matchings(slots))

def canon(fm):
    best = None
    for sg, v0, v1 in GROUP:
        k = key(relabel(fm, sg, {0: v0, 1: v1}))
        if best is None or k < best: best = k
    return best

def orient_ok(fm):
    sig = {}
    for t in range(T):
        for f in range(4):
            for t3 in range(T):
                pass
    # 与 probe5 同一传播
    order = [0]; sig[0] = 1
    while order:
        t = order.pop()
        for f in range(4):
            if (t, f) not in fm: continue
            t2, f2, img = fm[(t, f)]
            q = 1 if parity(tuple(img[a] for a in FACES[f])) > 0 else -1
            want = sig[t] * q * ((-1)**(f + f2))
            if t2 not in sig:
                sig[t2] = want; order.append(t2)
            elif sig[t2] != want:
                return False, None
    return True, sig

buckets = defaultdict(list)
t0 = time.time()
for mi, matching in enumerate(MATCH):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, vc, ecs = build(matching, perms)
        if len(ecs) != T or len(vc) != 1: continue
        val = tuple(sorted(len(c) for c in ecs))
        if val not in [(2, 10), (4, 8), (6, 6)]: continue
        if not all(link_ok(fm, set(cl)) for cl in vc): continue
        ok, sig = orient_ok(fm)
        if not ok: continue
        buckets[val].append((canon(fm), fm, ecs, sig, mi, tuple(perms)))
P(f"    可定向表：{{ {', '.join(f'{k}:{len(v)}' for k,v in sorted(buckets.items()))} }}（{time.time()-t0:.1f}s）")
CLS = {}
for val, lst in buckets.items():
    d = {}
    for rec in lst:
        d.setdefault(rec[0], rec)
    CLS[val] = list(d.values())
P(f"    同构类：{{ {', '.join(f'{k}:{len(v)}' for k,v in sorted(CLS.items()))} }}")
P("")

# ---------------- [D][E] 逐类求解 ----------------
def run(val, title):
    P(title)
    stats = Counter(); rows = []
    for ck, fm, ecs, sig, mi, perms in CLS[val]:
        sys = make_sys(ecs)
        rs = solve(sys, GRID)
        rs2 = solve(sys, GRID2)
        def same(r1, r2):
            s1 = {(round(z[0].real, 4), round(z[0].imag, 4), round(z[1].real, 4), round(z[1].imag, 4)) for z in r1}
            s2 = {(round(z[0].real, 4), round(z[0].imag, 4), round(z[1].real, 4), round(z[1].imag, 4)) for z in r2}
            return s1 == s2
        stable = same(rs, rs2)
        geo = [z for z in rs if z[0].imag > 1e-9 and z[1].imag > 1e-9]
        stats[(len(geo), stable)] += 1
        rows.append((mi, [len(c) for c in ecs], len(rs), len(geo), stable, rs))
        P(f"    mi={mi:3d} 价数={sorted(len(c) for c in ecs)}  根={len(rs)}  Im>0={len(geo)}"
          f"  两网格一致={'是' if stable else '否'}")
        for z in rs:
            tag = "GEOM" if (z[0].imag > 1e-9 and z[1].imag > 1e-9) else "    "
            P(f"         z=({z[0].real:+.8f}{z[0].imag:+.8f}i, {z[1].real:+.8f}{z[1].imag:+.8f}i) {tag} V={vol(z):+.8f}")
    P(f"    小结（类数分桶 Im>0解数/两网格一致）：{dict(stats)}")
    P("")
    return rows

R210 = run((2, 10), "[D] (2, 10)：240 张表（§6 预测：价数 2 禁则 ⟹ Im>0 解数 = 0）")
R48 = run((4, 8), "[E] (4, 8)：96 张表（开口，§6 不覆盖）")
R66 = run((6, 6), "[F] (6, 6)：48 张表（正控，应给 (ω,ω) 且 V=2.0298832128）")

P("[G] 汇总")
P(f"     价数      类数   Im>0 解的类数   总表数")
for val, R in [((2, 10), R210), ((4, 8), R48), ((6, 6), R66)]:
    ncls = len(R)
    ngeo = sum(1 for _, _, _, g, _, _ in R if g > 0)
    P(f"     {str(val):8s}  {ncls:4d}   {ngeo:6d}          {len(buckets[val]):4d}")

os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
print("[写出]", OUT, len(_buf), "行")

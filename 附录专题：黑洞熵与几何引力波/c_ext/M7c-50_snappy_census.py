# -*- coding: utf-8 -*-
"""
M7c-50  240 张 H1(|K|)=0 的表到底有没有几何结构 —— 走 SnapPy 通路一次判死

通路（本关新打通，已标定）：
    自家胶合表 fm  ->  gd_of(fm)  ->  snappy.Manifold()（空）合并 _from_tetrahedra_gluing_data
    ->  triangulation_isosig()（装饰版，无装饰部分即组合不变量）
    ->  snappy.Manifold() 合并 _from_isosig(sig)  ->  volume / tetrahedra_shapes / solution_type / homology
    标定：m003 给 vol=2.02988321282、形状 (ω,ω)、全正定向、H1=Z/5+Z；m004 给 Z。
    注意 Tk 已屏蔽，避免弹窗；"Starting the link editor" 只是字面输出。

两个负结果也一并记账：
  [A] T=2 的两条边方程恒等退化（∏_{12 棱芽} shape = ∏_t (zz'z'')^2 = 1），
      故 Newton 在 m003/m004 上给 0 根是 Jacobian 全奇异所致，不是无解。
  [B] 我提的「价数-分散禁则（必须 6+0）」被正控打死：m003/m004 是 (3,3)+(3,3)。
      真子集可以取 α,β,γ 各一次凑成 π，故 3+3 = 2π 合法。只有价数 2 是真禁则。

执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-50_snappy_census.py
"""
import os, sys, time
from itertools import permutations, product
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy          # 必须先 import：plink 在 import 期就用到 tkinter.Tk 当基类
try:                   # 之后再屏蔽 Tk，避免每次建空三角剖分弹窗
    import tkinter
    tkinter.Tk = lambda *a, **k: (_ for _ in ()).throw(RuntimeError("blocked"))
except Exception:
    pass

_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-50_snappy_census.txt")
TAG = sys.argv[1] if len(sys.argv) > 1 else "all"     # 210 / 48 / 66
PAR = int(sys.argv[2]) if len(sys.argv) > 2 else -1   # 210 太大，按奇偶再切一半
if TAG != "all":
    OUT = OUT.replace(".txt", f"_{TAG}{PAR if PAR >= 0 else ''}.txt")
_fh = open(OUT, "w", encoding="utf-8")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); _fh.write(s + "\n"); _fh.flush()

TPOF = [0, 1, 2, 2, 1, 0]

def edge_classes(fm):
    euf = UF(6*T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2): continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b: continue
                euf.u(6*t+EIDX[(a, b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
    return [[(j//6, j % 6) for j in cl] for cl in euf.classes()]

def splits(ecs):
    return [tuple(sorted([sum(1 for (t, e) in cl if t == 0),
                          sum(1 for (t, e) in cl if t == 1)])) for cl in ecs]

def gluing_face_sign(f, f2, img):
    A = FACES[f]; B = FACES[f2]
    pos = {v: i for i, v in enumerate(B)}
    return parity([pos[img[v]] for v in A])

def orient_ok(fm):
    """σ 传播（与 M7c-48 probe5 逐行相同，已标定）：σ_{t2} = -σ_t·(-1)^(f+f2)·q"""
    adj = defaultdict(list)
    for (t, f), (t2, f2, img) in fm.items():
        w = -((-1) ** (f + f2)) * gluing_face_sign(f, f2, img)
        adj[t].append((t2, w))
    sig = {0: 1}; stack = [0]
    while stack:
        t = stack.pop()
        for t2, w in adj[t]:
            want = sig[t] * w
            if t2 not in sig:
                sig[t2] = want; stack.append(t2)
            elif sig[t2] != want:
                return False
    return len(sig) == T

def gd_of(fm, T=2):
    out = []
    for t in range(T):
        adj = [fm[(t, f)][0] for f in range(4)]
        perms = []
        for f in range(4):
            t2, f2, img = fm[(t, f)]
            p = [None]*4; p[f] = f2
            for a in img: p[a] = img[a]
            perms.append(p)
        out.append((adj, perms))
    return out

def build_manifold(fm):
    N = snappy.Manifold()
    N._from_tetrahedra_gluing_data(gd_of(fm))
    sig_dec = N.triangulation_isosig()          # 装饰版：可回灌
    K = snappy.Manifold()
    K._from_isosig(sig_dec)
    return K.triangulation_isosig(decorated=False), K

P("="*84)
P("M7c-50  240 张 H1(|K|)=0 的表：SnapPy 通路一次判死")
P("="*84)
P("")
P("[A] 恒等式与 Newton 失败诊断")
for z in (complex(0.5, 3**0.5/2), complex(0.23, 1.7)):
    P(f"    z={z:.6f}: (z·z'·z'')^2 = {(z * (1/(1-z)) * ((z-1)/z))**2:.12f}  （恒为 1）")
P("    ⟹ eq2 ≡ 1/eq1，T=2 边方程只有一条独立；M7c-50_probe_shape.py 里 Newton 在 m003/m004 上")
P("      给 0 根正是 Jacobian 恒奇异，不是无解。形状必须靠 cusp 方程才定得住。")
P("")

P("[B] 反例：我提的「价数-分散禁则 6+0」被正控打死")
for nm in ("m003", "m004"):
    fm = decode(nm)
    ecs = edge_classes(fm)
    P(f"    {nm}: 价数={sorted(len(c) for c in ecs)}  分散={splits(ecs)}"
      f"  ⟹ 不是 6+0；本条定理作废（α,β,γ 各取一次即 π，3+3=2π 合法）")
P("    真禁则只有价数 2（M7c-49 §6）。")
P("")

P("[C] 通路标定")
for nm in ("m003", "m004"):
    fm = decode(nm)
    sig, K = build_manifold(fm)
    P(f"    {nm}: 无装饰 isosig={sig}  参考={snappy.Manifold(nm).triangulation_isosig(decorated=False)}")
    P(f"        vol={float(K.volume()):.10f}  sol={K.solution_type()}  H1={K.homology()}  "
      f"shapes={K.tetrahedra_shapes('rect')}")
P("")

P("[D] 分片扫描（volume / solution_type / H1 / 分散型）")
P(f"    分片标记 TAG={TAG} PAR={PAR}（Tk 菜单上限约 225 次建空三角剖分，故必须切片）")
slots = [(t, f) for t in range(T) for f in range(4)]
MATCH = list(matchings(slots))
WANT = {"210": (2, 10), "48": (4, 8), "66": (6, 6)}.get(TAG)
rows = []
t0 = time.time()
n = 0
for mi, matching in enumerate(MATCH):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, vc, ecs0 = build(matching, perms)
        if len(ecs0) != T or len(vc) != 1: continue
        val = tuple(sorted(len(c) for c in ecs0))
        if val not in [(2, 10), (4, 8), (6, 6)]: continue
        if WANT is not None and val != WANT: continue
        if not all(link_ok(fm, set(cl)) for cl in vc): continue
        n += 1
        if PAR >= 0 and (n % 2) != PAR: continue
        ori = orient_ok(fm)
        ecs = edge_classes(fm)
        sp = tuple(sorted(splits(ecs)))
        try:
            sig, K = build_manifold(fm)
            vol = float(K.volume())
            sol = K.solution_type()
            h1 = str(K.homology())
            ncus = K.num_cusps()
        except Exception as e:
            sig, vol, sol, h1, ncus = "ERR", -1.0, f"{type(e).__name__}:{e}", "-", -1
        rows.append(dict(val=val, ori=ori, mi=mi, perms=tuple(perms), sp=sp,
                         sig=sig, vol=vol, sol=sol, h1=h1, ncus=ncus))
        P(f"    #{n:4d} val={val} ori={int(ori)} mi={mi:3d} sp={sp} "
          f"sig={sig} cusp={ncus} vol={vol:.10f} H1={h1} sol={sol}")
P("")
P(f"[E] 耗时 {time.time()-t0:.1f}s，本片处理 {len(rows)} 张（该价数共 {n} 张）")

P("")
P("[F] 本片汇总")
def is_geo(r):
    return r["sol"].startswith("all tetrahedra positively") and r["vol"] > 1e-9
geo = [r for r in rows if is_geo(r)]
P(f"    几何（全正定向且体积>0）：{len(geo)} 张   其中可定向 {len([r for r in geo if r['ori']])} 张")
for s in sorted(set(r["sig"] for r in geo)):
    sub = [r for r in geo if r["sig"] == s]
    P(f"        {s:12s} x{len(sub):3d} ori={sorted(set(int(r['ori']) for r in sub))} "
      f"cusp={sorted(set(r['ncus'] for r in sub))} vol={sub[0]['vol']:.10f} "
      f"H1={sorted(set(r['h1'] for r in sub))}")
P("")
P("    非几何者的原因分布（价数 × 可定向 × 原因）：")
ng = Counter((r["val"], int(r["ori"]), r["sol"][:34]) for r in rows if not is_geo(r))
for k, v in sorted(ng.items()):
    P(f"        {str(k[0]):8s} ori={k[1]}  {k[2]:36s} {v:4d}")
P("")
P("    按价数 × 可定向的几何判定：")
for val in sorted(set(r["val"] for r in rows)):
    for o in (1, 0):
        sub = [r for r in rows if r["val"] == val and int(r["ori"]) == o]
        if not sub: continue
        P(f"        {str(val):8s} ori={o}  {len(sub):3d} 张，几何 {len([r for r in sub if is_geo(r)]):3d} 张，"
          f"体积取值 {dict(Counter(round(r['vol'], 6) for r in sub))}")
_fh.close()
print("[写出]", OUT)

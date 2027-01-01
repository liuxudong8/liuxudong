import snappy, mpmath as mp
mp.mp.dps = 20
vt = mp.mpf("1.0149416064096536")

def get_sig(M):
    for attr in ("isosig", "triangulation_isosig", "_isosig"):
        try:
            a = getattr(M, attr)
            return a() if callable(a) else a
        except Exception:
            pass
    try:
        return M.triangulation().isosig()
    except Exception:
        return "(无)"

groups = {2:["m003","m004"],
          4:["m202","m203","m204","m205","m206","m207"],
          5:["m410","m412"],
          6:["s955","s956","s957","s958","s959","s960","s961"],
          7:["v3551"],
          8:[f"t{n}" for n in range(12833,12846)],
          9:["o9_44249"]}

print("="*128)
print(f"{'T':>2s} {'成员':>9s} {'体积':>15s} {'m':>8s} {'尖点':>3s} {'H1':>24s} {'isosig':>30s}  家族")
print("="*128)
rows = []
for T, names in groups.items():
    for nm in names:
        try:
            M = snappy.Manifold(nm)
            v = float(M.volume())
        except Exception as e:
            print(f"{T:>2d} {nm:>9s}  失败: {type(e).__name__}: {e}")
            continue
        m = mp.mpf(str(v))/vt
        cusps = M.num_cusps(); h1 = M.homology(); sig = get_sig(M)
        try:
            ident = str(M.identify())
            fam = ident.split(",")[-1].strip().rstrip("]").strip()
        except Exception:
            fam = "(err)"
        rows.append((T, nm, v, m, cusps, str(h1), sig, fam))
        print(f"{T:>2d} {nm:>9s} {v:>15.13f} {mp.nstr(m,8):>8s} {cusps:>3d} {str(h1):>24s} {sig:>30s}  {fam}")
print("="*128)
print()
N = len(rows)
print(f"[统计] 成员总数 = {N}")
sig_ = {}; vmap = {}
for r in rows:
    sig_.setdefault(r[6], []).append(r[1]); vmap.setdefault(round(r[2],10), []).append(r[1])
print(f"  不同 isosig = {len(sig_)}  {'无重复' if len(sig_)==N else '有重复:'+str([k for k,v in sig_.items() if len(v)>1])}")
print(f"  不同体积 = {len(vmap)}（应为每个 T 一个值）")
bad = [v for v,l in vmap.items() if len(set(r[0] for r in rows if round(r[2],10)==v))>1]
print(f"  跨 T 混体积: {'无' if not bad else bad}")
print()
print("[按 T]")
for T in sorted(groups):
    sub = [r for r in rows if r[0]==T]
    if not sub: print(f"  T={T}: 空"); continue
    c1 = sum(1 for r in sub if r[4]==1); c2 = sum(1 for r in sub if r[4]==2); co=len(sub)-c1-c2
    tors = sorted(set(r[5] for r in sub))
    print(f"  T={T}: {len(sub):>2d} 个 | 单{c1} 双{c2} 其他{co} | 体积 {sub[0][2]:.10f} | 不同H1 {len(tors)}")
print()
print("[扭部分与最大阶]")
def torsion(h):
    parts = [p.strip() for p in h.split("+")]
    return [p for p in parts if "/" in p]
mx = {}
for T in sorted(groups):
    sub = [r for r in rows if r[0]==T]
    ts = []
    for r in sub: ts.extend(torsion(r[5]))
    def order(s):
        try: return int(s.split("/")[1])
        except: return 1
    o = max((order(t) for t in ts), default=1)
    mx[T] = o
    print(f"  T={T}: 最大阶 {o}   出现 {sorted(set(ts))}")
print()
print("[全部 H1 型]")
h1map = {}
for r in rows: h1map.setdefault(r[5], []).append(r[1])
for h,l in sorted(h1map.items(), key=lambda x:(-len(x[1]), x[0])):
    print(f"  {h:>24s} x{len(l):>2d} {l}")
print()
print("[高阶扭（阶>=6 的）]")
for r in rows:
    for t in torsion(r[5]):
        if "/" in t and int(t.split("/")[1]) >= 6:
            print(f"  T={r[0]} {r[1]:>9s} {r[5]}")

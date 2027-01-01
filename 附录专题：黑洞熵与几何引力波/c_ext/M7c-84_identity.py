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
          6:["s955","s956","s957","s958","s959","s960","s961"]}

print("="*124)
print(f"{'T':>2s} {'成员':>7s} {'体积':>15s} {'m':>8s} {'尖点':>3s} {'H1':>22s} {'isosig':>28s}  识别")
print("="*124)
rows = []
for T, names in groups.items():
    for nm in names:
        M = snappy.Manifold(nm)
        v = float(M.volume()); m = mp.mpf(str(v))/vt
        cusps = M.num_cusps(); h1 = M.homology(); sig = get_sig(M)
        try: ident = str(M.identify())
        except Exception as e: ident = f"(err:{type(e).__name__})"
        rows.append((T, nm, v, m, cusps, str(h1), sig, ident))
        print(f"{T:>2d} {nm:>7s} {v:>15.13f} {mp.nstr(m,8):>8s} {cusps:>3d} {str(h1):>22s} {sig:>28s}  {ident}")
print("="*124)
print()
print("[统计]")
print(f"  成员总数 = {len(rows)}")
sig_ = {}
for T,nm,v,m,c,h,sig,ident in rows:
    sig_.setdefault(sig, []).append(nm)
print(f"  不同 isosig 数 = {len(sig_)}")
for sig, lst in sig_.items():
    if len(lst) > 1:
        print(f"    重复! {sig}: {lst}")
print(f"  无重复" if len(sig_)==len(rows) else "  有重复")
print()
print("[按 T 的尖点分布]")
for T in sorted(groups):
    sub = [r for r in rows if r[0]==T]
    c1 = sum(1 for r in sub if r[4]==1); c2 = sum(1 for r in sub if r[4]==2); co = len(sub)-c1-c2
    print(f"  T={T}: 共 {len(sub)} 个；单尖点 {c1}，双尖点 {c2}，其他 {co}")
print()
print("[按 T 的体积是否唯一]")
for T in sorted(groups):
    sub = [r for r in rows if r[0]==T]
    vs = set(round(r[2],10) for r in sub)
    print(f"  T={T}: 体积值 {len(vs)} 种  {sorted(vs)}")
print()
print("[H1 分组（同型不同流形提示）]")
h1map = {}
for T,nm,v,m,c,h,sig,ident in rows:
    h1map.setdefault(h, []).append(nm)
for h, lst in sorted(h1map.items(), key=lambda x:-len(x[1])):
    print(f"  {h:>22s}  x{len(lst)}  {lst}")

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
          5:["m410","m412"]}

print("="*118)
print(f"{'T':>2s} {'成员':>7s} {'体积':>15s} {'m':>6s} {'尖点':>3s} {'H1':>16s} {'isosig':>16s}  识别")
print("="*118)
rows = []
for T, names in groups.items():
    for nm in names:
        M = snappy.Manifold(nm)
        v = float(M.volume()); m = mp.mpf(str(v))/vt
        cusps = M.num_cusps(); h1 = M.homology(); sig = get_sig(M)
        try: ident = str(M.identify())
        except Exception as e: ident = f"(err:{type(e).__name__})"
        rows.append((T, nm, v, m, cusps, str(h1), sig, ident))
        print(f"{T:>2d} {nm:>7s} {v:>15.13f} {mp.nstr(m,6):>6s} {cusps:>3d} {str(h1):>16s} {sig:>16s}  {ident}")
print("="*118)
print()
print("[判读]")
print(f"  成员数 = {len(rows)}")
sig_ = {}
for T,nm,v,m,c,h,sig,ident in rows:
    sig_.setdefault(sig, []).append((T,nm,ident))
print(f"  不同 isosig 数 = {len(sig_)}")
for sig, lst in sig_.items():
    print(f"    {sig:>16s}: {[x[1] for x in lst]}  ->  {lst[0][2]}")
print()
print("[体积是否重复]")
vmap = {}
for T,nm,v,m,c,h,sig,ident in rows:
    vmap.setdefault(round(v,10), []).append(nm)
for v, lst in sorted(vmap.items()):
    print(f"  V={v:.10f}  成员 {lst}")

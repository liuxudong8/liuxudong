import snappy, mpmath as mp
mp.mp.dps = 20
vt = mp.mpf("1.0149416064096536")

names = ["m003","m004","m202","m203","m204","m205","m206","m207",
         "m410","m412",
         "s955","s956","s957","s958","s959","s960","s961",
         "v3551","o9_44249"] + [f"t{n}" for n in range(12833,12846)]

print("="*95)
print(f"{'成员':>9s} {'ntet':>5s} {'V':>15s} {'m=V/vt':>9s} {'m==ntet?':>9s} {'全正理想?':>9s}")
print("="*95)
bad = []
ok = 0
for nm in names:
    M = snappy.Manifold(nm)
    ntet = M.num_tetrahedra()
    v = float(M.volume())
    m = mp.mpf(str(v))/vt
    eq = abs(float(m) - ntet) < 1e-9
    mark = "是" if eq else "**否**"
    if not eq:
        bad.append((nm, ntet, float(m)))
        ok += 0
    else:
        ok += 1
    print(f"{nm:>9s} {ntet:>5d} {v:>15.13f} {mp.nstr(m,8):>9s} {mark:>9s}")
print("="*95)
print(f"\n[判决] 共 {len(names)} 个；ntet==m 的 {ok} 个；不等 {len(bad)} 个")
for nm, ntet, m in bad:
    print(f"  {nm}: ntet={ntet} 但 V/v_tet={m:.6f}  -> 含非正理想四面体，**不是**全正理想")

import snappy
print("[1] 6 个成员的 cusp 拓扑 与 剖分可定向性")
for nm in ["m202","m203","m204","m205","m206","m207"]:
    M = snappy.Manifold(nm)
    tops = [c.get("topology") for c in M.cusp_info()]
    try:
        orient = M.triangulation().is_orientable()
    except Exception as e:
        orient = f"失败:{type(e).__name__}"
    try:
        h1 = M.homology()
    except Exception:
        h1 = "?"
    print(f"  {nm}: cusps={tops}  tri.is_orientable={orient}  H1={h1}  vol={float(M.volume()):.11f}")

print()
print("[2] 若不可定向，二重可定向覆盖体积应翻倍")
for nm in ["m203","m204","m205"]:
    M = snappy.Manifold(nm)
    v0 = float(M.volume())
    got = False
    for meth in ("orientation_cover","orientable_cover","double_cover"):
        f = getattr(M, meth, None)
        if f is None: continue
        try:
            C = f()
            v1 = float(C.volume())
            print(f"  {nm}.{meth}(): T={C.num_tetrahedra()} cusps={C.num_cusps()} vol={v1:.11f}  比值={v1/v0:.6f}")
            got = True
        except Exception as e:
            print(f"  {nm}.{meth}(): 失败 {type(e).__name__}")
    if not got:
        print(f"  {nm}: 无可用覆盖方法")

print()
print("[3] 交叉核对 Vesnin 表（可定向:不可定向）")
tab = {2:(2,0),3:(0,0),4:(4,2),5:(2,8),6:(7,10),7:(1,1),8:(13,6),9:(1,6),10:(47,197),11:(0,17),12:(47,80),13:(3,8)}
ours = {2:2,3:0,4:6,5:2,6:7,7:1,8:13,9:1}
print("   T | Vesnin(or,non-or) | 两者和 | 我们 | 一致")
for T in sorted(ours):
    o, n = tab[T]
    print(f"  {T:2d} | ({o:3d},{n:3d})        | {o+n:5d}  | {ours[T]:4d} | {'一致' if o+n==ours[T] else '不一致'}")
print(f"  合计（ours T<=9）: or={sum(tab[T][0] for T in ours)}  non-or={sum(tab[T][1] for T in ours)}  总={sum(ours.values())}")

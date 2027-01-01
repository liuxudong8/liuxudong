import snappy
cen = snappy.OrientableCuspedCensus()
print("[1] 用 find 快速定位（不扫全表）")
for nm in ["m204","m205","m203"]:
    try:
        M = cen.find(nm)
        print(f"  {nm}: 在 census 中 ->  T={M.num_tetrahedra()} cusps={M.num_cusps()} "
              f"拓扑={[c.get('topology') for c in M.cusp_info()]} H1={M.homology()}")
    except Exception as e:
        print(f"  {nm}: find 失败 {type(e).__name__}: {e}")

print()
print("[2] 可定向双尖点流形的 H1 秩下界检验（代数硬判据）")
print("     可定向 c 尖点流形：b1 >= c（每个 cusp 的边界环给独立同调类）")
for nm in ["m202","m203","m204","m205","m206","m207"]:
    M = snappy.Manifold(nm)
    h = M.homology()
    c = M.num_cusps()
    # b1 = 自由部分秩
    b1 = h.betti_number() if hasattr(h, "betti_number") else None
    print(f"  {nm}: cusps={c} H1={h} b1={b1}  需 b1>={c} -> {'满足' if (b1 is not None and b1>=c) else '违反'}")

print()
print("[3] 定向判定的三条独立证据汇总")
rows = []
for nm in ["m203","m204","m205"]:
    M = snappy.Manifold(nm)
    tops = [c.get("topology") for c in M.cusp_info()]
    v0 = float(M.volume())
    try:
        v1 = float(M.orientation_cover().volume())
        ratio = v1/v0
    except Exception:
        ratio = None
    h = M.homology()
    rows.append((nm, tops, ratio, h, h.betti_number() if hasattr(h,"betti_number") else None, M.num_cusps()))
for r in rows:
    print(f"  {r[0]}: cusp={r[1]}  覆盖比={r[2]}  H1={r[3]} b1={r[4]} cusps={r[5]}")

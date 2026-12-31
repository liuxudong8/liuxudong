import snappy
C = snappy.TetrahedralOrientableCuspedCensus
print("="*72)
print("M7c-60  SnapPy 正理想四面体镶嵌 census 探针（otet）")
print("="*72)
for s in [1,2,3,4]:
    L = list(C(solids=s))
    print("solids=%d  count=%d" % (s, len(L)))
    for x in L:
        print("    %-24s vol=%.10f" % (str(x), x.volume()))
print("---- identify ----")
for nm in ["m003","m004","m206","m207"]:
    try:
        print("  %-6s -> %s" % (nm, C.identify(snappy.Manifold(nm))))
    except Exception as e:
        print("  %-6s ERR %s" % (nm, repr(e)[:100]))
print("---- 对表 ----")
print("  本项目 T=2 全正 48 个 = 24 cPcbbbdxm(m003) + 24 cPcbbbiht(m004), vol=2.0298832128")
print("  otet02 全体 = 2 个  => 多重性 24 = M7c-52 的 m1")
print("  solids=1 与 solids=3 均为 0  => 正镶嵌只存在于偶数个体数")
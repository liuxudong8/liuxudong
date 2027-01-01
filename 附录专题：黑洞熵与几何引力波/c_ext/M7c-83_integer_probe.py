import snappy, mpmath as mp
mp.mp.dps = 30
vt = mp.mpf("1.0149416064096536")
TOL = mp.mpf("1e-6")
hits, near = {}, []
cnt = 0
for M in snappy.OrientableCuspedCensus():
    try:
        v = float(M.volume())
    except Exception:
        continue
    if v <= 0: continue
    cnt += 1
    m = mp.mpf(str(v))/vt
    n = int(mp.nint(m))
    d = abs(m-n)
    if d < TOL:
        hits.setdefault(n, []).append((M.name(), v, m, M.num_tetrahedra()))
    elif d < mp.mpf("0.02"):
        near.append((d, n, M.name(), v, m, M.num_tetrahedra()))
print("="*80)
print(f"扫描 {cnt} 个正体积成员，容差 {mp.nstr(TOL,3)}")
print("="*80)
print()
print("[A] 整数 m 的全部命中")
if not hits:
    print("  （无）")
for n in sorted(hits):
    for nm, v, m, T in hits[n]:
        print(f"  m = {n:>3d}   成员 {nm:>8s}   V = {v:.13f}   T = {T}   偏差 {mp.nstr(abs(m-n),4)}")
print()
print(f"[B] 落在整数 0.02 以内但超出容差的（按偏差排序，前 15）")
near.sort()
for d, n, nm, v, m, T in near[:15]:
    print(f"  m={mp.nstr(m,10):>14s}  → {n:>3d}   偏差 {mp.nstr(d,4):>10s}   成员 {nm:>8s}  T={T}")
print(f"  共 {len(near)} 个")
print()
print("[C] 判决")
ks = sorted(hits)
print(f"  整数点集合 = {{{', '.join(str(k) for k in ks)}}}")
print(f"  整数点个数 = {len(ks)}")

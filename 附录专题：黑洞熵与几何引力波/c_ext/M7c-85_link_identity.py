import snappy, time
t0 = time.time()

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
        return None

targets = ["m202","t12836","t12840","t12842","t12844","t12845"]
sigs = {}
for nm in targets:
    sigs[nm] = get_sig(snappy.Manifold(nm))
print("[目标] 6 个 Z+Z 双尖点（m203 已知=6^2_2，不重查）")
for nm, s in sigs.items():
    print(f"  {nm:>9s} isosig={s}")

print()
print("[建 HT 链环外空间表]")
ht = {}
tot = 0
for n in range(1, 15):
    gen = None
    for call in (lambda: snappy.HTLinkExteriors(crossings=n), lambda: snappy.HTLinkExteriors(n)):
        try:
            gen = call(); break
        except Exception:
            continue
    if gen is None:
        print(f"  crossings={n:>2d}: 接口不可用，跳过"); continue
    cnt = 0
    for M in gen:
        cnt += 1
        s = get_sig(M)
        if s: ht[s] = (n, M.name())
    tot += cnt
    print(f"  crossings={n:>2d}: {cnt:>6d} 个  (累计 {tot}, {time.time()-t0:.0f}s)")

print()
print(f"[HT 表规模] {len(ht)} 个 isosig，总 {tot} 个链环，耗时 {time.time()-t0:.0f}s")
print()
print("[比对]")
hit = 0
for nm, s in sigs.items():
    if s and s in ht:
        n, name = ht[s]
        print(f"  {nm:>9s}  =>  {name}  (crossings={n})  命中")
        hit += 1
    else:
        print(f"  {nm:>9s}  =>  未命中")
print()
print(f"[判决] 6 个里命中 {hit} 个")

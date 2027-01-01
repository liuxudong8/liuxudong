import snappy, itertools
# 文献 otet04 四行的全部 isosig（第 1 个是代表剖分，第 2 个是另一 tessellation）
rows = [
 ("otet04_0000", "eLMkbbdddemdxi", "jLLzzQQccdffihhiiqffofafoaa"),
 ("otet04_0001", "eLMkbcddddedde", "gLLPQccdefffqffaaof"),
 ("otet04_0002", "eLMkbcdddhxqdu", "eLMkbcdddhxqdu"),
 ("otet04_0003", "eLMkbcdddhxqlm", "eLMkbcdddhxqlm"),
]
targets = {}
for nm in ["m202","m203","m204","m205","m206","m207"]:
    targets[nm] = snappy.Manifold(nm)

print("[A] 目标 6 个的 cusp 拓扑与 edge_valences")
for nm, M in targets.items():
    ci = M.cusp_info()
    tops = [c.get("topology") for c in ci] if isinstance(ci, list) else ci
    print(f"  {nm}: T={M.num_tetrahedra()} cusps={M.num_cusps()} ev={M.edge_valences()} cusp_topology={tops}")
    print(f"       shape_is_omega={[abs(s['rect']-(0.5+0.8660254037844386j))<1e-12 for s in M.tetrahedra_shapes()]}")

print()
print("[B] 文献 otet04 的 isosig 构造后与 6 个目标做 is_isometric_to（纪律 240）")
found = {}
for name, s1, s2 in rows:
    for sig in (s1, s2):
        try:
            M = snappy.Manifold(sig)
        except Exception as e:
            print(f"  {name} {sig}: 构造失败 {type(e).__name__}: {e}")
            continue
        try:
            h1 = M.homology(); vol = M.volume()
        except Exception as e:
            print(f"  {name} {sig}: 属性失败 {type(e).__name__}"); continue
        print(f"  {name}  sig={sig}  T={M.num_tetrahedra()} cusps={M.num_cusps()} vol={float(vol):.11f} H1={h1} ev={M.edge_valences()}")
        for tn, TM in targets.items():
            try:
                if M.is_isometric_to(TM):
                    print(f"      *** 同构于 {tn} ***")
                    found.setdefault(tn, []).append((name, sig))
            except Exception:
                pass

print()
print("[C] 结论：谁在文献里、谁不在")
for nm in ["m202","m203","m204","m205","m206","m207"]:
    hit = found.get(nm)
    print(f"  {nm}: {'在文献 ' + str(hit) if hit else '*** 不在文献（同构比对也找不到） ***'}")

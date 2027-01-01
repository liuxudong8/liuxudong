# -*- coding: utf-8 -*-
"""M7c-73b　看 Isometry 与 symmetry_group 的真实接口。"""

import snappy

M = snappy.Manifold("m009")
print("ntet=%d aut=%d" % (M.num_tetrahedra(), M.symmetry_group().order()))
print("")

isos = M.isomorphisms_to(M)
iso = isos[1]
print("== Isometry 的公开成员 ==")
print([a for a in dir(iso) if not a.startswith("_")])
print("")

for a in ("tetrahedra_images", "face_images", "edge_images", "vertex_images",
          "label", "is_identity"):
    if hasattr(iso, a):
        v = getattr(iso, a)
        print("  %-18s -> %s (%s)" % (a, (v() if callable(v) else v), type(v).__name__))
print("")

print("== symmetry_group 的公开成员 ==")
G = M.symmetry_group()
print(type(G))
print([a for a in dir(G) if not a.startswith("_")])
print("")

for a in ("isometries", "generators", "order", "is_abelian"):
    if hasattr(G, a):
        v = getattr(G, a)
        try:
            r = v() if callable(v) else v
            print("  %-12s -> %s" % (a, r if not isinstance(r, list) else ("list len=%d" % len(r))))
        except Exception as e:
            print("  %-12s -> ERROR %s" % (a, e))
print("")

print("== 若 isometries 可取，逐元素看置换 ==")
if hasattr(G, "isometries"):
    try:
        for k, g in enumerate(G.isometries()):
            print("  [%d] %s" % (k, [a for a in dir(g) if not a.startswith("_")]))
            for a in ("tetrahedra_images", "face_images", "edge_images"):
                if hasattr(g, a):
                    v = getattr(g, a)
                    print("       %s = %s" % (a, v() if callable(v) else v))
    except Exception as e:
        print("  ERROR:", e)

# -*- coding: utf-8 -*-
"""M7c-73c　cusp_maps 的形态 + 私有置换属性是否存在。"""

import snappy

for nm in ("m003", "m009"):
    M = snappy.Manifold(nm)
    G = M.symmetry_group()
    print("== %s  aut=%d  H1=%s ==" % (nm, G.order(), M.homology()))
    for k, iso in enumerate(G.isometries()):
        print("  [%d] cusp_images=%s" % (k, iso.cusp_images()))
        cm = iso.cusp_maps()
        print("      cusp_maps=%r  type=%s" % (cm, type(cm).__name__))
        if isinstance(cm, (list, tuple)) and cm:
            m0 = cm[0]
            print("      m0=%r type=%s" % (m0, type(m0).__name__))
            for a in ("matrix", "det", "is_identity", "order", "is_elliptic",
                      "is_parabolic", "is_hyperbolic", "is_orientation_preserving"):
                if hasattr(m0, a):
                    v = getattr(m0, a)
                    try:
                        print("        %-26s -> %s" % (a, v() if callable(v) else v))
                    except Exception as e:
                        print("        %-26s -> ERR %s" % (a, e))
        for attr in ("tetrahedra_images", "face_images", "edge_images",
                     "vertex_images", "_tetrahedra_images", "_element"):
            try:
                print("      %-20s = %r" % (attr, getattr(iso, attr)))
            except Exception as e:
                print("      %-20s MISSING (%s)" % (attr, type(e).__name__))
    print("")

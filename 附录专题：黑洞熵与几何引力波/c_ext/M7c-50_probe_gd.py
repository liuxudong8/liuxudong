# -*- coding: utf-8 -*-
"""
M7c-50 探针二：gluing_data 格式核对 + isosig 通路

目标：把自家 fm 送回 SnapPy，拿到 isosig，再由 _from_isosig 造出可算的 Manifold。
自检：m003/m004 的 gd 往返必须逐位相等，isosig 必须等于已知串。
"""
import os, sys, traceback
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])


def gd_of(fm, T=2):
    out = []
    for t in range(T):
        adj = [fm[(t, f)][0] for f in range(4)]
        perms = []
        for f in range(4):
            t2, f2, img = fm[(t, f)]
            p = [None]*4
            p[f] = f2
            for a in img: p[a] = img[a]
            perms.append(p)
        out.append((adj, perms))
    return out


def sig_of(fm):
    gd = gd_of(fm)
    N = snappy.Manifold('')
    N._from_tetrahedra_gluing_data(gd)
    return N.triangulation_isosig()


print("=" * 84)
print("M7c-50 探针二  gluing_data 逐位往返 + isosig 通路")
print("=" * 84)
for nm in ("m003", "m004"):
    M = snappy.Manifold(nm)
    gd0 = M._get_tetrahedra_gluing_data()
    gd0 = [(list(a), [list(p) for p in ps]) for a, ps in gd0]
    fm = decode(nm)
    gd1 = gd_of(fm)
    ok = (gd0 == gd1)
    print(f"  {nm}: gd 往返逐位相等 = {ok}")
    if not ok:
        print("    原:", gd0)
        print("    复:", gd1)
    try:
        s = sig_of(fm)
        print(f"      自家 gd -> isosig = {s}   已知 = {M.triangulation_isosig()}   "
              f"{'OK' if s == M.triangulation_isosig() else '**MISMATCH**'}")
        K = snappy.Manifold('')
        K._from_isosig(s)
        print(f"      => vol = {K.volume():.10f}  shapes = {K.tetrahedra_shapes('rect')}  "
              f"sol = {K.solution_type()}  H1 = {K.homology()}")
    except Exception as e:
        print("      FAIL:", type(e).__name__, e)
        traceback.print_exc()

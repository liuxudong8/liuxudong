# -*- coding: utf-8 -*-
"""M6d-23b  高精度核验：<k(k+1)> = (4/3) j(j+1) 是否恒等；sigma^2/j -> 1/3"""
import numpy as np, importlib.util, os, sys
HERE = r"H:\lean\work\bh_entropy_benchmark"
if HERE not in sys.path: sys.path.insert(0, HERE)
def load(n, f):
    s = importlib.util.spec_from_file_location(n, os.path.join(HERE, f))
    m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
ci = load("ci", "coherent_intertwiner.py"); geom = load("geom", "simplex_geometry.py")
cv = load("cv", "coherent_vertex.py")
pts = geom.regular_4simplex(1.0)

print(f"{'j':>5} {'<k(k+1)>':>18} {'(4/3)j(j+1)':>18} {'相对残差':>12} {'sigma^2':>11} {'sigma^2/j':>10} {'<k+1/2>':>10} {'F3':>10}")
for j in [float(x) for x in (sys.argv[1:] or ['1','2','3','4'])]:
    nrm = cv.node_face_normals(pts, 4)
    others = [b for b in range(5) if b != 4]
    c = ci.analytic_coefficients([j]*4, [ci.vec_to_angles(nrm[b]) for b in others])
    ks = np.array(sorted(k for k in c if abs(c[k]) > 1e-15)); p = np.array([abs(c[k])**2 for k in ks]); p = p/p.sum()
    m1=(p*ks).sum(); m2=(p*ks*ks).sum(); s2=m2-m1*m1
    kk = m2+m1
    tgt = (4/3)*j*(j+1)
    F3 = np.sqrt(tgt+0.25)
    print(f"{j:5.1f} {kk:18.12f} {tgt:18.12f} {(kk-tgt)/tgt:12.3e} {s2:11.6f} {s2/j:10.6f} {m1+0.5:10.6f} {F3:10.6f}")
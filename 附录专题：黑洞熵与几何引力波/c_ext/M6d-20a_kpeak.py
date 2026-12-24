# -*- coding: utf-8 -*-
"""15j 层：先定"相干权重把 k 压在哪儿"，再测该配置上 15j_N 自己的幂"""
import os, numpy as np, importlib.util
HERE=r"H:\lean\work\bh_entropy_benchmark"
def load(n,f):
    s=importlib.util.spec_from_file_location(n,os.path.join(HERE,f))
    m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
cv=load("cv","coherent_vertex.py"); ci=cv.ci; geom=cv.geom; eng=load("eng","wigxjpf_engine.py"); fj=cv.fj

pts=geom.regular_4simplex(1.0)
def nl(a):
    nrm=cv.node_face_normals(pts,a); return [ci.vec_to_angles(nrm[b]) for b in range(5) if b!=a]

print("=== 相干权重 |c(k)|^2/N 在 k 上的分布（找峰位置 k*/j）===")
for j in [2.0,4.0,6.0]:
    c=ci.analytic_coefficients([j]*4,nl(0))
    ks=np.array(sorted(c)); w=np.abs(np.array([c[k] for k in ks]))**2
    w=w/w.sum()
    kst=ks[np.argmax(w)]
    top=np.argsort(-w)[:4]
    print(f"j={j:.0f}: 峰 k*={kst:.1f} (k*/j={kst/j:.3f})；前4: "+
          ", ".join(f"k={ks[i]:.0f}(k/j={ks[i]/j:.2f}, {w[i]*100:.1f}%)" for i in top))
    print("     分布:", " ".join(f"{x:.3f}" for x in w[::max(1,len(w)//12)]))
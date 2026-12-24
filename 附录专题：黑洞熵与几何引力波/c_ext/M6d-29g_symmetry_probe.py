# -*- coding: utf-8 -*-
"""M6d-29g  两个便宜的结构事实
(a) 五个节点的相干系数是否严格相同（规则 4-单形的顶点等价）-> 能否白拿 5x
(b) eng.n15 在本机是不是真的走了 C 后端（为何 1e-3 s/组合）
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dense_lambda_run as dlr

ci, geom, fj, eng = dlr.ci, dlr.geom, dlr.fj, dlr.eng
cv = dlr.__dict__["cv"]

print("(b) wigxjpf 后端探测")
print("   模块文件:", getattr(eng, "__file__", "?"))
for a in ("HAVE_WIGXJPF", "USE_C", "_BACKEND", "backend", "WIGXJPF"):
    if hasattr(eng, a):
        print(f"   {a} = {getattr(eng, a)}")

face_j = 3
pts = geom.regular_4simplex(1.0)
print(f"\n(a) 五节点系数对比  j={face_j}")
cd = {}
for a in range(5):
    t0 = time.perf_counter()
    normals = cv.node_face_normals(pts, a)
    others = [b for b in range(5) if b != a]
    n_list = [ci.vec_to_angles(normals[b]) for b in others]
    cd[a] = ci.analytic_coefficients([face_j]*4, n_list)
    print(f"   节点{a}: 系数{len(cd[a])}个  {time.perf_counter()-t0:.2f}s")

base = cd[0]
for a in range(1, 5):
    ks = set(base) | set(cd[a])
    worst = max(abs(cd[a].get(k,0.0) - base.get(k,0.0)) / max(abs(base.get(k,0.0)), 1e-30)
                for k in ks)
    print(f"   节点{a} vs 节点0：最大相对差 {worst:.2e}")

print("\n(b2) n15 单次耗时（j=8, 中间标签）")
es = {e: float(8) for e in fj.EDGES}
nk = {n: 8 for n in range(1, 6)}
t0 = time.perf_counter()
for _ in range(20):
    v = eng.n15(es, nk)
dt = (time.perf_counter()-t0)/20
print(f"   n15 = {v:.6e}   单次 {dt*1e6:.1f} us")
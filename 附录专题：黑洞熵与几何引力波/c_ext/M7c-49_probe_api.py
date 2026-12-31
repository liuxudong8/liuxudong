# -*- coding: utf-8 -*-
"""M7c-49 probe  SnapPy 公开 API 能否回灌我们的胶合表（替代 SIGSEGV 的私有接口）"""
import sys, inspect
import snappy

print("snappy", snappy.__version__)
T = snappy.Triangulation()
for nm in ("add_tetrahedron", "glue"):
    print(nm, inspect.signature(getattr(T, nm)) if hasattr(T, nm) else "缺")
print("glue 文档:", (T.glue.__doc__ or "")[:600])
print()

# m004 自己的数据 → 用公开 API 回灌 → 看体积/同调是否复现
d = snappy.Triangulation("m004")._get_tetrahedra_gluing_data()
print("m004 gluing_data:", d)
M = snappy.Triangulation()
for _ in range(len(d)):
    M.add_tetrahedron()
for t in range(len(d)):
    adj, perm = d[t]
    for f in range(4):
        t2, f2 = adj[f], perm[f][f]
        if (t, f) < (t2, f2):
            p = list(perm[f])
            M.glue(t, f, t2, f2, p)
print("回灌后：tets =", M.num_tetrahedra())
try:
    M.simplify()
    print("  体积 =", M.volume(), " 同调 =", M.homology(), " isosig =", M.triangulation_isosig())
except Exception as e:
    print("  失败:", type(e).__name__, e)

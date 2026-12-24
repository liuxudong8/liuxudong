# -*- coding: utf-8 -*-
"""15j_N 层自身的 j 幂：只取几个代表组合（k 全等于 j、全等于 0、交替），成本极低"""
import os, numpy as np, importlib.util
HERE = r"H:\lean\work\bh_entropy_benchmark"
def load(n,f):
    s=importlib.util.spec_from_file_location(n,os.path.join(HERE,f))
    m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
cv=load("cv","coherent_vertex.py"); eng=load("eng","wigxjpf_engine.py"); fj=cv.fj

d=np.load(os.path.join(HERE,"output","dense_lambda_run.npz"))
A={int(j):complex(r,i) for j,r,i in zip(d["js"],d["re"],d["im"])}
E=lambda j:{e:float(j) for e in fj.EDGES}
print(f"{'j':>3} {'15j(all k=j)':>14} {'ratio':>9} {'|A|j^6':>12} {'A/15j':>12}")
prev=None
out=[]
for j in range(1,21):
    v=eng.n15(E(j), {a:float(j) for a in range(1,6)})
    r = '' if prev is None else f"{v/prev:9.5f}"
    ratio_A = abs(A[j])/abs(v) if v else float('nan')
    out.append((j,abs(v),ratio_A))
    print(f"{j:3d} {abs(v):14.6e} {r} {abs(A[j])*j**6:12.5e} {ratio_A:12.6e}")
    prev=v
print("\nlog 斜率（15j 层 / c 层=A/15j）:")
for i in range(1,len(out)):
    j0,b0,r0=out[i-1]; j1,b1,r1=out[i]
    L=np.log(j1/j0)
    print(f"  {j0:2d}->{j1:2d}  15j:{np.log(b1/b0)/L:+7.4f}   c层:{np.log(r1/r0)/L:+7.4f}")
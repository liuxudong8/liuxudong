# -*- coding: utf-8 -*-
"""M6d-25b  15j 在相干构型 k*=round(1.1547j) 上的序列是否光滑"""
import numpy as np, time, sys
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark")
import wigxjpf_engine as we
ks=np.sqrt(4.0/3.0)
print(" j   k   k/j    |15j(j,k*)|      max|15j|(over k)   比值      j_slope")
prev=None
rec=[]
for j in list(range(20,61,2)):
    e={ed: float(j) for ed in we.EDGES}
    k=int(round(ks*j+0.5*(ks-1)))   # k+1/2 = 2/sqrt3 (j+1/2)
    nk={a: float(k) for a in (1,2,3,4,5)}
    v=we.fast_15j_raw(e,nk)
    # 也扫 k 邻域看抖动
    loc=[]
    for kk in (k-1,k,k+1):
        if 0<=kk<=2*j:
            loc.append(abs(we.fast_15j_raw(e,{a:float(kk) for a in (1,2,3,4,5)})))
    sp = (max(loc)/min(loc)) if min(loc)>0 else np.inf
    rec.append((j,k,abs(v),sp))
    print(f"{j:3d} {k:4d} {k/j:.4f}  {abs(v):.6e}   {max(loc):.4e}  {abs(v)/max(loc):7.4f}   k邻域抖动={sp:6.2f}x")
rec=np.array(rec)
print("\n[局部对数斜率 d ln|15j| / d ln j]  (相邻两点)")
for i in range(len(rec)-1):
    s=(np.log(rec[i+1,2])-np.log(rec[i,2]))/(np.log(rec[i+1,0])-np.log(rec[i,0]))
    print(f"   j={rec[i,0]:3.0f}->{rec[i+1,0]:3.0f}: {s:+7.3f}")
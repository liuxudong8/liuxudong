# -*- coding: utf-8 -*-
"""M6d-27b  鞍点在哪：sum_k c(k)15j 的被积函数峰位 k_eff(j)"""
import numpy as np, sys
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark")
import wigxjpf_engine as we
ks=2.0/np.sqrt(3.0)
print(f"{'j':>4s} {'k*':>7s} {'k_eff':>7s} {'k_eff-k*':>9s} {'(k_eff-k*)/sqrt(j/3)':>21s} {'能量比':>8s}")
for j in (20,30,40,60,80):
    th2=j/3.0; kst=ks*(j+0.5)-0.5; sg=np.sqrt(th2)
    lo=max(0,int(np.floor(kst-6*sg))); hi=min(2*j,int(np.ceil(kst+6*sg)))
    e={ed: float(j) for ed in we.EDGES}
    prof=[]
    for k in range(lo,hi+1):
        cw=np.exp(-((k-kst)**2)/(2*th2))
        v=we.fast_15j_raw(e,{a:float(k) for a in (1,2,3,4,5)})
        prof.append((k, cw*(v if np.isfinite(v) else 0.0)))
    P=np.array(prof); ab=np.abs(P[:,1]); keff=P[np.argmax(ab),0]
    tot=P[:,1].sum()
    print(f"{j:4.0f} {kst:7.1f} {keff:7.0f} {keff-kst:+9.1f} {(keff-kst)/sg:+21.2f} {ab.max()/abs(tot):8.3f}")
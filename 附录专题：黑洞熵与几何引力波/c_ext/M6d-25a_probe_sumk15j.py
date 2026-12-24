# -*- coding: utf-8 -*-
"""M6d-25a  探针：sum_k 15j 的 k 分布是否单峰、驻点是否在 2j/sqrt3"""
import numpy as np, time, sys
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark")
import wigxjpf_engine as we
for j in (12,20,30):
    e={ed: float(j) for ed in we.EDGES}
    t0=time.time(); vals=[]
    for k in range(0, 2*j+1):
        nk={a: float(k) for a in (1,2,3,4,5)}
        try: v=we.fast_15j_raw(e,nk)
        except Exception: v=np.nan
        vals.append(v if np.isfinite(v) else 0.0)
    dt=time.time()-t0
    v=np.array(vals); ab=np.abs(v)
    S=v.sum(); Sabs=ab.sum()
    kmax=int(np.argmax(ab)); 
    # 主导度
    print(f"j={j:3d}  k=0..{2*j} 耗时{dt:6.2f}s ({dt/len(v)*1000:.0f} ms/项)")
    print(f"   sum_k 15j = {S:+.6e}   sum|15j| = {Sabs:.6e}   相消比 = {abs(S)/Sabs:.4f}")
    print(f"   最大|15j| 在 k={kmax} (k/j={kmax/j:.4f}, 2/sqrt3={2/np.sqrt(3):.4f})  峰/总={ab[kmax]/Sabs:.4f}")
    # 打印 k/j 在 0.9..1.4 的形状
    sel=[(k, v[k]) for k in range(0,2*j+1) if 0.85*j<=k<=1.45*j]
    print("   k/j : |15j|/max  (在 0.85~1.45 段, 每隔 3 个取一个)")
    mx=ab[kmax] if ab[kmax]>0 else 1
    print("   "+"  ".join(f"{k/j:.2f}:{ab[k]/mx:5.3f}" for k,_ in sel[::3]))
    print()
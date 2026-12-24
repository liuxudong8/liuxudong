# -*- coding: utf-8 -*-
"""M6d-26  sum_k c(k) 15j : 用大 j 相干缠绕子权重（高斯，M6d-23 实测均值/宽度）
A_theta(j) = sum_k c_theta(k) 15j_raw(j; k,k,k,k,k),
  c_theta(k)=exp[-(k-k*)^2/(2 theta^2)],  k* = 2/sqrt3 (j+1/2) - 1/2
  theta^2 两档:  sigma^2 = 0.327 j + 0.176   (单节点宽度)
                sigma^2/5                    (5 节点同权 => 有效宽度缩 sqrt5)
输出：|A|, arg A  -> 先诊断：是否单支、相位是否 j 线性
"""
import numpy as np, time, sys
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark")
import wigxjpf_engine as we
ks=2.0/np.sqrt(3.0)

def Aof(j, theta2, verbose=False):
    kstar=ks*(j+0.5)-0.5
    sg=np.sqrt(theta2)
    lo=max(0,int(np.floor(kstar-6*sg))); hi=min(2*j,int(np.ceil(kstar+6*sg)))
    e={ed: float(j) for ed in we.EDGES}
    tot=0j; prof=[]
    for k in range(lo,hi+1):
        c=np.exp(-((k-kstar)**2)/(2*theta2))
        v=we.fast_15j_raw(e,{a:float(k) for a in (1,2,3,4,5)})
        if not np.isfinite(v): v=0.0
        tot+=c*v; prof.append((k,c*v))
    if verbose:
        return tot, prof
    return tot

print("  j  |  |A|(sig)      arg(sig)   |  |A|(sig/s5)   arg(sig/s5)   t(s)")
rec=[]
for j in range(20,81,4):
    t0=time.time()
    t1=0.327*j+0.176
    a1=Aof(j,t1); a2=Aof(j,t1/5.0)
    dt=time.time()-t0
    rec.append((j,abs(a1),np.angle(a1),abs(a2),np.angle(a2)))
    print(f"{j:3d} | {abs(a1):.6e}  {np.angle(a1):+8.5f} | {abs(a2):.6e}  {np.angle(a2):+8.5f}  {dt:5.2f}")
np.save(r"H:\lean\work\bh_entropy_benchmark\output\sumk_c15j.npy", np.array(rec))
R=np.array(rec)
print("\n[诊断：|A| 是否单支 —— 相邻点 |A| 的比值]")
for i in range(len(R)-1):
    print(f"   j={R[i,0]:3.0f}->{R[i+1,0]:3.0f}: |A| 比 {R[i+1,1]/R[i,1]:7.4f}   arg 差 {R[i+1,2]-R[i,2]:+8.5f}")
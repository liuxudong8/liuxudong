# -*- coding: utf-8 -*-
"""M6d-27  稳相（受约束高斯涨落）推导相干缠绕子的均值与宽度
A. 解析：sigma_k^2 = j/3 ; 对照 M6d-23 的 j=1..5 实测
B. 用 theta^2=j/3 重跑 M6d-26 的 sum_k c(k)15j，看 Delta 是否变化
"""
import numpy as np, sys, time
sys.path.insert(0,r"H:\lean\work\bh_entropy_benchmark")
print("="*78); print("A. 宽度验证  sigma_k^2 = j/3 + const")
jm=np.array([1,2,3,4,5],float)
sm=np.array([0.4969,0.8411,1.1571,1.4800,1.8077])
pred=jm/3.0
c=np.mean(sm-pred)
print(f"  固定斜率 1/3 的最小二乘截距 c = {c:.4f}")
print(f"  {'j':>3s} {'实测':>9s} {'j/3+c':>9s} {'残差':>9s}")
for j,s in zip(jm,sm): print(f"  {j:3.0f} {s:9.4f} {j/3+c:9.4f} {s-(j/3+c):+9.4f}")
print(f"  最大残差 {np.abs(sm-(pred+c)).max():.4f}  (拟合斜率 0.327 与 1/3 差 {100*(1-0.327*3):.1f}%，落在残差内)")
print("\n  平均量：M6d-23 已给算符恒等式 <k(k+1)>=(4/3)j(j+1)（精确），")
print("          => k*+1/2 = sqrt((4/3)j(j+1)+1/4) = (2/sqrt3)(j+1/2) + O(1/j)")

print("\n"+"="*78); print("B. 用 theta^2 = j/3（推导值）重跑 sum_k c(k) 15j")
import wigxjpf_engine as we
ks=2.0/np.sqrt(3.0)
def Aof(j,th2):
    kst=ks*(j+0.5)-0.5; sg=np.sqrt(th2)
    lo=max(0,int(np.floor(kst-6*sg))); hi=min(2*j,int(np.ceil(kst+6*sg)))
    e={ed: float(j) for ed in we.EDGES}; tot=0.0
    for k in range(lo,hi+1):
        cw=np.exp(-((k-kst)**2)/(2*th2))
        v=we.fast_15j_raw(e,{a:float(k) for a in (1,2,3,4,5)})
        tot+=cw*(v if np.isfinite(v) else 0.0)
    return tot
Js=list(range(20,81,4)); 
r1=np.array([abs(Aof(j,j/3.0)) for j in Js])
r2=np.array([abs(Aof(j,j/3.0+0.157)) for j in Js])
Rold=np.load(r"H:\lean\work\bh_entropy_benchmark\output\sumk_c15j.npy")
print(f"  {'j':>3s} {'|A|(th=j/3)':>13s} {'|A|(th=sig)':>13s} {'比':>8s}")
for j,a,b in zip(Js,r1,Rold[:,1]): print(f"  {j:3.0f} {a:13.5e} {b:13.5e} {a/b:8.4f}")
def fitd(jj,y,terms):
    L=np.log(y); X=[np.ones_like(jj),np.log(jj)]+[1.0/jj**k for k in range(1,terms+1)]
    B=np.vstack(X).T; sol,*_=np.linalg.lstsq(B,L,rcond=None); return sol,np.abs(L-B@sol).max()
print("\n  Delta 对比（同一拟合式）")
for name,y in (("theta^2=j/3",r1),("theta^2=j/3+0.157",r2),("theta^2=0.327j+0.176",Rold[:,1])):
    jj=np.array(Js,float)
    for t in (1,2):
        sol,mr=fitd(jj,y,t); print(f"   {name:22s} +1/j^{t}: beta={sol[1]:+8.4f} Delta={-sol[2]:+9.4f}  max|r|={mr:.1e}")
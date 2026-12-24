# -*- coding: utf-8 -*-
"""M6d-26b  拟合 |A|=P j^beta (1-Delta/j) 两档宽度，看 Delta 的模型依赖"""
import numpy as np
R=np.load(r"H:\lean\work\bh_entropy_benchmark\output\sumk_c15j.npy")
j=R[:,0]; A1=R[:,1]; A2=R[:,3]
def fit(y,terms):
    L=np.log(y); X=[np.ones_like(j),np.log(j)]+[1.0/j**k for k in range(1,terms+1)]
    B=np.vstack(X).T
    sol,*_=np.linalg.lstsq(B,L,rcond=None)
    r=L-B@sol
    return sol,r
print("局部对数斜率 dln|A|/dln j  (每 4 步一段)")
for i in range(len(j)-1):
    s=np.log(A1[i+1]/A1[i])/np.log(j[i+1]/j[i]); s2=np.log(A2[i+1]/A2[i])/np.log(j[i+1]/j[i])
    print(f"   j={j[i]:3.0f}->{j[i+1]:3.0f}:  sig={s:+7.3f}   sig/s5={s2:+7.3f}")
for name,y in (("theta^2=sig^2",A1),("theta^2=sig^2/5",A2)):
    print(f"\n[{name}]")
    for terms in (1,2,3):
        sol,r=fit(y,terms)
        lbl="  ".join(f"{v:+12.6f}" for v in sol)
        print(f"   1/j^{terms} 项: lnP={sol[0]:+12.6f} beta={sol[1]:+12.6f} coefs={lbl}  max|r|={np.abs(r).max():.2e}")
        if terms>=1:
            print(f"       -> Delta = {-sol[2]:+.4f}   (1/j 系数)")
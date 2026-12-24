# -*- coding: utf-8 -*-
"""M6d-20：节点模长的完整闭式（含 1/j），与 15j 层残余的清算 + 图"""
import numpy as np, os
from numpy.polynomial.legendre import leggauss
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
HERE=r"H:\lean\work\bh_entropy_benchmark"
C=(3/8)**1.5/np.sqrt(np.pi)            # = 3 sqrt3 /(16 sqrt(2 pi))
nrm=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)/np.sqrt(3)
def N_mod(j,nr=1200,ncos=96,nphi=96):
    umax=np.pi*np.sqrt(j)
    x,w=leggauss(nr); u=(x+1)/2*umax; wu=w/2*umax; r=u/np.sqrt(j)
    xc,wc=leggauss(ncos); ph=np.linspace(0,2*np.pi,nphi,endpoint=False)
    CP,SP=np.meshgrid(xc,ph,indexing='ij'); W=np.outer(wc,2*np.pi/nphi)
    SX=np.sqrt(1-CP**2)*np.cos(SP); SY=np.sqrt(1-CP**2)*np.sin(SP)
    s2=[1-(SX*n[0]+SY*n[1]+CP*n[2])**2 for n in nrm]
    tot=0.0
    for ri,wi in zip(r,wu):
        sr2=np.sin(ri)**2; lp=np.zeros_like(CP)
        for q in s2: lp+=np.log(np.clip(1-q*sr2,1e-300,None))
        tot+=wi*np.sin(ri)**2*np.sum(W*np.exp(j*lp))
    return tot/(2*np.pi**2)/np.sqrt(j)

print("C = (3/8)^1.5/sqrt(pi) =",C, "  (3sqrt3/(16sqrt(2pi)) =",3*np.sqrt(3)/(16*np.sqrt(2*np.pi)),")")
print("\n=== 无相位积分 vs 闭式 C j^-1.5 (1 - 9/(32j)) ===")
print(f"{'j':>4} {'N_mod':>14} {'闭式':>14} {'比':>10} {'j*(1-比)':>11}")
rows=[]
for j in [3,5,10,20,40,60,80,120]:
    v=N_mod(j); th=C*j**-1.5*(1-9/32/j)
    rows.append((j,v,th))
    print(f"{j:4d} {v:14.9e} {th:14.9e} {v/th:10.6f} {j*(1-v/(C*j**-1.5)):11.5f}")

# 逐阶：3/16 与 3/32
print("\n分解：Haar 测度 -3/16 = -0.1875 ；角度平均四次非谐 +3/32 = 0.09375 ；合计 -9/32 = -0.28125")

# 15j 层残余
tot=1.1543; nn=2.5*9/32
print(f"\n振幅总漂移 {tot}/j = 节点模长层 2.5*9/32 = {nn:.6f}/j  +  15j 层残余 {tot-nn:.4f}/j")
print(f"（上一版用经验 c=0.30 给 0.757，现在换成闭式 45/64={45/64:.6f}）")
print(f"-15/4 - 9/4 = {-15/4-9/4}")

fig,ax=plt.subplots(1,2,figsize=(11,4.2))
jj=np.array([r[0] for r in rows],float); vv=np.array([r[1] for r in rows])
tt=np.array([r[2] for r in rows])
ax[0].loglog(jj,vv,'o',ms=6,label="quadrature $N_{\\rm mod}(j)$")
xxx=np.linspace(2,150,400)
ax[0].loglog(xxx,C*xxx**-1.5,'--',lw=1,label=r"$C j^{-3/2}$")
ax[0].loglog(xxx,C*xxx**-1.5*(1-9/32/xxx),'-',lw=1,label=r"$C j^{-3/2}(1-\frac{9}{32 j})$")
ax[0].set_xlabel("j"); ax[0].set_ylabel(r"$N_{\rm mod}$"); ax[0].legend(fontsize=8)
ax[0].set_title("phase-free node norm")
ax[1].semilogx(jj,jj*(1-vv/(C*jj**-1.5)),'o-',ms=6,label=r"$j\left(1-N_{\rm mod}/(Cj^{-3/2})\right)$")
ax[1].axhline(9/32,ls='--',color='r',label=r"$9/32=0.28125$")
ax[1].axhline(3/16,ls=':',color='gray',label=r"measure only $3/16$")
ax[1].set_xlabel("j"); ax[1].legend(fontsize=8); ax[1].set_title("approach to the 1/j coefficient")
plt.tight_layout(); out=os.path.join(HERE,"output","node_norm_closed.png"); plt.savefig(out,dpi=140)
print("\n图:",out)
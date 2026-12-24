# -*- coding: utf-8 -*-
"""相位-free 纯模长积分（修正积分上限 r<=pi）"""
import numpy as np
from numpy.polynomial.legendre import leggauss
nrm = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)/np.sqrt(3)
def N_mod(j, nr=900, ncos=80, nphi=120):
    umax = np.pi*np.sqrt(j)                  # r<=pi  <=> u<=pi*sqrt(j)
    x,w = leggauss(nr); u=(x+1)/2*umax; wu=w/2*umax; r=u/np.sqrt(j)
    xc,wc = leggauss(ncos); ph=np.linspace(0,2*np.pi,nphi,endpoint=False); wph=2*np.pi/nphi
    CP,SP = np.meshgrid(xc,ph,indexing='ij'); W=np.outer(wc,wph)
    SX=np.sqrt(1-CP**2)*np.cos(SP); SY=np.sqrt(1-CP**2)*np.sin(SP)
    s2=[1-(SX*n[0]+SY*n[1]+CP*n[2])**2 for n in nrm]
    tot=0.0
    for ri,wi in zip(r,wu):
        sr2=np.sin(ri)**2; lp=np.zeros_like(CP)
        for q in s2: lp += np.log(np.clip(1-q*sr2,1e-300,None))
        tot += wi*np.sin(ri)**2*np.sum(W*np.exp(j*lp))
    return tot/(2*np.pi**2)/np.sqrt(j)
C=3*np.sqrt(3)/(16*np.sqrt(2*np.pi))
meas={1:0.0987654321,2:0.0395758486,3:0.0225657404,4:0.0150146538,
      5:0.0109031625,6:0.0083771586,7:0.0066954966}
print(f"{'j':>2} {'N_mod':>13} {'C j^-3/2':>12} {'C(1-3/16j)':>13} {'N_mod/Cj^-1.5':>14} {'实测N':>12} {'实测/N_mod':>11}")
for j in [1,2,3,4,5,7]:
    v=N_mod(j); A=C*j**-1.5; B=A*(1-3/16/j)
    print(f"{j:2d} {v:13.8f} {A:12.8f} {B:13.8f} {v/A:14.8f} {meas[j]:12.8f} {meas[j]/v:11.6f}")
print()
print("若只取 r 很小（u<=6）确认高斯近似本身：")
for j in [3,5,7]:
    x,w=leggauss(400); u=(x+1)/2*6.0; wu=w/2*6.0; r=u/np.sqrt(j)
    xc,wc=leggauss(80); ph=np.linspace(0,2*np.pi,120,endpoint=False)
    CP,SP=np.meshgrid(xc,ph,indexing='ij'); W=np.outer(wc,2*np.pi/120)
    SX=np.sqrt(1-CP**2)*np.cos(SP); SY=np.sqrt(1-CP**2)*np.sin(SP)
    s2=[1-(SX*n[0]+SY*n[1]+CP*n[2])**2 for n in nrm]
    tot=0
    for ri,wi in zip(r,wu):
        sr2=np.sin(ri)**2; lp=np.zeros_like(CP)
        for q in s2: lp+=np.log(np.clip(1-q*sr2,1e-300,None))
        tot+=wi*np.sin(ri)**2*np.sum(W*np.exp(j*lp))
    print(f"  j={j}: {tot/(2*np.pi**2)/np.sqrt(j):.8f}   高斯式 C j^-1.5 = {C*j**-1.5:.8f}")
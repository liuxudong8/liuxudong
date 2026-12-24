# -*- coding: utf-8 -*-
"""无相位积分的 1/j 系数：推到 j=80 看渐近值是否为 3/16"""
import numpy as np
from numpy.polynomial.legendre import leggauss
nrm = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)/np.sqrt(3)
def N_mod(j, nr=1200, ncos=96, nphi=96):
    umax = np.pi*np.sqrt(j)
    x,w = leggauss(nr); u=(x+1)/2*umax; wu=w/2*umax; r=u/np.sqrt(j)
    xc,wc = leggauss(ncos); ph=np.linspace(0,2*np.pi,nphi,endpoint=False)
    CP,SP = np.meshgrid(xc,ph,indexing='ij'); W=np.outer(wc,2*np.pi/nphi)
    SX=np.sqrt(1-CP**2)*np.cos(SP); SY=np.sqrt(1-CP**2)*np.sin(SP)
    s2=[1-(SX*n[0]+SY*n[1]+CP*n[2])**2 for n in nrm]
    tot=0.0
    for ri,wi in zip(r,wu):
        sr2=np.sin(ri)**2; lp=np.zeros_like(CP)
        for q in s2: lp += np.log(np.clip(1-q*sr2,1e-300,None))
        tot += wi*np.sin(ri)**2*np.sum(W*np.exp(j*lp))
    return tot/(2*np.pi**2)/np.sqrt(j)
C=3*np.sqrt(3)/(16*np.sqrt(2*np.pi))
print(f"{'j':>4} {'N_mod':>14} {'C j^-1.5':>13} {'ratio':>10} {'j*(1-ratio)':>12}")
for j in [3,5,10,20,40,60,80]:
    v=N_mod(j); A=C*j**-1.5; rt=v/A
    print(f"{j:4d} {v:14.9f} {A:13.9f} {rt:10.6f} {j*(1-rt):12.5f}")
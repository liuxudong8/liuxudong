# -*- coding: utf-8 -*-
"""M6d-15：[1/j] 展开系数扣除后的零点常数（定稿）。
G(j)=A(j) j^6 e^{-i psi j} 严格实（M6d-13）。
模型 G = sum_{k=0..K} j^{-k}[a_k cos(wj) + b_k sin(wj)]
  k=0  leading（两模块等权之和）；k>=1 次阶系统项：a_k 管模长漂移、b_k 管相位漂移。
扣除后 delta_inf=atan2(-b0,a0)、w_inf=w，与 -(Phi_g-Phi_0)/2 及 ImS/2 比。
"""
import numpy as np, os, cx_action as cx
ROOT=cx.sa.ROOT
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
psi=np.angle(A[0]); F=A*np.exp(-1j*psi*js); G=F.real*js**6
print(f"[0] psi={psi:+.12f}  Im 残差 max={np.abs(F.imag).max():.2e}")
print("    G(j) 表：")
for i in range(len(js)):
    print(f"     j={int(js[i]):2d}  G={G[i]:+.6e}")

TH_w=0.614790102169; TH_d=-0.3227745; TH_z=3.080028

def build(w,x,K):
    cols=[np.ones_like(x)]
    c=np.cos(w*x); s=np.sin(w*x)
    for k in range(K+1):
        cols.append(c/x**k); cols.append(s/x**k)
    return np.vstack(cols).T          # [1, c, s, c/j, s/j, c/j^2, s/j^2]

def fit(w,x,g,K):
    B=build(w,x,K); sol,*_=np.linalg.lstsq(B,g,rcond=None)
    return float(np.sqrt(np.mean((g-B@sol)**2))), sol

def best(x,g,K,w0=0.58,w1=0.66,n=61,rounds=7):
    c=0.5*(w0+w1); h=0.5*(w1-w0); bs=None
    for _ in range(rounds):
        bb=None
        for w in np.linspace(c-h,c+h,n):
            ss,sol=fit(w,x,g,K)
            if bb is None or ss<bb[0]: bb=(ss,w,sol)
        bs=bb; c=bb[1]; h=h/(n-1)*4
    return bs

def rep(x,g,K,tag):
    ss,w,sol=best(x,g,K)
    i0=1; a0,b0=sol[i0],sol[i0+1]
    dl=np.arctan2(-b0,a0); z1=(np.pi/2-dl)/w
    ex=''
    if K>=1: ex=f"  a1/a0={sol[3]/a0:+.4f} b1/a0={sol[4]/a0:+.4f}"
    if K>=2: ex+=f" a2/a0={sol[5]/a0:+.4f} b2/a0={sol[6]/a0:+.4f}"
    print(f"  {tag:>7s}  {w:.8f}  {dl:+.8f}  {z1:+.7f}  {np.pi/w:.7f}  {ss:.2e}  c0/a0={sol[0]/a0:+.5f}{ex}")
    return w,dl,z1,ss,sol

print("\n[1] K=2：c0 + (a0+a1/j+a2/j^2)cos + (b0+b1/j+b2/j^2)sin")
print("   窗口    w            delta_inf     z1_inf     间距 pi/w    rms        系数")
rows={}
for j0 in (1,2,3,4,6,8,10):
    m=js>=j0
    rows[j0]=rep(js[m],G[m],2,f"j>={j0}")
print(f"   理论   {TH_w:.8f}  {TH_d:+.8f}  {TH_z:.7f}  5.110025")

print("\n[2] K=1（只扣 1/j）")
print("   窗口    w            delta_inf     z1_inf      rms")
for j0 in (1,2,3,4,6,8,10):
    m=js>=j0; ss,w,sol=best(js[m],G[m],1)
    dl=np.arctan2(-sol[2],sol[1])
    print(f"   j>={j0:2d}  {w:.8f}  {dl:+.8f}  {(np.pi/2-dl)/w:+.7f}  {ss:.2e}")

print("\n[3] j>=6 上逐阶加项")
for K in (0,1,2,3):
    m=js>=6; ss,w,sol=best(js[m],G[m],K)
    dl=np.arctan2(-sol[2],sol[1])
    print(f"   K={K}: w={w:.8f}  delta={dl:+.8f}  z1={(np.pi/2-dl)/w:+.7f}  rms={ss:.2e}")

print("\n[4] 定稿比较（全 20 点、K=2）")
w,dl,z1,ss,sol=rows[1]
print(f"   w     {w:.9f}  vs {TH_w:.9f}   相对差 {abs(w/TH_w-1):.2e}")
print(f"   delta {dl:+.9f}  vs {TH_d:+.9f}   绝对差 {abs(dl-TH_d):.2e}")
print(f"   z1    {z1:.7f}  vs {TH_z:.7f}    绝对差 {abs(z1-TH_z):.2e}  相对 {abs(z1-TH_z)/TH_z:.1e}")

print("\n[5] 残差（全 20 点、K=2），res/|G|")
B=build(w,js,2); res=G-B@sol
for i in range(len(js)):
    print(f"   {int(js[i]):2d}: {res[i]/abs(G[i]):+.2e}")
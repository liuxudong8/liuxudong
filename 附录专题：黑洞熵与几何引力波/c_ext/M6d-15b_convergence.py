# -*- coding: utf-8 -*-
"""M6d-15b：收敛趋势 + 零参数相位检验。
[1] K=2,3,4 在同一窗口上的 w、delta、z1 序列，看是否单调逼近理论。
[2] 相位零参数：w、delta 全固定为理论值，只放开模长包络，看 rms。
"""
import numpy as np, os, cx_action as cx
ROOT=cx.sa.ROOT
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
psi=np.angle(A[0]); G=(A*np.exp(-1j*psi*js)).real*js**6
THw=0.614790102169; THd=-0.3227745

def build(w,x,K,with_dc=True):
    c=np.cos(w*x); s=np.sin(w*x); cols=[np.ones_like(x)] if with_dc else []
    for k in range(K+1): cols+= [c/x**k, s/x**k]
    return np.vstack(cols).T
def fit(w,x,g,K,with_dc=True):
    B=build(w,x,K,with_dc); sol,*_=np.linalg.lstsq(B,g,rcond=None)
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

print("[1] 逐阶加项，同一窗口：收敛方向")
print(" 窗口 K   w             delta        z1        与理论差(w / delta / z1)      rms")
for j0 in (4,6,8):
    m=js>=j0; x=js[m]; g=G[m]
    for K in (1,2,3,4):
        if 2*(K+1)+1>len(x): break
        ss,w,sol=best(x,g,K)
        dl=np.arctan2(-sol[2],sol[1]); z1=(np.pi/2-dl)/w
        print(f"  {j0:2d}  {K}  {w:.9f}  {dl:+.9f}  {z1:+.7f}   {w-THw:+.2e} {dl-THd:+.2e} {z1-3.080028:+.2e}  {ss:.2e}")

print("\n[2] 相位零参数（w、delta 全固定为理论），只放开模长包络")
print(" 窗口 K    rms          相对 |G| 的 rms")
for j0 in (1,3,4,6,8,10):
    m=js>=j0; x=js[m]; g=G[m]
    for K in (0,1,2,3):
        cols=[np.ones_like(x)]
        c=np.cos(THw*x+THd); s=np.sin(THw*x+THd)
        cols=[c,s]
        for k in range(1,K+1): cols+=[c/x**k, s/x**k]
        B=np.vstack(cols).T
        sol,*_=np.linalg.lstsq(B,g,rcond=None)
        res=g-B@sol; ss=float(np.sqrt(np.mean(res**2)))
        print(f"  {j0:2d}  {K}   {ss:.3e}     {ss/np.sqrt(np.mean(g**2)):.3e}")
    print()

print("[3] 对照：同一模型但 w 自由（delta 仍固定）在 j>=10、K=3")
m=js>=10; x=js[m]; g=G[m]
b=None
for w in np.linspace(0.60,0.63,3001):
    cols=[np.cos(w*x+THd),np.sin(w*x+THd)]
    for k in (1,2,3): cols+=[np.cos(w*x+THd)/x**k, np.sin(w*x+THd)/x**k]
    B=np.vstack(cols).T; sol,*_=np.linalg.lstsq(B,g,rcond=None)
    ss=float(np.sqrt(np.mean((g-B@sol)**2)))
    if b is None or ss<b[0]: b=(ss,w)
print(f"   w={b[1]:.6f} (理论 {THw:.6f})  rms={b[0]:.3e}")
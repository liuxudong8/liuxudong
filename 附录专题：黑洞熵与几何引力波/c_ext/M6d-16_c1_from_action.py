# -*- coding: utf-8 -*-
"""M6d-16：c1 从作用量算（对称复步版）+ 坐标系更正。
要点：
 1) 原点与几何点必须同用 hess_at（法坐标 δ），M6d-14 混用了 hess_W(m 坐标) 与 hess_at。
 2) 所有导数用对称复步 (f(x+ih)-f(x-ih))/(2ih)，误差 O(h^2)、无相减抵消。
 3) V = sum_k lam_k d^2/ds^2 f(s v_k)（D 的复对称本征分解，仅 25 次 Hessian）。
"""
import numpy as np, os, time, cx_action as cx
ROOT=cx.sa.ROOT; N=cx.N; EYE=np.eye(N,dtype=complex)
zero=np.zeros(N,complex)

def Gat(m,dl,h):            # dW/dδ，对称复步
    out=np.zeros(N,complex)
    for a in range(N):
        ep=dl+h*1j*EYE[a]; em=dl-h*1j*EYE[a]
        out[a]=(cx.W_at(m,ep)-cx.W_at(m,em))/(2j*h)
    return out

def Hat(m,dl,h):            # d²W/dδ²（复对称）
    g0=Gat(m,dl,h); H=np.zeros((N,N),complex)
    for b in range(N):
        ep=dl+h*1j*EYE[b]; em=dl-h*1j*EYE[b]
        H[:,b]=(Gat(m,ep,h)-Gat(m,em,h))/(2j*h)
    return 0.5*(H+H.T)

def S_at(m,dl,h):  return 2.0*Hat(m,dl,h)      # H_S

def T_at(m,dl,h):           # ∂³S
    Hp=S_at(m,+h*EYE[0]*0+dl,h)  # 占位
    T=np.zeros((N,N,N),complex)
    for c in range(N):
        ep=dl+h*1j*EYE[c]; em=dl-h*1j*EYE[c]
        T[:,:,c]=(S_at(m,ep,h)-S_at(m,em,h))/(2j*h)
    for ax in ((0,1),(1,2),(0,2)):
        T=0.5*(T+T.transpose(ax[1],ax[0],2) if ax==(0,1) else T)
    T=0.5*(T+T.transpose(0,2,1)); T=0.5*(T+T.transpose(2,1,0)); T=0.5*(T+T.transpose(1,0,2))
    return T

# ---------- 坐标系核对
t0=time.time()
Hw=cx.hess_W(zero); Ha=cx.hess_at(zero)
print("[0] 原点两套坐标的 Hessian 行列式")
print(f"    hess_W (m 坐标)    |det(-2H)| = {abs(np.linalg.det(-2*hw)) if False else abs(np.linalg.det(-2*Hw)):.9f}")
print(f"    hess_at (δ 法坐标) |det(-2H)| = {abs(np.linalg.det(-2*Ha)):.9f}   ← 测度正确的那套")
print(f"    相对差 = {abs(np.linalg.det(-2*Hw))/abs(np.linalg.det(-2*Ha))-1:+.6f}")

d=np.load(os.path.join(ROOT,"output","saddles_real.npz")); geo=None
for m in d["m"]:
    S=cx.S(m)
    if abs(S.real)<1e-7 and abs(np.mod(S.imag,2*np.pi)-1.229580204338)<1e-6: geo=m; break
Hg2=2.0*cx.hess_at(geo); HQ0=2.0*cx.hess_at(zero)
det0=np.linalg.det(-HQ0); detg=np.linalg.det(-Hg2)
Phi0=0.5*np.angle(det0); Phig=0.5*np.angle(detg)
wS=cx.S(geo).imag
print(f"\n[1] δ 坐标下的两个鞍点")
print(f"    原点: |det|={abs(det0):.9f}  Phi_0={Phi0:+.9f}")
print(f"    几何: |det|={abs(detg):.9f}  Phi_g={Phig:+.9f}  ImS={wS:.12f}")
print(f"    振幅比 |det0/detg|^(1/2) = {abs(det0/detg)**0.5:.6f}")
dPhi=Phig-Phi0
print(f"    Phi_g-Phi_0 = {dPhi:+.9f}   => delta_th = {dPhi/2:+.9f}   (旧值 -0.3227745)")
print(f"    => z1_th = (pi/2+delta)/omega = {(np.pi/2+dPhi/2)/(wS/2.0):.6f}  [M6d-37: 原来除的是 ImS=2*omega，少一半]")

# ---------- c1
def c1_at(m,h,hq=1e-3,cross=False):
    D=np.linalg.inv(-S_at(m,zero,h))
    T=T_at(m,zero,h)
    u=np.einsum('abc,bc->a',T,D); U=complex(np.einsum('a,ab,b->',u,D,u))
    lam,V=np.linalg.eig(D)
    Tt=np.einsum('abc,ai,bj,ck->ijk',T,V,V,V)
    S3=complex(np.einsum('i,j,k,ijk->',lam,lam,lam,Tt*Tt))
    f0=complex(np.einsum('cd,cd->',S_at(m,zero,h),D))
    Vv=0j
    for k in range(N):
        s=hq; v=V[:,k]
        fp=complex(np.einsum('cd,cd->',S_at(m,+1j*s*v,h),D))
        fm=complex(np.einsum('cd,cd->',S_at(m,-1j*s*v,h),D))
        Vv+=lam[k]*(fp+fm-2*f0)/(-s**2)
    c1=Vv/8+U/8+S3/12
    return c1,(Vv,U,S3)

print("\n[2] c1 的步长稳定性（原点）")
for h in (5e-3,3e-3,1e-3,3e-4):
    tt=time.time(); c,parts=c1_at(zero,h)
    print(f"    h={h:<7.0e} c1={c.real:+.6f}{c.imag:+.6f}i  (V={parts[0].real:+.4e} U={parts[1].real:+.4e} S3={parts[2].real:+.4e})  {time.time()-tt:.1f}s")

hfin=1e-3
c10,_=c1_at(zero,hfin); print(f"\n[3] c1_原点 = {c10.real:+.6f}{c10.imag:+.6f}i  |c1|={abs(c10):.4f}")
c1g,_=c1_at(geo,hfin);  print(f"    c1_几何 = {c1g.real:+.6f}{c1g.imag:+.6f}i  |c1|={abs(c1g):.4f}")

np.savez(os.path.join(ROOT,"output","c1_nextorder.npz"),c10=c10,c1g=c1g,
         det0=det0,detg=detg,Phi0=Phi0,Phig=Phig,ImS=wS)

# ---------- 零点：模型 |A| 的极小 vs 数据
def amin(j,c10,c1g,use):
    a=(abs(det0)**-0.5)*np.exp(-1j*Phi0)
    b=(abs(detg)**-0.5)*np.exp(-1j*Phig)*np.exp(1j*j*wS)
    if use: a=a*(1+c10/j); b=b*(1+c1g/j)
    return np.abs(a+b)
def minima(use,c10=c10,c1g=c1g,n=400001):
    js=np.linspace(1.5,19.5,n); A=np.array([amin(j,c10,c1g,use) for j in js[::1]])
    idx=[i for i in range(1,n-1) if A[i]<A[i-1] and A[i]<A[i+1]]
    return js[idx],A[idx]

dd=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
jjs=np.asarray(dd["js"],float); AA=np.asarray(dd["re"],float)+1j*np.asarray(dd["im"],float)
psi=np.angle(AA[0]); G=(AA*np.exp(-1j*psi*jjs)).real*jjs**6
zd=[]
for i in range(len(jjs)-1):
    if G[i]*G[i+1]<0:
        if 0<i<len(jjs)-1:
            x=jjs[i-1:i+2]; y=G[i-1:i+2]
            p=np.polyfit(x,y,2); r=np.roots(p)
            r=[t.real for t in r if abs(t.imag)<1e-9 and x[0]<t.real<x[-1]]
            zd.append(r[0] if r else jjs[i]+(-G[i])*(jjs[i+1]-jjs[i])/(G[i+1]-G[i]))
        else:
            zd.append(jjs[i]+(-G[i])*(jjs[i+1]-jjs[i])/(G[i+1]-G[i]))
print(f"\n[4] 数据零点（三点二次内插）：{' '.join(f'{x:.4f}' for x in zd)}")
z0,_=minima(False); print(f"    leading 预言（c1=0）：     {' '.join(f'{x:.4f}' for x in z0)}")
z1c,_=minima(True);  print(f"    含 c1 预言：              {' '.join(f'{x:.4f}' for x in z1c)}")
print("\n    差值表：")
print("      n   数据      c1=0       c1      (c1=0)-数据   (c1)-数据")
for i in range(min(len(zd),len(z0),len(z1c))):
    print(f"      {i+1}  {zd[i]:.4f}  {z0[i]:.4f}  {z1c[i]:.4f}   {z0[i]-zd[i]:+.4f}     {z1c[i]-zd[i]:+.4f}")
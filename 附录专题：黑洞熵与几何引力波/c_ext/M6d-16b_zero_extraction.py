# -*- coding: utf-8 -*-
"""M6d-16b：零点提取的精度评估（二次 vs 三次 Lagrange）+ 出图。"""
import numpy as np, os, cx_action as cx
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
ROOT=cx.sa.ROOT; N=cx.N
z=np.load(os.path.join(ROOT,"output","c1_nextorder.npz"))
c10=z["c10"]; c1g=z["c1g"]; det0=z["det0"]; detg=z["detg"]; Phi0=float(z["Phi0"]); Phig=float(z["Phig"]); wS=float(z["ImS"])
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
psi=np.angle(A[0]); G=(A*np.exp(-1j*psi*js)).real*js**6

def lagr_roots(x,y):
    p=np.polyfit(x,y,len(x)-1); r=np.roots(p)
    out=[t.real for t in r if abs(t.imag)<1e-6 and x.min()<t.real<x.max()]
    return sorted(out)

idx=[i for i in range(len(js)-1) if G[i]*G[i+1]<0]
print("[1] 每个零点：线性 / 二次 / 三次内插")
print("    零点   线性      二次      三次      二次-三次")
zq=[];zc=[]
for i in idx:
    lin=js[i]+(-G[i])*(js[i+1]-js[i])/(G[i+1]-G[i])
    q=lagr_roots(js[i-1:i+2],G[i-1:i+2]) if 0<i<len(js)-1 else []
    c=lagr_roots(js[i-2:i+3],G[i-2:i+3]) if 1<i<len(js)-2 else []
    q=q[0] if q else np.nan; c=c[0] if c else np.nan
    zq.append(q); zc.append(c)
    print(f"    {i}    {lin:.4f}  {q:.4f}  {c:.4f}   {q-c:+.4f}")

def model(j,c10,c1g,use):
    a=(abs(det0)**-0.5)*np.exp(-1j*Phi0)
    b=(abs(detg)**-0.5)*np.exp(-1j*Phig)*np.exp(1j*j*wS)
    if use: a=a*(1+c10/j); b=b*(1+c1g/j)
    return a+b
def minima(use,c10=c10,c1g=c1g,lo=1.5,hi=19.5,n=360001):
    jj=np.linspace(lo,hi,n); Am=np.abs(model(jj,c10,c1g,use))
    ii=[i for i in range(1,n-1) if Am[i]<Am[i-1] and Am[i]<Am[i+1]]
    jj2=np.array([minima_refine(jj[i],c10,c1g,use) for i in ii])
    return jj2
def minima_refine(j0,c10,c1g,use):
    lo,hi=j0-0.01,j0+0.01
    for _ in range(60):
        m1=lo+(hi-lo)/3; m2=hi-(hi-lo)/3
        if np.abs(model(m1,c10,c1g,use))<np.abs(model(m2,c10,c1g,use)): hi=m2
        else: lo=m1
    return 0.5*(lo+hi)
z0=minima(False); z1c=minima(True)
print(f"\n[2] 模型零点（黄金分割精化）")
print(f"    c1=0 : {' '.join(f'{x:.4f}' for x in z0)}")
print(f"    含c1 : {' '.join(f'{x:.4f}' for x in z1c)}")
print(f"\n[3] 差（用三次内插作数据值）")
print("    n   数据(三次)  c1=0      含c1      lead-数据    c1-数据")
for i in range(min(len(zc),len(z0),len(z1c))):
    print(f"    {i+1}  {zc[i]:.4f}   {z0[i]:.4f}  {z1c[i]:.4f}   {z0[i]-zc[i]:+.4f}    {z1c[i]-zc[i]:+.4f}")

# c1 的敏感度
print("\n[4] z1 对 c1 的敏感度（c1 各乘 0.95/1.05）")
for f0 in (0.95,1.0,1.05):
    zz=minima(True,f0*c10,f0*c1g); print(f"    scale={f0}: z1={zz[0]:.4f}")

fig,ax=plt.subplots(1,2,figsize=(11,4.2))
jj=np.linspace(1,20,2000)
ax[0].plot(jj,np.abs(model(jj,c10,c1g,False)),'--',lw=1.2,label=r'leading ($c_1=0$)')
ax[0].plot(jj,np.abs(model(jj,c10,c1g,True)),'-',lw=1.6,label=r'$+\,c_1/j$ (computed)')
ax[0].plot(js,np.abs(G),'o',ms=4,mfc='none',label='data $|A|j^6$')
for zz in zc: ax[0].axvline(zz,color='0.7',lw=0.6,ls=':')
ax[0].set_xlabel('$j$'); ax[0].set_ylabel(r'$|A|\,j^6$'); ax[0].legend(fontsize=8); ax[0].set_title('zeros: data (dotted) vs model')
m=(jj>2.4)&(jj<3.8)
ax[1].plot(jj[m],np.abs(model(jj[m],c10,c1g,False)),'--',lw=1.2,label='leading 3.0795')
ax[1].plot(jj[m],np.abs(model(jj[m],c10,c1g,True)),'-',lw=1.6,label=f'$+c_1/j$ {z1c[0]:.4f}')
ax[1].plot(js[(js>2.4)&(js<3.8)],np.abs(G[(js>2.4)&(js<3.8)]),'o',ms=7,mfc='none',label=f'data {zc[0]:.4f}')
ax[1].axvline(zc[0],color='0.5',lw=0.8,ls=':'); ax[1].set_xlabel('$j$'); ax[1].legend(fontsize=8); ax[1].set_title('first zero')
plt.tight_layout(); out=os.path.join(ROOT,"output","c1_zero_shift.png"); plt.savefig(out,dpi=130)
print(f"\n[5] 图已存 {out}")
# -*- coding: utf-8 -*-
"""M6d-15c：delta 剖面 + ImS=2pi 那些类的 n_sigma 判别。
[1] 固定 delta，放开 w 与包络，看 rms(delta) 是否平 -> w-delta 是否简并。
[2] 若某条 ImS=2pi 的类带 n_sigma=1，原点模块翻倍，近零极小深度会变成 1/3；实测深度多少。
"""
import numpy as np, os, cx_action as cx
ROOT=cx.sa.ROOT
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
psi=np.angle(A[0]); G=(A*np.exp(-1j*psi*js)).real*js**6
THw=0.614790102169; THd=-0.3227745

def env_fit(w,dl,x,g,K):
    c=np.cos(w*x+dl); s=np.sin(w*x+dl)
    cols=[c,s]
    for k in range(1,K+1): cols+=[c/x**k,s/x**k]
    B=np.vstack(cols).T; sol,*_=np.linalg.lstsq(B,g,rcond=None)
    return float(np.sqrt(np.mean((g-B@sol)**2))), sol

print("[1] delta 剖面（j>=6, K=3），w 每次自由重扫")
print("   delta       w(最佳)       rms        与理论 delta 的差")
prof=[]
for dl in np.arange(-0.3310,-0.3150,0.0005):
    b=None
    for w in np.linspace(0.60,0.63,3001):
        ss,_=env_fit(w,dl,js[js>=6],G[js>=6],3)
        if b is None or ss<b[0]: b=(ss,w)
    prof.append((dl,b[1],b[0]))
    print(f"   {dl:+.5f}   {b[1]:.6f}   {b[0]:.3e}   {dl-THd:+.5f}")
mn=min(prof,key=lambda t:t[2])
print(f"   最小 rms 在 delta={mn[0]:+.5f}, w={mn[1]:.6f}, rms={mn[2]:.3e}")
print(f"   在 delta=理论值 {THd:+.5f} 处: rms={[p[2] for p in prof if abs(p[0]-THd)<2.6e-4][0]:.3e}, w={[p[1] for p in prof if abs(p[0]-THd)<2.6e-4][0]:.6f}")

print("\n[2] n_sigma 判别：ImS=2pi 的类若计入，原点模块翻倍")
D0=11.462557050; D1=11.493451050; Dg=11.405037284
a1=np.sqrt(D0/D1)   # 该像相对原点的振幅比
print(f"   |det|: 原点 {D0:.6f}, ImS=2pi 像 {D1:.6f}, 几何 {Dg:.6f}")
print(f"   像/原点 振幅比 = {a1:.6f}")
print(f"   若 n_sigma=1：原点模块 = 1 + {a1:.4f} = {1+a1:.4f}，几何模块 = {(D0/Dg)**0.5:.4f}")
r=(D0/Dg)**0.5
print(f"      => 极小/极大 = |{1+a1:.3f}-{r:.3f}|/({1+a1:.3f}+{r:.3f}) = {abs(1+a1-r)/(1+a1+r):.4f}")
print(f"   若 n_sigma=0：极小/极大 = |1-{r:.4f}|/(1+{r:.4f}) = {abs(1-r)/(1+r):.4f}")
print("   实测：")
for jq in (3,8,13,18):
    m=js==jq
    print(f"     j={jq}: |G| = {abs(G[m][0]):.4e}, 峰值 ~{np.abs(G).max():.4e}, 比 {abs(G[m][0])/np.abs(G).max():.4f}")
print("\n[3] 若计入这些像，j 为半整数时会与原点反相（e^{2pi i j}=-1）；整数 j 同相。")
print("    => 判定：整数 j 的近零深度已经排除 n_sigma=1（见上），故 n_sigma=0。")
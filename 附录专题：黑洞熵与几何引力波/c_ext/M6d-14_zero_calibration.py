# -*- coding: utf-8 -*-
"""M6d-14：零点公式的定稿版。
A ~ P_0 + P_g,
  P_0 = |det_0|^{-1/2} e^{-i Phi_0},              Phi_0 = (1/2) arg det(-H_0)
  P_g = |det_g|^{-1/2} e^{-i Phi_g} e^{i j Im S}, Phi_g = (1/2) arg det(-H_g)
等权 => A = 2|P| e^{i(θ1+θ2)/2} cos((θ2-θ1)/2),  θ1 = -Phi_0, θ2 = j Im S - Phi_g
零点: j = (pi + Phi_g - Phi_0 + 2 pi n)/Im S
=> 常数不是 kappa*pi/4，而是 (Phi_g - Phi_0)；6j 的 pi/4 正是它的实数特例。
"""
import numpy as np, os, cx_action as cx
ROOT=cx.sa.ROOT
C=np.load(os.path.join(ROOT,"output","saddles_real.npz"))["m"]

H0=cx.hess_W(np.zeros(cx.N)); det0=np.linalg.det(-2.0*H0)
Phi0=0.5*np.angle(det0)
vstar=None
for m in C:
    S=cx.S(m)
    if abs(S.real)<1e-7 and abs(np.mod(S.imag,2*np.pi)-1.229580204338)<1e-6:
        vstar=m; break
detg=np.linalg.det(-2.0*cx.hess_at(vstar)); Phig=0.5*np.angle(detg)
wS=abs(cx.S(vstar).imag)
print(f"[1] Phi_0 = {Phi0:+.12f}   Phi_g = {Phig:+.12f}   Phi_g-Phi_0 = {Phig-Phi0:+.12f}")
print(f"    Im S = {wS:.12f}   |det_0|={abs(det0):.9f}  |det_g|={abs(detg):.9f}  比 {abs(det0/detg)**0.5:.6f}")
z0=(np.pi+Phig-Phi0)/wS
print(f"    => z1(理论) = (pi + Phi_g - Phi_0)/ImS = {z0:.6f}")
print(f"       零点间距 = 2pi/ImS = {2*np.pi/wS:.6f} ;  cos 频率 = ImS/2 = {wS/2:.9f}")

# 拟合对手
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
psi=np.angle(A[0]); G=((A*np.exp(-1j*psi*js)).real)*js**6
def fit(w,j0):
    m=js>=j0; x=js[m]; g=G[m]
    B=np.vstack([np.ones_like(x), np.cos(w*x), np.sin(w*x),
                 np.cos(w*x)/x, np.sin(w*x)/x]).T
    sol,*_=np.linalg.lstsq(B,g,rcond=None)
    return float(np.sqrt(np.mean((g-B@sol)**2))), sol
print("\n[2] 用 G(j)=F*j^6 = c0+(1+e1/j)(c1 cos wj + c2 sin wj) 拟合（不做任何理论约束）")
print("    窗口   w         delta        z1=(pi/2-delta)/w    间距 pi/w     rms")
for j0 in (4,6,8,10,12,14):
    b=None
    for w in np.arange(0.55,0.70,0.00002):
        ss,sol=fit(w,j0)
        if b is None or ss<b[0]: b=(ss,w,sol)
    ss,w,sol=b; c0,c1,c2,d1,d2=sol; delta=np.arctan2(-c2,c1)
    z1=(np.pi/2-delta)/w
    print(f"    j>={j0:2d}  {w:.6f}  {delta:+.7f}   {z1:+.6f}      {np.pi/w:.6f}  {ss:.2e}")
print(f"\n    理论：delta = -(Phi_g-Phi_0)/2 = {-(Phig-Phi0)/2:+.7f} ;  w = ImS/2 = {wS/2:.6f} ;  z1 = {z0:.6f}")
print(f"    常数项/余弦振幅 : 见上（0.5% 量级 => 原点支几乎不参与）")
ss,sol=fit(wS/2,10); c0,c1,c2,d1,d2=sol
print(f"    j>=10 固定 w=ImS/2: c0/amp = {c0/np.hypot(c1,c2):+.6f}")
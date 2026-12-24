# -*- coding: utf-8 -*-
"""M6d-24c  精确包络估计器（线性，无优化器）
=========================================================================
恒等： |Y|^2 = a0 + a1 cos(2 w j) + a2 sin(2 w j)   （a0=|u|^2+|v|^2, sqrt(a1^2+a2^2)=2|u||v|）
  => 峰 = sqrt(a0 + sqrt(a1^2+a2^2)) ,  谷 = sqrt(a0 - sqrt(a1^2+a2^2))       : 精确，不需要采到峰
每个窗口做线性最小二乘（3 参），得到一个峰/谷值 -> 该窗口中心的包络。
再对 (j_center, 峰) 拟合 ln P = ln P_inf - a/j  （以及含 1/j^2 的版本），看 a。
========================================================================="""
import numpy as np, os
ROOT=r"H:\lean\work\bh_entropy_benchmark"
d=np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js=np.asarray(d["js"],float); A=np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
Y2=(np.abs(A)*js**6)**2
d16=np.load(os.path.join(ROOT,"output","c1_nextorder.npz")); w=float(np.real(d16["ImS"]))/2.0
print(f"w={w:.10f}  period=pi/w={np.pi/w:.6f}  j 范围 1..20 => {19/(np.pi/w):.2f} 个周期")

def winfit(lo,hi):
    sel=(js>=lo)&(js<=hi); j=js[sel]; y=Y2[sel]
    B=np.vstack([np.ones_like(j),np.cos(2*w*j),np.sin(2*w*j)]).T
    sol,res,*_=np.linalg.lstsq(B,y,rcond=None)
    a0,a1,a2=sol; R=np.sqrt(a1*a1+a2*a2)
    rms=np.sqrt(np.mean((B@sol-y)**2))/np.mean(y)
    pk=np.sqrt(max(a0+R,0)); tr=np.sqrt(max(a0-R,0))
    return j.mean(), pk, tr, rms, a0, R, len(j)

print(f"\n{'窗口':>10s} {'j_c':>7s} {'峰P':>11s} {'谷':>10s} {'谷/峰':>7s} {'rms':>9s} {'a0':>11s} {'R':>11s}")
W=[(4,12),(5,13),(6,14),(7,15),(8,16),(9,17),(10,18),(11,19),(12,20),(14,20),(16,20)]
out=[]
for lo,hi in W:
    jc,pk,tr,rms,a0,R,n=winfit(lo,hi)
    print(f"  {lo:2d}-{hi:2d}   {jc:7.2f} {pk:11.5e} {tr:10.4e} {tr/pk:7.4f} {rms:9.2e} {a0:11.5e} {R:11.5e}")
    out.append((jc,pk,tr))
O=np.array(out)

print("\n[对数峰 -> a]   ln P = ln P_inf - a/j  （线性）")
for tag,sel in (("全部 11 窗",slice(None)),("只用 5 窗以上的宽窗",None)):
    if sel is None:
        m=np.array([ (o[0]>7) for o in out]); X=O[m]
    else: X=O
    B=np.vstack([np.ones(len(X)), -1.0/X[:,0]]).T
    sol,*_=np.linalg.lstsq(B,np.log(X[:,1]),rcond=None)
    r=np.log(X[:,1])-B@sol
    print(f"    {tag:18s} a={sol[1]:+9.5f}  P_inf={np.exp(sol[0]):.5e}  最大残差={np.abs(r).max():.2e}  rms={np.sqrt(np.mean(r**2)):.2e}")

print("\n[两参数 1/j + 1/j^2]  ln P = ln P_inf - a/j - b/j^2")
B=np.vstack([np.ones(len(O)), -1.0/O[:,0], -1.0/O[:,0]**2]).T
sol,*_=np.linalg.lstsq(B,np.log(O[:,1]),rcond=None)
r=np.log(O[:,1])-B@sol
print(f"    a={sol[1]:+9.5f}  b={sol[2]:+9.5f}  最大残差={np.abs(r).max():.2e}")
print("\n[网格差分：只用相邻窗]")
for i in range(len(O)-1):
    p1,p2=O[i,1],O[i+1,1]; j1,j2=O[i,0],O[i+1,0]
    a_ij=np.log(p2/p1)/((1/j2)-(1/j1))
    print(f"    窗 {j1:5.2f}->{j2:5.2f}:  a={a_ij:+8.4f}")
# -*- coding: utf-8 -*-
import numpy as np, os
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE=r"H:\lean\work\bh_entropy_benchmark"
C=3*np.sqrt(3)/(16*np.sqrt(2*np.pi))
js=np.array([1,2,3,4,5,6,7],float)
N =np.array([0.0987654321,0.0395758486,0.0225657404,0.0150146538,0.0109031625,0.0083771586,0.0066954966])
d2=np.load(os.path.join(HERE,"output","dense_lambda_run.npz"))
A={int(j):complex(r,i) for j,r,i in zip(d2["js"],d2["re"],d2["im"])}
jj=np.arange(1,21,dtype=float); y=np.array([abs(A[int(j)])*j**6 for j in jj])
strip=(1-0.3028/jj-0.0662/jj**2)**2.5
ys=y/strip

# 正确口径的 deficit 表（P_inf 来自三峰自洽拟合）
pk_j=np.array([5.79,10.81,15.89]); pk=np.array([7.4219e-4,8.2569e-4,8.6040e-4])
def fit_one(j,yv):
    X=np.vstack([np.ones(len(j)),-1/j]).T; s,*_=np.linalg.lstsq(X,yv,rcond=None)
    return s[0], s[1]/s[0], np.max(np.abs((X@s)/yv-1))
P0,a0,_=fit_one(pk_j,pk); P1,a1,_=fit_one(pk_j,pk/((1-0.3028/pk_j-0.0662/pk_j**2)**2.5))
print("P_inf(原始)=%.6e  a=%.4f"%(P0,a0))
print("P_inf(剥离)=%.6e  a=%.4f"%(P1,a1))
print("\n峰 deficit（用各自自洽 P_inf）:")
for j,p in zip(pk_j,pk):
    print(f"  j={j:5.2f}: 原始 {1-p/P0:.5f}   剥离后 {1-(p/((1-0.3028/j-0.0662/j**2)**2.5))/P1:.5f}")
mdl=np.array([0.00426,0.00229,0.00157])
print("\n模型（含 c1）deficit:",mdl)
print("模型×系数层:",[f"{m+0.607/j:.5f}" for j,m in zip(pk_j,mdl)])
print("倍数：",[f"{(1-p/P0)/(m+0.607/j):.2f}" for j,p,m in zip(pk_j,pk,mdl)])

fig,ax=plt.subplots(1,2,figsize=(11,4.2))
ax[0].plot(js,N*js**1.5,'o',ms=7,label="measured")
xx=np.linspace(1,8,200)
ax[0].plot(xx,C*(1-0.3028/xx-0.0662/xx**2),'-',lw=1,
   label=r"closed form $\frac{3\sqrt{3}}{16\sqrt{2\pi}}(1-\frac{0.30}{j})$")
ax[0].axhline(C,ls='--',color='c',lw=1,label=r"$0.129560$")
ax[0].set_xlabel("j"); ax[0].set_ylabel(r"$N(j)\,j^{3/2}$"); ax[0].legend(fontsize=8)
ax[0].set_title(r"node norm  $N\propto j^{-3/2}$")
ax[1].semilogy(jj,y,'o-',ms=4,label=r"$|A|j^6$")
ax[1].semilogy(jj,ys,'s-',ms=4,alpha=.7,label="norm removed")
ax[1].set_xlabel("j"); ax[1].legend(fontsize=8)
ax[1].set_title("envelope: before / after removing node norm")
plt.tight_layout(); out=os.path.join(HERE,"output","coeff_norm_layer.png"); plt.savefig(out,dpi=140)
print("\n图:",out)
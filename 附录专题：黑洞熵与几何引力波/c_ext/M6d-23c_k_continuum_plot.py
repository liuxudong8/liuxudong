# -*- coding: utf-8 -*-
import numpy as np, matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams["font.sans-serif"]=["Microsoft YaHei","SimHei","DejaVu Sans"]
plt.rcParams["axes.unicode_minus"]=False
j  = np.array([1,2,3,4,5], float)
s2 = np.array([0.496914,0.841088,1.157071,1.480044,1.807684])
res= np.array([-1.665e-16,-2.220e-16,0.0,2.665e-16,-3.553e-16])
s2 = np.maximum(s2, 1e-300)
fig,ax=plt.subplots(1,3,figsize=(14.5,4.0))
a=ax[0]
a.semilogy(j, np.abs(np.where(res==0, 1e-17, res)),'o-')
a.axhline(2.2e-16,color='r',ls=':',label=r'双精度地板 $2.2\times10^{-16}$')
a.set_xlabel('j'); a.set_ylabel(r'$|\langle k(k+1)\rangle/(\frac{4}{3} j(j+1))-1|$')
a.set_title(r'恒等式 $\langle k(k+1)\rangle=\frac{4}{3} j(j+1)$：机器精度成立'); a.legend(fontsize=9); a.grid(alpha=.3,which='both')

b=ax[1]
b.plot(j,s2,'o-',label=r'$\sigma_k^2$ 实测')
b.plot(j,j/3,'--',label=r'$j/3$')
b.plot(j,0.327*j+0.176,':',label=r'$0.327j+0.176$')
b.set_xlabel('j'); b.set_ylabel(r'$\sigma_k^2$'); b.set_title(r'内面宽度 $\sigma_k^2\simeq j/3$（$\sigma_k\sim\sqrt{j}$）')
b.legend(fontsize=9); b.grid(alpha=.3)

c=ax[2]
c.plot(j,-np.log10(np.exp(-2*np.pi**2*s2)),'o-',label=r'$-\log_{10}e^{-2\pi^2\sigma_k^2}$')
c.plot(j, 2*np.pi**2*j/3/np.log(10),'--',label=r'$\approx 2\pi^2 j/3$')
c.set_xlabel('j'); c.set_ylabel(r'$-\log_{10}$（别名相对修正）')
c.set_title('离散性别名：j=3 已 1e-10，之后每步再乘 1e-3'); c.legend(fontsize=9); c.grid(alpha=.3)
plt.tight_layout(); out=r"H:\lean\work\bh_entropy_benchmark\output\k_continuum.png"
plt.savefig(out,dpi=150); print("saved",out)
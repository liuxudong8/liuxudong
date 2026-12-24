# -*- coding: utf-8 -*-
"""M6d-22b 两顶点图：kappa_2 的 j 依赖 + 内面分布 |v(k5)| 的集中度"""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt, importlib.util, os, sys, itertools
HERE=r"H:\lean\work\bh_entropy_benchmark"; sys.path.insert(0,HERE)
spec=importlib.util.spec_from_file_location("m22", os.path.join(HERE,"c_ext","M6d-22_two_vertex.py"))
m22=importlib.util.module_from_spec(spec); spec.loader.exec_module(m22)

d=np.load(os.path.join(HERE,"output","two_vertex.npz"))
js=np.array(d['j']); k2=d['k2']; k2n=d['k2n']; share=d['share']

fig,ax=plt.subplots(1,2,figsize=(11,4.2))
a=ax[0]
a.plot(js,np.abs(k2),'o-',label=r'$|A_2/A_1^2|$  (粘合 $v^2$)')
a.plot(js,k2n,'s--',label=r'$\sum|v|^2/|A_1|^2$  (粘合 $|v|^2$)')
a.plot(js,np.abs(d['k2h']),'^:',color='C3',label=r'归一化基约定 $|A_2^\wedge/A_1^\wedge{}^2|$')
a.set_yscale("log"); a.axhline(1.0,color='gray',lw=0.8,ls=':')
a.set_xlabel('j'); a.set_ylabel(r'$\kappa_2$'); a.set_title(r'两顶点的"转移系数"：纯净数，但随 j 大幅摆动')
a.legend(fontsize=9); a.grid(alpha=.3)

b=ax[1]
for j,c in zip([1,2,3],['C0','C1','C2']):
    r=m22.two_vertex(int(j),verbose=False)
    ks=sorted(r['v']); vv=np.array([abs(r['v'][k]) for k in ks])
    b.plot(ks, vv**2/vv.dot(vv), 'o-', color=c, label=f'j={j}  (max={ (vv**2).max()/vv.dot(vv):.2f})')
b.set_xlabel(r'内面标签 $k_5$'); b.set_ylabel(r'$|v(k_5)|^2/\sum|v|^2$')
b.set_title('内面求和没有单一主导分量（除 j=1）'); b.legend(fontsize=9); b.grid(alpha=.3)
plt.tight_layout(); out=os.path.join(HERE,"output","two_vertex.png")
plt.savefig(out,dpi=150); print("saved",out)
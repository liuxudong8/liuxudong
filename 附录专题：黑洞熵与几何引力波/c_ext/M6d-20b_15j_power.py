# -*- coding: utf-8 -*-
"""测 15j_N 在"全等 k = alpha*j"配置上的幂，看哪一列给出 -9/4"""
import os, numpy as np, importlib.util
HERE=r"H:\lean\work\bh_entropy_benchmark"
def load(n,f):
    s=importlib.util.spec_from_file_location(n,os.path.join(HERE,f))
    m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
eng=load("eng","wigxjpf_engine.py"); fj=eng.EDGES
JMAX=40
alphas=[0.6,0.8,1.0,1.2,1.4]
cols={}
for al in alphas:
    ys=[]; jj=[]
    for j in range(2,JMAX+1):
        k=al*j
        if abs(k-round(k))>1e-9: continue
        k=round(k)
        if k>2*j: continue
        v=eng.n15({e:float(j) for e in fj}, {a:float(k) for a in range(1,6)})
        if v==0: continue
        jj.append(j); ys.append(abs(v))
    jj=np.array(jj,float); ys=np.array(ys)
    p=np.polyfit(np.log(jj),np.log(ys),1)[0]
    col=ys*jj**-p
    print(f"alpha={al}: 点 {len(jj)}  log斜率达到 j<= {JMAX}: {p:+.4f}   末5点 |15j|*j^{abs(p):.2f}={np.array2string(col[-5:],precision=3)}")
    cols[al]=(jj,ys)
print()
# 分窗口的斜率，看是否收敛
for al in alphas:
    jj,ys=cols[al]
    s=[f"{(al,lo)}:{np.polyfit(np.log(jj[jj>=lo]),np.log(ys[jj>=lo]),1)[0]:+.3f}" for lo in (2,5,10,20)]
    print(" ".join(s))
# -*- coding: utf-8 -*-
"""
M7c-47  ω 处判据的整体退化：价数条件 与 cusp 同余 的关系
        在 z=ω 处，整条胶合方程退化为整数同余：
          边类：价数 ≡ 0 (mod 6)
          cusp：Σa ≡ 0 (mod 6)
        样本：全部 1 尖点、T≤6 的可定向普查流形
"""
import numpy as np, snappy
from collections import defaultdict, Counter

EDGES=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX={e:i for i,e in enumerate(EDGES)}
OM=np.exp(1j*np.pi/3); TWO_PI_I=2j*np.pi

class UF:
    def __init__(s,n): s.p=list(range(n))
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        ra,rb=s.f(a),s.f(b)
        if ra!=rb: s.p[rb]=ra

def glue(M):
    gd=M._get_tetrahedra_gluing_data(); T=len(gd); fm={}
    for t in range(T):
        adj,gl=gd[t][0],gd[t][1]
        for f in range(4):
            fm[(t,f)]=(int(adj[f]),int(gl[f][f]),{a:int(gl[f][a]) for a in range(4) if a!=f})
    return fm,T

def edge_valences(fm,T):
    uf=UF(6*T)
    for t in range(T):
        for f in range(4):
            t2,f2,img=fm[(t,f)]
            for a in range(4):
                if a==f: continue
                for b in range(a+1,4):
                    if b==f: continue
                    uf.u(6*t+EIDX[(a,b)],6*t2+EIDX[tuple(sorted((img[a],img[b])))])
    d=defaultdict(int)
    for i in range(6*T): d[uf.f(i)]+=1
    return sorted(d.values())

def cusp_mod6(M):
    G=[list(r) for r in M.gluing_equations(form='log')]
    T=M.num_tetrahedra(); nc=M.num_cusps()
    rows=G[-2*nc:]
    return [int(sum(int(x) for x in r))%6 for r in rows]

def anchors(maxT=6):
    out=[]
    for i in range(4000):
        try: M=snappy.OrientableCuspedCensus[i]
        except IndexError: break
        if M.num_cusps()==1 and M.num_tetrahedra()<=maxT: out.append(M)
    return out

print("="*84)
print("[A] 1 尖点、T≤6 的全部可定向普查流形：价数 与 cusp 同余")
print("="*84)
print("  %-7s %-3s %-22s %-14s %s"%("名称","T","边类价数","Σa mod 6","价数全≡0?"))
ms=anchors(6)
print("  样本量 %d"%len(ms))
data=[]
for M in ms:
    fm,T=glue(M); v=edge_valences(fm,T); c=cusp_mod6(M)
    allv6=all(x%6==0 for x in v)
    allc0=all(x==0 for x in c)
    data.append((M.name(),T,v,c,allv6,allc0))
    print("  %-7s %-3d %-22s %-14s %s"%(M.name(),T,str(v),str(c),
          ("是" if allv6 else "否")+("" if (allv6==allc0 or not allv6) else "  <<< 反例")))

print()
print("[B] 蕴含关系检验：价数全 ≡0 (mod 6)  是否  蕴含  Σa ≡0 (mod 6)")
a=b=c=d=0
for nm,T,v,cc,allv6,allc0 in data:
    if allv6 and allc0: a+=1
    elif allv6 and not allc0: b+=1   # 反例
    elif (not allv6) and allc0: c+=1
    else: d+=1
print("    价数全6 & cusp全0 : %d"%a)
print("    价数全6 & cusp非0 : %d   <-- 反例（若有，蕴含不成立）"%b)
print("    价数非全6 & cusp全0: %d"%c)
print("    价数非全6 & cusp非0: %d"%d)
print()
print("    读法：价数条件是 ω 处边方程的全部内容；cusp 同余是周线的内容。")
print("    若反例数 b = 0，则「48 个 (6,6) 在 ω 处完备」由价数构造直接给出。")
print()
print("[C] 我们族的对象落在哪一格")
print("    (6,6) 族 = 两个边类、价数各 6、1 尖点、T=2。")
print("    这类对象在普查里只有：", [nm for nm,T,v,cc,x,y in data if T==2 and v==[6,6]])
for nm,T,v,cc,x,y in data:
    if T==2 and v==[6,6]:
        print("      %-7s 价数 %s  Σa mod6 = %s"%(nm,v,cc))

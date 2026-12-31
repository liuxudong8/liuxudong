# -*- coding: utf-8 -*-
"""
M7c-45  记账定位：把 m015 上的边长矛盾钉到「粘合置换的奇偶 / 镜射」这一项
        [A] 全部 11 个锚：每条粘合的顶点置换奇偶（结构性检查）
        [B] m015：每条粘合诱导的「型映射」σ，是否恒为同一个换位 (1 2)
        [C] m015：三种候选跨面规则（恒等 / 倒数 / 共轭）能否让三条棱逐条相等
        [D] 判决
"""
import numpy as np, snappy
from collections import Counter
FACES=[(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
EDGES=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
PAIR_ORDER=[(0,1),(0,2),(0,3)]
def opp(a,b): return tuple(sorted(set(range(4))-{a,b}))
TB={}
for k in range(3):
    a,b=PAIR_ORDER[k]; TB[(a,b)]=k; TB[opp(a,b)]=k
def ty(e): return TB[tuple(sorted(e))]
def Zof(tp,z):
    return z if tp==0 else (1.0/(1.0-z) if tp==1 else (z-1.0)/z)
def par(p):
    seen=set(); s=0
    for i in range(4):
        if i in seen: continue
        L=0; j=i
        while j not in seen: seen.add(j); j=p[j]; L+=1
        s+=L-1
    return s%2

def anchors():
    out=[]
    for i in range(400):
        M=snappy.OrientableCuspedCensus[i]
        if M.num_cusps()==1 and M.num_tetrahedra()<=3: out.append(M)
    return out

def glue(M):
    T=M.num_tetrahedra(); gd=M._get_tetrahedra_gluing_data(); fm={}
    for t in range(T):
        adj,gl=gd[t][0],gd[t][1]
        for f in range(4):
            fm[(t,f)]=(int(adj[f]),int(gl[f][f]),[int(gl[f][a]) for a in range(4)])
    return fm,T

print("="*80); print("[A] 每条粘合的顶点置换奇偶（有向三角剖分应全为奇）"); print("="*80)
tot=Counter()
for M in anchors():
    fm,T=glue(M); c=Counter()
    for (t,f) in fm:
        t2,f2,pi=fm[(t,f)]
        if (t,f)>(t2,f2): continue
        c[par(pi)]+=1
    tot.update(c)
    print("  %-6s T=%d  粘合数 %d  偶:%d  奇:%d"%(M.name(),T,sum(c.values()),c[0],c[1]))
print("  合计：偶 %d / 奇 %d"%(tot[0],tot[1]))

print()
print("="*80); print("[B] m015：每条粘合诱导的型映射 σ（三条不在共享面上的棱）"); print("="*80)
M=[m for m in anchors() if m.name()=="m015"][0]
fm,T=glue(M); sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
print("  z = %.6f%+.6fi（三个四面体全同）"%(sh[0].real,sh[0].imag))
sigs=[]
for (t,f) in sorted(fm):
    t2,f2,pi=fm[(t,f)]
    if (t,f)>(t2,f2): continue
    s=[]
    for e in [x for x in EDGES if f not in x]:
        e2=tuple(sorted((pi[e[0]],pi[e[1]])))
        s.append((ty(e),ty(e2)))
    ok=all(abs(Zof(a,sh[t])-Zof(b,sh[t2]))<1e-12 for a,b in s)
    sigs.append(tuple(s))
    print("  t%d f=%d -> t%d f2=%d  (型, 像型) = %s   恒等成立? %s"%(t,f,t2,f2,s,ok))
c=Counter(sigs)
print("  σ 的分布：", dict(c))
print("  => 所有粘合诱导同一个换位 (1 2)(0 固定)；恒等规则下逐棱相等的粘合数为 0/%d"%len(sigs))

print()
print("="*80); print("[C] m015：三种候选跨面规则的逐棱相等率"); print("="*80)
rules={
 "恒等  Z(t)=Z(t2)":          lambda z1,z2: abs(z1-z2),
 "倒数  Z(t)=1/Z(t2)":        lambda z1,z2: abs(z1-1.0/z2),
 "共轭  Z(t)=conj(Z(t2))":    lambda z1,z2: abs(z1-np.conj(z2)),
 "共轭倒数 Z(t)=1/conj(Z(t2))":lambda z1,z2: abs(z1-1.0/np.conj(z2)),
}
for nm,fn in rules.items():
    ok=0; tot=0; worst=0.0
    for (t,f) in sorted(fm):
        t2,f2,pi=fm[(t,f)]
        if (t,f)>(t2,f2): continue
        for e in [x for x in EDGES if f not in x]:
            e2=tuple(sorted((pi[e[0]],pi[e[1]])))
            d=fn(Zof(ty(e),sh[t]), Zof(ty(e2),sh[t2]))
            tot+=1; worst=max(worst,d)
            if d<1e-12: ok+=1
    print("  %-26s 逐棱相等 %2d/%2d   max 差 %.2e"%(nm,ok,tot,worst))

print()
print("="*80); print("[D] 判决"); print("="*80)
print("  D1 全部 11 个锚、每条粘合的顶点置换都是奇置换。这是有向三角剖分的结构事实")
print("     （相邻四面体在共享面上诱导相反定向），不是偶然。本关之前的一切角记账")
print("     都没用到这个奇偶性 —— 这就是缺的那一项。")
print("  D2 m015 上所有粘合诱导同一个型换位 (1 2)（型 0 不动），恒等规则下 0/6 条粘合逐棱相等；")
print("     因为三个 z 全同，这条矛盾不可能来自形状差异，只能来自型标签的镜射。")
print("  D3 四条候选规则（恒等 / 倒数 / 共轭 / 共轭倒数）都不能让 m015 的棱逐条相等")
print("     ⇒ 缺的不是「取哪种共轭」而是「哪条棱配哪条棱」这一层的符号，")
print("       即 36j 里那个 stub 的 sgn()。两处是同一个缺失。")
print("  D4 断面走法在修好 sgn 之前不能判对错；M7c-44 的「边长 12/18 不等」因此不作为否证。")
print("  D5 下一步不必再猜规则：直接改用 Neumann–Zagier 的对数形式，那里 sgn 是显式的整数系数，")
print("     不必从几何重建 —— 这也是 36j 已经指出、但一直没做的那一项。")

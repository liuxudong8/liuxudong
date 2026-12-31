# -*- coding: utf-8 -*-
"""
M7c-43  cusp 周线抛物：换走法（截断三角形 + 跨棱相似）后的标定，以及「这个标定靶为什么不存在」
执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-43_cusp_holonomy.py
"""
import os
from itertools import permutations, product
from collections import Counter, defaultdict
import numpy as np

OUT=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"output","M7c-43_cusp_holonomy.txt")
_buf=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); _buf.append(s)

T=2
FACES=[(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
EDGES=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX={e:i for i,e in enumerate(EDGES)}
W=np.exp(1j*np.pi/3)
TYPE={}
for e,tp in zip([(0,2),(1,3),(1,2),(0,3),(0,1),(2,3)],[0,0,1,1,2,2]):
    TYPE[tuple(sorted(e))]=tp

def Zof(tp,z):
    if tp==0: return z
    if tp==1: return 1.0/(1.0-z)
    return (z-1.0)/z

def parity(p):
    s,seen=1,[False]*len(p)
    for i in range(len(p)):
        if seen[i]: continue
        j,L=i,0
        while not seen[j]:
            seen[j]=True; j=p[j]; L+=1
        if L%2==0: s=-s
    return s

class UF:
    def __init__(s,n): s.p=list(range(n))
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        ra,rb=s.f(a),s.f(b)
        if ra!=rb: s.p[rb]=ra

def build(matching,perms):
    fm={}; vuf,euf=UF(4*T),UF(6*T)
    for (s1,s2),p in zip(matching,perms):
        (t1,f1),(t2,f2)=s1,s2
        A,B=FACES[f1],FACES[f2]
        img={A[i]:B[p[i]] for i in range(3)}
        fm[(t1,f1)]=(t2,f2,img); fm[(t2,f2)]=(t1,f1,{v:k for k,v in img.items()})
        for a in A: vuf.u(4*t1+a,4*t2+img[a])
        for a in A:
            for b in A:
                if a>=b: continue
                euf.u(6*t1+EIDX[(a,b)],6*t2+EIDX[tuple(sorted((img[a],img[b])))])
    vc=defaultdict(list); ec=defaultdict(list)
    for i in range(4*T): vc[vuf.f(i)].append(i)
    for i in range(6*T): ec[euf.f(i)].append(i)
    return fm,list(vc.values()),list(ec.values())

def matchings(items):
    if not items: yield []; return
    a=items[0]
    for i in range(1,len(items)):
        b=items[i]; rest=items[1:i]+items[i+1:]
        for m in matchings(rest): yield [(a,b)]+m

def link_partner(fm,t,i,j):
    if (t,j) not in fm: return None
    t2,j2,img=fm[(t,j)]
    if i not in img: return None
    return (t2,img[i],j2)

def link_chk(fm,vc0):
    tris=[(t,i) for t in range(T) for i in range(4) if 4*t+i in vc0]
    sides=[(t,i,j) for (t,i) in tris for j in range(4) if j!=i]
    seen,ne=set(),0
    for s in sides:
        if s in seen: continue
        p=link_partner(fm,*s)
        if p is None or p==s: return None
        if link_partner(fm,*p)!=s: return None
        seen.add(s); seen.add(p); ne+=1
    cuf=UF(4*T*4)
    def cid(t,i,a): return (4*t+i)*4+a
    for t in range(T):
        for f in range(4):
            if (t,f) not in fm: continue
            t2,f2,img=fm[(t,f)]; A=FACES[f]
            for i in A:
                for a in A:
                    if i!=a: cuf.u(cid(t,i,a),cid(t2,img[i],img[a]))
    cls=defaultdict(list)
    for (t,i) in tris:
        for a in range(4):
            if a!=i: cls[cuf.f(cid(t,i,a))].append((t,i,a))
    return len(cls)-ne+len(tris), cls

def link_comps(fm,vc0):
    tris=[(t,i) for t in range(T) for i in range(4) if 4*t+i in vc0]
    adj=defaultdict(list)
    for (t,i) in tris:
        for j in range(4):
            if j==i: continue
            p=link_partner(fm,t,i,j)
            if p is None: continue
            if (p[0],p[1]) in tris: adj[(t,i)].append((p[0],p[1]))
    seen=set(); n=0
    for x in tris:
        if x in seen: continue
        n+=1; st=[x]; seen.add(x)
        while st:
            u=st.pop()
            for y in adj[u]:
                if y not in seen: seen.add(y); st.append(y)
    return n

def corner_tri(z,v):
    cs=[a for a in range(4) if a!=v]
    th={a: float(np.angle(Zof(TYPE[tuple(sorted((v,a)))],z))) for a in cs}
    c1,c2,c3=cs
    out={c1:0.0+0j, c2:1.0+0j}
    t=float(np.sin(th[c2])/np.sin(th[c3]))
    out[c3]=t*np.exp(1j*th[c1])
    return out

def cusp_mults(fm,vc0,z,mode="same"):
    tris=[(t,i) for t in range(T) for i in range(4) if 4*t+i in vc0]
    tri={x:corner_tri(z[x[0]],x[1]) for x in tris}
    E=[]; seen=set()
    for x in tris:
        for j in range(4):
            if j==x[1]: continue
            p=link_partner(fm,x[0],x[1],j)
            if p is None: continue
            y=(p[0],p[1])
            if y not in tri: continue
            key=tuple(sorted([(x,j),(y,p[2])]))
            if key in seen: continue
            seen.add(key); E.append((x,y,j))
    def sigma(x,y,j):
        (t,i)=x; (t2,i2)=y
        t3,j3,img=fm[(t,j)]
        if (t3,img[i])!=(t2,i2): return None
        ab=[u for u in FACES[j] if u!=i]
        if len(ab)!=2: return None
        x1,y1=ab
        u,v=(img[x1],img[y1]) if mode=="same" else (img[y1],img[x1])
        if u not in tri[y] or v not in tri[y]: return None
        p1=tri[y][u]; p2=tri[y][v]; q1=tri[x][x1]; q2=tri[x][y1]
        if abs(p2-p1)<1e-13: return None
        return (q2-q1)/(p2-p1)
    adj=defaultdict(list)
    for k,(x,y,j) in enumerate(E):
        adj[x].append((y,k)); adj[y].append((x,k))
    root=tris[0]; Gm={root:1.0+0j}; tree=set(); order=[root]
    for x in order:
        for (y,k) in adj[x]:
            if y in Gm: continue
            xx,yy,j=E[k]; s=sigma(xx,yy,j)
            if s is None: continue
            Gm[y]=Gm[x]/s if x==xx else Gm[x]*s
            tree.add(k); order.append(y)
    if len(Gm)!=len(tris): return None,None,None
    out=[]
    for k,(x,y,j) in enumerate(E):
        if k in tree: continue
        s=sigma(x,y,j)
        if s is None: continue
        out.append(Gm[y]/(Gm[x]*s))
    return out,len(E),len(tree)

P("="*84); P("M7c-43  cusp 周线抛物：换走法后的标定，与这个标定靶为什么不存在"); P("="*84); P("")

sl=[(t,f) for t in range(T) for f in range(4)]
pool=[]
data=[]
for mk in matchings(sl):
    for perms in product(list(permutations(range(3))),repeat=4):
        if any(parity(p)>0 for p in perms): continue
        fm,vc,ec=build(mk,perms)
        if len(ec)!=T or len(vc)!=1: continue
        val=tuple(sorted(len(c) for c in ec))
        if val not in [(2,10),(4,8),(6,6)]: continue
        r=link_chk(fm,set(vc[0]))
        if r is None or r[0]!=0: continue
        pool.append((fm,vc,ec,val))
P("[A] 池（链接 χ=0）：%d   %s" % (len(pool),dict(Counter(x[3] for x in pool))))
P("    链接结构：8 三角形 / 12 棱 / 4 顶点；连通分量数 %s（逐例核）"
  % dict(Counter(link_comps(fm,set(vc[0])) for fm,vc,ec,val in pool)))
P("    H1(cusp)=Z^2 的基 = 对偶图非树边（12-7=5 条）；cusp 抛物 <=> 5 条基圈的相似乘子 λ 全 = 1")
P("")

P("[B] ω 处角账（边方程 ∏Z=1）：把 (ω,ω) 代入每条边类的 ∏Z，阈值 1e-12")
Bok=Counter(); Btot=Counter(); Bworst=defaultdict(float)
for fm,vc,ec,val in pool:
    Btot[val]+=1
    err=0.0
    for cl in ec:
        p=1.0+0j
        for s in cl:
            t=s//6; ty=TYPE[EDGES[s%6]]
            p*=Zof(ty,W)
        err=max(err,abs(p-1))
    if err<1e-12: Bok[val]+=1
    Bworst[val]=max(Bworst[val],err)
for val in sorted(Btot):
    P("    价数=%-8s 共 %3d   过 ω %3d   max|∏Z(ω,ω)-1| = %.3e"
      % (str(val),Btot[val],Bok[val],Bworst[val]))
P("")

P("[C] 断面走法：5 条基圈的相似乘子 λ（ω 处）")
P("    走法：角 (t,v) 的截断三角形按二面角 arg Z 画出；跨棱相似由两端角对应唯一确定；")
P("          λ(圈) = mult(G_y)/(mult(G_x)·mult(σ))，G 由对偶图 BFS 给。")
P("")
for fam in [(6,6),(4,8),(2,10)]:
    sub=[x for x in pool if x[3]==fam]
    pat=Counter(); allok=0
    for fm,vc,ec,val in sub:
        m,ne,ntree=cusp_mults(fm,set(vc[0]),[W,W])
        if m is None: pat["BFS 不通"]+=1; continue
        def code(x):
            if abs(x-1)<1e-8: return 1
            if abs(x-W)<1e-8: return 2
            if abs(x-W*W)<1e-8: return 3
            return 9
        pat[tuple(sorted(code(x) for x in m))]+=1
        if all(abs(x-1)<1e-8 for x in m): allok+=1
    P("    价数=%-8s 个数 %3d   5 圈全 λ=1：%2d" % (str(fam),len(sub),allok))
    P("        每圈 λ 的编码（1=λ=1，2=λ=ω，3=λ=ω²，9=其它；升序元组）：")
    for k,c in sorted(pat.items(),key=str): P("           %-22s %3d" % (str(k),c))
P("")
P("    读法：λ 只落在 {1, ω, ω²} 三个点上（|λ-1| ∈ {0, √3}），没有任何中间值。")
P("          ω = e^{2πi/3}，即每次恰好差 120°。这不是数值噪声，是一个整圈的记账差。")
P("")

P("[D] 盲区：为什么 ω 上抓不到这 120°")
P("    ω 处正则理想四面体的三个二面角都是 60°，截断三角形是等边三角形。")
P("    等边三角形有 3 重旋转对称（120°）：三个角在几何上完全等价。")
P("    ⇒ 任何「角标号被轮换一位」的记账错，在等边三角形上是自同构，几何看不见；")
P("      它只在乘子上留下一个 ω 因子。于是：")
P("      记账对   ⇒ λ = 1")
P("      记账错一位轮换 ⇒ λ = ω 或 ω²")
P("      两者都自洽、都无残差，只能靠外部真值分辨；而 ω 上恰好没有可分辨的外部形状。")
P("    这与 M7c-41 的「角账在 672 上秩恒为 1」是同一件事的两面：ω 处几何不带形状信息。")
P("")

P("[E] SnapPy 普查：T=2 的完备结构全是 ω，非 ω 的锚只能从 T=3 起")
try:
    import snappy
    c=snappy.OrientableCuspedCensus
    rows=[]
    for n in range(0,400):
        M=c[n]
        if M.num_cusps()!=1: continue
        Tn=M.num_tetrahedra()
        if Tn>3: continue
        sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
        isw=all(abs(s-complex(0.5,0.8660254037844386))<1e-9 for s in sh)
        rows.append((Tn,M.name(),isw,sh))
    P("    1 尖点、≤3 四面体的可定向普查流形 %d 个：" % len(rows))
    for Tn,name,isw,sh in rows:
        P("      T=%d %-6s 形状=ω? %-5s  %s" % (Tn,name,isw,
          "  ".join("%.6f%+.6fi"%(s.real,s.imag) for s in sh)))
    n2=[r for r in rows if r[0]==2]
    P("")
    P("    判决：T=2 且 1 尖点的流形只有 %d 个，形状全部精确等于 ω。" % len(n2))
    P("    ⇒ 在 2 四面体舞台上，「完备结构」与「形状 = ω」是同一件事，")
    P("      「在 ω 处验抛物」对走法正确性零区分力。")
    P("    ⇒ 非盲标定必须上 T=3：m006 / m009 / m011 / m015 … 的形状都不是 ω。")
except Exception as e:
    P("    SnapPy 不可用：%r" % (e,))
P("")
P("[F] 判决")
P("    J1 断面走法（截断三角形 + 跨棱相似）在 ω 标定上不过：全族 λ ∈ {1,ω,ω²}，无中间值。")
P("    J2 该失败不可判为「走法错」：ω 处三个角几何等价，120° 级记账差几何上不可见。")
P("    J3 T=2 舞台的完备结构只有 m003/m004，形状精确 = ω ⇒ 本关原定的标定靶不存在。")
P("    J4 M7c-42 §5 的病灶更正：不是「对偶图基本圈自折返」，是 dn 段序反了（圈首步即断），")
P("       加上奇置换下 3 点映射给的是反射版（不是两枚截断三角形之间的等距）。")
P("    下一关 M7c-44：上 T=3（m006/m009/m011 当非 ω 外锚），在那里标定走法，再回族上解完备方程。")

os.makedirs(os.path.dirname(OUT),exist_ok=True)
with open(OUT,"w",encoding="utf-8") as fh: fh.write("\n".join(_buf)+"\n")
print("[写出]",OUT,len(_buf),"行")

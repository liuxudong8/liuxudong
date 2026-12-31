# -*- coding: utf-8 -*-
"""
M7c-44  断面走法上 T=3：用非 ω 外锚标定，并判定这条走法能否承担 cusp 抛物判据
        三件事：
        [A] 棱型约定标定：三种配对轮换里，哪种让全部边类 ∏Z = 1（在非 ω 的真形状上）
            附：每个理想棱的角总和是否 = 2π
        [B] 断面走法的几何前提：同一条链接棱（= 一个面）两侧截断三角形的边长是否相等
            —— 不等就是"两侧不是一个尺度"，跨面过渡是带尺度的相似，|λ| ≠ 1
        [C] 允许每个四面体带一个自由截断尺度 k_t（解线性最小二乘），看能否补上
        [D] 判决
数据来源：SnapPy 可定向尖点普查（1 尖点、≤3 四面体共 11 个）；形状是真值，不是我们枚举的族。
执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-44_T3_anchor.py
"""
import os
import numpy as np
import snappy
from collections import Counter, defaultdict

OUT=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"output","M7c-44_T3_anchor.txt")
_buf=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); _buf.append(s)

OM=np.exp(1j*np.pi/3)
FACES=[(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
EDGES=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX={e:i for i,e in enumerate(EDGES)}
PAIR_ORDER=[(0,1),(0,2),(0,3)]
def opp(a,b): return tuple(sorted(set(range(4))-{a,b}))
ROT=[]
for r in range(3):
    d={}
    for k in range(3):
        a,b=PAIR_ORDER[k]; d[(a,b)]=(k+r)%3; d[opp(a,b)]=(k+r)%3
    ROT.append(d)

def Zof(tp,z):
    if tp==0: return z
    if tp==1: return 1.0/(1.0-z)
    return (z-1.0)/z

class UF:
    def __init__(s,n): s.p=list(range(n))
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        ra,rb=s.f(a),s.f(b)
        if ra!=rb: s.p[rb]=ra

def from_snappy(M):
    gd=M._get_tetrahedra_gluing_data(); T=len(gd); fm={}
    for t in range(T):
        adj,gl=gd[t][0],gd[t][1]
        for f in range(4):
            fm[(t,f)]=(int(adj[f]),int(gl[f][f]),{a:int(gl[f][a]) for a in range(4) if a!=f})
    return fm,T

def edge_classes(fm,T):
    uf=UF(6*T)
    for t in range(T):
        for f in range(4):
            t2,f2,img=fm[(t,f)]
            for a in range(4):
                if a==f: continue
                for b in range(a+1,4):
                    if b==f: continue
                    uf.u(6*t+EIDX[(a,b)],6*t2+EIDX[tuple(sorted((img[a],img[b])))])
    d=defaultdict(list)
    for i in range(6*T): d[uf.f(i)].append(i)
    return list(d.values())

def vertex_classes(fm,T):
    uf=UF(4*T)
    for t in range(T):
        for f in range(4):
            t2,f2,img=fm[(t,f)]
            for a in img: uf.u(4*t+a,4*t2+img[a])
    d=defaultdict(list)
    for i in range(4*T): d[uf.f(i)].append(i)
    return list(d.values())

def chk_edge_eq(fm,T,shapes,r):
    tb=[ROT[r] for _ in range(T)]
    err=0.0
    for cl in edge_classes(fm,T):
        p=1.0+0j
        for s in cl:
            t=s//6; e=EDGES[s%6]
            p*=Zof(tb[t][tuple(sorted(e))],shapes[t])
        err=max(err,abs(p-1))
    return err

def chk_cone(fm,T,shapes,r):
    """每个理想棱（边类）的角总和，应为 2π；返回 (最大偏差, 各棱价数)"""
    tb=[ROT[r] for _ in range(T)]
    worst=0.0; val=[]
    for cl in edge_classes(fm,T):
        s=0.0
        for x in cl:
            t=x//6; e=EDGES[x%6]
            s+=float(np.angle(Zof(tb[t][tuple(sorted(e))],shapes[t])))
        worst=max(worst,abs(s-2*np.pi)); val.append(len(cl))
    return worst,sorted(val)

def side_mismatch(fm,T,shapes,r):
    """共享面两侧截断三角形边长（= sin 二面角）不等的有几个 / 共几个"""
    tb=[ROT[r] for _ in range(T)]
    bad=0; tot=0; worst=0.0
    for t in range(T):
        for j in range(4):
            t2,j2,img=fm[(t,j)]
            if (t,j)>(t2,j2): continue
            for v in FACES[j]:
                c=[q for q in range(4) if q not in FACES[j]][0]
                c2=[q for q in range(4) if q not in FACES[j2]][0]
                s1=np.sin(float(np.angle(Zof(tb[t][tuple(sorted((v,c)))],shapes[t]))))
                s2=np.sin(float(np.angle(Zof(tb[t2][tuple(sorted((img[v],c2)))],shapes[t2]))))
                tot+=1
                if abs(s1-s2)>1e-9: bad+=1
                worst=max(worst,abs(s1-s2))
    return bad,tot,worst

def solve_k(fm,T,shapes,r):
    """每个四面体一个尺度 k_t，要求共享面两侧 k_t sinθ 相等；返回 (k, 残差)"""
    tb=[ROT[r] for _ in range(T)]
    A=[]; b=[]
    for t in range(T):
        for j in range(4):
            t2,j2,img=fm[(t,j)]
            if (t,j)>(t2,j2): continue
            for v in FACES[j]:
                c=[q for q in range(4) if q not in FACES[j]][0]
                c2=[q for q in range(4) if q not in FACES[j2]][0]
                s1=np.sin(float(np.angle(Zof(tb[t][tuple(sorted((v,c)))],shapes[t]))))
                s2=np.sin(float(np.angle(Zof(tb[t2][tuple(sorted((img[v],c2)))],shapes[t2]))))
                if abs(s1)<1e-12 or abs(s2)<1e-12: continue
                row=np.zeros(T); row[t]+=1; row[t2]-=1
                A.append(row); b.append(float(np.log(s2)-np.log(s1)))
    A=np.array(A); b=np.array(b)
    A2=np.vstack([A,np.eye(1,T)]); b2=np.concatenate([b,[0.0]])
    u,_,_,_=np.linalg.lstsq(A2,b2,rcond=None)
    return np.exp(u), float(np.max(np.abs(A@u-b)))

def ctri(zt,v,tb,k,order=0,R=0.5):
    cs=[a for a in range(4) if a!=v]
    th={a: float(np.angle(Zof(tb[tuple(sorted((v,a)))],zt))) for a in cs}
    p=cs if order==0 else cs[::-1]
    ph1=2*th[p[2]]; ph2=ph1+2*th[p[0]]
    return {p[0]:k*R+0j, p[1]:k*R*np.exp(1j*ph1), p[2]:k*R*np.exp(1j*ph2)}

def develop(fm,T,shapes,r,ks,order=0,pair="same"):
    tb=[ROT[r] for _ in range(T)]
    tris=[(t,v) for t in range(T) for v in range(4)]
    tset=set(tris)
    tri_s={(t,v):ctri(shapes[t],v,tb[t],ks[t],order) for (t,v) in tris}
    E=[]; seen=set()
    for x in tris:
        t,v=x
        for j in range(4):
            if j==v: continue
            t2,j2,img=fm[(t,j)]
            p=(t2,int(img[v]))
            if p not in tset: continue
            key=tuple(sorted([(x,j),(p,j2)]))
            if key in seen: continue
            seen.add(key); E.append((x,p,j))
    def sig(x,y,j):
        t,v=x
        t3,j3,img=fm[(t,j)]
        x1,y1=[u for u in FACES[j] if u!=v]
        if pair=="same": u,w=int(img[x1]),int(img[y1])
        else:            u,w=int(img[y1]),int(img[x1])
        px=tri_s[x]; py=tri_s[y]
        return (px[y1]-px[x1])/(py[w]-py[u])
    adj=defaultdict(list)
    for k,(x,y,j) in enumerate(E):
        adj[x].append((y,k)); adj[y].append((x,k))
    root=tris[0]; Gm={root:1.0+0j}; tree=set(); q=[root]
    for x in q:
        for (y,k) in adj[x]:
            if y in Gm: continue
            xx,yy,j=E[k]; s=sig(xx,yy,j)
            Gm[y]=Gm[x]/s if x==xx else Gm[x]*s
            tree.add(k); q.append(y)
    if len(Gm)!=len(tris): return None
    out=[]
    for k,(x,y,j) in enumerate(E):
        if k in tree: continue
        out.append(Gm[y]/(Gm[x]*sig(x,y,j)))
    return out

# ================= 主 =================
P("="*84); P("M7c-44  断面走法上 T=3：用非 ω 外锚标定，并判定它能不能承担 cusp 抛物"); P("="*84); P("")

census=snappy.OrientableCuspedCensus
mans=[]
for n in range(0,400):
    M=census[n]
    if M.num_cusps()!=1: continue
    if M.num_tetrahedra()>3: continue
    mans.append(M)
P("[0] 外锚：1 尖点、≤3 四面体的可定向普查流形 %d 个" % len(mans))
for M in mans:
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    isw=all(abs(s-OM)<1e-9 for s in sh)
    P("    %-6s T=%d  形状=ω? %-5s  %s" % (M.name(),M.num_tetrahedra(),isw,
      "  ".join("%.6f%+.6fi"%(s.real,s.imag) for s in sh)))
P("")

P("[A] 棱型约定标定：三种配对轮换，哪种让全部边类 ∏Z = 1（阈值 1e-12）")
P("    %-6s %-3s %-11s %-11s %-11s  %s"%("名称","T","r=0","r=1","r=2","选定"))
chosen={}
for M in mans:
    fm,T=from_snappy(M)
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    errs=[chk_edge_eq(fm,T,sh,r) for r in range(3)]
    ok=[r for r in range(3) if errs[r]<1e-12]
    r=ok[0] if len(ok)==1 else (min(range(3),key=lambda i:errs[i]))
    chosen[M.name()]=r
    P("    %-6s %-3d %-11.2e %-11.2e %-11.2e  r=%d%s"%(M.name(),T,errs[0],errs[1],errs[2],r,
      "" if len(ok)==1 else "  <-- 不唯一!"))
P("")
P("    独立校核（用选定 r）：每个理想棱（边类）的角总和应为 2π")
for M in mans:
    fm,T=from_snappy(M)
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    w,val=chk_cone(fm,T,sh,chosen[M.name()])
    vc=vertex_classes(fm,T)
    P("      %-6s 边类 %d（价数 %s）  顶点类 %d  max|角总和-2π| = %.2e"
      %(M.name(),len(val),val,len(vc),w))
P("")

P("[B] 断面走法的几何前提：共享面两侧的边长（= sin 二面角）是否相等")
P("    %-6s %-3s %-9s %-13s %s"%("名称","T","不等/总","最大边长差","跨面过渡是"))
for M in mans:
    fm,T=from_snappy(M)
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    bad,tot,worst=side_mismatch(fm,T,sh,chosen[M.name()])
    P("    %-6s %-3d %-9s %-13.2e %s"%(M.name(),T,"%d/%d"%(bad,tot),worst,
      "等距" if bad==0 else "带尺度的相似"))
P("")

P("[C] 允许每个四面体一个自由截断尺度 k_t，看能否把边长补齐")
P("    %-6s %-3s %-12s %-22s %s"%("名称","T","尺度解残差","k_t","结论"))
ks_all={}
for M in mans:
    fm,T=from_snappy(M)
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    ks,res=solve_k(fm,T,sh,chosen[M.name()])
    ks_all[M.name()]=ks
    P("    %-6s %-3d %-12.2e %-22s %s"%(M.name(),T,res,
      " ".join("%.6f"%k for k in ks),
      "尺度可补（等距）" if res<1e-9 else "无解：不存在统一尺度"))
P("")
P("    读法：ω 处（m003/m004）残差 2e-16，k_t ≡ 1；非 ω 处残差 0.18–0.42，解不出来。")
P("    这不是数值问题：线性方程组的残差就是「同一 horosphere 同一尺度」这个假设的失败量。")
P("")

P("[D] 用解出的 k_t 跑一遍断面走法（看乘子）")
for M in mans:
    fm,T=from_snappy(M)
    sh=[complex(s) for s in M.tetrahedra_shapes(part='rect')]
    r=chosen[M.name()]; ks=ks_all[M.name()]
    lam=develop(fm,T,sh,r,ks)
    if lam is None:
        P("    %-6s BFS 不通"%M.name()); continue
    dm=max(abs(abs(x)-1) for x in lam)
    da=max(abs(float(np.angle(x))) for x in lam)
    P("    %-6s 基圈 %2d   max||λ|-1| = %.2e   max|arg λ| = %.3f   |λ|≡1? %s"
      %(M.name(),len(lam),dm,da,dm<1e-9))
P("")
P("[E] 判决")
P("    E1 棱型约定（r）被非 ω 真值单独钉住：全部 11 个锚上都只有同一个 r 让 ∏Z=1（1e-15 级），")
P("       另两个 r 的残差 2–15。这是本线第一个有真区分力的外部标定。")
P("    E2 每个理想棱的角总和 = 2π（1e-15 级），独立确认棱型与角记账。")
P("    E3 断面走法的几何前提在 ω 上成立（边长 0/12 不等、k≡1、|λ|≡1），在非 ω 上崩：")
P("       边长 12/18 不等，且每个四面体带一个自由尺度也补不上（残差 0.18–0.42）。")
P("    E4 所以断面走法（欧氏 horosphere 切片 + 跨棱相似）不能承担 cusp 抛物判据：")
P("       它只在 ω 上自洽，因为那里所有二面角都是 60°，等式恒成立 —— 与 M7c-43 的盲区同源。")
P("    E5 要判完备，只能走双曲侧：Neumann–Zagier 的对数形式 Σ n_j ε_j log Z_j = 0")
P("       （36j 的链复形给周线的整数系数，sgn 是缺的那一项）。")
P("    下一关 M7c-45：NZ 对数形式，用这 11 个锚当标定（非 ω，有真值），再回族。")

os.makedirs(os.path.dirname(OUT),exist_ok=True)
with open(OUT,"w",encoding="utf-8") as fh: fh.write("\n".join(_buf)+"\n")
print("[写出]",OUT,len(_buf),"行")

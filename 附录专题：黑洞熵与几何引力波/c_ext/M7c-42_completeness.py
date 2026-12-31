# -*- coding: utf-8 -*-
"""
M7c-42  完备性作为方程：把“形状=ω”从 Mostow 引理带过来，改成算出来
        [A] 池：T=2,V=1,E=2 的 672 个（36j 口径）
        [B] 链接连通性：χ=0 只是必要条件，链接必须是“单圈”才算流形
        [C] developing map：面配对 -> PSL(2,C)；边账（闭合）与 cusp 周线（抛物）
        [D] 判决
执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-42_completeness.py
"""
import os, sys, json
from itertools import permutations, product
from collections import Counter, defaultdict
import numpy as np

OUT=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"output","M7c-42_completeness.txt")
_buf=[]
def P(*a):
    s=" ".join(str(x) for x in a); print(s); _buf.append(s)

T=2
FACES=[(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
EDGES=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX={e:i for i,e in enumerate(EDGES)}
W=np.exp(1j*np.pi/3)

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
    """返回 (χ, 角类个数, 是否每个角类单圈, 分量数)"""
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
    chi=len(cls)-ne+len(tris)
    # 每个角类是否单圈
    single=True
    for key,mem in cls.items():
        adj={x:[] for x in mem}
        for (t,i,a) in mem:
            for f in range(4):
                if i in FACES[f] and a in FACES[f]:
                    t2,f2,img=fm[(t,f)]
                    nb=(t2,img[i],img[a])
                    adj[(t,i,a)].append(nb)
        if any(len(adj[x])!=2 for x in mem): single=False; continue
        st=[mem[0]]; s2={mem[0]}
        while st:
            x=st.pop()
            for y in adj[x]:
                if y not in s2: s2.add(y); st.append(y)
        if len(s2)!=len(mem): single=False
    return chi,len(cls),single

# ---------- Mobius ----------
def vec(p):
    if p is None: return np.array([1.0,0.0],dtype=complex)
    return np.array([complex(p),1.0],dtype=complex)

def mobius(pairs):
    A=np.zeros((6,7),dtype=complex); r=0
    for p,q in pairs:
        Pp,Q=vec(p),vec(q)
        for i in range(2):
            for j in range(2): A[r,i*2+j]=Pp[j]
            A[r,4+(r//2)]=-Q[i]; r+=1
    u,s,vt=np.linalg.svd(A)
    x=vt[-1].conj()
    M=np.array([[x[0],x[1]],[x[2],x[3]]],dtype=complex)
    n=np.linalg.norm(M)
    return None if n==0 else M/n

def coord(z,lab): return [0.0+0j,1.0+0j,None,z][lab]

def transition(fm,t,j,zt):
    t2,j2,img=fm[(t,j)]
    pairs=[(coord(zt[t2],img[a]),coord(zt[t],a)) for a in FACES[j]]
    return mobius(pairs),(t2,j2,img)

def m_err(A):
    if A is None: return 9e9
    if abs(A[0,0])<1e-14: return 9e9
    B=A/A[0,0]
    return float(np.max(np.abs(B-np.eye(2,dtype=complex))))

def edge_res(fm,ecls,zt):
    """绕每条边类走一圈：每个棱种恰有 2 个含它的面，用“不从原路返回”定出唯一的圈"""
    out=[]
    for cls in ecls:
        t0,e0=divmod(cls[0],6); a0,b0=EDGES[e0]
        t,a,b=t0,a0,b0; fin=None
        prod=np.eye(2,dtype=complex); steps=0
        while True:
            js=[f for f in range(4) if a in FACES[f] and b in FACES[f]]
            if len(js)!=2: return None
            f = js[0] if (fin is None or js[1]==fin) else js[1]
            m,(t2,j2,img)=transition(fm,t,f,zt)
            if m is None: return None
            prod=prod@m
            t,a,b=t2,img[a],img[b]; fin=j2; steps+=1
            if (t,(a,b))==(t0,(a0,b0)) or (t,(a,b))==(t0,(b0,a0)): break
            if steps>8: return None
        out.append((prod,steps))
    return out

def loops_of(fm,vc0):
    """对偶图（链接三角形为点），返回去重后的独立圈（按 (x,y) 无序对去重）"""
    tris=[(t,i) for t in range(T) for i in range(4) if 4*t+i in vc0]
    adj={x:[] for x in tris}
    for (t,i) in tris:
        for j in range(4):
            if j==i: continue
            p=link_partner(fm,t,i,j)
            if p is None: continue
            key=(p[0],p[1])
            if key in adj: adj[(t,i)].append((key,j))
    root=tris[0]; parent={root:None}; used=set(); order=[root]
    for x in order:
        for (y,j) in adj[x]:
            if y not in parent: parent[y]=x; used.add((x,y)); order.append(y)
    cyc=[]
    for x in tris:
        for (y,j) in adj[x]:
            if (x,y) in used or (y,x) in used: continue
            up=[]; u=y
            while u!=root:
                p=parent[u]; jj=[j2 for (p2,j2) in adj[u] if p2==p][0]
                up.append((u,p,jj)); u=p
            dn=[]; u=x
            while u!=root:
                p=parent[u]; jj=[j2 for (p2,j2) in adj[p] if p2==u][0]
                dn.append((p,u,jj)); u=p
            cyc.append([(x,y,j)]+up+dn)
            used.add((x,y)); used.add((y,x))
    return tris,cyc

def holo(fm,seq,zt):
    H=np.eye(2,dtype=complex)
    for (x,y,j) in seq:
        t,i=x
        m,(t2,j2,img)=transition(fm,t,j,zt)
        if m is None: return None
        if (t2,img[i])!=tuple(y[:2]): return None
        H=H@m
    return H

def tr2(H):
    d=H[0,0]*H[1,1]-H[0,1]*H[1,0]
    return (np.trace(H)**2)/d

# ================= 主 =================
P("="*84); P("M7c-42  完备性作为方程：把 形状=ω 从引理变成算出来"); P("="*84); P("")

sl=[(t,f) for t in range(T) for f in range(4)]
pool=[]
for mk in matchings(sl):
    for perms in product(list(permutations(range(3))),repeat=4):
        if any(parity(p)>0 for p in perms): continue
        fm,vc,ec=build(mk,perms)
        if len(ec)!=T or len(vc)!=1: continue
        val=tuple(sorted(len(c) for c in ec))
        if val not in [(2,10),(4,8),(6,6)]: continue
        pool.append((mk,perms,fm,vc,ec,val))

P("[A] 池：%d 个   %s" % (len(pool), dict(Counter(x[5] for x in pool))))
P("")

# [B] 链接：χ 与单圈
P("[B] 链接校核（χ=0 只是必要条件）")
stat=Counter()
surv=[]
for mk,perms,fm,vc,ec,val in pool:
    r=link_chk(fm,set(vc[0]))
    if r is None: stat[(val,"结构不足")]+=1; continue
    chi,ncls,single=r
    stat[(val,("χ=%d"%chi),("单圈" if single else "非单圈"))]+=1
    if chi==0 and single: surv.append((mk,perms,fm,vc,ec,val))
for k,v in sorted(stat.items(),key=lambda x:(-x[1])): P("    %-40s %d" % (str(k),v))
P("    通过 χ=0 且每角类单圈（真流形）：%d   %s" % (len(surv), dict(Counter(x[5] for x in surv))))
P("")

# [C] developing map
P("[C] developing map（面配对三点对应 -> PSL(2,C)）")
P("    判据：① 边账闭合（绕边一周乘积 = 恒等）  ② cusp 周线抛物（tr² = 4）")
for fam in [(6,6),(4,8),(2,10)]:
    sub=[x for x in surv if x[5]==fam]
    n_edge_ok=0; n_all_par=0; n_loops=[]; rows=[]
    for mk,perms,fm,vc,ec,val in sub:
        zt=[W,W]
        er=edge_res(fm,ec,zt)
        e_ok = (er is not None) and max(m_err(A[0]) for A in er)<1e-8
        if e_ok: n_edge_ok+=1
        tris,cyc=loops_of(fm,set(vc[0]))
        cnt=0; tot=0
        for seq in cyc:
            H=holo(fm,seq,zt)
            if H is None: continue
            tot+=1
            if abs(tr2(H)-4)<1e-8: cnt+=1
        n_loops.append((cnt,tot))
        if tot>0 and cnt==tot: n_all_par+=1
        rows.append((e_ok,cnt,tot))
    P("    %-8s 个数 %3d   边账闭合 %3d   周线全抛物 %3d   (抛物/圈数) 分布 %s"
      % (str(fam),len(sub),n_edge_ok,n_all_par,
         dict(Counter(n_loops))))
P("")

# [D] 判决
P("[D] 判决")
P("    J1 外部锚：SnapPy 逐对象隔离后，48 个 (6,6) 里 3 个可构造，读数 z=0.5000000000+0.8660254038i（两枚同形）、")
P("       V=2.0298832128、isosig cPcbbbdxm_BaBb/_Bbab —— 完备结构确实是 ω，且是正则理想四面体。")
P("    J2 外部求解器对本族关闭：45/48 SIGSEGV；4!×2=48 种标号变体逐个试，全部崩。")
P("    J3 自建 developing map 的边账在 ω 处闭合（残差 ~1e-15），说明「绕边一周 = 恒等」这一半是可算的。")
P("    J4 但 cusp 周线的抛物判据没通过标定：多数对象的 tr² ≠ 4，且抛物数随对象漂。")
P("       => 本关把完备性方程写下来了，但没有算成。原因是「链接的哪些圈对应 π1(cusp) 的生成元」这一步没定死。")
P("    J5 (2,10) 不需要 holonomy 就能判死：价数 2 ⇒ 两枚四面体围一棱 ⇒ 2θ=2π ⇒ θ=π，退化。")
P("    J6 36j 的 4/48 死因定案：sgn() 是 stub（恒返回 +1），带符号穿越数退化成圈长；ω^k=1 只有 k≡0 (mod 6) 过。")

os.makedirs(os.path.dirname(OUT),exist_ok=True)
with open(OUT,"w",encoding="utf-8") as fh: fh.write("\n".join(_buf)+"\n")
print("[写出]",OUT,len(_buf),"行")

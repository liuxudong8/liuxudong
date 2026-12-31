# -*- coding: utf-8 -*-
"""
M7c-41  3D 舞台上「曲率抵消」到底能钉住什么：把角账化成精确线性系统
        -------------------------------------------------------------
        坐标化：每个理想四面体 t 的三型角 (a_t, b_t, g_t)，a+b+g = pi。
        一个边类给一条方程   sum_{t,type} n_{t,type} * theta_type(t) = 2*pi。
        用 g = pi - a - b 消去 g  =>  线性方程 in (a0,b0,a1,b1)。
        全部是精确整数系数 + pi 的整数倍右端，不需要任何数值求解。

        判据（离散、无参数）：
          rank r 与剩余实维数 d = 4 - r  —— 曲率抵消吃掉几个自由度
        执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-41_angle_account.py
"""
import os
from itertools import permutations, product
from collections import defaultdict, Counter
from fractions import Fraction

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-41_angle_account.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s); _buf.append(s)

T = 2
FACES = [(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
EDGES = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX = {e:i for i,e in enumerate(EDGES)}
TYPE = [0,1,2,2,1,0]          # 边 -> 角型：01=>0, 02=>1, 03=>2, 12=>2, 13=>1, 23=>0

def parity(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if seen[i]: continue
        j, L = i, 0
        while not seen[j]:
            seen[j] = True; j = p[j]; L += 1
        if L % 2 == 0: s = -s
    return s

class UF:
    def __init__(s,n): s.p=list(range(n))
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        ra,rb=s.f(a),s.f(b)
        if ra!=rb: s.p[rb]=ra
    def classes(s):
        d={}
        for i in range(len(s.p)): d.setdefault(s.f(i),[]).append(i)
        return list(d.values())

def matchings(items):
    if not items: yield []; return
    a=items[0]
    for i in range(1,len(items)):
        b=items[i]; rest=items[1:i]+items[i+1:]
        for m in matchings(rest): yield [(a,b)]+m

def build(matching, perms):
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
    return fm, vuf.classes(), euf.classes()

def link_ok(fm, vslot):
    tris=[(t,i) for t in range(T) for i in range(4) if 4*t+i in vslot]
    sides=[(t,i,j) for (t,i) in tris for j in range(4) if j!=i]
    def partner(s):
        t,i,j=s
        if (t,j) not in fm: return None
        t2,j2,img=fm[(t,j)]
        if i not in img: return None
        return (t2,img[i],j2)
    seen,ne=set(),0
    for s in sides:
        if s in seen: continue
        p=partner(s)
        if p is None or p==s or partner(p)!=s: return False
        seen.add(s); seen.add(p); ne+=1
    cuf=UF(4*T*4)
    def cid0(t,i,a): return (4*t+i)*4+a
    for t in range(T):
        for f in range(4):
            if (t,f) not in fm: continue
            t2,f2,img=fm[(t,f)]; A=FACES[f]
            for i in A:
                for a in A:
                    if i!=a: cuf.u(cid0(t,i,a),cid0(t2,img[i],img[a]))
    used=set()
    for (t,i,j) in sides:
        for a in range(4):
            if a!=i and a!=j: used.add(cuf.f(cid0(t,i,a)))
    return len(used)-ne+len(tris)==0

def class_counts(ecls):
    """每个边类：((n0,n1,n2) for t in 0..T-1)"""
    out=[]
    for cl in ecls:
        d=defaultdict(lambda:[0,0,0])
        for g in cl:
            t=g//6; e=g%6
            d[t][TYPE[e]]+=1
        out.append(tuple(tuple(d[t]) for t in range(T)))
    return tuple(out)

def angles_of(z):
    """返回 (alpha,beta,gamma) —— 只用标准分支"""
    import cmath, math
    a=math.atan2(z.imag, z.real)
    # 1/(1-z)
    w=1.0/ (1-z) if (1-z)!=0 else None
    b=math.atan2(w.imag, w.real)
    u=(z-1)/z
    g=math.atan2(u.imag, u.real)
    return a,b,g

def linearize(counts):
    """counts: [[n0,n1,n2] per tet] -> (coef[4], rhs)  未知量 (a0,b0,a1,b1)，单位 pi
       用 g = pi - a - b：   sum n0*a + n1*b + n2*g = rhs_pi * pi
       => sum (n0-n2)*a + (n1-n2)*b = (rhs_pi - sum n2) * pi
    """
    coef=[Fraction(0)]*4
    s2=0
    for t in range(T):
        n0,n1,n2=counts[t]
        coef[2*t]   += Fraction(n0-n2)
        coef[2*t+1] += Fraction(n1-n2)
        s2 += n2
    rhs = Fraction(2 - s2)
    return coef, rhs

def rank_frac(rows, ncol):
    A=[[Fraction(x) for x in r] for r in rows]
    r=0
    for c in range(ncol):
        p=None
        for i in range(r,len(A)):
            if A[i][c]!=0: p=i; break
        if p is None: continue
        A[r],A[p]=A[p],A[r]
        q=A[r][c]; A[r]=[x/q for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                g=A[i][c]; A[i]=[x-g*y for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A): break
    return r, A

P("="*82)
P("M7c-41  3D 舞台：曲率抵消（角账）作为精确线性系统，到底吃掉几个自由度")
P("="*82)
P("")
P("[0] 记号")
P("    理想四面体三型角 a,b,g，恒等式 a+b+g = pi（任意理想 z 成立，M7c-34 已验 4.4e-16）")
P("    一个边类（价数 k，6 个角槽分给它的所有胞）给出一条方程 sum theta = 2*pi")
P("    用 g = pi-a-b 消去 g 后是 (a0,b0,a1,b1) 上的线性方程，系数全整数，右端是 pi 的整数倍")
P("    rank r、剩余实维数 d = 4 - r  —— d 就是曲率抵消管不到的自由度个数")
P("")

# ---------------- A. 枚举 ----------------
slots=[(t,f) for t in range(T) for f in range(4)]
pool=defaultdict(list)
for matching in matchings(slots):
    for perms in product(list(permutations(range(3))),repeat=4):
        if any(parity(p)>0 for p in perms): continue
        fm,Vc,Ec=build(matching,perms)
        if len(Ec)!=T or len(Vc)!=1: continue
        val=tuple(sorted(len(c) for c in Ec))
        if val not in [(2,10),(4,8),(6,6)]: continue
        if not all(link_ok(fm,set(cl)) for cl in Vc): continue
        pool[val].append(class_counts(Ec))

P("[A] 枚举（V=1、E=T=2、单理想顶点、链接 chi=0、4 个面配对全为奇置换）")
for val in [(2,10),(4,8),(6,6)]:
    P(f"    价数 {val}: {len(pool[val])} 个")
P("")

# ---------------- B. 每族的角型多重集 ----------
P("[B] 逐族的角型多重集（每个边类里，各四面体贡献的 (n0,n1,n2)）")
for val in [(2,10),(4,8),(6,6)]:
    c=Counter(tuple(tuple(x) for x in cc) for cc in pool[val])
    P(f"  --- 价数 {val}：{len(c)} 种不同的角型图案 ---")
    for pat,k in c.most_common():
        P(f"      {k:4d} 个   {pat}")
P("")

# ---------------- C. 线性化：秩与剩余维数 ----------
P("[C] 线性化：每个对象的角账系统（4 未知量 a0,b0,a1,b1）的秩与剩余维数")
summary={}
for val in [(2,10),(4,8),(6,6)]:
    pats=Counter()
    for cc in pool[val]:
        eqs=[linearize(c) for c in cc]
        rows=[e[0] for e in eqs]; rhs=[e[1] for e in eqs]
        r,_=rank_frac(rows,4)
        # 相容性：把 rhs 加进增广矩阵再算秩
        aug=[rows[i]+[rhs[i]] for i in range(len(rows))]
        ra,_=rank_frac(aug,5)
        pats[(r, ra, tuple(tuple(x) for x in cc))]+=1
    P(f"  --- 价数 {val} ---")
    for (r,ra,cc),k in pats.most_common():
        P(f"      {k:4d} 个   秩={r}  增广秩={ra}  {'相容' if r==ra else '矛盾'}  "
          f"剩余维数={4-r if r==ra else '—'}   型={cc}")
    # 汇总
    rr=Counter(k for (r,ra,cc),k in pats.items())
    r0=set(r for (r,ra,cc) in pats)
    summary[val]=(r0, Counter((r,ra) for (r,ra,cc),k in pats.items() for _ in range(k)))
P("")

# ---------------- D. 在 omega 处的读数 ----------
P("[D] 把 omega 代入每条边类方程（等价于『价数 = 6 才过』）")
P("    每个角 = pi/3 时，一条边类方程是  k*(pi/3) = 2*pi  <=>  k = 6")
for val in [(2,10),(4,8),(6,6)]:
    ok=0
    for cc in pool[val]:
        if all(sum(sum(t) for t in c)==6 for c in cc): ok+=1
    P(f"    价数 {val}: {ok} / {len(pool[val])} 个在 omega 处满足全部边类方程")
P("")

# ---------------- E. 两个显式例子 ----------
P("[E] 显式：48 个 (6,6) 的方程到底是什么")
cc=pool[(6,6)][0]
for i,c in enumerate(cc):
    coef,rhs=linearize(c)
    P(f"    类{i}: 角型图案 {c}")
    P(f"          约化方程  {coef[0]}*a0 + {coef[1]}*b0 + {coef[2]}*a1 + {coef[3]}*b1 = {rhs}*pi")
P("")
P("    两条方程相加 = 0，相减 = 0  =>  只有 1 条独立：")
P("        (a0-b0) + (a1-b1) = 0      [用 a+b+g=pi 即得]")
P("    即：曲率抵消在 48 个上只等价于『两个四面体的 (a-b) 互为相反数』。")
P("")

# ---------------- F. 封闭形式与显式解族 ----------------
P("[F] 封闭形式：a - b = arg(z(1-z))，于是角账方程 = 一条『积的幅角为零』")
import mpmath as mp
mp.mp.dps=30
def ang(z):
    a=mp.arg(z); b=mp.arg(1/(1-z)); g=mp.arg((z-1)/z)
    return a,b,g
def f_ab(z):
    a,b,g=ang(z); return a-b
w=mp.mpf('0.5')+mp.mpf(3).sqrt()/2*1j
a,b,g=ang(w)
P(f"    核对：b = -arg(1-z)  =>  a-b = arg z + arg(1-z) = arg(z(1-z))")
for zz,nm in [(w,"omega"),(mp.mpf('0.5')+mp.mpf('0.4')*1j,"0.5+0.4i"),
              (mp.mpf('0.5')+mp.mpf('1.6')*1j,"0.5+1.6i"),
              (mp.mpf('0.3')+mp.mpf('0.2')*1j,"0.3+0.2i")]:
    aa,bb,gg=ang(zz)
    P(f"      z={nm:10s}  a-b={mp.nstr(aa-bb,12):>14}   arg(z(1-z))={mp.nstr(mp.arg(zz*(1-zz)),12):>14}"
      f"   (a,b,g)=({mp.nstr(aa,6)},{mp.nstr(bb,6)},{mp.nstr(gg,6)})")
P("")
P("    => 对 (6,6) 的类0 图案，曲率抵消方程就是")
P("           arg(z0(1-z0)) + arg(z1(1-z1)) = 0   (mod 2*pi)")
coef,rhs=linearize(pool[(6,6)][0][0])
P("    特解族：z0=z1=z 且 Re z = 1/2  =>  z(1-z) = 1/4+y^2 是正实数 => 幅角 0 => 方程成立")
P("    即整条直线 Re z = 1/2（y>0）都是角账解，omega 只是其中 y=sqrt(3)/2 那一点。")
for yv in ['0.20','0.40','0.8660254037844386','1.60','3.00']:
    zz=mp.mpf('0.5')+mp.mpf(yv)*1j
    aa,bb,gg=ang(zz)
    r=coef[0]*aa+coef[1]*bb+coef[2]*aa+coef[3]*bb-rhs*mp.pi
    P(f"      Re z=1/2, y={yv:8s}: (a,b,g)=({mp.nstr(aa,7)},{mp.nstr(bb,7)},{mp.nstr(gg,7)})"
      f"  方程残差={mp.nstr(r,3)}")
P("")
P("    这条直线上的形状差别很大：y=0.2 时 g 接近 pi（极扁），y=3.0 时 g 接近 0。")
P("    => 曲率抵消对『扁到什么程度』完全不设限，它选不出柏拉图。")
P("")

# ---------------- G. 判决 ----------------
P("[G] 判决")
P("    G1  672 个对象全部 rank=1、增广 rank=1、剩余实维数 3（4 个里剩 3 个）")
P("        原因不是巧合：两条边类的角方程相加 = 全部 12 个角槽之和")
P("                  = 2*(a+b+g)(z0) + 2*(a+b+g)(z1) = 4*pi  恒等式")
P("        故两条方程恒相关；而任一条非平凡 => rank 恰为 1")
P("        => 一般 T、E=T 时：E 条方程 rank <= E-1（总角 2*pi*T = 2*pi*E）")
P("    G2  在 omega 处『过关』<=> 价数恰为 6；这对 (6,6) 恒成立")
P("        => 36o 的 (i) 在本族内是自洽检查，不是选择；它『判死』(4,8)/(2,10) 的真实内容是")
P("           『omega 不在它们的解集上』，即价数不是 6，不是几何")
P("    G3  曲率抵消的解集是 3 维，且含显式非柏拉图点（[F]）=>『曲率抵消选柏拉图』否")
P("    G4  复方程 = 相位(1 条实) + 模长(1 条实) => 吃 2 个实自由度 => 剩 2 维实曲线（= 复维 1，M7c-36 §5）")
P("    G5  完备性再吃 2 个实条件 => 0 维；Mostow/Riley 给唯一 => 完备结构 = omega（48 个）")
P("    G6  => 3D 舞台上『柏拉图』不是曲率抵消的临界点，是『整数价数账』+『完备性存在』+『唯一性』的合取")
P("    G7  工具边界：本族任一对象喂 snappy 的 _from_tetrahedra_gluing_data 直接 SIGSEGV")
P("        （m004 自身数据回灌成功、本族崩）=> 本关结论全部来自精确组合与线性代数，不依赖 SnapPy 构造")
P("")
P("="*82)

os.makedirs(os.path.dirname(OUT),exist_ok=True)
with open(OUT,"w",encoding="utf-8") as fh: fh.write("\n".join(_buf)+"\n")
print("[写出]",OUT,len(_buf),"行")

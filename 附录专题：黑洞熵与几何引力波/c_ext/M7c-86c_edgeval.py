import snappy
from collections import defaultdict

class UF:
    def __init__(s,n): s.p=list(range(n))
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        ra,rb=s.f(a),s.f(b)
        if ra!=rb: s.p[ra]=rb

EIDX={p:i for i,p in enumerate([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])}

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

names = ["m003","m004","m202","m203","m204","m205","m206","m207","m410","m412",
         "s955","s956","s957","s958","s959","s960","s961","v3551","o9_44249"] + [f"t{n}" for n in range(12833,12846)]

print("="*92)
print(f"{'成员':>9s} {'ntet':>5s} {'棱类':>5s} {'价数多重集':>30s} {'全6价':>7s}")
print("="*92)
all6=[]; not6=[]
for nm in names:
    M = snappy.Manifold(nm)
    fm,T = from_snappy(M)
    ec = edge_classes(fm,T)
    vals = sorted((len(c) for c in ec), reverse=True)
    ok = all(v==6 for v in vals)
    (all6 if ok else not6).append((nm,T,vals))
    print(f"{nm:>9s} {T:>5d} {len(ec):>5d} {str(vals):>30s} {'是' if ok else '**否**':>7s}")
print("="*92)
print(f"\n[判决] 全 6 价 {len(all6)} 个，非全 6 价 {len(not6)} 个")
for nm,T,vals in not6:
    print(f"  {nm} (T={T}, 棱类 {len(vals)}): {vals}")
print()
print("[按 T 统计全6价个数]")
from collections import Counter
c = Counter(T for nm,T,v in all6)
print("  ", dict(sorted(c.items())))

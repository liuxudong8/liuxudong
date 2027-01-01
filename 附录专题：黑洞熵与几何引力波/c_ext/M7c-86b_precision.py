import snappy, mpmath as mp
mp.mp.dps = 40
vt = mp.mpf("1.0149416064096536")

print("[说明] 论文 otet04 只有 4 个，我们数出 6 个（m202-m207）。")
print("       逐个看 m202-m207 的高精度体积与 4*v_tet 的差")
print()
four = 4*vt
print(f"  4*v_tet = {mp.nstr(four, 25)}")
print()
for nm in ["m202","m203","m204","m205","m206","m207"]:
    M = snappy.Manifold(nm)
    Vstr = str(M.volume())
    V = mp.mpf(Vstr)
    d = V - four
    print(f"  {nm}: ntet={M.num_tetrahedra()}  V={mp.nstr(V,22)}")
    print(f"        V-4v_tet = {mp.nstr(d, 6)}   rel={mp.nstr(d/four, 4)}")

print()
print("[棱价数] 用 _get_tetrahedra_gluing_data 算每个成员的各棱价数")
FACES = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
EIDX  = {frozenset(p):i for i,p in enumerate([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])}

def edge_valences(M):
    adj, gl = M._get_tetrahedra_gluing_data()
    n = len(adj)
    # union-find over (tet, local edge)
    parent = {}
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb: parent[ra]=rb
    for t in range(n):
        for e in range(6):
            parent[(t,e)]=(t,e)
    # 对每个面，把对应棱按置换匹配
    for t in range(n):
        for f in range(4):
            nb = adj[t][f]
            if nb < 0: continue
            # glob: 对面的 face index
            gf = gl[t][f]
            # 该面 3 个顶点（local），对面 3 个顶点的对应
            loc = [v for v in range(4) if v != f]
            gface = [v for v in range(4) if v != gf]
            # SnapPy 的 gluing 置换：gl[t][f][i] = 对面第 i 个顶点对应本面第 ... 
            # 用标准约定：本面顶点 loc[i] 与对面顶点 gface[gl[t][f][i]]
            for i in range(3):
                a = loc[i]; b = loc[(i+1)%3]
                ea = frozenset((a,b))
                # 对面
                ga = gface[gl[t][f][i]]; gb = gface[gl[t][f][(i+1)%3]]
                eb = frozenset((ga,gb))
                union((t, EIDX[ea]), (nb, EIDX[eb]))
    cls = {}
    for t in range(n):
        for e in range(6):
            r = find((t,e))
            cls[r] = cls.get(r,0)+1
    return sorted(cls.values(), reverse=True)

for nm in ["m202","m203","m204","m205","m206","m207","m410","m412","s955","t12833"]:
    M = snappy.Manifold(nm)
    try:
        vals = edge_valences(M)
        allsix = all(v==6 for v in vals)
        print(f"  {nm:>7s} ntet={M.num_tetrahedra()} 价数多重集={vals}  全6? {allsix}")
    except Exception as e:
        print(f"  {nm:>7s} 失败: {type(e).__name__}: {e}")

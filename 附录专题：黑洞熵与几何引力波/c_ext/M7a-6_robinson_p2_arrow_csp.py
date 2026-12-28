# -*- coding: utf-8 -*-
"""M7a-6: calibrated P2 Robinson-arrow CSP on the 120-cell.

The four oriented prototiles A,B,U,V and their deflations are calibrated from
arXiv:2512.16595v2 figures 1,20,21. Child label maps are inferred by direct
(complex) similarity, not hand assigned. Internal arrow matching is asserted
before the 720-face CSP is attempted.
"""
from pathlib import Path
from collections import deque,Counter
import itertools,math,os,time
import numpy as np

ROOT=Path(r"H:\lean\work\bh_entropy_benchmark")
OUT=ROOT/"output"
phi=(1+math.sqrt(5))/2
DEPTH=int(os.environ.get("ROBINSON_DEPTH","1"))
TIME_LIMIT=float(os.environ.get("ROBINSON_TIME_LIMIT","240"))

# Prototype coordinates in arXiv figure 1. Vertex order is the one used for
# the directed decorations read from figure 20.
proto={
 "A":np.array([[-52.6439,35.17218],[-52.6439,-29.04037],[-90.38667,22.90857]]),
 "B":np.array([[-5.99231,22.90857],[-43.73506,-29.04037],[-43.73506,35.17218]]),
 "U":np.array([[145.78382,24.89296],[145.78382,-14.79239],[108.04106,-27.05598]]),
 "V":np.array([[154.69266,24.89296],[154.69266,-14.79239],[192.43543,-27.05598]]),
}
# Directed edge colors: 1=black single, 2=green double, 3=maroon triple, 4=olive quadruple.
decor={
 "A":{(0,2):2,(2,1):1,(1,0):3},
 "B":{(2,0):2,(0,1):1,(1,2):3},
 "U":{(0,2):1,(2,1):2,(1,0):4},
 "V":{(0,2):1,(2,1):2,(1,0):4},
}
# Deflated diagrams: outer parent vertices followed by new points D,E.
diag={
 "A":{
  "outer":np.array([[43.73486,35.17168],[43.73486,-29.04001],[5.99251,22.90836]]),
  "D":np.array([43.73486,10.64505]),"E":np.array([29.31892,-9.19746]),
  "children":[("A",["D","P","Q"]),("B",["E","D","Q"]),("U",["R","D","E"])],},
 "B":{
  "outer":np.array([[90.38647,22.90836],[52.6441,-29.04001],[52.6441,35.17168]]),
  "D":np.array([52.6441,10.64505]),"E":np.array([67.06006,-9.19746]),
  "children":[("B",["Q","D","P"]),("A",["D","E","P"]),("V",["D","R","E"])],},
 "U":{
  "outer":np.array([[242.16262,24.89268],[242.16262,-14.79239],[204.42026,-27.0557]]),
  "E":np.array([218.83661,-7.21317]),
  "children":[("B",["E","R","P"]),("U",["Q","R","E"])],},
 "V":{
  "outer":np.array([[251.07186,24.89268],[251.07186,-14.79239],[288.8142,-27.0557]]),
  "E":np.array([274.39787,-7.21317]),
  "children":[("A",["E","R","P"]),("V",["Q","R","E"])],},
}

def fit_direct(source,target):
    """Fit target = a*source+b over complex numbers; return residual and a."""
    z=source[:,0]+1j*source[:,1];w=target[:,0]+1j*target[:,1]
    X=np.column_stack((z,np.ones(3)))
    coef,_,_,_=np.linalg.lstsq(X,w,rcond=None)
    residual=float(np.max(np.abs(X@coef-w)))
    return residual,coef

def infer_order(child_type,actual):
    """Return actual indices in prototype order, using direct similarity only."""
    best=None
    for perm in itertools.permutations(range(3)):
        residual,a=fit_direct(proto[child_type],actual[list(perm)])
        if best is None or residual<best[0]:best=(residual,perm,a)
    if best[0]>2e-3:  # figure coordinates are rounded to about 1e-5
        raise AssertionError((child_type,best))
    return best[1]

# Convert each diagram into barycentric child rules and infer prototype-index order.
rules={}
for typ,d in diag.items():
    names=["P","R","Q"]
    points={name:d["outer"][i] for i,name in enumerate(names)}
    for key in ("D","E"):
        if key in d:points[key]=d[key]
    M=np.vstack((d["outer"].T,np.ones(3)))
    bary={name:np.linalg.solve(M,np.r_[pt,1.0]) for name,pt in points.items()}
    # SVG coordinates are rounded; recover their exact golden-section values.
    snap_values=np.array([-1.0,-1/phi,-1/phi**2,0.0,1/phi**2,1/phi,1.0])
    for name,b in list(bary.items()):
        snapped=np.array([snap_values[np.argmin(abs(snap_values-x))] for x in b])
        assert abs(sum(snapped)-1)<1e-12,(typ,name,b,snapped)
        assert np.max(np.abs(snapped-b))<2e-3
        bary[name]=snapped
    children=[]
    for ct,nn in d["children"]:
        actual=np.array([points[x] for x in nn])
        order=infer_order(ct,actual)
        ordered_names=[nn[i] for i in order]
        children.append((ct,ordered_names,[bary[x] for x in ordered_names]))
    rules[typ]=children

# A runtime triangle is (type, coordinates in prototype-index order).
def deflate(tri):
    typ,pts=tri
    out=[]
    for ct,names,barys in rules[typ]:
        coords=np.array([sum(b[i]*pts[i] for i in range(3)) for b in barys])
        out.append((ct,coords))
    return out

def edges(tri):
    typ,pts=tri
    for (i,j),color in decor[typ].items():
        yield color,pts[i],pts[j]

def key_point(p):return tuple(np.round(p,7))

def check_internal_arrows():
    for typ in "ABUV":
        leaves=deflate((typ,proto[typ].copy()))
        edge_map={}
        for tri in leaves:
            for color,A,B in edges(tri):
                ka,kb=key_point(A),key_point(B)
                if ka<kb:k,dirn=(ka,kb),1
                else:k,dirn=(kb,ka),-1
                edge_map.setdefault(k,[]).append((color,dirn))
        for k,vals in edge_map.items():
            if len(vals)==2:
                # Same geometric direction: opposite canonical endpoint order flips sign.
                assert vals[0][0]==vals[1][0],(typ,k,vals)
                assert vals[0][1]==vals[1][1],(typ,k,vals)
            else:assert len(vals)==1
check_internal_arrows()
print("Calibrated A/B/U/V deflation: all internal arrow matches passed.",flush=True)

def edge_rule_for(typ):
    leaves=deflate((typ,proto[typ].copy()))
    ans={}
    for (i,j),color in decor[typ].items():
        p,q=proto[typ][i],proto[typ][j];v=q-p;vv=np.dot(v,v)
        items=[]
        for tri in leaves:
            for c,A,B in edges(tri):
                def on(P):
                    w=P-p
                    return abs(v[0]*w[1]-v[1]*w[0])<2e-7 and -2e-7<=np.dot(w,v)<=vv+2e-7
                if on(A) and on(B):
                    ta=np.dot(A-p,v)/vv;tb=np.dot(B-p,v)/vv
                    items.append((min(ta,tb),c,1 if tb>ta else -1))
        items.sort()
        ans[(i,j)]=(color,tuple((c,d) for _,c,d in items))
    return ans

expected_rules={1:((1,-1),(4,1)),2:((1,1),),3:((1,1),(2,1)),4:((3,-1),)}
for typ in "ABUV":
    for ij,(color,actual) in edge_rule_for(typ).items():
        assert actual==expected_rules[color],(typ,ij,color,actual,expected_rules[color])
print("All four parent-edge deflation rules match arXiv Figure 21.",flush=True)

# Build 120-cell pentagon cycles and three-face edge constraints.
DATA=np.load(OUT/"M7a-5_120cell_local_gate.npz")
tetra=DATA["tetra"]
edges600=[tuple(x) for x in DATA["edges600"]]
edges120={tuple(sorted((int(a),int(b)))) for a,b in DATA["edges120"]}
face_cycles=[]
for i,j in edges600:
    ts={ti for ti,t in enumerate(tetra) if i in t and j in t}
    adj={t:[] for t in ts}
    for a,b in itertools.combinations(sorted(ts),2):
        if (a,b) in edges120:adj[a].append(b);adj[b].append(a)
    start=min(ts);order=[start];prev=None;cur=start
    while True:
        nxt=adj[cur][0] if adj[cur][0]!=prev else adj[cur][1]
        if nxt==start:break
        order.append(nxt);prev,cur=cur,nxt
    assert len(order)==5
    face_cycles.append(order)
edge_inc={}
for f,cyc in enumerate(face_cycles):
    for k in range(5):
        a,b=cyc[k],cyc[(k+1)%5]
        e=tuple(sorted((a,b)));orientation=1 if (a,b)==e else -1
        edge_inc.setdefault(e,[]).append((f,k,orientation))
assert len(edge_inc)==1200 and all(len(v)==3 for v in edge_inc.values())
constraints=[]
for e,inc in sorted(edge_inc.items()):
    for x,y in itertools.combinations(inc,2):constraints.append((x,y))
assert len(constraints)==3600
CELL=int(os.environ.get("ROBINSON_CELL","-1"))
active_faces=set(range(720))
if CELL>=0:
    active_faces={fi for fi,(i,j) in enumerate(edges600) if CELL in (int(i),int(j))}
    assert len(active_faces)==12
    constraints=[c for c in constraints if c[0][0] in active_faces and c[1][0] in active_faces]
    assert len(constraints)==30
    print(f"Restricting to dodecahedral cell {CELL}: 12 faces, 30 edge constraints.",flush=True)

coords=np.array([(math.cos(2*math.pi*k/5),math.sin(2*math.pi*k/5)) for k in range(5)])

def initial_face(root,bits):
    ix=lambda k:(root+k)%5
    specs=[("G",[ix(0),ix(1),ix(2)]),
           ("T",[ix(2),ix(0),ix(3)]),
           ("G",[ix(0),ix(4),ix(3)])]
    out=[]
    for n,(shape,ids) in enumerate(specs):
        actual=coords[ids]
        types=("U","V") if shape=="G" else ("A","B")
        typ=types[(bits>>n)&1]
        order=infer_order(typ,actual)
        out.append((typ,actual[list(order)]))
    return out

def leaves_for_state(state,depth):
    root,bits=divmod(state,8)
    leaves=initial_face(root,bits)
    for _ in range(depth):leaves=[ch for tri in leaves for ch in deflate(tri)]
    return leaves

def on_segment(P,p,q):
    v=q-p;w=P-p
    return abs(v[0]*w[1]-v[1]*w[0])<2e-7 and -2e-7<=np.dot(w,v)<=np.dot(v,v)+2e-7

def patch_error(leaves):
    records=[]
    for li,tri in enumerate(leaves):
        for color,A,B in edges(tri):
            records.append((li,color,np.array(A),np.array(B)))
    exact={}
    for li,color,A,B in records:
        ka,kb=key_point(A),key_point(B)
        if ka<kb:k,dirn=(ka,kb),1
        else:k,dirn=(kb,ka),-1
        exact.setdefault(k,[]).append((color,dirn))
    if any(len(v)>2 for v in exact.values()):return "nonmanifold-edge"
    if any(len(v)==2 and v[0]!=v[1] for v in exact.values()):return "same-edge-arrow-mismatch"
    # A conforming tiling forbids positive-length partial overlaps. This catches
    # an unsplit edge on one side meeting two or more subdivided edges on the other.
    for r,s in itertools.combinations(records,2):
        li,c,A,B=r;lj,d,C,D=s
        if li==lj:continue
        v=B-A;w=D-C;vv=np.dot(v,v)
        if abs(v[0]*w[1]-v[1]*w[0])>2e-8:continue
        if abs(v[0]*(C-A)[1]-v[1]*(C-A)[0])>2e-8:continue
        tc=np.dot(C-A,v)/vv;td=np.dot(D-A,v)/vv
        overlap=min(1.0,max(tc,td))-max(0.0,min(tc,td))
        if overlap>2e-8:
            if key_point(A)!=key_point(C) or key_point(B)!=key_point(D):return "partial-overlap-or-subdivision-mismatch"
    return None

def patch_internal_valid(leaves):return patch_error(leaves) is None

def boundary_signatures(state,depth):
    leaves=leaves_for_state(state,depth)
    result=[]
    for k in range(5):
        p,q=coords[k],coords[(k+1)%5];v=q-p;vv=np.dot(v,v)
        items=[]
        for tri in leaves:
            for color,A,B in edges(tri):
                if on_segment(A,p,q) and on_segment(B,p,q):
                    ta=np.dot(A-p,v)/vv;tb=np.dot(B-p,v)/vv
                    lo,hi=sorted((ta,tb))
                    if hi-lo>2e-7:
                        items.append((lo,hi,hi-lo,color,1 if tb>ta else -1))
        items.sort(key=lambda x:(x[0],x[1]))
        assert items and abs(items[0][0])<2e-7 and abs(items[-1][1]-1)<2e-7
        assert abs(sum(x[2] for x in items)-1)<2e-7
        result.append(tuple(items))
    return result

def reverse_signature(sig):
    return tuple((1-x[1],1-x[0],x[2],x[3],-x[4]) for x in reversed(sig))

def oriented_signature(sig,orientation):return sig if orientation==1 else reverse_signature(sig)

print(f"Generating calibrated arrow signatures for 40 states, depth={DEPTH}...",flush=True)
valid_states=[s for s in range(40) if patch_internal_valid(leaves_for_state(s,DEPTH))]
failure_reasons=Counter(patch_error(leaves_for_state(s,DEPTH)) or "valid" for s in range(40))
print(f"Internally valid pentagon states: {len(valid_states)}/40 -> {valid_states}",flush=True)
print("Pentagon internal check reasons:",dict(failure_reasons),flush=True)
signatures=[boundary_signatures(s,DEPTH) for s in range(40)]
print("Boundary segment-count classes:",Counter(len(x) for sig in signatures for x in sig),flush=True)

FULL=sum(1<<s for s in valid_states)
allow=[];allow_rev=[]
for (f,k,of),(g,l,og) in constraints:
    mat=np.zeros((40,40),dtype=bool)
    for s in range(40):
        sf=oriented_signature(signatures[s][k],of)
        for t in range(40):
            mat[s,t]=sf==oriented_signature(signatures[t][l],og)
    allow.append([sum(1<<t for t in range(40) if mat[s,t]) for s in range(40)])
    allow_rev.append([sum(1<<s for s in range(40) if mat[s,t]) for t in range(40)])
incident=[[] for _ in range(720)]
for ci,((f,k,of),(g,l,og)) in enumerate(constraints):incident[f].append(ci);incident[g].append(ci)

vertex_core_counts=[]
if CELL>=0 and valid_states:
    cell_tets=[ti for ti,t in enumerate(tetra) if CELL in t]
    for v in cell_tets:
        fs=[f for f in sorted(active_faces) if v in face_cycles[f]]
        assert len(fs)==3
        cis=[ci for ci,((f,k,of),(g,l,og)) in enumerate(constraints) if f in fs and g in fs]
        assert len(cis)==3
        count=0
        for ss in itertools.product(valid_states,repeat=3):
            pos={f:i for i,f in enumerate(fs)}
            if all((allow[ci][ss[pos[constraints[ci][0][0]]]]>>ss[pos[constraints[ci][1][0]]])&1 for ci in cis):
                count+=1
        vertex_core_counts.append((v,count))
    print("Three-face vertex-star solution counts:",vertex_core_counts,flush=True)

def propagate(domains,queue):
    inq=set(queue);q=deque(queue)
    while q:
        ci,direction=q.popleft();inq.discard((ci,direction))
        (f,k,of),(g,l,og)=constraints[ci]
        if direction==0:src,dst,masks=f,g,allow[ci]
        else:src,dst,masks=g,f,allow_rev[ci]
        union=0;x=domains[src]
        if x==0:return False
        while x:
            bit=x&-x;s=bit.bit_length()-1;x-=bit;union|=masks[s]
        new=domains[dst]&union
        if new==0:return False
        if new!=domains[dst]:
            domains[dst]=new
            for cj in incident[dst]:
                for dj in (0,1):
                    if (cj,dj) not in inq:q.append((cj,dj));inq.add((cj,dj))
    return True

start=time.time();nodes=0
initial=[FULL if f in active_faces else (1<<valid_states[0] if valid_states else 0) for f in range(720)]
consistent=propagate(initial,[(ci,d) for ci in range(len(constraints)) for d in (0,1)])
print("Arc consistency:",consistent,Counter(bin(x).count("1") for x in initial),flush=True)

def solve(domains):
    global nodes
    nodes+=1
    if nodes%100==0:print(f"nodes={nodes}, elapsed={time.time()-start:.1f}s",flush=True)
    if time.time()-start>TIME_LIMIT:raise TimeoutError
    best=-1;size=41
    for i,d in enumerate(domains):
        n=bin(d).count("1")
        if n>1 and n<size:best,size=i,n
    if best<0:return domains
    d=domains[best]
    while d:
        bit=d&-d;d-=bit;nd=domains.copy();nd[best]=bit
        if propagate(nd,[(cj,dj) for cj in incident[best] for dj in (0,1)]):
            ans=solve(nd)
            if ans is not None:return ans
    return None

solution=None
try:
    solution=solve(initial) if consistent else None
    status="SAT" if solution is not None else "UNSAT"
except TimeoutError:status="TIMEOUT"
suffix=f"depth{DEPTH}" if CELL<0 else f"depth{DEPTH}_cell{CELL}"
lines=[f"M7a-6 calibrated P2 Robinson-arrow CSP; depth={DEPTH}; cell={CELL}",f"status={status}",f"nodes={nodes}",f"elapsed={time.time()-start:.6f}s",f"internally valid states={len(valid_states)}/40: {valid_states}",f"pentagon internal reasons={dict(failure_reasons)}",f"vertex-star solution counts={vertex_core_counts}"]
print("\n".join(lines),flush=True)
if solution is not None:
    states=[x.bit_length()-1 for x in solution]
    mismatches=0
    for (f,k,of),(g,l,og) in constraints:
        mismatches+=oriented_signature(signatures[states[f]][k],of)!=oriented_signature(signatures[states[g]][l],og)
    lines += [f"arrow mismatches={mismatches}",f"state counts={dict(Counter(states))}"]
    np.savez(OUT/f"M7a-6_p2_arrow_csp_{suffix}.npz",states=np.array(states),face_cycles=np.array(face_cycles))
    print("\n".join(lines[-2:]),flush=True)
(OUT/f"M7a-6_p2_arrow_csp_{suffix}.txt").write_text("\n".join(lines),encoding="utf-8")

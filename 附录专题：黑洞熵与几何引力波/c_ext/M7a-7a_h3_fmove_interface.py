# -*- coding: utf-8 -*-
"""M7a-7a: dodecahedral H3 / classical-SU(2) F-move interface.

Fibonacci supplies only the scalar phi and recursion; it is NOT embedded as a
tensor subcategory of classical SU(2). Geometry comes from the dodecahedron.
Five pentagon fans give five fusion-tree bases. Explicit Clebsch-Gordan tensor
bases for five spin-1 legs are used to compute recoupling and C5 equivariance.
"""
from pathlib import Path
from functools import lru_cache
import itertools,math
import numpy as np
from scipy.spatial import ConvexHull
from sympy.physics.quantum.cg import CG

ROOT=Path(r"H:\lean\work\bh_entropy_benchmark")
OUT=ROOT/"output"
phi=(1+math.sqrt(5))/2

# Regular dodecahedron, circumradius one; scale later to unit edge length.
a0=1/math.sqrt(3);b0=math.sqrt((3-math.sqrt(5))/6);c0=math.sqrt((3+math.sqrt(5))/6)
V0=np.array([[a0,a0,a0],[a0,a0,-a0],[a0,-a0,a0],[a0,-a0,-a0],[-a0,a0,a0],[-a0,a0,-a0],[-a0,-a0,a0],[-a0,-a0,-a0],[b0,c0,0],[-b0,c0,0],[b0,-c0,0],[-b0,-c0,0],[c0,0,b0],[c0,0,-b0],[-c0,0,b0],[-c0,0,-b0],[0,b0,c0],[0,b0,-c0],[0,-b0,c0],[0,-b0,-c0]],float)
hull=ConvexHull(V0)
unassigned=set(range(len(hull.simplices)));faces=[]
while unassigned:
    i=min(unassigned)
    group=[j for j in unassigned if np.allclose(hull.equations[j],hull.equations[i],atol=2e-12)]
    for j in group:unassigned.remove(j)
    ec={}
    for j in group:
        for u,v in itertools.combinations(hull.simplices[j],2):
            e=tuple(sorted((int(u),int(v))));ec[e]=ec.get(e,0)+1
    bd=[e for e,n in ec.items() if n==1];adj={}
    for u,v in bd:adj.setdefault(u,[]).append(v);adj.setdefault(v,[]).append(u)
    start=bd[0][0];order=[start];prev=None;cur=start
    for _ in range(5):
        nxt=adj[cur][0] if adj[cur][0]!=prev else adj[cur][1]
        if nxt==start:break
        order.append(nxt);prev,cur=cur,nxt
    assert len(order)==5
    n=np.cross(V0[order[1]]-V0[order[0]],V0[order[2]]-V0[order[0]])
    if n@hull.equations[i,:3]<0:order=[order[0]]+list(reversed(order[1:]))
    faces.append(tuple(order))
assert len(faces)==12
face=faces[0]
edge_length=np.linalg.norm(V0[face[1]]-V0[face[0]])
V=V0/edge_length

# All 60 proper rotations, reconstructed from rigid vertex triples.
src=V0[[0,1,2]];src_gram=src@src.T
rots=[]
for ids in itertools.permutations(range(20),3):
    tgt=V0[list(ids)]
    if not np.allclose(tgt@tgt.T,src_gram,atol=2e-10):continue
    R=np.linalg.solve(src,tgt).T
    mapped=tuple(sorted(tuple(np.round(x,8)) for x in V0@R.T))
    original=tuple(sorted(tuple(np.round(x,8)) for x in V0))
    if mapped==original and np.linalg.det(R)>0:rots.append(R)
# Deduplicate numerical matrices.
unique=[]
for R in rots:
    if not any(np.allclose(R,S,atol=2e-9) for S in unique):unique.append(R)
rots=unique
assert len(rots)==60,len(rots)
vertex_index={tuple(np.round(x,8)):i for i,x in enumerate(V0)}
face_set=set(faces)
rotation_face_images=[]
for R in rots:
    p=[vertex_index[tuple(np.round(x,8))] for x in V0@R.T]
    image=[tuple(p[i] for i in f) for f in faces]
    # Cyclic shifts represent the same oriented face.
    normalized=[]
    for f in image:
        shifts=[f[k:]+f[:k] for k in range(5)]
        normalized.append(min(shifts))
    rotation_face_images.append(normalized)
canonical_faces=[min(f[k:]+f[:k] for k in range(5)) for f in faces]
assert all(set(x)==set(canonical_faces) for x in rotation_face_images)

# Five fan triangulations and the one-F-move cycle r -> r+2 (mod 5).
def fan(root):
    q=[face[(root+k)%5] for k in range(5)]
    return [(q[0],q[k],q[k+1]) for k in (1,2,3)]
def diagonals(root):
    q=[face[(root+k)%5] for k in range(5)]
    return {tuple(sorted((q[0],q[k]))) for k in (2,3)}
def area(ids):
    p,q,r=V[list(ids)]
    return np.linalg.norm(np.cross(q-p,r-p))/2
areas=np.array([[area(t) for t in fan(r)] for r in range(5)])
a=float(np.min(areas));b=float(np.max(areas))
assert abs(b/a-phi)<2e-12
for r in range(5):
    # One diagonal flip, not a Robinson deflation.
    assert len(diagonals(r)^diagonals((r+2)%5))==2
    assert np.allclose(areas[r].sum(),(2+phi)*a,atol=2e-12)

# Explicit five-spin-1 singlet bases, one for each fan/fusion tree.
ms=list(itertools.product((-1,0,1),repeat=5));m_index={m:i for i,m in enumerate(ms)}
@lru_cache(maxsize=None)
def cg(j1,m1,j2,m2,j,m):
    return float(CG(j1,m1,j2,m2,j,m).doit())
channels=[(a,b) for a in (0,1,2) for b in (0,1,2) if abs(a-1)<=b<=a+1]
assert len(channels)==6

def canonical_phase(v):
    k=int(np.argmax(np.abs(v)))
    return -v if v[k]<0 else v

def basis(root):
    r0=root%5;r1=(root+1)%5;rc=(root+2)%5;r3=(root+3)%5;r4=(root+4)%5
    rows=[]
    for a,b in channels:
        v=np.zeros(243)
        for m in ms:
            ma=m[r0]+m[r1];mb=m[r3]+m[r4];mc=m[rc]
            if ma+mc+mb!=0:continue
            z=cg(1,m[r0],1,m[r1],a,ma)*cg(1,m[r3],1,m[r4],b,mb)
            z*=cg(a,ma,1,mc,b,ma+mc)*cg(b,ma+mc,b,mb,0,0)
            v[m_index[m]]=z
        rows.append(canonical_phase(v))
    return np.array(rows)
B=[basis(r) for r in range(5)]
orth_error=max(float(np.max(np.abs(X@X.T-np.eye(6)))) for X in B)
assert orth_error<2e-12
# All fan bases span the same six-dimensional total-singlet space.
P=B[0].T@B[0]
span_error=max(float(np.max(np.abs(X@P-X))) for X in B)
assert span_error<2e-12

# F_r maps fan r to r+2; R_r maps it to r+1 under cyclic leaf rotation.
F=[B[(r+2)%5]@B[r].T for r in range(5)]
perm=[]
for old in ms:
    new=[0]*5
    for i in range(5):new[(i+1)%5]=old[i]
    perm.append(m_index[tuple(new)])
perm=np.array(perm)
R=[]
for r in range(5):
    # Apply new[index]=old[index] directly as a tensor-factor permutation.
    rotated=np.zeros_like(B[r])
    for old_i,new_i in enumerate(perm):rotated[:,new_i]=B[r][:,old_i]
    R.append(B[(r+1)%5]@rotated.T)
unitary_error=max(float(np.max(np.abs(U@U.T-np.eye(6)))) for U in F+R)
# Complete ordered product 0->2->4->1->3->0.
pentagon=F[3]@F[1]@F[4]@F[2]@F[0]
pentagon_error=float(np.max(np.abs(pentagon-np.eye(6))))
comm_errors=[]
for r in range(5):
    left=R[(r+2)%5]@F[r]
    right=F[(r+1)%5]@R[r]
    comm_errors.append(float(np.max(np.abs(left-right))))
comm_error=max(comm_errors)
R5=R[4]@R[3]@R[2]@R[1]@R[0]
R5_error=float(np.max(np.abs(R5-np.eye(6))))

# Rotate back after F to obtain an endomorphism of one basis. It is unitary,
# so its spectral radius is one, not phi: Fibonacci is not read from this spectrum.
E=np.linalg.inv(R[1]@R[0])@F[0]
evals=np.linalg.eigvals(E)
spectral_radius=float(max(abs(evals)))

lines=[
 "M7a-7a dodecahedral H3 / classical-SU(2) F-move interface",
 f"proper dodecahedral rotations={len(rots)}; oriented faces={len(faces)}",
 "five spin-1 legs: total-singlet dimension=6; fan/fusion bases=5",
 f"basis orthonormality error={orth_error:.3e}",
 f"common singlet-span error={span_error:.3e}",
 f"F/R unitarity error={unitary_error:.3e}",
 f"five-F closure error={pentagon_error:.3e}",
 f"C5^5 identity error={R5_error:.3e}",
 f"max [C5,F] error={comm_error:.3e}",
 f"effective unitary F self-map spectral radius={spectral_radius:.15f}",
 f"area ratio b/a={b/a:.15f}; phi={phi:.15f}",
 "all five fan areas=2a+b; F and C5 preserve the area functional exactly",
 "Fibonacci phi is used only as a scalar area ratio, not as an SU(2) representation dimension",
 "no Perron inflation, unique physical measure, Regge stationary point, Hessian, or G result is claimed",
]
print("\n".join(lines),flush=True)
(OUT/"M7a-7a_h3_fmove_interface.txt").write_text("\n".join(lines),encoding="utf-8")
np.savez(OUT/"M7a-7a_h3_fmove_interface.npz",areas=areas,channels=np.array(channels),B=np.array(B),F=np.array(F),R=np.array(R),effective_evals=evals)

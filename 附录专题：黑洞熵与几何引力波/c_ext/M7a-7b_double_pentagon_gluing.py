# -*- coding: utf-8 -*-
"""M7a-7b: glue two adjacent dodecahedral pentagons on their shared spin-1 edge.

Loads the validated M7a-7a bases, identifies the shared edge and its magnetic
index (not an independent duplicate), and constructs the global two-face basis.
"""
from pathlib import Path
import importlib.util,itertools
import numpy as np

ROOT=Path(r"H:\lean\work\bh_entropy_benchmark")
OUT=ROOT/"output"
spec=importlib.util.spec_from_file_location("m7a",ROOT/"c_ext"/"M7a-7a_h3_fmove_interface.py")
m7=importlib.util.module_from_spec(spec);spec.loader.exec_module(m7)

fA=m7.face
# Leaf i is the pentagon side (v_i,v_{i+1}), not an independent vertex spin.
def leaf_edges(face):return [tuple(sorted((face[i],face[(i+1)%5]))) for i in range(5)]
eA=leaf_edges(fA)
fB=None;eB=None;shared=None
for candidate in m7.faces:
    if candidate==fA:continue
    ec=leaf_edges(candidate);common=set(eA)&set(ec)
    if len(common)==1:
        fB=candidate;eB=ec;shared=next(iter(common));break
assert fB is not None
sA=eA.index(shared);sB=eB.index(shared)
# The two oriented pentagons traverse their shared edge in opposite directions.
assert fA[sA]==fB[(sB+1)%5] and fA[(sA+1)%5]==fB[sB]

m7.face=fB
BB=[m7.basis(r) for r in range(5)]
m7.face=fA
BA=m7.B

# Nine distinct edges: five from A and four unshared edges from B.
otherB=[i for i in range(5) if i!=sB]
global_edges=eA+[eB[i] for i in otherB]
assert len(global_edges)==9 and len(set(global_edges))==9
edge_pos={e:i for i,e in enumerate(global_edges)}
global_ms=list(itertools.product((-1,0,1),repeat=9));g_index={m:i for i,m in enumerate(global_ms)}
localA=[];localB=[]
for gm in global_ms:
    ma=[0]*5;mb=[0]*5
    for i,e in enumerate(eA):ma[i]=gm[edge_pos[e]]
    for i,e in enumerate(eB):mb[i]=gm[edge_pos[e]]
    assert ma[sA]==mb[sB]
    localA.append(m7.m_index[tuple(ma)]);localB.append(m7.m_index[tuple(mb)])
localA=np.array(localA);localB=np.array(localB)

def global_basis(rA,rB):
    G=np.zeros((36,len(global_ms)))
    for ia in range(6):
        for ib in range(6):
            G[6*ia+ib]=BA[rA][ia,localA]*BB[rB][ib,localB]
    # Each singlet has weight 1/3 in each shared magnetic sector; the product
    # therefore has squared norm 1/3 after identifying the shared index.
    return math_sqrt3*G

math_sqrt3=float(np.sqrt(3.0))

G00=global_basis(0,0)
orth_error=float(np.max(np.abs(G00@G00.T-np.eye(36))))
assert orth_error<3e-12
P=G00.T@G00
span_errors=[]
for rA,rB in itertools.product(range(5),repeat=2):
    G=global_basis(rA,rB)
    span_errors.append(float(np.max(np.abs(G@P-G))))
span_error=max(span_errors)
assert span_error<3e-12

# Face-local F-moves act on different factors and preserve the same glued span.
comm_errors=[];unitary_errors=[]
for r in range(5):
    FA=np.kron(m7.F[r],np.eye(6));FB=np.kron(np.eye(6),BB[(r+2)%5]@BB[r].T)
    comm_errors.append(float(np.max(np.abs(FA@FB-FB@FA))))
    unitary_errors += [float(np.max(np.abs(FA@FA.T-np.eye(36)))),float(np.max(np.abs(FB@FB.T-np.eye(36))))]

# Geometric H3 rotations stabilizing this unordered adjacent-face pair.
vidx={tuple(np.round(x,8)):i for i,x in enumerate(m7.V0)}
canonical=lambda f:min(f[k:]+f[:k] for k in range(5))
pair={canonical(fA),canonical(fB)}
stabilizer=[]
for R in m7.rots:
    p=[vidx[tuple(np.round(x,8))] for x in m7.V0@R.T]
    images={canonical(tuple(p[i] for i in fA)),canonical(tuple(p[i] for i in fB))}
    if images==pair:stabilizer.append(R)
assert len(stabilizer)>=1

lines=[
 "M7a-7b two-pentagon shared-edge gluing",
 f"face A={fA}; face B={fB}; shared edge={shared}; leaf positions={sA,sB}",
 f"distinct edges after identification={len(global_edges)} (5+5-1)",
 "shared spin j=1 and shared magnetic index identified exactly",
 f"global glued dimension={G00.shape[0]} = 6*6",
 f"global basis orthonormality error={orth_error:.3e}",
 f"25 fan-pair choices common-span error={span_error:.3e}",
 f"two-face F unitarity error={max(unitary_errors):.3e}",
 f"[F_A,F_B] error={max(comm_errors):.3e}",
 f"unordered face-pair geometric stabilizer size={len(stabilizer)}",
 "all 25 fan/fusion-tree choices preserve the same glued global subspace",
 "no area Perron eigenvalue, Regge stationary point, Hessian, or G result is claimed",
]
print("\n".join(lines),flush=True)
(OUT/"M7a-7b_double_pentagon_gluing.txt").write_text("\n".join(lines),encoding="utf-8")
np.savez(OUT/"M7a-7b_double_pentagon_gluing.npz",global_edges=np.array(global_edges),global_basis=G00,span_errors=np.array(span_errors),comm_errors=np.array(comm_errors),stabilizer=np.array(stabilizer))

# -*- coding: utf-8 -*-
"""M7a-5: local 120-cell / 600-cell dual geometry and Regge-angle layering.

Reconstruct the unit 600-cell, its 720 edges and 600 tetrahedral cells.
Dualize: 600-cell vertices -> 120 dodecahedral cells; 600-cell edges ->
720 pentagons; 600-cell tetrahedra -> 600 vertices of the 120-cell.

Checks local Robinson areas and closure, 3D intrinsic edge deficits on the
120-cell boundary, and the distinct 4D exterior bending angle. No claim of a
closed 4D simplicial Regge stationary point is made.
"""
from pathlib import Path
import itertools
import math
import numpy as np
from scipy.linalg import null_space

ROOT = Path(r"H:\lean\work\bh_entropy_benchmark")
OUT = ROOT / "output"
OUT.mkdir(exist_ok=True)
phi = (1 + math.sqrt(5)) / 2

def even_permutations(seq):
    out = []
    for p in set(itertools.permutations(seq)):
        inv = sum(p[i] > p[j] for i in range(4) for j in range(i+1,4))
        if inv % 2 == 0:
            out.append(p)
    return out

# Unit 600-cell: 8 + 16 + 96 vertices.
verts600 = []
for axis in range(4):
    for sign in (-1,1):
        v = [0.0]*4; v[axis] = float(sign); verts600.append(v)
for signs in itertools.product((-0.5,0.5), repeat=4):
    verts600.append(signs)
base = [0.0, 1/(2*phi), 0.5, phi/2]
for perm in even_permutations(base):
    nz = [k for k in range(4) if perm[k] != 0]
    for signs in itertools.product((-1,1), repeat=3):
        v = list(perm)
        for k, s in zip(nz, signs):
            v[k] *= s
        verts600.append(v)
verts600 = np.unique(np.round(np.array(verts600),14), axis=0)
assert verts600.shape == (120,4)
assert np.max(np.abs(np.linalg.norm(verts600,axis=1)-1)) < 2e-13

dots = verts600 @ verts600.T
adj = np.isclose(dots, phi/2, atol=2e-12)
np.fill_diagonal(adj, False)
edges600 = [(i,j) for i in range(120) for j in range(i+1,120) if adj[i,j]]
assert len(edges600) == 720
assert np.all(adj.sum(axis=1) == 12)

# Tetrahedral cells are 4-cliques; enumerate each only at its smallest vertex.
tetra = []
for i in range(120):
    higher = [j for j in range(i+1,120) if adj[i,j]]
    for j,k,l in itertools.combinations(higher,3):
        if adj[j,k] and adj[j,l] and adj[k,l]:
            tetra.append((i,j,k,l))
tetra = sorted(set(tetra))
assert len(tetra) == 600
verts120 = np.array([verts600[list(t)].sum(axis=0) for t in tetra])
verts120 /= np.linalg.norm(verts120,axis=1)[:,None]

# Dual 120-cell edges: tetrahedra sharing a triangular face.
tri_to_tets = {}
for ti,t in enumerate(tetra):
    for tri in itertools.combinations(t,3):
        tri_to_tets.setdefault(tri,[]).append(ti)
edges120 = []
for tets in tri_to_tets.values():
    if len(tets) == 2:
        edges120.append(tuple(tets))
    else:
        raise AssertionError("nonmanifold 600-cell triangle")
assert len(edges120) == 1200

# Cell and face incidence.
cell_tets = [[ti for ti,t in enumerate(tetra) if i in t] for i in range(120)]
assert all(len(x)==20 for x in cell_tets)
face_tets = [[ti for ti,t in enumerate(tetra) if i in t and j in t]
             for i,j in edges600]
assert all(len(x)==5 for x in face_tets)
cell_centers = np.array([verts120[x].mean(axis=0) for x in cell_tets])
face_centers = np.array([verts120[x].mean(axis=0) for x in face_tets])

# Local original-edge adjacency inside a dodecahedral cell.
cell_original_edges = [[] for _ in range(120)]
for t1,t2 in edges120:
    common = sorted(set(tetra[t1]) & set(tetra[t2]))
    assert len(common) == 3
    for c in common:
        cell_original_edges[c].append((t1,t2))
assert all(len(x)==30 for x in cell_original_edges)

# Choose one cell and its twelve pentagonal faces.
c0 = 0
faces_local = []
for fi,(i,j) in enumerate(edges600):
    if i == c0 or j == c0:
        # Order the five dual vertices into a cycle using dual 120-cell edges.
        ts = set(face_tets[fi])
        local_edges = [(a,b) for a,b in edges120 if a in ts and b in ts]
        adj2 = {}
        for a,b in local_edges:
            adj2.setdefault(a,[]).append(b)
            adj2.setdefault(b,[]).append(a)
        assert len(local_edges)==5 and all(len(x)==2 for x in adj2.values())
        start = min(ts)
        order = [start]
        prev,cur = None,start
        for _ in range(5):
            nxt = [x for x in adj2[cur] if x != prev][0]
            if nxt == start:
                break
            order.append(nxt)
            prev,cur = cur,nxt
        assert len(order)==5 and start in adj2[cur]
        faces_local.append((fi,order))
assert len(faces_local)==12

# In-cell outward normals in R4, orthogonal to the pentagon and cell radial normal.
def face_area_and_normal(face_vertices, center, radial):
    pts = verts120[face_vertices]
    fc = pts.mean(axis=0)
    mat = np.vstack([(pts[k]-pts[0]) for k in range(1,5)] + [radial])
    n = null_space(mat).reshape(4)
    if n @ (fc-center) < 0:
        n = -n
    return fc,n

def tri_area_4d(ids):
    p,q,r = verts120[list(ids)]
    u,v = q-p,r-p
    gram = np.array([[u@u,u@v],[u@v,v@v]])
    return math.sqrt(max(0.0,float(np.linalg.det(gram))))/2

a_vals,b_vals = [],[]
closure = np.zeros(4)
total_area = 0.0
face_area0 = None
for fi,order in faces_local:
    fc,n = face_area_and_normal(order,cell_centers[c0],verts600[c0])
    tris = [(order[0],order[k],order[k+1]) for k in (1,2,3)]
    vals = sorted(tri_area_4d(t) for t in tris)
    assert abs(vals[1]-vals[0])/vals[0] < 2e-12
    assert abs(vals[2]/vals[0]-phi) < 2e-12
    if face_area0 is None:
        face_area0 = sum(vals)
    closure += sum(vals)*n
    total_area += sum(vals)
    a_vals.append(vals[0]); b_vals.append(vals[-1])
closure_normalized = np.linalg.norm(closure)/total_area
assert closure_normalized < 2e-13

# 4D internal dihedral between two adjacent dodecahedral cells, from face to cell centers.
fi0 = next(k for k,(i,j) in enumerate(edges600) if i==c0 or j==c0)
i,j = edges600[fi0]
F = face_centers[fi0]
u = cell_centers[i]-F
v = cell_centers[j]-F
angle4 = math.acos(float(np.clip((u@v)/np.linalg.norm(u)/np.linalg.norm(v),-1,1)))
expected4 = 4*math.pi/5
angle4_error = abs(angle4-expected4)
assert angle4_error < 2e-12
exterior4 = math.pi-angle4
normal_angle = math.acos(float(np.clip(verts600[i]@verts600[j],-1,1)))
assert abs(normal_angle-exterior4) < 2e-12

# 3D internal dihedral inside a dodecahedral cell: original edge center to two face centers.
t1,t2 = cell_original_edges[c0][0]
common = sorted(set(tetra[t1]) & set(tetra[t2]))
others = [x for x in common if x != c0]
assert len(others)==2
local_face_ids = []
for x in others:
    e = tuple(sorted((c0,x)))
    local_face_ids.append(edges600.index(e))
E = (verts120[t1]+verts120[t2])/2
u = face_centers[local_face_ids[0]]-E
v = face_centers[local_face_ids[1]]-E
angle3 = math.acos(float(np.clip((u@v)/np.linalg.norm(u)/np.linalg.norm(v),-1,1)))
expected3 = math.acos(-1/math.sqrt(5))
angle3_error = abs(angle3-expected3)
assert angle3_error < 2e-12
# Every original 120-cell edge has three dodecahedral cells (the three 600-cell vertices).
deficit3 = 2*math.pi-3*angle3
assert deficit3 > 0

# Global Robinson counts and normalized geometric functionals.
unique_G,unique_T = 720*2,720
assert unique_G+unique_T == 2160
S3_per_edge_length = 1200*deficit3
corner4_total_per_face_area = 720*exterior4
assert abs(corner4_total_per_face_area-144*math.pi) < 1e-12

np.savez(
    OUT/"M7a-5_120cell_local_gate.npz",
    verts600=verts600,edges600=np.array(edges600),tetra=np.array(tetra),
    verts120=verts120,edges120=np.array(edges120),
    cell_centers=cell_centers,face_centers=face_centers,
    local_faces=np.array([x[0] for x in faces_local]),
    angles=np.array([angle3,angle4,exterior4,deficit3]),
    closure=closure,
)
lines = [
    "M7a-5 local 120-cell / 600-cell dual gate",
    f"600-cell: V={len(verts600)}, E={len(edges600)}, tetrahedra={len(tetra)}",
    f"120-cell: V={len(verts120)}, E={len(edges120)}, pentagons={len(face_tets)}, cells={len(cell_tets)}",
    "local cell: 20 vertices, 30 original edges, 12 pentagons",
    f"Robinson unique triangles: G={unique_G}, T={unique_T}, total={unique_G+unique_T}",
    f"local area-vector closure / total area = {closure_normalized:.3e}",
    f"3D cell dihedral = {angle3:.15f}; expected = {expected3:.15f}; error = {angle3_error:.3e}",
    f"3D original-edge deficit = 2pi-3*angle3 = {deficit3:.15f} rad",
    f"3D Regge sum / edge length = 1200*deficit = {S3_per_edge_length:.15f}",
    f"4D cell dihedral = {angle4:.15f}; expected = {expected4:.15f}; error = {angle4_error:.3e}",
    f"4D exterior bending = pi-angle4 = {exterior4:.15f}; pi/5 = {math.pi/5:.15f}",
    f"4D corner sum / pentagon area = 720*(pi/5) = {corner4_total_per_face_area:.15f}",
    f"face area (local normalization) = {face_area0:.15f}",
]
(OUT/"M7a-5_120cell_local_gate.txt").write_text("\n".join(lines),encoding="utf-8")
print("\n".join(lines))

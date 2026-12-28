# -*- coding: utf-8 -*-
"""M7a-4: dodecahedral Robinson surface closure and curvature gate.

Uses standard regular-dodecahedron circumradius-one coordinates from David
Eberly, Platonic Solids; the twelve pentagons are rebuilt from the convex hull
to avoid face-index transcription ambiguity. Every pentagon is fan-triangulated
vertices. Checks area-vector closure, dihedral classes and Gauss-Bonnet.
This is a 3D boundary / 2D intrinsic surface gate, not a 4D stationary-action
computation.
"""
from pathlib import Path
import itertools
import math
import numpy as np
from scipy.spatial import ConvexHull

ROOT = Path(r"H:\lean\work\bh_entropy_benchmark")
OUT = ROOT / "output"
OUT.mkdir(exist_ok=True)
phi = (1 + math.sqrt(5)) / 2

# Circumradius-one coordinates from Eberly's Platonic Solids.
a0 = 1 / math.sqrt(3)
b0 = math.sqrt((3 - math.sqrt(5)) / 6)
c0 = math.sqrt((3 + math.sqrt(5)) / 6)
V = np.array([
    [a0,a0,a0], [a0,a0,-a0], [a0,-a0,a0], [a0,-a0,-a0],
    [-a0,a0,a0], [-a0,a0,-a0], [-a0,-a0,a0], [-a0,-a0,-a0],
    [b0,c0,0], [-b0,c0,0], [b0,-c0,0], [-b0,-c0,0],
    [c0,0,b0], [c0,0,-b0], [-c0,0,b0], [-c0,0,-b0],
    [0,b0,c0], [0,b0,-c0], [0,-b0,c0], [0,-b0,-c0],
], dtype=float)
# Rebuild the twelve pentagons directly from the convex hull. This avoids any
# vertex-index/face-index transcription ambiguity: coplanar hull triangles are
# merged, and each group's five boundary edges are ordered into a face cycle.
hull = ConvexHull(V)
unassigned = set(range(len(hull.simplices)))
faces = []
while unassigned:
    i = min(unassigned)
    group = [j for j in unassigned
             if np.allclose(hull.equations[j], hull.equations[i], atol=2e-12)]
    for j in group:
        unassigned.remove(j)
    edge_count = {}
    for j in group:
        for u, v in itertools.combinations(hull.simplices[j], 2):
            e = tuple(sorted((int(u), int(v))))
            edge_count[e] = edge_count.get(e, 0) + 1
    boundary = [e for e, count in edge_count.items() if count == 1]
    adj = {}
    for u, v in boundary:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    start = boundary[0][0]
    order = [start]
    prev, current = None, start
    for _ in range(5):
        candidates = [x for x in adj[current] if x != prev]
        nxt = candidates[0]
        if nxt == start:
            break
        order.append(nxt)
        prev, current = current, nxt
    assert len(order) == 5 and start in adj[current]
    face_normal = np.cross(V[order[1]]-V[order[0]], V[order[2]]-V[order[0]])
    if face_normal @ hull.equations[i, :3] < 0:
        order = [order[0]] + list(reversed(order[1:]))
    faces.append(tuple(order))
assert len(faces) == 12 and len(hull.simplices) == 36

def cross(u, v):
    return np.cross(u, v)

def tri_data(ids):
    p, q, r = V[list(ids)]
    n = cross(q-p, r-p)
    twice_area = np.linalg.norm(n)
    return twice_area/2, n/twice_area

def fan_tris(face, root=0):
    order = [face[(root+k) % 5] for k in range(5)]
    return [(order[0],order[k],order[k+1]) for k in (1,2,3)]

# Outward pentagon normals, checked against face centers.
normals = []
for f in faces:
    center = V[list(f)].mean(axis=0)
    n = cross(V[f[1]]-V[f[0]], V[f[2]]-V[f[0]])
    n /= np.linalg.norm(n)
    if n @ center < 0:
        n = -n
    normals.append(n)
normals = np.array(normals)

# All five fan choices on every face have the same area multiset {a,a,phi*a}.
area_multiset_errors = []
a_refs, b_refs = [], []
for f in faces:
    ref_a = None
    for root in range(5):
        vals = np.array([tri_data(t)[0] for t in fan_tris(f, root)])
        vals.sort()
        if ref_a is None:
            ref_a = vals[0]
        ratios = vals / vals[0]
        area_multiset_errors.append(max(abs(ratios[1]-1), abs(ratios[2]-phi)))
    a_refs.append(vals[0])
    b_refs.append(vals[-1])
area_multiset_errors = np.array(area_multiset_errors)
assert np.max(area_multiset_errors) < 2e-14
assert np.ptp(a_refs) < 2e-14

# Global area-vector closure, for every common fan-root offset.
closure_vectors = []
triangles_root0 = []
for root in range(5):
    total_vec = np.zeros(3)
    total_area = 0.0
    for fi, f in enumerate(faces):
        for t in fan_tris(f, root):
            area, _ = tri_data(t)
            total_vec += area * normals[fi]
            total_area += area
            if root == 0:
                triangles_root0.append((fi, t))
    closure_vectors.append(total_vec / total_area)
closure_vectors = np.array(closure_vectors)
closure_max = float(np.max(np.linalg.norm(closure_vectors, axis=1)))
assert closure_max < 2e-15

# Original and triangulated edge accounting.
def edge(i, j):
    return tuple(sorted((i, j)))
original_edges = set()
edge_faces = {}
for fi, f in enumerate(faces):
    for k in range(5):
        e = edge(f[k], f[(k+1) % 5])
        original_edges.add(e)
        edge_faces.setdefault(e, []).append(fi)
tri_edges = set()
for fi, t in triangles_root0:
    for i, j in itertools.combinations(t, 2):
        tri_edges.add(edge(i, j))
diagonal_edges = tri_edges - original_edges
assert (len(original_edges), len(diagonal_edges), len(tri_edges)) == (30,24,54)
assert 20 - len(tri_edges) + len(triangles_root0) == 2

# Dihedral angles: original edges carry the dodecahedral angle; face diagonals are flat.
internal_dihedrals = []
for e, fs in edge_faces.items():
    assert len(fs) == 2
    dot = float(np.clip(normals[fs[0]] @ normals[fs[1]], -1, 1))
    internal_dihedrals.append(math.pi - math.acos(dot))
internal_dihedrals = np.array(internal_dihedrals)
delta_D = math.acos(-1/math.sqrt(5))
dihedral_error = float(np.max(np.abs(internal_dihedrals-delta_D)))
assert dihedral_error < 2e-14

# Intrinsic vertex deficits from the actual triangulated surface angles.
angle_sums = np.zeros(len(V))
for fi, t in triangles_root0:
    for local, idx in enumerate(t):
        others = [t[k] for k in range(3) if k != local]
        u = V[others[0]] - V[idx]
        v = V[others[1]] - V[idx]
        ang = math.acos(float(np.clip((u@v)/np.linalg.norm(u)/np.linalg.norm(v),-1,1)))
        angle_sums[idx] += ang
deficits = 2*math.pi - angle_sums
deficit_error = float(np.max(np.abs(deficits-math.pi/5)))
gauss_bonnet_error = float(abs(deficits.sum()-4*math.pi))
assert deficit_error < 2e-14 and gauss_bonnet_error < 2e-14

# Standard total surface area check based on original edge length.
e0 = next(iter(original_edges))
s = np.linalg.norm(V[e0[0]]-V[e0[1]])
standard_area = 3*math.sqrt(25+10*math.sqrt(5))*s*s
triangulated_area = sum(tri_data(t)[0] for fi,t in triangles_root0)
area_error = abs(triangulated_area-standard_area)/standard_area
assert area_error < 2e-14

np.savez(
    OUT / "M7a-4_dodeca_surface_gate.npz",
    vertices=V, faces=np.array(faces), normals=normals,
    closure_vectors=closure_vectors, deficits=deficits,
    internal_dihedrals=internal_dihedrals,
    original_edges=np.array(sorted(original_edges)),
    diagonal_edges=np.array(sorted(diagonal_edges)),
    triangles=np.array([t for fi,t in triangles_root0]),
    triangle_face=np.array([fi for fi,t in triangles_root0]),
)
lines = [
    "M7a-4 dodecahedral Robinson surface gate",
    f"phi = {phi:.16f}",
    f"max fan area-multiset error = {np.max(area_multiset_errors):.3e}",
    f"max normalized area-vector closure = {closure_max:.3e}",
    f"V,E,F = 20,{len(tri_edges)},{len(triangles_root0)}; Euler = {20-len(tri_edges)+len(triangles_root0)}",
    f"original edges / flat diagonals = {len(original_edges)} / {len(diagonal_edges)}",
    f"internal dodecahedral dihedral = {delta_D:.15f} rad; max error = {dihedral_error:.3e}",
    f"flat diagonal angle = pi = {math.pi:.15f}",
    f"vertex deficit = pi/5 = {math.pi/5:.15f}; max error = {deficit_error:.3e}",
    f"sum deficits = {deficits.sum():.15f}; 4pi = {4*math.pi:.15f}; error = {gauss_bonnet_error:.3e}",
    f"relative standard-area error = {area_error:.3e}",
]
(OUT / "M7a-4_dodeca_surface_gate.txt").write_text("\n".join(lines),encoding="utf-8")
print("\n".join(lines))

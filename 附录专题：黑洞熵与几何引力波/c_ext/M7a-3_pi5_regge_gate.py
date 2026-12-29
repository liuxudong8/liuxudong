# -*- coding: utf-8 -*-
"""M7a-3: C5-equivariant Pi5 / area-angle Regge measure gate.

Family (r1>0, r2=rho*r1>=0):
 v_k = r1*(cos(k theta),sin(k theta),0,0)
       + r2*(0,0,cos(2*k theta),sin(2*k theta)), theta=2*pi/5.
Pi5 projects to the first plane. At r1=r2 the simplex is regular.
For nonzero r1,r2 the five vertices span a nondegenerate 4-simplex.

The test asks whether projected and physical triangle area measures can agree
up to one common scale. The answer is reduced to the edge ratio q=l2/l1.
"""
from pathlib import Path
import itertools
import math
import numpy as np
import sympy as sp

ROOT = Path(r"H:\lean\work\bh_entropy_benchmark")
OUT = ROOT / "output"
OUT.mkdir(exist_ok=True)
phi = (1 + sp.sqrt(5)) / 2
theta = 2 * sp.pi / 5
c1 = sp.cos(theta)
c2 = sp.cos(2 * theta)
A = sp.simplify(2 * (1 - c1))  # projected pentagon side^2 / r1^2
B = sp.simplify(2 * (1 - c2))  # projected diagonal^2 / r1^2
assert sp.simplify(B - phi**2 * A) == 0

rho = sp.symbols("rho", positive=True)
# l1: edge orbit k->k+1; l2: edge orbit k->k+2.
l1sq = sp.simplify(A + B * rho**2)
l2sq = sp.simplify(B + A * rho**2)
q2 = sp.simplify(l2sq / l1sq)
q2_expected = (phi**2 + rho**2) / (1 + phi**2 * rho**2)
assert sp.simplify(q2 - q2_expected) == 0
assert sp.simplify(q2.subs(rho, 1) - 1) == 0

q = sp.symbols("q", positive=True)
# G=(l1,l1,l2), T=(l1,l2,l2); Heron/isosceles areas.
area_G_normalized = q * sp.sqrt(4 - q**2) / 4  # divide by l1^2
area_T_normalized = sp.sqrt(4 * q**2 - 1) / 4
R_q = sp.simplify(area_T_normalized / area_G_normalized)
assert sp.simplify(R_q.subs(q, 1) - 1) == 0
assert sp.simplify(R_q.subs(q, phi) - phi) == 0
assert sp.simplify(R_q.subs(q, 1 / phi) - 1 / phi) == 0

# Direct area-ratio matching requires q=phi, which in the C5 family implies rho=0.
match_equation = sp.simplify(q2 - phi**2)
assert sp.simplify(match_equation - rho**2 * (1 - phi**4) / (1 + phi**2 * rho**2)) == 0
# Therefore for finite positive rho no solution exists; rho=0 is the planar limit.

# Projected regular-pentagon Robinson areas, radius r1=1.
s = sp.sqrt(A)
d = sp.sqrt(B)
a_proj = sp.simplify(s**2 * sp.sin(2 * sp.pi / 5) / 2)
b_proj = sp.simplify(d**2 * sp.sin(sp.pi / 5) / 2)
assert sp.simplify(sp.trigsimp(b_proj / a_proj - phi)) == 0

# Enumerate the ten projected faces of the regular 4-simplex.
def vertices(r1, r2):
    out = []
    for k in range(5):
        t = 2 * math.pi * k / 5
        out.append([r1 * math.cos(t), r1 * math.sin(t),
                    r2 * math.cos(2 * t), r2 * math.sin(2 * t)])
    return np.array(out, dtype=float)

def area2(p, q_, r):
    u, v = q_ - p, r - p
    return abs(u[0] * v[1] - u[1] * v[0]) / 2

def area3or4(p, q_, r):
    u, v = q_ - p, r - p
    gram = np.array([[u @ u, u @ v], [u @ v, v @ v]])
    return math.sqrt(max(0.0, float(np.linalg.det(gram)))) / 2

v_reg = vertices(1.0, 1.0)
triangles = list(itertools.combinations(range(5), 3))
proj_areas = np.array([area2(*(v_reg[list(t), :2])) for t in triangles])
phys_areas = np.array([area3or4(*(v_reg[list(t)])) for t in triangles])
proj_sorted = np.sort(proj_areas / float(a_proj))
assert np.allclose(proj_sorted, [1]*5 + [float(phi)]*5, rtol=2e-14, atol=2e-14)
assert np.ptp(phys_areas) < 1e-13

# Naive test: replace regular physical areas by projected areas while retaining
# regular tetrahedral angles (cos(dihedral)=1/3) in N_i=A_i-sum_j A_j/3.
# A zero residual would be necessary for this naive area substitution to close.
closure_residuals = []
for omitted in range(5):
    tetra = [k for k in range(5) if k != omitted]
    faces = [tuple(t) for t in itertools.combinations(tetra, 3)]
    vals = np.array([proj_areas[triangles.index(t)] for t in faces])
    res = vals - (vals.sum() - vals) / 3
    closure_residuals.extend(res / vals.mean())
closure_residuals = np.array(closure_residuals)
naive_closure_max = float(np.max(np.abs(closure_residuals)))
assert naive_closure_max > 0.1

# Numeric scans of the exact C5 family.
rows = []
for rv in [0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 10.0]:
    qv = math.sqrt(float(q2.subs(rho, rv)))
    Rv = float(R_q.subs(q, qv))
    Jratio = float(phi) / Rv
    volume_ratio = rv**2  # V4(r1,r2)/V4(r1,0) is proportional to rho^2 at fixed r1.
    rows.append([rv, qv, Rv, Jratio, volume_ratio])
rows = np.array(rows)
assert np.all(rows[:, 2] < float(phi) + 1e-14)
assert np.all(rows[:, 2] > 1 / float(phi) - 1e-14)

np.savez(
    OUT / "M7a-3_pi5_regge_gate.npz",
    triangles=np.array(triangles), projected_areas=proj_areas,
    physical_areas_regular=phys_areas,
    projected_area_ratio_sorted=proj_sorted,
    naive_closure_residuals=closure_residuals,
    scan=rows,
)
lines = [
    "M7a-3 Pi5 / area-angle Regge exact gate",
    f"A = {A}; B = {B}; B/A = {sp.simplify(B/A)}",
    "q^2 = l2^2/l1^2 = (phi^2+rho^2)/(1+phi^2*rho^2)",
    f"q^2(rho=1) = {q2.subs(rho,1)}",
    f"R(q=phi)-phi = {sp.simplify(R_q.subs(q,phi)-phi)}",
    "q^2-phi^2 = rho^2*(1-phi^4)/(1+phi^2*rho^2)",
    "Finite positive rho: no direct area-ratio match; rho=0 is degenerate planar limit.",
    f"projected b/a-phi = {sp.simplify(sp.trigsimp(b_proj/a_proj-phi))}",
    f"ten projected areas / a (sorted) = {np.round(proj_sorted,14).tolist()}",
    f"regular physical area spread = {np.ptp(phys_areas):.3e}",
    f"naive projected-area closure max residual = {naive_closure_max:.12f}",
    "columns: rho, q, R=A_T/A_G, J_T/J_G=phi/R, relative nondegeneracy rho^2",
    str(np.array2string(rows, precision=12)),
]
(OUT / "M7a-3_pi5_regge_gate.txt").write_text("\n".join(lines), encoding="utf-8")
print("\n".join(lines))

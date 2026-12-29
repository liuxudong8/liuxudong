# -*- coding: utf-8 -*-
"""M7a-2: regular-dodecahedron / Robinson-triangle area gate.

Exact checks:
1. A regular pentagon fan triangulation has area multiset {a,a,phi*a}.
2. The dodecahedral convention G=(1,1,phi), T=(phi,phi,1) is compatible
   with phi-inflation and the Fibonacci-squared substitution matrix.
3. The Perron fixed point gives an average pure area per triangle.
4. The triangulated dodecahedron has the expected Euler characteristic.

This is a classical convex-geometry result, not yet an SU(2) spectrum
identification or a 4-simplex stationary-action result.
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
# Edge length s=1. G: two sides s and diagonal phi*s, apex angle 108 deg.
# T: two diagonals phi*s and side s, apex angle 36 deg.
a = sp.sin(2 * sp.pi / 5) / 2
b = phi**2 * sp.sin(sp.pi / 5) / 2
ratio_residual = sp.simplify(sp.trigsimp(b / a - phi))
assert ratio_residual == 0

# Exact area conservation under linear inflation phi.
area_residual_T = sp.simplify(phi**2 * b - (2 * b + a))
area_residual_G = sp.simplify(phi**2 * a - (b + a))
assert area_residual_T == 0 and area_residual_G == 0

M = sp.Matrix([[1, 1], [1, 0]])
M2 = sp.simplify(M**2)
assert M2 == sp.Matrix([[2, 1], [1, 1]])
perron = sp.Matrix([phi, 1])  # (T,G)
assert sp.simplify(M2 * perron - phi**2 * perron) == sp.zeros(2, 1)

P_fixed = sp.simplify((phi * b + a) / ((phi + 1) * a))
P_expected = (5 - sp.sqrt(5)) / 2
assert sp.simplify(P_fixed - P_expected) == 0
P_seed = sp.simplify((2 * a + b) / (3 * a))

# Standard dodecahedron surface area check for edge length one.
surface_triangulated = sp.simplify(12 * (2 * a + b))
surface_standard = 3 * sp.sqrt(25 + 10 * sp.sqrt(5))
surface_residual = sp.simplify(surface_triangulated - surface_standard)
assert surface_residual == 0

# Numerically enumerate all five no-Steiner fan triangulations.
R = 1 / (2 * math.sin(math.pi / 5))
verts = np.array([
    [R * math.cos(math.pi / 2 + 2 * math.pi * k / 5),
     R * math.sin(math.pi / 2 + 2 * math.pi * k / 5)]
    for k in range(5)
])

def tri_area(p, q, r):
    u, v = q - p, r - p
    return abs(u[0] * v[1] - u[1] * v[0]) / 2

fan_rows = []
for root in range(5):
    order = [(root + k) % 5 for k in range(5)]
    tris = [(order[0], order[k], order[k + 1]) for k in (1, 2, 3)]
    areas = np.array([tri_area(*(verts[list(t)])) for t in tris])
    fan_rows.append(areas)
    assert np.allclose(np.sort(areas / float(a)), [1, 1, float(phi)], atol=2e-15)
fan_areas = np.array(fan_rows)

V, E, F = 20, 54, 36
assert V - E + F == 2
counts = {"T": 12, "G": 24}

np.savez(
    OUT / "M7a-2_dodeca_robinson_gate.npz",
    fan_areas=fan_areas,
    a_numeric=float(a), b_numeric=float(b), phi_numeric=float(phi),
    P_fixed_numeric=float(P_fixed), P_seed_numeric=float(P_seed),
    M2=np.array(M2, dtype=int),
    perron_numeric=np.array([float(phi), 1.0]),
    euler=np.array([V, E, F]),
    counts=np.array([counts["T"], counts["G"]]),
)

lines = [
    "M7a-2 dodecahedron / Robinson exact gate",
    f"phi = {phi}",
    f"a = {a} = {float(a):.16f}",
    f"b = {b} = {float(b):.16f}",
    f"b/a - phi = {ratio_residual}",
    f"phi^2*b-(2*b+a) = {area_residual_T}",
    f"phi^2*a-(b+a) = {area_residual_G}",
    f"M^2 = {M2.tolist()}",
    f"P_fixed = {P_expected} = {float(P_fixed):.16f}",
    f"P_seed = {P_seed} = {float(P_seed):.16f}",
    f"surface residual = {surface_residual}",
    f"V,E,F = {(V,E,F)}; Euler = {V-E+F}",
    f"initial (T,G) = {(counts['T'],counts['G'])}",
    "fan areas / a (rows are fan roots):",
    str(np.round(fan_areas / float(a), 15)),
]
(OUT / "M7a-2_dodeca_robinson_gate.txt").write_text("\n".join(lines), encoding="utf-8")
print("\n".join(lines))

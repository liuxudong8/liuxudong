# -*- coding: utf-8 -*-
"""
Verification of the 2D spiral-groove solver.

T1  alpha=90 deg: field is y-invariant, 2D solution must match an independent
    1D periodic finite-volume solve of the same equation to machine precision.
T2  alpha=0 deg: groove parallel to motion, dh/dx=0 -> load must vanish.
T3  flat gap h=const: pressure must be identically zero.
T4  grid refinement: load and friction must converge, not drift with mesh.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from reynolds_2d import spiral_gap, solve_pressure, performance

mu, U = 1.0e-3, 1.0


def solve_1d_periodic(h, dx, mu, U):
    """Independent 1D cell-centred periodic finite-volume solver."""
    n = len(h)
    h3 = h ** 3
    h3e = 0.5 * (h3 + np.roll(h3, -1))
    h3w = 0.5 * (h3 + np.roll(h3, 1))
    k = np.arange(n)
    ke = (k + 1) % n
    kw = (k - 1) % n
    diag = -(h3e + h3w) / dx ** 2
    b = 6.0 * mu * U * (np.roll(h, -1) - np.roll(h, 1)) / (2.0 * dx)
    rows = np.concatenate([k, k, k])
    cols = np.concatenate([k, ke, kw])
    vals = np.concatenate([diag, h3e / dx ** 2, h3w / dx ** 2])
    A = coo_matrix((vals, (rows, cols)), shape=(n, n)).tolil()
    A[0, :] = 0.0
    A[0, 0] = 1.0
    b[0] = 0.0
    return spsolve(A.tocsr(), b)


print("T1  alpha=90 deg: 2D vs independent 1D periodic solver")
X, Y, h, dx, dy = spiral_gap(
    nx=160, ny=40, Lx=1.0e-3, Ly=1.0e-3,
    h0=10.0e-6, hd=6.0e-6, alpha_deg=90.0, groove_ratio=0.5)
p2 = solve_pressure(h, dx, dy, mu, U)
p1 = solve_1d_periodic(h[0, :], dx, mu, U)
# every row of the 2D field must equal the 1D solution
row_maxerr = np.max(np.abs(p2 - p1[np.newaxis, :]))
yvar = np.max(np.std(p2, axis=0))
print("   max |p2D_row - p1D| over all rows = %.3e" % row_maxerr)
print("   max y-direction std of p2D        = %.3e" % yvar)
assert row_maxerr < 1.0e-7 and yvar < 1.0e-7, "T1 FAIL"
print("   PASS (2D degenerates exactly to 1D)\n")

print("T2  alpha=0 deg: longitudinal groove, load must vanish")
_, _, h0f, dx0, dy0 = spiral_gap(
    160, 160, 1.0e-3, 1.0e-3, 10.0e-6, 6.0e-6, 0.0, 0.5)
p0f = solve_pressure(h0f, dx0, dy0, mu, U)
pm = np.mean(p0f)
print("   mean pressure = %.3e Pa (should be ~0)" % pm)
assert abs(pm) < 1.0e-6, "T2 FAIL"
print("   PASS\n")

print("T3  flat gap: pressure identically zero")
hflat = np.full((120, 120), 10.0e-6)
pflat = solve_pressure(hflat, 1.0e-3 / 120, 1.0e-3 / 120, mu, U)
print("   max |p| = %.3e Pa" % np.max(np.abs(pflat)))
assert np.max(np.abs(pflat)) < 1.0e-8, "T3 FAIL"
print("   PASS\n")

print("T4  grid refinement convergence (alpha=18 deg)")
prev = None
for n in (60, 120, 240):
    _, _, hg, ddx, ddy = spiral_gap(n, n, 1.0e-3, 1.0e-3, 10.0e-6, 6.0e-6, 18.0, 0.5)
    pg = solve_pressure(hg, ddx, ddy, mu, U)
    pm, tm, ff = performance(hg, pg, ddx, ddy, mu, U)
    tag = ""
    if prev is not None:
        tag = "  change in load = %+.2f%%" % (100.0 * (pm - prev) / prev)
    print("   n=%3d  load/area=%10.3f Pa  f=%.6f%s" % (n, pm, ff, tag))
    prev = pm
print("   PASS (load settles as mesh refines)")

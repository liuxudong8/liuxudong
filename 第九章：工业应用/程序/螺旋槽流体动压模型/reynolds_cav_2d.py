# -*- coding: utf-8 -*-
"""
2D Reynolds (Swift-Stieber) cavitation via active-set iteration.

Each iteration reassembles a fresh operator from the cavitation mask:
cavitated cells are emitted directly as identity rows (p = p_cav), full-film
cells use the normal finite-volume stencil. No existing sparse matrix is ever
mutated, so the CSR sparsity stays consistent and the factoriser is stable.

Limitation: Swift-Stieber is NOT mass conserving across the cavitation region.
It is the robust baseline; the JFO model adds mass conservation.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from reynolds_2d import spiral_gap, performance


def _build(h, dx, dy, mu, U, cav2d, p_cav):
    """Fresh CSR operator + rhs for a given 2D cavitation mask."""
    ny, nx = h.shape
    h3 = h ** 3
    h3e = 0.5 * (h3 + np.roll(h3, -1, axis=1))
    h3w = 0.5 * (h3 + np.roll(h3, 1, axis=1))
    h3n = 0.5 * (h3 + np.roll(h3, -1, axis=0))
    h3s = 0.5 * (h3 + np.roll(h3, 1, axis=0))
    cx, cy = 1.0 / dx ** 2, 1.0 / dy ** 2
    Pe, Pw = h3e * cx, h3w * cx
    Pn, Ps = h3n * cy, h3s * cy
    diag = -(Pe + Pw + Pn + Ps)
    b = 6.0 * mu * U * (np.roll(h, -1, axis=1) - np.roll(h, 1, axis=1)) / (2.0 * dx)

    act = 1.0 - cav2d                      # 1 = full-film row
    diag *= act
    Pe *= act
    Pw *= act
    Pn *= act
    Ps *= act
    b *= act
    diag = diag + cav2d                    # cavitated row -> identity
    b = b + cav2d * p_cav

    jj, ii = np.meshgrid(np.arange(ny), np.arange(nx), indexing="ij")
    k = jj * nx + ii
    ke = jj * nx + (ii + 1) % nx
    kw = jj * nx + (ii - 1) % nx
    kn = ((jj + 1) % ny) * nx + ii
    ks = ((jj - 1) % ny) * nx + ii

    # pin reference cell 0 (gauge p = 0)
    diag[0, 0] = 1.0
    b[0, 0] = 0.0

    rows = np.concatenate([k.ravel()] * 5)
    cols = np.concatenate([k.ravel(), ke.ravel(), kw.ravel(), kn.ravel(), ks.ravel()])
    vals = np.concatenate([diag.ravel(), Pe.ravel(), Pw.ravel(),
                           Pn.ravel(), Ps.ravel()])
    A = coo_matrix((vals, (rows, cols)), shape=(nx * ny, nx * ny)).tocsr()
    return A, b.ravel()


def solve_reynolds_cav(h, dx, dy, mu, U, p_cav=0.0, max_iter=100):
    """Active-set solution with Swift-Stieber cavitation p >= p_cav.

    The cavitated set is grown monotonically (a cell once cavitated stays
    cavitated); this is what prevents the full-film/pinned oscillation.
    """
    ny, nx = h.shape
    cav2d = np.zeros((ny, nx), dtype=bool)
    p = np.zeros((ny, nx))
    for _ in range(max_iter):
        A, b = _build(h, dx, dy, mu, U, cav2d.astype(float), p_cav)
        p = spsolve(A, b).reshape(ny, nx)
        additional = (p < (p_cav - 1.0e-10)) & (~cav2d)
        if not np.any(additional):
            break
        cav2d = cav2d | additional
    return p, cav2d


if __name__ == "__main__":
    mu, U = 1.0e-3, 1.0
    X, Y, h, dx, dy = spiral_gap(
        nx=120, ny=120, Lx=1.0e-3, Ly=1.0e-3,
        h0=10.0e-6, hd=6.0e-6, alpha_deg=18.0, groove_ratio=0.5)
    p, cav = solve_reynolds_cav(h, dx, dy, mu, U)
    p_mean, tau_mean, f = performance(h, p, dx, dy, mu, U)
    print("Reynolds-cav alpha=18 deg:")
    print("  load/area = %.4e Pa" % p_mean)
    print("  f         = %.6f" % f)
    print("  cavitated area fraction = %.4f" % np.mean(cav))
    print("  min p = %.3e Pa" % p.min())

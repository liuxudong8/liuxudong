# -*- coding: utf-8 -*-
"""验证 φ⁺ 的 σ 对称性, 及投影到 σ⁺ 空间后 series 常数项."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, sigma_matrix, matvec)
from l11_series import (f2padic, modinv, teichmuller, alpha_ordinary, Lambda11,
                        e_bounds, series_lp, fmt_series)

N = 11
reps, idx, rel_rows = build_space(N, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
print("free3:", free3)

# σ 矩阵在 free3 上的表示
S = sigma_matrix(reps, N)
S_free = [[0] * len(free3) for _ in range(len(free3))]
for k, fk in enumerate(free3):
    e = [0] * len(reps)
    e[fk] = 1
    w = class_coords(matvec(S, e), ech3, free3)
    for l, fl in enumerate(free3):
        S_free[l][k] = w[l]

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]   # λ⁺
phi_m = [F(-1, 2), F(0), F(0)]          # λ⁻
# 对偶作用: (σ^t·φ)(x) = φ(σ·x).  M⁺ 泛函满足 σ^t·φ = φ.
def actT(M, v):
    return [sum(M[j][i] * v[j] for j in range(len(v))) for i in range(len(M))]
Sp = actT(S_free, phi_p)
Sm = actT(S_free, phi_m)
print("S^t·φ⁺ =", Sp, "  φ⁺? (σ⁺ 对称)", Sp == phi_p)
print("S^t·φ⁻ =", Sm, "  φ⁻? (σ⁻ 对称)", Sm == phi_m)
proj_p = [(phi_p[i] + Sp[i]) / 2 for i in range(3)]
proj_m = [(phi_m[i] + Sm[i]) / 2 for i in range(3)]
print("proj_σ⁺(φ⁺) =", proj_p)
print("proj_σ⁺(φ⁻) =", proj_m)

# 用投影后 φ 跑 series
lam_p = Lambda11(11, proj_p)
out = series_lp(p=3, ap=-1, lam=lam_p, real_components=1, n=3, prec=5, eta=0, c_bound=0)
print("projected φ⁺ series(3):", fmt_series(out, 3))
lam_m = Lambda11(11, proj_m)
out2 = series_lp(p=3, ap=-1, lam=lam_m, real_components=1, n=3, prec=5, eta=0, c_bound=0)
print("projected φ⁻ series(3):", fmt_series(out2, 3))
print("Sage 期望              : 2+3+3^2+2·3^3+O(3^5) + (1+3+O(3^2))T + (1+2·3+O(3^2))T^2 + O(3)T^3 + O(3)T^4")

# -*- coding: utf-8 -*-
"""系列深层诊断: λ 手算链 vs 实现; μ1/μ2 精确值恒定性."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, norm)
from l11_series import (f2padic, modinv, teichmuller, alpha_ordinary, Lambda11)

N = 11
reps, idx, rel_rows = build_space(N, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam_r(r):
    w = expand_path(None, r, reps, N)
    w3 = class_coords(w, ech3, free3)
    return sum(phi_p[k] * w3[k] for k in range(3))

# 1) 手算链: {∞, 1/27} = (27:1)?  expand_path 实现
print("λ⁺(1/27) =", lam_r(F(1, 27)), " λ⁺(1/9) =", lam_r(F(1, 9)))
print("λ⁺(2/27) =", lam_r(F(2, 27)), " λ⁺(2/9) =", lam_r(F(2, 9)))
print("λ⁺(26/27) =", lam_r(F(26, 27)), " (应 = λ(1/27)? 对称)")

# 手算 1/27 链: 连分数 [0;27], 链 = (27:1)
w1 = expand_path(None, F(1, 27), reps, N)
nz = [(reps[i], w1[i]) for i in range(len(reps)) if w1[i] != 0]
print("expand_path(∞,1/27) 非零:", nz)
# 手算 26/27: 26/27 = [0;1,26]? 26/27: 1/(26/27)=27/26=1+1/26 -> [0;1,26]
w2 = expand_path(None, F(26, 27), reps, N)
nz2 = [(reps[i], w2[i]) for i in range(len(reps)) if w2[i] != 0]
print("expand_path(∞,26/27) 非零:", nz2)

# 2) μ1_j, μ2_j 精确值 (α⁻³·(λ1 − λ2/α)), 不取模
alpha = alpha_ordinary(-1, 3, 7)
pk = 3 ** 7
ainv = modinv(alpha, pk)
zn = pow(ainv, 3, pk)
print("\nzn = α⁻³ mod 3⁷ =", zn, " α =", alpha)
gamma = 4
gp = 1
vals = []
for j in range(9):
    b1 = teichmuller(1, 3, 7) * gp
    b2 = teichmuller(2, 3, 7) * gp
    l11 = lam_r(F(b1 % 27, 27)); l12 = lam_r(F(b1 % 9, 9))
    l21 = lam_r(F(b2 % 27, 27)); l22 = lam_r(F(b2 % 9, 9))
    mu1 = zn * (l11 - l12 / alpha) % pk  # 用精确分数/α, 再取模
    mu2 = zn * (l21 - l22 / alpha) % pk
    vals.append((mu1, mu2))
    print("j=%d b1=%d b2=%d λ1(1/27)=%s λ1(1/9)=%s λ2(1/27)=%s λ2(1/9)=%s μ1=%s μ2=%s s=%s" %
          (j, b1, b2, l11, l12, l21, l22, mu1, mu2, (mu1 + mu2) % pk))
    gp *= gamma

# 3) 关键: λ(1/27) vs λ(1/9) 的"精确分数", 检查 μ1 的整部
print("\nλ⁺(1/27) 精确 =", lam_r(F(1, 27)), " λ⁺(1/9) 精确 =", lam_r(F(1, 9)))
print("λ⁺(8/27) 精确 =", lam_r(F(8, 27)), " (b=8)")
print("λ⁺(b1_j/27) 随 j 的精确值:")
for j in range(9):
    b1 = teichmuller(1, 3, 7) * (4 ** j)
    print("  j=%d b1=%d λ=%s" % (j, b1, lam_r(F(b1 % 27, 27))))

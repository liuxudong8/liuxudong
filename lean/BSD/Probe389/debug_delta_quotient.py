# -*- coding: utf-8 -*-
"""决定性实验: λ 求值应在 M = M̂/δ (含边界关系, 2 维商) 上进行.
锚 22 值重拟合 φ (2 维), 重跑 series, 看是否命中 Sage T⁰=68.
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path
from l11_series import f2padic, modinv, alpha_ordinary, series_lp, fmt_series

N = 11
# 含边界关系: 2-term + 3-term + δ 行 → 商 = H₁ (2 维)
reps, idx, rel_rows = build_space(N, include_boundary=True)
n = len(reps)
ech = gaussian(rel_rows)
_, free = kernel_basis(ech, n)
print("含δ关系商 free:", free, " 商维:", len(free))

def lam_r(r, phi, free):
    w = expand_path(None, r, reps, N)
    wq = class_coords(w, ech, free)
    return sum(phi[k] * wq[k] for k in range(len(free)))

# 锚: Mplus(1/i), i=1..11 → r = 0, 1/2, ..., 1/11
plus = [F(1,5), F(-4,5), F(-3,10), F(7,10), F(6,5), F(6,5),
        F(7,10), F(-3,10), F(-4,5), F(1,5), F(0)]
r_list = [F(0)] + [F(1, i) for i in range(2, 12)]

# 2 维拟合
W = [class_coords(expand_path(None, r, reps, N), ech, free) for r in r_list]
K = len(free)
A = [[sum(W[i][k] * W[i][l] for i in range(len(r_list))) for l in range(K)] for k in range(K)]
b = [sum(W[i][k] * plus[i] for i in range(len(r_list))) for k in range(K)]
aug = [A[i] + [b[i]] for i in range(K)]
echf = gaussian(aug)
phi = [F(0)] * K
for row in reversed(echf):
    p = next((c for c in range(K + 1) if row[c] != 0), None)
    if p is None or p == K:
        continue
    s = sum(row[j] * phi[j] for j in range(p + 1, K))
    phi[p] = (row[K] - s) / row[p]
resid = [plus[i] - sum(phi[k] * W[i][k] for k in range(K)) for i in range(len(r_list))]
print("φ (2维含δ商) =", phi, " 残差全0?", all(r == 0 for r in resid))

# 抽查 series 点
for r in [F(1,27), F(4,27), F(16,27), F(1,9), F(4,9)]:
    print("λ(%s) = %s" % (r, lam_r(r, phi, free)))

# 重跑 series
class Lam2:
    def __init__(self, phi, free):
        self.phi = phi; self.free = free
    def __call__(self, r):
        w = expand_path(None, r, reps, N)
        wq = class_coords(w, ech, free)
        return sum(self.phi[k] * wq[k] for k in range(len(free)))
lam = Lam2(phi, free)
out = series_lp(p=3, ap=-1, lam=lam, real_components=1, n=3, prec=5, eta=0, c_bound=0)
print("含δ商 series(3):", fmt_series(out, 3))
print("Sage 期望        : 2+3+3^2+2·3^3+O(3^5) + (1+3+O(3^2))T + (1+2·3+O(3^2))T^2 + O(3)T^3 + O(3)T^4")

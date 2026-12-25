# -*- coding: utf-8 -*-
"""
决定性实验: 锚点 r=1 必须按 eclib 归约语义取 r=0 (M(1)=M(0)).
旧: r_list=[1,1/2,...,1/11] (未归约) → φ⁺=[-1/2,-1,1/5] → Σ s_j = 144.
新: r_list=[0,1/2,...,1/11] (归约) → φ⁺' → 重算 series, 是否 = 68?
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, reduce_v)
from l11_series import (modinv, f2padic, teichmuller, alpha_ordinary, e_bounds)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
K = len(free3)

anchors_plus = [F(1,5), F(-4,5), F(-3,10), F(7,10), F(6,5), F(6,5),
                F(7,10), F(-3,10), F(-4,5), F(1,5), F(0)]

def fit(phi_anchor, rlist):
    W = [class_coords(expand_path(None, r, reps, Nv), ech3, free3) for r in rlist]
    A = [[sum(W[i][k] * W[i][l] for i in range(len(rlist))) for l in range(K)] for k in range(K)]
    b = [sum(W[i][k] * phi_anchor[i] for i in range(len(rlist))) for k in range(K)]
    aug = [A[i] + [b[i]] for i in range(K)]
    echf = gaussian(aug)
    ph = [F(0)] * K
    for row in reversed(echf):
        p = next((c for c in range(K + 1) if row[c] != 0), None)
        if p is None or p == K:
            continue
        s = sum(row[j] * ph[j] for j in range(p + 1, K))
        ph[p] = (row[K] - s) / row[p]
    resid = [phi_anchor[i] - sum(ph[k] * W[i][k] for k in range(K)) for i in range(len(rlist))]
    return ph, resid, W

# --- 旧 (r=1 未归约) ---
old_r = [F(1, i) for i in range(1, 12)]
phi_old, res_old, _ = fit(anchors_plus, old_r)
print("旧 r_list=[1,1/2,...]:  φ =", [str(x) for x in phi_old], " 残差全0:", all(x == 0 for x in res_old))

# --- 新 (r=1 → 0 归约) ---
new_r = [F(0)] + [F(1, i) for i in range(2, 12)]
phi_new, res_new, W_new = fit(anchors_plus, new_r)
print("新 r_list=[0,1/2,...]:  φ =", [str(x) for x in phi_new], " 残差全0:", all(x == 0 for x in res_new))
for i, r in enumerate(new_r):
    print("  r=%-4s W=%s anchor=%s" % (str(r), [str(x) for x in W_new[i]], anchors_plus[i]))

# --- 用新 φ 重算 series ---
p, ap = 3, -1
n, prec = 3, 5
p_power = p ** (n - 1)
bounds = [None] + [b for b in e_bounds(n - 1, prec, p)[1:]]
padic_prec = max(bounds[1:]) + 5
pk = p ** padic_prec
alpha = alpha_ordinary(ap, p, padic_prec)
alpha_inv = modinv(alpha, pk)
zn = pow(alpha_inv, n, pk)
teich = [teichmuller(a, p, padic_prec) for a in range(p)]
w = p ** (n - 1)
gamma = 1 + p

def lam(ph, r):
    w3 = class_coords(expand_path(None, r, reps, Nv), ech3, free3)
    return sum(ph[k] * w3[k] for k in range(K))

def series_sum(ph):
    total = 0
    for j in range(p_power):
        gp = pow(gamma, j)
        s = 0
        for a in range(1, p):
            b = teich[a] * gp
            l1 = lam(ph, F(b % (p * w), p * w))
            l2 = lam(ph, F(b % w, w))
            mu = zn * (f2padic(l1, pk) - f2padic(l2, pk) * alpha_inv) % pk
            s = (s + mu) % pk
        total = (total + s) % pk
    return total

tgt = (1 - alpha_inv) ** 2 % pk * f2padic(F(1, 5), pk) % pk
print("\n目标 (1-1/α)^2 λ(0) = %d → mod 3^5 = %d (Sage 期望 68)" % (tgt, tgt % 243))
for tag, ph in [("旧 φ", phi_old), ("新 φ", phi_new)]:
    tot = series_sum(ph)
    print("%s: Σ s_j = %d → mod 3^5 = %d   (偏差 %d)" % (tag, tot, tot % 243, (tot - tgt) % pk))

# 新 φ 的 series 点 λ 值 (与旧对比)
print("\n新 φ 的 series 点 λ 值:")
for j in [0, 1, 2, 8]:
    gp = pow(gamma, j)
    for a in [1, 2]:
        b = teich[a] * gp
        r27 = F(b % (p * w), p * w)
        r9 = F(b % w, w)
        print("  j=%d a=%d b=%d: λ(%s)=%s  λ(%s)=%s" % (j, a, b, str(r27), str(lam(phi_new, r27)), str(r9), str(lam(phi_new, r9))))

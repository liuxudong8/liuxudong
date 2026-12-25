from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

# f_E: T2 的 -2 特征向量
T2 = B.hecke_matrix(2)
f = None
for lam, sp in T2.eigenspaces_right():
    if lam == -2:
        f = sp.basis_matrix()[0]
f = list(f)

p = 11
n2 = 2   # P_2 层
n3 = 3   # P_3 层
K = 5
pk = p**K

# u = sqrt(-2) mod 11^5
u = 3
for k in range(1, K):
    mod = p**(k+1)
    u = (u - (u*u + 2) * inverse_mod(2*u, mod)) % mod

def rat_mod(r, m):
    return (r.numerator() * inverse_mod(r.denominator(), m)) % m

def ip(b):
    c = b.coefficient_tuple()
    c0 = rat_mod(c[0], pk)
    c1 = rat_mod(c[1], pk)
    c2 = rat_mod(c[2], pk)
    c3 = rat_mod(c[3], pk)
    M = [[0,0],[0,0]]
    M[0][0] = (M[0][0] + c0) % pk
    M[1][1] = (M[1][1] + c0) % pk
    M[0][0] = (M[0][0] + c1*u) % pk
    M[1][1] = (M[1][1] - c1*u) % pk
    M[0][1] = (M[0][1] + c2) % pk
    M[1][0] = (M[1][0] - 389*c2) % pk
    M[0][1] = (M[0][1] + c3*u) % pk
    M[1][0] = (M[1][0] + 389*c3*u) % pk
    return M

W = [ip(b) for b in ob]

def P_ideal(a, nv):
    pnv = p**nv
    pnC = [[pnv, -a],[0, pnv]]
    rows = []
    for (i,j) in [(0,0),(0,1),(1,0),(1,1)]:
        row = []
        for t in range(4):
            v = int(pnC[i][0]*W[t][0][j] + pnC[i][1]*W[t][1][j]) % pk
            row.append(v)
        rows.append(row)
    A = matrix(ZZ, rows)
    Mbig = matrix(ZZ, 4, 8)
    for i in range(4):
        for j in range(4):
            Mbig[i, j] = A[i, j]
        Mbig[i, 4+i] = -(p**(2*nv))
    ker = Mbig.right_kernel()
    ygens = [vector(ZZ, list(g)[:4]) for g in ker.basis()]
    Mq = matrix(ZZ, ygens)
    Mlll = Mq.LLL()
    els = []
    for y in Mlll.rows():
        if y.is_zero():
            continue
        q0,q1,q2,q3 = y
        x = (QQ(q0)/pnv)*ob[0] + (QQ(q1)/pnv)*ob[1] + (QQ(q2)/pnv)*ob[2] + (QQ(q3)/pnv)*ob[3]
        els.append(x)
    return Q.ideal(els)

# right_ideals theta 预计算
ri_theta = [I.theta_series_vector(10) for I in ris]

def find_class(P):
    tP = P.theta_series_vector(10)
    for k in range(33):
        if tP == ri_theta[k]:
            if P.is_equivalent(ris[k]):
                return k
    return -1

# 缓存类
cache2 = {}
cache3 = {}
def class_f(a, nv, cache):
    key = a % (p**nv)
    if key not in cache:
        P = P_ideal(key, nv)
        cache[key] = find_class(P)
    return cache[key]

# ---- Θ_{E/K,2} 求和 ----
alpha = 29          # α mod 121 (Hensel 根)
alpha_inv3 = 105    # α^{-3} mod 121
u12 = 12            # u = 1+p

# Teichmuller: ω(r) ≡ r^{p^{k-1}} mod p^k
teich2 = {r: pow(r, 11, 121) for r in range(1,11)}      # mod 121
teich3 = {r: pow(r, 121, 1331) for r in range(1,11)}    # mod 1331

# u12^i 表
u2 = [pow(u12, i, 121) for i in range(121)]
u3 = [pow(u12, i, 1331) for i in range(121)]

# (1+T)^i mod (121, T^11): 二项式系数（math.comb 整数直接模）
from math import comb
binom = [[comb(i, k) % 121 for k in range(11)] for i in range(121)]

coeff = [0]*11
for i in range(121):
    ui2 = u2[i]
    ui3 = u3[i]
    for r in range(1,11):
        a2 = (teich2[r] * ui2) % 121
        a3 = (teich3[r] * ui3) % 1331
        f2 = class_f(a2, 2, cache2)
        f3 = class_f(a3, 3, cache3)
        term = (alpha * f2 - f3) % 121
        bi = binom[i]
        for k in range(11):
            coeff[k] = (coeff[k] + term * bi[k]) % 121

theta = [(alpha_inv3 * c) % 121 for c in coeff]
print("caches: P2 =", len(cache2), "P3 =", len(cache3))
print("Theta coeffs mod 121:", theta)
# 靶 mod 121: 10T^2 + 69T^3 + T^4 + 103T^5 + 106T^6 + 66T^7 + 11T^8 + 55T^9 + 110T^10
target = [0,0,10,69,1,103,106,66,11,55,110]
print("target     mod 121:", target)
print("MATCH:", theta == target)

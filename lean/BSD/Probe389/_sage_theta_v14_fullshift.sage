# v14: 类平移完整 Θ(c0) 对全部 33 个 c0
# 用 v13 的乘表逻辑 + 完整 (1+T)^i 二项展开
import sys
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ, EllipticCurve
from math import comb

label = sys.argv[1] if len(sys.argv) > 1 else "389a1"
E = EllipticCurve(label)
ap = E.ap(11)
N = E.conductor()

B = BrandtModule(N, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

p = 11
K = 6
pk = p**K
u = 3
for k in range(1, K):
    mod = p**(k+1)
    u = (u - (u*u + 2) * inverse_mod(2*u, mod)) % mod

def rat_mod(r, m):
    return (r.numerator() * inverse_mod(r.denominator(), m)) % m

def ip(b):
    c = b.coefficient_tuple()
    c0 = rat_mod(c[0], pk); c1 = rat_mod(c[1], pk)
    c2 = rat_mod(c[2], pk); c3 = rat_mod(c[3], pk)
    M = [[0,0],[0,0]]
    M[0][0] = (M[0][0] + c0) % pk
    M[1][1] = (M[1][1] + c0) % pk
    M[0][0] = (M[0][0] + c1*u) % pk
    M[1][1] = (M[1][1] - c1*u) % pk
    M[0][1] = (M[0][1] + c2) % pk
    M[1][0] = (M[1][0] - N*c2) % pk
    M[0][1] = (M[0][1] + c3*u) % pk
    M[1][0] = (M[1][0] + N*c3*u) % pk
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

T2 = B.hecke_matrix(2)
a2 = E.ap(2)
f = None
for lam, sp in T2.eigenspaces_right():
    if lam == a2:
        f = sp.basis_matrix()[0]
f = list(f)

ri_theta = [I.theta_series_vector(10) for I in ris]
def find_class(P):
    tP = P.theta_series_vector(10)
    for k in range(len(ris)):
        if tP == ri_theta[k]:
            if P.is_equivalent(ris[k]):
                return k
    return -1

cache2 = {}; cache3 = {}
def class_of(a, nv, cache):
    key = int(a % (p**nv))
    if key not in cache:
        P = P_ideal(key, nv)
        cache[key] = find_class(P)
    return cache[key]

teich2 = {r: pow(r, p, 121) for r in range(1, p)}
teich3 = {r: pow(r, p**(K-1), p**K) for r in range(1, p)}

# 收集 (i, r) 的类对
pairs = []
for i in range(121):
    for r in range(1, p):
        a2 = (teich2[r] * pow(12, i, 121)) % 121
        k2 = class_of(a2, 2, cache2)
        a3 = (teich3[r] * pow(12, i, p**K)) % p**K
        k3 = class_of(a3, 3, cache3)
        pairs.append((i, k2, k3))

alpha = None
for x in range(121):
    if (x*x - ap*x + p) % 121 == 0 and x % p != 0:
        alpha = x
        break
alpha_inv_n1 = pow(inverse_mod(alpha, 121), 3, 121)

# 类乘表 (只算需要的: 33×33 全表)
print("计算类乘表...")
mulrow = {}
for c0 in range(33):
    row = []
    for c in range(33):
        I = ris[c0] * ris[c]
        tI = I.theta_series_vector(10)
        cc = -1
        for k in range(33):
            if tI == ri_theta[k]:
                if I.is_equivalent(ris[k]):
                    cc = k
                    break
        row.append(cc)
    mulrow[c0] = row
print("乘表完成")

binom = [[comb(i, k) % 121 for k in range(p)] for i in range(121)]
target = [0,0,10,69,1,103,106,66,11,55,110]

best = None
for c0 in range(33):
    row = mulrow[c0]
    coeff = [0]*p
    for (i, k2, k3) in pairs:
        f2 = f[row[k2]] if row[k2] >= 0 else 0
        f3 = f[row[k3]] if row[k3] >= 0 else 0
        term = (alpha * f2 - f3) % 121
        bi = binom[i]
        for k in range(p):
            coeff[k] = (coeff[k] + term * bi[k]) % 121
    theta = [(alpha_inv_n1 * c) % 121 for c in coeff]
    match = (theta == target)
    if match:
        print("MATCH c0 =", c0, "Theta:", theta)
        break
    # 记录与靶最近似（逐项差异平方和）
    dist = sum((theta[k] - target[k])**2 for k in range(p))
    if best is None or dist < best[0]:
        best = (dist, c0, theta)
else:
    print("无命中。最近似:", best)

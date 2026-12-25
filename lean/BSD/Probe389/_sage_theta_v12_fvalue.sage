# v12: 修复根本 bug——f_E(P_n^a) = f[class_f(...)]（f 值），而非类索引
# 双模式: teich(Teichmüller a) / intrep(整数代表 a)
import sys
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ, EllipticCurve
from math import comb

label = sys.argv[1] if len(sys.argv) > 1 else "389a1"
mode = sys.argv[2] if len(sys.argv) > 2 else "teich"
flip = (len(sys.argv) > 3 and sys.argv[3] == "flip")
alpha_root = int(sys.argv[4]) if len(sys.argv) > 4 else None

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
if flip:
    u = (-u) % pk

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
def class_f(a, nv, cache):
    key = int(a % (p**nv))
    if key not in cache:
        P = P_ideal(key, nv)
        k = find_class(P)
        cache[key] = f[k] if k >= 0 else 0
    return cache[key]

mod121 = 121
alpha = None
if alpha_root is not None:
    alpha = alpha_root
else:
    for x in range(mod121):
        if (x*x - ap*x + p) % mod121 == 0 and x % p != 0:
            alpha = x
            break
alpha_inv_n1 = pow(inverse_mod(alpha, mod121), 3, mod121)

# Teichmüller 代表 (mod p^2 / p^K)
teich2 = {r: pow(r, p, mod121) for r in range(1, p)}
teich3 = {r: pow(r, p**(K-1), p**K) for r in range(1, p)}

u2 = [pow(12, i, mod121) for i in range(121)]
u3 = [pow(12, i, p**K) for i in range(121)]
binom = [[comb(i, k) % mod121 for k in range(p)] for i in range(121)]

coeff = [0]*p
for i in range(121):
    for r in range(1,p):
        if mode == "teich":
            a2 = (teich2[r] * u2[i]) % mod121
            a3 = (teich3[r] * u3[i]) % p**K
        else:
            a2 = (r * u2[i]) % mod121
            a3 = (r * u3[i]) % p**K
        f2 = class_f(a2, 2, cache2)
        f3 = class_f(a3, 3, cache3)
        term = (alpha * f2 - f3) % mod121
        bi = binom[i]
        for k in range(p):
            coeff[k] = (coeff[k] + term * bi[k]) % mod121

theta = [(alpha_inv_n1 * c) % mod121 for c in coeff]
target = [0,0,10,69,1,103,106,66,11,55,110]
print(f"v12 mode={mode} Theta:", theta)
print("target:", target)
print("MATCH:", theta == target)

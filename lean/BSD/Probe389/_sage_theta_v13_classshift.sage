# v13: f 值正确 + 类平移 c0 的 T^0 廉价筛选
# 对 33 个 c0: T^0(c0) = Σ_c (α·cnt2[c] − cnt3[c])·f(c0·c) mod 121
# 命中 T^0=0 的 c0 → 进一步全跑 Θ 验证
import sys
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ, EllipticCurve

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

# teich 模式 P2/P3 类分布
teich2 = {r: pow(r, p, 121) for r in range(1, p)}
teich3 = {r: pow(r, p**(K-1), p**K) for r in range(1, p)}
cnt2 = {}; cnt3 = {}
for i in range(121):
    for r in range(1, p):
        a2 = (teich2[r] * pow(12, i, 121)) % 121
        c = class_of(a2, 2, cache2)
        cnt2[c] = cnt2.get(c, 0) + 1
        a3 = (teich3[r] * pow(12, i, p**K)) % p**K
        c = class_of(a3, 3, cache3)
        cnt3[c] = cnt3.get(c, 0) + 1

alpha = None
for x in range(121):
    if (x*x - ap*x + p) % 121 == 0 and x % p != 0:
        alpha = x
        break

def mul_class(cA, cB):
    I = ris[cA] * ris[cB]
    tI = I.theta_series_vector(10)
    for k in range(len(ris)):
        if tI == ri_theta[k]:
            if I.is_equivalent(ris[k]):
                return k
    return -1

classes_needed = set(cnt2) | set(cnt3)
hits = []
for c0 in range(len(ris)):
    T0 = 0; ok = True
    for c in classes_needed:
        cc = mul_class(c0, c)
        if cc < 0:
            ok = False
            break
        T0 += alpha * cnt2.get(c, 0) * f[cc] - cnt3.get(c, 0) * f[cc]
    if ok:
        T0 %= 121
        if T0 == 0:
            hits.append(c0)
print("T^0(c0)==0 的 c0:", hits)

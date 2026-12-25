# 基础验证: P_0^a 应 = trivial 类 (r_0(a) = [[1,a],[0,1]] ∈ R̂^× → P_0^a = R)
# 同时打印 P_1^a, P_2^a, P_3^a 的类, 以及 Θ 的分项结构
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ, EllipticCurve
from math import comb

label = "389a1"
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
    if nv == 0:
        pnC = [[1, -a],[0, 1]]
    else:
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

# P_0^a (a=1,2,5) 应 trivial
for a in [1,2,5]:
    P = P_ideal(a, 0)
    k = find_class(P)
    print("P_0^%d class=%d (trivial=0)" % (a, k))

# P_1^a (a=1,2) 类
for a in [1,2]:
    P = P_ideal(a, 1)
    k = find_class(P)
    print("P_1^%d class=%d f=%d" % (a, k, f[k] if k >= 0 else -99))

# 分项: 对 i=0..120, a=1..10: term = alpha*f(P2) - f(P3), 未乘 binom
mod121 = 121
alpha = None
for x in range(mod121):
    if (x*x - ap*x + p) % mod121 == 0 and x % p != 0:
        alpha = x
        break

cache2 = {}; cache3 = {}
def class_f(a, nv, cache):
    key = int(a % (p**nv))
    if key not in cache:
        P = P_ideal(key, nv)
        cache[key] = find_class(P)
    return cache[key]

teich2 = {r: pow(r, p, mod121) for r in range(1,p)}
teich3 = {r: pow(r, p**(K-1), p**K) for r in range(1,p)}
u2 = [pow(12, i, mod121) for i in range(121)]
u3 = [pow(12, i, p**K) for i in range(121)]

# 每个 i 的 a-和 S_i = Σ_a (alpha*f2 - f3)
S = []
for i in range(121):
    s = 0
    for r in range(1,p):
        a2 = (teich2[r] * u2[i]) % mod121
        a3 = (teich3[r] * u3[i]) % p**K
        f2 = class_f(a2, 2, cache2)
        f3 = class_f(a3, 3, cache3)
        s += alpha*f2 - f3
    S.append(s % mod121)
print("S_i (first 22):", S[:22])
print("sum S_i mod 121:", sum(S) % mod121)
# 检查 S_i 的周期性
for period in [1, 11, 121]:
    same = all(S[i] == S[i % period] for i in range(121))
    if same:
        print("S_i period:", period)

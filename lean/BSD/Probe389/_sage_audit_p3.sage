# v11: P_3^a 类匹配审计——theta(10)/theta(12)/theta(30) 预筛 vs 纯 is_equivalent 全匹配
# 检查: theta 预筛是否漏判/错判（系统性 bug 源？）
import sys
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ, EllipticCurve

label = sys.argv[1] if len(sys.argv) > 1 else "389a1"
E = EllipticCurve(label)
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

ri_theta10 = [I.theta_series_vector(10) for I in ris]
ri_theta12 = [I.theta_series_vector(12) for I in ris]
ri_theta30 = [I.theta_series_vector(30) for I in ris]

def find_pre(P, pre):
    tP = P.theta_series_vector(len(pre[0]))
    cands = [k for k in range(len(ris)) if pre[k] == tP]
    for k in cands:
        if P.is_equivalent(ris[k]):
            return k
    return -1

def find_full(P):
    for k in range(len(ris)):
        if P.is_equivalent(ris[k]):
            return k
    return -1

# 小样本: 15 个 a 值 (含 P2 已知类对应 a 的 P3)
samples = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 29, 93, 60, 77]
for a in samples:
    P = P_ideal(a, 3)
    c10 = find_pre(P, ri_theta10)
    c12 = find_pre(P, ri_theta12)
    c30 = find_pre(P, ri_theta30)
    cfull = find_full(P)
    mark = "OK" if c30 == cfull else "DIFF"
    print(f"a={a}: theta10={c10} theta12={c12} theta30={c30} full={cfull} {mark}")

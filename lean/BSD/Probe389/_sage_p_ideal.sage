from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, QQ, ZZ, vector

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

p = 11
n = 2
K = 5
pk = p**K

u = 3
for k in range(1, K):
    mod = p**(k+1)
    u = (u - (u*u + 2) * inverse_mod(2*u, mod)) % mod

def ip(b):
    c = b.coefficient_tuple()
    c0, c1, c2, c3 = c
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

def P_lattice(a):
    pnC = [[p**n, -a],[0, p**n]]
    rows = []
    for (i,j) in [(0,0),(0,1),(1,0),(1,1)]:
        row = []
        for t in range(4):
            v = pnC[i][0]*W[t][0][j] + pnC[i][1]*W[t][1][j]
            row.append(v % pk)
        rows.append(row)
    A = matrix(ZZ, rows)
    Mbig = matrix(ZZ, 4, 8)
    for i in range(4):
        for j in range(4):
            Mbig[i, j] = A[i, j]
        Mbig[i, 4+i] = -(p**n)
    ker = Mbig.right_kernel()
    qgens = [vector(ZZ, list(g)[:4]) for g in ker.basis()]
    Mq = matrix(ZZ, qgens)
    Mlll = Mq.LLL()
    return [vector(ZZ, r) for r in Mlll.rows() if not r.is_zero()]

def P_ideal(a):
    basis = P_lattice(a)
    els = []
    for bv in basis:
        q0,q1,q2,q3 = bv
        els.append(q0*ob[0] + q1*ob[1] + q2*ob[2] + q3*ob[3])
    return Q.ideal(els), els

for a in [1, 2]:
    F, els = P_ideal(a)
    print("a=", a, "ideal:", F)
    try:
        print("  norm:", F.norm())
        print("  reduced:", F.gens_reduced())
        print("  right_order:", F.right_order())
    except Exception as e:
        print("  err:", e)

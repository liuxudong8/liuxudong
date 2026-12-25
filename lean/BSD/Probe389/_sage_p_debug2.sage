from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()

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

def P_lattice_q(a):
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
    return [vector(ZZ, r) for r in Mlll.rows() if not r.is_zero()], A

# 直接验证：x = Σ q_t b_t, 检查 (p^n C) M_x ≡ 0 mod p^n（4 个矩阵元）
def check_cond(a, q):
    pnC = [[p**n, -a],[0, p**n]]
    Mx = [[0,0],[0,0]]
    for t in range(4):
        for i in range(2):
            for j in range(2):
                Mx[i][j] = (Mx[i][j] + q[t]*W[t][i][j]) % pk
    C = [[pnC[i][0]*Mx[0][j] + pnC[i][1]*Mx[1][j] for j in range(2)] for i in range(2)]
    ok = all(C[i][j] % (p**n) == 0 for i in range(2) for j in range(2))
    return ok, C

for a in [1,2,3,4,5]:
    qs, A = P_lattice_q(a)
    print("a=", a, "basis:", [list(q) for q in qs])
    for q in qs:
        ok, C = check_cond(a, list(q))
        if not ok:
            print("   COND FAIL for q=", list(q), "C=", C)
    print("  (cond check done)")

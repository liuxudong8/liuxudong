from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

# f_E（T2 -2 特征向量）
T2 = B.hecke_matrix(2)
f = None
for lam, sp in T2.eigenspaces_right():
    if lam == -2:
        f = sp.basis_matrix()[0]
print("f_E =", list(f))

p = 11
n = 2
K = 5
pk = p**K
p2n = p**(2*n)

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

def P_ideal(a, nv):
    """返回 P_{nv}^a 的分数理想"""
    pnv = p**nv
    pnC = [[pnv, -a],[0, pnv]]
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

def class_of(P):
    for k, I in enumerate(ris):
        try:
            if P.is_equivalent(I):
                return k
        except Exception as e:
            return "ERR:" + str(e)
    return None

# 测试 P_2^1
P = P_ideal(1, 2)
print("P_2^1 norm:", P.norm())
k = class_of(P)
print("class of P_2^1 =", k)
if k is not None and isinstance(k, int):
    print("f_E value =", f[k])

# 测试几个 a
for a in [1,2,3,4,5]:
    P = P_ideal(a, 2)
    k = class_of(P)
    print("a=", a, "class=", k, "f=", (f[k] if isinstance(k,int) else '?'), "norm=", P.norm())

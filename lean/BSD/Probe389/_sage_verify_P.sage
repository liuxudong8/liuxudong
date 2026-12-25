# 验证 P_2^a 的元素 x 满足: i_p(r_2(a)^{-1}·x) ∈ M_2(Z_p)  （P = r·R̂ ∩ B 的精确条件）
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ

B = BrandtModule(389, 1)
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

def ip_exact(x):
    """i_p(x) 的精确有理矩阵"""
    c = x.coefficient_tuple()  # (1,i,j,k) 系数（有理）
    M = [[0,0],[0,0]]
    # 1 部
    M[0][0] += c[0]; M[1][1] += c[0]
    # i 部: diag(u,-u)
    M[0][0] += c[1]*u; M[1][1] -= c[1]*u
    # j 部: [[0,1],[-389,0]]
    M[0][1] += c[2]; M[1][0] -= 389*c[2]
    # k 部: [[0,u],[389u,0]]
    M[0][1] += c[3]*u; M[1][0] += 389*c[3]*u
    return M

def p_integral(e):
    """有理数 e 是否为 p-adic 整数（最简分母不含 p）"""
    if e == 0:
        return True
    num = e.numerator(); den = e.denominator()
    while den % p == 0:
        den = den // p
    return den == 1

# 验证 P_2^1 与 P_2^2 的元素
for a in [1, 2]:
    P = P_ideal(a, 2)
    pnv = p**2
    # r_2(a)^{-1} 的 i_p 像 = [[1, -a·p^{-2}], [0, 1]]
    bad = []
    for x in P.basis():
        c = x.coefficient_tuple()
        Mx = ip_exact(x)
        # 左乘 [[1, -a*p^{-2}], [0,1]]
        R = [[0,0],[0,0]]
        R[0][0] = Mx[0][0] - QQ(a)/pnv * Mx[1][0]
        R[0][1] = Mx[0][1] - QQ(a)/pnv * Mx[1][1]
        R[1][0] = Mx[1][0]
        R[1][1] = Mx[1][1]
        ok = all(p_integral(e) for row in R for e in row)
        if not ok:
            bad.append((x, R))
    print("a=", a, "P basis count:", len(P.basis()), "bad:", len(bad))
    for (x, R) in bad[:2]:
        print("  x=", x)
        print("  r^-1·x 像=", R)

# 反向: 对每个类匹配确认 f 值
T2 = B.hecke_matrix(2)
f = None
for lam, sp in T2.eigenspaces_right():
    if lam == -2:
        f = sp.basis_matrix()[0]
f = list(f)
print("f =", f)

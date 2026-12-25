from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, Zmod, QQ, ZZ

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

p = 11
n = 2
K = 5   # 模 11^5
pk = p**K

# Hensel: u = sqrt(-2) mod 11^K, u ≡ 3 mod 11
u = 3
for k in range(1, K):
    mod = p**(k+1)
    u = (u - (u*u + 2) * inverse_mod(2*u, mod)) % mod
print("u =", u, "u^2+2 mod pk =", (u*u+2) % pk)

# i_p(b): b 的 {1,i,j,k} 系数 -> 2x2 矩阵（模 pk）
def ip(b):
    c = b.coefficient_tuple()   # (c0,c1,c2,c3) 对 (1,i,j,k)
    c0, c1, c2, c3 = c
    M = [[0,0],[0,0]]
    # 1
    M[0][0] = (M[0][0] + c0) % pk
    M[1][1] = (M[1][1] + c0) % pk
    # i -> diag(u, -u)
    M[0][0] = (M[0][0] + c1*u) % pk
    M[1][1] = (M[1][1] - c1*u) % pk
    # j -> [[0,1],[-389,0]]
    M[0][1] = (M[0][1] + c2) % pk
    M[1][0] = (M[1][0] - 389*c2) % pk
    # k -> [[0,u],[389u,0]]
    M[0][1] = (M[0][1] + c3*u) % pk
    M[1][0] = (M[1][0] + 389*c3*u) % pk
    return M

W = [ip(b) for b in ob]
print("W (i_p of basis):")
for w in W:
    print("  ", w)

# 条件: (p^n C)·M_x ∈ p^n·M2(Z_11),  C = [[1, -a p^-n],[0,1]]
# (p^n C) = [[p^n, -a],[0, p^n]]
# 对 a=1 测试
a = 1
pnC = [[p**n, -a],[0, p**n]]

def cond_matrix(a):
    # A: 4 行（矩阵元 (0,0),(0,1),(1,0),(1,1)）× 4 列（t）
    rows = []
    for (i,j) in [(0,0),(0,1),(1,0),(1,1)]:
        row = []
        for t in range(4):
            # (pnC · W_t)_{ij}
            v = pnC[i][0]*W[t][0][j] + pnC[i][1]*W[t][1][j]
            row.append(v % pk)
        rows.append(row)
    return matrix(ZZ, rows)

A = cond_matrix(a)
print("A =")
print(A)

# 解 L = {q in Z^4 : A q ≡ 0 mod p^n}
# 用模 pk 的核 + 提升（足够大时正确）
Am = A.change_ring(Zmod(pk))
Kmod = Am.left_kernel()
print("kernel gen (mod pk):")
gen = Kmod.basis()
for g in gen:
    print("  ", list(g))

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

def cond_A(a):
    pnC = [[p**n, -a],[0, p**n]]
    rows = []
    for (i,j) in [(0,0),(0,1),(1,0),(1,1)]:
        row = []
        for t in range(4):
            v = pnC[i][0]*W[t][0][j] + pnC[i][1]*W[t][1][j]
            row.append(v % pk)
        rows.append(row)
    return matrix(ZZ, rows)

A1 = cond_A(1)
A2 = cond_A(2)
print("A1:")
print(A1)
print("A2:")
print(A2)
print("diff (mod 121):")
print((A1 - A2) % 121)

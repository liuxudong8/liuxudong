from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

p = 11
K = 5
pk = p**K

print("QQ(1/2) % pk =", QQ(1/2) % pk, type(QQ(1/2) % pk))
print("QQ(1/4) % pk =", QQ(1/4) % pk, type(QQ(1/4) % pk))
print("QQ(1/2) + 1 =", QQ(1/2) + 1, type(QQ(1/2) + 1))
r = (QQ(1/2) + 1) % pk
print("(QQ(1/2)+1) % pk =", r, type(r))

def rat_mod(r, m):
    return (r.numerator() * inverse_mod(r.denominator(), m)) % m
print("rat_mod(1/2) =", rat_mod(QQ(1/2), pk))

u = 3
for k in range(1, K):
    mod = p**(k+1)
    u = (u - (u*u + 2) * inverse_mod(2*u, mod)) % mod
print("u =", u)

# 原版 ip（QQ 直接 %）
def ip_orig(b):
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

# rat_mod 版 ip
def ip_rm(b):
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

W1 = [ip_orig(b) for b in ob]
W2 = [ip_rm(b) for b in ob]
print("W1 == W2:", W1 == W2)
print("W1[0]:", W1[0])
print("W2[0]:", W2[0])

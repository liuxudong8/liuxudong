# 验证 i_p 的环同构性: ip(x*y) == ip(x)*ip(y) mod p^K
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, EllipticCurve, random

E = EllipticCurve("389a1")
N = E.conductor()
B = BrandtModule(N, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()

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

# 基乘法表 (Sage 精确)
mul = {}
for i in range(4):
    for j in range(4):
        prod = ob[i]*ob[j]
        mul[(i,j)] = prod.coefficient_tuple()

bad = 0
for i in range(4):
    for j in range(4):
        c = mul[(i,j)]
        # ip(ob[i]*ob[j]) 逐系数
        Mprod = [[0,0],[0,0]]
        for t in range(4):
            ct = rat_mod(c[t], pk)
            Mprod[0][0] = (Mprod[0][0] + (ct if t==0 else 0)) % pk
            Mprod[1][1] = (Mprod[1][1] + (ct if t==0 else 0)) % pk
            Mprod[0][0] = (Mprod[0][0] + (ct*u if t==1 else 0)) % pk
            Mprod[1][1] = (Mprod[1][1] - (ct*u if t==1 else 0)) % pk
            Mprod[0][1] = (Mprod[0][1] + (ct if t==2 else 0)) % pk
            Mprod[1][0] = (Mprod[1][0] - (N*ct if t==2 else 0)) % pk
            Mprod[0][1] = (Mprod[0][1] + (ct*u if t==3 else 0)) % pk
            Mprod[1][0] = (Mprod[1][0] + (N*ct*u if t==3 else 0)) % pk
        Mi = matrix(ZZ, ip(ob[i]))
        Mj = matrix(ZZ, ip(ob[j]))
        Mp = matrix(ZZ, Mprod) % pk
        if Mp != (Mi*Mj) % pk:
            bad += 1
            print(f"FAIL ({i},{j}):")
            print("  ip(a*b) mod pk=", list(Mp))
            print("  ip(a)*ip(b) mod pk=", list((Mi*Mj) % pk))
print("乘法保持失败对数:", bad, "/ 16")

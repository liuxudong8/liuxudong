from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ
from math import comb

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

p = 11
K = 5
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

ri_theta = [I.theta_series_vector(10) for I in ris]

def find_class(P):
    tP = P.theta_series_vector(10)
    for k in range(33):
        if tP == ri_theta[k]:
            try:
                if P.is_equivalent(ris[k]):
                    return k
            except Exception as e:
                return "ERR@" + str(k) + ":" + str(e)
    return -1

teich2 = {r: pow(r, 11, 121) for r in range(1,11)}
u2 = [pow(12, i, 121) for i in range(121)]

for i in range(1):
    for r in range(1,2):
        a2 = (teich2[r] * u2[i]) % 121
        key = a2 % 121
        try:
            P = P_ideal(key, 2)
            print("a2=", a2, "key=", key)
            # 复现内部步骤
            pnv = 121
            pnC = [[pnv, -key],[0, pnv]]
            rows = []
            for (ii,jj) in [(0,0),(0,1),(1,0),(1,1)]:
                row = []
                for t in range(4):
                    v = int(pnC[ii][0]*W[t][0][jj] + pnC[ii][1]*W[t][1][jj]) % pk
                    row.append(v)
                rows.append(row)
            A = matrix(ZZ, rows)
            print("A =", A.rows())
            Mbig = matrix(ZZ, 4, 8)
            for ii in range(4):
                for jj in range(4):
                    Mbig[ii, jj] = A[ii, jj]
                Mbig[ii, 4+ii] = -(121*121)
            ker = Mbig.right_kernel()
            print("ker dim:", ker.dimension())
            print("ker basis:", [list(g)[:4] for g in ker.basis()])
            print("W[0] =", W[0])
            print("P basis:", P.basis())
            print("P right_order basis:", P.right_order().basis())
            print("O basis:", O.basis())
            cl = find_class(P)
            print("class=", cl)
        except Exception as e:
            print("EXC:", e)

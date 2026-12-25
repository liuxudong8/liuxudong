# 方案1: 阶3 ring class character chi3^2 的 theta 系数 b_m 与 RS 卷积 c_n
# Cl_5(C6) 阶3特征 chi3^2: chi3^2([u^k]) = zeta3^(k mod 6), 输出 c_n 为 (c0,c1,c2): c0*1 + c1*zeta3 + c2*zeta3^2
from sage.all import EllipticCurve, divisors, isqrt
import time

N = 120000
E = EllipticCurve("389a1")
t0 = time.time()
aE = E.anlist(N)
print("anlist done", time.time()-t0)

# F_25 = F_5[x]/(x^2+2), 元素 (a,b) 表示 a+b*sqrt(-2), sqrt(-2)^2 = -2 = 3 mod 5
def mul(p, q):
    a1,b1 = p; a2,b2 = q
    return ((a1*a2 + 3*b1*b2) % 5, (a1*b2 + b1*a2) % 5)

u = (1,1)
powu = [(1,0)]
for k in range(1,25):
    powu.append(mul(powu[-1], u))
assert powu[24] == (1,0), "u order 24 failed"
assert all(powu[k] != (1,0) for k in range(1,24))
# 验证商群结构: u^6 生成 F_5^*
assert sorted(powu[6*k] for k in range(4)) == [(1,0),(2,0),(3,0),(4,0)], "u^6 != F5^*"
logtab = {}
for k, val in enumerate(powu[:24]):
    logtab[val] = k
assert len(logtab) == 24

ONES = {0:(1,0,0), 1:(0,1,0), 2:(0,0,1)}  # 1, zeta3, zeta3^2
b = [(0,0,0)]*(N+1)
amax = isqrt(N); bmax = isqrt(N//2)
# 轨道代表元: a>0 任意 b; a=0 且 b>0
for a in range(1, amax+1):
    for bb in range(-bmax, bmax+1):
        m = a*a + 2*bb*bb
        if m <= N and m % 5 != 0:
            alpha = (a % 5, bb % 5)
            k = logtab[alpha]
            o = ONES[(k % 6) % 3]
            b[m] = (b[m][0]+o[0], b[m][1]+o[1], b[m][2]+o[2])
for bb in range(1, bmax+1):
    m = 2*bb*bb
    if m <= N and m % 5 != 0:
        alpha = (0, bb % 5)
        k = logtab[alpha]
        o = ONES[(k % 6) % 3]
        b[m] = (b[m][0]+o[0], b[m][1]+o[1], b[m][2]+o[2])
print("theta(chi3^2) done", time.time()-t0)
print("b_1..8 =", b[1:9])

# c_n = sum_{d|n} aE[d] * b[n//d]  (Z[zeta3])
c = [(0,0,0)]*(N+1)
for n in range(1, N+1):
    s0=s1=s2=0
    for d in divisors(n):
        ad = aE[d]; bt = b[n//d]
        s0 += ad*bt[0]; s1 += ad*bt[1]; s2 += ad*bt[2]
    c[n] = (s0,s1,s2)
print("conv done", time.time()-t0)
print("c_1..5 =", c[1:6])

with open("/mnt/c/proj2/BSD/Probe389/l_ek_chi3sq_coeffs.txt","w") as f:
    for n in range(1, N+1):
        f.write("%d %d %d\n" % c[n])
print("done", time.time()-t0)

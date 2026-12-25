# 算 20000 个 Rankin-Selberg 系数
from sage.all import EllipticCurve, kronecker_symbol, divisors, isqrt
import time

E = EllipticCurve("389a1")
N = 50000
t0 = time.time()
aE = E.anlist(N)
print("anlist done", time.time()-t0)

r = [0]*(N+1)
amax = isqrt(N)
bmax = isqrt(N//2)
for b in range(-bmax, bmax+1):
    for a in range(-amax, amax+1):
        m = a*a + 2*b*b
        if m <= N:
            r[m] += 1
print("r done", time.time()-t0)

b = [0]*(N+1)
for m in range(1, N+1):
    if m % 5 == 0:
        b[m] = 0
    else:
        b[m] = kronecker_symbol(m, 5) * r[m]

a = [0]*(N+1)
for n in range(1, N+1):
    s = 0
    for d in divisors(n):
        s += aE[d] * b[n//d]
    a[n] = s
print("conv done", time.time()-t0)

with open("/mnt/c/proj2/BSD/Probe389/l_ek_chi2_coeffs.txt", "w") as f:
    f.write(" ".join(str(a[n]) for n in range(1, N+1)))
print("a_1..5 =", [a[n] for n in range(1,6)])
print("done", time.time()-t0)

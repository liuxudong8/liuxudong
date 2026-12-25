# G5 数据：389a1 偏和 S(x) 与 M(t0) 数值
# 用法：sage g5_data.sage（WSL SageMath 9.5）
E = EllipticCurve('389a1')
N = 10^6
al = E.anlist(N)   # al[n] = a_n (n>=1), al[0] 忽略
import math

# ---- M(t0) 引理2 收敛验证 ----
M = {}
for t0 in [10^3, 10^4, 10^5, 10^6]:
    M[t0] = sum(al[n]*(math.log(n)**2)/(2.0*n) for n in range(1, t0+1))
print("M(t0):", M)

# ---- S(x) 与 (C1,k) 经验值 ----
S = 0
ck = {1: 0.0, 2: 0.0, 3: 0.0}
sup_at = {1: 0, 2: 0, 3: 0}
sample = []
for n in range(1, N+1):
    S += al[n]
    if n >= 100:
        sq = math.sqrt(n); ln = math.log(n)
        a = abs(S)
        r1 = a/(sq*ln)
        r2 = a/(sq*ln*ln)
        r3 = a/(sq*ln*ln*ln)
        if r1 > ck[1]: ck[1] = r1; sup_at[1] = n
        if r2 > ck[2]: ck[2] = r2; sup_at[2] = n
        if r3 > ck[3]: ck[3] = r3; sup_at[3] = n
    if n in [10^2, 10^3, 10^4, 10^5, 10^6] or n % 100000 == 0:
        sample.append((n, S))
print("S samples (n, S):")
for s in sample:
    print("  ", s[0], s[1])
print("C1_emp k=1,2,3:", ck[1], ck[2], ck[3])
print("sup attained at:", sup_at)
print("S(10^6) =", S)
print("max|a_n|<=?", max(abs(al[n]) for n in range(1, N+1)))

# G5 收敛验证：M(10^7)（积分表示主项，确认收敛到 L''/2=0.75932）
E = EllipticCurve('389a1')
N = 10^7
al = E.anlist(N)
import math
run = 0.0
S = 0
mark = [10^5, 10^6, 10^7]
out = {}
for n in range(1, N+1):
    S += al[n]
    if n < N:
        ln = math.log(n); ln1 = math.log(n+1)
        run += 0.5*S*(ln*ln/n - ln1*ln1/(n+1))
    if n in mark:
        out[n] = run
print("M(t0):", out)
print("anchor 0.759316500288")

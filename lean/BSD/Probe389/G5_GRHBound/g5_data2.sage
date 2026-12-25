# G5 数据 v2：389a1 偏和 S(x) + 修正主项（Mellin 积分表示）
# 用法：sage g5_data2.sage（WSL SageMath 9.5）
E = EllipticCurve('389a1')
N = 10^6
al = E.anlist(N)   # al[n] = a_n (n>=1)
import math

# ---- 主项（积分表示）：M(t0) = (1/2) * sum_{n=1}^{t0-1} S(n) * [(log n)^2/n - (log(n+1))^2/(n+1)]
samples = [10^3, 10^4, 10^5, 10^6]
M = {}
run = 0.0
S = 0
last = 0.0
for n in range(1, N+1):
    S += al[n]
    if n < N:
        # F(x) = -(log x)^2/x, I(n) = F(n+1)-F(n)
        ln = math.log(n); ln1 = math.log(n+1)
        term = S * (ln*ln/n - ln1*ln1/(n+1))
        run += 0.5*term
    if n in samples:
        M[n] = run
print("M(t0) corrected:", M)
# L''(1)/2 已知锚点 = 0.759316500288（sha_crosscheck）
print("anchor Lpp/2 = 0.759316500288")

# ---- 尾部/判别：E(t0) = (C1/2) * c_k / sqrt(t0)，c_k ~ 2^{k+3}(k+2)!
# 经验 C1（|S|/(sqrt(x) log^k x) sup, x<=10^6）：k=1:11.17, k=2:0.8101, k=3:0.1346
C1 = {1: 11.170791571242857, 2: 0.8101144582413132, 3: 0.13457119650848456}
for k in [1, 2, 3]:
    ck = 2^(k+3)*math.factorial(k+2)
    for t0 in [10^6, 10^7]:
        E_t0 = (C1[k]/2.0)*ck/math.sqrt(t0)
        Mt0 = M[10^6] if t0 == 10^6 else M[10^6]  # 主项用 10^6（10^7 未算，尾部从 10^6 起需重算）
        print("k=%d t0=%d C1=%.3f E(t0)=%.5f  M+E=%.5f" % (k, t0, C1[k], E_t0, Mt0 + E_t0))

# N0 判定：N0 = (M+E)/(Omega*Reg_min)；Omega=4.98042512171 Reg=0.152460177943 Reg_min=Reg-5e-6
Omega = 4.98042512171
Reg = 0.152460177943
Reg_min = Reg - 5e-6
den = Omega*Reg_min
print("Omega*Reg_min =", den)
print("4*Omega*Reg_min =", 4*den, "(阈值)")
for k in [1, 2, 3]:
    for t0 in [10^6, 10^7]:
        ck = 2^(k+3)*math.factorial(k+2)
        E_t0 = (C1[k]/2.0)*ck/math.sqrt(t0)
        N0 = (M[10^6] + E_t0)/den
        print("k=%d t0=%d: N0=%.6f  N0<4? %s" % (k, t0, N0, N0 < 4.0))

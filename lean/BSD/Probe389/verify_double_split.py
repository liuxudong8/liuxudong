# -*- coding: utf-8 -*-
"""
verify_double_split.py — 核验 L''(1) 的展开式（路线 A 第 2 步的数值证书）
=====================================================================
数学内容（本文件核验的等式）：

  L(s) = φ(s)·Λ(s)，  φ(s) = α^s / Γ(s)，  α = 2π/√389，
  Λ(s) = Σ_n a_n [ b_n^{s−2} Γ(2−s,b_n) + b_n^{−s} Γ(s,b_n) ]，b_n = α n。

逐项对 s 求二阶导、在 s = 1 取值（记 J(b) = ∫_b^∞ log t · e^{−t} dt，
K(b) = ∫_b^∞ (log t)² · e^{−t} dt）：

  T(1)   = 2 b^{−1} e^{−b}
  T'(1)  = 0                      ← log b 项精确抵消（关键，见下）
  T''(1) = 2 b^{−1} [ (log b)² e^{−b} − 2 log b · J(b) + K(b) ]

于是（φ'(1)·Λ'(1) 项因 Λ'(1) = Σ a_n T'(1)_n = 0 而消失）

  L''(1) = C·L(1) + 2 Σ_{n≥1} (a_n/n) [ (log b_n)² e^{−b_n} − 2 log b_n J(b_n) + K(b_n) ]

  C = (log α + γ)² + π²/6   （= φ''(1)/φ(1)，γ 为 Euler 常数，ψ'(1) = π²/6）

本文件用两种互相独立的算法核对这条等式：
  (A) 上式右端（系数表 + 四个初等/积分量，逐项求和）；
  (B) 反射级数 F(s) 在 s = 1 的二阶中心差分（不碰上式）。
两者相符即证明"展开式写对了"。同时给出 N = 800 的中段值与尾值，供 Lean 侧取常数。

输出三行关键数：mid(N=800)、tail(N=800)、以及 (A) vs (B) 的差。
"""
import mpmath as mp

mp.mp.dps = 40

N_COND = 389
ALPHA = 2 * mp.pi / mp.sqrt(N_COND)
EULER = mp.euler
NMAX = 800
A_INV = (0, 1, 1, -2, 0)          # a1,a2,a3,a4,a6
Q = 3000                           # 反射级数求和的项数上限


def primes_upto(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if s[i]]


def ap_modp(a1, a2, a3, a4, a6, p):
    assert a1 == 0
    tot = 0
    for x in range(p):
        R = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        d = (4 * R + a3 * a3) % p
        if d == 0:
            tot += 1
        else:
            tot += 2 if pow(d, (p - 1) // 2, p) == 1 else 0
    return p - tot


def build_an(nmax):
    primes = primes_upto(nmax)
    ap = {p: ap_modp(*A_INV, p) for p in primes}
    ppow = {}
    for p in primes:
        a = ap[p]
        prev2, prev1 = 1, a
        k, pk = 1, p
        while pk <= nmax:
            ppow[(p, k)] = prev1
            pk *= p
            k += 1
            if pk <= nmax:
                prev2, prev1 = prev1, a * prev1 - p * prev2
    an = {1: 1}
    for n in range(2, nmax + 1):
        m, v = n, 1
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                k = 0
                while m % p == 0:
                    m //= p
                    k += 1
                v *= ppow[(p, k)]
        if m > 1:
            v *= ppow[(m, 1)]
        an[n] = v
    return an


def gamma_upper(s, x):
    """Γ(s,x)，s 在 1 附近，x > 0（mpmath 自带 gammainc 的 upper 分支）。"""
    return mp.gammainc(s, x, mp.inf)


def F_L(s, an, epsL=1):
    """反射级数（Rubinstein 形式），临界带内收敛。"""
    sqN = mp.sqrt(N_COND)
    g1 = mp.gamma(s)
    s1 = mp.mpf(0)
    s2p = mp.mpf(0)
    for n in range(1, Q + 1):
        b = 2 * mp.pi * n / sqN
        s1 += an[n] * mp.power(n, -s) * gamma_upper(s, b) / g1
        s2p += an[n] * mp.power(n, s - 2) * gamma_upper(2 - s, b)
    C = mp.power(N_COND, 1 - s) * mp.power(2 * mp.pi, 2 * s - 2) / g1
    return s1 + C * s2p / epsL


def logmoments(b):
    """J(b) = ∫_b^∞ log t e^{−t}，K(b) = ∫_b^∞ (log t)² e^{−t}。"""
    J = mp.quad(lambda t: mp.log(t) * mp.e**(-t), [b, mp.inf])
    K = mp.quad(lambda t: mp.log(t) ** 2 * mp.e**(-t), [b, mp.inf])
    return J, K


def term(n, an):
    """2·(a_n/n)[...] 的一半：返回 g_n = (a_n/n)·[(log b)²e^{−b} − 2 log b J + K]。"""
    b = ALPHA * n
    J, K = logmoments(b)
    return (mp.mpf(an[n]) / n) * (mp.log(b) ** 2 * mp.e**(-b) - 2 * mp.log(b) * J + K)


def main():
    an = build_an(Q)
    assert an[1] == 1 and abs(an[N_COND]) == 1

    C = (mp.log(ALPHA) + EULER) ** 2 + mp.pi ** 2 / 6
    print(f"alpha = {mp.nstr(ALPHA, 12)}   C = (log a + gamma)^2 + pi^2/6 = {mp.nstr(C, 12)}")

    # L(1) = 2 Σ a_n e^{−αn}/n（收敛很快）
    L1 = 2 * mp.fsum(an[n] * mp.e ** (-ALPHA * n) / n for n in range(1, Q + 1))
    print(f"L(1)   = {mp.nstr(L1, 10)}      （秩 2：应 ~ 0）")

    g = {n: term(n, an) for n in range(1, NMAX + 60)}
    mid = C * L1 + 2 * mp.fsum(g[n] for n in range(1, NMAX + 1))
    tail = 2 * mp.fsum(g[n] for n in range(NMAX + 1, NMAX + 60))
    print(f"mid  (N = {NMAX}) = {mp.nstr(mid, 20)}")
    print(f"tail (N = {NMAX}) = {mp.nstr(tail, 6)}")
    print(f"(A) C*L(1) + 2*sum_(n<=800) g_n = {mp.nstr(mid + tail, 20)}")

    # (B) 独立算法：F(s) 的二阶中心差分
    h = mp.mpf(10) ** -6
    s0 = mp.mpf(1)
    d2 = (F_L(s0 + h, an) - 2 * F_L(s0, an) + F_L(s0 - h, an)) / h ** 2
    print(f"(B) F''(1) via diff (h = 1e-6)    = {mp.nstr(d2, 20)}")
    print(f"差 (A)-(B) = {mp.nstr(mid + tail - d2, 6)}   (差分误差量级 h^2 * L'''' ~ 1e-3·C)")

    # 尾界的定量形态：|tail| 与几何常数
    r = mp.e ** (-ALPHA / 2)
    print(f"\n几何衰减率 e^(-alpha/2) = {mp.nstr(r, 10)}")
    print(f"tail/{r}^{NMAX} = {mp.nstr(abs(tail) / r ** NMAX, 6)}   （应 ≤ 一个小的常数）")
    print(f"mid > 1.5 ? {mid > mp.mpf('1.5')}    tail < 1.5 ? {abs(tail) < mp.mpf('1.5')}")

    # ------------------------------------------------------------------
    # (C) 关键恒等式的数值核对（对应 Lean: logMoment_combo）
    #     (log b)^2 e^{-b} - 2 log b * J(b) + K(b) = ∫_b^∞ (log(t/b))^2 e^{-t} dt
    # ------------------------------------------------------------------
    print("\n恒等式核对（两个真积分，mp.quad）：")
    worst = mp.mpf(0)
    for n in (1, 2, 5, 20, 100, 389):
        b = ALPHA * n
        J, K = logmoments(b)
        combo = mp.log(b) ** 2 * mp.e ** (-b) - 2 * mp.log(b) * J + K
        integ = mp.quad(lambda t: mp.log(t / b) ** 2 * mp.e ** (-t),
                        [b, b + 2, b + 10, b + 40, b + 120])
        worst = max(worst, abs(combo - integ))
        print(f"  n={n:3d}  b={mp.nstr(b, 8)}  combo={mp.nstr(combo, 18)}  "
              f"int={mp.nstr(integ, 18)}  差={mp.nstr(combo - integ, 3)}")
    print(f"  最大偏差 = {mp.nstr(worst, 3)}")

    # ------------------------------------------------------------------
    # (D) 已证尾界（Lean: gE389_tail_bound，定理）
    #     tailE389(N) = (8/a^2) e^{-a(N+1)} / (1 - e^{-a})
    # ------------------------------------------------------------------
    bound = (8 / ALPHA ** 2) * mp.e ** (-ALPHA * (NMAX + 1)) / (1 - mp.e ** (-ALPHA))
    old_bound = 4 * mp.e ** (-ALPHA / 2 * NMAX)
    print(f"\n已证尾界 tailE389({NMAX}) = {mp.nstr(bound, 6)}")
    print(f"  旧口径 4e^(-aN/2)     = {mp.nstr(old_bound, 6)}   （证明不用它：N=0 处不成立）")
    print(f"  实际 |tail|           = {mp.nstr(abs(tail), 6)}   bound/|tail| = "
          f"{mp.nstr(bound / abs(tail), 6)}")


if __name__ == "__main__":
    main()



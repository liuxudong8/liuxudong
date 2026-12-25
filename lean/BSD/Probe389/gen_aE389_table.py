# -*- coding: utf-8 -*-
"""
gen_aE389_table.py — 生成 aE389_table.lean（389a1 前 800 个 a_n）
=================================================================
E : y^2 + y = x^3 + x^2 - 2x        [a1,a2,a3,a4,a6] = [0,1,1,-2,0]
N = 389, eps = +1, rank 2.

方法（全部是精确整数运算，无浮点）：
  · p ∤ 389：数点得 a_p = p - #{(x,y) : y^2+y = x^3+x^2-2x in F_p}；
  · p = 389：乘法约化，直接数点于极小模型（应得 a_p = ±1）；
  · a_{p^k} = a_p * a_{p^{k-1}} - p * a_{p^{k-2}}（Hecke 递推）；
  · a_{mn} = a_m a_n（(m,n)=1），由 p 幂表组装。

自检三条：
  1. a_389 = ±1（乘法约化）；
  2. |a_n| <= tau(n) * sqrt(n)（Hasse 型系数界，逐项浮点核）；
  3. 用反射公式在高精度下复算 L(1)、L''(1)：应得 L(1) ~ 0、L''(1) ~ 1.5186。
     第 3 条是端到端核验：曲线方程 + 系数表 + 反射公式三者一起对，才能复现
     Dokchitser/Sage 的 1.51863300057685。

输出：C:\\proj2\\BSD\\aE389_table.lean
"""
import math
import os

NMAX = 800
N_COND = 389
A_INV = (0, 1, 1, -2, 0)          # a1,a2,a3,a4,a6
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "aE389_table.lean")


def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def ap_modp(a1, a2, a3, a4, a6, p):
    """a_p = p - #affine points（点无穷远补上 +1）。a1 = 0 对本曲线成立。"""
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


def build_table(nmax):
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
        m, val = n, 1
        for p in primes:
            if p * p > m:
                break
            if m % p == 0:
                k = 0
                while m % p == 0:
                    m //= p
                    k += 1
                val *= ppow[(p, k)]
        if m > 1:
            val *= ppow[(m, 1)]
        an[n] = val
    return primes, ap, an


# ---------- 反射公式（复算 L(1) 与 L''(1)，float 足够判秩） ----------
def gamma_upper(s, x):
    if x <= 0:
        return math.gamma(s)
    if x < 20:
        gs = math.gamma(s)
        term, total, k = 1.0, 1.0 / s, 1
        while True:
            term *= -x / k
            total += term / (s + k)
            k += 1
            if k > 400 or abs(term / (s + k)) < 1e-18 * (1 + abs(total)):
                break
        return gs - (x ** s) * total
    t = x ** (s - 1) * math.exp(-x)
    ssum, term, prev, k = 1.0, 1.0, 1.0, 1
    while k <= 200:
        term *= (s - k) / x
        if abs(term) > abs(prev) and k > 3:
            break
        ssum += term
        prev, k = term, k + 1
        if abs(term) < 1e-18:
            break
    return t * ssum


def F_L(s, an, Q=NMAX, epsL=1):
    sqN = math.sqrt(N_COND)
    g1 = math.gamma(s)
    s1 = s2p = 0.0
    for n in range(1, Q + 1):
        b = 2 * math.pi * n / sqN
        s1 += an[n] * n ** (-s) * gamma_upper(s, b) / g1
        s2p += an[n] * n ** (s - 2) * gamma_upper(2 - s, b)
    C = N_COND ** (1 - s) * (2 * math.pi) ** (2 * s - 2) / g1
    return s1 + C * s2p / epsL


def main():
    primes, ap, an = build_table(NMAX)

    # 自检 1：乘法约化
    assert abs(ap[N_COND]) == 1, f"a_389 = {ap[N_COND]}"
    print(f"a_389 = {ap[N_COND]:+d}   (乘法约化, |a_p| = 1  ✓)")

    # 自检 2：|a_n| <= tau(n) sqrt(n)
    bad = []
    for n in range(1, NMAX + 1):
        tau = sum(1 for d in range(1, n + 1) if n % d == 0)
        if abs(an[n]) > tau * math.sqrt(n) + 1e-9:
            bad.append((n, an[n], tau * math.sqrt(n)))
    assert not bad, bad[:5]
    print(f"|a_n| <= tau(n)sqrt(n) 全 {NMAX} 项通过  ✓")

    # 自检 3：端到端复算 L(1), L''(1)
    h = 1e-3
    L0 = F_L(1.0, an)
    L2 = (F_L(1 + h, an) - 2 * L0 + F_L(1 - h, an)) / h ** 2
    print(f"L(1)      = {L0:+.6e}   (应 ~ 0)")
    print(f"L''(1)    = {L2:+.9f}   (应 ~ 1.518633001)")
    assert abs(L0) < 1e-4, "L(1) 不接近 0：曲线或系数表有问题"
    assert abs(L2 - 1.518633) < 5e-2, "L''(1) 偏离 1.5186：曲线或系数表有问题"
    print("端到端核验通过：曲线方程 + 系数表 + 反射公式互相一致  ✓")

    # ---------- 写 Lean 表 ----------
    lines = [
        "-- 自动生成：a_n(389a1) 前 800 项",
        "-- 生成器：BSD/Probe389/gen_aE389_table.py（精确整数数点 + Hecke 递推，无浮点）",
        "-- E : y^2 + y = x^3 + x^2 - 2x，N = 389，eps = +1，rank 2；a_389 = %+d（乘法约化）" % ap[N_COND],
        "def aE389_raw : Nat -> Int",
    ]
    for n in range(NMAX + 1):
        v = 0 if n == 0 else an[n]
        lines.append(f"| {n} => {v}")
    lines.append("| _ => 0")
    lines.append("")
    lines.append(f"def aE389 (n : Nat) : Int := if n <= {NMAX} then aE389_raw n else 0")
    lines.append("")
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))
    print(f"写 {os.path.abspath(OUT)}  ({len(lines)} 行)")


if __name__ == "__main__":
    main()

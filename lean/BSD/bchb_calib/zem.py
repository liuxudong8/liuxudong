"""numpy 快速 Euler-Maclaurin 实现：zeta(s), Hurwitz zeta(s,a), L(chi5, s)。
用于 BCHB 数值定标（LC.1 矩数值积分）。精度对照 mpmath 验证（绝对误差 1e-10 级）。
"""
import numpy as np
from fractions import Fraction

def _bernoulli_even(m):
    """B_{2m} 精确分数"""
    B = [Fraction(1)]
    for n in range(1, 2*m+1):
        s = Fraction(0)
        for k in range(n):
            s += _comb(n+1, k) * B[k]
        B.append(-s / (n+1))
    return [float(B[2*k]) for k in range(1, m+1)]

def _comb(n, k):
    from math import comb
    return Fraction(comb(n, k))

B = _bernoulli_even(12)  # B_2..B_24
FACT = [float(Fraction(1))]
for i in range(1, 30):
    FACT.append(FACT[-1]*i)

def _rising(s, m):
    """(s)_{m} = s(s+1)...(s+m-1)，m>=1"""
    return np.prod([s + k for k in range(m)]) if m >= 1 else 1.0

def hurwitz_em(s, a, M=12):
    """zeta(s, a) 复参数 s (python complex)，0<a<=1。
    E-M: sum_{n=0}^{N-1}(n+a)^{-s} + (N+a)^{1-s}/(s-1) + 1/2 (N+a)^{-s}
         + sum_{k=1}^{M} B_{2k}/(2k)! (s)_{2k-1} (N+a)^{-s-2k+1}
    E-M 收敛需要 |s|/N << 2pi；N~t/2pi 时恰好临界不衰减，取 2 倍裕度。
    """
    t = abs(s.imag)
    N = int(t/np.pi) + 40
    n = np.arange(0, N, dtype=np.float64) + a
    S = np.sum(n ** (-s))
    NA = N + a
    NA_s = NA ** (-s)
    tail = NA ** (1-s) / (s-1) + 0.5 * NA_s
    for k in range(1, M+1):
        b = B[k-1] / FACT[2*k]
        rise = _rising(s, 2*k-1)
        tail += b * rise * NA ** (-s - (2*k-1))
    return S + tail

def zeta_em(s):
    """Riemann zeta（复数 s，非 1）"""
    return hurwitz_em(s, 1.0)

def Lchi5_em(s):
    """L(s, chi5) = 5^{-s} [ zeta(s,1/5)-zeta(s,2/5)-zeta(s,3/5)+zeta(s,4/5) ]"""
    p5 = 5.0 ** (-s)
    return p5 * (hurwitz_em(s, 0.2) - hurwitz_em(s, 0.4) - hurwitz_em(s, 0.6) + hurwitz_em(s, 0.8))

def zeta_and_derivs(s, h=0.05):
    """zeta(s), zeta'(s), zeta''(s) via 3-point central difference in sigma"""
    v_m = zeta_em(s - h)
    v_0 = zeta_em(s)
    v_p = zeta_em(s + h)
    return v_0, (v_p - v_m)/(2*h), (v_p - 2*v_0 + v_m)/(h*h)

def Lchi5_and_derivs(s, h=0.05):
    v_m = Lchi5_em(s - h)
    v_0 = Lchi5_em(s)
    v_p = Lchi5_em(s + h)
    return v_0, (v_p - v_m)/(2*h), (v_p - 2*v_0 + v_m)/(h*h)

if __name__ == "__main__":
    import mpmath as mp
    mp.mp.dps = 30
    pts = [complex(0.37, 3e4), complex(0.37, 1e5), complex(0.37, 2e5), complex(0.6, 1e5)]
    for s in pts:
        ref_zeta = complex(mp.zeta(s))
        my_zeta = zeta_em(s)
        ref_L = complex(mp.power(5, -s) * (mp.zeta(s, mp.mpf('0.2')) - mp.zeta(s, mp.mpf('0.4'))
                                           - mp.zeta(s, mp.mpf('0.6')) + mp.zeta(s, mp.mpf('0.8'))))
        my_L = Lchi5_em(s)
        print(f"s={s}: |dzeta|={abs(ref_zeta-my_zeta):.2e}  |dL|={abs(ref_L-my_L):.2e}")

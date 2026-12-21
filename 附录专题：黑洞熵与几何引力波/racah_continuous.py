# -*- coding: utf-8 -*-
"""
连续 6j（Racah 公式，Gamma 函数实现），接受任意实数 j，用于 WKB 渐近分析。
半整数点与 sympy.wigner_6j 对拍验证；物理上 j 仍量子化，连续延拓仅用于
解析地研究 6j/15j 作为数学函数的驻相（Ponzano-Regge 式）渐近。
"""
import numpy as np
from scipy.special import gammaln
from sympy.physics.wigner import wigner_6j


def _delta(a, b, c):
    """Δ(a b c) 的对数，Gamma 形式。"""
    return 0.5 * (gammaln(a + b - c + 1) + gammaln(a - b + c + 1)
                  + gammaln(-a + b + c + 1) - gammaln(a + b + c + 2))


def _tri_ok(a, b, c):
    return (c >= abs(a - b) - 1e-9 and c <= a + b + 1e-9
            and a >= 0 and b >= 0 and c >= 0)


def wigner_6j_cont(a, b, c, d, e, f):
    """{a b c; d e f}，Racah 求和，t 为整数，j 可实数。"""
    # 四个三角关系，任一不满足系数为 0
    if not (_tri_ok(a, b, c) and _tri_ok(a, e, f)
            and _tri_ok(b, d, f) and _tri_ok(c, d, e)):
        return 0.0
    log_deltas = (_delta(a, b, c) + _delta(a, e, f)
                  + _delta(b, d, f) + _delta(c, d, e))
    if not np.isfinite(log_deltas):
        return 0.0
    t_lo = int(np.ceil(max(a + b + c, a + e + f, b + d + f, c + d, e)))
    t_hi = int(np.floor(min(a + b + d + e, a + c + d + f, b + c + e + f)))
    s = 0.0
    for t in range(t_lo, t_hi + 1):
        # (t+1)! 与各分母阶乘的对数
        log_num = gammaln(t + 2)
        log_den = (gammaln(t - a - b - c + 1) + gammaln(t - a - e - f + 1)
                   + gammaln(t - b - d - f + 1) + gammaln(t - c - d - e + 1)
                   + gammaln(a + b + d + e - t + 1)
                   + gammaln(a + c + d + f - t + 1)
                   + gammaln(b + c + e + f - t + 1))
        if not np.isfinite(log_den):
            continue
        term = np.exp(log_num - log_den)
        s += term if t % 2 == 0 else -term
    return np.exp(log_deltas) * s


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    print("半整数点对拍 sympy：")
    worst = 0.0
    for _ in range(12):
        # 随机合法半整数 6j
        while True:
            j = np.round(rng.integers(0, 5, size=6) + 0.5 * rng.integers(0, 2, 6), 1)
            a, b, c, d, e, f = j
            try:
                ref = float(wigner_6j(a, b, c, d, e, f))
                break
            except ValueError:
                continue
        mine = wigner_6j_cont(a, b, c, d, e, f)
        err = abs(mine - ref) / max(abs(ref), 1e-12)
        worst = max(worst, err)
    print(f"  12 组随机合法 6j 最大相对误差：{worst:.2e}")

    # 固定几个明确值
    for args in [(2, 2, 2, 2, 2, 2), (1, 1, 1, 1, 1, 1), (3, 2, 2, 2, 2, 1)]:
        ref = float(wigner_6j(*args))
        mine = wigner_6j_cont(*args)
        print(f"  {args}: sympy={ref:+.8f} cont={mine:+.8f}")

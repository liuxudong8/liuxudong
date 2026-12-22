# -*- coding: utf-8 -*-
"""
pywigxjpf（C 库）对拍 sympy 与速度基准
======================================
统一用整数 2j 口径（半整数→奇数）。pywigxjpf 直接吃整数；
sympy 侧用 Rational(t,2) 转精确半整数，避免 float 被 sympify 成 Float。
验证 3j/6j/9j（含整数、半整数），并测单个 6j 耗时与大 j 可用性。
"""
import time
import sympy as sp
import numpy as np
import pywigxjpf as wig
from sympy.physics.wigner import wigner_3j, wigner_6j, wigner_9j

MAX_TWO_J = 120
wig.wig_table_init(MAX_TWO_J, 9)
wig.wig_temp_init(MAX_TWO_J)


def rj(t):
    """整数 2j -> sympy 精确 j。"""
    return sp.Rational(int(t), 2)


rng = np.random.default_rng(2026)


def tri_ok(x, y, z):
    """2j 口径三角：不等式 + 奇偶（奇数个数须 0 或 2）。"""
    if abs(x - y) > z or z > x + y:
        return False
    n_odd = (x % 2) + (y % 2) + (z % 2)
    return n_odd in (0, 2)


# ---------- 3j 对拍（含半整数），t 为 2j/2m 整数 ----------
err3, n3 = 0.0, 0
for _ in range(2000):
    t = rng.integers(0, 24, 3)          # 2j
    a, b, c = t
    if not tri_ok(a, b, c):
        continue
    m1 = rng.integers(-a, a + 1)
    m2 = rng.integers(-b, b + 1)
    m3 = -(m1 + m2)
    if abs(m3) > c:
        continue
    cv = float(wigner_3j(rj(a), rj(b), rj(c), rj(m1), rj(m2), rj(m3)))
    wv = wig.wig3jj(a, b, c, m1, m2, m3)
    err3 = max(err3, abs(cv - wv) / max(abs(cv), 1e-15))
    n3 += 1
print(f"3j 对拍 {n3} 组，最大相对误差：{err3:.2e}")

# ---------- 6j 对拍（含半整数） ----------
err6, n6 = 0.0, 0
for _ in range(3000):
    t = rng.integers(0, 24, 6)
    a, b, c, d, e, f = t
    # 四三角（2j 口径，含奇偶）：(a,b,c)(c,d,e)(a,e,f)(b,d,f)
    if not (tri_ok(a, b, c) and tri_ok(c, d, e)
            and tri_ok(a, e, f) and tri_ok(b, d, f)):
        continue
    cv = float(wigner_6j(rj(a), rj(b), rj(c), rj(d), rj(e), rj(f)))
    wv = wig.wig6jj(a, b, c, d, e, f)
    err6 = max(err6, abs(cv - wv) / max(abs(cv), 1e-15))
    n6 += 1
print(f"6j 对拍 {n6} 组，最大相对误差：{err6:.2e}")

# ---------- 9j 对拍（跳过 sympy 拒绝的非法耦合配置） ----------
err9, n9 = 0.0, 0
tries = 0
while n9 < 100 and tries < 4000:
    tries += 1
    t = rng.integers(0, 12, 9)
    try:
        cv = float(wigner_9j(*[rj(x) for x in t]))
    except ValueError:
        continue
    wv = wig.wig9jj(*[int(x) for x in t])
    err9 = max(err9, abs(cv - wv) / max(abs(cv), 1e-15))
    n9 += 1
print(f"9j 对拍 {n9} 组，最大相对误差：{err9:.2e}")

# ---------- 单个 6j 速度（2j 口径） ----------
args = (16, 18, 14, 12, 10, 20)
N = 20000
t0 = time.perf_counter()
for _ in range(N):
    wig.wig6jj(*args)
dt = (time.perf_counter() - t0) / N
print(f"单个 6j 平均耗时：{dt * 1e6:.3f} μs（{N} 次）")

# ---------- 大 j 6j ----------
for big in (20, 25, 40):
    t = 2 * big
    print(f"6j j={big}（全同）：{wig.wig6jj(t, t, t, t, t, t):.8g}")

t0 = time.perf_counter()
for _ in range(1000):
    wig.wig6jj(50, 48, 46, 44, 42, 40)
dt = (time.perf_counter() - t0) / 1000
print(f"大 j(~25) 单个 6j：{dt * 1e6:.3f} μs")

wig.wig_temp_free()
wig.wig_table_free()

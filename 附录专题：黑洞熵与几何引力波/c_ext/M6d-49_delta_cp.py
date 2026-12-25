# -*- coding: utf-8 -*-
"""M6d-49  delta_CP 公式 vs 框架 Z3 相位（精确，sympy）
  1. J_{3_1}(zeta5) 精确值与辐角；|J|^2 = 4 - phi
  2. delta_CP 的 NH/IH 精确值（v4 用 122 度，误差 0.386/0.193 度）
  3. "360 - arg" == arg(镜像)，精确
  4. J_{3_1}(zeta3) = 1 精确 -> 3 阶根上无 CP 相位
  5. arg/360 无理的严格判定：J^2/|J|^2 是否为 Q(zeta5) 中单位根(+-zeta5^k)
  6. 与 120k / 72k / 72k+120m 格的距离
"""
import sympy as sp
import math

phi = (1 + sp.sqrt(5)) / 2
z5 = sp.exp(2 * sp.pi * sp.I / 5)
z3 = sp.exp(2 * sp.pi * sp.I / 3)

def jones(t):
    return sp.expand(t + t**3 - t**4)

J = sp.simplify(jones(z5))
print("1) J_{3_1}(zeta5) =", J)
print("   数值 =", complex(J))
mod2 = sp.simplify(sp.re(J)**2 + sp.im(J)**2)
print("   |J|^2 =", mod2, " = 4-phi ?", sp.simplify(mod2 - (4 - phi)) == 0,
      " 数值 =", sp.N(mod2, 15))

a = math.degrees(math.atan2(complex(J).imag, complex(J).real))
print("\n2) arg = %.10f deg" % a)
for n in (1, 2):
    d = (360 - a / n) % 360
    print("   n=%d : delta = %.6f deg   [标准 -180..180] %.6f" % (n, d, ((d + 180) % 360) - 180))
print("   v4 (122 deg) -> 238 / 299 ; 误差 %.4f / %.4f deg" % (abs((360 - a) - 238), abs((360 - a / 2) - 299)))

Jm = sp.simplify(jones(z5**-1))
am = math.degrees(math.atan2(complex(Jm).imag, complex(Jm).real))
print("\n3) J(t^-1) 数值 =", complex(Jm), " arg = %.10f" % am)
print("   360-arg = %.10f ; 与 arg(镜像) mod 360 之差 = %.2e"
      % (360 - a, abs(((am + 360) % 360) - ((360 - a) % 360))))

J3 = sp.simplify(jones(z3))
print("\n4) J_{3_1}(zeta3) =", sp.simplify(J3), " -> arg = 0, delta_CP = 0 (无 CP 破坏)")

r = sp.simplify(J**2 / mod2)
hits = []
for k in range(5):
    for s in (1, -1):
        if abs(complex(sp.simplify(r - s * z5**k))) < 1e-25:
            hits.append((s, k))
print("\n5) r = J^2/|J|^2 是否等于 +-zeta5^k :", hits if hits else "全部 10 个都不相等")
print("   -> arg/360 有理 ?", "是" if hits else "否（Q(zeta5) 中单位根恰为 +-zeta5^k）")

print("\n6) 格距离:")
for step in (120, 72):
    k = round(a / step)
    print("   最近 %3d 度格: %3d, 差 %+8.4f deg" % (step, k * step, a - k * step))
best = min(((abs(a - (72 * k + 120 * m)), k, m) for k in range(6) for m in range(3)))
print("   最近 72k+120m = %d, 差 %+8.4f deg" % (72 * best[1] + 120 * best[2], best[0]))
print("   arg - 120 = %.6f deg (%.4f%%)" % (a - 120, (a - 120) / 120 * 100))

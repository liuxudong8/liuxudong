# -*- coding: utf-8 -*-
"""M6d-40 投影角 vs Immirzi 参数：同一性检验
===============================================================================
本书的 alpha 公式（E-05）:
    alpha = sin(theta12) / (24*pi),   即  z := sin(theta12) = 24*pi/alpha^-1
Immirzi 的第二种定义（M6d-29 §0，Y-map 比值）:
    j^pm = |1 ± gamma| k / 2,   gamma = (j^+ - j^-)/(j^+ + j^-)   ->  gamma 是整数比

三条判据（先写死，不许事后调整）
  A. 字面同一 z = gamma：gamma 必须是分母足够小的有理数。检验 z* 的连分数。
  B. 投影读法：把 gamma 与"投影角"用教科书映射相连，反解 gamma，看是否落在
     小有理数或已知 Immirzi 值上。
  C. 结构性判据（最硬）：两扇区乘积 0.5|cos t + cos(gamma t)| = |cos(a t) cos(b t)|,
     a=(1+gamma)/2, b=(1-gamma)/2。峰高序列闭合 <=> (1+gamma)/(1-gamma) 为有理数；
     "每 N 峰一高" <=> 该比值为整数。gamma=1/2 -> 3（与 M6d-29 的四峰一高一致）。
     故 gamma 必须是 (n-1)/(n+1) 型。z* 给 3.4466，非整数 -> 判否。
运行: python M6d-40_gamma_vs_theta12.py
"""
import math

ALPHA_INV = 137.035999177      # CODATA 2022
ALPHA_SIG = 2.1e-8             # 1 sigma
TO_DEG = 180.0 / math.pi


def cf(x, n=16):
    """连分数展开与收敛子"""
    a, f = [], x
    for _ in range(n):
        ai = int(math.floor(f))
        a.append(ai)
        f = 1.0 / (f - ai) if abs(f - ai) > 1e-300 else 1e300
    p0, q0, p1, q1 = 0, 1, 1, 0
    conv = []
    for ai in a:
        p0, q0, p1, q1 = p1, q1, ai * p1 + p0, ai * q1 + q0
        conv.append((p1, q1))
    conv = [(p, q) for (p, q) in conv if p > 0 and q > 0]
    return a, conv


def digits(x, y):
    d = abs(x - y)
    return 99.0 if d == 0 else -math.log10(d)


def _safe(fn, g):
    try:
        return fn(g)
    except (ValueError, ZeroDivisionError):
        return float("nan")


def invert(f, z, lo=1e-6, hi=2e4, n=140):
    """对数网格找括号再二分，返回全部根"""
    grid = [lo * (hi / lo) ** (i / (n - 1.0)) for i in range(n)]
    roots, prev = [], None
    for g in grid:
        v = _safe(f, g)
        if prev is not None and not (math.isnan(v) or math.isnan(prev[1])):
            if (prev[1] - z) * (v - z) <= 0:
                a, b, fa = prev[0], g, prev[1]
                for _ in range(200):
                    m = 0.5 * (a + b)
                    vm = _safe(f, m)
                    if math.isnan(vm):
                        break
                    if (vm - z) * (fa - z) <= 0:
                        b = m
                    else:
                        a, fa = m, vm
                r = 0.5 * (a + b)
                if all(abs(r - q) > 1e-6 for q in roots):
                    roots.append(r)
        prev = (g, v)
    return roots


def main():
    z = 24 * math.pi / ALPHA_INV
    zsig = z * (ALPHA_SIG / ALPHA_INV)
    print("=" * 78)
    print("输入")
    print("  alpha^-1        = %.9f +- %.1e" % (ALPHA_INV, ALPHA_SIG))
    print("  24*pi           = %.15f" % (24 * math.pi))
    print("  z* = 24pi/a^-1  = %.15f   (+- %.1e)" % (z, zsig))
    print("  theta* = arcsin z* = %.9f deg = %.12f rad"
          % (math.asin(z) * TO_DEG, math.asin(z)))
    print("  本书三取法: 1/1.8175=%.12f | sin(33.38124deg)=%.12f | sqrt(3/10)=%.12f"
          % (1 / 1.8175, math.sin(33.38124 * math.pi / 180), math.sqrt(0.3)))
    print("  对应 alpha^-1 = %.9f | %.9f | %.9f"
          % (24 * math.pi * 1.8175,
             24 * math.pi / math.sin(33.38124 * math.pi / 180),
             24 * math.pi / math.sqrt(0.3)))

    # ---------------- 判据 A ----------------
    print("=" * 78)
    print("判据 A：字面同一 z = gamma = (j+ - j-)/(j+ + j-)（整数比）")
    a, conv = cf(z)
    print("  z* 的连分数 = %s" % a)
    print("  收敛子 p/q：")
    for p, q in conv:
        v = p / q
        print("     %10d/%-10d = %.15f  一致 %5.2f 位  隐含 alpha^-1 = %.9f"
              % (p, q, v, digits(z, v), 24 * math.pi / v))
    print("  达到各精度所需的最小分母：")
    for nd in (4, 5, 6, 8, 10, 11, 12):
        need = None
        for p, q in conv:
            if digits(z, p / q) >= nd:
                need = (p, q)
                break
        if need:
            print("     %2d 位 -> p/q = %d/%d（分母 %d，隐含 alpha^-1 = %.9f）"
                  % (nd, need[0], need[1], need[1], 24 * math.pi / (need[0] / need[1])))
        else:
            print("     %2d 位 -> 收敛子不足" % nd)
    print("  分母 <= 30 的全部近似（差 < 1e-3）：")
    for q in range(1, 31):
        p = round(z * q)
        if p > 0 and abs(p / q - z) < 1e-3:
            print("     %2d/%2d = %.12f  差 %.2e  一致 %.2f 位  隐含 alpha^-1 = %.6f"
                  % (p, q, p / q, abs(p / q - z), digits(z, p / q), 24 * math.pi * q / p))

    # ---------------- 判据 B ----------------
    print("=" * 78)
    print("判据 B：把投影角与 gamma 用教科书映射相连，反解 gamma（gamma in (1e-6, 2e4]）")
    maps = [
        ("z=gamma                     ", lambda g: g),
        ("z=gamma/sqrt(1+gamma^2)     ", lambda g: g / math.sqrt(1 + g * g)),
        ("z=1/sqrt(1+gamma^2)         ", lambda g: 1 / math.sqrt(1 + g * g)),
        ("z=2gamma/(1+gamma^2)        ", lambda g: 2 * g / (1 + g * g)),
        ("z=sqrt((1-gamma)/(1+gamma)) ", lambda g: math.sqrt((1 - g) / (1 + g))),
        ("z=(1-gamma)/(1+gamma)       ", lambda g: (1 - g) / (1 + g)),
        ("z=sqrt(gamma)               ", lambda g: math.sqrt(g)),
        ("z=sin(2arctan gamma)        ", lambda g: math.sin(2 * math.atan(g))),
        ("z=tanh(gamma)               ", lambda g: math.tanh(g)),
    ]
    known = {"ln2/(pi*sqrt3)=0.127383": math.log(2) / (math.pi * math.sqrt(3)),
             "0.237500(Ghosh-Mitra)": 0.2375,
             "1/2": 0.5, "1/3": 1.0 / 3.0,
             "1/sqrt6=0.408248": 1 / math.sqrt(6),
             "0.274000": 0.274}
    for name, f in maps:
        roots = invert(f, z)
        if not roots:
            print("  %s -> 无解" % name)
            continue
        for g in roots[:1]:
            best = min(known.items(), key=lambda kv: abs(kv[1] - g))
            small = min(((p / q, p, q) for q in range(1, 13) for p in range(1, 13 * q)),
                        key=lambda t: abs(t[0] - g))
            print("  %s -> gamma=%.9f | 最近已知值 %s 差 %.2e | 最近小有理数 %d/%d=%.6f 差 %.2e"
                  % (name, g, best[0], abs(best[1] - g),
                     small[1], small[2], small[0], abs(small[0] - g)))

    # ---------------- 判据 C ----------------
    print("=" * 78)
    print("判据 C（结构性）：峰高闭合 <=> (1+g)/(1-g) 有理；每 N 峰一高 <=> 该值为整数")
    for g in (0.0, 1.0 / 4.0, 1.0 / 3.0, 2.0 / 5.0, 1.0 / 2.0, 2.0 / 3.0, z):
        r = (1 + g) / (1 - g)
        tag = "整数 -> 闭合" if abs(r - round(r)) < 1e-9 else "非整数 -> 不闭合"
        print("  gamma=%-10.6f (1+g)/(1-g)=%10.6f  %s  零点两族 2pi/(1+g)=%7.4f, 2pi/(1-g)=%7.4f"
              % (g, r, tag, 2 * math.pi / (1 + g), 2 * math.pi / (1 - g)))
    r = (1 + z) / (1 - z)
    print("")
    print("  z* 要求 (1+g)/(1-g) = %.9f；最近整数 %d（差 %.4f），最近半整数 %.1f（差 %.4f）"
          % (r, round(r), abs(r - round(r)), round(2 * r) / 2.0, abs(r - round(2 * r) / 2.0)))
    print("  反过来：要求 (1+g)/(1-g)=n 整数 <=> g=(n-1)/(n+1)，则 alpha^-1 = 24pi(n+1)/(n-1)：")
    for n in range(2, 9):
        g = (n - 1.0) / (n + 1.0)
        print("     n=%d -> gamma=%d/%d=%.6f  alpha^-1=%.6f  偏 %+.4f"
              % (n, n - 1, n + 1, g, 24 * math.pi / g, 24 * math.pi / g - ALPHA_INV))
    print("  => 结论 C：'投影角=gamma' 要求 (1+g)/(1-g)=%.4f 为整数，实际差 %.3f，判否；"
          % (r, abs(r - round(r))))
    print("     而整数族 g=(n-1)/(n+1) 给 alpha^-1 最小只能到 n=8 的 %.4f（差 %.1f），整族都不通。"
          % (24 * math.pi * 9 / 7.0, 24 * math.pi * 9 / 7.0 - ALPHA_INV))


if __name__ == "__main__":
    main()

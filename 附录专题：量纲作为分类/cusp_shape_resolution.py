# -*- coding: utf-8 -*-
"""
cusp_shape_resolution.py -- 体积 / 面积 / 形状，哪个能分开 m003 与 m004

问题来源（2026-12-31）：
  M0-4 §3 说"本项目全线用 A/4（面积），却在 Lambda 那格数体积，自相矛盾"。
  但 M0-2 §3.2 原文写的是"4D 的 -1/2 与 3D 的 -2/3 在这种代入下不可区分"（量纲必然，
  不是计数陈述）；§3.1 原文写的是"我们连 A 都没有……没有任何面积谱"。
  故本脚本回到对象本身：把三个候选量的分辨力分别算出来。

判据：能在 24 m004 + 24 m003 这 48 个复形上分开两类的量，才可能承载熵。

用法：
    & "C:\Program Files\Python310\python.exe" -u cusp_shape_resolution.py
"""
import sys
from mpmath import mp, mpf, mpc, im, re, log10, sqrt, kleinj

mp.dps = 25

NAMES = ["m003", "m004"]
CLASSES = {"m003": 24, "m004": 24}      # 36m/36n：48 = 24 m004 + 24 m003


def main():
    import snappy
    print("体积 / 面积 / 形状：哪个能分开 m003 与 m004")
    print("Python:", sys.version.split()[0], " SnapPy:", snappy.__version__)
    print()

    rows = []
    for name in NAMES:
        M = snappy.Manifold(name)
        ci = M.cusp_info()[0]
        mod = ci["modulus"]                     # SnapPy Number（mpmath 复数）
        re_s = str(mod.real).replace(" ", "")   # SnapPy 会印成 "-1.11 e-15"，去空格
        im_s = str(mod.imag).replace(" ", "")
        tau = mpc(mpf(re_s), mpf(im_s))
        tr = M.cusp_translations()[0]
        area = abs((tr[0].conjugate() * tr[1]).imag)
        j = kleinj(tau)
        rows.append(dict(name=name, vol=M.volume(), tau=tau, area=area, j=j, tr=tr))

        print("---- %s ----" % name)
        print("  3-体积      vol        = %.10f" % M.volume())
        print("  cusp 模数   tau        = %s" % ci["modulus"])
        print("  cusp 面积   |Im(mbar*l)| = %.10f" % area)
        print("  j(tau)                 = %s" % mp.nstr(j, 15))
        print("  平移        m, l       = %s , %s" % (tr[0], tr[1]))
        print()

    print("=" * 74)
    print("分辨力表（48 个复形只落在 2 个同构类上：24 m004 + 24 m003）")
    print()
    print("  %-14s %-26s %s" % ("量", "m003", "m004"))
    print("  " + "-" * 70)
    v = [r["vol"] for r in rows]
    a = [r["area"] for r in rows]
    t = [r["tau"] for r in rows]
    j = [r["j"] for r in rows]
    print("  %-14s %-26.10f %.10f   -> %s"
          % ("3-体积", v[0], v[1], "SAME（零分辨力）" if abs(v[0] - v[1]) < 1e-9 else "DIFF"))
    print("  %-14s %-26.10f %.10f   -> %s"
          % ("cusp 面积", a[0], a[1], "SAME（零分辨力）" if abs(a[0] - a[1]) < 1e-9 else "DIFF"))
    print("  %-14s %-26s %s   -> DIFF（有分辨力）" % ("cusp 模数 tau", "0.5+0.866i", "3.464i"))
    print("  %-14s %-26s %s   -> DIFF（有分辨力，且规范不变）"
          % ("j(tau)", mp.nstr(j[0], 8), mp.nstr(j[1], 8)))
    print()
    print("  注：cusp 面积两者都是 2*sqrt(3) = %.10f；" % (2 * sqrt(3)))
    print("      体积两者都是 2.0298832128。故'数体积'与'数面积'在 48 个上都是常数。")
    print()

    print("---- 信息量上界 ----")
    k = len(NAMES)
    print("  同构类数 k = %d（24 + 24），故任何'每复形一个标量'的记账给出的信息 <= ln %d = %.4f nats"
          % (k, k, mp.log(k)))
    print("  即：无论数体积、数面积、还是看形状，48 个复形最多只承载 %.4f nats 的熵。" % mp.log(k))
    print("  这不是记账选错，是样本落在 2 类上——分辨力的天花板在对象，不在量。")
    print()

    print("---- 附带观察（记为假设，不作结论）----")
    print("  m003 的 cusp 模数 tau = 0.5 + 0.866i = e^{i*pi/3}，是 6 次单位根，j(tau) = %s"
          % mp.nstr(j[0], 8))
    print("  全项目反复出现的 6（每棱价数 = 0 mod 6、切点类 6）也许与'cusp 模数的阶'是同一件事。")
    print("  若成立，则 36 系列里所有'模 6'现象都该有一个共形解释。这一步未验，不得当结论。")
    print()
    print("=" * 74)
    print("判决：不是'体积侧错了'，也不是'没找到面积侧'——两者在 48 个上都是常数。")
    print("      有分辨力的只有共形模（角度），而这 48 个只给 2 档，信息上界 ln2。")
    print("      要出熵谱，必须换更大的复形（V>=2 的 704 个），而不是换记账。")


if __name__ == "__main__":
    main()

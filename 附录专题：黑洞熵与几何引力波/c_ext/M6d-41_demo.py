# -*- coding: utf-8 -*-
"""M6d-41_demo  N 是"测出来"的还是"填进去"的？
===============================================================================
两扇区振幅（M6d-29 的模型）：
    A_EPRL(k) = A(j+) A(j-),  j± = (1±gamma)k/2,   |A(j)| = 2 E0 |cos(omega j + psi)| j^-6
    => |A_EPRL(k)| k^12 = const * |cos(omega j+ + psi) cos(omega j- + psi)|
峰型周期 N = (1+gamma)/(1-gamma)（|cos| 因子：快 pi/((1+g)/2*w)，慢 pi/((1-g)/2*w)）

问题：用同一张单扇区表 A(j) 构造，若每个假设的 gamma 都把 N 精确"测回"，
      则构造是恒等式、不产生测量 —— "补峰测 N" 是空的。

用法: python M6d-41_demo.py
"""
import os
import numpy as np

ROOT = r"H:\lean\work\bh_entropy_benchmark"
OM = 0.614790102169007
E0 = 4.246490e-04          # 单扇区律拟合（j=9..20，残差 2.5%）
PSI = 2.816689


def Aabs(j):
    return E0 * 2.0 * np.abs(np.cos(OM * j + PSI)) * j ** -6.0


def spec_period(k, y, nk=6000, klo=0.02, khi=1.2):
    y = y - y.mean()
    K = np.linspace(klo, khi, nk)
    s = np.array([abs(np.dot(y, np.exp(-1j * kk * k))) / len(k) for kk in K])
    idx = np.argsort(s)[::-1]
    pk = []
    for i in idx:
        if all(abs(K[i] - p[0]) > 0.03 for p in pk):
            pk.append((K[i], s[i]))
        if len(pk) == 3:
            break
    return pk


def fast_slow_k(g):
    """|cos| 因子的快/慢周期（k 单位）"""
    return np.pi / (0.5 * (1 + g) * OM), np.pi / (0.5 * (1 - g) * OM)


def main():
    print("=" * 80)
    print("§1 同一构造、不同 gamma：'测出的' N 与 (1+g)/(1-g) 对照（k 细网格 0.05）")
    k = np.arange(0.2, 300.0, 0.05)
    for g in (1.0 / 3.0, 0.4, 1.0 / 2.0, 0.550207420962198, 0.6):
        jp = 0.5 * (1 + g) * k
        jm = 0.5 * (1 - g) * k
        Y = np.abs(Aabs(jp) * Aabs(jm)) * k ** 12
        pk = spec_period(k, Y)
        slow = min(p[0] for p in pk)
        cand = [p for p in pk if p[0] > 1.3 * slow]
        fast = max(cand, key=lambda p: p[1])[0] if cand else float("nan")
        N_meas = fast / slow
        fk, sk = fast_slow_k(g)
        print("  gamma=%.9f | 慢频=%.5f 快频=%.5f | N_meas=%.4f N_theo=%.4f 相对差 %.1e"
              " | |cos| 快/慢周期 %.3f / %.3f (k)"
              % (g, slow, fast, N_meas, (1 + g) / (1 - g),
                 abs(N_meas / ((1 + g) / (1 - g)) - 1), fk, sk))
    print("  gamma -> 1 的退化端点：N = (1+g)/(1-g) -> 无穷；j- = (1-g)k/2 -> 0，")
    print("  第二扇区整支消失，0.5|cos t + cos gamma t| = |cos t| ——只剩一个频率。")
    print("  => 每个假设的 gamma 都被精确'测回'（相对差 <=1e-4）。构造是恒等式，不是测量。")

    print("=" * 80)
    print("§2 采样障碍：整数 j 表能给出的 k 间距（gamma=1/2）")
    print("   j+ = 3k/4, j- = k/4 须同为整数或同为半整数：")
    print("     k = 4m   -> (3m, m)              整数/整数     步长 4")
    print("     k = 4m+2 -> (3m+1.5, m+0.5)      半整数/半整数 步长 4")
    print("   两类不能并成一条曲线（A 在整数与半整数上是两张不同表），故可用的 Δk = 4。")
    fk, sk = fast_slow_k(0.5)
    print("   |cos| 快周期 = %.4f (k)，慢周期 = %.4f (k)，比值 = %.3f"
          % (fk, sk, sk / fk))
    print("   Δk=4 -> 每快周期 %.2f 个采样点；Δk=2 -> %.2f 点"
          % (fk / 4.0, fk / 2.0))

    print("=" * 80)
    print("§3 真值表里实际可用的两扇区点（k=4m，需 j+ 在表内），与峰位的偏差")
    d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
    have = set(int(x) for x in d["js"])
    ext = os.path.join(ROOT, "output", "M6d-41_extension.npz")
    if os.path.exists(ext):
        have |= set(int(x) for x in np.load(ext)["js"])
    have = sorted(have)
    rows = [(4 * m, 3 * m, m) for m in range(1, 25) if (3 * m) in have and m in have]
    print("   表内 j: %d..%d（%d 点）" % (have[0], have[-1], len(have)))
    print("   可用 (k; j+, j-) : %s" % ", ".join("(%d;%d,%d)" % r for r in rows))
    ks = [r[0] for r in rows]
    print("   覆盖 k = %d..%d，占一个慢周期 (%.2f) 的 %.0f%%"
          % (ks[0], ks[-1], sk, 100.0 * (ks[-1] - ks[0]) / sk))
    print("   峰应在 k = %s（间隔 %.3f）"
          % (", ".join("%.2f" % (n * fk) for n in (1, 2, 3, 4)), fk))
    devs = []
    for n in (1, 2, 3, 4):
        dmin = min(abs(kk - n * fk) for kk in ks)
        devs.append(dmin)
        print("     第 %d 峰 (k=%.2f)：最近采样点偏 %.2f  (%.0f%% 周期)"
              % (n, n * fk, dmin, 100 * dmin / fk))
    print("   最大偏差 %.2f（%.0f%% 周期）——峰高被采样相位支配，测不到 gamma。"
          % (max(devs), 100 * max(devs) / fk))

    print("=" * 80)
    print("§4 现有单扇区表的峰（j=1..20，Y=|A|j^6）")
    js = np.array(sorted(have), dtype=float)
    A = np.abs(d["re"] + 1j * d["im"]) if False else None
    Alex = {}
    d0 = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
    for j, r, i in zip(d0["js"], d0["re"], d0["im"]):
        Alex[int(j)] = abs(complex(float(r), float(i)))
    if os.path.exists(ext):
        de = np.load(ext)
        for j, r, i in zip(de["js"], de["re"], de["im"]):
            Alex[int(j)] = abs(complex(float(r), float(i)))
    jj = np.array(sorted(Alex), dtype=float)
    Y = np.array([Alex[int(j)] * j ** 6 for j in jj])
    pk = [(jj[i], Y[i]) for i in range(1, len(Y) - 1)
          if Y[i] > Y[i - 1] and Y[i] > Y[i + 1]]
    mn = [(jj[i], Y[i]) for i in range(1, len(Y) - 1)
          if Y[i] < Y[i - 1] and Y[i] < Y[i + 1]]
    print("   峰: %s" % ", ".join("j=%.0f Y=%.4e" % p for p in pk))
    print("   谷: %s" % ", ".join("j=%.0f Y=%.4e" % p for p in mn))
    if len(pk) > 1:
        print("   峰高（归一化到最高）: %s"
              % ", ".join("%.3f" % (p[1] / max(q[1] for q in pk)) for p in pk))
        print("   单扇区理论应全等；实测偏差 %s = 1/j 前因子系统项，不是 gamma 信号"
              % ", ".join("%+.1f%%" % (100 * (p[1] / max(q[1] for q in pk) - 1)) for p in pk))


if __name__ == "__main__":
    main()

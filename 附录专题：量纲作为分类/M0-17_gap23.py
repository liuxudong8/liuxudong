# -*- coding: utf-8 -*-
"""M0-17 审查 $A/4$ 与 $s=\\pi$ 的那 23%：它到底是误差还是净输出

三件事：
  [1] 精确分解：ln48 - pi = ln2 + (ln24 - pi)
  [2] 不可修定理：任何整数 N，ln N != pi（Gelfond：e^pi 超越），故 s=pi 可证达不到
  [3] 候选基准率：整数分辨率、候选个数——那个 1.16% 值不值钱
"""
import os, sys, math

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output", "M0-17_gap23.txt")
_buf = []


def P(s=""):
    _buf.append(s)
    print(s)


PI = math.pi
V = 1.0149416064096536


def ell(N):
    return math.sqrt(math.log(N) / PI)


def main():
    P("=" * 78)
    P("M0-17  A/4 与 s=pi 之间那 23% 的审查")
    P("=" * 78)
    P("")

    # [1] 三个候选计数
    P("[1] 三个候选的计数与读数（s = ln N 每层，桥 s = pi*(l/l_P)^2）")
    P("    %-28s %-10s %-12s %-10s %-10s" % ("计数 N", "s=lnN", "l/l_P", "面积差", "长度差"))
    cands = [(2, "同构类（每层）"), (24, "每类 24 个标号"), (48, "标号 48^n（实测可乘）")]
    for N, tag in cands:
        s = math.log(N)
        e = ell(N)
        P("    %-28s %-10.6f %-12.6f %-10s %-10s"
          % ("N=%d  %s" % (N, tag), s, e,
             "%+.2f%%" % ((s / PI - 1) * 100), "%+.2f%%" % ((e - 1) * 100)))
    P("")
    P("    靶：s=pi=%.6f  =>  l/l_P = 1" % PI)
    P("")

    # [2] 精确分解
    P("[2] 精确分解：ln48 - pi = ln2 + (ln24 - pi)")
    a = math.log(48) - PI
    b = math.log(2)
    c = math.log(24) - PI
    P("    ln48 - pi      = %+.8f   (相对 pi：%+.4f%%)" % (a, (a / PI) * 100))
    P("    ln2            = %+.8f   (相对 pi：%+.4f%%)" % (b, (b / PI) * 100))
    P("    ln24 - pi      = %+.8f   (相对 pi：%+.4f%%)" % (c, (c / PI) * 100))
    P("    两项之和 = %+.8f ，与左端差 %.1e" % (b + c, abs((b + c) - a)))
    P("    读法：23.22% = 22.06%（把两类都算进去的那个因子 2） + 1.16%（ln24 本来就比 pi 大）")
    P("")

    # [3] 不可修定理
    P("[3] 不可修：整数计数下 s=pi 可证达不到")
    P("    若 ln N = pi，则 e^pi = N 是代数数；但 e^pi = (-1)^(-i) 由 Gelfond-Schneider 是超越数。")
    P("    故对任何整数 N，ln N != pi。")
    P("    推论：'无层级 <=> s=pi' 这条靶在任何整数计数方案里都只能近似，不能精确。")
    P("    e^pi = %.6f —— 想精确对上，每层要有 %.4f 个态，不是整数。" % (math.exp(PI), math.exp(PI)))
    P("")

    # [4] 基准率
    P("[4] 那个 1.16% 值多少钱：整数分辨率与候选个数")
    bestN, bestd = None, 9
    for N in range(2, 200):
        d = abs(math.log(N) - PI)
        if d < bestd:
            bestN, bestd = N, d
    P("    N=2..199 里最接近 pi 的整数：N=%d，ln N = %.6f，偏 %+.4f%%（长度偏 %+.4f%%）"
      % (bestN, math.log(bestN), (math.log(bestN) / PI - 1) * 100, (ell(bestN) - 1) * 100))
    for tol in (0.0116, 0.05):
        hit = [N for N in range(2, 200) if abs(math.log(N) / PI - 1) < tol]
        P("    N=2..199 中 |lnN/pi-1| < %.2f%% 的整数：%s（共 %d 个 / 198）"
          % (tol * 100, hit, len(hit)))
    P("    即：1.16%% 这个窗口宽约 %.2f 个整数单位，只容得下 1 个整数（就是 23）；24 正好压在窗外 0.0006 处。"
      % (math.exp(PI) * 0.0116 * 2))
    P("    => 这个 1.16% 不能当证据：唯一的整数解是 23，我们手里没有 23；24 差 0.0006 就进窗，纯属 e^pi≈23.14 的位置。")
    P("")

    # [5] 结论
    P("[5] 结论")
    P("    (a) 23%% 就是 ln48/pi - 1 = %.6f，是这条路的净输出，不是待修的误差。" % (a / PI))
    P("    (b) 它 95% 的重量（22.06/23.22）来自'每层把两类拓扑都算进去'的那个因子 2。")
    P("    (c) 剩下 1.16% 是 pi 与 ln24 的巧合，可证不精确，且基准率上不值钱。")
    P("    (d) 所以要动这个数，唯一的杠杆是'那个 2 该不该算'——离散判据是熵的可加性：")
    P("        实测 W_n = 48^n 可乘、每类 24*48^(n-1)、类数 2,2,6,6,15 不可乘。")
    P("        可加性只认 48。=> 23% 定死。")
    P("    (e) 于是框架真正给的是纯数 ln48/pi = %.6f，即 l/l_P = %.6f。" % (math.log(48) / PI, ell(48)))
    P("        也就是说：A/4 成立，但带 23% 的面积盈余（11% 的长度），不是恰好 1。")
    P("")
    P("[6] 关联量（备查）")
    P("    v_tet = %.13f ；ln48 = %.9f ；ln24 = %.9f ；pi = %.9f" % (V, math.log(48), math.log(24), PI))
    P("    若每层面积取 2 面而非 4 面：l/l_P = %.6f（把 23%% 换成 -21.5%%）" % math.sqrt(math.log(48) / (2 * PI)))
    P("")

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(_buf) + "\n")
    P("[写出] " + OUT)


if __name__ == "__main__":
    main()

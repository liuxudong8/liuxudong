# -*- coding: utf-8 -*-
"""
entropy_definition_looseness.py -- "由定义就是 S" 这句话有多松

命题（用户）：S = ln(整数)，所以只要知道有"离散的数"，由定义就是 S。

本脚本检验这句话：把三个必要条件逐条测一遍
  (1) 分块：有没有一个宏观量把态分成块，W 是块内态数
  (2) 可乘：W(A1+A2) = W(A1) W(A2)  <=> S 可加
  (3) 指数：W ~ exp(A/4)，即 S 正比于面积（否则没有热力学极限）

用法：
    & "C:\Program Files\Python310\python.exe" -u entropy_definition_looseness.py
"""
from mpmath import mp, mpf, log, exp, pi

mp.dps = 25


def main():
    print("=" * 74)
    print("检验 0：'任何整数都给一个 S' —— 这句话形式上无懈可击")
    print("=" * 74)
    print("  %-34s %s" % ("W 的来源", "S = ln W"))
    print("  " + "-" * 58)
    rows = [
        ("48 个复形分 2 类", mpf(2)),
        ("一个房间里有 3 把椅子", mpf(3)),
        ("我今天的袜子有 7 只", mpf(7)),
        ("骰子的面数", mpf(6)),
        ("de Sitter 视界的态数", exp(pi / (mpf("2.8735e-122")))),
    ]
    for name, w in rows:
        print("  %-34s %.6g" % (name, log(w)))
    print()
    print("  => 五个都写成 S = ln(整数)。前四个显然不是熵。")
    print("     所以'由定义就是 S'这句话不能单独成立：它没有排除任何东西。")
    print()

    print("=" * 74)
    print("检验 1：可乘性（熵可加）")
    print("=" * 74)
    A1 = mpf(4)      # 两个子系统的面积（单位任意）
    A2 = mpf(6)
    print("  取两个子系统 A1 = %s, A2 = %s" % (A1, A2))
    print()
    # 我们的 W = 2（常数，与 A 无关）
    W = mpf(2)
    lhs = log(W)
    rhs = log(W) + log(W)
    print("  [我们的 W = 2 常数]")
    print("    S(A1+A2) = ln2            = %.6f" % lhs)
    print("    S(A1)+S(A2) = 2 ln2       = %.6f" % rhs)
    print("    差 = %.6f  => 不可加，差正好是一个量子 ln2" % (rhs - lhs))
    print()
    # 指数型 W = exp(A/4)
    def S_exp(A):
        return A / 4
    print("  [W = exp(A/4)]")
    print("    S(A1+A2) = %.6f" % S_exp(A1 + A2))
    print("    S(A1)+S(A2) = %.6f" % (S_exp(A1) + S_exp(A2)))
    print("    差 = 0  => 严格可加")
    print()
    print("  => '离散的数'不够；必须是'对宏观量可乘'的那种离散。")
    print()

    print("=" * 74)
    print("检验 2：指数增长（热力学极限）")
    print("=" * 74)
    print("  要求 S ∝ A：W(A) = exp(A/4)，故 W 必须随 A 指数长。")
    for A in [mpf(10), mpf(100), mpf(1000)]:
        print("    A=%-6s  W=exp(A/4)=%.4e   S=%.4f" % (A, exp(A / 4), A / 4))
    print()
    print("  我们的 W = 2 对所有 A 都是 2：")
    for A in [mpf(10), mpf(100), mpf(1000)]:
        print("    A=%-6s  W=2 (不变)          S=%.4f" % (A, log(2)))
    print("  => 没有指数增长就没有热力学极限：1/T = dS/dE 恒为零。")
    print("     一个'温度为零'的熵不是热力学熵。")
    print()

    print("=" * 74)
    print("结论")
    print("=" * 74)
    print("  S = ln(整数) 是必要形式，不是充分条件。要成为熵还须：")
    print("    (1) 分块：存在宏观量 A，W = W(A) 是块内态数")
    print("    (2) 可乘：W(A1+A2) = W(A1)W(A2)")
    print("    (3) 指数：W ~ exp(A/4)")
    print()
    print("  LQG：W = dim(intertwiner)，随 A 指数长，可乘 -> 是熵")
    print("  SV ：W = d(n,c)，Cardy 给 exp(2 pi sqrt(nc/6)) -> 是熵")
    print("  我们：W = 2，与 A 无关 -> 是分类数，不是熵")
    print()
    print("  要我们的 W 变成熵，最短的一步不是换记账，是给 48 个复形找一个")
    print("  能变的宏观量 A，并证明每加一格 W 乘 k。这就是'整数能不能长大'的严格版。")


if __name__ == "__main__":
    main()

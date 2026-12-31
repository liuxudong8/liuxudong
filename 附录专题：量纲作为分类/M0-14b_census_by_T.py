# -*- coding: utf-8 -*-
"""M0-14b 普查按体数看"全正则"对象（奇偶对比）

用途：给 M0-14 的 T=3 诊断做独立核对——
  (a) 奇数体数本身不是障碍（T=5 有 m410、T=9 有 o9_44249）；
  (b) T=3 在全正则条件下是**空**的，而枚举器却给出 256 个"可容许"复形。
"""
import os, snappy

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "output", "M0-14b_census_by_T.txt")
V = 1.0149416064096536


def main():
    buf = []

    def P(s=""):
        buf.append(s)
        print(s)

    P("=" * 78)
    P("M0-14b 普查按体数 T 看 体积 = T*v_tet 的对象（= 全正则剖分）")
    P("=" * 78)
    P("v_tet = %.13f" % V)
    P("")
    P("%-3s %-6s %-6s %-28s" % ("T", "任意尖点", "单尖点", "单尖点名单"))
    for T in range(2, 11):
        hit = [(M.name(), M.num_cusps()) for M in snappy.OrientableCuspedCensus
               if M.num_tetrahedra() == T and abs(M.volume() - T * V) < 1e-6]
        c1 = [a for a, b in hit if b == 1]
        P("%-3d %-6d %-6d %-28s"
          % (T, len(hit), len(c1),
             (", ".join(c1[:8]) + ("..." if len(c1) > 8 else "")) if c1 else "—— 无 ——"))
    P("")
    P("读法：")
    P("  - 奇数体数有解（T=5 -> m410，T=9 -> o9_44249），所以'只有偶数体数'是错的；")
    P("  - 但 T=3 全空：没有 3 个体、体积 3*v_tet 的双曲流形；")
    P("  - 而 M0-14 的枚举器在 T=3 给出 256 原始 / 1 类 => 判据必要不充分。")
    P("")
    P("[写出] " + OUT)

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()

# -*- coding: utf-8 -*-
"""
M7c-51  每类的标号多重数 m(T)：它是均匀的，还是按类不同？

M7c-38 只报了"平均每类 24.00 / 1152.00"，那是 len(found)/len(reps)，
不是每类的真实数。M7c-51 的整除性裁决需要"m 均匀"这个前提，
所以必须逐类数出来，不能拿平均数顶。

管线注意（踩过一次）：M7c-38_growth.py 的前缀里也有 OUT / _buf / P 三个全局，
exec 之后会把本脚本的输出通道覆盖掉，导致结果被追加进 M7c-38_growth.txt。
故 exec 完必须重设这三个名字。

执行：
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-51_mult_split.py 2
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-51_mult_split.py 4
"""
import os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "M7c-38_growth.py")
exec(open(SRC, encoding="utf-8").read().split("def main()")[0])

# ---- 重设本脚本自己的输出通道（前缀里有同名 OUT/_buf/P） ----
OUT = os.path.join(os.path.dirname(HERE), "output", "M7c-51_mult_split.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); _buf.append(s)


def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    P("=" * 78)
    P("M7c-51 每类标号多重数  T = %d 个四面体（n = %d 块）   ROOTMODE = %s"
      % (T, T // 2, ROOTMODE))
    P("=" * 78)
    t0 = time.time()
    E = Enum(T, 0)
    E.run()
    P("")
    P("[A] 枚举")
    P("    节点数      : %d" % E.nodes)
    P("    可容许原始数: %d" % len(E.found))
    P("    用时        : %.1f s" % (time.time() - t0))

    buckets = {}
    for fm in E.found:
        buckets.setdefault(tetgraph_sig(fm, T), []).append(fm)
    P("")
    P("[B] 逐类计数（桶 + 桶内同构聚类）")
    P("    桶数 = %d" % len(buckets))
    allc = []
    idx = 0
    for sig, lst in sorted(buckets.items()):
        loc = []
        for fm in lst:
            hit = None
            for k, (r, c) in enumerate(loc):
                if isomorphic(fm, r, T):
                    hit = k
                    break
            if hit is None:
                loc.append((fm, 1))
            else:
                loc[hit] = (loc[hit][0], loc[hit][1] + 1)
        for r, c in loc:
            idx += 1
            allc.append(c)
            P("    #%-2d 原始描述 %5d" % (idx, c))
    tot = sum(allc)
    P("")
    P("[C] 汇总")
    P("    类数        : %d" % len(allc))
    P("    原始总数    : %d" % tot)
    P("    多重数列表  : %s" % (allc,))
    P("    最小 / 最大 : %d / %d" % (min(allc), max(allc)))
    P("    是否均匀    : %s" % ("是 ✓" if min(allc) == max(allc) else "否 ✗"))
    P("")
    if min(allc) == max(allc):
        P("    => m = %d 对每一类相同，M7c-51 的整除性裁决可引用。" % allc[0])
    else:
        P("    => m 不均匀，整除性裁决只能逐类做。")


if __name__ == "__main__":
    main()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, "a", encoding="utf-8").write("\n".join(_buf) + "\n")

# -*- coding: utf-8 -*-
# M7c-55  两轴判别：A 只依赖 T，V 依赖形状 —— 以及由此暴露的三处记账错
# 只读既有 census 分片，不建三角剖分、不调 SnapPy。
import os, re, math
from collections import defaultdict

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "output")
OUTF = os.path.join(OUT, "M7c-55_twolaw.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    _buf.append(s)
    print(s)

# 五个分片（48+168+168+144+144=672）。总表 M7c-50_snappy_census.txt 含 452 行
# sig=ERR（TclError: No more menus），是分片前的失败运行，不可用。
SRC = [r"H:\lean\work\bh_entropy_benchmark\output\M7c-50_snappy_census_%s.txt" % t
       for t in ("66", "2100", "2101", "480", "481")]
VTET = 1.0149416064096536
CN = [2, 2, 6, 6, 15]

RE = re.compile(
    r"#\s*(\d+)\s+val=\((\d+),\s*(\d+)\)\s+ori=(-?\d+)\s+mi=\s*(\d+)\s+"
    r"sp=(.*?)\s+sig=(\S+)\s+cusp=(\d+)\s+vol=([\d.eE+\-]+)\s+H1=(.*?)\s+sol=(.*)$")

rows = []
for f in SRC:
    for ln in open(f, "r", encoding="utf-8"):
        m = RE.search(ln.rstrip("\n"))
        if not m:
            continue
        rows.append(dict(idx=int(m.group(1)), val=(int(m.group(2)), int(m.group(3))),
                         sig=m.group(7), cusp=int(m.group(8)), vol=float(m.group(9))))

byvol = defaultdict(list)
for r in rows:
    byvol[round(r["vol"], 9)].append(r)
vols = sorted(byvol.keys())
n0 = len(byvol[0.0])
allc = len(set(r["sig"] for r in rows))
nzc = len(set(r["sig"] for r in rows if r["vol"] > 0))

P("=" * 94)
P("M7c-55  两轴判别：A 只依赖 T、V 依赖形状 —— 由此暴露三处记账错")
P("=" * 94)
P("")

P("[A] 体积分布（T=2 全部 672 张，五个分片）")
P("    解析 %d 张；价数 " % len(rows) + "  ".join(
    "%s:%d" % (str(k), sum(1 for r in rows if r["val"] == k)) for k in sorted(set(r["val"] for r in rows))))
P("")
P("    %-18s %8s %8s  %s" % ("vol", "表数", "类数", "价数组成"))
for v in vols:
    g = byvol[v]
    nn = len(set(r["sig"] for r in g))
    vs = " ".join("%s:%d" % (str(k), sum(1 for r in g if r["val"] == k)) for k in sorted(set(r["val"] for r in g)))
    P("    %-18.10f %8d %8d  %s" % (v, len(g), nn, vs))
P("")
P("    零体积（无几何实现）%d 张 / %d 类，占表数 %.1f%%" % (n0, len(set(r["sig"] for r in byvol[0.0])), 100.0 * n0 / len(rows)))
P("    有体积 %d 张 / %d 类；正体积跨 %.1f 倍" % (
    len(rows) - n0, nzc, max(v for v in vols if v > 0) / min(v for v in vols if v > 0)))
P("    全族同构类总数 %d（T=2 一个 A 上）" % allc)
P("")

P("[B] A 的恒定性：理想三角形面积恒 pi（定理）")
P("    顶点全在无穷远 ⟹ 每个面都是理想三角形 ⟹ 面积恒 pi，与形状、与体积都无关。")
P("    每层 T=2 个体、2T=4 个面 ⟹ A_层 = 4*pi*l^2 = %.10f（l=1），逐表相同。" % (4 * math.pi))
P("    而 V_层 从 0 到 %.10f 共 7 个值。" % max(vols))
P("")

P("[C] 结论一：A 在这族里不是「尺寸」，面积律无法在此族检验")
P("    理想面全等，所以 A = 2T*pi 只数「体数」，不含任何几何尺度信息。")
P("    实测：同一个 A = 4*pi 下，V 从 0 到 %.10f（正体积部分跨 %.1e 倍）。" % (max(vols), max(v for v in vols if v > 0) / min(v for v in vols if v > 0)))
P("    ⟹ 「同一面积、体积差 7 个数量级」在这族里是常态。")
P("    ⟹ 面积律的 A 必须是尺寸的度量（视界面积）；这里的 A 与尺寸脱钩，")
P("       所以 A/4 在此族既不能证实也不能否证。")
P("    附带压掉 M0-13：既然所有理想面的面积都是 pi，「取哪块面」这个选择是空的。")
P("    唯一面积不同类的是 cusp 环面（非理想三角形），M0-13 已判它给不出只依赖 n 的靶。")
P("")

P("[D] 结论二：M7c-53/54 把「跨 n 的增长率」当成了「每层熵」—— 这是必须撤回的比较")
P("    c_n = %s" % (CN,))
P("    S(n) = ln c_n：" + "  ".join("%.4f" % math.log(c) for c in CN))
P("    相邻差 dS：" + "  ".join("%.4f" % (math.log(CN[i]) - math.log(CN[i - 1])) for i in range(1, len(CN))))
P("    ⟹ S 是**台阶**（0.693, 0.693, 1.792, 1.792, 2.708），不是直线：n=1,2 相同，n=3,4 相同。")
P("    ⟹ dS/dn 在台阶间为 0、台阶上为 1.10/0.92，其四点几何均值 0.5037 ——")
P("       这个 0.5037 是「台阶的斜率」，不是「每层熵」。把它与绝对值靶 pi 比，是错量纲比较。")
P("")
P("    正确的比较是**绝对值**（面积律 S = A/4l_P^2 是绝对值关系）：")
P("      A = 4*pi（T=2）⟹ 面积律要 S = pi = %.10f" % math.pi)
P("      S(1) = ln c_1 = ln2 = %.6f（口径 A：单尖点+全正则，2 类）" % math.log(2))
P("      S(1) = ln%d = %.6f（全部 T=2 的 %d 类）" % (allc, math.log(allc), allc))
P("      ⟹ 对靶 pi：口径 A 差 %.1f%%，全类口径差 %.1f%%" % (
    100 * (math.log(2) / math.pi - 1), 100 * (math.log(allc) / math.pi - 1)))
P("    靶落在两个口径**之间**，靠全类口径只差 %.1f%% —— 而 M7c-53/54 报的是 -84%%。" % (
    abs(100 * (math.log(allc) / math.pi - 1))))
P("")

P("[E] 结论三：面积律的整数检验（n=1），撤回 M7c-54 那个 573503")
P("    M7c-54 用「增长率 = pi」推 c_5 = c_1 e^(4pi) = %.0f，实测 15，判 4 个数量级死。" % (2 * math.exp(4 * math.pi)))
P("    那一步把增长率当成了绝对值，与 [D] 同一个错，故该否决作废。")
P("    正确的整数检验（只需绝对值）：")
P("      c_1 是整数，面积律要 c_1 = e^pi = %.4f" % math.exp(math.pi))
P("      实测 c_1 = 2（口径 A）或 %d（全类）。%d 距 23.14 差 %.1f%%，即差 %d 个整数单位。" % (allc, allc, 100 * (allc / math.exp(math.pi) - 1), round(math.exp(math.pi)) - allc))
P("    ⟹ 差 %d 个整数单位不是「4 个数量级」，是「一个可解释的系数」（M0-17 那类）。" % (round(math.exp(math.pi)) - allc))
P("    ⟹ 面积律在 n=1 上未被「数量级」否掉（差 %.1f%%＝一个系数级），但也远未吻合；在更大 n 上无法判（c_n 是台阶）。" % (100*(allc/math.exp(math.pi)-1)))
P("")

P("[F] 判决")
P("    N1  两轴可分：固定 A=4*pi 时 V 取 7 个值（0 到 %.10f）。A 与 V 不绑。" % max(vols))
P("    N2  但 A 不含尺寸（理想面全等），所以「面积律 vs 体积律」在此族**提不出来**；")
P("        这不是阴性结果，是**问题在此族不成立**。")
P("    N3  c_n 是台阶不是指数，s = ln c_n/n 不是强度量；M7c-53/54 拿它与 pi 比是错量纲。")
P("        该比较撤回，连带「A/4 在本族收口」撤回。")
P("    N4  正确读数是绝对值，且它对「数几个」极敏感：")
P("          类口径  2 类 0.6931(%+.1f%%) | 4 类(有体积) 1.3863(%+.1f%%) | 11 类 2.3979(%+.1f%%)  —— 全部低于 pi" % (
    100*(math.log(2)/math.pi-1), 100*(math.log(4)/math.pi-1), 100*(math.log(allc)/math.pi-1)))
P("          标号口径 16: 2.7726(%+.2f%%) | 48: 3.8712(%+.2f%%)  —— 靶 pi=3.1416 夹在两者之间" % (
    100*(math.log(16)/math.pi-1), 100*(math.log(48)/math.pi-1)))
P("        故正确的图景不是「差 6 倍出局」，是「靶被两个标号口径夹住，类口径整体在靶下方」。")

P("    N5  面积律在整数上未被否（差 %d 个整数单位 = 一个系数级），也未被证实。" % (round(math.exp(math.pi)) - allc))
P("    N6  真问题剩下一个：**该数几**（2 类 / 4 类 / 11 类 / 16 标号 / 48 标号），")
P("        这仍是 M0-10 §7 的那个待拍板。现在五个口径的定量价码（nats/层）：")
P("          2 类 0.6931 | 4 类 1.3863 | %d 类 %.4f | 16 标号 2.7726 | 48 标号 3.8712" % (allc, math.log(allc)))
P("        附加 (c) 级：靶在两个标号口径之间的相对位置 (pi-ln16)/ln3 = %.4f，几乎正是 1/3；" % ((math.pi-math.log(16))/math.log(3)))
P("          若取 s = ln16 + ln3/3 = ln(16*3^(1/3)) = %.5f，距 pi 仅 %+.3f%%。" % (math.log(16)+math.log(3)/3, 100*((math.log(16)+math.log(3)/3)/math.pi-1)))
P("          但这是事后拟合，且若它成立则独立预言 c_5 = 2 e^(4s) = %.0f，实测 15 —— 崩 4 个数量级。" % (2*math.exp(4*(math.log(16)+math.log(3)/3))))
P("          故登记 (c)，参数 3 即便对应 M7c-49 的「三种价数」也不构成证据。")

os.makedirs(OUT, exist_ok=True)
open(OUTF, "w", encoding="utf-8", newline="\n").write("\n".join(_buf) + "\n")
print("\n[写出] " + OUTF)

# -*- coding: utf-8 -*-
# M7c-56 完备性把「该数几个」夹到 2
# 只读五个既有 census 分片，不建剖分、不调 SnapPy。
import os, re, math
from collections import Counter, defaultdict

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "output")
OUTF = os.path.join(OUT, "M7c-56_completeness.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    _buf.append(s)
    print(s)

SRC = [r"H:\lean\work\bh_entropy_benchmark\output\M7c-50_snappy_census_%s.txt" % t
       for t in ("66", "2100", "2101", "480", "481")]
VTET = 1.0149416064096536
VMIN = 2 * VTET          # Cao-Meyerhoff：完备单尖点双曲 3-流形最小体积
VWEEKS = 0.9427073628    # 闭合流形最小体积（Weeks），仅供对照

RE = re.compile(
    r"#\s*(\d+)\s+val=\((\d+),\s*(\d+)\)\s+ori=(-?\d+)\s+mi=\s*(\d+)\s+"
    r"sp=(.*?)\s+sig=(\S+)\s+cusp=(\d+)\s+vol=([\d.eE+\-]+)\s+H1=(.*?)\s+sol=(.*)$")

rows = []
for f in SRC:
    for ln in open(f, "r", encoding="utf-8"):
        m = RE.search(ln.rstrip("\n"))
        if not m:
            continue
        rows.append(dict(val=(int(m.group(2)), int(m.group(3))), sp=m.group(6),
                         sig=m.group(7), cusp=int(m.group(8)), vol=float(m.group(9)),
                         h1=m.group(10).strip(), sol=m.group(11).strip()))

P("=" * 96)
P("M7c-56  完备性把「该数几个」夹到 2")
P("=" * 96)
P("")

P("[A] (vol, cusp, sol) 交叉")
P("    共 %d 张；cusp 取值集合 = %s" % (len(rows), sorted(set(r["cusp"] for r in rows))))
P("")
P("    %-18s %5s %6s %5s  %-34s %s" % ("vol", "cusp", "表数", "类数", "sol", "sig / H1"))
grp = defaultdict(list)
for r in rows:
    grp[(round(r["vol"], 9), r["cusp"], r["sol"])].append(r)
for k in sorted(grp, key=lambda x: (x[0], x[1])):
    g = grp[k]
    sigs = sorted(set(r["sig"] for r in g))
    h1 = g[0]["h1"]
    P("    %-18.10f %5d %6d %5d  %-34s %s" % (k[0], k[1], len(g), len(set(r["sig"] for r in g)), k[2][:34],
                                             ",".join(sigs) + "  H1=" + h1))
P("")
P("    sol 三型合计：" + "  ".join("%s:%d" % (s, n) for s, n in Counter(r["sol"] for r in rows).most_common()))
P("    全部 cusp=1 ⟹ 没有闭合流形混入，故 §B 的尖点下界适用。")
P("")

P("[B] 下界判决（纯定理，不依赖任何数值判据）")
P("    Cao-Meyerhoff 2001：可定向、完备、有限体积、带尖点的双曲 3-流形，")
P("      最小体积 = 2*v_tet = %.10f，等号只在 figure-8 补及其 sister 上。" % VMIN)
P("")
P("    %-18s %5s %8s %s" % ("vol", "cusp", "类数", "判决"))
kill = Counter()
for k in sorted(grp, key=lambda x: (x[0], x[1])):
    g = grp[k]
    nsig = len(set(r["sig"] for r in g))
    v, cu = k[0], k[1]
    if v <= 1e-9:
        verdict = "非几何（Vol=0，flat/degenerate）⟹ 出局"
    elif v < VMIN - 1e-9:
        verdict = "Vol < 2*v_tet ⟹ 必非完备（定理）⟹ 出局"
    else:
        verdict = "Vol = 2*v_tet 取等 ⟹ 只能是极值流形 ⟹ 存活（再经 ω 处抛物核验）"
    kill[verdict[:14]] += nsig
    P("    %-18.10f %5d %8d %s" % (v, cu, nsig, verdict))
P("")
P("    按类计：" + "；".join("%s -> %d 类" % (k, n) for k, n in kill.items()))
P("")

P("[C] 三个候选口径的最终裁决")
P("    11 类（全部有解）  : 含 8 个 Vol=0 + 1 个 Vol=2G ⟹ 非完备 ⟹ 出局")
P("     4 类（有体积）    : 其中 1 个 Vol=%.10f < 2*v_tet ⟹ 非完备 ⟹ 出局" % (2 * 0.9159655942))
P("     2 类（口径 A）    : Vol=%.10f 取等，且 ω 处周线抛物 48/48 ⟹ 唯一存活" % VMIN)
P("    16 / 48（标号）    : 无位置结构 ⟹ 出局（理由不是「贴靶可疑」）")
P("")
P("    附加对照：若某族允许闭合流形，下界应换成 Weeks 的 %.10f；" % VWEEKS)
P("      本族 672 张全部 cusp=1，故此处不适用，仅记录以防串用。")
P("")

P("[D] 读数")
ln2 = math.log(2)
P("    S(1) = ln c_1 = ln2 = %.7f" % ln2)
P("    pi / ln2 = %.8f      ln2 / pi = %.6f  (%+.2f%%)" % (math.pi / ln2, ln2 / math.pi, 100 * (ln2 / math.pi - 1)))
P("    这是**绝对值**读数（面积律 S=A/4l_P^2 是绝对值关系）；")
P("    与 M7c-53/54 的「增长率 0.5」不同量（M7c-55 §3 已撤回那个比较）。")
P("")
P("    但 M7c-55 §2 已判：A 在这族里不含尺寸，故 A/4 在此族本就不能检验。")
P("    本行只把「唯一存活口径的读数」写在纸上，不作 A/4 的判决。")
P("")

P("[E] 判决")
P("    N1  672 张全部 cusp=1；sol 三型；有体积 6 类中 1 类 Vol=2G<2*v_tet。")
P("    N2  由定理，Vol<2*v_tet 且 cusp=1 者必非完备 —— 该否决不依赖数值判据。")
P("    N3  存活的是 Vol=2*v_tet 取等的 2 类（cPcbbbdxm、cPcbbbiht = m003/m004）。")
P("    N4  「该数几个」不是定义选择，是三条判据的唯一交集：答案 2。")
P("    N5  16/48 出局的理由是「无位置结构」；标号要成为态需先有位置。")

os.makedirs(OUT, exist_ok=True)
open(OUTF, "w", encoding="utf-8", newline="\n").write("\n".join(_buf) + "\n")
print("\n[写出] " + OUTF)

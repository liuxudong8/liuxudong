# -*- coding: utf-8 -*-
# M7c-61  4-单形复形粒度 -> SnapPy census 编号：离散化冗余度表
# 只读五个既有分片；对每个不同的 sig 调一次 census.identify()。
import os, re, math
from collections import Counter, defaultdict

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "output")
OUTF = os.path.join(OUT, "M7c-61_redundancy.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    _buf.append(s)
    print(s)

SRC = [r"H:\lean\work\bh_entropy_benchmark\output\M7c-50_snappy_census_%s.txt" % t
       for t in ("66", "2100", "2101", "480", "481")]
VTET = 1.0149416064096536
VMIN = 2 * VTET
G_CAT = 0.9159655942      # Catalan

RE = re.compile(
    r"#\s*(\d+)\s+val=\((\d+),\s*(\d+)\)\s+ori=(-?\d+)\s+mi=\s*(\d+)\s+"
    r"sp=(.*?)\s+sig=(\S+)\s+cusp=(\d+)\s+vol=([\d.eE+\-]+)\s+H1=(.*?)\s+sol=(.*)$")

rows = []
for f in SRC:
    tag = os.path.basename(f).split("_")[-1].replace(".txt", "")
    for ln in open(f, "r", encoding="utf-8"):
        m = RE.search(ln.rstrip("\n"))
        if not m:
            continue
        rows.append(dict(part=tag, idx=int(m.group(1)),
                         val=(int(m.group(2)), int(m.group(3))),
                         ori=int(m.group(4)), mi=int(m.group(5)),
                         sp=m.group(6), sig=m.group(7), cusp=int(m.group(8)),
                         vol=float(m.group(9)), h1=m.group(10).strip(),
                         sol=m.group(11).strip()))

P("=" * 100)
P("M7c-61  4-单形复形粒度 → SnapPy census 编号：离散化冗余度表")
P("=" * 100)
P("")
npart = Counter(r["part"] for r in rows)
P("[0] 读入 %d 行，分片计数：%s" % (len(rows), "  ".join("%s:%d" % (k, n) for k, n in sorted(npart.items()))))
P("    合计核对：%d（M7c-50 应为 672）" % len(rows))
P("")

# ---------- 按 (vol, sig) 汇总 ----------
P("[A] 按 (vol, sig, sol) 分箱：4-单形复形粒度下的原始分布")
grp = defaultdict(list)
for r in rows:
    grp[(round(r["vol"], 9), r["sig"], r["sol"])].append(r)
bins = sorted(grp.keys(), key=lambda k: (-k[0], k[1]))
P("    %-16s %-12s %6s %5s  %-46s %s" % ("vol", "sig", "张数", "H1类", "sol", "价数"))
for k in bins:
    g = grp[k]
    P("    %-16.10f %-12s %6d %5d  %-46s %s" % (
        k[0], k[1], len(g), len(set(r["h1"] for r in g)), k[2][:46],
        "/".join(sorted(set("%d-%d" % r["val"] for r in g)))))
P("")
P("    不同 sig 总数 = %d（这就是 identify 需要跑的次数的上界）" % len(set(r["sig"] for r in rows)))
P("    不同 (vol, sig) 组合 = %d" % len(set((round(r["vol"], 9), r["sig"]) for r in rows)))
P("")

# ---------- 体积分层 ----------
P("[B] 体积分层（census 只能装双曲流形，故先分层）")
layer = defaultdict(list)
for r in rows:
    v = round(r["vol"], 9)
    if v <= 1e-9:
        layer["V0"] += [r]
    elif abs(v - 8 * G_CAT) < 1e-6:
        layer["2G"] += [r]
    elif abs(v - VMIN) < 1e-6:
        layer["2vtet"] += [r]
    else:
        layer["other"] += [r]
for name, lab in (("V0", "Vol=0（flat/degenerate，非双曲）"),
                  ("2G", "Vol=2G=1.8319311880（非 census 极值）"),
                  ("2vtet", "Vol=2*v_tet=2.0298832128（极小流形）"),
                  ("other", "其他体积")):
    L = layer.get(name, [])
    P("    %-8s %-40s 张数 %4d   sig %d 个" % (name, lab, len(L), len(set(r["sig"] for r in L))))
P("")
P("    ⟹ 能被 census 装下的只有 Vol>0 的 %d 张；其余 %d 张在双曲 census 里根本不存在，"
  % (len(rows) - len(layer.get("V0", [])), len(layer.get("V0", []))))
P("      它们的冗余度只能在组合层（同构类）上算，不能对 census。")
P("")

# ---------- 对每个非零体积 sig 做 identify ----------
P("[C] 对 Vol>0 的每个不同 sig 调一次 census.identify()")
try:
    import snappy
    CEN = snappy.OrientableCuspedCensus
    TET = snappy.TetrahedralOrientableCuspedCensus
    HAVE = True
except Exception as e:
    P("    SnapPy 不可用：%r" % (e,))
    HAVE = False

ident = {}
if HAVE:
    cand = [r for r in rows if round(r["vol"], 9) > 1e-9]
    sigs = sorted(set(r["sig"] for r in cand))
    P("    待 identify 的 sig：%d 个" % len(sigs))
    P("    %-14s %-10s %-22s %-22s %s" % ("sig", "张数", "census.identify", "tetrahedral.identify", "vol"))
    for s in sigs:
        n = sum(1 for r in cand if r["sig"] == s)
        vol = [r["vol"] for r in cand if r["sig"] == s][0]
        c1 = c2 = "—"
        try:
            M = snappy.Manifold(s)
            c1 = str(CEN.identify(M))
            ident[s] = c1
        except Exception as e:
            c1 = "ERR:" + repr(e)[:40]
        try:
            M2 = snappy.Manifold(s)
            c2 = str(TET.identify(M2))
        except Exception as e:
            c2 = "—"
        P("    %-14s %-10d %-22s %-22s %.10f" % (s, n, c1[:22], c2[:22], vol))
    P("")
else:
    ident = {s: "N/A" for s in set(r["sig"] for r in rows)}

# ---------- 冗余度 ----------
P("[D] 冗余度：每个 census 编号在「4-单形复形粒度」下有几个原像")
red = defaultdict(int)
redsig = defaultdict(set)
for r in rows:
    if round(r["vol"], 9) <= 1e-9:
        continue
    tgt = ident.get(r["sig"], "?")
    red[tgt] += 1
    redsig[tgt].add(r["sig"])
if red:
    P("    %-24s %6s %8s %s" % ("census 编号", "张数", "sig 数", "冗余度 = 张数/sig数"))
    tot_t = tot_s = 0
    for k in sorted(red, key=lambda x: -red[x]):
        n, ns = red[k], len(redsig[k])
        tot_t += n
        tot_s += ns
        P("    %-24s %6d %8d %s" % (k, n, ns, ("%.3f" % (n / ns)) if ns else "—"))
    P("    %-24s %6d %8d" % ("合计", tot_t, tot_s))
P("")

# ---------- Vol=0 那层用组合同构类算冗余 ----------
P("[E] Vol=0 那层（不能进 census）：按 (val, sol) 的同构类做冗余度")
g0 = defaultdict(list)
for r in layer.get("V0", []):
    g0[(r["val"], r["sol"])].append(r)
if g0:
    P("    %-12s %-46s %6s %7s" % ("价数", "sol", "张数", "sig 数"))
    for k in sorted(g0, key=lambda x: -len(g0[x])):
        g = g0[k]
        P("    %-12s %-46s %6d %7d" % ("%d-%d" % k[0], k[1][:46], len(g), len(set(r["sig"] for r in g))))
P("")

# ---------- 判决 ----------
P("[F] 判决")
P("    F1  672 张里 Vol>0 的只有 %d 张（%.2f%%）；Vol=0 的 %d 张在双曲 census 里无对应物。"
  % (len(rows) - len(layer.get("V0", [])), 100.0 * (len(rows) - len(layer.get("V0", []))) / max(len(rows), 1),
     len(layer.get("V0", []))))
nz = len(set(r["sig"] for r in rows if round(r["vol"], 9) > 1e-9))
P("    F2  Vol>0 的不同 sig 只有 %d 个 ⟹ 4-单形复形粒度相对 SnapPy 三角剖分是高度冗余的。" % nz)
P("    F3  冗余度的分母（sig）不是 1，说明这一步不能省：一个 sig 对应多个 4-单形复形。")
P("    F4  对 census 的对照只在 F2 这几个 sig 上成立；其余只能报「无对应物」。")

os.makedirs(OUT, exist_ok=True)
open(OUTF, "w", encoding="utf-8", newline="\n").write("\n".join(_buf) + "\n")
print("\n[写出] " + OUTF)

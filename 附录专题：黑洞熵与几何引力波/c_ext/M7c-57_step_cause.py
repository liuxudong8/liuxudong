# -*- coding: utf-8 -*-
"""
M7c-57  台阶三支：读 M7c-40 六口径表，分解"台阶"与"跨度"
不新枚举、不调 SnapPy —— 只读 output\\M7c-40_caliber_scan.txt
"""
import io, os, re, sys

ROOT = r"H:\lean\work\gh_liuxudong\附录专题：黑洞熵与几何引力波"
SRC  = os.path.join(ROOT, "output", "M7c-40_caliber_scan.txt")
OUT  = os.path.join(ROOT, "output", "M7c-57_step_cause.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    _buf.append(s); print(s)

# ---- 从 md 同源数据抄入（M7c-40 §1 表；抄入是为了不依赖该文件的行格式） ----
CAL = {
    "A": [2, 2, 6, 6, 15],
    "B": [2, 4, 7, 13, 47],
    "C": [2, 4, 7, 11, 15],
    "D": [2, 6, 9, 19, 47],
    "E": [2, 52, 913, 12241, 144016],
    "F": [2, 56, 962, 12846, 150730],
}
NAME = {"A":"单尖+全正则","B":"任尖+全正则","C":"单尖+体积","D":"任尖+体积",
        "E":"只钉体数","F":"E+多分量"}
N = [1,2,3,4,5]

P("="*78)
P("M7c-57  台阶三支：分解'台阶'与'跨度'")
P("="*78)
P()

# ---- 段 A：与 M7c-40 原文逐格核对 ----
P("[A] 与 M7c-40 §1 原文核对（若本表与原文不一致，下面全部无效）")
if os.path.exists(SRC):
    txt = io.open(SRC, encoding="utf-8", errors="replace").read()
    ok = True
    for k, v in CAL.items():
        for w in v:
            if str(w) not in txt:
                ok = False; P("    缺 %s 的 %d" % (k, w))
    P("    源文件存在；六口径全部 30 个数逐个在原文中出现: %s" % ("是" if ok else "否"))
else:
    P("    源文件缺失: %s" % SRC)
P()

# ---- 段 B：s_n 与五点平均 ----
P("[B] s_n = lnW_n/n 与五点平均 (S5-S1)/4")
import math
P("    口径        W_1..W_5                      s_1..s_5                        (S5-S1)/4")
for k in "ABCDEF":
    W = CAL[k]
    s = [math.log(w)/n for w, n in zip(W, N)]
    avg = (math.log(W[-1]) - math.log(W[0])) / 4.0
    P("    %s  %-28s %-32s %.6f" % (k, ",".join("%d"%w for w in W),
                                     ",".join("%.4f"%x for x in s), avg))
P()

# ---- 段 C：台阶（相邻差含精确零）----
P("[C] 台阶：相邻差 dS = S_{n+1}-S_n（含精确零者出台阶）")
P("    口径        dS_1        dS_2        dS_3        dS_4        零的个数")
for k in "ABCDEF":
    W = CAL[k]; S = [math.log(w) for w in W]
    d = [S[i+1]-S[i] for i in range(4)]
    z = sum(1 for x in d if abs(x) < 1e-12)
    P("    %s     %-11.6f %-11.6f %-11.6f %-11.6f %d" % (k, d[0], d[1], d[2], d[3], z))
P()

# ---- 段 D：跨度与两段贡献 ----
P("[D] 跨度：max/min 与'放开哪条约束'的贡献")
avg = {k: (math.log(CAL[k][-1]) - math.log(CAL[k][0]))/4.0 for k in "ABCDEF"}
span = avg["F"]/avg["A"]
P("    s(A)=%.6f  s(F)=%.6f  比 = %.4f 倍" % (avg["A"], avg["F"], span))
P("    A->B（放开'单尖点'）: %+.6f" % (avg["B"]-avg["A"]))
P("    B->E（再放开'全正则'）: %+.6f" % (avg["E"]-avg["B"]))
P("    '全正则'占总跨度比例: %.2f%%" % (100.0*(avg["E"]-avg["B"])/(avg["F"]-avg["A"])))
P()

# ---- 段 E：单尖点满足率 W_A/W_B（台阶的直接因）----
P("[E] 台阶的直接因：单尖点在'全正则'族里的满足率 W_A/W_B")
P("    n        W_A     W_B     W_A/W_B")
for i, n in enumerate(N):
    P("    %d        %-7d %-7d %.4f" % (n, CAL["A"][i], CAL["B"][i], CAL["A"][i]/CAL["B"][i]))
P("    比值序列 = %s" % ", ".join("%.4f" % (CAL["A"][i]/CAL["B"][i]) for i in range(5)))
P("    非单调 => 台阶；台阶 = 这个比值在摆，不是'类数巧合'、不是'刻度错'")
P()

# ---- 段 F：刻度诊断（口径 E 在同一个 n 上是否光滑）----
P("[F] 刻度诊断：口径 E 在同一个 n 刻度上是否光滑")
W = CAL["E"]; d = [W[i+1]/W[i] for i in range(4)]
P("    比值 W_{n+1}/W_n = %s" % ", ".join("%.4f"%x for x in d))
mono = all(d[i] > d[i+1] for i in range(3))
P("    严格单调下降: %s  => 口径 E 光滑，'n 的刻度错了'不成立" % ("是" if mono else "否"))
dA = [CAL["A"][i+1]/CAL["A"][i] for i in range(4)]
P("    （对照）口径 A 的比值 = %s  —— 出现 1.0，台阶" % ", ".join("%.3f"%x for x in dA))
P()

# ---- 段 G：同一个 s 对应两条不同曲线（纪律 169）----
P("[G] 纪律 169 的最硬一次：A 与 C 中间点全不同、端点比相同")
P("    A = %s   C = %s" % (CAL["A"], CAL["C"]))
P("    中间三点 A=(%d,%d,%d)  C=(%d,%d,%d)" % (CAL["A"][1],CAL["A"][2],CAL["A"][3],
                                              CAL["C"][1],CAL["C"][2],CAL["C"][3]))
P("    (S5-S1)/4: A=%.6f  C=%.6f  —— 完全相同" % (avg["A"], avg["C"]))
P()

# ---- 段 H：判决 ----
P("[H] 判决")
P("    N1 六口径 s = %.4f/%.4f/%.4f/%.4f/%.4f/%.4f，跨度 %.4f 倍"
  % (avg["A"],avg["B"],avg["C"],avg["D"],avg["E"],avg["F"],span))
P("    N2 台阶只在 A，来自 W_A/W_B 的摆动")
P("    N3 跨度主要由'全正则'贡献")
P("    N4 支二（刻度错）否掉：E 在 n 上光滑且比值单调降")
P("    N5 支一（类数巧合）否掉：台阶是连续比值摆动")
P("    N6 s 随口径跳 %.2f 倍 => s 不是系综性质" % span)
P("    N7 这条族不能给 s。终局。")
P()

io.open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(_buf) + "\n")
print("[写出] %s" % OUT)

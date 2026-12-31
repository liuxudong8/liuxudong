# -*- coding: utf-8 -*-
"""
M7c-58  表示论线：墙不在舞台，在 ln 与 pi 的超越性
只做三件本次要判的事，M6d-42/43 已判的不重做。
"""
import io, os, math
from fractions import Fraction as Fr

ROOT = r"H:\lean\work\gh_liuxudong\附录专题：黑洞熵与几何引力波"
OUT  = os.path.join(ROOT, "output", "M7c-58_spectrum_wall.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    _buf.append(s); print(s)

P("="*84)
P("M7c-58  表示论线：S=ln(2j+1) 与面积律的墙在哪")
P("="*84)
P()

PI = math.pi

def gam_cas(j):   # 面积 A ~ sqrt(j(j+1)) 的 Casimir 谱
    return math.log(2*j+1)/(2*PI*math.sqrt(j*(j+1)))
def gam_lin(j):   # 面积 A ~ j 的线性谱（M6d-42 的命题）
    return math.log(2*j+1)/(2*PI*j)

JS = [Fr(1,2),Fr(1),Fr(3,2),Fr(2),Fr(5,2),Fr(3),Fr(7,2),Fr(4),
      Fr(9,2),Fr(5),Fr(6),Fr(8),Fr(10)]

# ---- 段 A：两种谱下的 gamma_j ----
P("[A] 若 S=ln(2j+1) 且 A=8*pi*gamma*lP^2*f(j)，则必须 gamma=gamma_j 才能逐 j 满足面积律")
P("    j        2j+1    S=ln(2j+1)   sqrt(j(j+1))   gam_Casimir    gam_linear")
for j in JS:
    jf = float(j); s = math.log(2*jf+1)
    P("    %-6s   %-5d   %-11.6f  %-13.6f  %-12.6f   %-11.6f"
      % (str(j), 2*jf+1, s, math.sqrt(jf*(jf+1)), gam_cas(jf), gam_lin(jf)))
P()

# ---- 段 B：单调性（这是"常数 gamma 不可能"的全部依据）----
P("[B] 单调性：常数 gamma 至多命中一个 j 的充要条件是 gamma_j 严格单调")
for nm, f in (("Casimir", gam_cas), ("linear", gam_lin)):
    v = [f(float(j)) for j in JS]
    d = [v[i+1]-v[i] for i in range(len(v)-1)]
    mono = all(x < 0 for x in d)
    P("    %-8s 严格单调减: %-3s   跨度 gamma(1/2)/gamma(10) = %.4f   最大相邻差 %.6f"
      % (nm, "是" if mono else "否", v[0]/v[-1], max(d)))
P("    两者都单调减 => 没有任何常数 gamma 能在第二个 j 上继续成立")
P()

# ---- 段 C：两点定 gamma，第三点必破 ----
P("[C] 两点定 gamma，其余 j 的偏差（用 (j=1/2, j=1) 定 gamma）")
g_c = gam_cas(0.5)   # 由 j=1/2 与 j=1 的 ln 比？——下面直接用 j=1/2 定
g2  = math.log(3)/(2*PI*math.sqrt(2))   # 由 j=1 定
P("    gamma 由 j=1/2 定 (Casimir): %.9f   [= ln2/(pi*sqrt3)]" % g_c)
P("    gamma 由 j=1/2 定 (linear) : %.9f   [= ln2/pi]" % gam_lin(0.5))
P("    gamma 由 j=1   定 (Casimir): %.9f" % g2)
P()
P("    j        S=ln(2j+1)   S_pred(gam 由 1/2 定)   相对偏差")
for j in JS:
    jf = float(j); s = math.log(2*jf+1)
    pred = 2*PI*g_c*math.sqrt(jf*(jf+1))
    P("    %-6s   %-11.6f  %-22.6f  %+.4f%%" % (str(j), s, pred, 100*(pred-s)/s))
P("    偏差恒正且单调增、无界 => 不是数值误差，是 ln 增长慢于 sqrt")
P()

# ---- 段 D：定理——ln N = pi q 无解 ----
P("[D] 定理级判据：S=ln N (N 整数>=2) 与靶 = pi*q (q 有理 != 0) 永不相等")
P("    理由：e^(q*pi) 对有理 q != 0 是超越数（Gelfond-Schneider：e^pi=(-1)^(-i)），")
P("          故 e^(q*pi) 不是整数，故 ln N = pi*q 无整数解。")
P()
P("    数值核（看距离最近整数有多远，不是证明，只作核对）：")
for q in (Fr(1),Fr(2),Fr(3),Fr(4),Fr(1,2),Fr(1,4)):
    val = math.exp(float(q)*PI)
    P("      q=%-4s  e^(q*pi)=%18.6f   最近整数 %d   距离 %.4f"
      % (str(q), val, round(val), abs(val-round(val))))
P()

# ---- 段 E：两条线的偏差是同一个纯数 ----
P("[E] 两条线的偏差：同一个纯数 ln16/pi")
d3d = math.log(16)/PI            # M7c-53: S=ln16 对靶 pi
m6d = (math.log(2)/PI)/0.25      # M6d-43: gamma0^lin=ln2/pi 对 1/4
P("    M7c-53  ln16/pi          = %.9f   => 偏差 %+.4f%%" % (d3d, 100*(d3d-1)))
P("    M6d-43  (ln2/pi)/(1/4)   = %.9f   => 偏差 %+.4f%%" % (m6d, 100*(m6d-1)))
P("    两者差 %.2e  ——  4*ln2 = ln16，同一个代数组合" % abs(d3d-m6d))
P()

# ---- 段 F：M6d-43 的两个口径与 M7c-56 的判别式移植 ----
P("[F] 口径差是否可判：M6d-43 粗计数 0.220636 vs 有序计数 0.3624，靶 0.25 在区间内")
P("    粗   = ln2/pi            = %.6f" % (math.log(2)/PI))
P("    有序 = 0.3624 (M6d-43 DP 读数)")
P("    靶   = 0.25")
P("    区间 [%.6f, 0.3624] 含 0.25 : 是" % (math.log(2)/PI))
P("    判据移植（M7c-53「乘它不改同构类 => 是规范」）：")
P("      粗计数 = 只数几何、不数标号；有序计数 = 同一几何的不同标号。")
P("      若标号不改同构类，则有序计数是规范，0.3624 出局 => 只剩 ln2/pi。")
P("      这一步的合法性取决于「标号是否改同构类」，本关不自行裁定，标为待判。")
P()

# ---- 段 G：判决 ----
P("[G] 判决")
P("    N1 gamma_j 在 Casimir 与线性两种谱下都严格单调减 => 常数 gamma 至多命中一个 j。")
P("    N2 以 j=1/2 锚定后，j>=1 的偏差恒正、单调、无界；j=10 处 %+.1f%%。"
  % (100*(2*PI*g_c*math.sqrt(110)-math.log(21))/math.log(21)))
P("    N3 定理：ln N = pi*q 无整数解（e^(q*pi) 超越）=> S=ln(整数) 与靶 pi*q 必然差一点。")
P("    N4 M7c-53 的 11.746%% 与 M6d-43 的 11.746%% 是同一个纯数 ln16/pi。")
P("    N5 换舞台不改这个数：它由 ln 与 pi 决定，与 3D/2D、与谱型都无关。")
P("    N6 出路只有两条：S 不是 ln(整数)，或靶不是 pi*有理数。")
P()

# ---- 段 H：M6d 已判、本关不重做的三件 ----
P("[H] 对表：M6d 段已判的三件（本关不重做）")
P("    M6d-42  线性性与 sqrt 谱的 2.35%% 漂移（j=10->20）；线性谱通过外部否证，排除 2.9e4 倍")
P("    M6d-43  熵层分辨不出：粗 0.220636 vs 有序 0.3624，靶 0.25 在区间内")
P("    M6d-43  熵系数必是纯数 lambda/(2pi)，与 G 无关 => 1/G 必须外部输入")
P("    本关只判第三件：逐 j 的面积律（M6d 判的是谱型与单点熵，不是逐 j 对不对）")
P()

io.open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(_buf) + "\n")
print("[写出] %s" % OUT)

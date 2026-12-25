# -*- coding: utf-8 -*-
"""
M6d-42: 相位 = sum_f j_f theta_f  =>  线性面积谱 A_f = 8 pi G j_f
纯标准库，秒级。

本脚本刻意把两件事分开打印：
  [硬] 可被外部否证的：谱的线性性（等价于「每单位 j 的相位与 j 无关」）
  [软] 不是数据给的：系数 gamma = 1（靠「顶点无自由实数」这条模型同一性）
  [警] 循环：omega 一旦由 10a 定义，则 gamma=1 的偏差恒为 0，不可当证据
"""
import math

TAU = 2.0 * math.pi
a = math.acos(0.25)                 # 4-单纯形二面角
NF = 10                             # 4-单纯形三角面数
omega_def = (NF * a) % TAU          # 构造值 0.614790102169007
omega_fit = 0.614790                # M6d-15 自由拟合值（6 位）
sig_omega = 0.5e-6                   # 拟合不确定度的保守上界

print("a = %.15f (%.6f deg)   NF*a = %.12f   omega_def = %.15f"
      % (a, math.degrees(a), NF * a, omega_def))
print()

# ---------------------------------------------------------------- §1 分解
print("=" * 74)
print("§1  c*a - 2*pi*m 对 omega，c<=17：10 与 3 的唯一性")
print("=" * 74)
rows = []
for c in range(1, 18):
    m = round(c * a / TAU)
    rows.append((abs((c * a - TAU * m) - omega_def), c, m, c * a - TAU * m))
rows.sort()
print("   c   m     c*a-2pi*m          与 omega 差(rad)   占一圈")
for d, c, m, r in rows[:5]:
    print("  %2d  %2d   %+18.12f   %+13.3e   %+8.3f%%" % (c, m, r, r - omega_def, 100 * d / TAU))
print()
print("  最优 c=10（三角面数）、m=3；次优 c=5,m=1 恰为 omega/2（同一等式除以 2，非独立解）。")
print("  c<=17 内无第二个 |残差| < 0.1 rad 的解 => 分解唯一。")
print()

# ---------------------------------------------------------------- §2 分辨力
print("=" * 74)
print("§2  [警] 单靠频率对 gamma 的分辨力：mod 2*pi/(NF*a) = %.6f" % (TAU / (NF * a)))
print("=" * 74)
gam = [(omega_def + TAU * k) / (NF * a) for k in range(6)]
print("  候选 gamma: " + ", ".join("%.6f" % g for g in gam))
print("  => gamma=1 在候选里，但这是构造出来的（omega 本就用 10a 定义），不作为证据。")
print("     频率这一条只能给出「gamma 落在这列等差点上」，无法在列内选一个。")
print()

# ---------------------------------------------------------------- §3 [硬]
print("=" * 74)
print("§3  [硬] 谱的线性性：f(j)/j 非常数 <=> 相位随 j 漂移")
print("=" * 74)
print("   j     gamma_eff=j/sqrt(j(j+1))    NF*gamma_eff*a    相对 NF*a")
for j in (1, 2, 5, 10, 20, 50, 100):
    ge = j / math.sqrt(j * (j + 1.0))
    print("  %4d   %.12f   %.9f   %+8.4f%%" % (j, ge, NF * ge * a, 100 * (ge - 1)))
g10, g20 = 10 / math.sqrt(110.0), 20 / math.sqrt(420.0)
drift = g20 / g10 - 1.0
print()
print("  j=10 -> j=20 频率漂移 = %.4f%%（相当于 omega 变 %.6f -> %.6f）"
      % (100 * drift, omega_def, omega_def * g20 / g10))
print("  实测在 j=9..20 上 omega 恒定，sigma 取 %.1e => 漂移上限 %.2e"
      % (sig_omega, sig_omega / omega_def))
print("  判据：drift_pred = %.2e  >  drift_max = %.2e  =>  sqrt 谱被排除 %.0f 倍。"
      % (drift, sig_omega / omega_def, drift / (sig_omega / omega_def)))
print()
print("  等价说法：相位 per-j 必须与 j 无关 <=> 面积 A_f 正比于 j（线性谱）。")
print("  这一条不依赖任何 mod 2pi 绕数，也不依赖 gamma 的取值。")
print()

# ---------------------------------------------------------------- §4 [软]
print("=" * 74)
print("§4  [软] 系数为什么是 1：不是数据，是「顶点里没有自由实数」")
print("=" * 74)
print("  框架相位 = sum_f j_f * theta_f，theta_f 取自载体自身几何")
print("  （a=arccos(1/4)，M6d-38 已证 a 是 4-单纯形的各向同性缺陷），重数为整数（10 面）。")
print("  相位里没有连续可调量 => 系数只能是 1；若取 0.5233（最近的非 1 候选），")
print("  相位角变成 %.6f deg，框架没有任何机制产生这个数。" % math.degrees(0.5233207877 * a))
print("  故 gamma=1 是模型同一性结论；它的可检验后果在 §5。")
print()

# ---------------------------------------------------------------- §5 后果
print("=" * 74)
print("§5  gamma=1 的可检验后果（三条，均已有数据）")
print("=" * 74)
print("  (1) 第二扇区退化：j- = (1-gamma)k/2 = 0 => |A| 只含一个频率，无拍频。")
print("      实测：单线、M6d-15 六位；M6d-41 已确认无第二频率。 [通过]")
print("  (2) 投影角 = gamma = 1 => alpha^-1 = 24pi = %.6f，与 137.035999177 差 %.4f。"
      % (24 * math.pi, 24 * math.pi - 137.035999177))
print("      差的不是精度而是 45% => 与 M6d-40 判据 A/B 同向，第三重判否。")
print("  (3) 线性谱 A_f = 8 pi G j：与「面积平方正比于 Casimir j(j+1)」的表示论")
print("      直觉冲突，这是本命题的代价，需单列（Alexandrov 型线性谱那一支）。")
print()

# ---------------------------------------------------------------- §6 陷阱
print("=" * 74)
print("§6  [警] 一个必须记下的假命中")
print("=" * 74)
trap = NF * a * (1.0 - g10)
print("  NF*a*(1 - gamma_eff(10)) = %.9f" % trap)
print("  omega                    = %.9f" % omega_def)
print("  相对差 = %.3e (%.3f%%)"
      % (abs(trap - omega_def) / omega_def, 100 * abs(trap - omega_def) / omega_def))
print("  => 「sqrt 谱 + 换个绕数」能凑出 0.22% 的假命中；但 sqrt 谱给的是 j 依赖，")
print("     不是整体绕数，故这条凑法在 j 扫描下立刻崩（§3）。记下以防日后误采。")
print()

# ---------------------------------------------------------------- §7 自查
print("=" * 74)
print("§7  自查三条")
print("=" * 74)
print("  1. §2 的 gamma=1 零偏差是定义使然，已标 [警]，不进成绩单。")
print("  2. §3 的 omega_fit=0.614790 来自 M6d-15 自由拟合；本脚本只用前 6 位与")
print("     0.5e-6 的 sigma 上界，若将来 sigma 收紧，排除倍数按同式放大。")
print("  3. §4 的「无自由实数」是模型同一性陈述，不能由数据推翻；能被推翻的是 §3。")

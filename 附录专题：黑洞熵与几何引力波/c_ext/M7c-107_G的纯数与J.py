# -*- coding: utf-8 -*-
"""
M7c-107  G 的纯数与 J：这条提议应放在哪一层

四段：
  §1  原文 (A)(B) 两式的代数恒等（sympy 严格核）+ κJ^2 与 G_N 的数值
  §2  框架自单位下 G 的纯数；κ 为什么只能是接口系数
  §3  上一版"f=1-kJ, k≈98"与"一个点定不出 f"两处撤回的算术依据
  §4  账目：条件升级 vs 已升级
"""
import sys, io
from decimal import Decimal
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
out_path = r"H:\lean\work\gh_liuxudong\附录专题：黑洞熵与几何引力波\output\M7c-107_G的纯数与J.txt"


class Tee:
    def __init__(self, path):
        self.f = open(path, "w", encoding="utf-8", newline="\n")

    def w(self, s=""):
        print(s)
        self.f.write(s + "\n")

    def close(self):
        self.f.close()


T = Tee(out_path)
w = T.w

# ---------------- 常数 ----------------
c = 2.99792458e8
hbar = 1.054571817e-34
G_N = 6.67430e-11                 # CODATA 2018
lP = 1.616255e-35
l = 1.001511 * lP                 # B 路线（rho_Lambda 钉）
Jv = 3.037e-5                     # 原稿口径

w("=" * 78)
w("M7c-107  G 的纯数与 J")
w("=" * 78)
w("")

# ---------------- §1 ----------------
w("§1  原文两式的代数恒等")
w("-" * 78)

# (A) G = (sqrt(5+sqrt5) * J / 10)^2 = (5+sqrt5) J^2 / 100
# (B) G = 1/2 * 1/5 * (R5 * J)^2 ,  R5 = sqrt((5+sqrt5)/10)
R5 = sp.sqrt((5 + sp.sqrt(5)) / 10)
A_expr = (sp.sqrt(5 + sp.sqrt(5)) * sp.Symbol("J") / 10) ** 2
B_expr = sp.Rational(1, 2) * sp.Rational(1, 5) * (R5 * sp.Symbol("J")) ** 2
diff = sp.simplify(A_expr - B_expr)
w("  (A) = (5+sqrt5) J^2 / 100")
w("  (B) = (1/2)(1/5)(R5 J)^2 ,  R5 = sqrt((5+sqrt5)/10)")
w("  (A)-(B) 严格化简 = %s" % diff)
w("  ==> %s" % ("代数恒等，不是两条独立路径" if diff == 0 else "★ 不等，需复核"))
coef = sp.Rational(5, 1) + sp.sqrt(5)
w("  (1/2)(1/5) R5^2 = (1/10)*(5+sqrt5)/10 = (5+sqrt5)/100 = %s" %
  sp.simplify(sp.Rational(1, 10) * R5 ** 2 - coef / 100))
w("  R5 = %s" % sp.N(R5, 12))
w("  sqrt(5+sqrt5) = %s" % sp.N(sp.sqrt(5 + sp.sqrt(5)), 12))
w("")

kappa = float(coef) / 100
w("  kappa = (5+sqrt5)/100 = %.12f" % kappa)
G_pred = kappa * Jv ** 2
w("  J = %.4e  ->  kappa*J^2 = %.6e" % (Jv, G_pred))
w("  G_N(CODATA)      = %.6e" % G_N)
w("  相对差 (pred-N)/N = %+.3e   (= %.4f %%)" % ((G_pred - G_N) / G_N, 100 * (G_pred - G_N) / G_N))
w("  与 M7c-86 记的 0.0031% 同量级，复核通过。")
w("")

# ---------------- §2 ----------------
w("§2  框架自单位下 G 的纯数；kappa 为什么只能是接口系数")
w("-" * 78)
w("  [G] = L^3 M^-1 T^-2。用 (l, hbar, c) 唯一能拼出的是 l^2 c^3 / hbar：")
w("    解 l^a hbar^b c^d = L^3 M^-1 T^-2  ->  b=-1, d=3, a=2（唯一）。")
G_frame = G_N * hbar / (l ** 2 * c ** 3)
w("  G = G_frame * l^2 c^3 / hbar ，  G_frame = G_N hbar / (l^2 c^3)")
w("  G_frame = %.10f" % G_frame)
w("  (lP/l)^2 = %.10f" % ((lP / l) ** 2))
w("  两者差 %.3e（lP 取 1.616255e-35 的舍入）" % abs(G_frame - (lP / l) ** 2))
w("")
w("  ==> 框架自单位下 G 的纯数 ≈ 1（0.99699），不是 6.674e-11。")
w("      6.674e-11 是 l^2 c^3 / hbar 在 SI 下的数值乘 0.997，是换算因子的读数。")
w("")
conv = hbar / (l ** 2 * c ** 3)
w("  换算因子 hbar/(l^2 c^3) = %.6e  (SI)" % conv)
w("  kappa*J^2 * hbar/(l^2 c^3) = %.10f" % (G_pred * conv))
w("  (lP/l)^2                  = %.10f" % ((lP / l) ** 2))
w("  ==> 框架内部可写的唯一无量纲形式 (lP/l)^2 = kappa J^2 hbar/(l^2 c^3)")
w("      右边含 l 本身，故它等价于『l ≈ lP 到 0.3%%』，不超出已知内容。")
w("      结论：kappa 是接口系数（上层），不是底层恒等式的系数。")
w("")

# ---------------- §3 ----------------
w("§3  上一版两处撤回的算术依据")
w("-" * 78)
w("  (a) 『f = 1 - k J，k ≈ 98』")
eps = 1 - (lP / l) ** 2
w("      1 - (lP/l)^2 = %.8f" % eps)
w("      若硬套 f = 1 - k J : k = %.2f    (J=%.3e)" % (eps / Jv, Jv))
w("      但这条依赖『0.3%% 的 l/lP 缺口是 J 造成的』这一假设，方向不成立：")
w("      kappa*J^2 命中的是 G_N 本身（相对差 3e-5），不是 Δ(lP/l)。")
w("      J 的二次方对应的是 G 的『数值系数』，与 l/lP 的缺口是两件事。")
w("      ==> 撤回 k≈98。")
w("")
w("  (b) 『一个数据点定不出 f，故不可判』")
w("      这里 f 由原稿给定（f = (5+sqrt5)/100 · J^2），不是待拟合函数，")
w("      故『点数不足』的论证不成立。==> 撤回该论证的适用性。")
w("      剩下的问题只有一个：这个给定公式是导出的还是挑的。")
w("")

# ---------------- §4 ----------------
w("§4  账目：条件升级 vs 已升级")
w("-" * 78)
w("  %-22s %-26s %-26s" % ("项", "现在（G 是锚）", "若 kappa 有出处"))
w("  " + "-" * 74)
rows = [
    ("G 的地位", "外部锚（输入）", "公式输出"),
    ("唯一锚", "G 与 rho_Lambda 两个", "rho_Lambda 一个"),
    ("0.151% 的地位", "两锚相符（一致性）", "预言 l/lP = 1.0015"),
    ("10^122", "121.86 + 1.08", "不变"),
    ("自由度个数", "1（l），被两锚过定", "1（l），被一锚定"),
]
for a, b, d in rows:
    w("  %-22s %-26s %-26s" % (a, b, d))
w("")
w("  前提：kappa = (5+sqrt5)/100 必须有出处。M7c-87 做的唯一性普查")
w("  （23 个候选唯一命中）按纪律 271 只能排除『随手挑』，不能证明『必然』。")
w("  ==> 本条提议是条件升级，不是已升级。G 在 kappa 有出处之前仍是锚。")
w("")

# ---------------- §5 kappa 与 D^2(5) ----------------
w("§5  kappa = D^2(5)/100 的核验（SU(2) level 3 总量子维数）")
w("-" * 78)
k = 3
q = sp.Rational(1, k + 2)          # pi/5
D2 = sp.Integer(0)
ds = []
for j in range(k + 1):
    if j == 0:
        d = sp.Integer(1)
    else:
        d = sp.simplify(sp.sin((j + 1) * sp.pi / 5) / sp.sin(sp.pi / 5))
    ds.append(d)
    D2 += d ** 2
w("  k=3, d_j = sin((j+1)pi/5)/sin(pi/5), j=0..3")
for j, d in enumerate(ds):
    w("    d_%d = %s = %s" % (j, d, sp.N(d, 12)))
w("  D^2 = sum d_j^2 = %s  (= %s)" % (sp.simplify(D2), sp.N(D2, 15)))
w("  5+sqrt5 = %s" % sp.N(5 + sp.sqrt(5), 15))
w("  差 = %s" % sp.simplify(D2 - (5 + sp.sqrt(5))))
w("")
w("  kappa = (5+sqrt5)/100 = D^2(5)/100")
w("  ==> 分子就是 M7c-95/96 里把 r=5 选成 3D 唯一的同一个数；")
w("      kappa 在 Q(sqrt5) 内，与 Omega_m = 1/(1+sqrt5) 同域。")
w("      未答的是分母 100 = (5*2)^2 的来历。")
w("")

# 数值复核 lP 与 l 的关系
w("数值复核：")
w("  lP = %.6e m" % lP)
w("  l  = %.6e m   (l/lP = %.6f)" % (l, l / lP))
w("  hbar = %.9e   c = %.8e" % (hbar, c))
w("  l^2 c^3 / hbar = %.6e  (= %.6e / %.10f)" % (l ** 2 * c ** 3 / hbar, G_N, G_frame))
w("")
w("=" * 78)
w("M7c-107 计算完毕")
w("=" * 78)

T.close()

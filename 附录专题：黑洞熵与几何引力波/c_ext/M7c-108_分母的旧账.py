# -*- coding: utf-8 -*-
"""
M7c-108  分母的旧账：10^2 早有身份，100 与 D^2(5) 一起塌成 1/(20*Omega_L)

四段：
  §1  100*Omega_L = 20 的严格核验；D^2(5) = 5/Omega_L；kappa = 1/(20*Omega_L)
  §2  D^2(k) = (k+2)/(2 sin^2(pi/(k+2))) 闭式复核（k=1..6）
  §3  kappa(k) = D^2(k+2)/C(k+2,2)^2 的族普查：k=3 在族内有没有特权
  §4  10 的两个身份分属两个舞台（3-单形 vs 4-单形）的计数账
"""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
out_path = r"H:\lean\work\gh_liuxudong\附录专题：黑洞熵与几何引力波\output\M7c-108_分母的旧账.txt"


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

w("=" * 78)
w("M7c-108  分母的旧账")
w("=" * 78)
w("")

# ---------------- 符号 ----------------
OmL = (5 - sp.sqrt(5)) / 4          # Omega_Lambda，精确代数值
D2_5 = 5 + sp.sqrt(5)
kappa = D2_5 / 100

w("§1  D^2(5) = 5/Omega_L、kappa = 1/(20*Omega_L)（20 = 10^2/5）")
w("-" * 78)
w("  Omega_L = (5-sqrt5)/4 = %s = %s" % (sp.simplify(OmL), sp.N(OmL, 15)))
w("  2 sin^2(pi/5) = %s = %s" % (sp.simplify(2 * sp.sin(sp.pi / 5) ** 2),
                                  sp.N(2 * sp.sin(sp.pi / 5) ** 2, 15)))
w("  (2sin^2(pi/5)) - Omega_L = %s" % sp.simplify(2 * sp.sin(sp.pi / 5) ** 2 - OmL))
w("")
w("  D^2(5) = (k+2)/(2 sin^2(pi/5)) = 5/Omega_L = %s" % sp.simplify(D2_5 / OmL))
w("  kappa = D^2(5)/10^2 = 5/(100*Omega_L) = 1/(20*Omega_L)，其中 20 = 10^2/(k+2)")
w("  1/(20*Omega_L) = %s" % sp.simplify(1 / (20 * OmL)))
w("  与 kappa=(5+sqrt5)/100 之差 = %s" % sp.simplify(kappa - 1 / (20 * OmL)))
w("  ==> kappa = 1/(20*Omega_L)  精确成立（恒等改写，不是新信息）")
w("")
w("  数值：Omega_L     = %.12f" % sp.N(OmL, 15))
w("        20*Omega_L  = %.12f" % sp.N(20 * OmL, 15))
w("        kappa       = %.12f" % sp.N(1 / (20 * OmL), 15))
w("  注：100*Omega_L = %.10f ≠ 20，故「100*Omega_L=20」是错的，不作表述。"
  % sp.N(100 * OmL, 12))
w("")

# ---------------- §2 ----------------
w("§2  D^2(k) = (k+2)/(2 sin^2(pi/(k+2))) 闭式复核")
w("-" * 78)
w("  推导：d_j = sin((j+1)pi/(k+2))/sin(pi/(k+2))，sum d_j^2 = (k+2)/(2 sin^2(pi/(k+2)))")
for k in range(1, 7):
    N = k + 2
    D2_dir = sp.Integer(0)
    for j in range(k + 1):
        d = sp.Integer(1) if j == 0 else sp.sin((j + 1) * sp.pi / N) / sp.sin(sp.pi / N)
        D2_dir += d ** 2
    D2_closed = N / (2 * sp.sin(sp.pi / N) ** 2)
    w("  k=%d (N=%d): 直和=%s   闭式=%s   差=%s" %
      (k, N, sp.N(sp.simplify(D2_dir), 10), sp.N(sp.simplify(D2_closed), 10),
       sp.N(sp.simplify(D2_dir - D2_closed), 5)))
w("")

# ---------------- §3 ----------------
w("§3  kappa(k) = D^2(k+2)/C(k+2,2)^2 族普查")
w("-" * 78)
w("  %-3s %-5s %-6s %-14s %-14s %-10s" % ("k", "N", "C(N,2)", "D^2(N)", "kappa(k)", "in Q(sqrt5)"))
for k in range(1, 11):
    N = k + 2
    D2 = N / (2 * sp.sin(sp.pi / N) ** 2)
    C2 = sp.binomial(N, 2)
    kap = D2 / C2 ** 2
    v = mp.mpf(sp.N(kap, 45))
    rel = mp.pslq([mp.mpf(1), mp.sqrt(5), v], maxcoeff=10 ** 15, maxsteps=3000)
    if rel and int(rel[2]) != 0:
        a = sp.Rational(-int(rel[0]), int(rel[2]))
        b = sp.Rational(-int(rel[1]), int(rel[2]))
        hit = abs(mp.mpf(sp.N(a + b * sp.sqrt(5), 45)) - v) < mp.mpf("1e-40")
        flag = "YES  %s" % sp.nsimplify(a + b * sp.sqrt(5), [sp.sqrt(5)]) if hit else "no"
    else:
        flag = "no"
    w("  %-3d %-5d %-6d %-14s %-14s %-10s" %
      (k, N, C2, sp.N(D2, 10), sp.N(kap, 10), flag))
w("")
w("  读数一：kappa(k) 随 k 单调下降，k=3 不给极值。")
w("  读数二：真正带 sqrt5 项（即落在 Q(sqrt5) 而非 Q 上）的只有 N=5(k=3) 与 N=10(k=8)，")
w("          这正是 M7c-94/95 已记的「r=5 是最小的使 D^2 落在 Q(sqrt5) 上的 r」")
w("          （N=10 给 [D^2(5)]^2，见 D^2(10)=30+10sqrt5）。")
w("          N=3,4,6 给纯有理数 2/9、1/9、4/75，域次数比 k=3 更低，故「域更简单」也不成立。")
w("  ==> 分母取 C(k+2,2)^2 不产生 k 的唯一性；唯一性仍完全靠「3D + 一次结」这条外部裁决。")
w("")

# ---------------- §4 ----------------
w("§4  10 的两个身份分属两个舞台")
w("-" * 78)
plant = [
    ("3-单形（3D 舞台：四面体）", 4, "C(4,2)=6", "C(4,3)=4", "无 10"),
    ("4-单形（4D 舞台：五胞体）", 5, "C(5,2)=10", "C(5,3)=10", "有 10（棱=面=10）"),
]
w("  %-26s %-6s %-12s %-12s %s" % ("对象", "顶点", "棱数", "面数", "10 是否存在"))
for a, b, c2, c3, d in plant:
    w("  %-26s %-6d %-12s %-12s %s" % (a, b, c2, c3, d))
w("")
w("  本框架只选 3D（「结只在 3D 不解开」）。故 10=C(5,2) 作为「单纯形计数」")
w("  属于 4D 舞台；而 D^2(5) 属于 3D 的 level 3。两者同处一个公式 = 跨维拼接。")
w("  纪律 265：跨维不能套同一坐标判据。故必须选边：")
w("    (a) 5 取作 level 参数 k+2=5 -> 10=C(k+2,2) 是融合范畴自己的数，与维数无关；")
w("        代价：10 arccos(1/4) 那条 4-单形相位恒等式不能再用作 10 的身份。")
w("    (b) 10 取作 4-单形计数 -> 需要说明 4D 计数为何能进 3D 舞台的 G 公式，目前无机制。")
w("  判：取 (a)。(b) 与「只选 3D」的立场冲突。")
w("")
w("  另记（观察，非出处）：20 = 10^2/(k+2) = 2*C(5,2)，同时 A5 的 3-循环共轭类 |C_3| = 20。")
w("  按 258，出现过不等于有出处，此处只登记，不作证据。")
w("")

# ---------------- 收尾 ----------------
w("数值复核：")
w("  Omega_L            = %.12f" % sp.N(OmL, 15))
w("  2 sin^2(pi/5)      = %.12f" % sp.N(2 * sp.sin(sp.pi / 5) ** 2, 15))
w("  D^2(5)             = %.12f" % sp.N(D2_5, 15))
w("  100*Omega_L        = %.12f" % sp.N(100 * OmL, 15))
w("  kappa = 1/(20 OmL) = %.12f" % sp.N(1 / (20 * OmL), 15))
w("")
w("=" * 78)
w("M7c-108 计算完毕")
w("=" * 78)

T.close()

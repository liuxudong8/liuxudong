# -*- coding: utf-8 -*-
"""
dim_rank.py -- 量纲作为分类：指数向量的整数格账本（v2，修正转置与并类口径）

判据 M0-D（本文件夹的唯一判据）：
    两个物理量「量纲独立」（一种分类与另一种分类没有联系）
      <=> 它们的指数向量在 Q 上线性无关
      <=> 不存在整数幂把它们乘成无量纲。
    一组量的「独立类数」= 其指数向量矩阵的秩 rank。
    无量纲单项式个数 = n - rank（Buckingham pi）。

口径（关键，v1 错在这里）：
    「独立类数」依赖基。把物理常数 C 放进基 = 商掉 C 生成的子群，
        独立类数 = rank(S ∪ C) - rank(C)
    而 rank(S) 是「不许用任何动力学常数」时的类数。两种读法必须分开报，
    否则会出现「G 与 lP 两类的假独立」。

用法：
    & "C:\Program Files\Python310\python.exe" -u dim_rank.py
输出重定向到 output\dim_rank.txt（stdout 不指向本脚本自己写的文件）。
"""
import sys
import sympy as sp

BASE3 = ("L", "M", "T")          # 长度 / 质量 / 时间（只含运动学基，无动力学常数）

Q = {
    # 动力学常数
    "G":   (3, -1, -2),    # L^3 M^-1 T^-2
    "hbar":(2, 1, -1),     # M L^2 T^-1
    "c":   (1, 0, -1),     # L T^-1
    "Lam": (-2, 0, 0),     # L^-2
    # 参考尺 / 派生量
    "lP":  (1, 0, 0),
    "mp":  (0, 1, 0),
    "Ep":  (2, 1, -2),
    "A":   (2, 0, 0),
    "V":   (3, 0, 0),
    # 框架真输出：纯数
    "j":      (0, 0, 0),
    "sixj":   (0, 0, 0),
    "fifteenj": (0, 0, 0),
    "ImS":    (0, 0, 0),
    "dihed":  (0, 0, 0),
    "chi":    (0, 0, 0),
    "vol2.0299": (0, 0, 0),
}


def clear(v):
    vs = [sp.nsimplify(x) for x in v]
    L = 1
    for x in vs:
        L = sp.ilcm(L, sp.denom(x))
    iv = [int(x * L) for x in vs]
    g = 0
    for x in iv:
        g = sp.gcd(g, x)
    if g:
        iv = [x // g for x in iv]
    for x in iv:
        if x != 0:
            if x < 0:
                iv = [-y for y in iv]
            break
    return iv


def monomial(names, m):
    parts = []
    for nm, e in zip(names, m):
        if e == 0:
            continue
        parts.append(nm if e == 1 else "%s^%d" % (nm, e))
    return " * ".join(parts) if parts else "1"


def report(title, names, note="", const=None):
    """const=None: 报 rank(S) 与在 (L,M,T) 下的 pi 基。
       const=[...]: 报 rank(S∪C)-rank(C) 作为「加常数后独立类数」。"""
    S = [Q[nm] for nm in names]
    n = len(names)
    MS = sp.Matrix(S)
    rS = MS.rank()
    print("=" * 74)
    print("【%s】" % title)
    if note:
        print("  说明：" + note)
    for nm in names:
        print("      %-12s %s" % (nm, str(Q[nm])))
    print("  n = %d , rank(S) = %d , 无量纲单项式 = n - rank = %d" % (n, rS, n - rS))
    # 无量纲单项式：m^T S = 0  <=>  S^T m = 0，m 长度 = n
    ns = MS.T.nullspace()
    if ns:
        print("  无量纲单项式基：")
        for v in ns:
            print("      %s" % monomial(names, clear(v)))
    else:
        print("  无量纲单项式基：空")
    if const is not None:
        C = [Q[nm] for nm in const]
        rU = sp.Matrix(S + C).rank()
        rC = sp.Matrix(C).rank()
        print("  常数入基 %s：rank(S∪C)=%d , rank(C)=%d -> 独立类数 = %d"
              % (", ".join(const), rU, rC, rU - rC))
    print()
    return rS


def main():
    print("量纲作为分类 —— 指数向量账本 v2（判据 M0-D）")
    print("Python:", sys.version.split()[0], " sympy:", sp.__version__)
    print("基 = (L, M, T)，只含运动学维度，不含任何动力学常数")
    print()

    # ---------- 校准 ----------
    r = report("校准1  Planck 四量：零空间恰 1 维，且该组合恒等于 1",
               ["G", "hbar", "c", "lP"],
               "G^1 hbar^1 c^-3 lP^-2 是唯一无量纲组合；代入定义即恒等于 1。"
               "这就是「Planck 单位下 G==1 使判据空洞」的格论原因。")
    print("  >>> %s（预期 3）\n" % ("通过" if r == 3 else "不通过"))

    r = report("校准2  加入 m_p：第二个纯数出现",
               ["G", "hbar", "c", "lP", "mp"],
               "预期 pi=2：Planck 恒等式 + Gm_p^2/(hbar c)。")
    print("  >>> %s（预期 rank=3, pi=2）\n" % ("通过" if r == 3 else "不通过"))

    r = report("校准3  c 入基把 m_p 与 E_p 并成一类",
               ["mp", "Ep"],
               "在 (L,M,T) 下 rank(S)=2、相互独立；c 入基后独立类数=1。"
               "这就是「用 eV 代替 kg，账面上少一个量纲」的准确含义。",
               const=["c"])
    print()

    # ---- 校准4：E-08(七) 两次读法之比是纯数，故该格不可分辨 ----
    hbar = 1.054571817e-34
    cc = 2.99792458e8
    mp = 1.67262192369e-27
    ratio = 100.0 * hbar * cc / mp**2
    print("=" * 74)
    print("【校准4  E-08(七) 两次读法之比是纯数】")
    print("  100*hbar*c/m_p^2 = %.4e   （ERRATA 记录值 1.13e30）" % ratio)
    print("  读法：若两个类之间的换算常数本身是纯数，则两次读法在该基下不可分辨。")
    print("        该比值与 G、J 全无关 -> 这一格在任何锚下都判不出对错，故为空。")
    print("  >>> %s\n" % ("通过" if abs(ratio / 1.13e30 - 1.0) < 0.01 else "不通过"))

    # ---- 校准5：加 Theta 基维，熵与能量从同类变异类 ----
    V4 = {"E": (2, 1, -2, 0), "Tt": (0, 0, 0, 1), "S": (2, 1, -2, -1)}
    print("=" * 74)
    print("【校准5  加 Theta 基维：熵与能量从同类变异类】")
    for tag, cols in (("(L,M,T)", 3), ("(L,M,T,Theta)", 4)):
        nm = ["E", "Tt", "S"]
        MM = sp.Matrix([V4[k][:cols] for k in nm])
        rr = MM.rank()
        print("  基 %-15s rank=%d , pi=%d" % (tag, rr, len(nm) - rr))
        for v in MM.T.nullspace():
            print("      纯数关系: %s" % monomial(nm, clear(v)))
    print("  读法：在 (L,M,T) 下 E 与 S 指数向量相同（同类、不可分辨）；")
    print("        加 Theta 后分开，唯一纯数关系是 S = E/T。")
    print("        本框架没有 Theta 这一维 -> 熵只能停在纯数层；")
    print("        要谈熵的绝对大小，必须先决定 k_B 是否入基。")
    print()

    # ---------- 主结果 ----------
    rA = report("主结果A  框架全部真输出的秩",
                ["j", "sixj", "fifteenj", "ImS", "dihed", "chi", "vol2.0299"],
                "指数向量全为零 -> rank=0。框架连一个量纲类都不产生："
                "这是 E-08(一) 的格论版，「量纲没法」是事实不是欠账。")

    rB = report("主结果B  只把 G 当预言（E-08(七) 的 n 槽）",
                ["G", "lP"],
                "注意：不许用常数时 rank{S}=2（G 与 lP 假独立）；"
                "ħ、c 入基后独立类数=1，故只需 1 个锚。count=1 就在这里。",
                const=["hbar", "c"])
    print("  >>> rank(S)=%d，加常数后独立类数=1\n" % rB)

    rC = report("主结果C  若 G 与 Lambda 同时当预言",
                ["G", "Lam"],
                "Lambda 的指数向量与 G 在 (L,M,T) 下线性无关（rank=2），"
                "但 ħ、c 入基后二者同属「长度^2」一类，独立类数仍是 1。",
                const=["hbar", "c"])
    print("  >>> 加常数后独立类数=1 == 主结果B —— 这就是判据的漏洞，见主结果E\n")

    rD = report("主结果D  面积–自旋：桥是纯数恒等式，不是量纲关系",
                ["lP", "A", "j"],
                "rank=1，pi=2：A/lP^2 与 j 各是一个纯数。A_f=8pi*gamma*j*lP^2 之所以是桥，"
                "是因为它把长度^2 类接到纯数类并指定了锚 lP；gamma 本身是纯数问题。")
    print("  >>> rank(S)=%d\n" % rD)

    # ---------- 主结果 E：判据空性 ----------
    print("=" * 74)
    print("【主结果E  ħ、c 入基后独立类数恒为 1 —— 量纲秩不能当 count 的判据】")
    for S in (["G"], ["G", "Lam"], ["G", "Lam", "mp"], ["G", "V"], ["lP", "mp", "A"]):
        C = [Q["hbar"], Q["c"]]
        rU = sp.Matrix([Q[x] for x in S] + C).rank()
        rC = sp.Matrix(C).rank()
        print("      S = %-22s rank(S∪{ħ,c}) = %d , 独立类数 = %d"
              % ("{" + ",".join(S) + "}", rU, rU - rC))
    print("  结论：一旦把 ħ 与 c 放进基，量纲群就是 ℤ（一切皆为质量幂），")
    print("        任何集合的独立类数 ≤ 1，且只要含一个以上非纯数量就恰为 1。")
    print("        故「独立类数 = 1」是恒真陈述，不可能被否证 —— 与 E-08 判据2")
    print("        在 Planck 单位下空洞是同一种病。命题 P 的否证条件不能靠它。")
    print()
    print("=" * 74)
    print("真数字汇总：")
    print("  rank(框架全部输出)                 = 0")
    print("  rank({G,ħ,c,lP}) 无常数基          = 3")
    print("  {G} 在 ħ,c 入基后独立类数           = 1")
    print("  {G,Λ} 在 ħ,c 入基后独立类数         = 1  <- 与上相同，判据在此失效")
    print("  rank({lP,A,j})                     = 1")
    print("  pi 数（Planck 四量 / 加 m_p）       = 1 / 2")


if __name__ == "__main__":
    main()

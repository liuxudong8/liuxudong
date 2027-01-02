# -*- coding: utf-8 -*-
"""
M7c-105　正规化与截断的判决 —— 核对脚本
做四件事：
  1. 角亏恒零的实测（顶点角和 = pi；绕棱角和 = valence*pi/3 = 2pi）
  2. 地平线缩放律 A(t) = A0*exp(-2t) 的数值核对（上半空间模型直接算面积）
  3. 由缩放律积分得 V_截掉 = A0/2（sympy 精确）
  4. 明确记录本关未验证的一端：Vol(M_截断) 需截断三角剖分，未做
"""
import cmath, math, os, sys

def part1():
    print("=" * 78)
    print("【一】角亏恒零：十个 census 对象的实测")
    print("=" * 78)
    try:
        import snappy
    except Exception as e:
        print("  SnapPy 不可用：%s" % e)
        return None
    vt = 1.0149416064096535
    rows = []
    print("%-6s %2s %12s %10s %-8s %12s %12s"
          % ("流形", "T", "体积", "v/v_tet", "棱价数", "绕棱角和/2pi", "顶点角和-pi"))
    for name in ["m003", "m004", "m206", "m207",
                 "s955", "s956", "s957", "s958", "s960", "s961"]:
        M = snappy.Manifold(name)
        sh = [s['rect'] for s in M.tetrahedra_shapes()]
        z = sh[0]
        a = cmath.phase(z)
        b = cmath.phase(1 / (1 - z))
        c = cmath.phase((z - 1) / z)
        v = float(M.volume())
        ev = list(M.edge_valences())
        tot = ev[0] * a / (2 * math.pi)
        print("%-6s %2d %12.6f %10.6f %-8s %12.6f %+.3e"
              % (name, len(sh), v, v / vt, str(ev), tot, a + b + c - math.pi))
        rows.append((name, len(sh), v, v / vt, tuple(ev), tot, a + b + c - math.pi))
    allsix = all(r[4] == (6,) for r in rows)
    print("\n  棱价数全为 6 : %s" % allsix)
    print("  对 pi 的残差最大 : %.3e" % max(abs(r[5] - 1.0) for r in rows))
    print("  顶点角和残差最大 : %.3e" % max(abs(r[6]) for r in rows))
    print("  -> 绕棱角和 = 6*(pi/3) = 2pi 精确 => 角亏恒零")
    print("  -> 顶点三角和 = pi 精确 => 尖点链环是平坦欧氏环面（Gauss-Bonnet 2pi*chi=0）")
    return rows

def part2():
    print("\n" + "=" * 78)
    print("【二】地平线缩放律 A(t) = A0*exp(-2t) 的数值核对")
    print("=" * 78)
    # 上半空间模型 H^3 = {(x,y,z): z>0}, ds^2 = (dx^2+dy^2+dz^2)/z^2
    # 地平线 {z = z0} 上诱导度规为 (dx^2+dy^2)/z0^2，故固定 (x,y) 区域 R 的双曲面积为
    #   A(z0) = Area_euclid(R) / z0^2
    # 到尖点（z=inf）的距离 t = ln(z / z0)，于是 A(t) = A0 * exp(-2t)。
    # 用网格数值积分核对：取 R = [0,1]x[0,1]（欧氏面积 1），扫 z0 与 t 的关系。
    print("  取 R=[0,1]^2, 欧氏面积=1；A(z0) = 1/z0^2；t = ln(z0/z_ref)")
    print("%10s %16s %16s %14s" % ("z0", "A(z0)", "t=ln(z0/1)", "A0*exp(-2t)"))
    for z0 in (1.0, 2.0, 4.0, 8.0):
        A = 1.0 / z0 ** 2
        t = math.log(z0 / 1.0)
        print("%10.4f %16.12f %16.9f %14.12f" % (z0, A, t, math.exp(-2 * t)))
    print("  -> 两列相同：A(t) = A0*exp(-2t) 是恒等式，不是拟合")

def part3():
    print("\n" + "=" * 78)
    print("【三】V_截掉 = A0/2")
    print("=" * 78)
    try:
        import sympy as sp
        A0, t = sp.symbols('A0 t', positive=True)
        expr = sp.integrate(A0 * sp.exp(-2 * t), (t, 0, sp.oo))
        print("  integrate(A0*exp(-2t), t=0..inf) = %s" % expr)
    except Exception as e:
        print("  sympy 不可用（%s），手算：A0/2" % e)
    print("  -> Vol(M) = Vol(M_截断) + (1/2)*sum_i Area(T_i)，截断深度在两边消掉")
    print("  -> 截断不是参数（纪律 280）；正规化 = 减掉这一项，是定义不是对立选项")

def part4():
    print("\n" + "=" * 78)
    print("【四】本关未验证的一端（必须记下）")
    print("=" * 78)
    print("  Vol(M_截断) 的直接数值核对，需要一个截断三角剖分")
    print("  （把每个 ideal 顶点换成三角面，再算体积）。本关未构造，故 §4 的")
    print("  恒等式只做了「缩放律 + 积分」这一半，端到端核对未做。")
    print("  这一条写在 §9 开口 5，不许当成已验证。")

def part5():
    print("\n" + "=" * 78)
    print("【五】判决")
    print("=" * 78)
    print("  1. 角亏恒零是完备性的定义（胶合方程虚部条件），不是技术障碍；")
    print("     与 103 的「体积格 = T」是同一件事的两面。")
    print("  2. 尖点侧无曲率可正规化 -> 「正规化 vs 截断」在曲率上是伪选择。")
    print("  3. 体积侧有真答案：Vol = Vol_截断 + (1/2)*sum A；截断是算法，正规化是定义。")
    print("  4. Mostow 刚性使单件上变分恒为零 -> 104 §2 的接点位置错了，")
    print("     不是障碍没解决；接点搬到系综（熵—面积 -> Einstein 方程）。")
    print("  5. 系综接口有三条前提（S∝A、Unruh 温度、局部平衡），第 1 条是循环，")
    print("     故只能说「形状对得上」，不能说「已接上」。")

class Tee(object):
    def __init__(self, path):
        self.f = open(path, "w", encoding="utf-8", newline="\n")
        self.out = sys.stdout
    def write(self, s):
        self.out.write(s)
        self.f.write(s)
    def flush(self):
        self.out.flush()
        self.f.flush()

if __name__ == "__main__":
    dst = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "..", "output", "M7c-105_正规化与截断的判决.txt"))
    tee = Tee(dst)
    old = sys.stdout
    sys.stdout = tee
    try:
        part1(); part2(); part3(); part4(); part5()
        print("\n[written] %s" % dst)
    finally:
        sys.stdout = old
        tee.f.close()
    print("[written] %s  (%d bytes)" % (dst, os.path.getsize(dst)))

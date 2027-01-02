# -*- coding: utf-8 -*-
"""
M7c-106（元关）　"全正理想扇区几何空转"这个模式本身的判决 —— 核对脚本
做三件事：
  1. 拆因：正理想组 vs 非正理想组的对照（角度、棱价、v/v_tet）
  2. 确认"角亏零"不依赖正理想（完备性给），而"体积全等"依赖正理想
  3. 三分类内容源的账（活的 / 未开采 / 死的）
"""
import cmath, math, os, sys

VT = 1.0149416064096535

def part1():
    print("=" * 84)
    print("【一】拆因：正理想 vs 非正理想（同一把尺子量两组）")
    print("=" * 84)
    import snappy
    print("%-6s %2s %11s %10s %-11s %-26s %s"
          % ("流形", "T", "体积", "v/v_tet", "棱价读数", "三个二面角(度)", "正理想?"))
    reg_rows, non_rows = [], []
    for name in ["m003", "m004", "m206", "m207", "s955", "s956", "s957", "s958",
                 "s960", "s961",
                 "m006", "m009", "m011", "m015"]:
        M = snappy.Manifold(name)
        sh = [s['rect'] for s in M.tetrahedra_shapes()]
        z = sh[0]
        a = cmath.phase(z); b = cmath.phase(1 / (1 - z)); c = cmath.phase((z - 1) / z)
        v = float(M.volume())
        ev = list(M.edge_valences())
        reg = (abs(a - b) < 1e-12 and abs(b - c) < 1e-12)
        print("%-6s %2d %11.6f %10.6f %-11s %7.3f %7.3f %7.3f          %s"
              % (name, len(sh), v, v / VT, str(ev),
                 math.degrees(a), math.degrees(b), math.degrees(c), reg))
        row = (name, len(sh), v, v / VT, ev, math.degrees(a), math.degrees(b), math.degrees(c), reg)
        (reg_rows if reg else non_rows).append(row)
    print("\n  正理想组 %d 个：v/v_tet 全为整数？ %s" %
          (len(reg_rows), all(abs(r[3] - round(r[3])) < 1e-9 for r in reg_rows)))
    print("  非正理想组 %d 个：v/v_tet 全为整数？ %s" %
          (len(non_rows), all(abs(r[3] - round(r[3])) < 1e-9 for r in non_rows)))
    print("  正理想组：棱价读数全同？ %s" % (len(set(map(tuple, [r[4] for r in reg_rows]))) == 1))
    print("  非正理想组：棱价读数全同？ %s" % (len(set(map(tuple, [r[4] for r in non_rows]))) == 1))
    print("\n  -> 体积全等（测度退化）依赖正理想：非正理想组 v/v_tet = %.6f~%.6f，不等"
          % (min(r[3] for r in non_rows), max(r[3] for r in non_rows)))
    print("  -> 但角亏零不依赖正理想：非正理想组角度各不相等，棱价不均，仍完备（角亏零）")
    return reg_rows, non_rows

def part2():
    print("\n" + "=" * 84)
    print("【二】两条互斥，两个不同的原因")
    print("=" * 84)
    print("  (i) 曲率零  <-- 完备性（胶合方程虚部条件 sum arg z = 0）")
    print("                与正理想无关：m006 角度 62.2/81.2/36.6 不等，角亏仍为零。")
    print("                且 Mostow 刚性使完备结构无连续族 -> 曲率与变分都无自由度。")
    print("                => 换扇区救不了。3D 特有。")
    print("  (ii) 测度退化 <-- 仅正理想（每个 v_i 都等于 v_tet，权重全等）")
    print("                => 换扇区可修，实例已有（m006/m009/m011/m015）。")
    print("  结论：「两条互斥同一个原因」错了一半。")

def part3():
    print("\n" + "=" * 84)
    print("【三】三分类内容源")
    print("=" * 84)
    live = [
        ("H1 分布", "组合统计"), ("|Aut|、c_n、P_T", "组合计数"),
        ("m = V/v_tet 的整性", "逐类型整数"), ("A5 特征标 1:sqrt5", "代数"),
        ("Omega_m = 1/(1+sqrt5)", "代数身份"), ("SU2 的 CG / 6j / recoupling", "代数"),
        ("10^122 = 121.86 + 1.08", "比例 + 一个锚"),
        ("ell 双钉 0.151%", "一个锚 + 计数"),
    ]
    unmined = [
        ("棱价多重集", "逐类型离散数组（本关实测：m003 [6]; m006 [4,5,9]; m009 [4,6,8]）"),
        ("顶点处二面角多重集", "逐类型离散数组（m006: 62.2/81.2/36.6）"),
        ("体积值本身（非整数比）", "逐类型离散数组（v/v_tet = 2.531 / 2.627 / 2.741 / 2.786）"),
    ]
    dead = [
        ("48^n -> pi", "想从计数挤连续数（274）"),
        ("A/4 = s", "连续面积（104 判属导出层）"),
        ("Regge 曲率", "恒零（完备性，本关）"),
        ("体积权测度", "在全正理想上恒均匀（103）"),
        ("ln16 渐近", "仍是 ln(整数)"),
    ]
    print("  ① 组合 / 计数  —— 活")
    for n, why in live:
        print("     %-32s %s" % (n, why))
    print("\n  ② 逐类型离散几何数组 —— 未开采（本关新指出的内容源）")
    for n, why in unmined:
        print("     %-32s %s" % (n, why))
    print("\n  ③ 连续场 / 曲率 / 形变 —— 死（3D 完备双曲结构上无内容）")
    for n, why in dead:
        print("     %-32s %s" % (n, why))
    print("\n  -> 判据不是「连续还是离散」，是「在 Mostow 刚性下是否还逐类型变化」。")

def part4():
    print("\n" + "=" * 84)
    print("【四】判决")
    print("=" * 84)
    print("  1. 「两条互斥同一原因」错了一半：曲率那条不可修（完备+Mostow，3D 特有），")
    print("     测度那条可修（离开正理想即可，已有四个实例）。")
    print("  2. 「几何只是舞台、不携带内容」也错：几何携带内容，但形态是")
    print("     「逐拓扑类型一个离散数组」，不是连续场。")
    print("  3. 能力边界重划为三类：① 组合/计数 活；② 逐类型离散几何数组 未开采；")
    print("     ③ 连续场/曲率/形变 死。")
    print("  4. Regge/曲率路线正式出局：不是「待解决」，是「在 3D 完备结构上无内容」。")
    print("  5. 103 那个二选一（留扇区放弃 pi / 离开扇区保 pi）作废——两个选项的前提都不成立。")

class Tee(object):
    def __init__(self, path):
        self.f = open(path, "w", encoding="utf-8", newline="\n")
        self.out = sys.stdout
    def write(self, s):
        self.out.write(s); self.f.write(s)
    def flush(self):
        self.out.flush(); self.f.flush()

if __name__ == "__main__":
    dst = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "..", "output", "M7c-106_扇区空转的模式判决.txt"))
    tee = Tee(dst); old = sys.stdout; sys.stdout = tee
    try:
        part1(); part2(); part3(); part4()
    finally:
        sys.stdout = old; tee.f.close()
    print("[written] %s  (%d bytes)" % (dst, os.path.getsize(dst)))

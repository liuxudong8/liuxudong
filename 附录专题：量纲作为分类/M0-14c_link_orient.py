# -*- coding: utf-8 -*-
"""M0-14c T=3 的那个类，链接到底是环面还是克莱因瓶？

背景：M0-14 的枚举器在 T=3 给出 256 原始 / 1 类；但普查（<=10 体完备）里
没有 3 体、体积 3*v_tet 的双曲流形。若那 1 类真有完备双曲结构，就与普查矛盾。
本脚本不判双曲性，只补 36n 明确留着的那个漏洞：link_ok 只查 chi=0，
chi=0 同时容环面与克莱因瓶，而 cusp 必须是环面。

做法：把顶点链接（4T 个三角形、6T 条边）显式建出来，用"所有边都被两侧三角形
反向走过"这个等价条件做 2-着色 BFS 判可定向性。
"""
import os, sys, importlib.util

os.environ["ROOTMODE"] = "self1"
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output", "M0-14c_link_orient.txt")

_buf = []


def P(s=""):
    _buf.append(s)
    print(s)


def load_enum():
    path = os.path.join(HERE, "M0-14_oddT.py")
    spec = importlib.util.spec_from_file_location("m014", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def link_stats(fm, T):
    """返回 (F, E, V, chi, 可定向?, 诊断串)"""
    tris = [(t, i) for t in range(T) for i in range(4)]
    sides = [(t, i, j) for (t, i) in tris for j in range(4) if j != i]

    def partner(s):
        t, i, j = s
        if (t, j) not in fm:
            return None
        t2, j2, img = fm[(t, j)]
        return (t2, img[i], j2, img)

    # ---- 边配对表
    nbr = {}   # side -> (partner_side, img)
    for s in sides:
        r = partner(s)
        if r is None:
            return None
        nbr[s] = (r[0], r[1], r[2]), r[3]

    # ---- 角点并查（用于数 V）
    par = {}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for (t, i) in tris:
        for a in range(4):
            if a != i:
                par[(t, i, a)] = (t, i, a)
    for (t, f), (t2, f2, img) in fm.items():
        if t > t2 or (t == t2 and f > f2):
            continue
        A = [(t, f), (t2, f2)]
        # 面 f 的三个顶点 = 除 f 外的三点
        vs = [x for x in range(4) if x != f]
        for i in vs:
            for a in vs:
                if i != a:
                    x, y = find((t, i, a)), find((t2, img[i], img[a]))
                    if x != y:
                        par[x] = y
    V = len({find((t, i, a)) for (t, i) in tris for a in range(4) if a != i})

    E = len({tuple(sorted([s, nbr[s][0]])) for s in sides})
    F = len(tris)
    chi = V - E + F

    # ---- 可定向性：三角形按升序取环序，边两侧须反向
    flip = {}

    def edge_sign(s):
        """该侧在'升序环序'下走过的方向（以角点升序为 +）"""
        t, i, j = s
        ab = [a for a in range(4) if a != i and a != j]
        a, b = min(ab), max(ab)
        return a, b            # 方向 a->b 记为 +

    bad = []
    for s0 in sides:
        if s0 in flip:
            continue
        flip[s0] = 0
        stack = [s0]
        while stack:
            x = stack.pop()
            c = flip[x]
            p2, img2 = nbr[x]
            aa, bb = edge_sign(x)
            aa2, bb2 = img2[aa], img2[bb]
            # 识别把 aa->bb 映成 aa2->bb2；对方自身正向是 min->max
            same = ((aa < bb) == (aa2 < bb2))
            need = c ^ (0 if same else 1)
            if p2 not in flip:
                flip[p2] = need
                stack.append(p2)
            elif flip[p2] != need:
                bad.append(p2)
    orientable = (len(bad) == 0)
    diag = "环面" if (chi == 0 and orientable) else ("克莱因瓶" if chi == 0 else "非曲面")
    return F, E, V, chi, orientable, diag


def main():
    P("=" * 78)
    P("M0-14c  T=3 的唯一类的顶点链接：环面还是克莱因瓶？")
    P("=" * 78)
    m = load_enum()
    P("根口径(ROOTMODE) = %s" % m.ROOTMODE)
    E = m.Enum(3)
    E.run()
    P("节点 %d，可容许原始 %d，用时 %.1f s" % (E.nodes, len(E.found), __import__("time").time() - E.t0))
    P("")
    if not E.found:
        P("=> 本层可容许组装为 0。")
    else:
        fm = E.found[0]
        P("[1] 代表解的胶合表（面 -> 面）")
        for k in sorted(fm):
            t, f = k
            t2, f2, img = fm[k]
            P("    (%d,%d) -> (%d,%d)  img=%s" % (t, f, t2, f2, dict(sorted(img.items()))))
        P("")
        P("[2] 自胶合（同一四面体的两面互胶）的对数：%d / %d"
          % (sum(1 for (t, f), (t2, f2, _) in fm.items() if t == t2) // 2, len(fm) // 2))
        P("")
        r = link_stats(fm, 3)
        if r is None:
            P("[3] 链接不闭合（有面未胶）=> 不是流形")
        else:
            F, Ee, V, chi, ori, diag = r
            P("[3] 顶点链接：F=%d  E=%d  V=%d  chi=%d" % (F, Ee, V, chi))
            P("    可定向 = %s  =>  %s" % ("是" if ori else "否", diag))
        P("")
        P("[4] 读法")
        P("    链接是克莱因瓶 => 该复形没有环面 cusp，不是可定向双曲流形的截口，")
        P("    与普查'T=3 全空'一致；36n 的 chi=0 判据正是漏在这里。")
        P("    链接是环面   => 与普查矛盾，问题在别处（需另查）。")
    P("")
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(_buf) + "\n")
    P("[写出] " + OUT)


if __name__ == "__main__":
    main()

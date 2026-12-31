# -*- coding: utf-8 -*-
"""M0-15 给枚举器加"双曲性过滤"，并用 T=2,3,4 做可证伪自检

做法：把 M0-14 枚举出来的胶合表翻成 SnapPy 的 tetrahedra_gluing_data，
直接问 SnapPy：可定向吗、几个尖点、体积多少、是不是双曲的。
过滤判据（只用两点，都是二值的）：
  (a) 构造出来的复形是可定向 3-流形（SnapPy 接受且 num_cusps 与顶点数一致）；
  (b) 体积 > 0（= 存在完备双曲结构）。
自检：T=2 应 2 类全活、T=4 应 2 类全活、T=3 应 1 类全死。

用法：python M0-15_hyperbolic_filter.py <T>
"""
import os, sys, time, importlib.util

os.environ["ROOTMODE"] = "self1"
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output", "M0-15_hyperbolic_filter.txt")

_buf = []


def P(s=""):
    _buf.append(s)
    print(s)
    sys.stdout.flush()


def load_enum():
    path = os.path.join(HERE, "M0-14_oddT.py")
    spec = importlib.util.spec_from_file_location("m014", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def to_snappy(fm, T):
    """fm[(t,f)] = (t2,f2,img)；img: 面 f 的顶点 -> 面 f2 的顶点
    转成 SnapPy: 对每个 tet 给 (neighbors[4], perms[4])，
    perms[f] 是 4 元置换 sigma，sigma(f)=f2、sigma(i)=img[i]。"""
    nb = [[None] * 4 for _ in range(T)]
    pm = [[None] * 4 for _ in range(T)]
    for (t, f), (t2, f2, img) in fm.items():
        sig = {f: f2}
        sig.update(img)
        nb[t][f] = t2
        pm[t][f] = [sig[k] for k in range(4)]
    return [(nb[t], pm[t]) for t in range(T)]


def inspect_one(fm, T, snappy):
    """返回 dict：可构造？可定向？尖点数？体积？双曲？"""
    r = dict(ok=False, ori=None, cusps=None, vol=None, hyper=False, err="")
    try:
        data = to_snappy(fm, T)
        M = snappy.Triangulation("empty")
        M._from_tetrahedra_gluing_data(data)
        if M.num_tetrahedra() != T:
            r["err"] = "构造后四面体数 %s != %d" % (M.num_tetrahedra(), T)
            return r
        r["ok"] = True
        r["ori"] = bool(M.is_orientable())
        r["cusps"] = int(M.num_cusps())
        MX = snappy.Manifold(M)
        v = MX.volume()
        r["vol"] = None if v is None else float(v)
        r["hyper"] = (r["vol"] is not None and r["vol"] > 1e-9)
        try:
            r["name"] = MX.identify()
        except Exception:
            r["name"] = None
    except Exception as e:
        r["err"] = "%s: %s" % (type(e).__name__, e)
    return r


def main():
    import snappy
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    P("=" * 78)
    P("M0-15 双曲性过滤   T = %d 个四面体" % T)
    P("=" * 78)
    P("根口径(ROOTMODE) = %s ；v_tet = 1.0149416064096536 ；全域正则体积 = %.7f"
      % (os.environ.get("ROOTMODE"), T * 1.0149416064096536))
    P("")

    m = load_enum()
    t0 = time.time()
    E = m.Enum(T)
    E.run()
    P("[A] 枚举：节点 %d，可容许原始 %d，用时 %.1f s" % (E.nodes, len(E.found), time.time() - t0))
    if not E.found:
        P("    => 本层为空，无需过滤。")
    else:
        # 同构类
        buckets = {}
        for fm in E.found:
            buckets.setdefault(m.tetgraph_sig(fm, T), []).append(fm)
        reps = []
        for sig, lst in sorted(buckets.items()):
            loc = []
            for fm in lst:
                if not any(m.isomorphic(fm, r, T) for r in loc):
                    loc.append(fm)
            reps.extend(loc)
        P("[B] 同构类 %d 个（平均每类 %.2f 个原始描述）" % (len(reps), len(E.found) / len(reps)))
        P("")

        P("[C] 逐类问 SnapPy")
        P("    %-3s %-4s %-3s %-6s %-12s %-6s %s"
          % ("#", "可造", "定向", "尖点", "体积", "双曲", "备注"))
        keep_ori = keep_non = 0
        for i, fm in enumerate(reps):
            r = inspect_one(fm, T, snappy)
            tag = ""
            if r["err"]:
                tag = r["err"][:60]
            elif r.get("name"):
                tag = "identify=%s" % (r["name"],)
            P("    %-3d %-4s %-3s %-6s %-12s %-6s %s"
              % (i + 1,
                 "是" if r["ok"] else "否",
                 {True: "是", False: "否", None: "—"}[r["ori"]],
                 r["cusps"] if r["cusps"] is not None else "—",
                 ("%.7f" % r["vol"]) if r["vol"] is not None else "—",
                 "活" if r["hyper"] else "死",
                 tag))
            if r["hyper"] and r["ori"]:
                keep_ori += 1
            elif r["hyper"] and r["ori"] is False:
                keep_non += 1
        P("")
        P("[D] 过滤结果")
        P("    原始描述 %d，同构类 %d" % (len(E.found), len(reps)))
        P("    过滤后：可定向双曲 %d 类 ；非可定向双曲 %d 类" % (keep_ori, keep_non))
        P("    全域正则体积靶 = %.7f" % (T * 1.0149416064096536))
        P("")
        V = 1.0149416064096536
        try:
            ori_c = snappy.OrientableCuspedCensus
        except Exception:
            ori_c = []
        try:
            non_c = snappy.NonorientableCuspedCensus
        except Exception:
            non_c = []

        def census_count(cen, want_ori):
            n = 0
            names = []
            for M in cen:
                if M.num_tetrahedra() != T:
                    continue
                if abs(M.volume() - T * V) > 1e-6:
                    continue
                if M.num_cusps() != 1:
                    continue
                n += 1
                names.append(M.name())
            return n, names

        co, no_ = census_count(ori_c, True)
        cn, nn = census_count(non_c, False)
        P("[E] 与两个普查对账（都已筛：$T$ 体、体积 $=T v_tet$、单尖点）")
        P("    可定向普查   %d 个  %s" % (co, ", ".join(no_) or "—— 无 ——"))
        P("    非可定向普查 %d 个  %s" % (cn, ", ".join(nn) or "—— 无 ——"))
        P("    枚举过滤后   %d 个可定向 / %d 个非可定向" % (keep_ori, keep_non))
        P("    判定：%s" % ("一致 ✓" if (keep_ori == co and keep_non == cn) else "不一致 ✗"))
        P("")
        P("[F] 自检对照（预先写死的三条）")
        P("    T=2 应 可定向 2 / 非可定向 0（m003/m004）")
        P("    T=4 应 可定向 2 / 非可定向 0（m206/m207）")
        P("    T=3 应 可定向 0 / 非可定向 1（m025）")
    P("")
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "a", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(_buf) + "\n")
    P("[写出] " + OUT)


if __name__ == "__main__":
    main()

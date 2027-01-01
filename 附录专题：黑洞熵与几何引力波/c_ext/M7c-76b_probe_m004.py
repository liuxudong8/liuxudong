# -*- coding: utf-8 -*-
"""
M7c-76b　诊断：为什么 (6,6) 的方程判成欠定？

M7c-43 §B 与 M7c-48 都锁死：(6,6) 的 48 张在 z=ω 处角账 ∏Z=1 全过，
且它们是 m003/m004 的剖分——真实双曲流形，体积 2.0298832，形状参数唯一 z=ω。

若 (6,6) 的胶合方程真的欠定（1 维解族），那么 m004 的双曲结构就不唯一，
与「m004 体积固定」直接矛盾。所以 M7c-76 的 def=1 判决**必定是口径错误**。

本段只做一件事：把 m004 / m003 的棱类逐个打印出来，手算 ∏Z 到底是什么，
定位错在「每条棱乘一次」还是「漏了 corner 的二次」。

同时打印每个签名对应的多项式，与 M7c-43 的 corner 写法对照。
"""

import os
import sys
from itertools import permutations, product
from collections import defaultdict

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_p = os.path.join(HERE, "M7c-48_orbit_stabilizer.py")
_src = open(_p, encoding="utf-8").read()
exec(_src.split('P("="*84)')[0])
# 单独取 REF 定义行
_ref_line = _src.split("REF = ")[1].split("\n")[0]
exec("REF = " + _ref_line)

TYPE = {}
for e, tp in zip([(0, 2), (1, 3), (1, 2), (0, 3), (0, 1), (2, 3)], [0, 0, 1, 1, 2, 2]):
    TYPE[tuple(sorted(e))] = tp


def edge_class_list(fm):
    euf = UF(6 * T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2):
            continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b:
                    continue
                euf.u(6 * t + EIDX[(a, b)], 6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
    d = defaultdict(list)
    for i in range(6 * T):
        d[euf.f(i)].append((i // 6, i % 6))
    return list(d.values())


print("=" * 92)
print("M7c-76b  诊断：m004/m003 的棱类与 ∏Z，定位 M7c-76 的口径错误")
print("=" * 92)
print("")

EDGE_NAMES = EDGES  # 六条棱，结构未知，直接打印

for nm in ("m004", "m003"):
    fm = REF[nm]
    EC = edge_class_list(fm)
    print("[%s]  价数 = %s" % (nm, tuple(sorted(len(c) for c in EC))))
    print("    面配对：")
    for (t, f) in sorted(fm.keys()):
        t2, f2, img = fm[(t, f)]
        print("      tet%d face%d -> tet%d face%d  img=%s" % (t, f, t2, f2, tuple(img)))
    print("    棱类：")
    for k, cl in enumerate(EC):
        tys = [TYPE[EDGES[e]] for (t, e) in cl]
        tts = [t for (t, e) in cl]
        print("      类%d 价数=%d" % (k, len(cl)))
        for (t, e) in cl:
            print("         tet%d edge%s (端点%s) TYPE=%d" % (t, EDGES[e], EDGES[e], TYPE[EDGES[e]]))
        print("        类型序列 = %s   四面体序列 = %s" % (tys, tts))
    print("")

    # 手算 ∏Z：每条棱一次（M7c-76 的口径）
    zs = [sp.Symbol("z%d" % i) for i in range(T)]
    for k, cl in enumerate(EC):
        p1 = sp.Integer(1)
        for (t, e) in cl:
            ty = TYPE[EDGES[e]]
            p1 *= (zs[t] if ty == 0 else (1 / (1 - zs[t]) if ty == 1 else (zs[t] - 1) / zs[t]))
        print("    类%d  ∏Z（每棱一次）= %s" % (k, sp.simplify(sp.cancel(p1))))
    print("")

    # 手算：每条棱两次（每棱两个 corner）
    for k, cl in enumerate(EC):
        p2 = sp.Integer(1)
        for (t, e) in cl:
            ty = TYPE[EDGES[e]]
            f = (zs[t] if ty == 0 else (1 / (1 - zs[t]) if ty == 1 else (zs[t] - 1) / zs[t]))
            p2 *= f ** 2
        print("    类%d  ∏Z²（每棱两个 corner）= %s" % (k, sp.simplify(sp.cancel(p2))))
    print("")

    # 代 ω 验证
    W = sp.Rational(1, 2) + sp.sqrt(3) / 2 * sp.I
    for k, cl in enumerate(EC):
        p1 = sp.Integer(1)
        p2 = sp.Integer(1)
        for (t, e) in cl:
            ty = TYPE[EDGES[e]]
            f = (W if ty == 0 else (1 / (1 - W) if ty == 1 else (W - 1) / W))
            p1 *= f
            p2 *= f ** 2
        print("    类%d  在 z0=z1=ω：∏Z = %.6f%+.6fi   ∏Z² = %.6f%+.6fi"
              % (k, float(sp.re(p1)), float(sp.im(p1)), float(sp.re(p2)), float(sp.im(p2))))
    print("")
    print("-" * 92)
    print("")

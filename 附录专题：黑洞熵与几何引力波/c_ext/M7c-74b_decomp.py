# -*- coding: utf-8 -*-
"""M7c-74b　把 5→7 段的下降拆成「剖分对称性」与「纯 ntet」两份。"""
import json, os, math

HERE = os.path.dirname(os.path.abspath(__file__))
J = os.path.join(os.path.dirname(HERE), "output", "M7c-74_fixset.json")
d = json.load(open(J, encoding="utf-8"))

print("M7c-74b　5→7 段的下降分解")
print("")
print("  ntet   aut=2  给2   不给2  剔除率%   成功组平凡  剔除组平凡  合计平凡")
rows = {}
for nt in ("5", "6", "7"):
    ok = d["cover_ok"][nt]; bad = d["cover_bad"][nt]
    tot = ok + bad
    c = {}
    for tag, dd in d["cnt"][nt].items():
        for k, v in dd.items():
            c[k] = c.get(k, 0) + v
    b = d["cnt_bad"][nt]
    p_ok = 100.0 * c.get("-", 0) / ok
    p_bad = 100.0 * b.get("-", 0) / bad if bad else float("nan")
    p_all = (c.get("-", 0) + b.get("-", 0)) / tot * 100.0
    rows[nt] = (ok, bad, tot, bad / tot, p_ok, p_bad, p_all)
    print("  %4s   %5d  %5d  %5d  %6.2f   %6.2f     %6.2f     %6.2f"
          % (nt, tot, ok, bad, 100 * bad / tot, p_ok, p_bad, p_all))

print("")
ok5, bad5, tot5, r5, p5o, p5b, p5all = rows["5"]
ok7, bad7, tot7, r7, p7o, p7b, p7all = rows["7"]
print("=" * 76)
print("反事实：把 ntet=7 的剔除率换成 ntet=5 的，看合计平凡会变成多少")
print("=" * 76)
cf = (1 - r5) * p7o + r5 * p7b
print("  实际 ntet=7 合计平凡          = %.3f %%" % p7all)
print("  用 ntet=5 剔除率(%.2f%%)反事实 = %.3f %%" % (100 * r5, cf))
print("  差                            = %.3f 点   ← 这一段由「剔除率上升」造成" % (p7all - cf))
print("")
gap = p5all - p7all
print("  5→7 总下降 = %.3f − %.3f = %.3f 点" % (p5all, p7all, gap))
print("  其中 剖分对称性（剔除率上升）   %.3f 点  (%.1f%%)" % (p7all - cf, 100 * (p7all - cf) / gap))
print("       纯 ntet（成功组内部下降）  %.3f 点  (%.1f%%)" % (cf - p5all, 100 * (cf - p5all) / gap))
print("")
print("  成功组内部： %.2f → %.2f  （%.2f 点）" % (p5o, p7o, p7o - p5o))
print("")
print("  注：12.29 点是 5→10 全段；本关只到 ntet=7，覆盖 5→7 段（%.2f 点）。" % gap)

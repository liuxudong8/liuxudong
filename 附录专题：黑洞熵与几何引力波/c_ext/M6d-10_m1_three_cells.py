# -*- coding: utf-8 -*-
"""M6d-10：M1 检验——「三代 = 一条 link 所属的三个三团」能否给出 Koide 的 45°

判据（预登记）：三个振幅与 (1,1,1) 的夹角 = 45° ± 1e-5，且不追加任何自由选择。
附两条独立否决：(a) 几何点上 |H| 是否全 1；(b) 振幅阶梯 |A(j)| 的三元组能否到 2/3。
"""
import os, itertools, math
import numpy as np
import cx_action as cx

ROOT = cx.sa.ROOT
g = np.load(os.path.join(ROOT, "output", "geom_vstar.npz"))
m0 = np.asarray(g["m"], complex).reshape(12)
H, G = cx.link_amplitudes(m0)
PAIRS = cx.PAIRS
V = list(cx.NODES)

print("=" * 80)
print("[0] 几何点上 10 条 link 的振幅模")
mods = []
for p in PAIRS:
    mods.append(abs(H[p]))
    print("    %-8s |H| = %.15f   arg = %+.12f" % (str(p), abs(H[p]), np.angle(H[p])))
mods = np.array(mods)
print("    |H| in [%.15f, %.15f]   max|H|-1| = %.2e" % (mods.min(), mods.max(), np.abs(mods - 1).max()))

print("\n[1] 两套计数必须分开（初版把 (A) 的棱与 (B) 的 link 混了，此处更正）")
print("  (A) 4-单形几何：5 顶点、10 棱、10 三角面、5 胞")
print("  (B) 15j 图 K5：5 个 4 价节点 = (A) 的 5 个胞；10 条 link = (A) 的 10 个三角面")
print("  验证 —— (A) 中每条棱所属胞数、每个三角面所属胞数：")
for e in list(itertools.combinations(V, 2))[:2]:
    ce = [c for c in itertools.combinations(V, 4) if set(e) <= set(c)]
    print("      (A) 棱 %-6s 所属胞: %s  (%d 个)" % (str(e), ["".join(map(str, c)) for c in ce], len(ce)))
for f in list(itertools.combinations(V, 3))[:2]:
    cf = [c for c in itertools.combinations(V, 4) if set(f) <= set(c)]
    print("      (A) 三角面 %-6s 所属胞: %s  (%d 个)" % (str(f), ["".join(map(str, c)) for c in cf], len(cf)))
print("  故一条 15j link 只连 2 个节点 <=> (A) 的一个三角面属于 2 个胞  [一致]")
print("  (A) 的「棱」在 15j 里没有对应物 => 「棱属 3 胞」不能直接搬进振幅")
print("  现存的「三」有两条互不相同的来路，下面只用第二条：")
print("      来路 1: (A) 的棱属 3 个胞（3 个 4-子集含该棱）")
print("      来路 2: (B) 的每条边落在 3 个三点团里（纯图论，n-2 = 3）")
for p in PAIRS[:3]:
    tri = [c for c in itertools.combinations(V, 3) if set(p) <= set(c)]
    print("      link %-8s 所属三团: %s  (%d 个)" % (str(p), ["".join(map(str, c)) for c in tri], len(tri)))

def ang_dem(v):
    v = np.asarray(v, float); nv = np.linalg.norm(v)
    if nv == 0: return float("nan")
    c = max(-1.0, min(1.0, v.sum() / (nv * math.sqrt(3.0))))
    return math.degrees(math.acos(c))

def Qof(v):
    v = np.asarray(v, float)
    return float(np.sum(v ** 2) / np.sum(v) ** 2)

print("\n[2] 三种「三代振幅」取法")
rows = []
for p in PAIRS:
    tri = [c for c in itertools.combinations(V, 3) if set(p) <= set(c)]
    prod, side = [], []
    for c in tri:
        x = 1 + 0j
        for q in itertools.combinations(c, 2):
            x *= H[q]
        prod.append(x)
        o = [v for v in c if v not in p][0]
        side.append(H[tuple(sorted((p[0], o)))] * H[tuple(sorted((p[1], o)))])
    rows.append((p, tri, np.array(prod), np.array(side)))

for name, fn in [("(i) 三团 3 棱乘积 |T|", lambda r: np.abs(r[2])),
                 ("(ii) 另两棱乘积 |S|", lambda r: np.abs(r[3])),
                 ("(iii) 三团相位 arg T", lambda r: np.angle(r[2]))]:
    angs = [ang_dem(fn(r)) for r in rows]
    ptps = [np.ptp(fn(r)) for r in rows]
    print("    %-22s 夹角 = %10.6f deg   三元组极差 max = %.2e   Q = %.12f"
          % (name, np.mean(angs), max(ptps), Qof(fn(rows[0]))))
    print("    %-22s 判据 45 +- 1e-5  ->  %s" % ("", "HIT" if abs(np.mean(angs) - 45) <= 1e-5 else "MISS"))

print("\n[3] 为什么必然 MISS：S3 传递性")
print("    link ab 的稳定子 S3 在其余 3 顶点上传递 => 三个三团被整体置换")
print("    几何点上 |H| 全 = 1 => 三个振幅模完全相同 => v ∝ (1,1,1) => 夹角恒 0")
print("    数值例子 link %s: |T| = %s" % (str(rows[0][0]), np.round(np.abs(rows[0][2]), 12)))
print("    Q(完全简并) = %.15f       Koide 要求 0.666666666667" % Qof([1, 1, 1]))

print("\n[4] 独立否决：把「三代」记为振幅阶梯 |A(j)| 上的三点")
d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); amp = np.hypot(np.asarray(d["re"], float), np.asarray(d["im"], float))
h = np.load(os.path.join(ROOT, "output", "halfint_run.npz"))
hj = np.asarray(h["js"], float); hamp = np.hypot(np.asarray(h["re"], float), np.asarray(h["im"], float))
print("    整数 %d 点：|A| 动态范围 = %.3e (%.2f 个量级)" % (len(js), amp.max() / amp.min(), math.log10(amp.max() / amp.min())))
print("    轻子 sqrt(m)：58.968/1 = 58.968 (1.77 个量级)  <== 差 %.1f 个量级" % (math.log10(amp.max() / amp.min()) - math.log10(58.968)))

def best_triple(J, A):
    b = (9.0, None); n = 0
    for i, j, k in itertools.combinations(range(len(J)), 3):
        n += 1
        q = Qof([A[i], A[j], A[k]])
        if abs(q - 2 / 3) < b[0]: b = (abs(q - 2 / 3), (J[i], J[j], J[k], q))
    return b, n

b1, n1 = best_triple(js, amp)
print("    整数三元组 %d 组：min |Q - 2/3| = %.3e   @ j = (%.1f, %.1f, %.1f), Q = %.9f" % (n1, b1[0], *b1[1]))
J = np.concatenate([js, hj]); A = np.concatenate([amp, hamp])
o = np.argsort(J); J = J[o]; A = A[o]
keep = np.concatenate([[True], np.diff(J) > 1e-9]); J = J[keep]; A = A[keep]
b2, n2 = best_triple(J, A)
print("    含半整数 %d 组：min |Q - 2/3| = %.3e   @ j = (%.1f, %.1f, %.1f), Q = %.9f" % (n2, b2[0], *b2[1]))
print("    判据 1e-5  ->  %s" % ("可达" if min(b1[0], b2[0]) <= 1e-5 else "不可达 (MISS)"))
print("=" * 80)

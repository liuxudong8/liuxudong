# -*- coding: utf-8 -*-
"""
M6d-8_polytope_angles.py
判决：theta12 = 33.3812440766 deg 是否等于任何正则多面体 / 正多胞体的对称轴夹角？

判据：sin(theta) = 24*pi/137.035999177 = 0.5502074209622
      即 theta = 33.3812440766 deg

覆盖：
  3D 正四面体（自对偶）、立方体=正八面体（对偶，同一轴系）、
     正二十面体=正十二面体（对偶，同一轴系 A5）
     轴集 = 自身顶点方向 U 对偶顶点方向 U 棱中点方向
     （Kepler-Poinsot 星形、Archimedean/Catalan 的顶点皆为这些轴的子集；
       H3 与 A5 同轴系 —— 故上述三族已穷尽 3D）
  4D 正五胞体 5-cell、超立方体 8-cell、正十六胞体 16-cell、
     正二十四胞体 24-cell、正六百胞体 600-cell（=H4，含 120-cell 对偶）

结论（本脚本输出）：
  A5 全谱 28 个独立角，目标落在 [31.717474, 36.000000] 的空档内，距下沿 1.663770 deg
  3D/4D 全部候选谱中落在 33.381244 +- 1 deg 内的：0 个
  最近者 arctan(1/phi) = 31.717474 deg，差 1.663770 deg，对应 alpha^-1 = 143.4159（差 +4.66%）
"""
import itertools
import numpy as np

PHI = (1 + 5 ** 0.5) / 2
PI = np.pi
A_EXP = 137.035999177
S_STAR = 24 * PI / A_EXP
TGT = float(np.degrees(np.arcsin(S_STAR)))


def unit(P):
    P = np.atleast_2d(np.array(P, float))
    return P / np.linalg.norm(P, axis=1, keepdims=True)


def uniq(P, dec=10):
    P = np.round(np.atleast_2d(np.array(P, float)), dec)
    return P[np.unique(P, axis=0, return_index=True)[1]]


def spec(pts):
    U = unit(pts)
    C = np.clip(U @ U.T, -1, 1)
    cs = np.sort(C[np.triu_indices(len(U), 1)])
    out, last = [], None
    for c in cs:
        if last is None or abs(c - last) > 1e-10:
            out.append(c)
            last = c
    return [(float(np.degrees(np.arccos(c))), float(c))
            for c in out if np.degrees(np.arccos(c)) > 1e-6]


def report(name, pts, nax=None):
    S = sorted(spec(pts), key=lambda r: r[0])
    n = len(unit(pts))
    best = min(S, key=lambda r: abs(r[0] - TGT))
    s = np.sin(np.radians(best[0]))
    print()
    print("-" * 88)
    print("%s   轴/点 数 %d   独立角 %d 个" % (name, n, len(S)))
    print("  最近目标: %.6f deg   差 %+.6f deg   sin=%.10f   a^-1=%.5f" % (
        best[0], best[0] - TGT, s, 24 * PI / s))
    return S


print("=" * 88)
print("目标 theta12 = %.10f deg   sin = %.13f" % (TGT, S_STAR))
print("=" * 88)

# ---------- 3D ----------
TET = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)], float)
CUBE = np.array([(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)], float)
OCT = np.array([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)], float)
ICO = np.array([p for s1 in (1, -1) for s2 in (1, -1)
                for p in [(0, s1, s2 * PHI), (s1, s2 * PHI, 0), (s1 * PHI, 0, s2)]], float)


def mids_of(P):
    P = uniq(P)
    D = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
    np.fill_diagonal(D, np.inf)
    e = D.min()
    return np.array([(P[i] + P[j]) / 2 for i in range(len(P)) for j in range(i + 1, len(P))
                     if abs(D[i, j] - e) < 1e-7 * e]), e


# 四面体：面心方向 = 顶点对径
S_TET = report("3D 正四面体（4 顶点 + 4 面心 + 6 棱中点 = 14 轴）",
               np.vstack([TET, -TET, mids_of(TET)[0]]))

# 立方体 = 正八面体（对偶）：轴集相同
AX_CUB = np.vstack([CUBE, OCT, mids_of(CUBE)[0]])
S_CUB = report("3D 立方体 = 正八面体（8 顶点 + 6 面心 + 12 棱中点 = 26 轴）", AX_CUB)

# 二十面体 A5：12 顶点(五重) + 20 面心(三重) + 30 棱中点(二重)
ICOu = uniq(ICO)
D = np.linalg.norm(ICOu[:, None, :] - ICOu[None, :, :], axis=2)
np.fill_diagonal(D, np.inf)
e = D.min()
adj = [(i, j) for i in range(12) for j in range(i + 1, 12) if abs(D[i, j] - e) < 1e-7]
nb = {i: set() for i in range(12)}
for i, j in adj:
    nb[i].add(j)
    nb[j].add(i)
FACES = uniq([(ICOu[i] + ICOu[j] + ICOu[k]) / 3 for i in range(12)
              for j, k in itertools.combinations(sorted(nb[i]), 2) if abs(D[j, k] - e) < 1e-7])
MIDS = uniq([(ICOu[i] + ICOu[j]) / 2 for i, j in adj])
print()
print("  二十面体自检: 顶点 %d, 棱 %d, 面 %d  (应为 12/30/20)" % (len(ICOu), len(adj), len(FACES)))
S_A5 = report("3D 正二十面体 = 正十二面体（A5：12 五重 + 20 三重 + 30 二重 = 62 轴）",
              np.vstack([ICOu, FACES, MIDS]))

print()
print("  A5 全谱（%d 个，成对出现 theta 与 180-theta）：" % len(S_A5))
print("  %12s %18s %14s %12s %10s" % ("角度", "cos", "sin", "a^-1", "差(度)"))
for th, c in S_A5:
    s = np.sin(np.radians(th))
    print("  %12.6f %18.12f %14.10f %12.4f %+10.4f" % (th, c, s, 24 * PI / s, th - TGT))

gap_lo = max([r[0] for r in S_A5 if r[0] < TGT], default=None)
gap_hi = min([r[0] for r in S_A5 if r[0] > TGT], default=None)
print()
print("  目标落在 A5 谱的空档 [%.6f, %.6f] 内，宽 %.6f deg，距下沿 %.6f deg" % (
    gap_lo, gap_hi, gap_hi - gap_lo, TGT - gap_lo))
print("  下沿 = arctan(1/phi) = %.6f deg?  %s" % (
    float(np.degrees(np.arctan(1 / PHI))),
    "是" if abs(gap_lo - np.degrees(np.arctan(1 / PHI))) < 1e-6 else "否"))
print("  上沿 = pi/5 = 36 deg?              %s" % (
    "是" if abs(gap_hi - 36.0) < 1e-6 else "否"))

# ---------- 4D ----------
print()
print("=" * 88)
print("4D")
print("=" * 88)

S5 = np.array([[1.0 if j == i else 0.0 for j in range(5)] for i in range(5)]) - 0.2
S_5 = report("4D 正五胞体 5-cell（唯一角 arccos(-1/4)=104.4775，补角 arccos(1/4)=75.5225）", S5)

C8 = np.array(list(itertools.product((1, -1), repeat=4)), float)
S_8 = report("4D 超立方体 8-cell", C8)

C16 = []
for i in range(4):
    for s in (1, -1):
        v = [0.0] * 4
        v[i] = s
        C16.append(v)
S_16 = report("4D 正十六胞体 16-cell", C16)

C24 = []
for i, j in itertools.combinations(range(4), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [0.0] * 4
            v[i], v[j] = si, sj
            C24.append(v)
S_24 = report("4D 正二十四胞体 24-cell", C24)


def parity(p):
    return sum(1 for a in range(4) for b in range(a + 1, 4) if p[a] > p[b]) % 2


C6 = []
for i in range(4):
    for s in (1, -1):
        v = [0.0] * 4
        v[i] = s
        C6.append(v)
for c in itertools.product((0.5, -0.5), repeat=4):
    C6.append(list(c))
for sg in itertools.product((1, -1), repeat=4):
    base = [0.5 * sg[0], 0.5 * PHI * sg[1], 0.5 / PHI * sg[2], 0.0]
    for p in itertools.permutations(range(4)):
        if parity(p) == 0:
            C6.append([base[p[k]] for k in range(4)])
C6 = uniq(C6)
print()
R = np.linalg.norm(C6, axis=1)
print("  600-cell 自检: 顶点 %d（应为 120），半径 %.10f ~ %.10f（应恒为 1）"
      % (len(C6), R.min(), R.max()))
S_6 = report("4D 正六百胞体 600-cell（=H4；角谱仅 36 deg 的整数倍）", C6)
print("  600-cell 全谱 = %s" % ", ".join("%.0f" % r[0] for r in sorted(S_6, key=lambda x: x[0])))

# ---------- 判决 ----------
print()
print("=" * 88)
print("判决")
print("=" * 88)
fam = [("正四面体", S_TET), ("立方体=正八面体", S_CUB), ("二十面体=十二面体 A5", S_A5),
       ("5-cell", S_5), ("8-cell", S_8), ("16-cell", S_16), ("24-cell", S_24), ("600-cell", S_6)]
tot = 0
hit = 0
print("  %-24s %8s %12s %12s" % ("族", "独立角", "最近角", "差(度)"))
for nm, S in fam:
    b = min(S, key=lambda r: abs(r[0] - TGT))
    tot += len(S)
    hit += sum(1 for r in S if abs(r[0] - TGT) < 1.0)
    print("  %-24s %8d %12.6f %+12.6f" % (nm, len(S), b[0], b[0] - TGT))
print()
print("  合计 %d 个独立角；落在 33.381244 +- 1 deg 内的：%d 个" % (tot, hit))
print("  => theta12 不是任何正则多面体 / 正多胞体的对称轴夹角。")


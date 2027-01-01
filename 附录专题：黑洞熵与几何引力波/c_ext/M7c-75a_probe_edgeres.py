# -*- coding: utf-8 -*-
"""
M7c-75a　标定：m003/m004 在 z=ω 处的边账矩阵结构

目的：96 张可定向 (4,8) 要判「是否存在正体积双曲结构」，需要解胶合方程。
     解之前必须先知道残差该取哪些分量——若某些分量在已知解上自动满足，
     取全 12 个实条件就成了超定系统，会把有解的对象误判成无解。

做法：对 m003/m004（真值 z=ω）算 edge_res，打印每条棱类的乘积矩阵，
     看 B[0,0]、B[1,0]、B[1,1] 是否自动为 1/0/1，B[0,1] 是否 = 0。
"""

import os
import sys
from itertools import permutations, product
from collections import defaultdict
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_p = os.path.join(HERE, "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

W = np.exp(1j * np.pi / 3)


# ---------- 从 M7c-42 复制的 developing map 部分 ----------
def vec(p):
    if p is None:
        return np.array([1.0, 0.0], dtype=complex)
    return np.array([complex(p), 1.0], dtype=complex)


def mobius(pairs):
    A = np.zeros((6, 7), dtype=complex)
    r = 0
    for p, q in pairs:
        Pp, Q = vec(p), vec(q)
        for i in range(2):
            for j in range(2):
                A[r, i * 2 + j] = Pp[j]
            A[r, 4 + (r // 2)] = -Q[i]
            r += 1
    u, s, vt = np.linalg.svd(A)
    x = vt[-1].conj()
    M = np.array([[x[0], x[1]], [x[2], x[3]]], dtype=complex)
    n = np.linalg.norm(M)
    return None if n == 0 else M / n


def coord(z, lab):
    return [0.0 + 0j, 1.0 + 0j, None, z][lab]


def transition(fm, t, j, zt):
    t2, j2, img = fm[(t, j)]
    pairs = [(coord(zt[t2], img[a]), coord(zt[t], a)) for a in FACES[j]]
    return mobius(pairs), (t2, j2, img)


def edge_classes(fm):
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
        d[euf.f(i)].append(i)
    return list(d.values())


def edge_res(fm, ecls, zt):
    out = []
    for cls in ecls:
        t0, e0 = divmod(cls[0], 6)
        a0, b0 = EDGES[e0]
        t, a, b = t0, a0, b0
        fin = None
        prod = np.eye(2, dtype=complex)
        steps = 0
        while True:
            js = [f for f in range(4) if a in FACES[f] and b in FACES[f]]
            if len(js) != 2:
                return None
            f = js[0] if (fin is None or js[1] == fin) else js[1]
            m, (t2, j2, img) = transition(fm, t, f, zt)
            if m is None:
                return None
            prod = prod @ m
            t, a, b = t2, img[a], img[b]
            fin = j2
            steps += 1
            if (t, (a, b)) == (t0, (a0, b0)) or (t, (a, b)) == (t0, (b0, a0)):
                break
            if steps > 8:
                return None
        out.append((prod, steps))
    return out


np.set_printoptions(precision=10, suppress=False, linewidth=150)

print("=" * 92)
print("M7c-75a  m003/m004 在 z=ω 处的边账矩阵（标定残差取哪些分量）")
print("=" * 92)
print("  ω = %.10f%+.10fi" % (W.real, W.imag))
print("")

for nm in ("m003", "m004"):
    fm = decode(nm)
    ec = edge_classes(fm)
    print("[%s]  棱类 %d 条，价数 %s" % (nm, len(ec), sorted(len(c) for c in ec)))
    er = edge_res(fm, ec, [W, W])
    if er is None:
        print("    edge_res 返回 None")
        continue
    for i, (A, st) in enumerate(er):
        B = A / A[0, 0] if abs(A[0, 0]) > 1e-14 else A
        print("    棱类 %d  圈长 %d" % (i, st))
        print("      原始乘积 =")
        print("        ", np.array2string(A, prefix="        "))
        print("      归一化 B = A/A00 :")
        print("        ", np.array2string(B, prefix="        "))
        off = lambda M: max(abs(M[0, 0] - 1), abs(M[1, 0]), abs(M[1, 1] - 1))
        print("      |B00-1|=%.3e  |B10|=%.3e  |B11-1|=%.3e   ← 非对角那一格 |B01|=%.3e"
              % (abs(B[0, 0] - 1), abs(B[1, 0]), abs(B[1, 1] - 1), abs(B[0, 1])))
        print("      「自动满足三格」最大偏离 = %.3e ；B01 = %.6f%+.6fi"
              % (off(B), B[0, 1].real, B[0, 1].imag))
    print("")

print("=" * 92)
print("读数含义")
print("=" * 92)
print("  若 |B00-1|、|B10|、|B11-1| 都在 1e-12 量级，而 B01 是唯一非平凡分量：")
print("      ⟹ 边账的独立条件只有 1 个复条件/棱类，2 条棱类 = 2 复条件，配 2 个复未知，适定。")
print("      ⟹ 残差只应取 B01（实部与虚部），不能取全 12 个实条件。")
print("  若三格不自动满足：")
print("      ⟹ 参数化（z 的标号约定）与 M7c-42 的不同，需要先对齐再谈求解。")

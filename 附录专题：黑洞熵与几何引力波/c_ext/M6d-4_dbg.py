# -*- coding: utf-8 -*-
"""调试：新复域结果与旧实域 15 点的对应关系。"""
import os

import numpy as np

import cx_action as cx

ROOT = cx.sa.ROOT
dr = np.load(os.path.join(ROOT, "output", "saddles_real.npz"))["m"]
try:
    dc = np.load(os.path.join(ROOT, "output", "saddles_complex.npz"))
    mc = dc["m"]
except Exception:
    mc = np.zeros((0, cx.N))

print(f"旧实域 {len(dr)} 点，新复域 {len(mc)} 点")
print("\n旧实域逐点：S、是否出现在新结果里")
for k, m in enumerate(dr):
    m = m.astype(complex)
    S = cx.S(m)
    hit = [i for i, u in enumerate(mc) if cx.same_pt(m, u, tol=1e-5)]
    print(f" k={k:2d} |grad|={np.abs(cx.grad_W(m)).max():.1e} "
          f"S={S.real:+.4f}{S.imag:+.4f}i  新编号={hit}")

print("\n新结果之间互相 same_pt 的合并情况：")
for i, u in enumerate(mc):
    S = cx.S(u)
    merges = [j for j, v in enumerate(mc) if j != i and cx.same_pt(u, v, tol=1e-4)]
    print(f" #{i:2d} S={S.real:+.4f}{S.imag:+.4f}i 与 {merges} 视为同一点")

# -*- coding: utf-8 -*-
"""M6d-4 步骤1：对已有 12 个实驻点用**物理判级量**重新统计。

物理振幅 = int exp(j*S)，S = 2W = 旧 su2_action.action。
于是每个驻点的贡献 ~ exp(j*S_s)，其中
  - 压制/放大由 Re(S_s) 决定（不是 Re(iS) = -Im S）；
  - 振荡频率由 Im(S_s) 决定。
本脚本把两种判据并排打印，检查上一轮 M6d-3 的判级是否用错了量。
"""
import os

import numpy as np

import cx_action as cx

ROOT = cx.sa.ROOT
data = np.load(os.path.join(ROOT, "output", "saddles_real.npz"))
C = data["m"]
print(f"读入 {len(C)} 个实驻点\n")

H0 = cx.hess_W(np.zeros(cx.N))
det0 = np.linalg.det(-2.0 * H0)   # det(-H_S), H_S = 2H_W

rows = []
for k, m in enumerate(C):
    m = m.astype(complex)
    if np.abs(cx.grad_W(m)).max() > 1e-6:
        tag = "非驻点"
    else:
        tag = ""
    S = cx.S(m)
    Hs = 2.0 * cx.hess_W(m)
    det = np.linalg.det(-Hs)
    # 相对主 saddle 的 Gaussian 因子（j^6 归一后）
    gauss = np.sqrt(det0 / det)
    rows.append((k, np.abs(m).max(), S.real, S.imag, -S.imag, gauss, tag))

rows.sort(key=lambda r: -r[2])
print(" k  |m|max    Re S     Im S    -Im S   |Gauss|    判级(正确: ReS)   判级(旧: -ImS)")
for k, mm, re, im, nim, g, tag in rows:
    lvl = "主导(level 0)" if abs(re) < 1e-6 else ("压制" if re < 0 else "放大(不可能)")
    old = "主导" if abs(nim) < 1e-6 else ("衰减" if nim < 0 else "增长")
    print(f"{k:2d} {mm:6.3f} {re:+8.4f} {im:+8.4f} {nim:+8.4f} {abs(g):8.3f}   "
          f"{lvl:14s} {old}  {tag}")

print("\n关键检查：Re S 是否恒为 0（纯相位鞍点）？")
print("  Re S 最大绝对值 =", f"{max(abs(r[2]) for r in rows):.2e}")
print("  Im S 的取值集合 =", sorted(set(np.round([r[3] for r in rows], 3))))

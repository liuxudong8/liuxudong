# -*- coding: utf-8 -*-
"""M6d-9：15j 几何相位 = 4-单形二面角之和（结构恒等式）

结论（待核）：
  Im W_geo = 10*arccos(1/4) - 6*pi  = -5.668395205010580
  Im W_geo mod 2pi = 10*arccos(1/4) - 4*pi = 0.614790102169007
  分解：10 条棱 = 4（顶点星）+ 6（其余，K4），分别携带 外二面角 a 与 -(pi-a)
  共轭支：10*arccos(-1/4) - 4*pi = 2pi - 0.61479010217 = 5.668395205010580
"""
import os
import numpy as np
from mpmath import mp, mpf, acos, pi, nstr

import cx_action as cx

mp.dps = 40
TP = 2 * np.pi

g = np.load(os.path.join(cx.sa.ROOT, "output", "geom_vstar.npz"))
m0 = np.asarray(g["m"], complex).reshape(12)
W = cx.W(m0)
imw = W.imag - TP * np.round(W.imag / TP)

print("=" * 78)
print("[0] 几何点与作用量")
print("    |grad W| = %.3e" % np.abs(cx.grad_W(m0)).max())
print("    Re W     = %+.17f" % W.real)
print("    Im W     = %+.17f" % W.imag)
print("    ImW mod 2pi = %+.17f" % imw)

print("\n[1] 10 条 link 的相位按类型分组")
H, _ = cx.link_amplitudes(m0)
star, other = [], []
for p in cx.PAIRS:
    a = np.angle(H[p])
    (star if 0 in p else other).append((p, a))
print("    顶点星（含 node 0）：%d 条" % len(star))
for p, a in star:
    print("        %-10s arg = %+.12f" % (str(p), a))
print("    其余（K4 上）：%d 条" % len(other))
for p, a in other:
    print("        %-10s arg = %+.12f" % (str(p), a))

a_plus = np.mean([a for _, a in star])
a_minus = np.mean([a for _, a in other])
print("    均值：星 = %+.12f   其余 = %+.12f" % (a_plus, a_minus))
print("    arccos(1/4)      = %+.12f   (闭式)" % float(acos(mpf(1)/4)))
print("    -(pi-arccos(1/4)) = %+.12f   (闭式)" % float(-(pi - acos(mpf(1)/4))))

print("\n[2] 结构恒等式：4a - 6(pi - a) = 10a - 6pi")
A = acos(mpf(1) / 4)
lhs = 4*A - 6*(pi - A)
print("    4a - 6(pi-a)   = %s" % nstr(lhs, 25))
print("    10a - 6pi      = %s" % nstr(10*A - 6*pi, 25))
print("    两者之差       = %s" % nstr(lhs - (10*A - 6*pi), 5))
print("    数值 Im W      = %+.17f" % W.imag)
print("    残差           = %+.3e   (相对 %.2e)"
      % (W.imag - float(10*A - 6*pi), abs(W.imag - float(10*A - 6*pi)) / abs(float(10*A - 6*pi))))
print("    残差 vs |grad| = %.2e" % (abs(W.imag - float(10*A - 6*pi)) / np.abs(cx.grad_W(m0)).max()))

print("\n[3] 共轭支（内二面角像）")
conj = 10*acos(-mpf(1)/4) - 4*pi
print("    10*arccos(-1/4) - 4pi = %s" % nstr(conj, 25))
print("    2pi - (10a - 4pi)     = %s" % nstr(2*pi - (10*A - 4*pi), 25))
print("    两支之和              = %s   (应为 2pi)" % nstr(conj + (10*A - 4*pi), 25))
print("    |Im W| 与本支之间的差 = %+.3e" % (abs(W.imag) - float(conj)))

print("\n[4] 零点间距：若两支等幅，和 = 2|A| cos(j*ImW)")
print("    pi / (ImW mod 2pi) = %.6f      <-- 与观测 5.11 比对" % (np.pi / imw))
print("    pi / |ImW|         = %.6f" % (np.pi / abs(W.imag)))
print("    2pi / (2*ImW)      = %.6f" % (TP / (2*imw)))
print("    j = 1..12 的 cos(j*ImW)：")
for j in range(1, 13):
    v = np.cos(j * imw)
    print("        j=%2d  j*ImW mod 2pi = %+.6f   cos = %+.6f %s"
          % (j, (j*imw) % TP, v, "  <== 过零" if abs(v) < 0.12 else ""))

print("\n[5] 同样的 10a 在其他常见约定下的值（供对照）")
print("    10*arccos(1/4)            = %.12f  (rad) = %.6f deg" % (float(10*A), float(10*A)*180/np.pi))
print("    10*arccos(1/3)            = %.12f" % float(10*acos(mpf(1)/3)))
print("    5*arccos(1/4)             = %.12f" % float(5*A))
print("=" * 78)

# -*- coding: utf-8 -*-
"""M6d-30 分析：Y=|A|j^6 的峰谷与调制周期，对比 2pi/ImS"""
import json, numpy as np

rec = [json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")]
rec.sort(key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"] + 1j*r["im"] for r in rec])
Y = np.abs(A) * js**6
arg = np.unwrap(np.angle(A))

print("=== 峰谷（Y 的局部极值）===")
pk, vl = [], []
for i in range(1, len(js)-1):
    if Y[i] > Y[i-1] and Y[i] > Y[i+1]:
        pk.append((js[i], Y[i]))
    if Y[i] < Y[i-1] and Y[i] < Y[i+1]:
        vl.append((js[i], Y[i]))
print("峰: " + "  ".join("j=%g:%.4e" % p for p in pk))
print("谷: " + "  ".join("j=%g:%.4e" % p for p in vl))
if len(pk) > 1:
    print("峰间距: " + "  ".join("%g" % (pk[i+1][0]-pk[i][0]) for i in range(len(pk)-1)))
if len(vl) > 1:
    print("谷间距: " + "  ".join("%g" % (vl[i+1][0]-vl[i][0]) for i in range(len(vl)-1)))
print("峰高比(后/前): " + "  ".join("%.4f" % (pk[i+1][1]/pk[i][1]) for i in range(len(pk)-1)))
print("峰/相邻谷 对比度: " + "  ".join(
    "%.2f" % (pk[i][1]/Y[np.searchsorted(js, pk[i][0]+2)]) for i in range(len(pk))))

print()
print("=== 相位斜率 ===")
c = np.polyfit(js[8:], arg[8:], 1)
print("arg A = %+.6f*j %+.6f   => 每 j 相移 %.6f, 折合周期 2pi/|slope| = %.4f"
      % (c[0], c[1], c[0], 2*np.pi/abs(c[0])))

print()
print("=== 调制周期拟合：Y = (a + b/j)(1 + m cos(2pi j/P + phi)) ===")
best = None
for P in np.arange(4.0, 7.0, 2e-4):
    w = 2*np.pi/P
    base = np.column_stack([np.ones_like(js), 1/js, np.cos(w*js), np.sin(w*js),
                            np.cos(w*js)/js, np.sin(w*js)/js])
    coef, res, *_ = np.linalg.lstsq(base, Y, rcond=None)
    r = Y - base @ coef
    chi = float(r @ r)
    if best is None or chi < best[0]:
        best = (chi, P, coef)
chi, P, coef = best
print("最佳周期 P = %.5f   (残差范数 %.3e, 相对 %.2e)"
      % (P, np.sqrt(chi), np.sqrt(chi)/np.sqrt((Y**2).sum())))
print("  2pi/ImS = %.5f    差 %.2f%%" % (2*np.pi/1.229580204338,
                                        (P-2*np.pi/1.229580204338)/P*100))
print("  取 P=5 的残差:", end=" ")
w = 2*np.pi/5.0
base = np.column_stack([np.ones_like(js), 1/js, np.cos(w*js), np.sin(w*js),
                        np.cos(w*js)/js, np.sin(w*js)/js])
coef5, *_ = np.linalg.lstsq(base, Y, rcond=None)
r5 = Y - base @ coef5
w2 = 2*np.pi/1.229580204338*0+2*np.pi/(2*np.pi/1.229580204338)
base2 = np.column_stack([np.ones_like(js), 1/js, np.cos(w2*js), np.sin(w2*js),
                         np.cos(w2*js)/js, np.sin(w2*js)/js])
coef2, *_ = np.linalg.lstsq(base2, Y, rcond=None)
r2 = Y - base2 @ coef2
print("P=5: %.3e   P=5.1100: %.3e   最佳: %.3e" %
      (np.sqrt(r5@r5), np.sqrt(r2@r2), np.sqrt(chi)))

amod = np.hypot(coef[2], coef[3])
print("调制幅度 m ~ %.4f (a=%.4e, b=%.4e)" % (amod/coef[0], coef[0], coef[1]))
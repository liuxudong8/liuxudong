# -*- coding: utf-8 -*-
"""M6d-31 自查：theta 分段一致 / 符号段对存档 / 40 点 A 与 26 点文件重合部分一致"""
import json, numpy as np
rec = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_40.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1])
print("[a] theta 分段")
for lo, hi in ((0, 19), (19, 39), (0, 39)):
    p = d[lo:hi]; p = p[p > 0]
    print("    j=%d..%d  n=%2d  theta=%.12f  scatter=%.1e"
          % (js[lo], js[hi]+1, len(p), np.median(p), p.max()-p.min()))
print("[b] 符号段对存档 dense_lambda_run.npz")
try:
    z = np.load(r"output\dense_lambda_run.npz", allow_pickle=True)
    print("    键:", list(z.keys())[:12])
    for k in ("re", "A", "absA", "j"):
        if k in z: print("    %s shape" % k, np.shape(z[k]), str(z[k])[:90])
except Exception as e:
    print("    打不开:", e)
print("[c] 与旧路径 26 点文件重合段")
old = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
ok = 0; mx = 0.0
for r in old:
    k = int(np.where(js == r["j"])[0][0])
    a2 = r["re"]+1j*r["im"]
    rel = abs(A[k]-a2)/max(abs(a2), 1e-300)
    mx = max(mx, rel); ok += rel < 1e-12
print("    重合 %d 点，rel<1e-12 的有 %d；max rel = %.2e" % (len(old), ok, mx))
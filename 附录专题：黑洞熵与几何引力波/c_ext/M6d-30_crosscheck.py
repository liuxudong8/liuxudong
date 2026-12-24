# -*- coding: utf-8 -*-
"""独立复核：pi 翻转是否已在存档 A 里（不依赖本次新代码）"""
import numpy as np, json
arc = np.load(r"output\dense_lambda_run.npz")
js = arc["js"].astype(int); Aa = arc["re"] + 1j*arc["im"]
d = np.angle(Aa[1:]/Aa[:-1])
print("存档 dense_lambda_run.npz 的逐步相位差：")
for i in range(len(d)):
    tag = "  <== pi 翻转" if abs(abs(d[i])-np.pi) < 5e-3 else ""
    print("  j=%2d->%2d  %+.6f%s" % (js[i], js[i+1], d[i], tag))
print()
print("存档 Re 的符号:", ["%d:%s" % (j, "+" if r > 0 else "-") for j, r in zip(js, arc["re"])])
print()
rec = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
jp = np.array([r["j"] for r in rec]); Ap = np.array([r["re"]+1j*r["im"] for r in rec])
print("本次新代码 Re 的符号:", ["%d:%s" % (j, "+" if r.real > 0 else "-") for j, r in zip(jp, Ap)][:26])
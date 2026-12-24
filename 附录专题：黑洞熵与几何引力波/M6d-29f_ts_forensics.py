# -*- coding: utf-8 -*-
"""M6d-29f  ts 断代的取证：谁写了 j=9..20？
1) 三个 npz 的键 -> 对应三个不同的写者脚本
2) ts 的两段各拟幂律 (2j+1)^p
3) 每组合成本 ts/(2j+1)^5
4) 跨接缝的相位律检验 arg A(j) = j*arg A(1) (mod pi)
5) 按第一段幂律外推 j=20，与存档比
"""
import os
import numpy as np

H = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(H, "output")

W = {  # npz -> 写者（本目录三脚本逐一核对所得）
    "dense_lambda_run.npz": ("dense_lambda_run.py", "re/im/ts", "JMAX=12"),
    "exact_lambda_run.npz": ("exact_lambda_run.py", "real/imag", "J_LIST=1..8 不裁剪"),
    "lambda_run.npz":       ("semiclassical_lambda_run.py", "real/imag", "J_LIST=1..6,8,10 裁 2sigma"),
}

d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
js, re, im, ts = d["js"], d["re"], d["im"], d["ts"]
A = re + 1j*im

print("=" * 78)
print("1) 写者 -> 键 对应关系")
for f, (s, k, note) in W.items():
    p = os.path.join(OUT, f)
    if os.path.exists(p):
        ks = np.load(p, allow_pickle=True).files
        print(f"  {f:24s} keys={ks}  <- {s}  ({note})")
print("  => 只有 dense_lambda_run.py 写 re/im/ts，但它盘上 JMAX=12；")
print("     clone 版与工作版逐字节无差异，故 j>=13 不可能由它产生。")

print()
print("=" * 78)
print("2) ts 两段的幂律指数 p   [ts ~ (2j+1)^p]")
def plaw(j1, j2, t1, t2):
    return np.log(t2/t1) / np.log((2*j2+1)/(2*j1+1))

print("  第一段 j=1..8:")
p1 = []
for a in range(7):
    p = plaw(js[a], js[a+1], ts[a], ts[a+1])
    p1.append(p)
    print(f"    {js[a]:2d}->{js[a+1]:2d}  ts {ts[a]:9.2f} -> {ts[a+1]:9.2f}   p={p:5.2f}")
print(f"    中位 p = {np.median(p1[1:]):.2f}   (j=1->2 受常数项污染，剔除；全程 {np.median(p1):.2f})")
print("  第二段 j=9..20:")
p2 = []
for a in range(8, 19):
    p = plaw(js[a], js[a+1], ts[a], ts[a+1])
    p2.append(p)
    if a % 2 == 0:
        print(f"    {js[a]:2d}->{js[a+1]:2d}  ts {ts[a]:9.2f} -> {ts[a+1]:9.2f}   p={p:5.2f}")
print(f"    中位 p = {np.median(p2):.2f}")

print()
print("=" * 78)
print("3) 每组合成本  ts/(2j+1)^5   [微秒]")
for a in range(len(js)):
    c = ts[a] / (2*js[a]+1)**5 * 1e6
    seg = "第一段" if js[a] <= 8 else "第二段"
    print(f"    j={js[a]:2d}  组合={int((2*js[a]+1)**5):>10d}   {c:8.2f} us   {seg}")

print()
print("=" * 78)
print("4) 跨接缝相位律  arg A(j) == j*arg A(1) (mod pi)")
arg1 = np.angle(A[0])
print(f"    arg A(1) = {arg1:+.9f}")
worst = 0.0
for a in range(len(js)):
    pred = (js[a]*arg1) % np.pi
    act = np.angle(A[a]) % np.pi
    dd = abs(((act - pred + np.pi/2) % np.pi) - np.pi/2)
    worst = max(worst, dd)
    if js[a] in (1, 8, 9, 10, 15, 20):
        print(f"    j={js[a]:2d}  预测 {pred:+.6f}  实测 {act:+.6f}  差 {dd:.2e}")
print(f"    全程最大偏差 = {worst:.2e}  => 两段同一约定、同一对象")

print()
print("=" * 78)
print("5) 按第一段幂律外推 vs 存档")
pm = np.median(p1[1:])
ext = ts[7] * ((2*20+1)/(2*8+1))**pm
print(f"    p={pm:.2f}: ts(20) 外推 {ext:12.0f} s = {ext/3600:6.1f} h")
print(f"               存档 ts(20) = {ts[19]:12.0f} s = {ts[19]/3600:6.1f} h")
print(f"               倍数 {ext/ts[19]:.0f}x")
ext9 = ts[7] * ((2*9+1)/(2*8+1))**pm
print(f"    j=9: 外推 {ext9:.0f} s vs 存档 {ts[8]:.0f} s  => {ext9/ts[8]:.0f}x")
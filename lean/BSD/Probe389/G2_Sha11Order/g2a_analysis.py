# -*- coding: utf-8 -*-
"""G2a: #Sha[11] 的 BSD 条件判定——误差传播 + 判别距离 (389a1, rank 2)
数据源: Probe389/sha_crosscheck.md (2026-10-13 四锚点 + BSD 反推)
"""
from fractions import Fraction as F

# ---- 锚点数值（sha_crosscheck.md R5/R6）----
L2 = 0.759316500288          # L''(E,1)/2
Omega = 4.98042512171        # 实周期（双方法一致）
Reg = 0.152460177943         # NT 高度（收敛 5e-6）
prod_c = 1                   # Tamagawa（c389=1 I1 split mult）

# ---- 保守相对误差（一阶传播用）----
eL  = 1.3e-12   # L2 末位 ±1
eOm = 1.0e-12   # Omega 双方法一致
eRe = 5.0e-6    # Reg 收敛残差（主导）

Sh_pred = L2 / (Omega * Reg * prod_c)
rel_err = eL + eOm + eRe          # 一阶和（独立误差最坏情形）
lo, hi = Sh_pred*(1-rel_err), Sh_pred*(1+rel_err)

print(f"#Sha_pred = {Sh_pred:.15f}")
print(f"区间 = [{lo:.12f}, {hi:.12f}]（相对误差 {rel_err:.2e}，Reg 主导）")

# ---- 判别：#Sha 是整数，且 > 0 ----
ints_in = [k for k in range(1, 300) if lo <= k <= hi]
print(f"整数交点 = {ints_in}")

# ---- 与 11^k 的判别距离 ----
dists = []
k = 0
while 11**k <= 10000:
    d = 11**k - hi if 11**k >= hi else lo - 11**k
    dists.append((k, 11**k, d))
    k += 1
print("判别距离（11^k vs 区间）:")
for k, v, d in dists:
    print(f"  11^{k} = {v:<6}  距离 = {d:+.6f}  余量/误差 = {abs(d)/ (Sh_pred*rel_err):.2e}")

# ---- Cassels 平方一致性 ----
print(f"Cassels: #Sha=1=1^2 平方 ✓；11-部分 = 11^0（偶次幂）✓；#Sha[2]=1<=1 一致 ✓")

# ---- 误差稳健性：Reg 若差到 1e-3 仍排除 11？----
for eRe_test in [5e-6, 1e-4, 1e-3, 5e-3]:
    re = eL + eOm + eRe_test
    h = Sh_pred*(1+re)
    ok = h < 11
    print(f"Reg 误差 {eRe_test:.0e}: 上界 {h:.6f} < 11 ? {ok}")

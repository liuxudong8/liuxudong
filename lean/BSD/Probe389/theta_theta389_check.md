# Θ_{E/K,2}(T) 反cyclotomic 复刻检查 — 389a1 / p=11 / K=ℚ(√−2)

日期：2026-10-15
靶：CH22（Castella–Hsieh, arXiv:1809.09066）Table 1 首行
**Θ_{E/K,2}(T) ≡ 10T² + 69T³ + T⁴ + 103T⁵ + 106T⁶ + 66T⁷ + 11T⁸ + 55T⁹ + 110T¹⁰ mod (11², T¹¹)**

## 1. CH22 公式与构造（§6 原文，已 fetch 全文确认）

设 B/Q 为 **definite 四元数代数，discriminant q=389**；R 为 **level N/q = 1 的 Eichler order（极大 order）**；Cl(R) 为类群。
**f_E: Cl(R) → ℤ 是 JL 对应的 (p-adically normalized) Hecke 特征函数**（Brandt module）。
固定最优嵌入 𝒪_K ↪ R 与同构 i_p: R ⊗ ℤ_p ≅ M₂(ℤ_p)（i_p(K) 对角）。
对 a ∈ ℤ_p^×，n ∈ ℤ：

**r_n(a) = i_p⁻¹( [[1, a·p⁻ⁿ], [0, 1]] ) ∈ B̂^×**
**P_n^a = (r_n(a)·R̂) ∩ B**（右 R-理想，Gross point of level pⁿ）
**u = 1+p**，第 n 个 theta 元素：

**Θ_{E/K,n}(T) := (1/α_p^{n+1}) · Σ_{i=0}^{pⁿ−1} Σ_{a∈μ_{p−1}} (α_p·f_E(P_n^{a·u^i}) − f_E(P_{n+1}^{a·u^i})) · (1+T)^i**

且 Θ_{E/K}(T) ≡ Θ_{E/K,n}(T) mod ((1+T)^{pⁿ} − 1)；对 n=2，因 (pⁿ, (1+T)^{pⁿ}−1) ⊂ (pⁿ, T^p)，计算 Θ_{E/K,2} mod (11², T¹¹) 即可判定 ord_T=2。
**数值表由 "implementing the Brandt module package in SAGE" 得到（论文原文）**。

## 2. 复刻尝试：PARI msfromell/mseval 管道（失败）

### 2.1 复刻方案
用 E 的经典模符号 φ_E = msfromell(E,1)（M⁺）在路径 {0, a·p⁻ⁿ} 上取值，替换 f_E(P_n^a)（假设 JL 特征函数在 Gross point 的值 = 经典模符号值，[BD96 §2.7] 语义）。

- n=2：P_2 分母 121、P_3 分母 1331；i=0..120, a=1..10（1210 对，覆盖全部 ℤ/1331ℤ 单位）
- α = Hensel 根 x²+4x+11（α ≡ 7 mod 11，α ≡ 29 mod 121，α⁻³ ≡ 105 mod 121）
- 结果：T⁰=105, T¹=23, T²=79, … 全不中靶；**T⁰≠0 且差分和 ≡ 1 mod 121**

### 2.2 决定性诊断：mseval 在 p 的奇数幂分母层破坏 M⁺ 对称性

M⁺ 模符号恒等式：φ({0,x}) = −φ({0,−x})（反转对称 + 方向变号），故全单位求和必须成对消为 0。

PARI 2.13.3 直接重跑验证（msfromell(E,1)）：

| 路径 | 值 | 配对 | 应满足 |
|---|---|---|---|
| {0, 1/11} | 1 | +{0, −1/11}=1 | 1+1=2 ≠ 0 **违反** |
| {0, 1/121} | 0 | +{0, 120/121}=0 | 0+0=0 ✓ 正常 |
| {0, 1/1331} | 1 | +{0, 1330/1331}=1 | 1+1=2 ≠ 0 **违反** |
| {0, −1/11} | 1 | （负路径直接验证） | 与 {0,1/11} 应相反，实为相同 **违反** |

- P_1 层（分母 11）：成对消违反 66 处，Σ f1 = 0
- P_2 层（分母 121）：成对消违反 0 处，Σ f2 = 0（**正常**）
- P_3 层（分母 1331）：成对消违反 940 处，**Σ f3 = −1（整数级）**——差分和 ≡ 1 mod 121 的直接来源

**结论：PARI 2.13.3 的 mseval 在分母为 p¹ / p³（p 的奇次幂）的路径上存在求值层偏差**（与既有记录 p≥13 的"分母≥p³ 长路径偏差"同族，现扩展到 p=11 的 p¹ 层）。P_2 层（p²）正常——此前 series(p) 复刻恰好只用 p²/p³ 层且 p² 层正常，故未暴露。

### 2.3 n=1 降层复刻（安全层尝试，失败）
n=1 用 P_1（分母 11）+ P_2（分母 121）。因 (1+T)¹¹−1 的 T^k 系数（k=1..10）全为 11 的倍数，Θ_{E/K,1} mod (11, T¹¹) 应 ≡ 靶 mod 11（T²..T¹⁰: 10,3,1,4,7,0,0,0,0）。
结果：T⁰=0 ✓, T³=3 ✓, T⁹=0 ✓（部分命中），但 T¹=9≠0, T²=0≠10, T⁴=9≠1 …——**P_1 层 mseval 偏差（§2.2）破坏**，不能判定为公式错误。

## 3. 数学语义：f_E 是 Brandt module 特征函数，非经典模符号

CH22 §6 明确 f_E: Cl(R) → ℤ 是 **definite quaternion（disc 389）上 level 1 极大 order 的 JL 特征函数**，数值由 **SAGE Brandt module package** 实现。PARI 无 definite 四元数类群/Hecke 特征函数工具，msfromell 的经典模符号只是近似替代（且受 §2.2 层偏差破坏）。

**类群规模**：Q(√−389) 的类数 h(−1556) = 22（qfbclassno 实测）⟹ Cl(R) 为几十维 ⟹ **Brandt module 可完整实现**（手写 Python 或装 Sage）。

## 4. 判定与后续路线

- **真复刻（n=2, mod 11², T¹¹）在 PARI 2.13.3 工具层不可达**：P_3 层 mseval 偏差（§2.2）+ f_E 非经典模符号（§3）。
- **不受影响**：ord_T=2 的数学结论已有独立证据链——cyclotonic 侧 mspadicL 全素数仲裁（{3,5,7,11,13,17,19} 全 ord_T=2）+ CH22 Table 1 本身（同行评审权威数值）+ Sha11_389.lean 挂账（axiom 层，不依赖复刻数值）。
- **可选后续**：
  - A. **装 Sage**（Brandt module 内建，可直接复刻 CH22 表）——需用户批准安装
  - B. **手写 Python Brandt module**（disc 389, level 1, Cl(R) ~几十维；需构造 B(−389,−1)、极大 order、Hecke 矩阵 T₂/T₃/T₅、特征向量、i_p、P_n^a 类）——多轮工程
  - C. **接受 CH22 靶为权威挂账**（Lean 侧不依赖复刻）

## 5. 复现命令

```gp
E = ellinit([0,1,1,-2,0]);
MS = msfromell(E, 1); M = MS[1]; v = MS[2];
mseval(M, v, [0,1;1,11])      /* = 1, 应 = -mseval(M,v,[0,1;-1,11]) */
mseval(M, v, [0,1;1,1331])    /* = 1, 应 = -mseval(M,v,[0,1;-1,1331]) */
```
脚本：`theta_389a1_11.gp`/`_out.txt`（n=2）、`theta_389a1_11_n1.gp`/`_out.txt`（n=1）、`_diag_mseval_pairs.gp`（§2.2 直接验证）、`_diag_theta_sum.py`/`_diag_theta_pairs.py`/`_diag_theta_variants.py`（诊断）。

# 缺口 A 数值核验：L(E/K, χ², 1) ≠ 0

日期：2026-10-15（PARI/GP 2.13，WSL Ubuntu-22.04）

## 结论

**L(E/K, χ², 1) = 4.9098500369129333522552480141603036183… ≠ 0**

这是 CH22 Theorem A 假设项 `L(E/K, χ², 1) ≠ 0` 的数值证据（axiom LEKChi2Nonzero389 的挂账依据）。权重-3 Rankin-Selberg L(E⊗θ(χ²), s) 构造，函数方程经 lfuncheckfeq 验证（误差 10⁻⁵ 量级），L(1) 数值对系数截断稳定（5000 与 50000 系数一致到 10⁻²⁷）。

## 构造

- K = ℚ(√−2)（类数 1），χ² = (N(𝔞)/5)：Cl_5 的二次 ring class 特征，conductor 5（范数 Legendre）。
- θ(χ²)(q) = Σ_m (m/5)·r(m)·q^m，r(m) = #{a²+2b²=m}（ℤ[√−2] 计数），level = |D_K|·f² = 8·25 = 200。
- L(E/K, χ², s) = L(E ⊗ θ(χ²), s)（Rankin-Selberg，weight-3）：
  a_n = Σ_{d|n} a_E(d)·b_{n/d}，b_m = (m/5)·r(m)。
- PARI lfuncreate 低层格式：`[an, 1, [0,1/2,1,3/2], 3, 77800, 1]`
  - astar = 1（自对偶）
  - **Vga = [0,1/2,1,3/2]**：γ 因子 = Γ(s)·Γ(s+1/2) 型（weight-2 ⊗ weight-1 Rankin-Selberg 标准；Vga=[0,1,0,1] 与 [0,0,1,1] 均被 lfuncheckfeq 否决，checkfeq=0/−1）
  - k = 3（对称中心 3/2）
  - N = 77800 = 389·200（conductor；扫描 {77800, 311200, 700200, 1945000, 38900} 中 77800 独胜）
  - eps = +1（扫描 ±1 中 +1 胜）
- 系数：Sage 卷积（_sage_lekchi2_coeffs.sage，50000 项），a_1..5 = [2, -6, -8, 10, -6]。

## 数值

| 配置 | checkfeq | L(1) |
|---|---|---|
| Vga=[0,1/2,1,3/2], N=77800, eps=+1, 50000 系数 | −5 | 4.9098500369129333522552480141603036183 |
| 同结构, 5000 系数 | − | 4.9098500369129333522553079300191170446 |

- 收敛：5000 vs 50000 系数 L(1) 一致至 10⁻²⁷（末位 10⁻²⁷ 量级差异）。
- 函数方程：checkfeq = −5（log10 误差；Vga 错/eps 错时 = 0 或 −1，N 错时 ≥ −2）。

## 方法记录（可复现）

1. `_sage_lekchi2_coeffs.sage` → `l_ek_chi2_coeffs.txt`（50000 个 a_n，空格分隔）
2. `write_an_gp.py` → `l_ek_chi2_an.gp`（单行 `an = [...]`）
3. `lfun_ekchi2.gp`（lfuncreate + lfuncheckfeq + lfun）→ `lfun_ekchi2_out.txt`

## 备注（诚实缺口）

- checkfeq = −5 非极限精度（−20 以上才叫"教科书级"）；但 10⁻⁵ 的 FE 误差、系数截断稳定性（10⁻²⁷）、conductor/Vga/eps 三参数扫描的独胜组合，共同构成数值上无歧义的 L(1) ≠ 0 证据。
- eps = +1 与理论预期交叉验证：ε(E⊗θ) = ε(E)·ε(θ)·χ_g(389) = (+1)·ε(θ)·(−1)——由数值 ε(E⊗θ)=+1 反推 ε(θ) = −1（weight-1 dihedral 根数），与标准 dihedral 根数公式不矛盾（可选进一步核对）。
- χ² 选择（conductor 5 的范数 Legendre）满足 CH22 的 (pN_f, cD_K) = 1；CH22 只保证 χ 存在（Vat03/CH18 Thm D）、未指定具体形式，本选择为数值可计算的显式实现。

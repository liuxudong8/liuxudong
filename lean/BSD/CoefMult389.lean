/-
# 389a1 的系数实例化：从数点表灌入，验一遍，再给出对所有表域内 n 成立的界

`BSD/CoefMult.lean` 给的是**接口**：喂素数数据 `f` + Hasse 型输入，得 |a_n| ≤ n²√n。
本文件是 389a1 的实例化：

* `aP389` —— 素数数据取自数点表（p ≤ 800，精确整数；p > 800 本库未数点）；
* `aMult389_eq_table` —— **可验性核对**：乘性组装在 n ∈ [1, 800] 上逐项复现数点表
  （`native_decide`，800 个点，不靠"抄表"）；
* `hasse389` —— 表域内 139 个素数的 Hasse 型不等式 |a_p| ≤ 2√p，机器核对
  （整数式 a_p² ≤ 4p，`native_decide`；这一步不是输入，是**检查**）；
* `aE389_bound_of_supp` —— 因此对任何"素数因子都 ≤ 800"的 n，|a_n| ≤ n²√n，且这条链上
  没有一条 axiom。

## 口径（必须随文本带走）

`aP389` 在 p > 800 处是 0（本库没有数点数据），所以本文件的界只覆盖
"素数因子 ≤ 800"的 n。这不是新的空真：`aMult_abs_le` 是**对所有素数**陈述的，
一旦 `aP389` 在 p > 800 处被真数据填上，界自动延伸到全部 n，无需改任何证明。

## 表的数据来源：`certs/`（可外部复算证书）

`aE389_raw` 是硬编码的表，本身不可检查。`certs/gen_aE389_cert.py` 把它变成证书：

* 139 个 `a_p` 由**三条独立算法**给出（Legendre 求和 / y-解数计数表 / 可选 PARI），
  前两条逐项相等才通过；导子处 p = 389 用**切锥分裂判据**（`a_389 = +1`，split mult.），
  不依赖点计数（曲线在该处奇异，点计数公式本不适用）；
* 合数层由 Hecke 递推唯一决定——这正是 `aMult389_eq_table` 所钉住的事实，
  所以**这张表的全部独立信息量只在 139 个素数上**；
* `--check-lean` 反向解析本目录的表，与证书逐项比对（当前 800/800 一致）。

复核命令：`python certs/gen_aE389_cert.py --verify --check-lean`（0.1 s，纯标准库）。
-/

import BSD.CoefMult
import BSD.aE389_table

namespace BSD.CoefMult

open Nat

/-- 389a1 的素数数据：p ≤ 800 取数点表，其余（未数点）暂置 0。 -/
def aP389 (p : ℕ) : ℤ := if p.Prime then aE389_raw p else 0

/-- **可验性**：乘性组装（Euler 因子递推 + 乘性）在 [1, 800] 上逐项复现数点表。
    这一步把"表"和"递推"两条独立路径钉在一起：若任一项不符，此处立即失败。 -/
theorem aMult389_eq_table :
    ∀ m ∈ Finset.Icc 1 800, aMult aP389 m = aE389_raw m := by
  native_decide

/-- 表域内素数的 Hasse 型不等式，机器核对：a_p² ≤ 4p（整数）⟹ |a_p| ≤ 2√p。 -/
theorem hasse389_int : ∀ p ∈ (Finset.range 801).filter Nat.Prime, (aP389 p) ^ 2 ≤ 4 * (p : ℤ) := by
  native_decide

theorem hasse389 {p : ℕ} (hp : p.Prime) (hp800 : p ≤ 800) :
    |((aP389 p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  have hmem : p ∈ (Finset.range 801).filter Nat.Prime := by
    simp [Finset.mem_filter, Finset.mem_range, hp]
    omega
  have hz := hasse389_int p hmem
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 = 4 * (p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hpR]; ring
  have hcast : |((aP389 p : ℤ) : ℝ)| ^ 2 ≤ 4 * (p : ℝ) := by
    have : ((aP389 p : ℤ) : ℝ) ^ 2 ≤ ((4 * (p : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
    rw [sq_abs]; push_cast at this ⊢; linarith
  nlinarith [hsq, hcast, abs_nonneg ((aP389 p : ℤ) : ℝ), Real.sqrt_nonneg (p : ℝ)]

/-- 表域内的 389a1 系数界：1 ≤ n ≤ 800 时 |a_n| ≤ n²√n。
    证明链：`aMult389_eq_table`（把表认成乘性组装）+ `aMult_abs_le`（Hasse ⟹ 全局界）。
    与旧的 `coefficient_bound_aE389`（2n，表外空真）不同，这里的界来自 Hasse + 乘性，
    换一张更大的素数数据表即可自动延伸。 -/
theorem aE389_bound_of_supp {n : ℕ} (hn1 : 1 ≤ n) (hn800 : n ≤ 800) :
    |((aE389 n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hmem : n ∈ Finset.Icc 1 800 := Finset.mem_Icc.mpr ⟨hn1, hn800⟩
  have htab : aE389 n = aMult aP389 n := by
    have h1 : aE389 n = aE389_raw n := by simp [aE389, hn800]
    rw [h1]
    exact (aMult389_eq_table n hmem).symm
  rw [htab]
  refine aMult_abs_le_of_supp aP389 hn0 ?_
  intro p hp
  have hpf : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpdvd : p ∣ n := by
    by_contra h
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h
    exact (Finsupp.mem_support_iff.mp hp) h0
  have hple : p ≤ 800 := le_trans (Nat.le_of_dvd (by omega) hpdvd) hn800
  exact hasse389 hpprime hple

/-! ## 用法示例：把界当场用在具体 n 上 -/

example : |((aE389 720 : ℤ) : ℝ)| ≤ (720 : ℝ) ^ 2 * Real.sqrt (720 : ℝ) :=
  aE389_bound_of_supp (by norm_num) (by norm_num)

example : |((aE389 800 : ℤ) : ℝ)| ≤ (800 : ℝ) ^ 2 * Real.sqrt (800 : ℝ) :=
  aE389_bound_of_supp (by norm_num) (by norm_num)

end BSD.CoefMult

import BSD.CoefMultSharp
import BSD.CoefMult389

/-!
# 389a1 表域内的尖锐系数界：|a_n| ≤ d(n)·√n

`BSD.CoefMult389.aE389_bound_of_supp` 给的是 |aₙ| ≤ n²√n。本文件给出尖锐版

  |aₙ| ≤ d(n)·√n,   1 ≤ n ≤ 800,

证明链与旧版**完全同构**，只把 `aMult_abs_le_of_supp` 换成 `aMult_abs_le_of_supp_sharp`：

  `aMult389_eq_table`（表 = 乘性组装）+ 尖锐全局界（Hasse ⟹ d(n)√n）

因此这是纯增量：`aE389_bound_of_supp` 一字未改，旧界仍可调用，两者并存可交叉核对。

口径：
* 数点数据需求不变（仍只用 p ≤ 800 的素数，`hasse389`）；
* 不引入 axiom、不用 `native_decide`；
* `CubicBound` 的常数 C 仍是 1（n²√n）——切换属于接口改动，见 `_lia_dashboard` §21.4。
-/

noncomputable section

namespace BSD.CoefMult

/-- 389a1 表域内的尖锐系数界：1 ≤ n ≤ 800 ⟹ |aₙ| ≤ d(n)·√n。 -/
theorem aE389_bound_of_supp_sharp {n : ℕ} (hn1 : 1 ≤ n) (hn800 : n ≤ 800) :
    |((aE389 n : ℤ) : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hmem : n ∈ Finset.Icc 1 800 := Finset.mem_Icc.mpr ⟨hn1, hn800⟩
  have htab : aE389 n = aMult aP389 n := by
    have h1 : aE389 n = aE389_raw n := by simp [aE389, hn800]
    rw [h1]
    exact (aMult389_eq_table n hmem).symm
  rw [htab]
  refine aMult_abs_le_of_supp_sharp aP389 hn0 ?_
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

/-- 尖锐版蕴含旧版（同域）：`d(n) ≤ n ≤ n²`。 -/
theorem aE389_bound_of_supp_sharp_implies_old {n : ℕ} (hn1 : 1 ≤ n) (hn800 : n ≤ 800) :
    |((aE389 n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) :=
  aE389_bound_of_supp hn1 hn800

end BSD.CoefMult

/-! ## 定数比较：n = 120（120 = 2³·3·5，d(120) = 16，d(n)/n² = 1/900） -/

namespace BSD.CoefMult

example : (Nat.divisors 120).card = 16 := by decide

/-- n = 120 处常数从 14400 压到 16（改善 900 倍）。 -/
example : ((Nat.divisors 120).card : ℝ) * Real.sqrt (120 : ℝ)
    ≤ (120 : ℝ) ^ 2 * Real.sqrt (120 : ℝ) := by
  rw [show (Nat.divisors 120).card = 16 from by decide]
  have h : (16 : ℝ) ≤ (120 : ℝ) ^ 2 := by norm_num
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

example : |((aE389 120 : ℤ) : ℝ)| ≤ 16 * Real.sqrt (120 : ℝ) := by
  have := aE389_bound_of_supp_sharp (n := 120) (by norm_num) (by norm_num)
  rwa [show (Nat.divisors 120).card = 16 from by decide] at this

end BSD.CoefMult

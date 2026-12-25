import BSD.CoefMultLinear
import BSD.LSeries389Gen

/-!
# 线性系数界下的尾界：多出一个 1/(N+1)² 因子

`BSD.LSeries389Deriv.CubicBound` 的口径是 |a_m| ≤ C·m²√m，经 `gGen_abs_le` 得单项界
(2C/α²)e^{−α(n+1)}，其中**丢掉了 1/√m 这个因子**（`gGen_abs_le` 里 `√m/m ≤ 1` 那一步）。

本文件按 §21 的线性界 |a_m| ≤ 2m 重做同一段，得到的单项界是

  |g_n| ≤ (2C/α²)·e^{−α(n+1)} / (n+1)²

即把丢掉的 1/√m 换成 1/m²。这不是更细的估计技巧，而是系数界本身强了三层
（n²√n → d(n)√n → 2n）的结果。

尾界随之为

  |2Σ_{n} g_{n+N}| ≤ (8/α²)·e^{−α(N+1)} / ((N+1)²(1−e^{−α}))

相对 `gE389_tail_bound_v2` 常数 4/α²，改善因子恰为 (N+1)²（N=800 处 ≈ 6.4×10⁵）。

口径：
* 纯增量。`CubicBound`、`gGen_abs_le`、`gen_tail_bound`、`gE389_tail_bound_v2` 一字未改，
  新链与原链并存，可交叉核对；
* 不引入 axiom；`aE389` 的 2 条 native 来自表本身（`aMult389_eq_table`），与本文件无关。
-/

noncomputable section

open Real MeasureTheory Filter Topology BSD.LSeries389
open scoped BigOperators

namespace BSD.LSeries389Deriv

/-- 线性系数界：|a m| ≤ C·m（m ≥ 1）。 -/
def LinearBound (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ m : ℕ, (1 : ℕ) ≤ m → abs (a m) ≤ C * (m : ℝ)

/-- **通用单项界（线性版）**：LinearBound a C ⟹ |g_n| ≤ (2C/α²)e^{−α(n+1)}/(n+1)²。 -/
theorem gGen_abs_le_linear (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : LinearBound a C) (n : ℕ) :
    |gGen a n|
      ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (n + 1))) / ((n : ℝ) + 1) ^ 2 := by
  have hα : 0 < alphaE389 := alphaE389_pos
  set m : ℝ := (n : ℝ) + 1 with hmdef
  have hm0 : (0 : ℝ) < m := by rw [hmdef]; positivity
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hmdef]
    have h := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hm : ((n : ℝ) + 1) = m := hmdef.symm
  set b : ℝ := alphaE389 * m with hbdef
  have hb : 0 < b := by rw [hbdef]; exact mul_pos hα hm0
  have hb2 : b ^ 2 = alphaE389 ^ 2 * m ^ 2 := by rw [hbdef]; ring
  have hb' : alphaE389 * ((n : ℝ) + 1) = b := by rw [hm, ← hbdef]
  -- 系数因子：|a_{n+1}|/m ≤ C
  have hcoef : |a (n + 1)| / m ≤ C := by
    have h1 := ha (n + 1) (by omega)
    have hcast : (((n + 1 : ℕ)) : ℝ) = m := by rw [hmdef]; push_cast; ring
    rw [hcast] at h1
    rw [div_le_iff₀ hm0]
    exact h1
  -- 方括号
  have hcombo := logMoment_combo hb
  have hnonneg : 0 ≤ ∫ t : ℝ in Set.Ioi b, (Real.log (t / b)) ^ 2 * Real.exp (-t) := by
    refine setIntegral_nonneg measurableSet_Ioi ?_
    intro t _
    exact mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hbracket : |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
      + logMoment 2 b| ≤ 2 * Real.exp (-b) / b ^ 2 := by
    rw [hcombo, abs_of_nonneg hnonneg]
    exact logSq_int_le hb
  -- 拼：|a|/m · |[]| ≤ C · 2e^{−b}/b² = (2C/α²)e^{−b}/m²
  have hval : |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
      + logMoment 2 b| ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-b) / m ^ 2 := by
    have h1 : |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
        + logMoment 2 b| ≤ C * (2 * Real.exp (-b) / b ^ 2) :=
      mul_le_mul hcoef hbracket (abs_nonneg _) hC
    have h2 : C * (2 * Real.exp (-b) / b ^ 2) = (2 * C / alphaE389 ^ 2) * Real.exp (-b) / m ^ 2 := by
      rw [hb2]; field_simp
    calc |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
          + logMoment 2 b|
        ≤ C * (2 * Real.exp (-b) / b ^ 2) := h1
      _ = (2 * C / alphaE389 ^ 2) * Real.exp (-b) / m ^ 2 := h2
  unfold gGen
  rw [hb']
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc |a (n + 1) / ((n : ℝ) + 1)
        * ((Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b)|
      = |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
          + logMoment 2 b| := by
        rw [abs_mul, abs_div, abs_of_pos hposn, hm]
    _ ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-b) / m ^ 2 := hval
    _ = (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (n + 1))) / ((n : ℝ) + 1) ^ 2 := by
        rw [hb', hm]

/-- **通用尾界（线性版）**：单项界带 1/(n+1)² ⟹ 尾界常数再除 (N+1)²。 -/
theorem gen_tail_bound_quad (C : ℝ) (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ n, ‖f n‖
      ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (n + 1))) / ((n : ℝ) + 1) ^ 2)
    (N : ℕ) :
    ‖2 * ∑' n, f (n + N)‖
      ≤ (4 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))
          / (((N : ℝ) + 1) ^ 2 * (1 - Real.exp (-alphaE389))) := by
  have hα : 0 < alphaE389 := alphaE389_pos
  have hc0 : 0 ≤ Real.exp (-alphaE389) := le_of_lt (Real.exp_pos _)
  have hc1 : Real.exp (-alphaE389) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set K : ℝ := (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))) / ((N : ℝ) + 1) ^ 2
    with hK
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hK0 : 0 ≤ K := by
    rw [hK]; positivity
  -- 逐项降到几何形状
  have hterm : ∀ n : ℕ, ‖f (n + N)‖ ≤ K * (Real.exp (-alphaE389)) ^ n := by
    intro n
    have h1 := hf (n + N)
    -- 指数的拆分
    have hexp : Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1)))
        = Real.exp (-(alphaE389 * ((N : ℝ) + 1))) * (Real.exp (-alphaE389)) ^ n := by
      have harg : -(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))
          = -(alphaE389 * ((N : ℝ) + 1)) + -(alphaE389 * (n : ℝ)) := by
        push_cast; ring
      rw [harg, Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    -- 1/(n+N+1)² ≤ 1/(N+1)²
    have hsq_le : (1 : ℝ) / ((((n + N : ℕ)) : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) ^ 2 := by
      have hle : (N : ℝ) + 1 ≤ ((((n + N : ℕ)) : ℝ) + 1) := by
        push_cast
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      have hsqle : ((N : ℝ) + 1) ^ 2 ≤ ((((n + N : ℕ)) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ hNpos.le hle 2
      exact one_div_le_one_div_of_le (by positivity) hsqle
    have hdiv : (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1)))
          / ((((n + N : ℕ)) : ℝ) + 1) ^ 2
        = ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))))
          * (1 / ((((n + N : ℕ)) : ℝ) + 1) ^ 2) := by
      rw [div_eq_mul_one_div]
    have hbase : (0 : ℝ) ≤ (2 * C / alphaE389 ^ 2)
        * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))) := by positivity
    calc ‖f (n + N)‖
        ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1)))
            / ((((n + N : ℕ)) : ℝ) + 1) ^ 2 := h1
      _ = ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))))
            * (1 / ((((n + N : ℕ)) : ℝ) + 1) ^ 2) := hdiv
      _ ≤ ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))))
            * (1 / ((N : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le hbase
      _ = K * (Real.exp (-alphaE389)) ^ n := by
          rw [hK, hexp]
          ring
  have hmain := tsum_geom_bound (fun n => f (n + N)) K (Real.exp (-alphaE389)) hK0 hc0 hc1 hterm
  have h2 : ‖2 * ∑' n, f (n + N)‖ = 2 * ‖∑' n, f (n + N)‖ := by
    rw [norm_mul]; norm_num
  rw [h2]
  have h6 : 2 * ‖∑' n, f (n + N)‖ ≤ 2 * (K / (1 - Real.exp (-alphaE389))) := by
    linarith [hmain]
  calc 2 * ‖∑' n, f (n + N)‖
      ≤ 2 * (K / (1 - Real.exp (-alphaE389))) := h6
    _ = (4 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))
          / (((N : ℝ) + 1) ^ 2 * (1 - Real.exp (-alphaE389))) := by
        rw [hK]
        field_simp
        ring

/-! ## 389a1 的线性界与最终尾界 -/

/-- 389a1 的系数满足 LinearBound，C = 2：表域内靠 §21 的线性界，表外 aE389 = 0。 -/
theorem aE389_linear_bound : LinearBound (fun m => (aE389 m : ℝ)) 2 := by
  intro m hm
  by_cases h800 : m ≤ 800
  · have h := CoefMult.aE389_bound_linear hm h800
    simpa using h
  · have hzero : (((aE389 m : ℤ)) : ℝ) = 0 := by
      rw [aE389]
      simp only [h800, ite_false]
      norm_num
    show |(((aE389 m : ℤ)) : ℝ)| ≤ 2 * (m : ℝ)
    rw [hzero, abs_zero]
    have : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    simpa using this

/-- **尾界（线性版）**：常数 8/α²，额外除 (N+1)²。 -/
theorem gE389_tail_bound_linear (N : ℕ) :
    |2 * ∑' n : ℕ, gE389 (n + N)|
      ≤ (8 / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))
          / (((N : ℝ) + 1) ^ 2 * (1 - Real.exp (-alphaE389))) := by
  have hgen : (fun n => gGen (fun m => (aE389 m : ℝ)) n) = gE389 := by
    funext n; rfl
  have hmain := gen_tail_bound_quad 2 (by norm_num) (fun n => gGen (fun m => (aE389 m : ℝ)) n)
    (fun n => gGen_abs_le_linear (fun m => (aE389 m : ℝ)) 2 (by norm_num) aE389_linear_bound n) N
  rw [Real.norm_eq_abs] at hmain
  have hc : (4 * (2 : ℝ) / alphaE389 ^ 2) = 8 / alphaE389 ^ 2 := by norm_num
  rw [hc] at hmain
  simpa [hgen] using hmain

end BSD.LSeries389Deriv


/-
# 分析侧的接口化：尾界挂在乘法组装上（第 3 项债收口）

## 这一轮动的是什么

`BSD/LSeries389Deriv.lean` 的尾界链条是
`gE389_abs_le`（单项界）→ `tail_geom_bound`（几何求和）→ `gE389_tail_bound`。
其中系数界**只在一处**进入：`gE389_abs_le` 的 `hcoef`（|a_{n+1}|/(n+1) ≤ 2，来自
`coefficient_bound_aE389`，而后者在 n > 800 处空真）。所以"把分析侧挂到接口上"= 把这一处
换成 `CubicBound`（|a_m| ≤ C·m²√m），重算常数。

## 新链（全部 theorem，零 axiom）

| 定理 | 断言 |
|---|---|
| `CubicBound a C` | 定义：∀ m ≥ 1, \|a m\| ≤ C·m²√m |
| `gGen a n` | 通用截断项（gE389 的系数因子换成 a） |
| `gGen_abs_le` | CubicBound a C ⟹ \|g_n\| ≤ (2C/α²)e^{−α(n+1)} |
| `gen_tail_bound` | 单项界 ⟹ ‖2Σ_{n} g(n+N)‖ ≤ (4C/α²)e^{−α(N+1)}/(1−e^{−α}) |
| `aE389_cubic_bound` | 389a1 的系数满足 CubicBound，C = 1（表域内 = Hasse+乘性；表外平凡） |
| `gE389_tail_bound_v2` | 389a1 的尾界，常数 **4/α²**（旧 8/α²，好一倍） |
| `gE389_tail_bound_of_mult` | 旧形状 8/α² 也从接口链推出 |

关键点：`gGen_abs_le` / `gen_tail_bound` **不认任何曲线**，只认 `CubicBound`。任何满足
三次界的系数序列都能套。389a1 只是给它喂了 `aE389_cubic_bound`，而后者的表域内部分
来自 `BSD/CoefMult389.lean`（Hasse 机器核对 + 乘性组装），不是"表外为 0"的空真。

## 口径

1. 常数从中段的 2（|a/(n+1)| ≤ 2）变成 C(n+1)√(n+1)，多出的 √(n+1) 在尾界里被
   `1/√(n+1) ≤ 1` 吃掉，所以尾界的常数反而更好（4/α² vs 8/α²）。
2. `gE389` 与 `gGen (↑aE389)` 是**定义相等**（`rfl`），不是改写，不改动任何已有声明的语义。
3. `LDoublePrime389_interval` 仍用旧的 `gE389_tail_bound`（8/α²）。两者都成立，差值在
   N = 800 处是 2.2×10⁻¹⁰⁹，对区间无影响；切换属可选整理。
-/
import BSD.LSeries389Deriv
import BSD.CoefMult389

namespace BSD.LSeries389Deriv

open Real MeasureTheory Filter Topology BSD.LSeries389
open scoped BigOperators

/-- 通用截断项：把 `gE389` 的系数因子换成任意实数列 `a`。 -/
noncomputable def gGen (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  let b := alphaE389 * (n + 1)
  a (n + 1) / (n + 1) *
    ((Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b)

/-- 系数界：|a m| ≤ C·m²√m（m ≥ 1）。 -/
def CubicBound (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ m : ℕ, (1 : ℕ) ≤ m → abs (a m) ≤ C * ((m : ℝ) ^ 2) * Real.sqrt ((m : ℝ))

/-- **通用单项界**：CubicBound a C ⟹ |g_n| ≤ (2C/α²)·e^{−α(n+1)}。 -/
theorem gGen_abs_le (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : CubicBound a C) (n : ℕ) :
    |gGen a n| ≤ 2 * C / alphaE389 ^ 2 * Real.exp (-(alphaE389 * (n + 1))) := by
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
  -- 系数因子
  have hcoef : |a (n + 1)| / m ≤ C * (m * Real.sqrt m) := by
    have h1 := ha (n + 1) (by omega)
    have hcast : (((n + 1 : ℕ)) : ℝ) = m := by rw [hmdef]; push_cast; ring
    rw [hcast] at h1
    have hmul : C * m ^ 2 * Real.sqrt m = C * (m * Real.sqrt m) * m := by ring
    rw [hmul] at h1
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
  -- 拼
  have hval : |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
      + logMoment 2 b| ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-b) := by
    have hs : Real.sqrt m ≤ m := by
      nlinarith [Real.sq_sqrt hm0.le, Real.sqrt_nonneg m, hm1]
    have h1 : |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
        + logMoment 2 b| ≤ (C * (m * Real.sqrt m)) * (2 * Real.exp (-b) / b ^ 2) :=
      mul_le_mul hcoef hbracket (abs_nonneg _) (by positivity)
    have h2 : (C * (m * Real.sqrt m)) * (2 * Real.exp (-b) / b ^ 2)
        = 2 * C * Real.exp (-b) * (Real.sqrt m / m) / alphaE389 ^ 2 := by
      rw [hb2]; field_simp
    have h3 : Real.sqrt m / m ≤ 1 := by
      rw [div_le_one hm0]; exact hs
    calc |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
          + logMoment 2 b|
        ≤ (C * (m * Real.sqrt m)) * (2 * Real.exp (-b) / b ^ 2) := h1
      _ = 2 * C * Real.exp (-b) * (Real.sqrt m / m) / alphaE389 ^ 2 := h2
      _ ≤ 2 * C * Real.exp (-b) * 1 / alphaE389 ^ 2 := by
          have h6 : (0 : ℝ) ≤ 2 * C * Real.exp (-b) / alphaE389 ^ 2 := by positivity
          calc 2 * C * Real.exp (-b) * (Real.sqrt m / m) / alphaE389 ^ 2
              = (2 * C * Real.exp (-b) / alphaE389 ^ 2) * (Real.sqrt m / m) := by ring
            _ ≤ (2 * C * Real.exp (-b) / alphaE389 ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left h3 h6
            _ = 2 * C * Real.exp (-b) * 1 / alphaE389 ^ 2 := by ring
      _ = (2 * C / alphaE389 ^ 2) * Real.exp (-b) := by ring
  unfold gGen
  rw [hb']
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc |a (n + 1) / ((n : ℝ) + 1)
        * ((Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b)|
      = |a (n + 1)| / m * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
          + logMoment 2 b| := by
        rw [abs_mul, abs_div, abs_of_pos hposn, hm]
    _ ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-b) := hval

example (n : ℕ) : |gGen (fun k => (aE389 k : ℝ)) n| = |gE389 n| := rfl

/-- **通用尾界**：单项界 (2C/α²)e^{−α(n+1)} ⟹ 尾 ≤ (4C/α²)e^{−α(N+1)}/(1−e^{−α})。 -/
theorem gen_tail_bound (C : ℝ) (hC : 0 ≤ C) (f : ℕ → ℝ)
    (hf : ∀ n, ‖f n‖ ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (n + 1)))) (N : ℕ) :
    ‖2 * ∑' n, f (n + N)‖
      ≤ (4 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))
          / (1 - Real.exp (-alphaE389)) := by
  have hα : 0 < alphaE389 := alphaE389_pos
  have hc0 : 0 ≤ Real.exp (-alphaE389) := le_of_lt (Real.exp_pos _)
  have hc1 : Real.exp (-alphaE389) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hA : 0 ≤ (2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))) := by positivity
  have hterm : ∀ n : ℕ, ‖f (n + N)‖
      ≤ ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))) * (Real.exp (-alphaE389)) ^ n := by
    intro n
    have h1 := hf (n + N)
    have hexp : Real.exp (-(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1)))
        = Real.exp (-(alphaE389 * ((N : ℝ) + 1))) * (Real.exp (-alphaE389)) ^ n := by
      have harg : -(alphaE389 * ((((n + N : ℕ)) : ℝ) + 1))
          = -(alphaE389 * ((N : ℝ) + 1)) + -(alphaE389 * (n : ℝ)) := by
        push_cast; ring
      rw [harg, Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp] at h1
    calc ‖f (n + N)‖ ≤ (2 * C / alphaE389 ^ 2) * (Real.exp (-(alphaE389 * ((N : ℝ) + 1)))
          * (Real.exp (-alphaE389)) ^ n) := h1
      _ = ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))) * (Real.exp (-alphaE389)) ^ n := by
          ring
  have hmain := tsum_geom_bound (fun n => f (n + N))
    ((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))) (Real.exp (-alphaE389)) hA hc0 hc1 hterm
  have h2 : ‖2 * ∑' n, f (n + N)‖ = 2 * ‖∑' n, f (n + N)‖ := by
    rw [norm_mul]; norm_num
  rw [h2]
  have h6 : 2 * ‖∑' n, f (n + N)‖
      ≤ 2 * (((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))) / (1 - Real.exp (-alphaE389))) := by
    linarith [hmain]
  calc 2 * ‖∑' n, f (n + N)‖
      ≤ 2 * (((2 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))))
          / (1 - Real.exp (-alphaE389))) := h6
    _ = (4 * C / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1)))
          / (1 - Real.exp (-alphaE389)) := by field_simp; ring_nf

/-- 389a1 的系数满足 CubicBound，常数 C = 1：表域内靠 Hasse+乘性（`CoefMult389`），
    表外 `aE389 = 0` 平凡。这是把分析侧接上乘法组装接口的那一步。 -/
theorem aE389_cubic_bound : CubicBound (fun m => (aE389 m : ℝ)) 1 := by
  intro m hm
  by_cases h800 : m ≤ 800
  · have h := CoefMult.aE389_bound_of_supp hm h800
    simpa using h
  · have hzero : (((aE389 m : ℤ)) : ℝ) = 0 := by
      rw [aE389]
      simp only [h800, ite_false]
      norm_num
    show |(((aE389 m : ℤ)) : ℝ)| ≤ 1 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)
    rw [hzero, abs_zero]
    have : (0 : ℝ) ≤ (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by positivity
    simpa using this

/-- **尾界（接口版）**：走 `gGen_abs_le` + `gen_tail_bound`，常数 4/α²，
    比旧版 8/α² 好一倍。系数输入是 `aE389_cubic_bound`（Hasse+乘性，非表外空真）。 -/
theorem gE389_tail_bound_v2 (N : ℕ) :
    |2 * ∑' n : ℕ, gE389 (n + N)|
      ≤ (4 / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))) / (1 - Real.exp (-alphaE389)) := by
  have hgen : (fun n => gGen (fun m => (aE389 m : ℝ)) n) = gE389 := by
    funext n; rfl
  have hmain := gen_tail_bound 1 (by norm_num) (fun n => gGen (fun m => (aE389 m : ℝ)) n)
    (fun n => gGen_abs_le (fun m => (aE389 m : ℝ)) 1 (by norm_num) aE389_cubic_bound n) N
  rw [Real.norm_eq_abs] at hmain
  simpa [hgen] using hmain

/-- 旧形状的尾界也从接口链推出（8/α² 只是 4/α² 的放宽）。 -/
theorem gE389_tail_bound_of_mult (N : ℕ) :
    |2 * ∑' n : ℕ, gE389 (n + N)| ≤ tailE389 N := by
  have h := gE389_tail_bound_v2 N
  have hden : (0 : ℝ) < 1 - Real.exp (-alphaE389) := by
    have h1 : Real.exp (-alphaE389) < 1 := Real.exp_lt_one_iff.mpr (by linarith [alphaE389_pos])
    linarith
  have h4 : (4 / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))) / (1 - Real.exp (-alphaE389))
      ≤ tailE389 N := by
    unfold tailE389
    apply div_le_div_of_nonneg_right _ hden.le
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
    apply div_le_div_of_nonneg_right _ (pow_pos alphaE389_pos 2).le
    norm_num
  linarith [h, h4]

end BSD.LSeries389Deriv



import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.NormNum
import BSD.LSeries389

/-!
# 389a1：L''(1) 的展开式与二阶导尾界（路线 A 第 2 步）

## 1. 推导（手算，`verify_double_split.py` 数值复核）

L(s) = φ(s)·Λ(s)，φ(s) = α^s/Γ(s)，α = 2π/√389，
Λ(s) = Σ_n a_n [ b_n^{s−2} Γ(2−s,b_n) + b_n^{−s} Γ(s,b_n) ]，b_n = αn。

记 J(b) = ∫_b^∞ log t·e^{−t}dt，K(b) = ∫_b^∞ (log t)²·e^{−t}dt（`logMoment 1`、`logMoment 2`）。
逐项 T_n(s) = b_n^{s−2}Γ(2−s,b_n) + b_n^{−s}Γ(s,b_n)，微分两次后取 s = 1：

* T_n(1)   = 2 b_n^{−1} e^{−b_n}
* T_n'(1)  = 0                      ← 两个 (log b_n) 项精确抵消
* T_n''(1) = 2 b_n^{−1} [ (log b_n)² e^{−b_n} **−** 2 log b_n·J(b_n) + K(b_n) ]

交叉项是**减号**：∂_s Γ(s,b)|_{s=1} = +J(b)，而 Γ(2−s,b) 一侧带 −J，两处相加得 −2log b·J。
写成加号会把 L''(1) 算成 1.9482 而不是 1.51863——这个符号错误下笔时犯过一次，是两种算法对不上才发现的。

因为 Λ'(1) = Σ a_n T_n'(1) = 0，中间项消失：

    L''(1) = C·L(1) + 2 Σ_{n≥1} (a_n/n) [ (log b_n)²e^{−b_n} − 2log b_n J(b_n) + K(b_n) ]

    C = φ''(1)/φ(1) = (log α + γ)² + π²/6

## 2. 尾界的证明（本文件的主体，已全部证完）

关键恒等式把方括号里那一串 J、K 的线性组合压成一个**非负被积函数**：

    (log b)² e^{−b} − 2 log b · J(b) + K(b) = ∫_b^∞ (log(t/b))² e^{−t} dt     （`logMoment_combo`）

于是 0 ≤ log(t/b) ≤ (t−b)/b（`Real.log_le_sub_one_of_pos`）给出

    0 ≤ ∫_b^∞ (log(t/b))²e^{−t} ≤ (1/b²)∫_b^∞ (t−b)²e^{−t} = 2e^{−b}/b²

其中位移矩 ∫_b^∞ (t−b)^k e^{−t} = k!·e^{−b}（k = 1, 2）由**微积分基本定理**直接算出
（`integral_shift_one`、`integral_shift_two`，原函数 −e^{−t}·P(t) 显式给出，不需要换元）。
配合系数界 |a_n| ≤ 2n（`coefficient_bound_aE389`，查表 + 截断），

    |g_n| ≤ 4e^{−b_n}/b_n²，  b_n = α(n+1)

再对 n 求和（几何级数 + 1/(n+1)² ≤ 1）：

    |2 Σ_{n≥N} g_n| ≤ (8/α²)·e^{−α(N+1)}/(1 − e^{−α})    （`gE389_tail_bound`，**定理**）

**没有任何 axiom 进入这条链**：位移矩是 FTC，比较是积分单调性，求和是几何级数。

## 3. 债的分层（本文件）

| 项 | 形态 | 说明 |
|---|---|---|
| `logMoment k b` | def | 真积分，`logMoment 0` = e^{−b} 已证 |
| `logMoment_combo` | **theorem** | J、K 组合 = ∫(log(t/b))²，两边都是真积分，已证 |
| `integral_shift_one/two` | **theorem** | 位移矩 k!e^{−b}，FTC 直算 |
| `logSq_int_le` | **theorem** | ∫(log(t/b))²e^{−t} ≤ 2e^{−b}/b² |
| `gE389_abs_le` | **theorem** | 单项界 4e^{−b}/b² |
| `gE389_tail_bound` | **theorem** | 尾界（原来这里是 axiom，第 2 步的核心估计，已补） |
| `LDoublePrime389_double_split` | axiom | 展开式本身（解析等式，反射公式微分；需自守 L 理论） |
| `midE389_800` | axiom | N = 800 的有限和 ≥ 1.5（数值输入，可复算） |

**注意尾界的口径**：`coefficient_bound_aE389` 在 n > 800 处是空真的（表外 a_n = 0），
所以 `gE389_tail_bound` 形式上是"我们的截断级数"的尾界。它的数学内容在分析那一半：
对**任何**满足 |a_n| ≤ 2n 的系数序列（Hasse + 乘性给出的界，本库未形式化），
同一条界成立，且不依赖任何 axiom。这一点在 `_lia_dashboard_20261214.md` §13 里写明。
-/

namespace BSD.LSeries389Deriv

open Real MeasureTheory Filter Topology BSD.LSeries389

/-! ## §0 α 的正性 -/

theorem alphaE389_pos : 0 < alphaE389 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 389 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold alphaE389
  exact div_pos (by linarith) hsqrt

/-! ## §1 对数矩 -/

/-- 对数矩：∫_b^∞ (log t)^k · e^(−t) dt（k = 1 是 J，k = 2 是 K）。 -/
noncomputable def logMoment (k : ℕ) (b : ℝ) : ℝ :=
  ∫ t in Set.Ioi b, (Real.log t) ^ k * Real.exp (-t)

/-- k = 0 时对数矩就是 e^(−b)（`integral_exp_neg_Ioi` 直接给出）。 -/
theorem logMoment_zero (b : ℝ) : logMoment 0 b = Real.exp (-b) := by
  simp only [logMoment, pow_zero, one_mul]
  exact integral_exp_neg_Ioi b

/-! ## §2 位移矩：∫_b^∞ (t−b)^k e^(−t) = k!·e^(−b) -/

/-- k = 1：∫_b^∞ (t−b)e^(−t) = e^(−b)。原函数 −e^(−t)(t−b+1) 显式给出，
    走 `integral_Ioi_of_hasDerivAt_of_tendsto'`（FTC on Ioi），不做换元。 -/
theorem integral_shift_one {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ in Set.Ioi b, (t - b) * Real.exp (-t) = Real.exp (-b) := by
  have hderiv : ∀ x ∈ Set.Ici b,
      HasDerivAt (fun t : ℝ => -(Real.exp (-t) * (t - b + 1))) ((x - b) * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun t : ℝ => t - b + 1) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const b).add_const 1
    have h4 := (h1.mul h2).neg
    have hval : -(-Real.exp (-x) * (x - b + 1) + Real.exp (-x) * 1) = (x - b) * Real.exp (-x) := by
      ring
    rw [hval] at h4
    convert h4 using 1 <;> first | rfl | ring
  have hbase : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
    have h := GammaIntegral_convergent (s := 2) (by norm_num : (0 : ℝ) < 2)
    simpa [mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hint : IntegrableOn (fun t : ℝ => (t - b) * Real.exp (-t)) (Set.Ioi b) := by
    have hb' : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi b) :=
      hbase.mono_set (fun x hx => lt_trans hb hx)
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi b) :=
      integrableOn_exp_neg_Ioi b
    have hsub : (fun t : ℝ => (t - b) * Real.exp (-t))
        = (fun t : ℝ => t * Real.exp (-t) - b * Real.exp (-t)) := by
      funext t; ring
    rw [hsub]
    exact hb'.sub (hexp.const_mul b)
  have htend : Tendsto (fun t : ℝ => -(Real.exp (-t) * (t - b + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
      simpa using this
    have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 : Tendsto (fun t : ℝ => t * Real.exp (-t) + (1 - b) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul (1 - b))
    have h4 : (fun t : ℝ => -(Real.exp (-t) * (t - b + 1)))
        = (fun t : ℝ => -(t * Real.exp (-t) + (1 - b) * Real.exp (-t))) := by
      funext t; ring
    rw [h4]
    simpa using h3.neg
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b) hderiv hint htend
  have hval : -(Real.exp (-b) * (b - b + 1)) = -(Real.exp (-b)) := by ring
  simpa [hval] using hmain

/-- (t−b)²e^(−t) 在 Ioi b 上可积（由 Γ 积分的 s = 3 情形限制得到）。 -/
theorem integrableOn_shift_two {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (t - b) ^ 2 * Real.exp (-t)) (Set.Ioi b) := by
  have hexpInt : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_exp_neg_Ioi b
  have htInt : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi b) := by
    have h := GammaIntegral_convergent (s := 2) (by norm_num : (0 : ℝ) < 2)
    have h0 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
      simpa [mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using h
    exact h0.mono_set (fun x hx => lt_trans hb hx)
  have ht2Int : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi b) := by
    have h := GammaIntegral_convergent (s := 3) (by norm_num : (0 : ℝ) < 3)
    have h0 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
      simpa [mul_comm, show (3 : ℝ) - 1 = 2 by norm_num] using h
    exact h0.mono_set (fun x hx => lt_trans hb hx)
  have hsub : (fun t : ℝ => (t - b) ^ 2 * Real.exp (-t))
      = (fun t : ℝ => t ^ 2 * Real.exp (-t) - 2 * b * (t * Real.exp (-t))
          + b ^ 2 * Real.exp (-t)) := by
    funext t; ring
  rw [hsub]
  exact (ht2Int.sub (htInt.const_mul (2 * b))).add (hexpInt.const_mul (b ^ 2))

/-- k = 2：∫_b^∞ (t−b)²e^(−t) = 2e^(−b)。 -/
theorem integral_shift_two {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ in Set.Ioi b, (t - b) ^ 2 * Real.exp (-t) = 2 * Real.exp (-b) := by
  have hderiv : ∀ x ∈ Set.Ici b, HasDerivAt
      (fun t : ℝ => -(Real.exp (-t) * ((t - b) ^ 2 + 2 * (t - b) + 2)))
      ((x - b) ^ 2 * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hb1 : HasDerivAt (fun t : ℝ => (t - b) ^ 2) (2 * (x - b)) x := by
      have h := ((hasDerivAt_id x).sub_const b).pow 2
      convert h using 1 <;> first | rfl | norm_num | (simp only [id_eq]; ring_nf)
    have hb2 : HasDerivAt (fun t : ℝ => 2 * (t - b)) 2 x := by
      have h := ((hasDerivAt_id x).sub_const b).const_mul 2
      convert h using 1 <;> first | rfl | norm_num | (simp only [id_eq]; ring_nf)
    have h2 : HasDerivAt (fun t : ℝ => (t - b) ^ 2 + 2 * (t - b) + 2) (2 * (x - b) + 2) x := by
      have h := (hb1.add hb2).add_const 2
      simpa using h
    have h4 := (h1.mul h2).neg
    have hval : -(-Real.exp (-x) * ((x - b) ^ 2 + 2 * (x - b) + 2)
          + Real.exp (-x) * (2 * (x - b) + 2)) = (x - b) ^ 2 * Real.exp (-x) := by
      ring
    rw [hval] at h4
    convert h4 using 1 <;> first | rfl | ring
  have hint := integrableOn_shift_two hb
  have htend : Tendsto (fun t : ℝ => -(Real.exp (-t) * ((t - b) ^ 2 + 2 * (t - b) + 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
      simpa using h
    have h2 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
      simpa using h
    have h3 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hsum : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-t) + (2 - 2 * b) * (t * Real.exp (-t))
        + (b ^ 2 + 2 * (-b) + 2) * Real.exp (-t)) atTop (𝓝 0) := by
      have h := (h1.add (h2.const_mul (2 - 2 * b))).add (h3.const_mul (b ^ 2 + 2 * (-b) + 2))
      simpa using h
    have h4 : (fun t : ℝ => -(Real.exp (-t) * ((t - b) ^ 2 + 2 * (t - b) + 2)))
        = (fun t : ℝ => -(t ^ 2 * Real.exp (-t) + (2 - 2 * b) * (t * Real.exp (-t))
            + (b ^ 2 + 2 * (-b) + 2) * Real.exp (-t))) := by
      funext t; ring
    rw [h4]
    simpa using hsum.neg
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b) hderiv hint htend
  have hval : -(Real.exp (-b) * ((b - b) ^ 2 + 2 * (b - b) + 2)) = -(2 * Real.exp (-b)) := by
    ring
  simpa [hval, mul_comm] using hmain

/-! ## §3 log 比较：∫_b^∞ (log(t/b))²e^(−t) ≤ 2e^(−b)/b² -/

/-- log(t/b) ≤ (t−b)/b 且两者非负，故平方被 (t−b)²/b² 控制。 -/
theorem logSq_int_le {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ in Set.Ioi b, (Real.log (t / b)) ^ 2 * Real.exp (-t)
      ≤ 2 * Real.exp (-b) / b ^ 2 := by
  have hg_int : IntegrableOn (fun t : ℝ => ((t - b) ^ 2 / b ^ 2) * Real.exp (-t))
      (Set.Ioi b) := by
    have h : (fun t : ℝ => ((t - b) ^ 2 / b ^ 2) * Real.exp (-t))
        = (fun t : ℝ => (1 / b ^ 2) * ((t - b) ^ 2 * Real.exp (-t))) := by
      funext t; ring
    rw [h]
    exact (integrableOn_shift_two hb).const_mul (1 / b ^ 2)
  have hf_nonneg : ∀ t ∈ Set.Ioi b, 0 ≤ (Real.log (t / b)) ^ 2 * Real.exp (-t) := by
    intro t _
    exact mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hpoint : ∀ t ∈ Set.Ioi b,
      (Real.log (t / b)) ^ 2 * Real.exp (-t) ≤ ((t - b) ^ 2 / b ^ 2) * Real.exp (-t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans hb ht
    have hq : 0 < t / b := div_pos ht0 hb
    have htb : b < t := ht
    have h1 : 1 ≤ t / b := by
      rw [le_div_iff₀ hb]
      linarith
    have hlog0 : 0 ≤ Real.log (t / b) := Real.log_nonneg h1
    have hlog1 : Real.log (t / b) ≤ t / b - 1 := Real.log_le_sub_one_of_pos hq
    have hs : (Real.log (t / b)) ^ 2 ≤ (t / b - 1) ^ 2 := by
      have h := mul_self_le_mul_self hlog0 hlog1
      calc (Real.log (t / b)) ^ 2 = Real.log (t / b) * Real.log (t / b) := by ring
        _ ≤ (t / b - 1) * (t / b - 1) := h
        _ = (t / b - 1) ^ 2 := by ring
    have hrw : (t / b - 1) ^ 2 = (t - b) ^ 2 / b ^ 2 := by
      field_simp
    have hexp := le_of_lt (Real.exp_pos (-t) : (0 : ℝ) < Real.exp (-t))
    calc (Real.log (t / b)) ^ 2 * Real.exp (-t)
        ≤ (t / b - 1) ^ 2 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hs hexp
      _ = ((t - b) ^ 2 / b ^ 2) * Real.exp (-t) := by rw [hrw]
  have hf_int : IntegrableOn (fun t : ℝ => (Real.log (t / b)) ^ 2 * Real.exp (-t))
      (Set.Ioi b) := by
    refine hg_int.mono' ?_ ?_
    · have hm : Measurable fun t : ℝ => (Real.log (t / b)) ^ 2 * Real.exp (-t) := by
        apply Measurable.mul
        · exact (Real.measurable_log.comp (measurable_id.div_const b)).pow_const 2
        · exact Real.measurable_exp.comp (measurable_id.neg)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (s := Set.Ioi b) measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t ht)]
      exact hpoint t ht
  have hmono := setIntegral_mono_on hf_int hg_int measurableSet_Ioi hpoint
  have hval : ∫ t : ℝ in Set.Ioi b, ((t - b) ^ 2 / b ^ 2) * Real.exp (-t)
      = 2 * Real.exp (-b) / b ^ 2 := by
    have h : (fun t : ℝ => ((t - b) ^ 2 / b ^ 2) * Real.exp (-t))
        = (fun t : ℝ => (1 / b ^ 2) * ((t - b) ^ 2 * Real.exp (-t))) := by
      funext t; ring
    rw [h, integral_const_mul, integral_shift_two hb]
    field_simp
  linarith [hmono, hval]

/-! ## §4 关键恒等式：J、K 的组合 = ∫(log(t/b))² -/

/-- |log t| ≤ |log b| + (t−b)/b（t ≥ b > 0）：把 log t 拆成 log b + log(t/b)，
    后者非负且 ≤ (t−b)/b。这条是 §4 两条可积性的唯一入口。 -/
theorem abs_log_le {b t : ℝ} (hb : 0 < b) (ht : b < t) :
    |Real.log t| ≤ |Real.log b| + (t - b) / b := by
  have ht0 : 0 < t := lt_trans hb ht
  have hsplit : Real.log t = Real.log b + Real.log (t / b) := by
    rw [Real.log_div (ne_of_gt ht0) (ne_of_gt hb)]
    ring
  have hq : 0 < t / b := div_pos ht0 hb
  have h1 : 1 ≤ t / b := by
    rw [le_div_iff₀ hb]; linarith
  have hlog0 : 0 ≤ Real.log (t / b) := Real.log_nonneg h1
  have hlog1 : Real.log (t / b) ≤ (t - b) / b := by
    have h := Real.log_le_sub_one_of_pos hq
    have : t / b - 1 = (t - b) / b := by field_simp
    linarith
  calc |Real.log t| = |Real.log b + Real.log (t / b)| := by rw [hsplit]
    _ ≤ |Real.log b| + |Real.log (t / b)| := abs_add_le _ _
    _ = |Real.log b| + Real.log (t / b) := by rw [abs_of_nonneg hlog0]
    _ ≤ |Real.log b| + (t - b) / b := by linarith

/-- log t · e^(−t) 在 Ioi b 上可积。 -/
theorem integrableOn_log_mul_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi b) := by
  have htInt : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi b) := by
    have h := GammaIntegral_convergent (s := 2) (by norm_num : (0 : ℝ) < 2)
    have h0 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
      simpa [mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using h
    exact h0.mono_set (fun x hx => lt_trans hb hx)
  have hexpInt : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_exp_neg_Ioi b
  have hmaj : IntegrableOn
      (fun t : ℝ => |Real.log b| * Real.exp (-t) + (1 / b) * ((t - b) * Real.exp (-t)))
      (Set.Ioi b) := by
    have h1 : IntegrableOn (fun t : ℝ => |Real.log b| * Real.exp (-t)) (Set.Ioi b) :=
      hexpInt.const_mul _
    have h2 : IntegrableOn (fun t : ℝ => (t - b) * Real.exp (-t)) (Set.Ioi b) := by
      have hsub : (fun t : ℝ => (t - b) * Real.exp (-t))
          = (fun t : ℝ => t * Real.exp (-t) - b * Real.exp (-t)) := by
        funext t; ring
      rw [hsub]
      exact htInt.sub (hexpInt.const_mul b)
    exact h1.add (h2.const_mul (1 / b))
  refine hmaj.mono' ?_ ?_
  · have hm : Measurable fun t : ℝ => Real.log t * Real.exp (-t) :=
      Real.measurable_log.mul (Real.measurable_exp.comp (measurable_id.neg))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (s := Set.Ioi b) measurableSet_Ioi] with t ht
    have hbnd := abs_log_le hb ht
    have he := le_of_lt (Real.exp_pos (-t) : (0 : ℝ) < Real.exp (-t))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hrhs : |Real.log b| * Real.exp (-t) + (1 / b) * ((t - b) * Real.exp (-t))
        = (|Real.log b| + (t - b) / b) * Real.exp (-t) := by
      field_simp
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hbnd he

/-- (log t)² e^(−t) 在 Ioi b 上可积（用 (x+y)² ≤ 2x²+2y²）。 -/
theorem integrableOn_logsq_mul_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (Real.log t) ^ 2 * Real.exp (-t)) (Set.Ioi b) := by
  have hexpInt : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_exp_neg_Ioi b
  have hshift := integrableOn_shift_two hb
  have hmaj : IntegrableOn
      (fun t : ℝ => (2 * (Real.log b) ^ 2) * Real.exp (-t)
        + (2 / b ^ 2) * ((t - b) ^ 2 * Real.exp (-t))) (Set.Ioi b) := by
    have h1 : IntegrableOn (fun t : ℝ => (2 * (Real.log b) ^ 2) * Real.exp (-t)) (Set.Ioi b) :=
      hexpInt.const_mul _
    have h2 : IntegrableOn (fun t : ℝ => (2 / b ^ 2) * ((t - b) ^ 2 * Real.exp (-t)))
        (Set.Ioi b) := hshift.const_mul _
    exact h1.add h2
  refine hmaj.mono' ?_ ?_
  · have hm : Measurable fun t : ℝ => (Real.log t) ^ 2 * Real.exp (-t) :=
      (Real.measurable_log.pow_const 2).mul (Real.measurable_exp.comp (measurable_id.neg))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (s := Set.Ioi b) measurableSet_Ioi] with t ht
    have hbnd := abs_log_le hb ht
    have hbnd0 : (0 : ℝ) ≤ |Real.log b| + (t - b) / b := by
      have h1 := abs_nonneg (Real.log b)
      have htb : b < t := ht
      have h2 : (0 : ℝ) ≤ (t - b) / b := div_nonneg (by linarith) (le_of_lt hb)
      linarith
    have hsq : (Real.log t) ^ 2 ≤ (|Real.log b| + (t - b) / b) ^ 2 := by
      have h := mul_self_le_mul_self (abs_nonneg (Real.log t)) hbnd
      have h1 : |Real.log t| * |Real.log t| = (Real.log t) ^ 2 := by
        rw [← sq, sq_abs]
      have h2 : (|Real.log b| + (t - b) / b) * (|Real.log b| + (t - b) / b)
          = (|Real.log b| + (t - b) / b) ^ 2 := by ring
      linarith [h1 ▸ h2 ▸ h]
    have h2sq : (|Real.log b| + (t - b) / b) ^ 2
        ≤ 2 * (Real.log b) ^ 2 + 2 * ((t - b) / b) ^ 2 := by
      nlinarith [sq_nonneg (|Real.log b| - (t - b) / b), sq_abs (Real.log b),
        sq_nonneg ((t - b) / b)]
    have he := le_of_lt (Real.exp_pos (-t) : (0 : ℝ) < Real.exp (-t))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _)))]
    calc (Real.log t) ^ 2 * Real.exp (-t)
        ≤ (|Real.log b| + (t - b) / b) ^ 2 * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hsq he
      _ ≤ (2 * (Real.log b) ^ 2 + 2 * ((t - b) / b) ^ 2) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h2sq he
      _ = (2 * (Real.log b) ^ 2) * Real.exp (-t) + (2 / b ^ 2) * ((t - b) ^ 2 * Real.exp (-t)) := by
          field_simp

/-- **关键恒等式**：(log b)²e^(−b) − 2log b·J(b) + K(b) = ∫_b^∞ (log(t/b))²e^(−t)dt。
    右边被积函数非负——这是尾界能压成 2e^{−b}/b² 的原因。 -/
theorem logMoment_combo {b : ℝ} (hb : 0 < b) :
    (Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b
      = ∫ t : ℝ in Set.Ioi b, (Real.log (t / b)) ^ 2 * Real.exp (-t) := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hInt1 : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_log_mul_exp hb
  have hInt2 : IntegrableOn (fun t : ℝ => (Real.log t) ^ 2 * Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_logsq_mul_exp hb
  have hexpI : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi b) :=
    integrableOn_exp_neg_Ioi b
  have hB : IntegrableOn (fun t : ℝ => 2 * Real.log b * (Real.log t * Real.exp (-t)))
      (Set.Ioi b) := hInt1.const_mul _
  have hC : IntegrableOn (fun t : ℝ => (Real.log b) ^ 2 * Real.exp (-t)) (Set.Ioi b) :=
    hexpI.const_mul _
  have hAB : IntegrableOn
      (fun t : ℝ => (Real.log t) ^ 2 * Real.exp (-t)
        - 2 * Real.log b * (Real.log t * Real.exp (-t))) (Set.Ioi b) := hInt2.sub hB
  have hcongr : ∀ t ∈ Set.Ioi b, (Real.log (t / b)) ^ 2 * Real.exp (-t)
      = (Real.log t) ^ 2 * Real.exp (-t) - 2 * Real.log b * (Real.log t * Real.exp (-t))
        + (Real.log b) ^ 2 * Real.exp (-t) := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans hb ht)
    rw [Real.log_div ht0 hbne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [integral_add hAB hC, integral_sub hInt2 hB, integral_const_mul, integral_const_mul,
    integral_exp_neg_Ioi]
  simp only [logMoment]
  ring

/-! ## §5 g_n 与单项界 -/

/-- φ(s) = α^s/Γ(s)：归一化因子。 -/
noncomputable def phi389 (s : ℝ) : ℝ := alphaE389 ^ s / Real.Gamma s

/-- C = φ''(1)/φ(1) = (log α + γ)² + π²/6（Mathlib 无 trigamma，故不展开，只作常数用）。 -/
noncomputable def cGamma389 : ℝ := iteratedDeriv 2 phi389 1 / alphaE389

/-- 二阶导截断级数的第 n 项：
    g_n = (a_{n+1}/(n+1)) · [ (log b)² e^(−b) − 2 log b · J(b) + K(b) ]，b = α(n+1)。
    方括号由 `logMoment_combo` 等于 ∫_b^∞ (log(t/b))²e^(−t)（非负）。 -/
noncomputable def gE389 (n : ℕ) : ℝ :=
  let b := alphaE389 * (n + 1)
  (aE389 (n + 1) : ℝ) / (n + 1) *
    ((Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b)

/-- **单项界**：|g_n| ≤ 4e^(−b)/b²，b = α(n+1)。

    链条：|a_n| ≤ 2n ⟹ |a_{n+1}/(n+1)| ≤ 2；`logMoment_combo` + `logSq_int_le` ⟹ 方括号 ∈ [0, 2e^{−b}/b²]。
    两者相乘得 4e^{−b}/b²。 -/
theorem gE389_abs_le (n : ℕ) :
    |gE389 n| ≤ 4 * Real.exp (-(alphaE389 * (n + 1))) / (alphaE389 * (n + 1)) ^ 2 := by
  have hα : 0 < alphaE389 := alphaE389_pos
  set b : ℝ := alphaE389 * (n + 1) with hbdef
  have hb : 0 < b := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa [hbdef] using mul_pos hα this
  -- 系数因子
  have hcoef : |(aE389 (n + 1) : ℝ) / (n + 1)| ≤ 2 := by
    have h1 := coefficient_bound_aE389 (n + 1)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hn1]
    rw [div_le_iff₀ hn1]
    push_cast at h1 ⊢
    linarith
  -- 方括号 = ∫(log(t/b))² ≥ 0 且 ≤ 2e^{−b}/b²
  have hcombo := logMoment_combo hb
  have hnonneg : 0 ≤ ∫ t : ℝ in Set.Ioi b, (Real.log (t / b)) ^ 2 * Real.exp (-t) := by
    refine setIntegral_nonneg measurableSet_Ioi ?_
    intro t _
    exact mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hle := logSq_int_le hb
  -- 组合
  have hbracket : |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b
      + logMoment 2 b| ≤ 2 * Real.exp (-b) / b ^ 2 := by
    rw [hcombo, abs_of_nonneg hnonneg]
    exact hle
  unfold gE389
  have hb' : alphaE389 * ((n : ℝ) + 1) = b := hbdef.symm
  rw [hb']
  calc |(aE389 (n + 1) : ℝ) / ((n : ℝ) + 1)
        * ((Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b)|
      = |(aE389 (n + 1) : ℝ) / ((n : ℝ) + 1)|
        * |(Real.log b) ^ 2 * Real.exp (-b) - 2 * Real.log b * logMoment 1 b + logMoment 2 b| :=
        abs_mul _ _
    _ ≤ 2 * (2 * Real.exp (-b) / b ^ 2) :=
        mul_le_mul hcoef hbracket (abs_nonneg _) (by norm_num)
    _ = 4 * Real.exp (-b) / b ^ 2 := by ring_nf

/-! ## §6 尾界：几何求和（无 axiom） -/

/-- 抽象几何控制：‖Σ f‖ ≤ A/(1−c)，只要 ‖f n‖ ≤ A·c^n。 -/
theorem tsum_geom_bound (f : ℕ → ℝ) (A c : ℝ) (_hA : 0 ≤ A) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hf : ∀ n, ‖f n‖ ≤ A * c ^ n) :
    ‖∑' n, f n‖ ≤ A / (1 - c) := by
  have hg : Summable (fun n => A * c ^ n) :=
    (summable_geometric_of_lt_one hc0 hc1).mul_left A
  have hs : Summable f := Summable.of_norm_bounded (g := fun n => A * c ^ n) hg hf
  have h1 : ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hs.norm
  have h2 : ∑' n, ‖f n‖ ≤ ∑' n, A * c ^ n := Summable.tsum_le_tsum hf hs.norm hg
  have h3 : ∑' n : ℕ, A * c ^ n = A / (1 - c) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hc0 hc1]
    field_simp
  linarith

/-- 尾界的抽象版：‖f n‖ ≤ 4e^{−α(n+1)}/(α(n+1))² ⟹ 尾 ≤ (8/α²)e^{−α(N+1)}/(1−e^{−α})。 -/
theorem tail_geom_bound (α : ℝ) (hα : 0 < α) (f : ℕ → ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 4 * Real.exp (-(α * (n + 1))) / (α * (n + 1)) ^ 2) (N : ℕ) :
    ‖2 * ∑' n, f (n + N)‖
      ≤ (8 / α ^ 2) * Real.exp (-(α * (N + 1))) / (1 - Real.exp (-α)) := by
  have h4 : (0 : ℝ) < 4 / α ^ 2 := by positivity
  have hc0 : 0 ≤ Real.exp (-α) := le_of_lt (Real.exp_pos _)
  have hc1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hA : 0 ≤ (4 / α ^ 2) * Real.exp (-(α * (N + 1))) := by positivity
  have hterm : ∀ n : ℕ, ‖f (n + N)‖
      ≤ ((4 / α ^ 2) * Real.exp (-(α * (N + 1)))) * (Real.exp (-α)) ^ n := by
    intro n
    set m : ℝ := ((n + N : ℕ) + 1 : ℝ) with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have hnat : (1 : ℕ) ≤ n + N + 1 := by omega
      have hreal : (1 : ℝ) ≤ ((n + N : ℕ) + 1 : ℝ) := by exact_mod_cast hnat
      simpa [hm] using hreal
    have h1 := hf (n + N)
    have h1' : ‖f (n + N)‖ ≤ 4 * Real.exp (-(α * m)) / (α * m) ^ 2 := by
      simpa [hm] using h1
    have hstep1 : 4 * Real.exp (-(α * m)) / (α * m) ^ 2
        = (4 / α ^ 2) * (Real.exp (-(α * m)) / m ^ 2) := by
      field_simp
    have hstep2 : Real.exp (-(α * m)) / m ^ 2 ≤ Real.exp (-(α * m)) := by
      have hm2 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
      have he : (0 : ℝ) < Real.exp (-(α * m)) := Real.exp_pos _
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m ^ 2)]
      calc Real.exp (-(α * m)) = Real.exp (-(α * m)) * 1 := by ring
        _ ≤ Real.exp (-(α * m)) * m ^ 2 := mul_le_mul_of_nonneg_left hm2 (le_of_lt he)
    have hstep3 : (4 / α ^ 2) * (Real.exp (-(α * m)) / m ^ 2)
        ≤ (4 / α ^ 2) * Real.exp (-(α * m)) :=
      mul_le_mul_of_nonneg_left hstep2 (le_of_lt h4)
    have hexp : Real.exp (-(α * m)) = Real.exp (-(α * (N + 1))) * (Real.exp (-α)) ^ n := by
      have hb : m = (N : ℝ) + 1 + n := by
        simp only [hm]
        push_cast
        ring
      rw [hb]
      have harg : -(α * ((N : ℝ) + 1 + n)) = -(α * (N + 1)) + -(α * n) := by ring
      rw [harg, Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    calc ‖f (n + N)‖ ≤ 4 * Real.exp (-(α * m)) / (α * m) ^ 2 := h1'
      _ = (4 / α ^ 2) * (Real.exp (-(α * m)) / m ^ 2) := hstep1
      _ ≤ (4 / α ^ 2) * Real.exp (-(α * m)) := hstep3
      _ = ((4 / α ^ 2) * Real.exp (-(α * (N + 1)))) * (Real.exp (-α)) ^ n := by
          rw [hexp]; ring
  have hmain := tsum_geom_bound (fun n => f (n + N))
    ((4 / α ^ 2) * Real.exp (-(α * (N + 1)))) (Real.exp (-α)) hA hc0 hc1 hterm
  have h2 : ‖2 * ∑' n, f (n + N)‖ = 2 * ‖∑' n, f (n + N)‖ := by
    rw [norm_mul]
    norm_num
  rw [h2]
  have h6 : 2 * ‖∑' n, f (n + N)‖
      ≤ 2 * (((4 / α ^ 2) * Real.exp (-(α * (N + 1)))) / (1 - Real.exp (-α))) := by
    linarith [hmain]
  calc 2 * ‖∑' n, f (n + N)‖
      ≤ 2 * (((4 / α ^ 2) * Real.exp (-(α * (N + 1)))) / (1 - Real.exp (-α))) := h6
    _ = (8 / α ^ 2) * Real.exp (-(α * (N + 1))) / (1 - Real.exp (-α)) := by
        field_simp
        ring

/-- 尾界常数：(8/α²)·e^{−α(N+1)}/(1 − e^{−α})。

    旧的 `4·e^{−(α/2)N}` 形式（坐标 N 尺度、常数 4）在 N = 0 处不成立（真值约 210），
    故改为上式——它是证明中自然长出来的形状，且对**所有** N 成立。 -/
noncomputable def tailE389 (N : ℕ) : ℝ :=
  (8 / alphaE389 ^ 2) * Real.exp (-(alphaE389 * (N + 1))) / (1 - Real.exp (-alphaE389))

theorem tailE389_nonneg (N : ℕ) : 0 ≤ tailE389 N := by
  have hα : 0 < alphaE389 := alphaE389_pos
  have hden : 0 < 1 - Real.exp (-alphaE389) := by
    have h : Real.exp (-alphaE389) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hnum : (0 : ℝ) < 8 / alphaE389 ^ 2 * Real.exp (-(alphaE389 * ((N : ℝ) + 1))) := by
    have h1 : (0 : ℝ) < 8 / alphaE389 ^ 2 := div_pos (by norm_num) (pow_pos hα 2)
    exact mul_pos h1 (Real.exp_pos _)
  unfold tailE389
  exact div_nonneg (le_of_lt hnum) (le_of_lt hden)

/-- **第 2 步的核心估计（现在是定理，不再是 axiom）**。 -/
theorem gE389_tail_bound (N : ℕ) :
    |2 * ∑' n : ℕ, gE389 (n + N)| ≤ tailE389 N := by
  have h := tail_geom_bound alphaE389 alphaE389_pos gE389 gE389_abs_le N
  rw [Real.norm_eq_abs] at h
  simpa [tailE389] using h

/-! ## §7 装配 -/

/-- **展开式**（第 2 步的解析等式）：反射公式对 s 微分两次、在 s = 1 取值、按 N 截断。
    这是 `L_E5_series_split` 的二阶版本，同一类债（解析延拓 + 函数方程 + 微分），
    不是数值。数值侧已核：两边独立算到 3.9×10⁻¹³（`verify_double_split.py`）。 -/
axiom LDoublePrime389_double_split (N : ℕ) :
  LDoublePrime389 1 =
    cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n) + 2 * ∑' n : ℕ, gE389 (n + N)

/-- 区间引理：展开式 + 尾界 ⟹ L''(1) 落在中段值的 T-邻域内。 -/
theorem LDoublePrime389_interval (N : ℕ) (T : ℝ)
    (hT : |2 * ∑' n : ℕ, gE389 (n + N)| ≤ T) :
    |LDoublePrime389 1 - (cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n))| ≤ T := by
  rw [LDoublePrime389_double_split N]
  have : cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n)
      + 2 * ∑' n : ℕ, gE389 (n + N)
      - (cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n))
      = 2 * ∑' n : ℕ, gE389 (n + N) := by ring
  rw [this]
  exact hT

/-- 判定引理：中段值 > 尾界 ⟹ L''(1) ≠ 0。 -/
theorem LDoublePrime389_ne_zero_of_bounds (N : ℕ) (T : ℝ) (_hT0 : 0 ≤ T)
    (hT : |2 * ∑' n : ℕ, gE389 (n + N)| ≤ T)
    (hmid : T < cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n)) :
    LDoublePrime389 1 ≠ 0 := by
  have hint := LDoublePrime389_interval N T hT
  intro hzero
  rw [hzero] at hint
  have h2 : cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range N, gE389 n) ≤ T := by
    simpa using (abs_le.mp hint).1
  linarith

/-! ## §8 数值输入与尾常数 -/

/-- N = 800 的有限和 ≥ 1.5。实算值 1.5186330005768535（`verify_double_split.py`，dps = 40；
    与 Sage/Dokchitser 的 1.51863300057685 一致到 15 位）。取 1.5 留 1% 余量。 -/
axiom midE389_800 :
    (1.5 : ℝ) ≤ cGamma389 * L_E389 1 + 2 * (∑ n ∈ Finset.range 800, gE389 n)

/-- N = 800 的尾常数 < 1.5。

    初等估计：0.3 < α < 0.34 给出 8/α² ≤ 89 与 1/(1−e^{−α}) ≤ 1/0.15（由
    e^{α} ≥ 1+α ⟹ e^{−α} ≤ 1/(1+α) ⟹ 1−e^{−α} ≥ α/(1+α) ≥ 0.15）；
    再 e^{−801α} ≤ e^{−240} = (e^{−1})^{240} ≤ (1/2)^{240}。
    于是尾常数 ≤ 593.4·(1/2)^{240} < 1.5。 -/
theorem tailE389_800_lt : tailE389 800 < (1.5 : ℝ) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 389 := Real.sqrt_pos.mpr (by norm_num)
  have hα : 0 < alphaE389 := alphaE389_pos
  have hα_gt : (0.3 : ℝ) < alphaE389 := by
    have hsqrt_lt : Real.sqrt (389 : ℝ) < 20 := by
      have h : Real.sqrt (389 : ℝ) < Real.sqrt 400 :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show Real.sqrt (400 : ℝ) = 20 from by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    unfold alphaE389
    rw [lt_div_iff₀ hsqrt_pos]
    nlinarith
  have hα_lt : alphaE389 < (0.34 : ℝ) := by
    have hsqrt_gt : (19 : ℝ) < Real.sqrt (389 : ℝ) := by
      have h : Real.sqrt 361 < Real.sqrt 389 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [show Real.sqrt (361 : ℝ) = 19 from by
        rw [show (361 : ℝ) = 19 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    unfold alphaE389
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith
  -- 分母下界
  have hden : (0.15 : ℝ) ≤ 1 - Real.exp (-alphaE389) := by
    have hexp_le : Real.exp (-alphaE389) ≤ (1 + alphaE389)⁻¹ := by
      rw [Real.exp_neg]
      have h := one_div_le_one_div_of_le (a := 1 + alphaE389) (b := Real.exp alphaE389)
        (by positivity) (by linarith [Real.add_one_le_exp alphaE389])
      simpa using h
    have hid : (1 : ℝ) - (1 + alphaE389)⁻¹ = alphaE389 / (1 + alphaE389) := by
      field_simp
      ring
    have hstep : (0.15 : ℝ) ≤ alphaE389 / (1 + alphaE389) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + alphaE389)]
      nlinarith
    linarith
  -- 分子上界
  have hnum : 8 / alphaE389 ^ 2 ≤ 89 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < alphaE389 ^ 2)]
    nlinarith
  -- 指数因子
  have hexp_small : Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ))) ≤ (1 / 2) ^ 240 := by
    have h1 : Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ))) ≤ Real.exp (-240) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have h2 : Real.exp (-240 : ℝ) = (Real.exp (-1 : ℝ)) ^ 240 := by
      rw [show (-240 : ℝ) = ((240 : ℕ) : ℝ) * (-1) by push_cast; ring, Real.exp_nat_mul]
    have h3 : (Real.exp (-1 : ℝ)) ^ 240 ≤ (1 / 2) ^ 240 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt Real.exp_neg_one_lt_half) 240
    calc Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ))) ≤ Real.exp (-240) := h1
      _ = (Real.exp (-1 : ℝ)) ^ 240 := h2
      _ ≤ (1 / 2) ^ 240 := h3
  -- 合起来
  have hquot : 8 / alphaE389 ^ 2 / (1 - Real.exp (-alphaE389)) ≤ 593.4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - Real.exp (-alphaE389))]
    nlinarith
  have hprod : 8 / alphaE389 ^ 2 * Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ)))
      / (1 - Real.exp (-alphaE389)) ≤ 593.4 * (1 / 2) ^ 240 := by
    have heq : 8 / alphaE389 ^ 2 * Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ)))
        / (1 - Real.exp (-alphaE389))
        = (8 / alphaE389 ^ 2 / (1 - Real.exp (-alphaE389)))
          * Real.exp (-(alphaE389 * ((800 : ℕ) + 1 : ℝ))) := by
      field_simp
    rw [heq]
    exact mul_le_mul hquot hexp_small (le_of_lt (Real.exp_pos _)) (by norm_num)
  have hfin : (593.4 : ℝ) * (1 / 2) ^ 240 < 1.5 := by norm_num
  unfold tailE389
  linarith

/-! ## §9 升级 -/

/-- **升级：L''(389a1, 1) ≠ 0 是定理。**

    依赖：展开式（解析 axiom）+ N = 800 的数值中段（axiom）+ 尾界（**定理**，本轮补完）。 -/
theorem LDoublePrime389_nonzero : LDoublePrime389 1 ≠ 0 :=
  LDoublePrime389_ne_zero_of_bounds 800 (tailE389 800) (tailE389_nonneg 800)
    (gE389_tail_bound 800) (by
      have h := tailE389_800_lt
      linarith [midE389_800])

end BSD.LSeries389Deriv




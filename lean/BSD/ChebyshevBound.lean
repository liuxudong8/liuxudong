/-
# Chebyshev 尖锐界（独立文件）

本文件只做纯算术/三角，不涉及 L 函数与椭圆曲线。

主结论：

* `BSD.Cheb.chebSeq_abs_le`：|t| ≤ 2 ⟹ |U_k(t/2)| ≤ k+1（第二类 Chebyshev 多项式的经典界）；
* `BSD.Cheb.ppSeq_abs_le_sharp`：素数幂序列 b_k 在 |a_p| ≤ 2√p 下满足
  |b_k| ≤ (k+1)·(√p)^k，把 `BSD.CoefMult.ppSeq_abs_le` 的 3^k 常数压到尖锐值。

证明路线：三角参数化。写 b_k = (√p)^k·U_k(t/2)、t = a_p/√p；由 |a_p| ≤ 2√p 得 |t| ≤ 2，
对 t = 2cosθ 有 U_k(cosθ)·sinθ = sin((k+1)θ)，于是 |U_k| ≤ k+1。
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic
import BSD.CoefMult

namespace BSD.Cheb

open Real

/-! ## 1. 第二类 Chebyshev 序列 -/

/-- 第二类 Chebyshev 序列：c₀ = 1，c₁ = t，c_{k+2} = t·c_{k+1} − c_k。 -/
def chebSeq (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | (k + 2) => t * chebSeq t (k + 1) - chebSeq t k

@[simp] theorem chebSeq_zero (t : ℝ) : chebSeq t 0 = 1 := rfl
@[simp] theorem chebSeq_one (t : ℝ) : chebSeq t 1 = t := rfl
theorem chebSeq_succ_succ (t : ℝ) (k : ℕ) :
    chebSeq t (k + 2) = t * chebSeq t (k + 1) - chebSeq t k := rfl

/-- 和差化积：sin(x+y) + sin(x−y) = 2 sin x cos y。 -/
theorem sin_add_sin_sub (x y : ℝ) :
    Real.sin (x + y) + Real.sin (x - y) = 2 * Real.sin x * Real.cos y := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- 三正弦递推：sin((k+3)θ) = 2cosθ·sin((k+2)θ) − sin((k+1)θ)。 -/
theorem sin_step (θ : ℝ) (k : ℕ) :
    Real.sin (((k : ℝ) + 3) * θ)
      = 2 * Real.cos θ * Real.sin (((k : ℝ) + 2) * θ)
        - Real.sin (((k : ℝ) + 1) * θ) := by
  have h := sin_add_sin_sub (((k : ℝ) + 2) * θ) θ
  have e1 : ((k : ℝ) + 2) * θ + θ = ((k : ℝ) + 3) * θ := by ring
  have e2 : ((k : ℝ) + 2) * θ - θ = ((k : ℝ) + 1) * θ := by ring
  rw [e1, e2] at h
  linarith [h]

/-- 三角表示：chebSeq (2cosθ) k · sinθ = sin((k+1)θ)。 -/
theorem chebSeq_two_cos (θ : ℝ) (k : ℕ) :
    chebSeq (2 * Real.cos θ) k * Real.sin θ = Real.sin (((k : ℝ) + 1) * θ) := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simp
  · rw [chebSeq_one]
    have : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [this, Real.sin_two_mul]
    ring
  · intro n ih ih1
    have e : (2 * Real.cos θ * chebSeq (2 * Real.cos θ) (n + 1) - chebSeq (2 * Real.cos θ) n)
        * Real.sin θ
        = 2 * Real.cos θ * (chebSeq (2 * Real.cos θ) (n + 1) * Real.sin θ)
          - chebSeq (2 * Real.cos θ) n * Real.sin θ := by ring
    rw [chebSeq_succ_succ, e, ih, ih1]
    have h1 : (((n + 1 : ℕ)) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have h2 : (((n + 2 : ℕ)) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
    rw [h1, h2, sin_step θ n]

/-- |sin(nθ)| ≤ n|sinθ|。 -/
theorem sin_abs_le_nat_mul (θ : ℝ) (n : ℕ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ m ih =>
    have harg : (((m + 1 : ℕ)) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
    rw [harg, Real.sin_add]
    have h1 : |Real.sin ((m : ℝ) * θ) * Real.cos θ| ≤ (m : ℝ) * |Real.sin θ| := by
      rw [abs_mul]
      calc |Real.sin ((m : ℝ) * θ)| * |Real.cos θ|
          ≤ ((m : ℝ) * |Real.sin θ|) * 1 :=
            mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * |Real.sin θ| := by ring
    have h2 : |Real.cos ((m : ℝ) * θ) * Real.sin θ| ≤ 1 * |Real.sin θ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((m : ℝ) * θ)) (abs_nonneg _)
    calc |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((m : ℝ) * θ) * Real.cos θ| + |Real.cos ((m : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ ≤ (m : ℝ) * |Real.sin θ| + 1 * |Real.sin θ| := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

/-- **核心界**：|t| ≤ 2 ⟹ |U_k(t/2)| ≤ k+1。 -/
theorem chebSeq_abs_le (t : ℝ) (ht : |t| ≤ 2) (k : ℕ) :
    |chebSeq t k| ≤ ((k + 1 : ℕ) : ℝ) := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · -- |t| < 2：走三角表示
    set θ : ℝ := Real.arccos (t / 2) with hθ
    have h1 : -1 ≤ t / 2 := by linarith [neg_abs_le t]
    have h2 : t / 2 ≤ 1 := by linarith [le_abs_self t]
    have hcos : Real.cos θ = t / 2 := Real.cos_arccos h1 h2
    have hsinpos : 0 < Real.sin θ := by
      rw [hθ, Real.sin_arccos]
      apply Real.sqrt_pos.mpr
      nlinarith [abs_nonneg t, sq_abs t, hlt]
    have ht2 : 2 * Real.cos θ = t := by rw [hcos]; ring
    have hmain := chebSeq_two_cos θ k
    rw [ht2] at hmain
    have hL : |chebSeq t k| * |Real.sin θ| = |Real.sin (((k : ℝ) + 1) * θ)| := by
      rw [← abs_mul, hmain]
    have hb : |Real.sin (((k : ℝ) + 1) * θ)| ≤ (((k + 1 : ℕ)) : ℝ) * Real.sin θ := by
      have hthis := sin_abs_le_nat_mul θ (k + 1)
      have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [abs_of_pos hsinpos] at hthis
      simpa [hcast] using hthis
    rw [← hL] at hb
    rw [abs_of_pos hsinpos] at hb
    exact le_of_mul_le_mul_right hb hsinpos
  · -- |t| = 2：t = ±2，直接归纳（U_k(±1) 显式）
    have hcase : t = 2 ∨ t = -2 := by
      rcases abs_choice t with hc | hc
      · left; rw [hc] at heq; exact heq
      · right; rw [hc] at heq; linarith
    rcases hcase with h | h
    · subst h
      have hform : ∀ k : ℕ, chebSeq 2 k = ((k + 1 : ℕ) : ℝ) := by
        intro k
        refine Nat.twoStepInduction ?_ ?_ ?_ k
        · simp
        · simp
        · intro n ih ih1
          rw [chebSeq_succ_succ, ih, ih1]
          push_cast
          ring
      rw [hform k, abs_of_nonneg (by positivity)]
    · subst h
      have hform : ∀ k : ℕ, chebSeq (-2) k = (-1) ^ k * ((k + 1 : ℕ) : ℝ) := by
        intro k
        refine Nat.twoStepInduction ?_ ?_ ?_ k
        · simp
        · simp
        · intro n ih ih1
          rw [chebSeq_succ_succ, ih, ih1]
          push_cast
          ring
      rw [hform k, abs_mul, abs_pow, abs_neg, abs_one]
      have hnn : (0 : ℝ) ≤ (((k + 1 : ℕ)) : ℝ) := by positivity
      rw [abs_of_nonneg hnn, one_pow, one_mul]

end BSD.Cheb

/-! ## 2. 系数尖锐化：|b_k| ≤ (k+1)(√p)^k -/

namespace BSD.CoefMult

open BSD.Cheb

/-- 素数幂序列是 Chebyshev 序列的缩放：b_k = (√p)^k · U_k(a_p/(2√p))。 -/
theorem ppSeq_eq_cheb (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((ppSeq f p k : ℤ) : ℝ)
      = Real.sqrt (p : ℝ) ^ k
        * BSD.Cheb.chebSeq (((f p : ℤ) : ℝ) / Real.sqrt (p : ℝ)) k := by
  have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hp.pos)
  have hsp : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpp
  have hs2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hpp.le
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simp
  · simp [ppSeq, chebSeq, mul_div_cancel₀ _ hsp.ne']
  · intro n ih ih1
    rw [ppSeq_succ_succ, chebSeq_succ_succ]
    push_cast
    rw [ih, ih1]
    have hs2' : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := by rw [pow_two]; exact hs2
    have h3 : Real.sqrt (p : ℝ) ^ 3 = (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hs2']
    field_simp
    ring_nf
    rw [h3, hs2']
    ring

/-- **尖锐素数幂界**：|a_p| ≤ 2√p ⟹ |b_k| ≤ (k+1)(√p)^k。 -/
theorem ppSeq_abs_le_sharp {f : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (hfp : |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) (k : ℕ) :
    |((ppSeq f p k : ℤ) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ k := by
  have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hp.pos)
  have hsp : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpp
  have hfpne : Real.sqrt (p : ℝ) ≠ 0 := hsp.ne'
  -- |t| ≤ 2
  have ht : |((f p : ℤ) : ℝ) / Real.sqrt (p : ℝ)| ≤ 2 := by
    rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
    exact hfp
  rw [ppSeq_eq_cheb f hp k, abs_mul, abs_pow, abs_of_pos hsp]
  have h1 := BSD.Cheb.chebSeq_abs_le _ ht k
  calc Real.sqrt (p : ℝ) ^ k * |BSD.Cheb.chebSeq (((f p : ℤ) : ℝ) / Real.sqrt (p : ℝ)) k|
      ≤ Real.sqrt (p : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ^ k := by ring

/-- 与旧界对照：尖锐界蕴含 (3√p)^k 界（√p ≥ 1 ⟹ k+1 ≤ 3^k）。 -/
theorem ppSeq_abs_le_of_sharp {f : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (hfp : |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) (k : ℕ) :
    |((ppSeq f p k : ℤ) : ℝ)| ≤ (3 * Real.sqrt (p : ℝ)) ^ k :=
  ppSeq_abs_le hp hfp k

end BSD.CoefMult

/-! ## 3. 数值核对（编译期测试） -/

namespace BSD.Cheb

-- p = 13，a_p = 4（|4| ≤ 2√13 ≈ 7.21），看 b_5
#eval (BSD.CoefMult.ppSeq (fun q => if q = 13 then 4 else 0) 13 5)
-- 手算：b₀=1, b₁=4, b₂=16-13=3, b₃=12-52=-40, b₄=-160-39=-199, b₅=-796+520=-276
-- 界：(5+1)·(√13)^5 = 6·13²·√13 ≈ 6·169·3.6056 ≈ 3656.0 ✓

end BSD.Cheb



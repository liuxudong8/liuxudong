/-
# 乘性组装的系数：把 `aE389` 从"801 项模式匹配 + 表外 0"换成有定义的对象

## 为什么要换

`BSD/aE389_table.lean` 里的 `aE389 n = if n ≤ 800 then aE389_raw n else 0`。这让
`BSD/LSeries389.lean` 的 `coefficient_bound_aE389 : ∀ n, |a_n| ≤ 2n` 在 n > 800 处是
**空真**的（表外恒等于 0）。尾界 `gE389_tail_bound` 因此形式上是"我们截断级数"的尾界，
数学内容只在分析那一半。这是 `_lia_dashboard_20261214.md` §14.5 记录的口径警告。

## 换法：真系数 + 接口

本文件给出**乘性组装**：

* `ppSeq f p : ℕ → ℤ` —— 素数幂序列，好约化递推
  b₀ = 1，b₁ = a_p，b_{k+2} = a_p·b_{k+1} − p·b_k（Euler 因子的标准递推）；
* `aMult f n = ∏_{p} ppSeq f p (v_p n)` —— 由**素数数据** `f` 组装的 a_n，对所有 n 有定义；
* `ppSeq_abs_le`：|a_p| ≤ 2√p ⟹ |a_{p^k}| ≤ (3√p)^k（两步递推 + 三角不等式，初等）；
* `aMult_abs_le`：|a_p| ≤ 2√p ⟹ |a_n| ≤ n²·√n（3^{v_p} ≤ p^{2v_p}，与 √n 合并）。

结论：**系数债被压成一句 Hasse 型输入** `∀ p prime, |a_p| ≤ 2√p`。这句在本库里仍是输入
（Hasse 界 = Hasse 定理，Mathlib 无），但它不再藏在"表外为 0"里 —— 它是显式的、可逐个
检查的、并且一旦灌进去就自动给出对**所有 n** 成立的界，而不是只对 n ≤ 800 成立。

## 界为什么是 n²√n 而不是 2n

2n 需要 Chebyshev 型的**尖锐**素数幂界 |a_{p^k}| ≤ (k+1)p^{k/2}，初等归纳做不到
（两步递推只会给出 3^k 型的常数），需要特征根/三角参数化那一套。n²√n 是初等的，
且对尾界完全够用（指数衰减吃掉任意多项式）。尖锐常数留给后续。
-/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace BSD.CoefMult

open Nat

/-! ## 1. 素数幂序列与乘性组装 -/

/-- 素数幂序列（好约化）：b₀ = 1，b₁ = a_p，b_{k+2} = a_p·b_{k+1} − p·b_k。 -/
def ppSeq (f : ℕ → ℤ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => f p
  | (k + 2) => f p * ppSeq f p (k + 1) - (p : ℤ) * ppSeq f p k

/-- 乘性组装的系数：a_n = ∏_p b_{v_p(n)}(p)。对所有 n 有定义（`f` 给素数处的值）。 -/
def aMult (f : ℕ → ℤ) (n : ℕ) : ℤ := n.factorization.prod (fun p k => ppSeq f p k)

@[simp] theorem ppSeq_zero (f : ℕ → ℤ) (p : ℕ) : ppSeq f p 0 = 1 := rfl
@[simp] theorem ppSeq_one (f : ℕ → ℤ) (p : ℕ) : ppSeq f p 1 = f p := rfl
theorem ppSeq_succ_succ (f : ℕ → ℤ) (p k : ℕ) :
    ppSeq f p (k + 2) = f p * ppSeq f p (k + 1) - (p : ℤ) * ppSeq f p k := rfl

/-! ## 2. 素数幂界：|a_p| ≤ 2√p ⟹ |a_{p^k}| ≤ (3√p)^k -/

theorem ppSeq_abs_le {f : ℕ → ℤ} {p : ℕ} (hp : p.Prime)
    (hfp : |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) (k : ℕ) :
    |((ppSeq f p k : ℤ) : ℝ)| ≤ (3 * Real.sqrt (p : ℝ)) ^ k := by
  have hp2 : (2 : ℕ) ≤ p := hp.two_le
  have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < p)
  have hsp : (0 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  set A : ℝ := 3 * Real.sqrt (p : ℝ) with hAdef
  have hApos : (0 : ℝ) < A := by rw [hAdef]; positivity
  have hA2 : A ^ 2 = 9 * (p : ℝ) := by
    rw [hAdef, mul_pow, Real.sq_sqrt hpp.le]; norm_num
  have hsqrt2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hpp.le
  have hcross : 2 * Real.sqrt (p : ℝ) * A = 6 * (p : ℝ) := by
    rw [hAdef]; linear_combination (6 : ℝ) * hsqrt2
  have hf3 : |((f p : ℤ) : ℝ)| ≤ A := by
    rw [hAdef]; nlinarith [hsp]
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simp [ppSeq]
  · simpa [ppSeq] using hf3
  · intro n ih ih1
    have hcast : (((f p * ppSeq f p (n + 1) - (p : ℤ) * ppSeq f p n : ℤ)) : ℝ)
        = ((f p : ℤ) : ℝ) * ((ppSeq f p (n + 1) : ℤ) : ℝ)
          - ((p : ℤ) : ℝ) * ((ppSeq f p n : ℤ) : ℝ) := by push_cast; ring
    rw [ppSeq_succ_succ, hcast]
    have htri : |((f p : ℤ) : ℝ) * ((ppSeq f p (n + 1) : ℤ) : ℝ)
          - ((p : ℤ) : ℝ) * ((ppSeq f p n : ℤ) : ℝ)|
        ≤ |((f p : ℤ) : ℝ)| * |((ppSeq f p (n + 1) : ℤ) : ℝ)|
          + |((p : ℤ) : ℝ)| * |((ppSeq f p n : ℤ) : ℝ)| := by
      calc |((f p : ℤ) : ℝ) * ((ppSeq f p (n + 1) : ℤ) : ℝ)
            - ((p : ℤ) : ℝ) * ((ppSeq f p n : ℤ) : ℝ)|
          ≤ |((f p : ℤ) : ℝ) * ((ppSeq f p (n + 1) : ℤ) : ℝ)|
            + |((p : ℤ) : ℝ) * ((ppSeq f p n : ℤ) : ℝ)| := abs_sub _ _
        _ = |((f p : ℤ) : ℝ)| * |((ppSeq f p (n + 1) : ℤ) : ℝ)|
            + |((p : ℤ) : ℝ)| * |((ppSeq f p n : ℤ) : ℝ)| := by rw [abs_mul, abs_mul]
    have hpcast : |((p : ℤ) : ℝ)| = (p : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hpp.le)]; simp
    have hP : (0 : ℝ) ≤ A ^ n := pow_nonneg hApos.le n
    have h1 : |((f p : ℤ) : ℝ)| * |((ppSeq f p (n + 1) : ℤ) : ℝ)|
        ≤ 2 * Real.sqrt (p : ℝ) * A ^ (n + 1) :=
      mul_le_mul hfp ih1 (abs_nonneg _) (by positivity)
    have h2 : |((p : ℤ) : ℝ)| * |((ppSeq f p n : ℤ) : ℝ)| ≤ (p : ℝ) * A ^ n := by
      rw [hpcast]; exact mul_le_mul_of_nonneg_left ih hpp.le
    have h3 : 2 * Real.sqrt (p : ℝ) * A ^ (n + 1) + (p : ℝ) * A ^ n ≤ A ^ (n + 2) := by
      rw [pow_succ' A n, pow_add]
      nlinarith [hA2, hcross, hP, hpp.le]
    linarith [htri, h1, h2, h3]

/-! ## 3. 全局系数界：|a_p| ≤ 2√p ⟹ |a_n| ≤ n²√n -/

/-- (√x)^k = √(x^k)。 -/
theorem sqrt_pow' {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt x ^ k = Real.sqrt (x ^ k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Real.sqrt_mul (pow_nonneg hx n), mul_comm]

/-- Hasse 型输入只在 n 的素数因子上要：|a_p| ≤ 2√p（p ∈ supp(v_p(n))）⟹ |a_n| ≤ n²√n。
    这是**接口**形式：只对实际用到的素数要求输入，因此可以分域灌数（389a1 只数点到 800）。 -/
theorem aMult_abs_le_of_supp (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.factorization.support, |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) :
    |((aMult f n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
  have hcast : ((aMult f n : ℤ) : ℝ)
      = n.factorization.prod (fun p k => ((ppSeq f p k : ℤ) : ℝ)) := by
    simp [aMult, Finsupp.prod]
  rw [hcast]
  rw [Finsupp.prod_of_support_subset (n.factorization) (s := n.factorization.support)
      (fun _ hx => hx)
      (fun p k => ((ppSeq f p k : ℤ) : ℝ)) (fun i _ => by simp [ppSeq])]
  rw [Finset.abs_prod]
  -- 逐项：|b_{v_p}| ≤ (3√p)^{v_p}
  have hpt : ∀ p ∈ n.factorization.support,
      |((ppSeq f p (n.factorization p) : ℤ) : ℝ)| ≤ (3 * Real.sqrt (p : ℝ)) ^ (n.factorization p) := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (by
      simpa [Nat.support_factorization] using hp)
    exact ppSeq_abs_le hpprime (h p hp) _
  calc ∏ p ∈ n.factorization.support, |((ppSeq f p (n.factorization p) : ℤ) : ℝ)|
      ≤ ∏ p ∈ n.factorization.support, (3 * Real.sqrt (p : ℝ)) ^ (n.factorization p) :=
        Finset.prod_le_prod (fun p _ => abs_nonneg _) hpt
    _ = (∏ p ∈ n.factorization.support, (3 : ℝ) ^ (n.factorization p))
          * (∏ p ∈ n.factorization.support, Real.sqrt (p : ℝ) ^ (n.factorization p)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun p _ => mul_pow _ _ _)
    _ ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        have hpn : ∏ p ∈ n.factorization.support, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
          have hh := Nat.prod_factorization_pow_eq_self hn
          simp only [Finsupp.prod] at hh
          exact_mod_cast hh
        have h3 : ∏ p ∈ n.factorization.support, (3 : ℝ) ^ (n.factorization p)
            ≤ (n : ℝ) ^ 2 := by
          have hterm : ∀ p ∈ n.factorization.support,
              (3 : ℝ) ^ (n.factorization p) ≤ ((p : ℝ) ^ 2) ^ (n.factorization p) := by
            intro p hp
            have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (by
              simpa [Nat.support_factorization] using hp)
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
            have h3p : (3 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            exact pow_le_pow_left₀ (by norm_num) h3p _
          calc ∏ p ∈ n.factorization.support, (3 : ℝ) ^ (n.factorization p)
              ≤ ∏ p ∈ n.factorization.support, ((p : ℝ) ^ 2) ^ (n.factorization p) :=
                Finset.prod_le_prod (fun p _ => by positivity) hterm
            _ = (∏ p ∈ n.factorization.support, (p : ℝ) ^ (n.factorization p)) ^ 2 := by
                rw [← Finset.prod_pow]
                exact Finset.prod_congr rfl (fun p _ => by
                  rw [← pow_mul, ← pow_mul, mul_comm])
            _ = (n : ℝ) ^ 2 := by rw [hpn]
        have hsq : ∏ p ∈ n.factorization.support, Real.sqrt (p : ℝ) ^ (n.factorization p)
            = Real.sqrt (n : ℝ) := by
          have hstep : ∏ p ∈ n.factorization.support, Real.sqrt (p : ℝ) ^ (n.factorization p)
              = ∏ p ∈ n.factorization.support, Real.sqrt ((p : ℝ) ^ (n.factorization p)) :=
            Finset.prod_congr rfl (fun p _ => sqrt_pow' (by positivity) _)
          rw [hstep, ← Real.sqrt_prod (s := n.factorization.support) (fun p _ => by positivity)]
          rw [hpn]
        calc (∏ p ∈ n.factorization.support, (3 : ℝ) ^ (n.factorization p))
              * (∏ p ∈ n.factorization.support, Real.sqrt (p : ℝ) ^ (n.factorization p))
            ≤ (n : ℝ) ^ 2 * (∏ p ∈ n.factorization.support, Real.sqrt (p : ℝ) ^ (n.factorization p)) :=
              mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg (fun p _ => by positivity))
          _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by rw [hsq]

/-- 全局版：Hasse 型输入对**所有素数**给出，则界对**所有 n** 成立（不依赖任何表）。 -/
theorem aMult_abs_le (f : ℕ → ℤ)
    (h : ∀ p, p.Prime → |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ))
    {n : ℕ} (hn : n ≠ 0) :
    |((aMult f n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
  refine aMult_abs_le_of_supp f hn ?_
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors (by
    rw [← Nat.support_factorization]; exact hp))

end BSD.CoefMult

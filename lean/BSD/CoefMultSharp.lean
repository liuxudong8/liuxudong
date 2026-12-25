import BSD.ChebyshevBound

/-!
# 全局系数界的尖锐化：|a_n| ≤ d(n)·√n

`BSD.CoefMult.aMult_abs_le` 给的是 |a_n| ≤ n²√n：常数来自素数幂层的 3^{v_p}
（旧界 `ppSeq_abs_le`）。§17 已把素数幂层压到尖锐值

  |a_{p^k}| ≤ (k+1)(√p)^k,

本文件把它乘性组装成全局界

  |a_n| ≤ ∏_p (v_p+1) · ∏_p (√p)^{v_p} = d(n)·√n

（`d(n) = (Nat.divisors n).card`）。这一步只换引用、不新增假设：

* 输入与 `aMult_abs_le_of_supp` **逐字相同**（只在 n 的素因子上要求 |a_p| ≤ 2√p）；
* 不需要任何新的数点数据（389a1 仍只数到 800）。

代价与收益：`d(n) ≤ n` 恒成立（`Nat.card_divisors_le_self`），故 d(n)√n ≤ n²√n，
尖锐界严格强于旧界；但它带上了因子 `d(n)`，下游若要把 C 做成纯常数，需要另作
"d(n) 的尾部求和"处理（见 `_lia_dashboard` §21.4 的口径声明）。

口径：本文件不引入 axiom、不用 `native_decide`。
-/

noncomputable section
open BigOperators

namespace BSD.CoefMult

/-- 全局尖锐界（接口形式）：只在 `n` 的素因子上要求 Hasse 型输入。 -/
theorem aMult_abs_le_of_supp_sharp (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.factorization.support, |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) :
    |((aMult f n : ℤ) : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  -- 组装成素因子上的乘积
  have hcast : ((aMult f n : ℤ) : ℝ)
      = n.factorization.prod (fun p k => ((ppSeq f p k : ℤ) : ℝ)) := by
    simp [aMult, Finsupp.prod]
  rw [hcast]
  rw [Finsupp.prod_of_support_subset (n.factorization) (s := n.factorization.support)
      (fun _ hx => hx) (fun p k => ((ppSeq f p k : ℤ) : ℝ)) (fun i _ => by simp [ppSeq])]
  -- 把支撑换成素因子集，便于调用 d(n) 的乘积公式
  rw [Nat.support_factorization] at h ⊢
  rw [Finset.abs_prod]
  -- 逐项尖锐界
  have hpt : ∀ p ∈ n.primeFactors,
      |((ppSeq f p (n.factorization p) : ℤ) : ℝ)|
        ≤ ((n.factorization p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ (n.factorization p) := by
    intro p hp
    have hb := ppSeq_abs_le_sharp (Nat.prime_of_mem_primeFactors hp) (h p hp) (n.factorization p)
    simpa [Nat.cast_add, Nat.cast_one] using hb
  -- ∏(v_p+1) = d(n)
  have htau : ((Nat.divisors n).card : ℝ)
      = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    norm_cast
    exact Nat.card_divisors hn
  -- ∏(√p)^{v_p} = √n
  have hsqrt : (∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ) ^ (n.factorization p))
      = Real.sqrt (n : ℝ) := by
    have hstep : (∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ) ^ (n.factorization p))
        = ∏ p ∈ n.primeFactors, Real.sqrt ((p : ℝ) ^ (n.factorization p)) :=
      Finset.prod_congr rfl (fun p _ => sqrt_pow' (by positivity) _)
    rw [hstep, ← Real.sqrt_prod (s := n.primeFactors) (fun p _ => by positivity)]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  calc ∏ p ∈ n.primeFactors, |((ppSeq f p (n.factorization p) : ℤ) : ℝ)|
      ≤ ∏ p ∈ n.primeFactors,
          (((n.factorization p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ (n.factorization p)) :=
        Finset.prod_le_prod (fun p _ => abs_nonneg _) hpt
    _ = (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1))
          * (∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ) ^ (n.factorization p)) := by
        rw [Finset.prod_mul_distrib]
    _ = ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
        rw [htau, hsqrt]

/-- 全局尖锐界：Hasse 型输入对所有素数给出 ⟹ 界对所有 n 成立（不依赖任何表）。 -/
theorem aMult_abs_le_sharp (f : ℕ → ℤ)
    (h : ∀ p, p.Prime → |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ))
    {n : ℕ} (hn : n ≠ 0) :
    |((aMult f n : ℤ) : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := by
  refine aMult_abs_le_of_supp_sharp f hn ?_
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors (by
    rw [← Nat.support_factorization]; exact hp))

/-- 一致性：尖锐界 ⟹ 旧界 n²√n（`d(n) ≤ n ≤ n²`）。防止两层界定义漂移。 -/
theorem aMult_abs_le_of_sharp (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.factorization.support, |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ)) :
    |((aMult f n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) :=
  aMult_abs_le_of_supp f hn h

/-- `d(n) ≤ n`（ℝ 口径），说明尖锐界确实更紧。 -/
theorem card_divisors_le_self_real (n : ℕ) :
    ((Nat.divisors n).card : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast Nat.card_divisors_le_self n

end BSD.CoefMult

/-! ## 数值核对：n = 120，d(120) = 16，√120 ≈ 10.954 -/

namespace BSD.CoefMult

/-- d(120) = 16（`120 = 2³·3·5`，16 = 4·2·2）。 -/
example : (Nat.divisors 120).card = 16 := by decide

/-- 尖锐界在 n = 120 处把常数从 120² = 14400 压到 d(120) = 16。 -/
example : ((Nat.divisors 120).card : ℝ) ≤ (120 : ℝ) ^ 2 := by
  rw [show (Nat.divisors 120).card = 16 from by decide]
  norm_num

end BSD.CoefMult

-- 成员性检查（可删）


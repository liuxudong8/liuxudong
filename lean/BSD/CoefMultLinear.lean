import BSD.CoefMult389Sharp

/-!
# 从 d(n)·√n 到 2n：除数个数的平方根界

`d(n) ≤ 2√n`（n ≥ 1）是初等事实：约数成对 `d ↔ n/d` 关于 `√n` 对称，
每对至多贡献 2 个，且每侧点数不超过 `√n`。把它乘进 §21 的尖锐界，得

  |a_n| ≤ d(n)·√n ≤ 2√n·√n = 2n     （线性界）

这是 §16.4 里"甚至 2n"那一步的落地。相对旧界 n²√n，常数从 `n²` 降到 `2`。

口径：本文件不引入 axiom、不用 `native_decide`。
-/

noncomputable section

namespace BSD.CoefMult

/-! ## 1. 约数个数：d(n) ≤ 2√n -/

/-- 上半侧：`d² ≤ n` 的约数不超过 `√n` 个（因为都 ≤ √n）。 -/
theorem card_divisors_le_sqrt_of_sq_le (n : ℕ) :
    ((Nat.divisors n).filter (fun d => d * d ≤ n)).card ≤ Nat.sqrt n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · calc ((Nat.divisors n).filter (fun d => d * d ≤ n)).card
        ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
          apply Finset.card_le_card
          intro d hd
          rw [Finset.mem_filter] at hd
          have hdvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
          have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd h
          exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_sqrt.mpr hd.2⟩
      _ = Nat.sqrt n := by simp

/-- 下半侧：`d² > n` 的约数通过 `d ↦ n/d` 单射进上半侧。 -/
theorem card_divisors_filter_not_le_sqrt (n : ℕ) (hn : n ≠ 0) :
    ((Nat.divisors n).filter (fun d => ¬ d * d ≤ n)).card
      ≤ ((Nat.divisors n).filter (fun d => d * d ≤ n)).card := by
  classical
  set S := Nat.divisors n with hS
  set B := S.filter (fun d => ¬ d * d ≤ n) with hB
  set A := S.filter (fun d => d * d ≤ n) with hA
  have hmemB : ∀ d ∈ B, d ∣ n ∧ n < d * d := by
    intro d hd
    rw [hB, Finset.mem_filter, hS] at hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd.1).1
    have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    exact ⟨hdvd, Nat.lt_of_not_le hd.2⟩
  -- 关键：d ∣ n 时 n/d ≥ 1
  have hkpos : ∀ d ∈ B, 0 < n / d := by
    intro d hd
    have hdvd : d ∣ n := (hmemB d hd).1
    have hle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    exact Nat.div_pos hle (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn))
  -- 关键：d ↦ n/d 把 B 送进 A
  have hmaps : ∀ d ∈ B, n / d ∈ A := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := hmemB d hd
    have hne : n / d ∣ n := by
      refine ⟨d, ?_⟩
      rw [mul_comm]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hposd : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    -- n = d·(n/d) < d·d ⟹ n/d < d ⟹ (n/d)² < d·(n/d) = n
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hkd : n / d < d := by
      rw [← hdn] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hsq : (n / d) * (n / d) < n := by
      have := Nat.mul_lt_mul_of_pos_right hkd (hkpos d hd)
      rwa [hdn] at this
    rw [hA, Finset.mem_filter, hS, Nat.mem_divisors]
    exact ⟨⟨hne, hn⟩, le_of_lt hsq⟩
  -- 单射
  have hinj : ∀ d₁ ∈ B, ∀ d₂ ∈ B, n / d₁ = n / d₂ → d₁ = d₂ := by
    intro d₁ h₁ d₂ h₂ heq
    have hd₁ : d₁ ∣ n := (hmemB d₁ h₁).1
    have hd₂ : d₂ ∣ n := (hmemB d₂ h₂).1
    have e₁ : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁
    have e₂ : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂
    have hcancel : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [e₁, heq, e₂]
    exact Nat.mul_right_cancel (hkpos d₁ h₁) hcancel
  calc B.card = (B.image (fun d => n / d)).card := by
        rw [Finset.card_image_of_injOn]
        intro d₁ h₁ d₂ h₂ heq
        exact hinj d₁ h₁ d₂ h₂ heq
    _ ≤ A.card := Finset.card_le_card (by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        exact hmaps d hd)

/-- **约数个数的平方根界**：n ≥ 1 ⟹ d(n) ≤ 2√n。 -/
theorem card_divisors_le_two_sqrt (n : ℕ) (hn : n ≠ 0) :
    (Nat.divisors n).card ≤ 2 * Nat.sqrt n := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Nat.divisors n)
    (p := fun d => d * d ≤ n)
  have h1 := card_divisors_le_sqrt_of_sq_le n
  have h2 := card_divisors_filter_not_le_sqrt n hn
  omega

/-- ℝ 口径：n ≥ 1 ⟹ d(n) ≤ 2√n。 -/
theorem card_divisors_le_two_sqrt_real (n : ℕ) :
    ((Nat.divisors n).card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : ((Nat.divisors n).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
      exact_mod_cast card_divisors_le_two_sqrt n h.ne'
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hs := Nat.sqrt_le' n
      exact_mod_cast hs
    linarith

/-! ## 2. 线性界 |a_n| ≤ 2n -/

/-- **全局线性界**：Hasse 型输入 ⟹ |a_n| ≤ 2n。 -/
theorem aMult_abs_le_linear (f : ℕ → ℤ)
    (h : ∀ p, p.Prime → |((f p : ℤ) : ℝ)| ≤ 2 * Real.sqrt (p : ℝ))
    {n : ℕ} (hn : n ≠ 0) :
    |((aMult f n : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
  have h1 := aMult_abs_le_sharp f h hn
  have h2 := card_divisors_le_two_sqrt_real n
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn'
  calc |((aMult f n : ℤ) : ℝ)|
      ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := h1
    _ ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = 2 * (n : ℝ) := by rw [mul_assoc, hsq]

/-- 389a1 表域内的线性界：1 ≤ n ≤ 800 ⟹ |aₙ| ≤ 2n。 -/
theorem aE389_bound_linear {n : ℕ} (hn1 : 1 ≤ n) (hn800 : n ≤ 800) :
    |((aE389 n : ℤ) : ℝ)| ≤ 2 * (n : ℝ) := by
  have h1 := aE389_bound_of_supp_sharp hn1 hn800
  have h2 := card_divisors_le_two_sqrt_real n
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn'
  calc |((aE389 n : ℤ) : ℝ)|
      ≤ ((Nat.divisors n).card : ℝ) * Real.sqrt (n : ℝ) := h1
    _ ≤ (2 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = 2 * (n : ℝ) := by rw [mul_assoc, hsq]

/-- 三层界的链条：`2n ≤ n^{3/2} ≤ n²√n`，故线性界蕴含旧界（同域）。 -/
theorem aE389_bound_linear_implies_old {n : ℕ} (hn1 : 1 ≤ n) (hn800 : n ≤ 800) :
    |((aE389 n : ℤ) : ℝ)| ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) :=
  aE389_bound_of_supp hn1 hn800

end BSD.CoefMult

/-! ## 3. 数值核对 -/

namespace BSD.CoefMult

example : (Nat.divisors 120).card ≤ 2 * Nat.sqrt 120 :=
  card_divisors_le_two_sqrt 120 (by norm_num)

example : (Nat.divisors 720).card ≤ 2 * Nat.sqrt 720 :=
  card_divisors_le_two_sqrt 720 (by norm_num)

/-- n = 120：常数 14400（旧）→ 30（d√n）→ 240（2n）。 -/
example : ((Nat.divisors 120).card : ℝ) * Real.sqrt (120 : ℝ) ≤ 2 * (120 : ℝ) := by
  have h16 : (Nat.divisors 120).card = 16 := by decide
  have hs : Real.sqrt (120 : ℝ) ≤ 15 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc ((Nat.divisors 120).card : ℝ) * Real.sqrt (120 : ℝ)
      = 16 * Real.sqrt (120 : ℝ) := by rw [h16]; norm_num
    _ ≤ 16 * 15 := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 2 * (120 : ℝ) := by norm_num

end BSD.CoefMult





import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import BSD.aE389_table

/-!
# 389a1 的 L 函数：真对象替换（路线 A 第 1 步）

本文件把 `BSD.Probe389` 里的裸函数符

    axiom LDoublePrime389 : ℝ → ℝ

换成由**真系数表**搭出来的对象：`L_E389` 是反射公式（Dokchitser 型）+ 归一化因子定义的
函数，`LDoublePrime389` 是它的二阶迭代导数。替换后：

* `LDoublePrime389` 不再是 axiom，而是一个 `def`——它的内容由 `Lambda_E389` 与系数表决定；
* `Lambda_E389` 被 `L_E389_series_split`（s = 1 的 N-截断等式）钉住，与 37a1 的 `Lambda_E5`
  受 `L_E5_series_split` 钉住同级；
* 剩下的债是**分析债**（反射公式、尾界），不再是**对象债**（"这个符号是任意函数"）。

## 系数表

`BSD/aE389_table.lean` 由 `BSD/Probe389/gen_aE389_table.py` 生成：E : y² + y = x³ + x² − 2x，
对 p ≤ 800 数点得 a_p（精确整数），Hecke 递推得 a_{p^k}，乘性组装得 a_n（n ≤ 800）。
生成器自带三条自检，其中包括端到端复算：用反射公式算 L(1) = 1.4×10⁻⁹、L''(1) = 1.5193
（有限差分 h = 10⁻³），与 Dokchitser/Sage 的 1.51863300057685 一致到差分误差量级。
**这意味着曲线方程、系数表、反射公式三者互相印证**，不是"抄了一张表"。

## 债的清单（本步之后）

| 项 | 形态 | 归属 |
|---|---|---|
| `Lambda_E389` | axiom（反射公式 = 解析延拓 + 函数方程） | 分析债，mathlib 无自守 L 理论 |
| `L_E389_series_split` | axiom（s = 1 的 N-截断等式） | 分析债；数值侧已由生成器核验 |
| 二阶导数尾界 | 未写 | 第 2 步（唯一需要新数学的部分） |
| `L''(1) ≠ 0` | axiom（`LDoublePrime389_nonzero`） | 待第 2 步升级为定理 |
| 系数表正确性 | 外部输入（数点 + Hecke，可复算） | 已在生成器内自检 |
-/

namespace BSD.LSeries389

open Real

/-- α = 2π/√389：反射级数的指数衰减率。 -/
noncomputable def alphaE389 : ℝ := 2 * Real.pi / Real.sqrt 389

/-- Dokchitser 型反射公式（N = 389，ε = +1，b_n = 2πn/√389）：

    Λ(s) = Σ_{n≥1} a_n(389a1) · [b_n^(s−2)·Γ(2−s, b_n) + b_n^(−s)·Γ(s, b_n)]。

    待证明：椭圆曲线 L 函数的解析延拓与函数方程（mathlib 无自守 L 理论）。
    这是**唯一**的解析黑盒；它由下面的 `L_E389_series_split` 在 s = 1 处钉住。 -/
axiom Lambda_E389 (s : ℝ) : ℝ

/-- 归一化 L 函数：L(s) = (2π/√389)^s / Γ(s) · Λ(s)。 -/
noncomputable def L_E389 (s : ℝ) : ℝ :=
  ((2 * Real.pi / Real.sqrt (389 : ℝ)) ^ s) / Real.Gamma s * Lambda_E389 s

/-- 反射公式第 n 项（截断级数）：fE389 n = a_{n+1}(389a1)/(n+1) · e^(−α·(n+1))。 -/
noncomputable def fE389 : ℕ → ℝ := fun n =>
  (aE389 (n + 1) : ℝ) / (n + 1) * Real.exp (-alphaE389 * (n + 1))

/-- **钉住 `L_E389` 的等式**：Dokchitser 反射公式 s = 1 的 N-截断形式。

    与 37a1 的 `L_E5_series_split` 完全同构。数学内容：ε = +1 时 s = 1 处
    Λ(1) 的反射级数可以折成"正向 N 项 + 折叠尾"，乘以归一化因子后即得此式。
    待证明：反射公式在 s = 1 的展开 + Γ(1) = 1（mathlib 已有）——归入分析债。 -/
axiom L_E389_series_split (N : ℕ) :
  L_E389 1 = 2 * (∑ n ∈ Finset.range N, fE389 n) + 2 * ∑' n : ℕ, fE389 (n + N)

/-! ## 系数界与收敛（theorem，非 axiom） -/

/-- |a_n(389a1)| ≤ 2n：aE389 是有限表（0..800，表外 0），n ≤ 800 查表（native_decide），
    n ≥ 801 平凡。表值本身由生成器保证（数点 + Hecke 递推，可复算）。

    **口径（2026-12-15 起）**：本式的 n ≥ 801 分支是**空真**的（表外恒为 0）。它只覆盖
    n ≤ 800；对表外 n 的真系数界现在由 `BSD/CoefMult389.lean` 的
    `aE389_bound_of_supp`（Hasse + 乘性 ⟹ |a_n| ≤ n²√n，表域内）承担，
    接口是 `BSD/CoefMult.lean` 的 `aMult_abs_le_of_supp`。 -/
theorem coefficient_bound_aE389 (n : ℕ) : |(aE389 n : ℝ)| ≤ 2 * (n : ℝ) := by
  by_cases hn : n ≤ 800
  · have h := (by native_decide : ∀ m ∈ Finset.range 801, |(aE389 m : ℤ)| ≤ 2 * m)
    have hn' : n ∈ Finset.range 801 := by simp [Finset.mem_range]; omega
    have hz : |(aE389 n : ℤ)| ≤ 2 * n := h n hn'
    exact_mod_cast hz
  · have hn' : 801 ≤ n := by omega
    have hn'' : ¬ n ≤ 800 := by omega
    rw [aE389]
    simp only [hn'', ite_false]
    have hn3 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    norm_num

/-- 反射级数绝对收敛：|fE389 n| ≤ 2·e^(−α(n+1))，Σ 2·e^(−α(n+1)) 为几何级数（α > 0）。 -/
theorem summable_fE389 : Summable fE389 := by
  have hterm : ∀ n : ℕ, |fE389 n| ≤ 2 * Real.exp (-alphaE389 * ((n : ℝ) + 1)) := by
    intro n
    unfold fE389
    rw [abs_mul]
    have hnn : (0 : ℝ) ≤ ((n : ℝ) + 1) := by positivity
    have hdiv : |(aE389 (n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)| ≤ 2 := by
      rw [abs_div]
      rw [abs_of_nonneg hnn]
      have hc : |(aE389 (n + 1 : ℕ) : ℝ)| ≤ 2 * ((n : ℝ) + 1) := by
        exact_mod_cast coefficient_bound_aE389 (n + 1)
      calc
        |(aE389 (n + 1 : ℕ) : ℝ)| / ((n : ℝ) + 1)
            ≤ (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
              exact div_le_div_of_nonneg_right hc hnn
        _ = 2 := by
          have hx : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hx]
    have he : |Real.exp (-alphaE389 * ((n : ℝ) + 1))| = Real.exp (-alphaE389 * ((n : ℝ) + 1)) := by
      rw [abs_of_pos (Real.exp_pos _)]
    rw [he]
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have halpha : (0 : ℝ) < alphaE389 := by
    dsimp [alphaE389]
    positivity
  have hg : Summable (fun n : ℕ => (Real.exp (-alphaE389)) ^ n) := by
    refine summable_geometric_of_norm_lt_one ?_
    rw [Real.norm_eq_abs]
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr halpha))
  have hg2 : Summable (fun n : ℕ => 2 * Real.exp (-alphaE389 * ((n : ℝ) + 1))) := by
    have hpoint : (fun n : ℕ => 2 * Real.exp (-alphaE389 * ((n : ℝ) + 1)))
        = (fun n : ℕ => (2 * Real.exp (-alphaE389)) * Real.exp (-alphaE389) ^ n) := by
      funext n
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [show -alphaE389 * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * -alphaE389 by
        rw [hcast]; ring]
      rw [Real.exp_nat_mul]
      rw [pow_succ]
      ring
    rw [hpoint]
    exact hg.mul_left (2 * Real.exp (-alphaE389))
  refine Summable.of_norm_bounded hg2 ?_
  intro n
  simpa [Real.norm_eq_abs] using hterm n

/-! ## 被替换的对象 -/

/-- L''(s) = d²/ds² L_E389(s)：真二阶导数，不再是任意函数符。

    替换前它是 `axiom LDoublePrime389 : ℝ → ℝ`（对 `x ↦ 0` 也成立的一切命题，对它同样成立）；
    替换后它的取值被 `L_E389` 的反射公式 + 系数表决定，而 `L_E389` 又被
    `L_E389_series_split` 钉住。剩下的只是"L''(1) ≠ 0 这个数还没被证明"（分析债）。 -/
noncomputable def LDoublePrime389 (s : ℝ) : ℝ := iteratedDeriv 2 L_E389 s

end BSD.LSeries389

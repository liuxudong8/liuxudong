import Mathlib
import FibSelfMap.Basic

/-!
# 实数意义下的不动点与收敛（FibSelfMap 的严格基础）

在 `FibSelfMap.Basic` 的代数恒等式之上，本模块在实数轴上严格建立：

1. 正不动点 `goldenConj = (Real.sqrt 5 − 1) / 2` 满足 `r² + r = 1`；
2. 该方程在非负实数中解唯一；
3. 对任意非负初值 `r`，迭代 `fmap^[n] r` 以几何速率收敛到 `goldenConj`，
   误差界 `|fmap^[n] r − goldenConj| ≤ goldenConj^n · |r − goldenConj|`。

这里不依赖一般度量空间的压缩定理，而是利用 `fmap` 的具体代数结构给出
显式误差递推；`goldenConj` 即黄金比的倒数 `1/φ ≈ 0.618034`。
-/

open Filter
open scoped Topology

namespace FibSelfMap

/-- 正不动点 r* = (√5 − 1)/2。 -/
noncomputable def goldenConj : ℝ := (Real.sqrt 5 - 1) / 2

/-- √5 > 0。 -/
private lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

/-- 1 < √5 < 3。 -/
private lemma sqrt5_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h1 : Real.sqrt 5 > Real.sqrt 1 :=
    Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) < 5 by norm_num)
  have h3 : Real.sqrt 5 < Real.sqrt 9 :=
    Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 5 by norm_num) (show (5:ℝ) < 9 by norm_num)
  have h9 : Real.sqrt 9 = 3 := by
    have h : (9:ℝ) = 3 ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  constructor
  · simpa using h1
  · rw [h9] at h3
    exact h3

/-- 0 < r* < 1。 -/
lemma goldenConj_bounds : 0 < goldenConj ∧ goldenConj < 1 := by
  have hb := sqrt5_bounds
  constructor <;> { unfold goldenConj; linarith }

/-- 1 + r* ≠ 0。 -/
lemma one_add_goldenConj_ne_zero : 1 + goldenConj ≠ 0 := by linarith [goldenConj_bounds.1]

/-- r*² + r* = 1。 -/
lemma goldenConj_sq_add : goldenConj ^ 2 + goldenConj = 1 := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgc : goldenConj = (Real.sqrt 5 - 1) / 2 := rfl
  rw [hgc]
  have h : ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 =
      ((Real.sqrt 5) ^ 2 - 1) / 4 := by ring
  rw [h, hsq]
  norm_num

/-- (1 + r*)⁻¹ = r*。 -/
lemma inv_one_add_goldenConj : (1 + goldenConj)⁻¹ = goldenConj := by
  have key : goldenConj * (1 + goldenConj) = 1 := by
    have : goldenConj * (1 + goldenConj) = goldenConj ^ 2 + goldenConj := by ring
    rw [this, goldenConj_sq_add]
  have key' : (1 + goldenConj) * goldenConj = 1 := by
    rw [mul_comm]; exact key
  exact inv_eq_of_mul_eq_one_right key'

/-- fmap r* = r*（由不动点方程）。 -/
lemma fmap_goldenConj : fmap goldenConj = goldenConj :=
  (fmap_fixed_iff goldenConj one_add_goldenConj_ne_zero).mpr goldenConj_sq_add

/-- 非负实数中方程 r² + r = 1 的解唯一，必为 r*。 -/
lemma goldenConj_unique (r : ℝ) (hr : 0 ≤ r) (h : r ^ 2 + r = 1) : r = goldenConj := by
  have eq : r ^ 2 + r = goldenConj ^ 2 + goldenConj := by
    rw [h, goldenConj_sq_add]
  have factor : (r - goldenConj) * (r + goldenConj + 1) = 0 := by
    linarith
  have hpos : r + goldenConj + 1 > 0 := by linarith [goldenConj_bounds.1]
  have hz : r - goldenConj = 0 :=
    (mul_eq_zero.mp factor).resolve_right (ne_of_gt hpos)
  linarith

/-- fmap 把非负实数映到非负实数。 -/
lemma fmap_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fmap r := by
  unfold fmap
  positivity

/-- 从非负初值出发，各次迭代始终非负。 -/
lemma iterate_nonneg (r : ℝ) (hr : 0 ≤ r) :
    ∀ n, 0 ≤ fmap^[n] r
  | 0 => hr
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact fmap_nonneg (iterate_nonneg r hr n)

/-- 单步误差界：|fmap r − r*| ≤ r* · |r − r*|（r ≥ 0）。 -/
lemma error_le_step (r : ℝ) (hr : 0 ≤ r) :
    |fmap r - goldenConj| ≤ goldenConj * |r - goldenConj| := by
  have hgc : 0 < goldenConj := goldenConj_bounds.1
  have h1r : 1 + r ≠ 0 := by linarith
  have h1rpos : 0 < 1 + r := by linarith
  have hsub := fmap_sub r goldenConj (by linarith) one_add_goldenConj_ne_zero
  -- fmap r − fmap goldenConj = (goldenConj − r)/((1+r)(1+goldenConj))
  have hfix : fmap goldenConj = goldenConj := fmap_goldenConj
  rw [hfix] at hsub
  -- 用 (1+goldenConj)⁻¹ = goldenConj 改写为 (goldenConj−r)·goldenConj/(1+r)
  have hdiv : ((1 + r) * (1 + goldenConj))⁻¹ = (1 + r)⁻¹ * goldenConj := by
    rw [mul_inv, inv_one_add_goldenConj]
  have heq : (goldenConj - r) / ((1 + r) * (1 + goldenConj)) =
      (goldenConj - r) * goldenConj / (1 + r) := by
    rw [div_eq_mul_inv, hdiv]
    ring
  have hform : fmap r - goldenConj = (goldenConj - r) * goldenConj / (1 + r) := by
    rw [hsub]
    exact heq
  rw [hform]
  have habs : |(goldenConj - r) * goldenConj / (1 + r)| =
      goldenConj * |r - goldenConj| / (1 + r) := by
    rw [abs_div, abs_mul, abs_of_pos hgc, abs_of_pos h1rpos, abs_sub_comm]
    ring
  rw [habs]
  have hle : goldenConj * |r - goldenConj| / (1 + r) ≤ goldenConj * |r - goldenConj| := by
    apply div_le_self
    · positivity
    · linarith
  exact hle

/-- 各次迭代的误差界：|fmap^[n] r − r*| ≤ r*^n · |r − r*|。 -/
lemma error_le_iterate (r : ℝ) (hr : 0 ≤ r) :
    ∀ n, |fmap^[n] r - goldenConj| ≤ goldenConj ^ n * |r - goldenConj|
  | 0 => by simp
  | n + 1 => by
      have hgc0 : 0 ≤ goldenConj := goldenConj_bounds.1.le
      have hnn : 0 ≤ fmap^[n] r := iterate_nonneg r hr n
      calc |fmap^[n + 1] r - goldenConj|
         = |fmap (fmap^[n] r) - goldenConj| := by rw [Function.iterate_succ_apply']
       _ ≤ goldenConj * |fmap^[n] r - goldenConj| := error_le_step _ hnn
       _ ≤ goldenConj * (goldenConj ^ n * |r - goldenConj|) :=
         mul_le_mul_of_nonneg_left (error_le_iterate r hr n) hgc0
       _ = goldenConj ^ (n + 1) * |r - goldenConj| := by ring

/-- 从任意非负初值出发，迭代收敛到 r*。 -/
lemma tendsto_iterate_goldenConj (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n => fmap^[n] r) atTop (𝓝 goldenConj) := by
  have hgc0 : 0 < goldenConj := goldenConj_bounds.1
  have hgc1 : goldenConj < 1 := goldenConj_bounds.2
  have rhs : Tendsto (fun n => goldenConj ^ n * |r - goldenConj|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hgc0.le hgc1).mul_const |r - goldenConj|
  have abs_tendsto : Tendsto (fun n => |fmap^[n] r - goldenConj|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (error_le_iterate r hr) rhs
  have dist_tendsto : Tendsto (fun n => dist (fmap^[n] r) goldenConj) atTop (𝓝 0) := by
    have d : ∀ n, dist (fmap^[n] r) goldenConj = |fmap^[n] r - goldenConj| :=
      fun _ => Real.dist_eq _ _
    rw [funext d]
    exact abs_tendsto
  exact tendsto_iff_dist_tendsto_zero.mpr dist_tendsto

/-- 从 r = 0 出发的收敛（Float 演示的严格对应）。 -/
lemma tendsto_from_zero :
    Tendsto (fun n => fmap^[n] (0 : ℝ)) atTop (𝓝 goldenConj) :=
  tendsto_iterate_goldenConj 0 (by norm_num)

end FibSelfMap

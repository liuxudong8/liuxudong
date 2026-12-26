import Mathlib
import FibSelfMap.Basic
import FibSelfMap.Real

/-!
# 离散词频比与实数不动点的连接

本模块把组合层面的离散量与 `FibSelfMap.Real` 的实数极限严格接起来：

1. 从 `0` 出发的 `fmap` 轨道恰好就是相邻 Fibonacci 数之比：
   `fmap^[n] 0 = F_n / F_{n+1}`（依次为 0, 1, 1/2, 2/3, 3/5, 5/8, …）；
2. 迭代词 `w_n` 中字母 `A` 的出现频率
   `countA(w_n) / length(w_n)` 等于 `F_n / F_{n+1}`；
3. 复用 `tendsto_from_zero`，二者都收敛到正不动点 `goldenConj = 1/φ`。

于是“离散词频”与“实数极限”不是两个并列的数值观察，而是同一条
`fmap` 轨道的两种写法。
-/

open Filter
open scoped Topology

namespace FibSelfMap

/-- Fibonacci 数从 `F_1` 起恒为正：`∀ n, 0 < F_{n+1}`。 -/
lemma fib_succ_pos : ∀ n, 0 < fib (n + 1)
  | 0 => by simp [fib]
  | n + 1 => by
      have hrec : fib (n + 2) = fib n + fib (n + 1) := by simp [fib]
      rw [hrec]
      exact Nat.add_pos_right (fib n) (fib_succ_pos n)

/-- 作为实数，`F_{n+1}` 非零（除法的前提）。 -/
private lemma fib_succ_cast_ne_zero (n : ℕ) : (fib (n + 1) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (fib_succ_pos n).ne'

/-- 关键恒等式：`fmap^[n] 0 = F_n / F_{n+1}`。 -/
lemma fmap_iterate_eq_fib_ratio :
    ∀ n, fmap^[n] (0 : ℝ) = (fib n : ℝ) / (fib (n + 1) : ℝ)
  | 0 => by
      have h0 : (fib 0 : ℝ) = 0 := by simp [fib]
      rw [h0]
      simp
  | n + 1 => by
      have hpos : (fib (n + 1) : ℝ) ≠ 0 := fib_succ_cast_ne_zero n
      have hsumne : (fib n : ℝ) + fib (n + 1) ≠ 0 := by positivity
      rw [Function.iterate_succ_apply', fmap_iterate_eq_fib_ratio n]
      unfold fmap
      have hrec : fib (n + 2) = fib n + fib (n + 1) := by simp [fib]
      rw [hrec]
      apply inv_eq_of_mul_eq_one_right
      field_simp [hpos, hsumne]
      rw [Nat.cast_add]
      ring

/-- 词 `w_n` 中 `A` 的出现频率等于 `F_n / F_{n+1}`。 -/
lemma word_A_freq_eq (n : ℕ) :
    (countA (w n) : ℝ) / List.length (w n) =
      (fib n : ℝ) / (fib (n + 1) : ℝ) := by
  rw [countA_w n, length_w n]

/-- 相邻 Fibonacci 数之比收敛到正不动点 `goldenConj`。 -/
lemma fib_ratio_tendsto :
    Tendsto (fun n => (fib n : ℝ) / (fib (n + 1) : ℝ)) atTop (𝓝 goldenConj) :=
  tendsto_from_zero.congr fun n => fmap_iterate_eq_fib_ratio n

/-- 词 `w_n` 中 `A` 的出现频率收敛到 `goldenConj`。 -/
lemma word_A_freq_tendsto :
    Tendsto (fun n => (countA (w n) : ℝ) / List.length (w n)) atTop
      (𝓝 goldenConj) :=
  fib_ratio_tendsto.congr fun n => (word_A_freq_eq n).symm

end FibSelfMap

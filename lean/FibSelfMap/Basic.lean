import Mathlib

/-!
# 全 1 连分数替换的自映射与不动点（Fibonacci 自复制）

二字母替换规则 `A → AB, B → A`。迭代词满足 `w_{n+2} = w_{n+1} ++ w_n`，
其中 `A`、`B` 的计数为 Fibonacci 数；频率比 `r = b/a` 的递推为
`f(r) = 1/(1+r)`，其正不动点满足 `r² + r = 1`（即 `r* = 1/φ`），
且 `f` 在该点的收缩因子为 `(1+r*)⁻² = r*² = φ⁻² < 1`。

本模块用 Mathlib 提供的 `Field` 层级与 `linarith`/`field_simp`/`ring` 等 tactic：

* 替换、迭代词、Fibonacci 计数给出完整证明；
* 不动点方程与收缩因子给出在任意 `Field` 上的代数恒等式；
* 数值收敛用 `Float` 演示，属于计算检查而非证明。

实数意义下的存在性与收敛（`√5`、Banach 压缩映射定理）留给后续模块处理。
-/

namespace FibSelfMap

/-- 二字母表。 -/
inductive Letter : Type
  | A : Letter
  | B : Letter
  deriving DecidableEq, Repr

/-- 单字母替换：`A → AB`，`B → A`。 -/
def subLetter : Letter → List Letter
  | Letter.A => [Letter.A, Letter.B]
  | Letter.B => [Letter.A]

/-- 对整个词的替换：逐字母替换后拼接。 -/
def subst : List Letter → List Letter
  | [] => []
  | x :: xs => subLetter x ++ subst xs

/-- Fibonacci 数：`F₀ = 0`，`F₁ = 1`，`F_{n+2} = F_n + F_{n+1}`。 -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- 迭代词：`w₀ = [B]`，`w₁ = [A]`，`w_{n+2} = w_{n+1} ++ w_n`。 -/
def w : Nat → List Letter
  | 0 => [Letter.B]
  | 1 => [Letter.A]
  | n + 2 => w (n + 1) ++ w n

/-- 替换与词的拼接可交换：`subst (l₁ ++ l₂) = subst l₁ ++ subst l₂`。 -/
lemma subst_append (l₁ l₂ : List Letter) :
    subst (l₁ ++ l₂) = subst l₁ ++ subst l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [subst, ih, List.append_assoc]

/-- 一次替换正好把 `w_n` 送到 `w_{n+1}`：`subst(w_n) = w_{n+1}`。 -/
lemma subst_w : ∀ n, subst (w n) = w (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show subst (w (n + 1) ++ w n) = w (n + 2) ++ w (n + 1)
      rw [subst_append, subst_w (n + 1), subst_w n]

/-- 词中 `A` 的个数。 -/
def countA : List Letter → Nat
  | [] => 0
  | Letter.A :: xs => 1 + countA xs
  | Letter.B :: xs => countA xs

/-- 词中 `B` 的个数。 -/
def countB : List Letter → Nat
  | [] => 0
  | Letter.A :: xs => countB xs
  | Letter.B :: xs => 1 + countB xs

/-- `A` 计数对拼接可加。 -/
lemma countA_append (l₁ l₂ : List Letter) :
    countA (l₁ ++ l₂) = countA l₁ + countA l₂ := by
  induction l₁ with
  | nil => simp [countA]
  | cons x xs ih => cases x <;> simp [countA, ih] <;> ring

/-- `w_n` 中 `A` 的个数恰为 `F_n`。 -/
lemma countA_w : ∀ n, countA (w n) = fib n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show countA (w (n + 1) ++ w n) = fib n + fib (n + 1)
      rw [countA_append, countA_w (n + 1), countA_w n]
      ring

/-- `w_n` 的长度恰为 `F_{n+1}`。 -/
lemma length_w : ∀ n, List.length (w n) = fib (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      show List.length (w (n + 1) ++ w n) = fib (n + 1) + fib (n + 2)
      rw [List.length_append, length_w (n + 1), length_w n]
      ring

/-- 任意词中 `A`、`B` 计数之和等于长度。 -/
lemma counts_sum (l : List Letter) : countA l + countB l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp only [countA, countB, List.length_cons]
      linarith
    · simp only [countA, countB, List.length_cons]
      linarith

/-- `w_n` 中 `B` 的个数为 `F_{n+1} − F_n`（`n = 0` 时亦成立）。 -/
lemma countB_w (n : Nat) : countB (w n) = fib (n + 1) - fib n := by
  have h : countA (w n) + countB (w n) = (w n).length := counts_sum (w n)
  rw [length_w n, countA_w n] at h
  omega

section FieldDynamics

variable {α : Type _} [Field α]

/-- 频率比递推：`f(r) = 1/(1+r)`。 -/
def fmap (r : α) : α := (1 + r)⁻¹

/-- 差值恒等式：`f(r) − f(s) = (s − r) / ((1+r)(1+s))`。 -/
lemma fmap_sub (r s : α) (hr : 1 + r ≠ 0) (hs : 1 + s ≠ 0) :
    fmap r - fmap s = (s - r) / ((1 + r) * (1 + s)) := by
  unfold fmap
  field_simp [hr, hs]
  ring

/-- 不动点方程：`f(r) = r` 当且仅当 `r² + r = 1`。 -/
lemma fmap_fixed_iff (r : α) (hr : 1 + r ≠ 0) :
    fmap r = r ↔ r ^ 2 + r = 1 := by
  constructor
  · intro h
    unfold fmap at h
    have key : (1 + r) * (1 + r)⁻¹ = (1 + r) * r := by rw [h]
    rw [mul_inv_cancel₀ hr] at key
    have eq : (1 + r) * r = r ^ 2 + r := by ring
    rw [eq] at key
    exact key.symm
  · intro h
    have key : (1 + r) * r = 1 := by
      have eq : (1 + r) * r = r ^ 2 + r := by ring
      rw [eq]
      exact h
    exact inv_eq_of_mul_eq_one_right key

/-- 收缩因子：在不动点处 `(1+r)⁻² = r²`。 -/
lemma fmap_contraction_sq (r : α) (_hr : 1 + r ≠ 0) (h : fmap r = r) :
    ((1 + r)⁻¹) ^ 2 = r ^ 2 := by
  unfold fmap at h
  rw [h]

end FieldDynamics

section FloatDemo

/-- `Float` 版递推，仅用于数值演示。 -/
def fmapF (r : Float) : Float := 1.0 / (1.0 + r)

/-- 从初值 `r` 出发迭代 `n` 次。 -/
def iterF : Nat → Float → Float
  | 0 => fun r => r
  | n + 1 => fun r => fmapF (iterF n r)

-- 迭代 20 次的比值，应接近 1/φ ≈ 0.618034
#eval iterF 20 0.0

-- 不动点处的收缩因子，应接近 φ⁻² ≈ 0.381966
#eval (iterF 20 0.0) ^ 2

end FloatDemo

end FibSelfMap

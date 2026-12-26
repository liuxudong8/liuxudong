import Mathlib

/-!
# SU(2) 自旋标号、三腿可容许性与张量积分解（第一层）

自旋网络中的自旋是半整数。为避免半整数运算，用自然数 `n` 标记自旋 `n/2`：
`n = 0, 1, 2, 3, …` 对应自旋 `0, 1/2, 1, 3/2, …`，其表示维数为 `n + 1`。

本模块建立：

1. 三腿耦合的可容许性 `admissible a b c`（三角条件 + 奇偶条件）；
2. 张量积 `a ⊗ b` 的耦合标号列表 `couplings a b`，步长为 `2`；
3. Clebsch–Gordan 级数的维度恒等式
   `(a + 1) * (b + 1) = List.sum (List.map dim (couplings a b))`，
   即张量积维数等于各不可约分量维数之和。

这里只处理表示范畴的标号与维数（纯自然数算术），具体的 CG 系数、
intertwiner 与 6j 留给后续模块。全部求和显式使用 `List.sum`/`List.map`。
-/

namespace SU2

/-- 自然数绝对差 `|a − b|`（用 max/min 定义，避免依赖具体库版本命名）。 -/
def absDiff (a b : ℕ) : ℕ := max a b - min a b

/-- 自旋标号 `n` 对应不可约表示的维数 `2(n/2)+1 = n+1`。 -/
def dim (n : ℕ) : ℕ := n + 1

/-- 三腿耦合可容许性：三角条件 `|a−b| ≤ c ≤ a+b` 且 `a+b+c` 为偶数。 -/
def admissible (a b c : ℕ) : Prop :=
  absDiff a b ≤ c ∧ c ≤ a + b ∧ (a + b + c) % 2 = 0

/-- 张量积 `a ⊗ b` 出现的耦合自旋：从 `|a−b|` 起、步长 `2`、到 `a+b` 止。 -/
def couplings (a b : ℕ) : List ℕ :=
  List.map (fun k : ℕ => absDiff a b + 2 * k)
    (List.range (min a b + 1))

/-- 仿射序列求和：`∑_{k=0}^{d} (lo + 2k + 1) = (d+1)(lo + d + 1)`。 -/
private lemma sum_affine_range (lo d : ℕ) :
    List.sum (List.map (fun k : ℕ => lo + 2 * k + 1) (List.range (d + 1))) =
      (d + 1) * (lo + d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [mul_add, add_mul]
      ring

/-- 自然数算术：把 (min, absDiff) 形式还原为 (a,b) 形式（用 sub_add_cancel，不靠 ring）。 -/
private lemma final_arith (a b : ℕ) :
    (a + 1) * (b + 1) =
      (min a b + 1) * (absDiff a b + min a b + 1) := by
  cases' le_total a b with h h
  · -- a ≤ b
    have hmin : min a b = a := min_eq_left h
    have hmax : max a b = b := max_eq_right h
    have hdiff : absDiff a b = b - a := by
      unfold absDiff
      rw [hmax, hmin]
    rw [hmin, hdiff]
    have hcancel : (b - a) + a = b := Nat.sub_add_cancel h
    rw [hcancel]
  · -- b ≤ a
    have hmin : min a b = b := min_eq_right h
    have hmax : max a b = a := max_eq_left h
    have hdiff : absDiff a b = a - b := by
      unfold absDiff
      rw [hmax, hmin]
    rw [hmin, hdiff]
    have hcancel : (a - b) + b = a := Nat.sub_add_cancel h
    rw [hcancel]
    exact mul_comm _ _

/-- 张量积的 CG 维度恒等式：维数等于各耦合分量维数之和。 -/
theorem tensorProduct_dim (a b : ℕ) :
    (a + 1) * (b + 1) = List.sum (List.map dim (couplings a b)) := by
  have hmap : List.map dim (couplings a b) =
      List.map (fun k : ℕ => absDiff a b + 2 * k + 1)
        (List.range (min a b + 1)) := by
    show List.map dim (List.map (fun k : ℕ => absDiff a b + 2 * k)
              (List.range (min a b + 1))) = _
    rw [List.map_map]
    rfl
  rw [hmap, sum_affine_range (absDiff a b) (min a b)]
  exact final_arith a b

end SU2

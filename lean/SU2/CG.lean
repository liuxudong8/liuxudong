import Mathlib
import Mathlib.Tactic.FinCases
import SU2.Spin

/-!
# Clebsch–Gordan 基与具体线性映射（SU(2) 第二层）

本版 Mathlib 中基的结构名为 `Module.Basis`，相关构造器在 `Module.Basis` 命名空间下。

本层把第一层的“耦合标号”升级为带系数的具体线性映射。

1. 定义自旋 `n` 的表示载体 `V K n = Fin(n+1) → K` 及其标准基 `basisV`；
2. 用“基指标对上的函数” `VPair K a b` 作为 `V a ⊗ V b` 的具体模型
   （与代数张量积典范同构，避免直接操作 TensorProduct）；
3. 给定 CG 系数函数 `coeff`，`cgMap` 构造出唯一的线性映射
   `V K c →ₗ[K] VPair K a b`，把 `c` 的基向量映到带系数的基组合；
4. 给出最干净的非平凡实例：自旋 `1/2 ⊗ 1/2` 的单重态
   `(|↑↓⟩ − |↓↑⟩)/√2`，并验证其反对称性与归一化。

这里的 `cgMap` 就是 intertwiner 的具体载体；等后续定义 SU(2) 群作用后，
再补“与群作用交换”的等变性证明。
-/

namespace SU2

universe u

/-- 自旋 n 的表示载体：Fin(n+1) 上的 K-值函数，维数 n+1。 -/
abbrev V (K : Type u) (n : ℕ) : Type u := Fin (n + 1) → K

/-- `V K n` 的标准基（第 i 个基向量在 i 处取 1，其余为 0）。 -/
noncomputable def basisV (K : Type u) [Semiring K] (n : ℕ) :
    Module.Basis (Fin (n + 1)) K (V K n) :=
  Pi.basisFun K (Fin (n + 1))

/-- `V a ⊗ V b` 的具体模型：对基指标对的函数。 -/
abbrev VPair (K : Type u) (a b : ℕ) : Type u :=
  (Fin (a + 1) × Fin (b + 1)) → K

/-- 由 CG 系数函数构造的具体线性映射：把 `V K c` 映到 `VPair K a b`。 -/
noncomputable def cgMap {K : Type u} [Field K] (a b c : ℕ)
    (coeff : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → K) :
    V K c →ₗ[K] VPair K a b :=
  Module.Basis.constr (basisV K c) K fun m ij => coeff ij.1 ij.2 m

/-- `cgMap` 在任意向量上的逐点求值：系数与坐标乘积之和。 -/
lemma cgMap_apply {K : Type u} [Field K] (a b c : ℕ)
    (coeff : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → K)
    (v : V K c) (ij : Fin (a + 1) × Fin (b + 1)) :
    cgMap a b c coeff v ij =
      ∑ m : Fin (c + 1), coeff ij.1 ij.2 m * v m := by
  show (Module.Basis.constr (basisV K c) K fun m p => coeff p.1 p.2 m) v ij = _
  have h := Module.Basis.constr_apply_fintype (S := K) (b := basisV K c)
      (f := fun m : Fin (c + 1) => fun p : Fin (a + 1) × Fin (b + 1) => coeff p.1 p.2 m) (x := v)
  rw [h]
  have heval : ∀ (m : Fin (c + 1)), (basisV K c).equivFun v m = v m := by
    intro m
    rw [basisV, Pi.basisFun_equivFun]
    rfl
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [heval m]
  ring

/-- `cgMap` 在基向量上的求值：直接得到对应系数列。 -/
@[simp]
lemma cgMap_basis {K : Type u} [Field K] (a b c : ℕ)
    (coeff : Fin (a + 1) → Fin (b + 1) → Fin (c + 1) → K)
    (m : Fin (c + 1)) :
    cgMap a b c coeff (basisV K c m) = fun ij => coeff ij.1 ij.2 m :=
  Module.Basis.constr_basis (basisV K c) K _ m

/-- 单重态系数：(|↑↓⟩ − |↓↑⟩)/√2，其余基对为 0。 -/
noncomputable def singletCoeff : Fin 2 → Fin 2 → Fin 1 → ℝ
  | 0, 1, _ => (Real.sqrt 2)⁻¹
  | 1, 0, _ => -((Real.sqrt 2)⁻¹)
  | _, _, _ => 0

/-- 自旋 1/2 ⊗ 1/2 → 自旋 0 的具体线性映射（单重态）。 -/
noncomputable def singletMap : V ℝ 0 →ₗ[ℝ] VPair ℝ 1 1 :=
  cgMap 1 1 0 singletCoeff

/-- 单重态系数对两个指标反对称。 -/
lemma singletCoeff_antisym (i j : Fin 2) (m : Fin 1) :
    singletCoeff j i m = -singletCoeff i j m := by
  fin_cases i <;> fin_cases j <;> simp [singletCoeff]

/-- 单重态系数平方和为 1（归一化）。 -/
lemma singletCoeff_norm_sq :
    ∑ p : Fin 2 × Fin 2, (singletCoeff p.1 p.2 0) ^ 2 = 1 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have puniv : (Finset.univ : Finset (Fin 2 × Fin 2)) =
      Finset.univ ×ˢ Finset.univ := by ext ⟨i, j⟩; simp
  rw [puniv, Finset.sum_product]
  simp [Fin.sum_univ_succ, singletCoeff]
  field_simp [h2]
  ring

end SU2

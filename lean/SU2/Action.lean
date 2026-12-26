import Mathlib
import Mathlib.Tactic.FinCases
import SU2.Spin
import SU2.CG
import SU2.Recoupling

/-!
# SU(2) 群作用与等变性（第四层）

本层把前面的具体线性映射接到群作用上。

* 具体群 `SU2Group K` 取行列式为 1 的 2×2 矩阵 `Matrix.SpecialLinearGroup`。
  SU(2) 是它在 ℂ 上的酉紧形式；而这里的等变性只用到 `det = 1`，
  故代数上对 SL(2) 成立，无需解析的 Wigner 矩阵。
* `fundRep` 是自旋 1/2 载体 `V K 1` 上的基础表示（矩阵乘向量）；
* `pairActionMap` / `pairRep` 是 `VPair K 1 1` 上的张量积作用 `g ⊗ g`；
* 主定理 `pairAction_singlet`：单重态在 `g ⊗ g` 下不变，
  即 `(g ⊗ g) ε = det(g) ε = ε`。这正是 singletMap 的等变性。

一般自旋的 cgMap/fMove 等变性按同一 `IsIntertwiningMap` 条件推广，后续接入。
-/

namespace SU2

universe u

/-- 具体群：det=1 的 2×2 矩阵（SL2）。 -/
abbrev SU2Group (K : Type u) [CommRing K] : Type u :=
  Matrix.SpecialLinearGroup (Fin 2) K

/-- 自旋 1/2 载体上的基础表示：矩阵乘向量。 -/
noncomputable def fundRep (K : Type u) [Field K] :
    Representation K (SU2Group K) (V K 1) :=
  { toFun := fun g => (Matrix.SpecialLinearGroup.toLin' g : V K 1 →ₗ[K] V K 1)
    map_one' := by simp; exact Module.End.one_eq_id.symm
    map_mul' := fun _ _ => by simp }

/-- 点作用：(A ⊗ A) f 在 (i,j) 处，命名分量、嵌套求和。 -/
def pairActionFun (K : Type u) [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (f : (Fin 2 × Fin 2) → K) (i j : Fin 2) : K :=
  ∑ k : Fin 2, ∑ l : Fin 2, A i k * A j l * f (k, l)

/-- 固定矩阵 A 在 VPair 上的张量积作用 A ⊗ A（线性映射）。 -/
noncomputable def pairActionMap (K : Type u) [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    VPair K 1 1 →ₗ[K] VPair K 1 1 :=
  { toFun := fun f p => pairActionFun K A f p.1 p.2
    map_add' := fun f g => by
      funext p
      simp [pairActionFun, Finset.sum_add_distrib]; ring
    map_smul' := fun c f => by
      funext p
      simp [pairActionFun, smul_eq_mul]; ring }

/-- 点形式：(A ⊗ A) f 在 ij 处的值（嵌套求和）。 -/
theorem pairActionMap_apply (K : Type u) [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (f : VPair K 1 1) (ij : Fin 2 × Fin 2) :
    pairActionMap K A f ij =
      ∑ k : Fin 2, ∑ l : Fin 2, A ij.1 k * A ij.2 l * f (k, l) := by
  rfl

/-- 单位矩阵的张量积作用是恒等映射。 -/
theorem pairActionMap_one (K : Type u) [Field K] :
    pairActionMap K (1 : Matrix (Fin 2) (Fin 2) K) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  funext ij
  rw [pairActionMap_apply]
  simp [Matrix.one_apply]

/-- 张量积作用保持乘法：(A*B) ⊗ (A*B) = (A ⊗ A) ∘ (B ⊗ B)。 -/
theorem pairActionMap_mul (K : Type u) [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    pairActionMap K (A * B) =
      (pairActionMap K A).comp (pairActionMap K B) := by
  apply LinearMap.ext
  intro f
  funext ij
  rw [pairActionMap_apply, LinearMap.comp_apply]
  simp only [pairActionMap_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- VPair 上的张量积表示 g ⊗ g。 -/
noncomputable def pairRep (K : Type u) [Field K] :
    Representation K (SU2Group K) (VPair K 1 1) :=
  { toFun := fun g => pairActionMap K (g : Matrix (Fin 2) (Fin 2) K)
    map_one' := pairActionMap_one K
    map_mul' := fun _ _ => pairActionMap_mul K _ _ }

/-- 单重态向量（作为 VPair 中的元素）。 -/
noncomputable def singletVec : VPair ℝ 1 1 :=
  fun ij => singletCoeff ij.1 ij.2 0

/-- 单重态在 g ⊗ g 下不变：(g ⊗ g) ε = det(g) ε = ε。 -/
theorem pairAction_singlet (g : SU2Group ℝ) :
    pairActionMap ℝ (g : Matrix (Fin 2) (Fin 2) ℝ) singletVec = singletVec := by
  have hdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := g.prop
  ext ij
  rw [pairActionMap_apply]
  fin_cases ij
  · simp [singletVec, singletCoeff]; ring
  · simp [singletVec, singletCoeff]
    set M := (g : Matrix (Fin 2) (Fin 2) ℝ)
    set s := (Real.sqrt 2)⁻¹
    have key : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hdet
    have goal : M 0 0 * M 1 1 * s + -(M 0 1 * M 1 0 * s) = s := by
      calc
        M 0 0 * M 1 1 * s + -(M 0 1 * M 1 0 * s)
          = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * s := by ring
        _ = 1 * s := by rw [key]
        _ = s := by ring
    exact goal
  · simp [singletVec, singletCoeff]
    set M := (g : Matrix (Fin 2) (Fin 2) ℝ)
    set s := (Real.sqrt 2)⁻¹
    have key : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact hdet
    have goal : M 1 0 * M 0 1 * s + -(M 1 1 * M 0 0 * s) = -s := by
      calc
        M 1 0 * M 0 1 * s + -(M 1 1 * M 0 0 * s)
          = -((M 0 0 * M 1 1 - M 0 1 * M 1 0) * s) := by ring
        _ = -(1 * s) := by rw [key]
        _ = -s := by ring
    exact goal
  · simp [singletVec, singletCoeff]; ring

/-- singletMap 的等变性：单重态向量在群作用下不变。 -/
theorem singletMap_isIntertwining (g : SU2Group ℝ) :
    pairActionMap ℝ (g : Matrix (Fin 2) (Fin 2) ℝ) singletVec = singletVec :=
  pairAction_singlet g

end SU2

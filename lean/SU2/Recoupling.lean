import Mathlib
import Mathlib.Tactic.FinCases
import SU2.Spin
import SU2.CG

/-!
# 6j / F-move 与 pentagon 闭合（SU(2) 第三层）

本层是融合范畴层面的**代数重耦合**，不依赖解析的 SU(2) 群作用或 Wigner 矩阵。

三表示重耦合有两种括号方案，中间耦合标号不同：

* 左结合 `(a ⊗ b) ⊗ c`，中间标号 `x`；
* 右结合 `a ⊗ (b ⊗ c)`，中间标号 `y`。

`F-move` 是两个耦合坐标空间之间的线性映射，其矩阵元就是 6j 系数（约定不同时
差若干归一化因子）。本模块：

1. 由 6j 系数矩阵 `sixJ` 构造具体线性映射 `fMove`，给出求值与基向量引理；
2. 证明 F-move 复合对应矩阵乘法（pentagon 的代数引擎），Kronecker 系数给出恒等；
3. 用具体乘积类型的规范结合子 `Equiv.prodAssoc` 定义重括号，严格证明
   Mac Lane pentagon：四条对象的两条重括号路径作为线性映射相等。

具体的 SU(2) 数值 6j（Racah W 系数公式）以后作为 `sixJ` 参数接入，
正如 CG 系数接入 `cgMap`。
-/

namespace SU2

universe u

section Reindex

/-- 把基指标等价 `e : ι ≃ κ` 提升为函数空间的线性等价（重索引/重括号）。 -/
def reindex (K : Type u) [Semiring K] {ι κ : Type u} (e : ι ≃ κ) :
    (ι → K) ≃ₗ[K] (κ → K) :=
  LinearEquiv.piCongrLeft' (R := K) (φ := fun _ => K) e

@[simp]
lemma reindex_apply (K : Type u) [Semiring K] {ι κ : Type u}
    (e : ι ≃ κ) (f : ι → K) (j : κ) :
    reindex K e f j = f (e.symm j) :=
  rfl

end Reindex

section FMove

variable {K : Type u} [Field K]
variable {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- 由 6j 系数矩阵构造的 F-move：左耦合坐标 → 右耦合坐标。 -/
noncomputable def fMove (sixJ : ι → κ → K) : (ι → K) →ₗ[K] (κ → K) :=
  Module.Basis.constr (Pi.basisFun K ι) K fun i k => sixJ i k

/-- F-move 逐点求值：6j 系数与左坐标乘积之和。 -/
lemma fMove_apply (sixJ : ι → κ → K) (v : ι → K) (k : κ) :
    fMove sixJ v k = ∑ i : ι, sixJ i k * v i := by
  show (Module.Basis.constr (Pi.basisFun K ι) K fun i j => sixJ i j) v k = _
  have h := Module.Basis.constr_apply_fintype (S := K) (b := Pi.basisFun K ι)
      (f := fun i j => sixJ i j) (x := v)
  rw [h]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- F-move 在左基向量上的求值：直接得到对应 6j 系数行。 -/
@[simp]
lemma fMove_basis (sixJ : ι → κ → K) (i : ι) :
    fMove sixJ (Pi.basisFun K ι i) = fun k => sixJ i k :=
  Module.Basis.constr_basis (Pi.basisFun K ι) K _ i

end FMove

section FMoveComp

variable {K : Type u} [Field K]

/-- F-move 复合对应矩阵乘法：中间指标求和。 -/
lemma fMove_comp {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (f : ι → κ → K) (g : κ → μ → K) :
    (fMove g).comp (fMove f) =
      fMove fun i l => ∑ m : κ, f i m * g m l := by
  apply LinearMap.ext
  intro x
  apply funext
  intro l
  simp only [LinearMap.comp_apply, fMove_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have inner : ∑ m : κ, g m l * (f i m * x i) =
      (∑ m : κ, f i m * g m l) * x i := by
    have t1 : ∑ m : κ, g m l * (f i m * x i) =
        (∑ m : κ, g m l * f i m) * x i := by
      have c : ∀ m, g m l * (f i m * x i) = (g m l * f i m) * x i :=
        fun m => by ring
      rw [Finset.sum_congr rfl (fun m _ => c m), Finset.sum_mul]
    have t2 : (∑ m : κ, g m l * f i m) = ∑ m : κ, f i m * g m l := by
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [t1, t2]
  exact inner

/-- Kronecker delta 系数的 F-move 就是恒等映射。 -/
lemma fMove_id {ι : Type u} [Fintype ι] [DecidableEq ι] :
    fMove (fun i j : ι => if i = j then (1 : K) else 0) = LinearMap.id := by
  ext v i
  simp [fMove_apply, Finset.sum_ite_eq']

end FMoveComp

section Pentagon

variable (K : Type u) [Semiring K]
variable (W X Y Z : Type u)

/-- 顶点 1→2：右 whisker 的结合子。 -/
def e12 : (((W × X) × Y) × Z) ≃ ((W × (X × Y)) × Z) :=
  (Equiv.prodAssoc W X Y).prodCongr (Equiv.refl Z)

/-- 顶点 2→3。 -/
def e23 : ((W × (X × Y)) × Z) ≃ (W × ((X × Y) × Z)) :=
  Equiv.prodAssoc W (X × Y) Z

/-- 顶点 3→4：左 whisker 的结合子。 -/
def e34 : (W × ((X × Y) × Z)) ≃ (W × (X × (Y × Z))) :=
  (Equiv.refl W).prodCongr (Equiv.prodAssoc X Y Z)

/-- 顶点 1→5。 -/
def e15 : (((W × X) × Y) × Z) ≃ ((W × X) × (Y × Z)) :=
  Equiv.prodAssoc (W × X) Y Z

/-- 顶点 5→4。 -/
def e54 : ((W × X) × (Y × Z)) ≃ (W × (X × (Y × Z))) :=
  Equiv.prodAssoc W X (Y × Z)

/-- Mac Lane pentagon 闭合：两条重括号路径作为函数空间线性等价相等。 -/
theorem pentagon_closed :
    reindex K (((e12 W X Y Z).trans (e23 W X Y Z)).trans (e34 W X Y Z)) =
    reindex K ((e15 W X Y Z).trans (e54 W X Y Z)) := by
  have h : ((e12 W X Y Z).trans (e23 W X Y Z)).trans (e34 W X Y Z) =
      (e15 W X Y Z).trans (e54 W X Y Z) := by
    apply Equiv.ext
    intro p
    rcases p with ⟨⟨⟨w, x⟩, y⟩, z⟩
    rfl
  rw [h]

end Pentagon

end SU2

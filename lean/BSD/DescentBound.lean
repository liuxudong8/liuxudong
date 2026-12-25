/-
Copyright (c) 2026. All rights reserved.

# Stoll 第 1 条里唯一纯算术的那一半：ℚ*/ℚ*² 的 S-单位平方类有限

## 背景

`rank ≤ 2` 的现有路线是

    `sel2_rank_bound (E) : 2 ^ Rank E ℚ ≤ SelPOrder E 2`        [结构 axiom]
    `sel2_order_four_389 : SelPOrder Curve389a1 2 = 4`           [数据锚点]
    ⟹ `rank ≤ 2`（`RankTwo389.rank_le_two_389`）

这条链把 2-下降的三件互不相同的事压进了一条 axiom：`E[2](ℚ) = 0`（故 `#E(ℚ)/2E(ℚ) = 2^rank`）、
Kummer 单射 `E(ℚ)/2E(ℚ) ↪ Sel₂`、以及 `Sel₂` 的**有限性**。

三件里只有最后一件的一部分是纯 ℚ 算术、今天就能在 Lean 里真证：
**ℚ*/ℚ*² 中 S-单位类的个数有限**，`|S|` 给界 `2^(|S|+1)`。本文件证的就是这一半：

* `cand S`：`∏_{p∈T} p`（`T ⊆ S`）——平方类代表元的候选集；
* `mem_cand_of_squarefree`：无平方因子且素支撑落在 `S` 内的 `n` 必在 `cand S` 里
  （真证，靠 `Nat.prod_primeFactors_of_squarefree`）；
* `sunit_squareclass_finite`：`cand S` 就是那个有限集，`card ≤ 2 ^ |S|`；
* `rank_le_of_sel_cand`：把"`Sel₂` 落在候选集里（乘 2 计符号）"换成秩界 `rank ≤ |S| + 1`。

**口径（2026-12-16 修订；见 `certs/SEL2-389.json` v0.2 的 `retraction` 字段）**
"`Sel₂` 落在 `cand S` 里（乘 2 计符号）"这个**前提**属于"有有理 2-挠"的曲线的 2-同源下降图景，
而 389a1 的 `E[2](ℚ) = 0`（两分点需 `4x³ + 4x² − 8x + 1 = 0`，该三次式无有理根：
候选 `±1, ±1/2, ±1/4` 逐个代入都不是根）。因此：

* 上面四条定理作为**纯算术或条件式**成立（`|S|` 个素数的 S-单位平方类 ≤ `2^|S|`）；
* **不再声称**"389a1 的盲候选集 = `{±1, ±2, ±389, ±778}` 这 8 类，再靠 `p = 2, 389`
  砍到 4"——那是 v0.1 的记账口径，已撤。389a1 的正确对象是 2-cover 四次型 `y² = R(x)`
  （`PARI` 的 `ell2cover` 给该 `F₂`-向量空间的**基**），`#Sel₂ = 2^{#基} = 4`，
  与 `ellrank(E,2)` 的第二分量 `s = 2` 互证；逐类（哪个元素对哪个四次型）的表需要
  2-cover 的群律，`PARI` 未公开，记 open；
* `rank_le_three_389`、`sel_order_le_eight_389` 一律按**条件式**读（假设 ⟹ 结论），
  其假设对 389a1 **未获证、也不再被解释为 8 类候选**。
-/

import BSD.SelmerLayer
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin

open BSD.EulerSystem

namespace BSD.DescentBound

/-! ## 一、候选集与它的阶 -/

/-- 平方类代表元候选集：所有 `∏_{p ∈ T} p`，`T ⊆ S`（`S` = 允许出现的素因子集）。 -/
def cand (S : Finset ℕ) : Finset ℕ := S.powerset.image (fun T => T.prod id)

theorem card_cand_le (S : Finset ℕ) : (cand S).card ≤ 2 ^ S.card := by
  calc (cand S).card ≤ S.powerset.card := Finset.card_image_le
    _ = 2 ^ S.card := Finset.card_powerset S

/-- **核心算术事实**：无平方因子、且素因子全在 `S` 内的自然数，必是 `S` 的某个子集的乘积。
这一步是 `ℚ*/ℚ*² ∩ S-单位` 有限的全部内容（唯一分解 + 无平方性）。 -/
theorem mem_cand_of_squarefree {S : Finset ℕ} {n : ℕ} (hn : Squarefree n)
    (hS : ∀ p, p.Prime → p ∣ n → p ∈ S) : n ∈ cand S := by
  have hsub : n.primeFactors ⊆ S := by
    intro p hp
    simp only [Nat.mem_primeFactors] at hp
    exact hS p hp.1 hp.2.1
  refine Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
  exact Nat.prod_primeFactors_of_squarefree hn

/-- **S-单位平方类有限**。符号（`±`）另计一个 2 倍，见 `rank_le_of_sel_cand`。 -/
theorem sunit_squareclass_finite (S : Finset ℕ) :
    ∃ L : Finset ℕ, L.card ≤ 2 ^ S.card ∧
      ∀ n : ℕ, Squarefree n → (∀ p, p.Prime → p ∣ n → p ∈ S) → n ∈ L :=
  ⟨cand S, card_cand_le S, fun _ hn hS => mem_cand_of_squarefree hn hS⟩

/-! ## 二、接回 Sel₂：秩界 -/

/-- **2-下降的秩界（候选集版）**：若 `Sel₂` 的阶被"候选集阶 ×2（符号）"控制，则
`rank ≤ |S| + 1`。前提 `h` 就是 Kummer 单射给的那一步；本定理只做纯 `Nat` 算术。 -/
theorem rank_le_of_sel_cand {E : Type} {S : Finset ℕ}
    (h : BSD.SelmerLayer.SelPOrder E 2 ≤ 2 * (cand S).card) :
    Rank E ℚ ≤ S.card + 1 := by
  have h1 : 2 ^ Rank E ℚ ≤ BSD.SelmerLayer.SelPOrder E 2 :=
    BSD.SelmerLayer.sel2_rank_bound E
  have hb : 2 ^ Rank E ℚ ≤ 2 ^ (S.card + 1) := by
    calc 2 ^ Rank E ℚ ≤ BSD.SelmerLayer.SelPOrder E 2 := h1
      _ ≤ 2 * (cand S).card := h
      _ ≤ 2 * 2 ^ S.card := Nat.mul_le_mul_left 2 (card_cand_le S)
      _ = 2 ^ (S.card + 1) := by rw [pow_succ]; ring
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp hb

/-! ## 三、`cand {2,389}` 的具体形态（纯算术，不与 `Sel₂` 挂钩） -/

/-- 389a1 的允许素因子集：`2`（来自 `2N`）与 `389`（坏约化）。 -/
def S389 : Finset ℕ := {2, 389}

/-- 候选集的阶上界：`cand {2,389}` 至多 4 个元素（实际就是 `{1, 2, 389, 778}`，
但这里只取阶，避免对 `Finset (Finset ℕ)` 做 `decide`）。 -/
theorem card_cand_S389_le : (cand S389).card ≤ 4 := by
  simpa [S389] using card_cand_le S389

/-- 候选集假设的直接推论：`Sel₂` 落在 `(2, 389)`-单位平方类里 ⟹ `#Sel₂ ≤ 8`。 -/
theorem sel_order_le_eight_389
    (h : BSD.SelmerLayer.SelPOrder Curve389a1 2 ≤ 2 * (cand S389).card) :
    BSD.SelmerLayer.SelPOrder Curve389a1 2 ≤ 8 := by
  have hc := card_cand_S389_le
  omega

/-- 389a1 的结构界：`Sel₂` 落在 `(2, 389)`-单位平方类里 ⟹ `rank ≤ 3`
（比"精确 `#Sel₂ = 4`"弱，只吃候选集，不吃 `sel2_order_four_389` 这条数据锚点）。 -/
theorem rank_le_three_389
    (h : BSD.SelmerLayer.SelPOrder Curve389a1 2 ≤ 2 * (cand S389).card) :
    Rank Curve389a1 ℚ ≤ 3 := by
  have := rank_le_of_sel_cand (E := Curve389a1) (S := S389) h
  simpa [S389] using this

end BSD.DescentBound

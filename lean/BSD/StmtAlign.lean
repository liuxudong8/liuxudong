/-
Copyright (c) 2026. All rights reserved.

# 陈述对齐：把「我们说的 389a1」写成 kernel 能核的对象

问题不在证明，在**主语**。旧的 `axiom Rank (E : Type) (K : Type) : ℕ` 里，
`Curve389a1` 是一个裸 `Type`：它可以是 `Unit`、可以是 `Empty`，
"389a1 的秩是 2" 这句话对它没有任何内容。外部审计第一关不是看你证得对不对，
是看**你证的那条命题，主语是不是它该是的东西**。

本文件把主语钉死，分三层：

1. **系数**：`a₁ … a₆` 是定义等式，`rfl` 即证；`Δ` 由 kernel 算出（`norm_num`）。
2. **方程**：`y² + y = x³ + x² - 2x` 与 `W389.Equation` 双向等价，`ring` 收口。
3. **对外命题**：`claim_rank389` 等，是**命名过的 Prop**，而不是 docstring 里的一句话。
   外部工具要核这一条，核的是这个定义，不是我们的措辞。

## 口径（必须写在明面上）

对外只能说 `mwRankCard W389 = 2`（基数）或 `Module.rank ℤ W389(ℚ) = 2`。

**不许说 `mwRank W389 = 2`。** `mwRank` 是 `Cardinal.toNat`，而 `toNat` 在无限基数上取 `0`；
它等于真秩当且仅当秩有限（即 Mordell–Weil 有限生成），那条前提当前未证。
`mwRankCard` 无条件正确。谁要是拿 `mwRank` 对外写数字，别人一核就会卡在 `toNat` 上——
卡住的不是我们的证明，是我们的措辞。

## 本文件核不了什么（同一张账单的另一半）

- **导子 `N = 389`**：Lean 里没有导子的对象，`Δ = 389` 只是判别式。两者对本项目这两条半稳定曲线数值相同，
  但"相同"是我们引的，不是 Lean 证的。
- **挠平凡、秩 = 2、生成元就是 `(0,0)`、`(1,0)`**：需要 Mordell–Weil 群的计算，Lean 侧没有。
  这些由 PARI/GP 复算（`certs/gen_stmt_align.py`），是数值证据，不是证明。
- **`rank ≤ 2` 上界**：仍未证，见 `BSD/MWFinite.lean` 的缺口说明。
-/

import BSD.Foundation

namespace BSD.Stmt

open WeierstrassCurve

/-! ## 第一层：五项系数 -/

theorem W389_a1 : BSD.Found.W389.a₁ = 0 := rfl
theorem W389_a2 : BSD.Found.W389.a₂ = 1 := rfl
theorem W389_a3 : BSD.Found.W389.a₃ = 1 := rfl
theorem W389_a4 : BSD.Found.W389.a₄ = -2 := rfl
theorem W389_a6 : BSD.Found.W389.a₆ = 0 := rfl

theorem W37_a1 : BSD.Found.W37.a₁ = 0 := rfl
theorem W37_a2 : BSD.Found.W37.a₂ = 0 := rfl
theorem W37_a3 : BSD.Found.W37.a₃ = 1 := rfl
theorem W37_a4 : BSD.Found.W37.a₄ = -1 := rfl
theorem W37_a6 : BSD.Found.W37.a₆ = 0 := rfl

/-- 判别式。注意这是 `Δ`，**不是**导子；两条曲线恰好半稳定，两者数值相同。 -/
theorem W389_disc : BSD.Found.W389.Δ = 389 := BSD.Found.W389_Δ

theorem W37_disc : BSD.Found.W37.Δ = 37 := BSD.Found.W37_Δ

/-! ## 第二层：方程长什么样 -/

/-- 389a1 的方程，与 `W389.Equation` 逐点等价。 -/
theorem W389_equation (x y : ℚ) :
    WeierstrassCurve.Affine.Equation BSD.Found.W389 x y ↔ y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp [BSD.Found.W389]
  constructor <;> intro h <;> linarith

/-- 37a1 的方程，与 `W37.Equation` 逐点等价。 -/
theorem W37_equation (x y : ℚ) :
    WeierstrassCurve.Affine.Equation BSD.Found.W37 x y ↔ y ^ 2 + y = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp [BSD.Found.W37]
  constructor <;> intro h <;> linarith

/-- 两个生成元确实在曲线上——由 kernel 检查，不是引 `ellgenerators` 的输出。 -/
theorem points_on_curve :
    WeierstrassCurve.Affine.Equation BSD.Found.W389 0 0 ∧ WeierstrassCurve.Affine.Equation BSD.Found.W389 1 0 := by
  constructor <;> rw [W389_equation] <;> norm_num

/-! ## 第三层：对外命题 -/

/-- **对外命题**：389a1 的 Mordell–Weil 秩为 2（基数口径，无条件正确）。 -/
def claim_rank389 : Prop := BSD.Found.mwRankCard BSD.Found.W389 = (2 : Cardinal)

/-- **对外命题**：37a1 的 Mordell–Weil 秩为 1。 -/
def claim_rank37 : Prop := BSD.Found.mwRankCard BSD.Found.W37 = (1 : Cardinal)

/-- **反例提醒**：ℕ 口径的同一句话不是定理，而是"若秩有限才成立"。

这里不给它 `sorry`，而是把陷阱写成一条可核的等式：`mwRank` 就是 `mwRankCard` 的 `toNat`，
而 `toNat` 在无限基数上是 `0`。所以要对外说 `= 2`，必须先有 `rank < ℵ₀`
（`Module.rank_lt_aleph0` 那条），也就是 Mordell–Weil 有限生成——目前没有。
外部工具若拿 `mwRank W389 = 2` 当我们的陈述去核，会被这条等式直接卡住，卡得对。 -/
theorem mwRank_eq_toNat (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    BSD.Found.mwRank W = (BSD.Found.mwRankCard W).toNat := rfl

/-! ## 机器可读的转储（给外部工具抓，不用读中文） -/

#eval (BSD.Found.W389.a₁, BSD.Found.W389.a₂, BSD.Found.W389.a₃,
       BSD.Found.W389.a₄, BSD.Found.W389.a₆, BSD.Found.W389.Δ)
#eval (BSD.Found.W37.a₁, BSD.Found.W37.a₂, BSD.Found.W37.a₃,
       BSD.Found.W37.a₄, BSD.Found.W37.a₆, BSD.Found.W37.Δ)

end BSD.Stmt

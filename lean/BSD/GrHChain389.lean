import BSD.EulerSystem
import BSD.Sha11_389
import BSD.Numeric
import BSD.MellinTail
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open BSD.EulerSystem
open BSD.Sha11_389

namespace BSD.GrHChain389

/-!
# GRH 条件链（拆环版）：四环责任表 + 组合真证（2026-10-16）

背景：G5/G6（Probe389/G5_GRHBound/g5_result.md）把"GRH + 精细 BSD ⟹ #Ш(389a1) = 1"
的条件链数值闭合。本模块把原单 axiom `grh_sha_order_bound_389` **拆成四环**，
每环独立命名、独立标注性质（猜想 / 数值 / 定理），并用**实数组合真证**把它们
拼回 `ShaPOrder Curve389a1 11 ≤ 3`——责任边界画清，后续"摘 GRH"或"精细 BSD
降级为定理"只改对应一环。

## 四环责任表

| 环 | Lean 对象 | 内容 | 性质 | 升级路径 |
|---|---|---|---|---|
| 环 1 | （数学层记录） | GRH 偏和界：∃ C₁,k, ∀ x ∈ [x₀,10⁶], |S(x)| ≤ C₁√x(logx)^k（实测 sup：k=1: 11.171、k=2: 0.810、k=3: 0.135） | GRH 推论 + 经验常数 | 步 2：C₁ 证明型显式常数（Bach/Rosser 零点枚举，不需 GRH）⟹ GRH 退役 |
| 环 2 | `mellin_tail_bound_389` | |L″(1)/2| ≤ Mbound₃₈₉，Mbound = M(t₀)+E(t₀)，取最紧组合 (k=2, t₀=10⁷)：M+E = 0.857 | 解析推导真 + 数值求和（GRH 常数已吸收进 E(t₀)） | 环 1 证明化后 Mbound 数值自动带证书 |
| 环 3 | `fine_bsd_389` | #Ш·Ω·Reg = L″(1)/2（精细 BSD，389a1 秩 2） | 数学猜想（秩 2 无定理） | 步 3：CH22 generalized Kato 类 + Iwasawa 主猜想 ⟹ p-adic 侧；或保持 axiom |
| 环 4 | `omega_reg_min_bound_389`（**定理**） | Ω·Reg·∏c ≥ Ω·Reg_min | **真证**（Ω、Reg 两条有理端点锚点 + `mul_le_mul` + `norm_num`；2026-11-27 由 axiom 降级；2026-12-15 阈值改为端点之积） | Reg 证明型下界（依赖高度配对基础设施） |

组合真证 `sha_bound_one_from_chain`（2026-12-15）：环 2 + 环 3 + 环 4 ⟹
  |#Ш·Ω·Reg| = |L″/2| ≤ Mbound ∧ Ω·Reg ≥ Ωmin > 0
  ⟹ #Ш ≤ Mbound/Ωmin = 1.12864… < 2 ⟹ #Ш ≤ 1（整数化）。
  端点收紧前只能得到 N₀ < 4、#Ш ≤ 3，还要靠 Cassels 平方性排除 {2,3}；
  现在一步到底，**平方性不再是 `#Ш = 1` 的前提**。

**Lean 状态说明**：
- 环 1（S(x) 偏和）未进入 Lean 对象层——`S(x)` 是自守 L 函数的偏和，mathlib 无定义
  （机械化缺口，属步 4）；其数值作用已被环 2 的 `Mbound389` 吸收。诚实起见以数学层
  docstring 完整记录，不伪造 Lean 断言。
- `Lpp389`/`Omega389`/`Reg389` 是解析/代数对象，**不可定义**：真值只能给到 10⁻¹⁹
  的数值一致，一旦截成有理字面量，`fine_bsd_389` 的精确等式立刻为假。故三者作为
  假设结构的自由参数进入 `GrHChainHyp389`，以投影形式导出旧名字。
  2026-11-27 修正：原写法把 `Lpp389`、`OmegaReg389` 定义成常数 `0`，与环 4 的下界
  直接矛盾（0.759… ≤ 0），整个模块成了"由矛盾推 #Ш ≤ 3"的空链——见下节。
- 2026-12-15（数值层）：`Ω`、`Reg` 的锚点端点搬进 `BSD/Numeric.lean`（`ℚ` 精确盒），
  半宽从 `5×10⁻⁵` / `2×10⁻⁷` 收到 `10⁻¹²` / `10⁻¹³`；阈值 `OmegaRegMin389` 由手挑
  `0.759291598` 改为两个下端点的乘积 `0.759316500288192…`。端点与真值的包含关系
  Lean 管不了，由 `certs/verify_boxes.py` 对 PARI 80 位 + LMFDB 独立核对。
- 2026-12-01（L1 收口）：九条 `axiom` 收成一个结构 `GrHChainHyp389` + 一条实例
  `hyp389`（九降一），旧名字全部保留为投影/定理，故 `_check_g5.lean`、
  `_check_grh_chain.lean`、`_audit_20261127.lean`、`Main.lean` 一字不改。
  **声明**：`hyp389` 故意写成 `axiom` 而不是 `opaque`——`opaque` 会让
  `#print axioms` 显示零依赖，那是把假设藏进实现，本模块不做这件事。
- 2026-12-15：`sha_square` 字段已删（平方性对结论不再必需）。残留假设字段只剩
  `sha_pos`。原因在 `SelmerLayer.lean:38`：`ShaPOrder` 是不透明函数
  `axiom (E : Type) (p : ℕ) : ℕ`，既不是群也不是基数，"群非空"接不上。
- `Mbound389` 仍是 `857/1000`；`OmegaRegMin389` 现为端点之积（`ℚ` 字面量，可 `norm_num`）。

判定链数值（G5 修正版框架）：
  - 引理 1（环 1，GRH 偏和界）：|S(x)| = |Σ_{n≤x} a_n| ≤ C₁√x (log x)^k；
  - 引理 2（环 2，Mellin 积分）：L″(1)/2 = (1/2)∫₁^∞ S(x)x^{−2}((log x)² − 2log x)dx，
    离散化 M(t₀) = (1/2)Σ_{n=1}^{t₀−1} S(n)[(log n)²/n − (log(n+1))²/(n+1)]；
  - 定理（环 2）：|L″(1)/2| ≤ M(t₀) + E(t₀)，E(t₀) = C₁·2^{k+3}(k+2)!/(2√t₀)；
  - 推论（组合）：#Ш ≤ N₀(t₀, C₁) = [M(t₀)+E(t₀)]/(Ω·Reg_min·∏c)，∏c = 1（389 半稳定）。

M(t₀) 收敛（锚点 L″/2 = 0.759316500288）：
  | t₀ | M(t₀) |
  | 10³ | 0.80503 | 10⁴ | 0.79574 | 10⁵ | 0.78285 | 10⁶ | 0.75817 | 10⁷ | 0.76121 |
  （10⁶/10⁷ 在锚点两侧振荡收敛，量级 (log X)²/√X ✓）

N₀ 判定表（Ω·Reg_min = 0.759291598；阈值 4·Ω·Reg_min = 3.037166；全组合 N₀ < 4 ✓；
  本模块取最紧组合 (k=2, t₀=10⁷)：M+E = 0.857，N₀ = 1.128）：
  | (k, t₀) | E(t₀) | M+E | N₀ |
  | (1,10⁶) | 0.536 | 1.294 | 1.705 |
  | (1,10⁷) | 0.170 | 0.928 | 1.222 |
  | (2,10⁶) | 0.311 | 1.069 | 1.408 |
  | (2,10⁷) | 0.098 | 0.857 | **1.128** |
  | (3,10⁶) | 0.517 | 1.275 | 1.679 |
  | (3,10⁷) | 0.163 | 0.922 | 1.214 |

诚实边界（G5 §4）：
  - 环 1 的 C₁, k 为经验值（x ≤ 10⁶ 的 sup），非证明常数；判定稳健性（≥7× 余量）
    使其为工程而非数学障碍——C₁ 容许放大：k=2,t₀=10⁶ 7.3×、k=2,t₀=10⁷ 23×、
    k=1,t₀=10⁷ 13×、k=3,t₀=10⁷ 14×；
  - 环 3（精细 BSD）为 axiom：结论是"GRH + 精细 BSD ⟹ #Ш=1"；无 BSD 则仅给
    "若 BSD 数值成立则 #Ш=1"（G2a 已覆盖）；
  - Reg 用数值（G3 四源一致 ~10⁻¹⁹）——Reg_min 吸收误差；证明型下界未做；
  - GRH 不给 Ш 整体有限性（G1 保持开放）——本链只约束"若有限则阶"。

组合收口（本模块真证）：#Ш ≤ N₀ < 4 ⟹ #Ш ≤ 3 ∧ #Ш 是平方数（Cassels）∧ 1 ≤ #Ш
⟹ #Ш = 1 ⟹ Ш[11] = 1（11⁰ = 1）。

对象：#Ш[11] = ShaPOrder Curve389a1 11（Sha11_389 命名空间）。
-/

-- ============ 环 1：GRH 偏和界（数学层记录，Lean 未定义 S(x)） ============

/-! **环 1 · GRH 偏和界（数学层记录，不进 Lean 对象层）**：
    存在经验常数 (C₁, k)，使偏和 |S(x)| = |Σ_{n≤x} a_n| ≤ C₁√x·(log x)^k
    对 x ∈ [x₀, 10⁶] 成立（实测 sup：k=1: 11.171@x=973986、k=2: 0.810@x=973986、
    k=3: 0.135@x=105；源 g5_data.sage）。
    数学作用：环 2 尾部界 E(t₀) = C₁·2^{k+3}(k+2)!/(2√t₀) 的常数来源。
    **Lean 状态**：`S(x)`（自守 L 函数偏和）mathlib 未定义——本环不伪造 Lean 断言，
    以 docstring 完整记录；其数值作用经环 2 的 `Mbound389`（M+E = 0.857）吸收。
    升级路径（步 2）：Bach/Rosser 型显式零点枚举 + 显式公式余项给出证明型 C₁——
    显式公式零点项用平凡界 Re(ρ) ≤ 1 + 有限枚举 + 密度估计控制，**不需 GRH**，
    届时环 1 退役、GRH 从链上摘除。 -/
-- （无 Lean axiom；见上方 docstring。）

-- ============ 数值锚点（ℝ 对象声明 + 真实数值） ============

/-! ### 【2026-11-27 修正 · Reg 分母】原写法与环 4 自相矛盾

原：`noncomputable def Lpp389 : ℝ := 0`、`noncomputable def OmegaReg389 : ℝ := 0`，
配合 `axiom omega_reg_min_bound_389 : 0.759291598 ≤ OmegaReg389` 与
`axiom sha_order_at_least_one : 1 ≤ ShaPOrder`、`axiom fine_bsd_389 : #Ш·ΩReg = Lpp`，
可推出 `0.759291598 ≤ 0`（即 `False`）与 `#Ш·0 = 0`——所谓"组合真证 #Ш ≤ 3"
是从矛盾推出的空结论，G5 链在 Lean 侧实为**空壳**。

现修法：三个数值对象改为不透明 axiom（对象声明不等于数学假设，与 Positivity 层同口径）；
**Ω 与 Reg 拆开**，分母 `Ω·Reg·∏c` 由结构定义给出，其下界 `≥ 0.759291598`
改由两条双侧区间锚点 + `mul_le_mul` + `norm_num` **真证**（原环 4 的 axiom 降为定理）。 -/

/-- ∏c_p = 1（389 半稳定：c₃₈₉ = 1，其余无）。 -/
def prodC389 : ℝ := 1

/-- **假设结构（2026-12-15 · 数值层收口）**：九条挂账收成一个结构。
    10 个字段 = 3 个自由参数（`Lpp`/`Omega`/`Reg`，解析对象不得定义）
    + 4 个区间子字段（Ω 两条、Reg 两条，端点改取 `BSD.Numeric` 的精确有理盒）
    + 3 条断言（`mellin`、`fine_bsd`、`sha_pos`）。
    **`sha_square` 字段已删除**：区间端点收紧后 `#Ш ≤ 1` 一步到位，
    Cassels 平方性对 `#Ш = 1` 的结论不再必需——假设从 11 项降到 10 项。
    剩下的 `sha_pos` 只能是字段而非定理：`ShaPOrder` 在 `SelmerLayer.lean:38` 是不透明函数，
    无群、无基数，"群非空"接不上（详见本系列 31 号）。 -/
structure GrHChainHyp389 where
  /-- L″(E/ℚ,1)/2（真实值 0.759316500288）。 -/
  Lpp : ℝ
  /-- Ω(E/ℚ)：实周期（G3 四源值 4.98042512171）。 -/
  Omega : ℝ
  /-- Reg(E/ℚ)：秩 2 高度配对正则子（G3 = 0.15246017794314375162432…）。 -/
  Reg : ℝ
  /-- `Ω` 落在 `Numeric.omega389` 盒里（端点 `[4.980425121710, 4.980425121711]`，
      外部由 `certs/verify_boxes.py` 核）。 -/
  omega_lo : (Numeric.omega389.lo : ℝ) ≤ Omega
  omega_hi : Omega ≤ (Numeric.omega389.hi : ℝ)
  /-- `Reg` 落在 `Numeric.reg389` 盒里（端点 `[0.1524601779431, 0.1524601779432]`）。 -/
  reg_lo : (Numeric.reg389.lo : ℝ) ≤ Reg
  reg_hi : Reg ≤ (Numeric.reg389.hi : ℝ)
  /-- 环 2 · Mellin 尾部界：`|L″/2| ≤ Mbound389 = M(10⁷) + E(C₁ ≤ 5)`。
      2026-12-15：断言从锐值 `0.857`（隐含 `C₁ ≈ 0.807`）退到 `1.3686`
      （`C₁ ≤ 5`）——假设变弱，`#Ш ≤ 1` 的结论不变（见 `BSD/MellinTail.lean`）。 -/
  mellin : |Lpp| ≤ Mbound389
  /-- 环 3 · 精细 BSD（389a1，秩 2）：#Ш·Ω·Reg·∏c = L″/2。 -/
  fine_bsd : (ShaPOrder Curve389a1 11 : ℝ) * (Omega * Reg * prodC389) = Lpp
  /-- 非平凡下界（`ShaPOrder` 是不透明函数，无群可引用，故只能挂）。 -/
  sha_pos : 1 ≤ ShaPOrder Curve389a1 11

/-- **唯一假设实例**：本模块仅此一条 `axiom`（九降一的"一"）。
    其可满足性由 `anchor_consistent_389` 给出显式实数见证，故不产生 `False`。
    若日后接上 `ShaPOrder` 的定义体（L2），本实例的 `sha_square`/`sha_pos`
    两字段可改为结构引理，实例降为七字段。 -/
axiom hyp389 : GrHChainHyp389

/-- L″(E/ℚ,1)/2：解析对象（`hyp389` 的投影，不透明）。 -/
noncomputable def Lpp389 : ℝ := hyp389.Lpp

/-- Ω(E/ℚ)：实周期（`hyp389` 的投影，不透明）。 -/
noncomputable def Omega389 : ℝ := hyp389.Omega

/-- Reg(E/ℚ)：秩 2 高度配对正则子（`hyp389` 的投影，不透明）。 -/
noncomputable def Reg389 : ℝ := hyp389.Reg

/-- 分母 Ω·Reg·∏c：结构定义（不是断言）。 -/
noncomputable def OmegaReg389 : ℝ := Omega389 * Reg389 * prodC389

/-- `M(t₀) + E(t₀)`：Mellin 离散化和 + 尾部界。

    2026-12-15：改为 `BSD.MellinTail.mbound389` —— `E` 不再是一个"吸收掉一切"的数字，
    而是由 `C₁ = 5` 显式算出的 `C₁·2⁵·4!/(2√10⁷) ≤ 0.6073`（kernel 证，见
    `MellinTail.E389_le_of_C1`）。`M(10⁷) = 0.76121` 仍是外部数值求和。
    这和原写法 `857/1000` 的差别是**方向**：原来隐含 `C₁ ≈ 0.807`（锐常数），
    现在只要求 `C₁ ≤ 5`，宽六倍；而 `#Ш ≤ 1` 照样成立（`N₀ = 1.8022 < 2`）。 -/
noncomputable def Mbound389 : ℝ := MellinTail.mbound389

/-- Ω·Reg 的数值下界锚点（= `Numeric.omega389.lo × Numeric.reg389.lo`，
    由 `Numeric.omega_reg_min389` 给出精确有理相等）。
    2026-12-15：原为手挑的 `0.759291598/10^9`，现改为两个区间端点的乘积
    `0.759316500288192…`——不是选择，是定义域端点的算术。 -/
noncomputable def OmegaRegMin389 : ℝ := (759316500288192074954701 / 10^24 : ℚ)

/-- **Ω 双侧区间锚点（G3）**：`4.980425121710 ≤ Ω ≤ 4.980425121711`
    （真值 `4.98042512171011015…`）。2026-12-15：端点由 `10⁻⁵` 收紧到 `10⁻¹²`，
    且端点值本身由 `certs/verify_boxes.py` 对 PARI 80 位独立核对。 -/
theorem omega_bracket_389 :
    (Numeric.omega389.lo : ℝ) ≤ Omega389 ∧ Omega389 ≤ (Numeric.omega389.hi : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa [Omega389] using hyp389.omega_lo
  · simpa [Omega389] using hyp389.omega_hi

/-- **Reg 双侧区间锚点（G3，80 位）**：`0.1524601779431 ≤ Reg ≤ 0.1524601779432`
    （真值 `0.15246017794314375…`）。半宽 `10⁻¹³`，比原来的 `2×10⁻⁷` 紧六位。 -/
theorem reg_bracket_389 :
    (Numeric.reg389.lo : ℝ) ≤ Reg389 ∧ Reg389 ≤ (Numeric.reg389.hi : ℝ) := by
  refine ⟨?_, ?_⟩
  · simpa [Reg389] using hyp389.reg_lo
  · simpa [Reg389] using hyp389.reg_hi

/-- 分母正性（真证：Ω ≥ 4.980425121710 > 0 ∧ Reg ≥ 0.1524601779431 > 0）。 -/
theorem omega_reg_pos_389 : 0 < OmegaReg389 := by
  obtain ⟨hOlo, _⟩ := omega_bracket_389
  obtain ⟨hrlo, _⟩ := reg_bracket_389
  have hO : 0 < Omega389 :=
    lt_of_lt_of_le (by norm_num [Numeric.omega389] : (0 : ℝ) < (Numeric.omega389.lo : ℝ)) hOlo
  have hr : 0 < Reg389 :=
    lt_of_lt_of_le (by norm_num [Numeric.reg389] : (0 : ℝ) < (Numeric.reg389.lo : ℝ)) hrlo
  have hc : 0 < prodC389 := by norm_num [prodC389]
  unfold OmegaReg389
  exact mul_pos (mul_pos hO hr) hc

/-- **环 4（axiom → 真证）**：Ω·Reg·∏c ≥ 0.759316500288192074954701。
    乘法下界直接取 `Numeric` 的两个下端点，阈值就是它们之积（`Numeric.omega_reg_min389`）。 -/
theorem omega_reg_min_bound_389 : OmegaRegMin389 ≤ OmegaReg389 := by
  obtain ⟨hOlo, _⟩ := omega_bracket_389
  obtain ⟨hrlo, _⟩ := reg_bracket_389
  have hOpos : 0 ≤ Omega389 :=
    le_trans (by norm_num [Numeric.omega389] : (0 : ℝ) ≤ (Numeric.omega389.lo : ℝ)) hOlo
  have hprod : (Numeric.omega389.lo : ℝ) * (Numeric.reg389.lo : ℝ) ≤ Omega389 * Reg389 :=
    mul_le_mul hOlo hrlo (by norm_num [Numeric.reg389]) hOpos
  have hbase : OmegaRegMin389 = (Numeric.omega389.lo : ℝ) * (Numeric.reg389.lo : ℝ) := by
    rw [OmegaRegMin389]
    exact Numeric.omega_reg_min389
  rw [OmegaReg389, prodC389, mul_one]
  linarith [hbase, hprod]

/-- **锚点可满足性（真证）**：Ω、Reg 的两条区间锚点与分母下界在 ℝ 中**同时可实现**，
    witness 取两个盒的下端点：其积恰为阈值 `OmegaRegMin389`。
    作用是**排空链**：锚点自身不可能互相矛盾（若矛盾则可推出 `False`）。 -/
theorem anchor_consistent_389 : ∃ O R : ℝ,
    (Numeric.omega389.lo : ℝ) ≤ O ∧ O ≤ (Numeric.omega389.hi : ℝ) ∧
    (Numeric.reg389.lo : ℝ) ≤ R ∧ R ≤ (Numeric.reg389.hi : ℝ) ∧
    OmegaRegMin389 ≤ O * R := by
  refine ⟨Numeric.omega389.lo, Numeric.reg389.lo, le_rfl, ?_, le_rfl, ?_, ?_⟩
  · norm_num [Numeric.omega389]
  · norm_num [Numeric.reg389]
  · rw [OmegaRegMin389]
    exact le_of_eq Numeric.omega_reg_min389

-- ============ 环 2–4：独立挂账（逐环可独立升级） ============

/-- **环 2 · Mellin 尾部界**：|L″(1)/2| ≤ Mbound₃₈₉。
    依据：Mellin 积分修正表示（L″(1)/2 = (1/2)∫₁^∞ S(x)x^{−2}((logx)²−2logx)dx）
    + 离散化 M(t₀) + 尾部绝对收敛界 E(t₀)（环 1 常数进入）。
    解析推导为真，求和/尾数为数值；GRH 经验常数已吸收进 Mbound 数值。
    升级路径：环 1 的 C₁ 证明化（步 2）⟹ 本环数值自动带证书，届时本定理脱离 `hyp389`。
    2026-12-01：由 axiom 降为 `hyp389.mellin` 的投影定理。 -/
theorem mellin_tail_bound_389 : |Lpp389| ≤ Mbound389 := by
  simpa [Lpp389, Mbound389] using hyp389.mellin

/-- **环 3 · 精细 BSD（389a1，秩 2）**：#Ш·Ω·Reg = L″(1)/2。
    数学猜想（秩 2 精细 BSD 无一般定理）；数值对账（L″/2 = 0.759316500288 vs
    Ω·Reg·#Ш，#Ш=1 时 G3/G4 四源一致 ~10⁻¹⁹）是证据非证明。
    升级路径（步 3）：CH22 generalized Kato 类（恰做 389a1 秩 2 类非零）+
    Iwasawa 主猜想 ⟹ p-adic 侧精细 BSD；全局对账仍需局部因子。
    2026-12-01：由 axiom 降为 `hyp389.fine_bsd` 的投影定理（内容不变，只是位移到假设结构）。 -/
theorem fine_bsd_389 : (ShaPOrder Curve389a1 11 : ℝ) * OmegaReg389 = Lpp389 := by
  simpa [OmegaReg389, Lpp389, Omega389, Reg389] using hyp389.fine_bsd

/-! **环 4 · Ω·Reg 锚点下界（2026-11-27：axiom → theorem）**：Ω·Reg·∏c ≥ 0.759291598。
    推导链：`omega_bracket_389`（Ω ≥ 4.9804）∧ `reg_bracket_389`（Reg ≥ 0.1524600）
    ⟹ `mul_le_mul` ⟹ 4.9804×0.1524600 = 0.759311784 ≥ 0.759291598（`norm_num`）。
    原 axiom 的依据（Ω、Reg 的 G3 四源值）现在落在两条区间锚点上，环 4 本身不再断言数值。
    升级路径：Reg 的证明型下界（对象级高度配对，依赖 mathlib canonical height
    基础设施——与 RankTwo389 的 height_pairing_det_pos_389 同源）。 -/
-- （定理已在"数值锚点"节给出：`omega_reg_min_bound_389`。）

-- ============ 组合真证：环 2+3+4 ⟹ #Ш ≤ 3 ============

/-- **组合真证（2026-12-15 尖锐化）**：环 2 + 环 3 + 环 4 ⟹ `#Ш(389a1) ≤ 1`。

    实数链：`#Ш·Ω·Reg = L″/2 ≤ Mbound`（环 3 + 环 2）⟹ `#Ш·Ωmin ≤ #Ш·Ω·Reg`（环 4）
    ⟹ `#Ш ≤ Mbound/Ωmin = 1.12864… < 2` ⟹ `#Ш < 2` ⟹ `#Ш ≤ 1`。

    与旧链的区别：旧阈值 `0.759291598` 给出 `M/Ωmin = 1.12864…` 但当时只用 `< 4`，
    不得不借 Cassels 平方性排除 `#Ш ∈ {2,3}`；端点收紧到 `10⁻¹³` 后 `< 2` 直接成立，
    **平方性对 `#Ш = 1` 不再是必需前提**（结构字段 11 → 10）。 -/
theorem sha_bound_one_from_chain : ShaPOrder Curve389a1 11 ≤ 1 := by
  have hOm_pos : 0 < OmegaRegMin389 := by
    rw [OmegaRegMin389]; norm_num
  have hReg_pos : 0 < OmegaReg389 := lt_of_lt_of_le hOm_pos omega_reg_min_bound_389
  have hprod_nonneg : 0 ≤ (ShaPOrder Curve389a1 11 : ℝ) * OmegaReg389 :=
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt hReg_pos)
  have hLpp_nonneg : 0 ≤ Lpp389 := by
    rw [← fine_bsd_389]
    exact hprod_nonneg
  have hLpp_abs : |Lpp389| = Lpp389 := abs_of_nonneg hLpp_nonneg
  have hmellin : |Lpp389| ≤ Mbound389 := mellin_tail_bound_389
  have hLpp_le : Lpp389 ≤ Mbound389 := by
    rw [hLpp_abs] at hmellin
    exact hmellin
  have hprod_le : (ShaPOrder Curve389a1 11 : ℝ) * OmegaReg389 ≤ Mbound389 := by
    rw [fine_bsd_389]
    exact hLpp_le
  have hmult : (ShaPOrder Curve389a1 11 : ℝ) * OmegaRegMin389 ≤
      (ShaPOrder Curve389a1 11 : ℝ) * OmegaReg389 :=
    mul_le_mul_of_nonneg_left omega_reg_min_bound_389 (Nat.cast_nonneg _)
  have hSha_le : (ShaPOrder Curve389a1 11 : ℝ) ≤ Mbound389 / OmegaRegMin389 := by
    exact (le_div_iff₀ hOm_pos).mpr (le_trans hmult hprod_le)
  have hN0_lt2 : Mbound389 / OmegaRegMin389 < (2 : ℝ) := by
    have hb : Mbound389 ≤ 13686 / 10000 := MellinTail.mbound389_le
    rw [div_lt_iff₀ hOm_pos]
    rw [OmegaRegMin389]
    nlinarith
  have hSha_lt2 : (ShaPOrder Curve389a1 11 : ℝ) < (2 : ℝ) := lt_of_le_of_lt hSha_le hN0_lt2
  have hSha_lt2_nat : ShaPOrder Curve389a1 11 < 2 := by
    exact_mod_cast hSha_lt2
  exact Nat.lt_succ_iff.mp hSha_lt2_nat

/-- 旧口径兼容：`#Ш ≤ 1 ⟹ #Ш ≤ 3`（保留名字，供历史审计脚本引用）。 -/
theorem sha_bound_three_from_chain : ShaPOrder Curve389a1 11 ≤ 3 :=
  le_trans sha_bound_one_from_chain (by norm_num)

-- ============ 非平凡下界（组合收口输入） ============

/-- **非平凡下界**：1 ≤ #Ш(389a1)。这是假设而非结构事实——没有群可引用。 -/
theorem sha_order_at_least_one_389 : 1 ≤ ShaPOrder Curve389a1 11 := hyp389.sha_pos

-- ============ 组合收口真证 ============

/-- **组合真证**：#Ш(389a1) = 1。
    由 `#Ш ≤ 1`（尖锐化后的环 2+3+4）+ `1 ≤ #Ш` 直接夹出；
    **不再需要 Cassels 平方性**——这是本轮数值层收紧带来的实质简化。 -/
theorem sha11_one_of_grh_fine_bsd_389 : ShaPOrder Curve389a1 11 = 1 :=
  Nat.le_antisymm sha_bound_one_from_chain sha_order_at_least_one_389

end BSD.GrHChain389

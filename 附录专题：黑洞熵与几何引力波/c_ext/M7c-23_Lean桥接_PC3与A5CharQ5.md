# M7c-23　把 132 维构造接到「已形式化的 A₅」：环境实测、接口清单、两条新阴性

**一句话**：`H:\lean\work\Windows-RH-Lean-PC3` 就是 `gh_liuxudong/lean` 的 **mathlib 提供者**（`lakefile.toml` 里 `path = "../../Windows-RH-Lean-PC3/mathlib4-master"`，8418 个 olean，toolchain 同为 `v4.34.0-rc2`），实测三个探针全部通过；而且 **A5CharQ5 里的 12 点作用就是我们 12 条腿的作用**。所以"联系上"不是设想，是已经在跑。但**它能钉死的是有限断言，不是"哪个量是测度"**——这条边界必须写在前面。

---

## 0. 问题

线 B（M7c）走到 22 关，一路阴性，用户问：能不能接到 `Windows-RH-Lean-PC3` / `Windows-RH-Lean-PC4`。拆成三个可判的小问题：

1. 这两棵 Lean 树能不能在本机构建（mathlib 从哪来、版本对不对得上）？
2. 已形式化的 A₅（`A5CharQ5`）与 M7c-22 的 132 维构造，是不是**同一个对象的两面**？
3. 接上之后能推进什么、不能推进什么？

---

## 1. 环境清点（实测，非推测）

| 项 | 事实 |
|---|---|
| `lean/lakefile.toml` 的 mathlib | `path = "../../Windows-RH-Lean-PC3/mathlib4-master"` —— **已经指向 PC3**，`lake-manifest.json` 里 `dir` 逐字一致 |
| PC3 的 mathlib 构建状态 | `mathlib4-master/.lake/build/lib/lean/Mathlib.olean` 776792 B（2026-12-17 13:54:56），**olean 共 8418 个** |
| toolchain | 两侧都是 `leanprover/lean4:v4.34.0-rc2` |
| `lean/` 自有库构建状态 | `SU2` 四个模块已有 olean：`Spin` 120784 B、`CG` 349408 B、`Recoupling` 254552 B、`Action` 818416 B；`FibSelfMap` 三模块亦已构建 |
| 未构建 | `lean/SU2/SpinRep.lean`（git 里是 `??`，无 olean） |
| **PC4** | **不是构建环境**：无 `lakefile.toml`、无 `.lake`、无 mathlib；只有 `foundation/`（Selmer/Mordell–Weil/Height 等）+ `AXIOMS.example.md` + `probe.lean.tmpl` + `report.schema.json` —— 是**方法论骨架/审计模板仓库**，提供的是"口径与报告格式"，不能提供 Lean 依赖 |

**结论（问题 1）**：PC3 是唯一可用的 mathlib 源，且**已经接好**；PC4 只作模板参考，接它没有构建意义。

---

## 2. 三个探针：实测通过

| 探针 | 内容 | 结果 |
|---|---|---|
| `c_ext/lean/A5ArithM7c22.lean` | M7c-22 判决的**整数算术核**：Catalan(6)=132、类大小和 60、Σtr=600、m₁=10、m₃=m₃'=2、m₄=10、m₅=14、Σm_ρd_ρ=132、Σm²=404=(1/60)Σχ² | `lake env lean` **exit 0** |
| `lake build A5CharQ5` | 仓库里既有的 A₅ 形式化 | **3509 jobs 全部通过**（CharValues 17 s、顶层 15 s） |
| `c_ext/lean/A5HandshakeM7c23.lean` | `import A5CharQ5.CharValues` 后引用 `finrank_icosahedralRep`、`card_G`、`char_one/char_sG/char_tG/char_sG_sq/char_sG_sq_tG`、`icosahedral_simple`，并证 `2·finrank = 6` | `lake env lean` **exit 0** |

复现命令（在 `H:\lean\work\gh_liuxudong\lean` 下）：

```
& "C:\Users\shtcl\.elan\bin\lake.exe" env lean "H:\lean\work\bh_entropy_benchmark\c_ext\lean\A5HandshakeM7c23.lean"
& "C:\Users\shtcl\.elan\bin\lake.exe" build A5CharQ5
```

**一个可省的坑**：`A5CharQ5` 三个文件都声明在**根命名空间**（无 `namespace` 包裹），`open A5CharQ5` 会报 `unknown namespace`，直接引用即可。

---

## 3. 接口清单：A5CharQ5 里到底有什么

`G := alternatingGroup (Fin 5)`，群阶 `card_G : Nat.card G = 60` 已证。可复用的部分：

| 层 | 已证内容 | 与 M7c 的关系 |
|---|---|---|
| 表现 | `pA⁵=1`、`pB³=1`、`(pA²pB)²=1`，`rels` + `PresentedGroup`，`card_P = 60`，`φ : P ≃* G` | 与二十面体转动群同构 |
| **12 点作用** | `cosetRep : Fin 12 → P`、逐元素的 `coset_a_i`/`coset_b_i`（`i = 0..11`）、`S_univ`、`std : P → Fin 12 × Fin 5`、`std_injective` | **这就是我们 12 条腿（= 十二面体 12 个面法向 = 正二十面体 12 顶点）上的置换作用** |
| 类结构 | `G_cycleType_cases`、`G_class_sG_card = 12`、`G_fiveCycle_count = 24`、`G_twoTwo_set_card`、`G_threeCycle_set_card` | 与 M7c-22 的类大小 \(1/15/20/12/12\) 同 |
| 3 维表示 | `icosahedralS/T`、`icosahedralRep : FDRep ℂ G`、`finrank = 3`、`ρG_injective`、`char_one=3`、`char_sG=1−α`、`char_tG=0`、`char_sG_sq=α`、`char_sG_sq_tG=−1`、`char_values_in_Q5`、`icosahedral_char_sum`、**`icosahedral_simple`** | M7c-22 用的 \(χ_3=(3,-1,0,\varphi,\bar\varphi)\) 在这里是**已证定理**，不是查表 |

**12 点作用唯一性**（为什么可以等同）：A₅ 的指数 12 子群只有 Sylow-5 正规化子一类（\(C_5\)，指数 12），故 A₅ 的 12 度传递作用在共轭意义下唯一；我们的 12 腿作用群阶 60、忠实（不同转动给不同置换）、在 12 顶点上传递（正二十面体顶点传递），因此与 `cosetRep` 那个作用共轭。**这一步是"能对接"的真正依据，不是"都用到了 A₅"这种弱话。**

---

## 4. 两条新阴性（M7c-23 脚本，`output/M7c-23_permchar_bridge.txt`）

### 4.1 \(U_g\) **不是**「A₅ 在 132 个非交叉配对上的置换表示」

最自然的猜想：132 = 非交叉配对数，那 \(U_g\) 该是置换矩阵、\(\operatorname{tr}U_g\) 该等于不动点数 \(\#\mathrm{Fix}(g)\)。实测**否**：

| 类 | 大小 | \(\Sigma\operatorname{tr}U_g\) | \(\Sigma\#\mathrm{Fix}\) | \(\#\mathrm{Fix}\) 取值 |
|---|---|---|---|---|
| 1 | 1 | 132 | 132 | 132 ✓ |
| \(2A\)（15） | 15 | 300 | 82 | 0,1,2,3,4,9,10,14,19 |
| \(3A\)（20） | 20 | 120 | 2 | 0,1 |
| \(5A\)（12） | 12 | 24 | 2 | 0,1 |
| \(5B\)（12） | 12 | 24 | 2 | 0,1 |

只有恒等元对上。原因清楚：**一般 A₅ 元把非交叉配对映成交叉配对**，\(\pi\) 基不是置换不变集，所以 \(U_g\) 在 \(\pi\) 基下不是置换矩阵。

### 4.2 整数迹是**格现象**，不是组合结构

\(\operatorname{tr}U_g\) 恰好都是整数（132/20/6/2/2），容易误读成"所以它是计数对象"。两条反证：

1. **减法检验**：\(χ_{\rm perm}-10\cdot\mathbf 1=(122,\,10,\,-4,\,-8,\,-8)\) 出现**负值** ⇒ 它**不是任何 A₅-置换表示的特征标**（置换特征标恒 \(\ge0\)）。
2. **机制**：\(U_g\) 是 4096 维标准基的置换，保格 \((2^{-3}\mathbb Z)^{\otimes12}\)；该格与 \(\operatorname{Inv}\) 的交是 \(g\)-不变格，其在不变子空间上的迹必为整数。**整数性由格保持给出，与"计数"无关。**

⇒ M7c-22 的 132 维对象**不是计数对象**：它的非平凡信息在内积（Gram）里，不在元素个数里。这条修正了我上一轮"十二面体胞仍只是计数"的措辞：**计数的是 \(j=\tfrac12\) 的等自旋假设（无形状、振幅是一个数），不是这个 132 维空间本身。**

---

## 5. 判决：接上能做什么、不能做什么

**能（有限断言，可机器核对）**：
1. 维数、类大小、多重数、\(m_1=10\) 的算术 —— 已做（探针 1，纯 ℤ，**不含 \(\sqrt5\)**：5A/5B 的 \(\varphi\) 项成对抵消）。这是一个意外的好消息：**本关判决不需要二次域**，形式化成本比预期低。
2. 3 维不可约的 \(\chi\) 值、类分类、不可约性 —— 仓库里已证，直接引用（探针 3）。
3. 下一步值得形式化的**最小件**不是 132×132 矩阵，而是 M7c-22 的**输入**：①A₅ 在 12 条腿上的作用（`cosetRep` 已有）；②\(\langle v_\pi|v_\sigma\rangle=(-1)^{n/2+L}2^{L-n/2}\) 这个**纯组合引理**（并图环数 + 符号）。后者就是纪律㉜ 的机器版，规模远小于矩阵。

**不能**：Lean 里目前**没有**自旋泡沫、相干态、Regge 作用量、\(6j\) 的渐近，所以线 B 的"测度/动力学"问题在 Lean 侧**没有落脚点**。PC3 能帮的是把每一步的有限断言钉死，**不能替我们决定哪个量是测度**。误判这一点，就会把"编译通过"当成"主线推进"。

---

## 6. 口径与纪律

**M7c-23 判断**：①PC3 = mathlib 提供者，已接好（8418 olean，toolchain 一致），实测三探针通过；PC4 = 方法论骨架，无构建能力，只作模板。②A5CharQ5 的 12 点作用与 M7c-22 的 12 腿作用是同一个 A₅-集（指数 12 子群唯一）。③**\(U_g\) 不是非交叉配对置换表示**（\(\operatorname{tr}\neq\#\rm Fix\)，除恒等元）。④**\(U_g\) 也不是任何置换表示**（减 10 个平凡分量后出现负值）。⑤整数迹由格 \((2^{-3}\mathbb Z)^{\otimes12}\cap\operatorname{Inv}\) 的保持给出。⑥M7c-22 判决的算术核**不含 \(\sqrt5\)**，已在 Lean 里核过。

**㉝** 报"某表示的整数迹说明它有组合/置换结构"前，必须 (a) 直接比对 \(\#\mathrm{Fix}\)，(b) 减掉平凡分量看是否出现负值（负 ⇒ 非置换特征标），(c) 若只剩整数性，须给出格保持或其他机制。**只有整数迹不构成组合结构证据。**

**㉞** 报"两套框架已接通/已对接"前，必须给出可复现的**构建或运行证据**（exit code、构建 job 数、产物字节），不能只凭"路径匹配""用了同一个群"这类弱依据；同时必须写清**接不通的那一半**（本关：测度/相干态/Regge 在 Lean 侧不存在）。

---

## 7. 产物

| 项 | 文件 |
|---|---|
| 脚本（Python） | `c_ext/M7c-23_permchar_bridge.py` |
| 输出 | `output/M7c-23_permchar_bridge.txt` |
| Lean 探针 1（算术核） | `c_ext/lean/A5ArithM7c22.lean`（`lake env lean` exit 0） |
| Lean 探针 2（A₅ 握手） | `c_ext/lean/A5HandshakeM7c23.lean`（`lake env lean` exit 0） |
| 本文件 | `c_ext/M7c-23_Lean桥接_PC3与A5CharQ5.md` |

**边界（不宣称）**：不宣称 132 维构造与 Lean 里的 `icosahedralRep` 已在类型层面同构（只证了"10 个平凡 + 2 个 3 维 + …"的维数账与 \(\chi\) 值一致）；不宣称 \(\#\rm Fix\) 的差异有任何物理含义（它只是"\(\pi\) 基非置换不变"的必然结果）；不宣称 \(A_5\) 之外（4 维、5 维不可约）已在 Lean 里可用（本仓库只有 3 维那支）；PC3 的 mathlib 为 2026-12-17 构建，若日后 `lake update` 需重验 toolchain 一致性。

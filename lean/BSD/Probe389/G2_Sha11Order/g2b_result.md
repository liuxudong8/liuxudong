# G2b — 独立 11-descent：#Sel₁₁(389a1)（探针结论 + Magma 脚本 + 接入）

> 日期：2026-10-15
> 位置：`C:\proj2\BSD\Probe389\G2_Sha11Order\`
> 上游：`g2a_result.md`（#Ш[11]=1 条件判定）、`Sha11_389.lean`（真证骨架 `sha11_order_one_of_sel11`）

## 探针结论（2026-10-15，WSL SageMath 9.5）

`EllipticCurve('389a1')` 方法列表：`selmer_rank`、`simon_two_descent`、`two_descent`、
`two_descent_simon`、`gens_certain`、`rank_bound`、`three_selmer_rank`——**仅 2/3-descent 家族**；
`selmer_group`/`primary_selmer`/`p_selmer` 均不存在。PARI 2.13.3 同（`ellrank` 为 2-descent）。
**本机无 11-Selmer 工具**——G2b 需 Magma。

## Magma 脚本（`g2b_sel11.magma`）

```magma
SetVerbose("Selmer", 2);
E := EllipticCurve("389a1");
S, mS := SelmerGroup(E, 11);
printf "Sel11(E) 阶 = %o\n", #S;
S2, mS2 := SelmerGroup(E);
printf "Sel2(E) 阶 = %o（已知权威值 4）\n", #S2;
r := Rank(E);
printf "=> #Sha[11] = %o / 11^%o = %o\n", #S, r, #S div (11^r);
```

运行：本地 `magma g2b_sel11.magma`，或**在线计算器** https://magma.maths.usyd.edu.au/calc/
（粘贴命令 Submit，匿名、限时——11-Selmer 可能较重，若超时可拆分重试或本地运行）。

## 预期与判定

- **预期 #Sel₁₁ = 121 = 11²**（与 G2a 的 #Ш_pred = 1 一致：descent ⟹ #Ш[11] = 121/11² = 1）；
- 若 #Sel₁₁ = 121 ⟹ **独立链闭合**（不依赖 BSD）：`sel11_order_389` 数据锚点 +
  `sha11_order_one_of_sel11`（Lean 真证，已就绪）；
- 若 #Sel₁₁ ≠ 121（如 11 或 1331）⟹ **与 G2a 矛盾** ⟹ 反证出 G2a/锚点/BSD 数值某处错——判别价值所在；
- 交叉核验：`Sel2 = 4` 应复现（Magma 手册 H133E28 权威值）。

## 接入步骤（拿到 #Sel₁₁ 后）

1. `Sha11_389.lean` 加数据锚点：`axiom sel11_order_389 : SelPOrder Curve389a1 11 = 11^2`；
2. 组合真证闭合：`theorem sha11_order_one_389' : ShaPOrder Curve389a1 11 = 1 :=
   sha11_order_one_of_sel11 sel11_order_389`；
3. `sha11_order_one_389`（G2a 数据锚点）降级为交叉验证记录或移除。

## 重大修正（2026-10-16）：Magma 无 11-descent

Magma 手册（Mordell--Weil Groups and Descent Methods）原文：
> "Magma has implementations of descent over Q for **n = 2, 4, 8, 3, 9, 5** as well as for
> isogenies of various degrees... One **cannot implement n-descent for general n**."
> Selmer Groups 一节："The only cases currently implemented are where φ is a **2-isogeny**,
> and where E'=E and φ is **multiplication by 2**."

**结论：11-descent 无任何现成工具**（Magma 只到 {2,4,8,3,9,5}；Sage 只 2/3；PARI 只 2）。
在线计算器实测 `SelmerGroup(E, 11)` / `SelmerGroup(E)` 均 Bad argument types——函数不存在。
本文件此前"Magma SelmerGroup(11)"路径**作废**（脚本 `g2b_sel11.magma` 保留作错误记录）。

## G2b 修正路径

| 通道 | 可行性 | 状态 |
|---|---|---|
| 11-descent（Magma/Sage/PARI） | **无工具** | 不可行（手写 11-covering 大工程） |
| 2-Selmer 独立 | Magma 权威 #Sel₂=4（H133E28） | 已闭合（R8） |
| 3/5-Selmer 部分独立 | Magma 有 3/5-descent | 可选（非 11，判别力有限） |
| **cyclotomic 主猜想通道** | **不可行**（见下） | 已推演否定（2026-10-16） |

主猜想通道推演（已否定）：X = Sel(E/K_cyc)^∨ ≅ ℤ₁₁² ⊕ G，char(X) = T²·char(G)；
series11：L₁₁(T) = 9T²+9T³+…（T² 系数 9 为 11-adic 单位）⟹ char(G)(0) 为单位。
**但** char(G)(0) = det(γ−1|G) = ∏(ζ_i−1)（ζ_i 为 γ 在 G 上的 11-幂根特征值）——
**单位只说明 γ 在 G 上无不动点，与 #G 无关**（G=ℤ/11、γ 乘 ζ₃ ⟹ char(0)=ζ₃−1 单位但 |G|=11）。
读 #G 需 L₁₁(T) 的 T³⁺ 高精度系数（series11 仅 mod 11¹）——**主猜想通道读不出 #Ш[11]**。

## 结论（2026-10-16）

**#Ш[11] 的独立确认（不依赖 BSD）在当前工具与数学通道下均不可得**：
- 11-descent：无现成工具（Magma 只 {2,4,8,3,9,5}，Sage 只 2/3，PARI 只 2）；
- 主猜想：char(G)(0) 单位 ≠ |G| 单位（推演否定）。
G2a 条件判定（#Ш[11] = 1，条件于精细 BSD 数值，判别余量 2×10⁶）为当前最佳挂账；
Lean 真证骨架 `sha11_order_one_of_sel11` 保留，待未来 11-descent 工具/文献接入。
可选增强：Magma 3/5-descent 做跨素数部分独立（约束 Ш[3]/Ш[5]，非 11）。

## 浏览器直跑实测（2026-10-16，Magma V2.29-10 在线计算器）

在 https://magma.maths.usyd.edu.au/calc/ 直接提交（60s 限时内，耗时 0.36s + 3.01s）：

**Effort=1（`MordellWeilShaInformation(E : ShaInfo)`）**：
```
Torsion Subgroup is trivial
Analytic rank = 2
The 2-Selmer group has rank 2
After 2-descent: 2 <= Rank(E) <= 2;  Sha(E)[2] is trivial
rank = [2, 2];  gens = [(1:0:1), (0:-1:1)];  sha = [<2, [0,0]>]
```

**Effort=2（同上 + `Effort := 2`，触发 3-descent）**：
```
The 3-Selmer group has rank 2
After 3-descent: 2 <= Rank(E) <= 2;  Sha(E)[6] is trivial
rank = [2, 2];  sha = [<2, [0,0]>, <3, [0,0]>]
```

**独立确认（代数 descent，不依赖 BSD）**：
- rank(389a1) = 2 精确；
- #Sel₂ = 4（秩 2），**Ш[2] 平凡**（复现 R8）；
- #Sel₃ = 9（秩 2），**Ш[3] 平凡**（新增独立确认）⟹ Ш[6] = Ш[2]×Ш[3] 平凡；
- 3-descent 后 rank/Sha 已定，提前返回（未及 5/8-descent）。

**对 G2 的意义**：BSD 预测 #Ш=1 的唯一可能偏差来源（若存在）不含 2、3 因子；
11 侧仍无任何 descent 工具——#Ш[11] 独立确认保持不可得（G2a 条件判定为最终挂账）。

## 状态

- [x] Sage/PARI 探针（无 11-Selmer）
- [x] Magma 手册查证（无 11-descent，路径作废）
- [x] 主猜想通道推演（char(G)(0) 单位 ≠ |G| 单位——不可行）
- [x] 浏览器直跑（Magma 在线）：rank=2、#Sel₂=4、Ш[2]、**Ш[3] 平凡独立确认**
- [x] G2a 条件结论定为最终挂账（g2a_result.md）
- [ ] 可选：5/8-descent（非 11，判别力有限，在线 60s 内未必完成）

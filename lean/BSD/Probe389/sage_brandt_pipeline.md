# Sage 安装 + Brandt module 复刻管道（389a1 / p=11 / K=ℚ(√−2)）

日期：2026-10-15
状态：**管道全通，Θ_{E/K,2} 全求和对靶进行中**

## 1. Sage 安装（完成）

- 方式：WSL Ubuntu-22.04 `apt-get install -y sagemath`（aliyun 镜像），**sagemath 9.5-4**
- 关键坑：① apt-get update 多次卡死（网络波动）——**索引已就绪可直接 install**；② 下载 228M 后停滞、apt 进程死——**wsl --shutdown 重启网络恢复**；③ **WSL 重启后 sudo 需要密码**（默认无 NOPASSWD，之前是时间戳缓存）——**用 `wsl -u root` 绕开**；④ 断点续传成功（228M→1006M→dpkg 配置完成）
- 验证：`sage --version` = SageMath 9.5（2022-01-30）

## 2. Brandt module 确认（完成）

- `BrandtModule(389, 1)`：**33 维**（Cl(R) 的规模，level 1 / disc 389 极大 order）
- Q = QuaternionAlgebra(−2, −389)：gen(0)²=−2, gen(1)²=−389, gen(2)=k=ij, k²=−778；disc=389，ramified=[389]
- 极大 order O basis：`(1/2+1/2j+1/2k, 1/4i+1/2j+1/4k, j, k)`，disc=389；i∈R（i=4b₂−2b₃−b₄）
- `right_ideals()`：33 个约化代表
- **f_E 特征函数**：T₂ 的 −2 特征空间（1 维，无污染）⟹ 整数向量
  `f_E = (0,0,0,1,−1,1,−1,−1,1,−1,−1,−1,0,0,1,−1,−1,0,0,2,2,1,0,0,0,1,1,−2,1,−2,−2,2,0)`
  特征值验证：**λ₂=−2, λ₃=−2, λ₅=−3** ✓（389a1 的 JL 像）

## 3. P_n^a = (r_n(a)·R̂) ∩ B 的实现（完成）

- **i_p**：p=11 分裂同构，i ↦ diag(u,−u)（u=√(−2)∈ℤ₁₁，Hensel 提升 mod 11⁵：u=60481）、j ↦ [[0,1],[−389,0]]、k ↦ [[0,u],[389u,0]]
- **r_n(a)**：i_p⁻¹([[1, a·p⁻ⁿ],[0,1]]) = 1 + (a/2pⁿ)j + (a/2upⁿ)k
- **P 的格条件**：x ∈ P ⟺ (pⁿ·[[1,−a·p⁻ⁿ],[0,1]])·M_x ≡ 0 mod p^{2n}（M_x = Σ x_t·i_p(b_t)，整数化 y=pⁿx）
- **求解**：关系核 [A | −p^{2n}I] 的整数核 → LLL 约化 → 分数格基 x=y/pⁿ
- **类匹配**：`P.is_equivalent(I_k)`（Sage 内建，Pizer Prop 1.18：theta series 预筛 + IJ̄ 的 norm-1 元素判定）
- **验证**：P₂^a 的类随 a 变化（a=1→9, a=2→21, a=3→13, a=4→1, a=5→4），f_E 值 −1/+1/0/0/−1

## 4. 关键 bug 修复记录

- 条件矩阵 A 模 pk（非域）kernel 不可算 → 整数核 [A|−p^{2n}I]
- **P 的整数化条件必须是 p^{2n} 而非 pⁿ**（x_t 分母含 p 幂；pⁿ 时 a 可逆导致条件退化、P 对 a 不敏感——已修复，a 敏感恢复）
- `O.ideal()` 有 is_commutative bug → 用 `Q.ideal()`

## 5. 脚本清单（Probe389/）

- `_sage_test_brandt.sage`：BrandtModule 基本探测
- `_sage_find_fE.sage`/`_sage_fE_probe.sage`：f_E 特征向量 + 特征值验证
- `_sage_ideal_probe.sage`/`_sage_cyclic_probe.sage`/`_sage_cyclic2_probe.sage`：理想/cyclic API 探索（结论：cyclic_right_subideals 是理想链提升，非 CH22 的 (a,u^i) 参数化，递归 NotImplementedError）
- `_sage_p_single.sage`/`_sage_p_lattice.sage`/`_sage_p_fixed.sage`/`_sage_p_debug*.sage`/`_sage_p_ideal.sage`/`_sage_p_class.sage`：P 格实现演进 + 类匹配
- `sage_install_log.txt`：安装日志

## 6. 待办

- **Θ_{E/K,2} 全求和**：Σ_{i=0}^{120}Σ_{a∈μ₁₀}(α·f(P₂^{a·u^i})−f(P₃^{a·u^i}))·(1+T)^i mod (121,T¹¹)，α=29, α⁻³=105, u=12, μ₁₀ Teichmüller mod 121/1331
- 对靶：10T²+69T³+T⁴+103T⁵+106T⁶+66T⁷+11T⁸+55T⁹+110T¹⁰
- 若系数差常数/符号：调 i_p 的共轭（j 的像）与归一化

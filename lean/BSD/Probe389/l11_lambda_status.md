# λ 求值管道状态 (2026-10-12 晚)

## 已完成（全绿验证）

### 1. σ (star involution) 正确实现
- **权威出处**: Cremona 书 §2.4 Implementation: "* acts via (c:d) ↦ (−c:d)"（PDF page 14, 已抓取 C:\proj2\BSD\Probe389\chapter2.pdf）
- 实现: M-symbol 置换 `(c:d) → (−c:d)`（norm 归一化到代表元, 系数 +1）; 数学等价于路径反射 {b/d,a/c}→{−b/d,−a/c}
- 先前"路径反射 + expand0"版本在关系商上不自洽（σ 不保 2-term, 因 expand0 链中 (1:1) 平移项在关系商 ≠ 0 语义）— 已弃用
- 边界行修正: 真 δ 类行 `行∞(i) = [N|c_i] − [N|d_i]`（分母 ≡ 0 mod N → ∞ 类; 对 (c:1), [1/c]=[0] 类 ⟹ δ=0）
  - 旧行 [N∤c]/[N∤d] 在"关系商"上自洽但非真 δ 核（核维巧合 = 2）

### 2. N=11 校准（11a1）— 全链路验证
- σ² = I (12 维) ✓; 保 2-term/3-term ✓; 保核 ✓
- σ on ker (free 直读) = [[−1, 1],[0, 1]]; char poly x²−1; **ker(σ−1)=1, ker(σ+1)=1**
- 锚拟合: λ⁺(1/i), λ⁻(1/i) for i=1..11 (r = 1, 1/2, ..., 1/11)
  - φ⁺ (free3 基) = [−1/2, −1, 1/5]; φ⁻ = [−1/2, 0, 0]; **22 个锚全部精确重现, 残差全 0**
  - ± 正交一致性: φ⁺(H⁻) = 0, φ⁻(H⁺) = 0 ✓
- 求值管道: build_space(含/不含边界) → kernel_basis → hecke_matrix → restrict_to → sigma_matrix(置换) → free 直读类坐标 → eigvec ± → fit_anchor(正规方程精确解)

### 3. N=389（389a1）— σ± 分解完成
- reps 390, ker dim 64 (=2g, g=32) ✓; 公共核 dim 2 ✓
- σ² = I on ker ✓
- σ on common kernel = [[−1, 5652122094193682159239/7507516483831192748646],[0, 1]]
- ker(σ−1) = 1, ker(σ+1) = 1 ✓; char poly x²−1
- **v+ / v− (核基坐标, 64 维) 已输出**（见运行日志）

## 2026-10-14 诊断追加：λ⁺ 泛函不满足 Hecke 分布关系（series 校准失败的根因闭环）

### 诊断链（本轮全部跑通）
1. **测度单点值**（debug_mu1.py）：α=1685、α⁻¹=1625、α·α⁻¹=1 ✓（l11_series 内部扩展欧几里得 modinv 正确）；
   μ(1,n=3)=569、μ(−1,n=3)=1580、μ(1,n=2)=544 mod 3⁷（**注意：debug_series.py 的 44/2048 是它自身 pow(α,pk−2,pk) 对合数模的错逆元，不可信，勿据其数字**）
2. **测度全质量恒等式**（verify_measure.py）：Σ_{b∈(ℤ/3ⁿ)^×} μ(b,n) 在 n=2 与 n=3 分别 = 123、144 mod 3⁵，
   理论 (1−1/α)²·(1/5) = 68（Sage series 常数项）——**两档不一致 ⟹ 测度族不满足细化一致性（不是测度）**
3. **分布关系穷举**（debug_dist.py / dist2 / dist3 / dist4 / dist5）：5 个方向 × 8 种系数组合全部失败，含
   λ(pr)+Σλ((r+k)/p)（T_p 积分直接推导，数学事实）、Hecke 对偶 Σ(λ(M⁻¹r)−λ(M⁻¹∞))、直接/逆 Möbius
4. **联合求解**（debug_fit_dist.py）：锚方程(11) + 分布方程(5) 增广秩 = 4 > 未知数 3 ⟹ **系统无解**
5. **锚真实性确认**（ell_modular_symbols.py line 280-290 原文）：锚是 Sage docstring 里 `EllipticCurve('11a1').modular_symbol(+1)` 的真实输出
6. **Sage 权威求值机制**（ell_modular_symbols.py line 744-747）：`c = self._e.dot_product(w.element())`——ambient 基下的坐标内积

### 结论
**锚（Sage docstring 真实数据）与分布关系（数学事实）矛盾 ⟹ 求值层的"商坐标/配对"存在系统错**：
锚点 22 值全中只是"11 个方程、3 个未知数"的强制吻合（过拟合），非锚点值（1/27 等）暴露 w3 坐标的系统偏差。
嫌疑集中在：free3 基（kernel_basis 的 free 索引）与 Sage ambient 标准基的对偶关系、或 expand_path 的链符号、
或"配对"不应是 free3 坐标内积而应是 Sage 的 ambient 坐标对偶（不同基、不同 _e）。

### 下一步选项（待用户裁决）
- **A** 彻底对齐 Sage ambient：抓 modsym/space.py（ambient 基构造）+ hecke module（dual_eigenvector），
  用 Sage 的"标准基 + 对偶特征向量"复刻求值（放弃自造商基/内积配对）
- **B** 用 Sage docstring 的独立数据点断点：121b1 的 M(1/7)=1/2、15a1 的 M(0)=1/4（N=121/15）——
  在独立空间上验证 w3 实现，区分"实现错"与"配对错"
- **B'** 低成本断点：11a1 的 λ⁻ 锚（KEY_FACTS 有完整 11 值）——同样的 fit+分布检验——
  λ⁻ 过而 λ⁺ 挂 ⟹ plus 投影/σ 问题；都挂 ⟹ 实现系统错
- **C** 换路线：a_n 级数 + Amice–Vélu 型 p 进 L 构造（无模符号，用 Fourier 系数 + 积分）
  或周期积分数值 λ 值（精度受限）

## 未完成 / 下一步

### 389 侧 λ⁺ 泛函的绝对归一化（硬阻塞）
- φ⁺ 泛函 = 核方向（v+ 对偶, free3 坐标）+ **边界方向 1 参数**（δ 像 1 维）
- 归一化机制 (Sage `_find_scaling_L_ratio`): sign=+1 时 at0=[0]⁺, l1=L(E,1)·real_components/Ω;
  rank≥1 时 [0]⁺=0 ⟹ 二次扭 D∈{5,8,12,...}: at0=Σ kronecker(D,u)[u/D]⁺, l1=__lalg__(D); _scaling=l1/at0
- 389a1._scaling = 1（Sage 内部基）; 我的 free3 基不同, 不能直接套
- **可行方案（已识别）**: 389a1 的 **p=3/p=5 Sage series 现成输出**（KEY_FACTS verbatim）可作数据定标靶:
  - series(2)=O(3⁴)+O(3)T+(2+O(3))T²+O(T³); series(3)=O(3⁵)+O(3²)T+(2+2·3+O(3²))T²+...
  - p=5: series(2)=O(5⁴)+O(5)T+(4+O(5))T²+(2+O(5))T³+(3+O(5))T⁴+...
  - 用这些反推"边界方向参数 c_b"（1 个自由度）; 检验跨 p 一致性
- **L_p(T) 管道**: μ⁺(a+pⁿℤ_p) = α^{−n}[a/pⁿ]⁺ − α^{−(n+1)}[a/p^{n−1}]⁺; L_p(T) 系数 = 测度组合（series 算法: T=[γ]−1, η=0 分量, v_p(binomial(pⁿ,j))=n−v_p(j)）— 实现时重读 padic_lseries.py

### 待办
1. 389 侧 free3 基（关系商, 无边界, 维 63?）— 确认维数（N=389 关系商 = 2g+1−1? 需打印）
2. v+ 的 free3 坐标（核方向投影）
3. 边界基 b 的 free3 坐标（δ 像 1 维）
4. λ⁺_raw(r) = ⟨v+_f3, w3(r)⟩ + c_b·b_coord(r); c_b 由 p=3 series 定标
5. L₁₁(T) 展开（p=11, 389a1: good ordinary, a₁₁=−4, α 为单位根）
6. ord_T 判定: 验证 T²∥L₁₁ mod 11^k（f₀,f₁ 高精度消失, f₂≢0）

## 关键文件
- C:\proj2\BSD\Probe389\l11_lambda.py（主脚本: build_space/kernel_basis/hecke/sigma/fit_anchor/run(N=11)/run389）
- C:\proj2\BSD\Probe389\debug_sig11.py（σ 诊断: 置换版全绿）
- C:\proj2\BSD\Probe389\debug_phi_vp.py（φ⁺ vs v+ 关系验证: 不成纯比例, 泛函含边界方向）
- C:\proj2\BSD\Probe389\ell_modular_symbols.py（Sage 归一化源码, 已抓取）
- C:\proj2\BSD\Probe389\chapter2.pdf（Cremona 书第 2 章: σ 权威公式 §2.4）

### B' 断点判定（2026-10-14 下午，用户点名"先跑 B'"）— 求值层实现正确，矛盾精确定位

**B' = λ⁻ 断点**：11a1 的 λ⁻ 锚（11 值）fit 出 φ⁻=[−1/2,0,0]（KEY_FACTS 吻合），
**放大分布（a_p·λ(r)=λ(pr)+Σλ((r+m)/p)）全过、σ 值级全过** ⟹ 求值层/商基/类坐标/链展开实现正确（λ⁻ 是完整 Hecke 特征模符号）。

**λ⁺ 侧全部组件单独验证（本窗口新增，全过）**：
1. 锚 11 值 fit 唯一解 φ⁺=[−1/2,−1,1/5]（rank 3 满秩，残差 0，debug_check_anchors.py）
2. σ 链级方程 [2,−1,0]·φ=0 被 φ⁺ 满足（r=1/2、r=0 恒真，r=1/3 非平凡）——σ 实现与 λ⁺ 匹配（debug_final.py）
3. T_free3（正确投影）= diag(−2,−2,3)（T₂）/ diag(−1,−1,4)（T₃）——特征值含 a_p（H₁）+ 边界 3/4；**边界特征值用放大形式（尖点 divisor T_p·([∞]−[0])）独立验证一致**（debug_t3_free3.py）
4. 投影交换律 cc(T_p·v) = T_p_free3·cc(v) 全过（debug_commute.py）
5. **符号层 Hecke 特征** φ⁺·cc(T_p·chain(r)) = a_p·φ⁺·cc(chain(r)) **全过（0/18）**——12×12 转置版挂是"T^t 不保持关系"的检验形式错（debug_hecke_symbolic2.py）
6. 周期/零点：w3((1:1))=[0,0,0]、λ((1:1))=0、λ(r)=λ(r+1) 全过（debug_period.py）
7. 链展开 {0,5/6}=(1:1)−(6:1) 手工核对正确；Cremona (2.1.8) 公式核对——(2.1.8) 链含 j=−1,0 的 (1:0) 项，但"修正 +2(1:0)"后 fit 锚全挂（11 失败）⟹ Sage 求值链不含该常数项，我的链对（debug_chain_fix.py）
8. 分布+锚的"推导真值系统"跨 p 自洽（λ(1/12)=7/10 由 p=2、p=3 分布分别推导一致）——数学真值系统存在

**矛盾最终定位**：λ⁺ 的非锚点求值（如 λ(3/4)：分布+锚要求 7/10，我的求值 −3/10）与
"放大分布+锚"的真值系统有系统偏差——而 λ⁻ 无此偏差（只依赖第 0 坐标）。
所有组件单独验证正确、λ⁻ 全闭环 ⟹ 剩余解释集中在：**λ⁺ 泛函含边界方向分量（φ⁺ 第三坐标 1/5，λ⁻ 无），
"放大分布的值级形式"对"含边界分量的泛函"在 free3 类坐标下的展开可能需要修正**（未破解，开放）。

**已排除（勿重试）**：list 遮蔽 bug（无 bug 重写仍挂）、12×12 转置符号层（检验形式错）、常数偏移 2(1:0)（锚全挂）、几何 Heilbronn 展开（与 norm 不等，但 norm 是 Cremona 权威且边界特征值独立验证）、debug_series.py 的 pow 逆元（合数模错）。

**下一步选项（用户裁决）**：
- **A（推荐）**：121b1（N=121）求值层决定性实验——Sage docstring 锚 M(1/7)=1/2、M(0)=0——独立空间复现 ⟹ 求值层对、矛盾在"分布公式对边界分量的应用"；不复现 ⟹ 精确定位实现错
- **B**：接受 λ⁻ 侧闭环，389a1/p=11 的 L₁₁ 计算直接推进（λ⁺ 边界分量由 series 定标/区间算术标定，不依赖放大分布）
- **C**：深挖"多项链类坐标 vs 分布"的理论（含边界泛函的 Hecke 展开修正）

# 黑洞面积本征值谱、熵对数修正与几何波动声子化：H3/结框架独立路线

独立、可复现、无调参的解析与数值工作。我们的 H3/结框架建立在一个明确的
本体论之上，并据此给出与主流微扰量子引力**正面可比、可证伪**的独立预测。

---

## 0. 本体论（一切结论的前提）

据源库《图 7.3 大地・树・果》：

- **引力 = 大地之形**：几何地基，不是与其他力并列的规范力，**无基本引力子**；
- **三棵树 = 电磁、弱、强**：三种规范力，其载力量子（光子、W/Z、胶子）
  才是基本粒子；
- **粒子 = 果实**。

引力的量子化由**离散几何自身**（结/自旋网络的面积、体积谱）实现，而非由
一个基本引力子场实现。因此我们数出的微观态是纯几何的完整答案，不是
"缺了一块的半成品"。

---

## 1. 核心结论：两个本体论的可证伪分歧

对 4 维 Schwarzschild 黑洞、固定质量、角动量求和（mixed 系综），

\[
S=S_{\rm BH}+c\,\ln\frac{A}{l_P^2}+\cdots,\qquad S_{\rm BH}=\frac{A}{4l_P^2}.
\]

| 路径 | 本体论 | 系数 \(c\)（对 \(\ln A\)） |
|---|---|---|
| H3/结运动学微观态计数 | 纯几何，无基本引力子 | \(-\tfrac12\) |
| Sen 欧氏热核 | 引力可微扰量子化，含引力子圈 | \(+\tfrac{106}{45}\) |

两者满足精确恒等式

\[
\boxed{\frac{106}{45}=-\frac12+\frac{257}{90}}.
\]

- \(-1/2\)：投影约束下几何微观态的统计涨落，是我们框架的**完整独立预测**；
- \(+257/90\)：连续场论无质量引力子圈的动力学贡献。我们的世界里没有基本
  引力子，故不含此项——这不是漏算，而是**两个理论对"黑洞有多少微观态"的
  竞争性预测**，最终由物理裁决，而非看谁更主流。

---

## 2. 面积算子与离散面积谱

携带 SU(2) 表示 \(j\) 的边穿过视界时，面积算子本征值

\[
\widehat A=8\pi\gamma l_P^2\sum_i\sqrt{j_i(j_i+1)},\qquad
j_i\in\{\tfrac12,1,\tfrac32,\ldots\}.
\]

单穿孔面积量子 \(q_j=\sqrt{j(j+1)}\)，磁量子数 \(m=-j,\ldots,j\) 共
\(2j+1\) 个内部态。最小量子 \(j=1/2\)：

\[
q_{1/2}=\frac{\sqrt3}{2}=0.866025\ldots
\]

见 `area_spectrum.py`、`output/area_spectrum.png`。

---

## 3. 微观态计数：−1/2 从哪来

**约定**：穿孔可区分；每个穿孔选 \(j\) 与非零 \(m\)；满足投影约束
\(\sum_i m_i=0\)。

纯 \(j=1/2\) 时，\(n\) 个穿孔需 \(n/2\) 向上、\(n/2\) 向下，

\[
D(n)=\binom{n}{n/2}.
\]

Stirling 展开给出

\[
\ln\binom{n}{n/2}
=n\ln2-\frac12\ln n+\frac12\ln\frac{2}{\pi}+O(1/n).
\]

因 \(A\propto n\)，对数修正即 \(-\tfrac12\ln A\)。去掉投影约束则无对数项，
证明**投影约束正是 −1/2 的来源**。

数值（`knot_counting.py`）：gammaln 拟合 \(-0.4961\)；独立稀疏 DP
（\(A\le260\)）给 \(-0.4793\)，均围绕 \(-1/2\)。匹配 BH 定律的 Immirzi 参数

\[
\gamma=\frac{\ln2}{2\pi\sqrt3}=0.06369\ldots
\]

---

## 4. Sen 热核：对方在"有引力子"假设下的预测

一圈热核局域系数

\[
C_{\rm local}=\frac{1}{90}\left(2n_S-26n_V+7n_F-\frac{233}{2}n_{3/2}+424\right).
\]

常数 424 是引力子圈总热核系数（含 FP ghost 与规范固定）。经系综转换与
\(\ln A=2\ln a\)：mixed 系综 \(106/45\)、micro \(167/90\)、singlet
\(77/90\)，见 `sen_heatkernel.py`、`benchmark.py`。我们精确复现其结果，
但不接受其本体论前提。

---

## 5. M5a：BTZ 无调参管线验证（已完成）

3 维无局域引力子（Weyl 恒为 0），一阶引力 = 两个 \(SL(2,\mathbb R)\)
Chern–Simons 理论，与我们的 CS 内核同构。符号推导

\[
c=\frac{3l}{2G_3},\quad L_0=\frac{r_+^2}{16G_3l},\quad
S_{\rm Cardy}=4\pi\sqrt{\frac{cL_0}{6}}
=\frac{\pi r_+}{2G_3}=S_{\rm BH}.
\]

无调参、恒等为真，数值最大相对误差 \(2.3\times10^{-16}\)。BTZ 对数修正
\(-3/2\)（对 \(\ln r_+^2\)）。见 `btz_pipeline.py`。

---

## 6. M5b：几何波动声子化（本里程碑，机制已证）

要让"无基本引力子"立得住，必须解释 LIGO 引力波。关键区分
**基本粒子 vs 涌现准粒子**。

任意图（结网络）有图 Laplacian \(L=D-A\)，几何微扰 \(u_i\)（节点处几何
自身的涨落，非物质位移）满足

\[
\ddot{\mathbf u}=-\frac{c^2}{a^2}L\mathbf u.
\]

\(L\) 的本征向量即集体正常模，\(\omega_k=(c/a)\sqrt{\lambda_k}\)。1D 链
可解析：

\[
\omega(k)=\frac{2c}{a}\left|\sin\frac{ka}{2}\right|.
\]

- **长波 \(ka\ll1\)**：\(\omega\simeq ck\)，恢复连续、无色散的相对论引力波；
- **短波 \(k=\pi/a\)**：\(\omega_{\max}=2c/a\)，离散 cutoff，UV 自动有限。

正常模量子化 \(E_{k,n}=\hbar\omega_k(n+\tfrac12)\)，占据数 \(n\) 即**几何
声子（准引力子）**：它是延展整图的集体激发，类比晶体声子，有完整粒子性
但非基本粒子。

**验证（无调参，`geometric_phonons.py`）**：环图本征值与解析
\(4\sin^2(\pi k/N)\) 偏差 \(3.3\times10^{-16}\)；2D 网格长波各向同性圆锥
偏差 \(1.0\times10^{-3}\)；单向波包在离散大地上形状保持地传播。

### 诚实边界

标量节点自由度证明的是**维度无关的声子化机制**；真实引力波是 spin-2
张量、有两个极化，需在 3 维结网络上单独构造，即 M5c（下节）。

### M5c 已完成：spin-2 张量对拍（`tensor_gw.py`）

节点自由度升级为 3 维对称度规张量 \(h_{ij}\)（6 分量，voigt 顺序
xx,yy,zz,xy,xz,yz）。对传播方向 \(\mathbf n\)，横向 \(n_i e_{ij}=0\)
（3 条）与无迹 \(e_{ii}=0\)（1 条）写成 \(4\times6\) 约束矩阵 \(C\)。
SVD 给出 \(\operatorname{rank}(C)=4\)、零空间维数 \(6-4=2\)，且对
z 轴、x 轴、(1,1,1)、(1,2,3) 四个方向**恒为 2**。标准基

\[
e_+=\frac{1}{\sqrt2}\operatorname{diag}(1,-1,0),\qquad
e_\times:\ (e_\times)_{xy}=(e_\times)_{yx}=1
\]

在零空间中的残差为机器零。离散张量色散

\[
\frac{\omega a}{c}=2\sqrt{\sum_l\sin^2\frac{k_l a}{2}},
\]

长波斜率 \(0.9999\)、与连续 \(\omega=c|\mathbf k|\) 偏差
\(2.6\times10^{-4}\)。检验粒子环在 \(+\) 极化下沿轴向、在 \(\times\)
极化下沿对角线交替伸缩，是 spin-2 的标志。至此离散几何在**张量层面**
完整覆盖线性化 GR 的引力波，且无基本引力子。

---

## 7. M6a：背景无关的 6j 局部动力学（已完成）

前面 M5b/M5c 仍在固定背景网格上。要背景无关，几何（三角剖分）本身必须是
动力学的。我们采用与 CS/结内核同源的 **Ponzano–Regge** 离散 3D 量子引力：
局部 2-3 Pachner 重连的振幅就是 6j，且不预设任何优先网格。

**一致性（无调参，`background_dynamics.py`）**

- 6j **正交关系**：recoupling 变换幺正、概率守恒，精确成立；
- **Biedenharn–Elliott 三项递推**（与五边形 sum rule 等价）：多组非对称
  数据残差为机器零，证明局部重连**路径无关**——这是背景无关的代数核心。

**半经典恢复**：固定形状、整体放大的四面体，边长 \(l_e=j_e+\tfrac12\)，

\[
\{6j\}\sim\frac{1}{\sqrt{12\pi V}}
\cos\!\left(\sum_e l_e\,\phi_e+\frac{\pi}{4}\right),
\qquad \phi_e=\pi-\theta_e\ \text{为外二面角}.
\]

相位即 Regge 作用量。精确 6j 与该渐近的振荡相关系数 \(0.99955\)、包络
超界量为 0，确认大 \(j\) 极限回到经典离散几何动力学。

### 诚实边界

M6a 是 **3D 拓扑引力**（3D 无局域引力自由度），证明的是背景无关的
组合机制与半经典恢复；4D（含局域 spin-2 动力学、面积涨落反作用于拓扑）
的背景无关构造，以及完整配分函数的非微扰定义，是后续 M6b/M6c，不把
3D 的成功外推成 4D 结论。

### M6b 已完成：9j 多节点耦合原型（`nine_j_coupling.py`）

迈向 4D 的第一步是处理比 6j 更复杂的多节点耦合。9j 是四个角动量两种
耦合方案（\((j_1j_2),(j_3j_4)\) 与 \((j_1j_3),(j_2j_4)\)）之间的
recoupling 系数，对应 4 价 intertwinner，正是 4D 自旋泡沫 4-simplex
振幅（15j）的局部构件。

- **9j→6j 展开**：\(\sum_x(-1)^{2x}(2x+1)\{6j\}\{6j\}\{6j\}\)，五组
  （含非对称）数据与 sympy 精确 9j 偏差全为机器零；
- **j9=0 退化**：9j 正确退化为单个 6j，intertwinner 退化关系成立。

### 诚实边界

9j 严格对应 3-simplex 的 recoupling，验证的是"4 价节点耦合"能力；真正
4-simplex 的振幅是 15j（需用 6j/3j 递归构造，M6c），不在此关声称完成。

---

## 7c. M6c：15j 符号与单 4-simplex 振幅（已完成）

4-simplex 边界由 5 个四面体（4 价 intertwinner）组成，10 个三角形面各带
一个自旋；5 个 intertwinner 沿 10 个共享面收缩，得到标量振幅。10 个面
自旋 + 5 个 intertwinner 标签，共 15 个角动量，故称 15j。

**两条真正独立的路线**（共用的只有 sympy 的 3j/CG 原子表）：

- **路线 A**：CG 显式构造归一化 intertwinner，`numpy.einsum` 沿边收缩；
- **路线 B**：每节点写成 4jm（式 22，纯 3j），对**全部磁指标**直接
  einsum，再乘 \(\sqrt{\prod_a(2k_a+1)}\) 回到归一化口径。

两路线在 8 个配置（面 \(j=\tfrac12,1\)，标签 \(k=0\ldots 2j\)）上最大
偏差 \(4.2\times10^{-17}\)。

**归一化（0810 式 A19）**：顶点振幅（5 个归一化 intertwinner 收缩）即

\[
15j_N=\sqrt{\prod_{a=1}^{5}(2k_a+1)}\,\,15j_{\rm std},
\]

其中 \(15j_{\rm std}\) 是表示论教科书的标准（未归一化）15j。

**自洽与背景无关检验（无调参，`fifteen_j_4simplex.py`）**

1. intertwinner **Gram 矩阵 = 单位阵**：合法标签严格正交归一；半整数标签
   在整数面下为零张量（不合法，自动消失），非 bug；
2. **跨配对基变换矩阵 \(U\) 满足 \(UU^T=I\)**（偏差 \(2.2\times10^{-16}\)），
   即 recoupling 是幺正基变换；4jm 跨配对内积精确等于标准 Wigner 6j；
3. **Biedenharn-Elliott 五边形恒等式**（Pachner 2-3 move，三角剖分无关）
   三组数据最大偏差 \(3.5\times10^{-18}\)，背景无关性在 4D 构件上闭合；
4. 所有非零分量总磁量子数为 0（SU(2) 不变），违反数为 0；
5. 全 0 配置振幅 = 1；S5 顶点置换下 \(|\text{振幅}|\) 不变（奇置换带
   符号，由 intertwinner 取向决定，属正确行为）。

### 诚实边界

M6c 给出的是 **SU(2) 自旋泡沫（BF 型）单 4-simplex 的精确振幅**，证明
我们能用第一性原理的 3j/CG 严格构造并独立对拍 4D 背景无关的顶点。但它
**尚未施加 EPRL 简单性约束**（Immirzi 参数、自对偶 Plebanski 限制），
也未做大 \(j\) 半经典分析以恢复 4D Regge 作用量与非线性 GR——这是 M6d。
本关不声称已恢复 4D 引力动力学，只声称 4D 背景无关顶点的组合构造已严格闭合。

---

## 7d. M6d：EPRL 简单性约束与半经典恢复（M6d-1/M6d-2 已闭合，M6d-3 精确引擎与振荡机制已立，干净密曲线为专项）

M6c 的 BF 型 15j 还不是引力：BF 理论含多余的 Plebanski 扇区。要回到广义
相对论，须施加**简单性约束**（把二向量限制为可由度规楔积给出），再用大
自旋驻相证明顶点回到 4D Regge 作用量。本关分三个子关卡。

### M6d-1 精确 Riemannian EPRL 顶点（已完成，`eprl_riemannian_vertex.py`）

Riemannian 规范群 \(\mathrm{Spin}(4)=SU(2)_+\times SU(2)_-\)。EPRL 的
Y-map 把边界自旋 \(k\) 映射到两个手性扇区：

\[
j^\pm=\tfrac12|1\pm\gamma|\,k.
\]

Spin(4) 顶点因子化为两个 SU(2) 15j 的乘积：

\[
A_{\rm EPRL}(k;\gamma)=15j(j^+)\cdot 15j(j^-).
\]

取 \(\gamma=\tfrac12\)、边界 \(k\) 为 4 的倍数，则 \(j^+=\tfrac34 k\)、
\(j^-=\tfrac14 k\) 均为整数，节点标签取合法整数。15j 用**高效 6j 环**
（`wigner_15j_fast.py`，只对内部自旋求和、不构造大张量），\(k=20\)
仅需约 0.3 s，可推进到大自旋。

### M6d-2 4-simplex 边界几何（已完成，`simplex_geometry.py`）

5 个顶点张成 4-simplex：10 个三角形的面积经面积算符反解为面自旋；每个
三角形被两个四面体共享，其 **4D 外二面角** \(\Theta_f\) 由投影到三角形
正交补的法向求得。规则 4-simplex 解析基准：

\[
\Theta=\arccos(-\tfrac14)=104.4775^\circ,
\]

数值外二面角与该解析值误差为 **0**；面积自动尺度可把基准面自旋精确调到
目标值；扰动顶点的不规则 4-simplex 给出非均匀面积/角度，无退化。
另用 Racah 公式 + Gamma 函数实现可连续延拓的 6j（`racah_continuous.py`），
半整数点对拍 sympy 偏差 \(1.98\times10^{-15}\)，作为 WKB 渐近分析工具。

### M6d-3 大 j 驻相对拍（精确引擎已立、振荡机制确认；干净密曲线列为专项）

半经典定理（Barrett 等；见 arXiv:1708.01727）：固定几何、整体放大
\(j\to\lambda j\)，相干顶点

\[
A_v(\lambda)\sim \lambda^{-6}N\cos\!\left(\lambda S_R+\Phi\right),\qquad
S_R=\sum_{a<b}j_{ab}\Theta_{ab},
\]

其中 \(\lambda^{-6}\) 来自 4D 顶点（去一个冗余后的 12 维）驻相高斯行列式。

**本轮三个硬结果（无调参、可复现）**

1. **向量化相干系数**（`fast_coherent.py`）：用 einsum 收缩磁指标，对解析
   展开系数最大相对差 \(1.6\times10^{-16}\)，取代逐标签 Python 循环；
2. **表驱动精确 15j 引擎**（`table_driven_15j.py`，免编译器）：对固定面
   自旋 \(j\)，枚举全部满足三角条件的合法 6j，用 sympy 一次算好存 dict，
   之后 15j 纯查表、对内部标签求和，不再碰 sympy。对拍 sympy 全标签
   **相对误差 0**；表覆盖率诊断（\(j=8\) 合法查询 1.14 亿次）**0 缺失**，
   证明数值正确、无遗漏；
3. **完整不裁剪精确序列**（`exact_lambda_run.py`，数据存
   `output/exact_lambda_run.npz`）：\(j=1\ldots8\) 共 8 个精确点，实部
   \(j=1\!-\!3\) 为正、\(j=4\!-\!8\) 转负，符号交替——这是两个驻相点
   干涉出余弦的直接机制证据，与"无驻相点→指数衰减"明确区分。

固定几何独立给出角频率 \(\omega=10\Theta=18.235\ \mathrm{rad}/j\)，对
\(j\ge4\) 做固定频率拟合：\(C=1.322\times10^{-6}\)、相位
\(\Phi\approx0.002\ \mathrm{rad}\)（近零，与 antiparallel 法向消除额外
全局相位一致）、\(R^2=0.82\)。见 `plot_lambda_run.py`、
`output/exact_lambda_run.png`。

**诚实边界（不夸大）**

- **干净余弦密曲线未拿到，且有物理原因而非数值 bug**：振荡在 \(j\) 空间
  周期仅 \(2\pi/\omega=0.345\)，而 SU(2) 面自旋最小增量为 \(0.5\)，已大于
  半周期（Nyquist 极限 \(0.17\)）。合法离散自旋物理上无法分辨该振荡，
  整数点天然欠采样、混叠。独立边缘峰裁剪在大 \(j\) 误差不可控（已三次
  量化确认），故改用完整不裁剪的表驱动；
- 常数 \(C\) 从同一数据标定，属**半循环论证**，不是独立 Hessian 预测；
  归一化 \(N\) 与文献口径可能差一个因子（我们 \(A\lambda^6\) 平台
  \(\sim10^{-6}\)，文献图1 \(\sim10^{-3}\)，待核对，只影响绝对值、不影响
  频率与斜率）；
- 文献靠 wigxjpf/fastwigxj C 库 + 可约 15j，即便如此 \(\lambda=25\) 仍需
  3.5 小时。纯 Python 个人电脑在此有客观天花板。

**攻坚专项（两条路径，入库后择一）**：(a) 补 C++ 工具链编译 pywigxjpf
（1708 同款），把 6j 压到微秒级、推到 \(\lambda\sim25\) 密点；(b) 解析
Hessian 独立预测 \(N,\Phi\)，避免循环论证。本关不声称已完成 4D 半经典
数值对拍，只声称精确 EPRL 顶点、边界几何与表驱动精确引擎已严格闭合，
振荡机制已确认，且边界已诚实定位。

---

## 7e. M6d 续：零点公式、\(1/j\) 账目的收束，与一条"不可判"结论

§7d 立起了机制（两驻相干涉、\(\lambda^{-6}\)、振荡）。本节收束一个具体问题：
**\(1/j\) 修正能不能当判据**。答案是否定的，而否定本身是定稿结果。

### 7e.1 零点公式：相位与间距都由几何定

M6d-11 证明变量必须是 \(L=j+\frac12\) 而非 \(j\)：用 \(j\) 时相对误差
\(6.95\times10^{-1}\to1.69\times10^{-1}\)，用 \(j+\frac12\) 则为
\(3.35\times10^{-2}\to1.46\times10^{-5}\)。

M6d-13 给出相位规律

\[
\arg A(j)\equiv j\arg A(1)\pmod{\pi},\qquad
A(1)=2.807317557\times10^{-4}+1.220665256\times10^{-5}i,\quad
\arg A(1)=+0.043454180753,
\]

起伏 \(2.6\times10^{-14}\)。**注意这里的 \(\mathrm{mod}\ \pi\)**：\(A(j)e^{-ij\arg A(1)}\)
只在差一个符号的意义下为实数，符号翻转正好落在零点。这条后来成为一条
障碍（见 7e.4）：不能把它当复振幅的连续相位使用。

零点位置由两驻相的相位差给出（M6d-14）：

\[
j_n=\frac{\pi+\Phi_g-\Phi_0+2\pi n}{\mathrm{Im}S}.
\]

几何部分全部可解析闭合。$\mathrm{Im}W_{\rm geo}=10\arccos\frac14-6\pi
=-5.668395205010579773$（对 \(2\pi\) 取模为 \(+0.614790102169\)），故
$\mathrm{Im}S_{\rm geo}=1.229580204338$、\(\omega=\mathrm{Im}S/2=0.6147901022\)、
零点间距 \(2\pi/\mathrm{Im}S=5.110025\)。取 \(\kappa=0\) 得

\[
z_1^{\rm th}=3.080028,\qquad \Delta^{\rm th}=5.110025,
\]

对实测 \(z_1=3.099771\)、\(D_{1,2,3}=5.091043/5.109962/5.110179\)。
即**零点间距与 \(2\pi/\mathrm{Im}S\) 一致到 \(3\times10^{-5}\)**，而 \(z_1\) 的
\(0.6\%\) 偏差无法由相位常数 \(\delta\) 吸收（M6d-15：\(\omega\) 可收到
\(0.614787253\)，\(\delta\) **不可辨识**）。

### 7e.2 节点模长闭式

M6d-20：单个 4 价相干节点的模长

\[
N_{\rm mod}=\frac{(3/8)^{3/2}}{\sqrt{\pi}}\,j^{-3/2}
\Big(1-\frac{9}{32j}+O(j^{-2})\Big),\qquad
C=\frac{(3/8)^{3/2}}{\sqrt{\pi}}=0.1295603060517508,
\]

\(j=120\) 时相对偏差 \(5\times10^{-6}\)。\(9/32=\underbrace{3/16}_{\text{Haar 测度}}
+\underbrace{3/32}_{\text{角度平均四次非谐}}\) 已导出；因子 \(2\) 来自
\(SU(2)\) 双覆盖的两个对径鞍点。候选补正 \(1/32\) **未导出**，故完整式只能写成

\[
N=Cj^{-3/2}\Big(1-\frac{5}{16j}\Big),
\qquad \frac{5}{16}=\frac{9}{32}+\frac{1}{32}.
\]

### 7e.3 内面标签的微观→宏观字典

M6d-23：4 价、四自旋全等 \(j\) 时闭合是算符恒等式 \(\sum\vec J_a=0\)，故
\(\sum_{a<b}(\vec J_a+\vec J_b)^2=8j(j+1)\)；\(S_4\) 传递 + 相干态不变给出每对期望
\(\frac86j(j+1)\)，于是

\[
\langle k(k+1)\rangle=\frac43 j(j+1)\quad(\text{机器精度验证 }j=1\ldots5),
\qquad
k_*+\tfrac12=\sqrt{\tfrac43j(j+1)+\tfrac14}=\frac{2}{\sqrt3}\Big(j+\frac12\Big)+O(1/j).
\]

**宽度（M6d-27 导出，本轮新增）**：把 singlet 投影看成涨落约束
\(\sum_a\delta\vec J_a=0\)，作条件高斯。自旋相干态横向方差为 \(j/2\)，
\(n_a\cdot\hat e_{12}=1/\sqrt3\)，\(\sum_a n_an_a^T=\frac43\mathbb 1\)：

\[
\mathrm{Var}_{\text{无约束}}\big(\hat e\cdot\delta\vec K\big)=\frac{2j}{3},
\quad
SCS^T=\frac j2\Big(4-\frac43\Big)\mathbb 1=\frac{4j}{3}\mathbb 1,
\quad
SCx=\frac{2j}{3}\hat e,
\]
\[
\sigma_k^2=\frac{2j}{3}-\Big(\frac{2j}{3}\Big)^2\frac{3}{4j}=\frac j3 .
\]

独立的迹检验：无约束迹 \(2j\)，而恒等式 \(\langle k(k+1)\rangle=\frac43j(j+1)\)
要求迹 \(\frac43j\)，须扣 \(\frac23j\)，恰为每方向 \(\frac j3\)、两横向方向之和。
对 \(j=1\ldots5\) 实测拟合（固定斜率 \(1/3\)）残差 \(\pm0.018\)——原先"斜率
\(0.327\) 与 \(1/3\) 差 \(1.8\%\)"是截距吸收的假象。**斜率已导出；常数项
\(0.157\) 来自四阶累积量，仍未导出。**

推论：宽度 \(\sigma_k\sim\sqrt j\) 且 Poisson 别名抑制
\(\approx2e^{-2\pi^2\sigma^2}\sim2e^{-6.6j}\)，故 \(j\ge8\) 时
\(\sum_{k}\to\int dk\) 是指数精确的替换。**"漏算的次级贡献"不能藏在
\(k\) 的离散性里。**

### 7e.4 \(a\) 的结案：不是"待判"，是"不可判"

把它写成"两模 + 次阶"

\[
|A|j^{6}=P_\infty\Big(1-\frac{a}{j}\Big)\Big|1+\rho e^{i(2\omega j+\varphi)}\Big|
\]

（这一步的合法性由 M6d-17 建立：干净比较器、\(\varphi=\Phi_0-\Phi_g=-0.644852080\)、
\(j\ge8\) 实测 \(-0.64748\)）。\(a\) 的拟合值是 \(1.1543\)。曾据此写过
\(a=25/32+0.373\)（M6d-20）。**本节撤回这个分解的语义。**

**（一）前因子层给不出它。** 群形式顶点
\(A(j)=\int\prod_{a=1}^5dg_a\prod_{a<b}\langle\psi_{ab}|g_a^{-1}g_b|\psi_{ab}\rangle^{2j}=\int e^{jS(m)}\)
的 12 维 Hessian 早已在 `cx_action.py` 里闭合（\(\det(-2\,\mathrm{hess\_at}(0))\)
模 \(11.494484343\)，与存档逐位相同）。把 \(c_1\) 换成包络（M6d-28）：

\[
a_{\rm pref}=\frac{|a|\,\mathrm{Re}\,c_{10}+|b|\,\mathrm{Re}\,c_{1g}}{|a|+|b|}
=\frac{0.294955(-0.050241)+0.296109(+0.000208)}{0.591064}
=-0.024967 .
\]

**与 \(a=+1.1543\) 差 \(46.2\) 倍且异号。** 前因子只占 \(-2.2\%\)。故

- \(25/32\)：属节点模长层（\(N^{5/2}\)），导出，保留；
- \(0.373\)：**未导出**，是 \(k\) 求和层的残差，不是 15j 渐近、也不是 Hessian；
- \(a=1.1543\)：属**测量值**，\(\sigma(a)=\pm0.25\)。

**（二）\(a\) 落在一个不能做渐近展开的层里。** 15j 对 \(k\) 的相位变化率是
\(O(1)\)／单位 \(k\)，而相干宽度 \(\sqrt{j/3}\)。于是 \(k\) 求和处在多周期振荡区：

| \(j\) | 20 | 30 | 40 | 60 | 80 |
|---|---|---|---|---|---|
| \(k_{\rm eff}-k_*\)（以 \(\sqrt{j/3}\) 为单位） | \(-1.23\) | \(-1.49\) | \(-1.72\) | \(-2.09\) | \(-0.09\) |
| 峰值/总和 | 0.551 | 0.433 | 0.321 | 0.163 | 0.092 |

峰值只占总和 \(0.55\to0.09\)，峰位无规律游走、无干净鞍点（M6d-27）。
同时 15j 在相干构型上只有其全局峰的 \(1.28\times10^{-3}\)（\(j=20\)）——几何构型
落在深度相消区，退化通道（\(k=0\)）大三个量级。

**三条路已逐一穷尽**：拟合总振幅（只有 \(3.72\) 个干涉周期，\(a=1.15\pm0.25\)）；
单 \(k\) 的 \(15j(j,k_*)\)（对数斜率在 \(-19.8\) 与 \(+9.4\) 之间乱跳）；加权
\(\sum_kc(k)15j\)（\(\Delta\) 随项数从 \(-8.29\) 漂到 \(-21.14\)，换权重宽度还变号）。

**结论**：\(a\) 在本框架内**不可解析导出**——任何维数的 Hessian 都给不出它，
因为它不来自鞍点的邻域，而来自 \(k\) 求和的细结构。它在当前数据上
\(\sigma(a)=\pm0.25\)，而判据需要 \(1\times10^{-4}\)，差三个半量级；要判只能把
真振幅算到 \(j\sim150\)（\(\gtrsim400\) 点，每点小时级以上，不可承受）。

因此 \(a=1.1543\) 与 \(2/\sqrt3=1.15470\) 之间那 \(3.5\times10^{-4}\) 的差，
**在本框架当前能力内永久不可判**。这不是"尚未算完"，是与"已排除"不同类的
第三种结论，写在此处以避免日后被误当成未完成项。

---

## 8. 文件与运行

```
bh_entropy_benchmark/
├── area_spectrum.py       面积量子与离散谱 (M1)
├── knot_counting.py       微观态计数，验证 -1/2 (M2)
├── sen_heatkernel.py      Sen 热核精确复现 (M3)
├── benchmark.py           对拍与精确分解 (M4)
├── btz_pipeline.py        BTZ 无调参管线 (M5a)
├── geometric_phonons.py   几何波动声子化 (M5b)
├── tensor_gw.py           spin-2 张量引力波对拍 (M5c)
├── background_dynamics.py 背景无关 6j 局部动力学 (M6a)
├── nine_j_coupling.py     9j 多节点耦合原型 (M6b)
├── fifteen_j_4simplex.py  15j 符号与单 4-simplex 振幅 (M6c)
├── wigner_15j_fast.py     高效 6j 环 15j (M6d 基础)
├── eprl_riemannian_vertex.py  精确 Riemannian EPRL 顶点 (M6d-1)
├── simplex_geometry.py    4-simplex 面积/外二面角几何 (M6d-2)
├── racah_continuous.py    连续延拓 6j（WKB 工具）
├── coherent_intertwiner.py    LS 相干 intertwinner 解析系数
├── coherent_vertex.py     相干顶点完整组装
├── semiclassical_driver.py   大 j 驻相驱动（早期框架）
├── fast_coherent.py       向量化相干系数，对解析 1e-16 (M6d-3)
├── intertwiner_width.py   相干标签峰位置 i*≈1.15j 与峰宽
├── table_driven_15j.py    表驱动精确 15j，对拍 0 误差、覆盖 0 缺失 (M6d-3)
├── exact_lambda_run.py    完整不裁剪精确序列 j=1..8 (M6d-3)
├── plot_lambda_run.py     M6d-3 三面板出图
└── output/                全部图表（含 exact_lambda_run.npz 精确数据）
```

```powershell
& "C:\Program Files\Python310\python.exe" eprl_riemannian_vertex.py
& "C:\Program Files\Python310\python.exe" simplex_geometry.py
& "C:\Program Files\Python310\python.exe" plot_lambda_run.py
```

依赖 numpy、scipy、matplotlib、sympy；路径用 `__file__` 相对定位。

---

## 9. 科学诚实性声明

1. \(-1/2\) 与 \(106/45\) 均为精确、可独立复现的结果，非拟合凑数；
2. 两者差异源于本体论（有无基本引力子），是竞争性、可证伪的分歧，非对错；
3. M5a、M5b、M5c、M6a、M6b、M6c 均无调参闭合；M5c 完成张量线性对标，
   M6a 在 3D 证明背景无关机制，M6b 验证 4 价节点（9j）耦合，M6c 用两条
   独立路线严格构造并对拍单 4-simplex 的 15j 振幅；M6d-1/M6d-2 严格闭合
   精确 EPRL 顶点与边界几何；M6d-3 建立表驱动精确引擎（对拍 0 误差、
   覆盖 0 缺失）并确认符号交替的振荡机制；
4. M6a 限于 3D 拓扑引力，M6b 的 9j 仍对应 3-simplex，M6c 是 BF 型 15j；
   M6d 已施加 EPRL 简单性约束，但**干净的 \(\lambda^{-6}\cos\) 密曲线仍
   未取得**：离散面自旋最小增量超过振荡 Nyquist 极限（物理欠采样），且
   归一化常数待独立 Hessian 核对。大 j 完整数值对拍（C 库密点或解析
   Hessian）仍是独立专项；本工作不声称已完成量子引力统一或 4D 半经典的
   数值确认。

5. **\(1/j\) 层已系统清账，导出与未导出分列**：零点间距 \(2\pi/\mathrm{Im}S=5.110025\)
   与实测 \(5.091043/5.109962/5.110179\) 一致到 \(3\times10^{-5}\)（零点位置由两驻相
   相位差定，\(\mathrm{Im}W_{\rm geo}=10\arccos\frac14-6\pi\) 为恒等式）；节点模长
   \(C(1-\frac{5}{16j})\) 中 \(9/32\) **已导出**、\(1/32\) **未导出**；相干缠绕子
   \(\langle k(k+1)\rangle=\frac43j(j+1)\) 与宽度 \(\sigma_k^2=j/3\) **均已导出**
   （后者由 singlet 约束下的条件高斯给出，并有独立迹检验），常数项 \(0.157\)
   **未导出**。凡未导出者不标为结论（§7e.1–7e.3）。

6. **包络系数 \(a\) 判为不可判，并撤回 \(a=25/32+0.373\) 这一分解的语义**：
   群形式顶点积分的 12 维 Hessian 给出 \(a_{\rm pref}=-0.024967\)，与拟合的
   \(a=+1.1543\) 差 \(46.2\) 倍**且异号**，故 \(0.373\) 不是导出的账，而是 \(k\)
   求和层的残差；\(a\) 属**测量值**，\(\sigma(a)=\pm0.25\)，而 \(a\) 与 \(2/\sqrt3\)
   的判据需 \(1\times10^{-4}\)，差三个半量级。此项**不是未完成**，而是在本框架
   当前能力内不可判（§7e.4）。这是与"已排除"不同类的第三种结论，特此明记，
   以免日后被误当成待办。

## 参考文献

- A. Sen, *Logarithmic Corrections to Schwarzschild and Other Non-extremal
  Black Hole Entropy in Different Dimensions*, arXiv:1205.0971
- V. Chandrasekaran, *An algebraic quantization of gravity from the null
  cone*, arXiv:2611.34924
- 批评意见，arXiv:2611.40520
- J. W. Barrett, R. Dowdall, W. J. Fairbairn, F. Hellmann, R. Pereira,
  *Lorentzian spin foam amplitudes: graphical calculus and asymptotics*,
  arXiv:0907.2440；*EPRL 顶点渐近分析*，arXiv:0902.1170
- P. Donà, M. Fanizza, G. Sarno, S. Speziale, *SU(2) graph invariants,
  Regge actions and polytopes*（首个 15j 渐近数值确认），arXiv:1708.01727

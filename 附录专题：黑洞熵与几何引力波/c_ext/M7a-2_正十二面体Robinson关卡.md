# M7a-2：正十二面体—Robinson 二面积与自复制关卡

## 结论

正十二面体确实提供了比“双 4-simplex 直接相加”更自然的几何来源，但价值不在重新寻找轴角，而在它的**正五边形面最小三角剖分**。

本文严格验证：

1. 正五边形不增加顶点的三角剖分，必给出两个黄金 gnomon \(G\) 和一个黄金三角形 \(T\)，面积多重集为
   \[
   \{a,a,\varphi a\},\qquad \varphi=\frac{1+\sqrt5}{2}.
   \]
2. 这两种三角形与 Robinson \(\varphi\)-膨胀细分相容，计数矩阵正是 Fibonacci 矩阵的平方。
3. 在 Robinson Perron 不动点，并把较小三角形面积取为外部尺度 \(n\)，平均纯面积候选为
   \[
   \boxed{\mathcal P_D=\frac{5-\sqrt5}{2}=1.381966011250105\ldots }.
   \]
4. 这仍不是最终的 \(G+n\) 定理：尚未证明它与 SU(2) 面积谱、既有驻值作用量及完整 Regge 测度相容。

因此，本关卡的正面结果是：**首次由 3D 凸几何同时生成二面积权重和既定 Fibonacci 自复制，而不是人为指定映射。** 但它还不能被写成“已唯一确定 \(\mathcal P\)”。

## 1. 与旧“十二面体轴角否证”不冲突

旧结论排除的是：用正十二面体/二十面体的对称轴夹角去拟合特定 CKM 角或 \(\alpha\)。两者对偶、旋转轴系相同，那条路线不再重开。

本关卡使用的是另一个对象：**面上的三角形面积和细分动力学**。旧轴角否证不覆盖这一问题。

正十二面体可取坐标
\[
(\pm1,\pm1,\pm1),\quad
(0,\pm\varphi,\pm\varphi^{-1}),\quad
(\pm\varphi^{-1},0,\pm\varphi),\quad
(\pm\varphi,\pm\varphi^{-1},0).
\]
由于 \(\varphi,\varphi^{-1}=\varphi-1\in\mathbb Q(\sqrt5)\)，统一缩放后顶点坐标、Gram 矩阵和二面角余弦均落在 \(\mathbb Q(\sqrt5)\)。二面角满足
\[
\cos\delta_D=-\frac1{\sqrt5}\in\mathbb Q(\sqrt5).
\]
这解释了为什么正十二面体是合法的 3D 凸几何候选，但“坐标属于该数域”本身还不是物理结论。

## 2. 正五边形最小剖分严格产生二面积

令正五边形边长为 \(1\)，对角线长为 \(\varphi\)。从任一顶点作两条对角线，得到三个三角形：

- 两个全等的黄金 gnomon：边长 \((1,1,\varphi)\)，角为 \((108^\circ,36^\circ,36^\circ)\)；
- 一个黄金三角形：边长 \((\varphi,\varphi,1)\)，角为 \((36^\circ,72^\circ,72^\circ)\)。

其面积分别为
\[
a=A_G=\frac12\sin108^\circ=\frac12\sin72^\circ,
\]
\[
b=A_T=\frac12\varphi^2\sin36^\circ.
\]
利用
\[
2\cos36^\circ=\varphi,\qquad
\sin72^\circ=2\sin36^\circ\cos36^\circ=\varphi\sin36^\circ,
\]
得到
\[
\boxed{\frac{b}{a}=\frac{\varphi^2\sin36^\circ}{\sin72^\circ}=\varphi}.
\]
数值为
\[
a=0.4755282581475768,\qquad b=0.7694208842938133.
\]

凸五边形无 Steiner 点的三角剖分共有 5 个，均为选择一个顶点的扇形剖分。脚本逐一计算五种选择，面积排序后全部为 \((a,a,\varphi a)\)。所以**面积谱不依赖扇形顶点选择**；只有后续手性/结匹配仍可能需要方向信息。

十二面体有 12 个五边形面，因此整体为
\[
N_T=12,\qquad N_G=24,\qquad F_\triangle=36.
\]
原边 30 条，每面增加两条面对角线，故
\[
V=20,\qquad E=30+12\times2=54,\qquad F=36,
\]
并满足
\[
V-E+F=20-54+36=2.
\]
总面积亦与标准公式逐符号一致：
\[
12(2a+b)=3\sqrt{25+10\sqrt5}.
\]

## 3. 二面积与 Fibonacci 自复制是同一个几何结构

采用上述十二面体选定的大小归一：
\[
G:(1,1,\varphi),\qquad T:(\varphi,\varphi,1),\qquad A_G=a,\quad A_T=b=\varphi a.
\]
Robinson \(\varphi\)-膨胀分解写为
\[
\boxed{\varphi T\longrightarrow 2T+G,\qquad
\varphi G\longrightarrow T+G.}
\]
其计数矩阵为
\[
\mathcal M=
\begin{pmatrix}2&1\\1&1\end{pmatrix}
=\begin{pmatrix}1&1\\1&0\end{pmatrix}^2=M^2.
\]
因此
\[
\operatorname{spec}(\mathcal M)=\{\varphi^2,\varphi^{-2}\},
\]
Perron 不动点满足
\[
\mathcal M\binom{\varphi}{1}=\varphi^2\binom{\varphi}{1},
\qquad \boxed{\frac{N_T}{N_G}\longrightarrow\varphi}.
\]

关键是对拍面积，而不只是对拍计数。两条面积守恒恒等式为
\[
\varphi^2 b=2b+a,
\qquad
\varphi^2 a=b+a.
\]
代入 \(b=\varphi a\)，两边分别化为
\[
\varphi^3=2\varphi+1,
\qquad
\varphi^2=\varphi+1,
\]
均严格成立。脚本残差均为精确 \(0\)。

这一步排除了“面积比 \(\varphi\) 与 Fibonacci 替换只是碰巧同时出现”的担心：在同一 Robinson 归一化下，膨胀、计数增长和面积守恒是相容的。

## 4. 纯数因子：只能先给条件性候选

若把 \(\mathcal P\) 明确定义为：Robinson 不动点处，**平均每张三角面的纯数面积**，并令较小 gnomon 的实际面积为外部锚 \(n=a\)，则
\[
A_G=n,\qquad A_T=\varphi n.
\]
在 \(N_T:N_G=\varphi:1\) 时，
\[
\mathcal P_D
=\frac{N_TA_T+N_GA_G}{(N_T+N_G)n}
=\frac{\varphi\cdot\varphi+1}{\varphi+1}
=\frac{\varphi^2+1}{\varphi+1}.
\]
化简得
\[
\boxed{\mathcal P_D=\frac{5-\sqrt5}{2}
=\frac{\sqrt5}{\varphi}
=1.3819660112501051\ldots }.
\]

初始十二面体种子不是计数不动点，因为 \(N_T:N_G=12:24=1:2\)。其种子平均值为
\[
\mathcal P_{\rm seed}=\frac{2+\varphi}{3}=1.2060113295832984,
\]
不能与渐近不动点的 \(\mathcal P_D\) 混用。

早先出现过的 \(2/\varphi\) 来自另一套“计数比与面积标签”的配对假设；在本文 Robinson Perron 向量 \(N_T/N_G=\varphi\) 下不再适用。三种数 \(\mathcal P_{\rm seed}\)、\(2/\varphi\)、\(\mathcal P_D\) 不得选择性拼接。

此外，\(\mathcal P_D\) 只是**面积测度候选**。若 \(\mathcal P\) 被定义为完整 Regge 测度中的因子，还必须同时处理二面角分布，不能只取面积平均。

## 5. 尚未通过的三道关卡

### 5.1 数域与尺度

面积比 \(b/a=\varphi\) 属于 \(\mathbb Q(\sqrt5)\)，但绝对面积 \(a,b\) 含三角函数和嵌套根式，并不都属于该数域。因此干净结论是：**形状比属于 \(\mathbb Q(\sqrt5)\)，绝对尺度仍由 \(n\) 锚定。** 这与 \(G+n\) 分层一致。

### 5.2 不能直接接触标准 SU(2) 面积谱

固定 Barbero–Immirzi 参数时，标准主面积谱形如
\[
A_j\propto\sqrt{j(j+1)}.
\]
两个此类本征值之比是有理数的平方根，而 \(\varphi\) 不是有理数的平方根：若 \(\varphi^2\) 为有理数，则
\[
\varphi^2=\frac{3+\sqrt5}{2}
\]
就会是有理数，矛盾。

所以 \(n,\varphi n\) 目前只能称为**经典三角剖分面积权重**，不能直接宣称为同一固定参数下的两个 SU(2) 面积本征值。若将来通过复合面、有效顶点或不同表示结构实现，必须另给等变映射证明。

### 5.3 尚未通过驻值作用量与维数接口

十二面体三角化边界拓扑为 \(S^2\)，现有单 4-simplex 相干顶点作用量属于 4-simplex/自旋泡沫结构，不能把十二面体表面直接当成一个 4-simplex 顶点。

因此本关卡没有计算也没有宣称：十二面体是既有作用量驻点、存在 Hessian 零模或已发生稳定性分岔。下一步必须建立 Robinson 细分与结/F-move 的严格对应，再决定使用 3D 边界作用量、复合胞腔振幅，还是更高维三角化接口。

## 6. 判定与下一步

**通过：** 3D 凸几何无参数生成二面积；面积比精确为 \(\varphi\)；与 Fibonacci 二阶自复制及面积守恒相容；Perron 测度给出明确的条件性纯数 \(\mathcal P_D\)。

**未通过：** SU(2) 量子面积谱接入、既有驻值作用量筛选、Hessian 涨落验收、完整 \(G+n\) 物理测度定义。

最紧的下一步不是继续凑 \(\mathcal P\) 的形式，而是验证
\[
\text{Robinson 细分}\;\longleftrightarrow\;\text{Fibonacci 结/F-move}
\]
是否不仅在计数矩阵上相同，而且在**面积测度与边界匹配**上也等变。若这一关通过，\(\mathcal P_D\) 才从几何候选升级为我们的理论内部结果；若失败，它仍是一个严格但外置的 Robinson 几何数。

## 7. 可复现产物与外部依据

- 脚本：`M7a-2_dodeca_robinson_gate.py`
- 数值输出：`output/M7a-2_dodeca_robinson_gate.txt`
- 数据：`output/M7a-2_dodeca_robinson_gate.npz`

外部几何依据：

1. David Eberly, *Platonic Solids*：正十二面体顶点、面连接、二面角与标准面积。
   https://www.geometrictools.com/Documentation/PlatonicSolids.pdf
2. *Penrose tiling*, Robinson triangle decompositions：\(A_S=(1,1,\varphi)\)、\(A_L=(\varphi,\varphi,1)\)、\(\varphi\)-膨胀矩阵与 Fibonacci 幂。
   https://a.osmarks.net/content/wikipedia_en_all_maxi_2020-08/A/Penrose_tiling
3. J. Bettencourt, *Penrose Aperiodic Tiling of the Plane and Graphical Geodesics*：Robinson 细分图、\(\varphi\) 膨胀及计数矩阵。
   https://www.cs.toronto.edu/~jessebett/projects/penrose-tiling/Thesis/Bettencourt_Penrose_Tiling_Thesis_2015.pdf
4. Tilings Encyclopedia, *Robinson Triangle*：Robinson 替换、手性和膨胀因子。
   https://tilings.math.uni-bielefeld.de/substitution/robinson-triangle/

# M7a-6：120-cell Robinson 全局匹配关卡

## 结论

**当前固定的 `2G+T` 五边形扇形种子未通过，全局 CSP 的定义域为空。**

对5个扇形根点和3个三角形的8种手性组合，共40个状态，使用标准 P2 的四种有向原型 `A,B,U,V` 检查后：

| Robinson 代数 | 单五边形内部合法状态 | 失败分类 |
|---|---:|---|
| 0 | 0/40 | 40个均为同一边箭头不一致 |
| 1 | 0/40 | 20个同边箭头不一致；20个部分重叠/分段不一致 |
| 2 | 0/40 | 40个均为同一边箭头不一致 |

因此，不存在可赋给720个五边形的合法状态，1200条原棱上的三方匹配无从开始。这里的 `UNSAT` 是**局部种子为空导致的全局空域**，不是一个经过大规模全局搜索才发现的矛盾。

本结果只否决：

> 固定从一个顶点作 `2G+T` 扇形剖分，并对三个三角形各取一种 P2 手性的方案。

它不否决其他 Robinson/Penrose 种子，也不证明120-cell不能携带任何非周期装饰。Perron 面积测度和 \(\mathcal P_D\) 仍只能是 M7a-2 的条件性候选，不能借本关卡升级。

## 1. 为什么重算

初版40态 CSP 只比较几何分段，而且所用三角形递推不符合标准 P2 的有向边细分。其 `SAT` 只能表示同面积候选剖分可以拼接，不能证明 Robinson 匹配。

本次完全改用标准 P2 原型：

- 锐角半三角形为 `A,B`；
- 钝角半三角形为 `U,V`；
- 四类边为黑单箭头、绿双箭头、栗三箭头、橄榄四箭头；
- 边匹配同时要求：相同几何分段、相同边类型、相同全局箭头方向；
- 共线且有正长度重叠的两条边必须完全重合。若一侧不切、另一侧切成两段，直接判非法，不能把各段误当边界。

标准来源：<https://arxiv.org/html/2512.16595v2>，Figures 1、20、21。

## 2. 原型递推的独立验收

没有手写子三角形的左右手标签。脚本从论文图中的原型和 deflation 坐标出发，用复数直接相似变换拟合旋转、缩放和平移，推出每个子三角形的 `A/B/U/V` 类型及规范顶点次序。

SVG 坐标存在约 \(10^{-5}\) 的舍入。拟合后，将内部点的重心坐标恢复为图中所示的精确黄金分割值
\[
0,\quad1,\quad\varphi^{-1},\quad\varphi^{-2},\qquad
\varphi^{-1}+\varphi^{-2}=1.
\]

四种原型分别通过两层验收：

1. 每个母三角形内部，所有子三角形共享边的颜色和箭头完全一致；
2. 每条母边的子边序列符合 Figure 21：
   \[
   1\to\bar1+4,\qquad
   2\to1,\qquad
   3\to1+2,\qquad
   4\to\bar3,
   \]
   其中上横线表示相对母边反向。

这两项全部通过，才允许进入五边形和120-cell检查。

## 3. 五边形种子与局部否决

根点固定为局部五边形顶点0，另外4个根点由旋转得到。三个无 Steiner 点三角形为
\[
G_1=(0,1,2),\qquad T=(2,0,3),\qquad G_2=(0,4,3).
\]
其中
\[
G:(1,1,\varphi),\qquad T:(\varphi,\varphi,1).
\]
每个 `G` 取 `U/V`，每个 `T` 取 `A/B`，所以每个根点有 \(2^3=8\) 种手性，总计40态。

内部检查覆盖两条扇形对角线以及 Robinson 细分后产生的所有内部共享边。三代结果均为零合法状态，说明当前种子不是可通过继续细分修复的合法 P2 patch。第一代出现的20个“部分重叠/分段不一致”尤其说明：仅比较颜色而不比较细分共形性，也会产生假阳性。

## 4. 120-cell全局含义

120-cell共有：

- 720个五边形；
- 1200条原棱；
- 每条原棱相遇3个五边形，对应3个两两约束；
- 全局共3600个棱约束。

脚本仍保留这套全局 CSP 和单胞腔诊断入口，但由于40个局部状态全部已被否决，弧一致性在每个变量处直接得到空域：

```text
Arc consistency: False Counter({0: 720})
status=UNSAT
nodes=0
```

所以本关卡没有合法的根点/手性解，也没有可保存的全局状态数组。

## 5. 对后续路线的约束

当前不能继续宣称：

- 已通过 Robinson 全局匹配；
- 已由120-cell得到 Perron 物理测度；
- 已把 \(\mathcal P_D\) 接入闭合四维 Regge 作用量；
- 已产生新的驻值或 Hessian 结果。

下一关若继续这条线，必须先更换局部种子，并从完整 adjacency 图构造一个**单 patch 内就合法**的 P2 五重对称邻域；之后才值得重新做720面胶合。直接增加细分代数、放宽箭头、忽略部分重叠，都不是合法修复。

## 6. 复现

```powershell
$env:ROBINSON_DEPTH='0'
& 'C:\Program Files\Python310\python.exe' 'H:\lean\work\bh_entropy_benchmark\c_ext\M7a-6_robinson_p2_arrow_csp.py'

$env:ROBINSON_DEPTH='1'
& 'C:\Program Files\Python310\python.exe' 'H:\lean\work\bh_entropy_benchmark\c_ext\M7a-6_robinson_p2_arrow_csp.py'

$env:ROBINSON_DEPTH='2'
& 'C:\Program Files\Python310\python.exe' 'H:\lean\work\bh_entropy_benchmark\c_ext\M7a-6_robinson_p2_arrow_csp.py'
```

对应输出：

- `output/M7a-6_p2_arrow_csp_depth0.txt`
- `output/M7a-6_p2_arrow_csp_depth1.txt`
- `output/M7a-6_p2_arrow_csp_depth2.txt`

初版 `M7a-6_robinson_120cell_csp.py` 及其几何 SAT 输出保留作反例，不作为本结论的证据。

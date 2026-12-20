# 螺旋槽流体动压模型（二维 Reynolds + JFO 空化）

本目录是**通用的流体润滑数值模型**，用有限体积法在周期单元上求解二维雷诺方程，并实现三种空化处理。它只涉及公开的流体力学方程与数值方法，**不含任何具体产品结构、尺寸工艺或工业控制代码，不涉及专利冻结内容**，可公开发布。

## 控制方程

稳态、不可压、等黏度，壁面沿 \(+x\) 以速度 \(U\) 运动：

\[
\nabla\cdot(h^3\nabla p)=6\mu U\,\partial h/\partial x
\]

螺旋角 \(\alpha\) 进入间隙函数 \(h(x,y)\)；JFO 引入膜分数 \(\theta\) 与 switch \(g\) 保证空化区质量守恒。

## 文件

| 文件 | 作用 |
|---|---|
| `reynolds_2d.py` | 二维全膜求解器（周期边界，稀疏直接解）|
| `reynolds_cav_2d.py` | Swift-Stieber（Reynolds）空化，单调主动集 |
| `jfo_2d.py` | JFO/Elrod-Adams 质量守恒空化，膜分数显式迎风 |
| `verify_2d.py` | 四项对拍验证 |
| `field_visualize.py` | 间隙/压力/膜分数场可视化 |
| `param_sweep_2d.py` | 螺旋角/槽深/槽宽/速度参数扫描 |

## 运行

依赖见仓库根 `requirements.txt`（numpy、scipy、matplotlib）。

```
python verify_2d.py          # 对拍验证，应全部 PASS
python reynolds_2d.py        # 基准工况
python reynolds_cav_2d.py
python jfo_2d.py
python field_visualize.py    # 输出 png 到本目录（被 .gitignore 忽略）
python param_sweep_2d.py
```

## 验证与结论

- 对拍：\(\alpha=90^\circ\) 精确退化一维（相对误差 \(\sim10^{-12}\)）、\(\alpha=0\) 无承载、平间隙零压、网格收敛（120→240 仅 0.11%）。
- 标度律：\(W\propto U\)、\(W\propto h_0^{-2}\)、\(f\sim h/L\) 不随速度变。
- 最优参数：螺旋角 \(\sim15^\circ\)、槽深比 \(h_d/h_0\sim1\)、槽宽比 0.3–0.5。
- 达标预测：\(h_0=5\,\mu\)m 时 \(f=0.054\le0.06\)，承载约为 10 μm 时的 4 倍。

## 局限

等黏度、刚性壁、等温、层流；未含黏温、壁面变形、湍流与真实对数螺旋。**本模型预测与公开文献对标（最优角度 15–20°、膜分数 \(\theta_{\min}\sim0.6\) 等）不等同于本项目实测**；工程结论仍需小批试验确认。完整推导见项目 P2 报告。

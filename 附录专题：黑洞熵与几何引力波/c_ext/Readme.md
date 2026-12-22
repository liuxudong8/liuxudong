# C 扩展：微秒级 15j 与并行相干顶点（M6d-3）

纯 Python 表驱动路线受限于 `(2j+1)^5` 组合爆炸与 Python 标量循环，无法在
个人工作站推到面自旋 `j ≈ 25`。本目录用 cffi + MSVC 把 sl2cfoam 的权威
15j 逻辑编译成自包含 C 扩展，单个 15j 降到微秒级，并提供 24 核并行驱动。

## 精度（全部机器精度，无调参）

| 对拍项 | 最大偏差 |
|---|---|
| C 不可约 vs 独立 ground truth（1906 式 A4） | 3.47e-18 |
| C 可约 vs Python 复刻 sl2cfoam | 0 |
| 快速可约（直接 wig9jj）vs 原可约 | 4.34e-19 |
| A4 = F × (-1)^(Σl+Σk) | 8.67e-19 |
| 整顶点 coherent_vertex_c vs dense（j=1..4） | < 1e-18 |

## 速度（face=10，单 15j）

- 可约 9.4 μs，快速可约 6.0 μs，不可约 13.1 μs。
- 整顶点（含全部 combo 求和）：j=4 约 0.1 s，j=12 约 145 s。

## 编译

依赖：Python 3.10、cffi、MSVC C++（VS2022，含 Windows SDK）。

1. 取 pywigxjpf 源码（PyPI 只发 sdist，无预编译 wheel）：
   `pip download pywigxjpf --no-binary :all:`，解压 tar.gz 到 `c_ext/_vendor/`，
   或设置环境变量 `PYWIGXJPF_DIR` 指向解压目录。
2. MSVC 不支持 GCC `#warning`：把 `cfg/wigxjpf_config.h` 中该指令在
   `_MSC_VER` 下改为 `#pragma message`（逻辑不变）。
3. 编译：`python build_c_ext.py`，生成 `j15core_ext.cp310-win_amd64.pyd`。

## 并行运行

`python parallel_lambda_run.py 9 25`

每个 worker 进程独立算一个整数面自旋，结果断点写入专题 `output/dense_lambda_run.npz`。
24 核工作站 17 个 j 点并行，墙钟受最慢 j=25 限制。

## 文件说明

- `j15core.c`：自包含 C 核心（可约/不可约/快速可约/整顶点），只依赖 wigxjpf。
- `wigner_d_num.py`：纯数值 Wigner 小 d（闭式阶乘 + 缓存），替代 sympy。
- `coherent_intertwiner_num.py`：全数值相干系数（数值 d + wig3jj 数值 CG）。
- `build_c_ext.py`：cffi 编译脚本。
- `test_c_ext.py`：C 两分支对拍与测速。

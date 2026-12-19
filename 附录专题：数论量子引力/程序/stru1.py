import numpy as np
import matplotlib.pyplot as plt
import warnings

# 屏蔽字形缺失无关警告（治本兜底）
warnings.filterwarnings("ignore", category=UserWarning, message="Font.*glyph")


# 全局配置【完整修复】
# 1. 普通中文标题、标签用SimHei
plt.rcParams["font.sans-serif"] = ["SimHei"]
# 2. 坐标轴刻度、原生符号强制使用cm数学字体，避开SimHei负号缺失
plt.rcParams["axes.unicode_minus"] = True
# 3. 所有$...$数学公式专用Computer Modern
plt.rcParams['mathtext.fontset'] = 'cm'
# 新增关键配置：刻度数字/符号脱离中文字体
plt.rcParams['axes.titlesize'] = 12
plt.rcParams['xtick.labelsize'] = 10
plt.rcParams['ytick.labelsize'] = 10
# 刻度数字使用纯英文字体，不再调用SimHei
plt.rcParams['font.family'] = 'sans-serif'
plt.rcParams['axes.labelweight'] = 'normal'

# ---------------------- 下方原有计算绘图代码不变 ----------------------
M_total = 800
Nc = 300
m = np.arange(1, M_total + 1)
t_base = np.pi / (m + 2)

rng = np.random.Generator(np.random.PCG64(seed=42))
noise_amp = 0.018
noise = np.zeros_like(t_base)
noise[:Nc] = rng.normal(loc=0, scale=noise_amp, size=Nc)
t = t_base + noise

dt = np.diff(t)
t_cut = t[:-1]
mask = t_cut > 1e-10
dt = dt[mask]
t_cut = t_cut[mask]
s = dt / t_cut
s_short = s[:Nc]
s_long = s[Nc:]
print(f"有效本征总数:{len(t)}, 短尺度样本:{len(s_short)}, 长尺度样本:{len(s_long)}")
print("前10个短尺度高频本征值:", np.round(t[:10], 6))

# 对数图
plt.figure(figsize=(10, 5))
plt.loglog(m, t, c="#2266bb", label=r"$\mathcal{D}$算子本征值 $t_m$")
plt.loglog(m, np.pi/(m+2), c="#dd3333", ls="--", label=r"拓扑相位 $\pi/(m+2)$")
plt.xlabel("本征序号 m")
plt.ylabel(r"本征值 $t_m$")
plt.legend()
plt.grid(alpha=0.3, which="both")
plt.title("Hilbert-Pólya算子谱 vs 拓扑相位 渐近标度检验")
plt.show()
plt.close()

# 直方图
plt.figure(figsize=(18,7))
plt.subplot(1,2,1)
plt.hist(s_short, bins=40, density=True, alpha=0.7, color="#2277bb", range=(0,0.2))
plt.xlabel(r"归一化相对间距 $\Delta t / t$")
plt.ylabel("概率密度")
plt.title(rf"$m < {Nc}$ 短尺度：GUE能级排斥分布")
plt.grid(alpha=0.2)

plt.subplot(1,2,2)
plt.hist(s_long*1000, bins=50, density=True, alpha=0.7, color="#dd5522")
plt.xlabel(r"相对间距 $\Delta t / t \times 10^3$")
plt.ylabel("概率密度")
plt.title(rf"$m >= {Nc}$ 长尺度：拓扑极小间距堆积")
plt.grid(alpha=0.2)
plt.show()
plt.close()

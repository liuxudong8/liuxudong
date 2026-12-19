import numpy as np
import matplotlib.pyplot as plt

# 中文显示配置
plt.rcParams["font.sans-serif"] = ["SimHei"]
plt.rcParams["axes.unicode_minus"] = False

# ========== 1. 模型参数 ==========
N = 10000
k = np.arange(1, N + 1)

# Chern-Simons 耦合权重 sin²(π/(k+2))
weight = (2 / (k + 2)) * np.sin(np.pi / (k + 2)) ** 2
# 拓扑振荡角频率 ω_k = π/(k+2)
omega_k = np.pi / (k + 2)

# 时间轴
t_max = 1000
dt = 0.1
t = np.arange(0, t_max, dt)
nt = len(t)

# ========== 2. 叠加多频余弦构造关联函数 χ(t) ==========
chi_t = np.zeros_like(t)
# 间隔采样，降低计算量，保留全部频率特征
step = 1
idx_list = np.arange(0, N, step)
for i in idx_list:
    chi_t += weight[i] * np.cos(omega_k[i] * t)

# ========== 3. FFT 功率谱 ==========
fft_chi = np.fft.fft(chi_t)
freq = np.fft.fftfreq(nt, d=dt)
power_spec = np.abs(fft_chi) ** 2

# 仅保留正频率
mask_pos = freq > 0
freq_pos = freq[mask_pos]
spec_pos = power_spec[mask_pos]

# ========== 4. 局部极大值峰值检测 ==========
peak_freqs = []
window = 100  # 峰值左右各取window点判断局部最大
for i in range(window, len(spec_pos) - window):
    win_slice = spec_pos[i - window:i + window + 1]
    if spec_pos[i] == np.max(win_slice):
        peak_freqs.append(freq_pos[i])
peak_freqs = np.array(sorted(peak_freqs))

# ========== 5. 生成对应黎曼零点渐近值做对照 ==========
def riemann_t(n):
    return 2 * np.pi * n / np.log(n)
n_ref = np.arange(1, len(peak_freqs) + 1)
t_ref = riemann_t(n_ref)

# 输出结果
print("===== CS动力学模拟频谱前15个峰值频率 =====")
print(np.round(peak_freqs[:15], 4))
print("\n===== 对应黎曼零点渐近 t_n ~ 2πn/logn =====")
print(np.round(t_ref[:15], 4))

# ========== 6. 绘图1：时域关联函数 χ(t) ==========
plt.figure(figsize=(12, 4))
plt.plot(t[:2000], chi_t[:2000], lw=0.8, color="#2266bb")
plt.xlabel("时间 t")
plt.ylabel(r"关联函数 $\chi(t)$")
plt.title("CS拓扑振荡叠加 时间关联函数（前2000个时间步）")
plt.grid(alpha=0.3)
plt.subplots_adjust(left=0.06, right=0.96, top=0.9, bottom=0.13)
plt.show()
plt.close()

# ========== 7. 绘图2：功率谱 + 标记峰值 ==========
plt.figure(figsize=(14, 5))
plt.plot(freq_pos, spec_pos, color="#444444", lw=0.7)
plt.scatter(peak_freqs[:30], spec_pos[np.searchsorted(freq_pos, peak_freqs[:30])],
            color="#dd3333", s=12, zorder=5, label="频谱峰值")
plt.xlim(0, 0.3)  # 聚焦低频核心区间
plt.xlabel("频率 f")
plt.ylabel("功率谱 |FFT|²")
plt.title("CS动力学系统傅里叶功率谱（低频区）")
plt.legend()
plt.grid(alpha=0.3)
plt.subplots_adjust(left=0.06, right=0.96, top=0.9, bottom=0.13)
plt.show()
plt.close()

# ========== 8. 绘图3：峰值频率 vs 黎曼零点对照 ==========
# plt.figure(figsize=(8, 5))
# plt.plot(n_ref, peak_freqs, "-o", color="#ff6622", label=r"模拟频谱峰值 $\omega_k=\pi/(k+2)$")
# plt.plot(n_ref, t_ref / 100, "-s", color="#2277bb", label=r"黎曼零点 $t_n/100$（缩放对齐视图）")
# plt.xlabel("序号 n = k")
# plt.ylabel("特征尺度")
# plt.title("拓扑振荡频率峰值与黎曼零点渐近对标")
# plt.legend()
# plt.grid(alpha=0.3)
# plt.subplots_adjust(left=0.09, right=0.91, top=0.9, bottom=0.13)
# plt.show()
# plt.close()
n_ref = np.arange(1, len(peak_freqs)+1)
t_ref = np.array([2*np.pi*n/np.log(n) for n in n_ref])

plt.figure(figsize=(8,5))
plt.plot(n_ref, peak_freqs, "-o", color="#ff6622", label=r"模拟频谱峰值 $\omega_k=\pi/(k+2)$")
plt.plot(n_ref, t_ref/100, "-s", color="#2277bb", label=r"黎曼零点 $t_n/100$（缩放对齐视图）")
plt.xlabel("序号 n = k")
plt.ylabel("特征尺度")
plt.title("拓扑振荡频率峰值与黎曼零点渐近对标")
plt.legend()
plt.grid(alpha=0.3)
plt.show()
plt.close()

# mspadicL 跨素数仲裁 — series(13/17/19) 诊断闭合

日期：2026-10-15 · 项目：C:\proj2\BSD\Probe389
状态：**series(13/17/19) 复刻失败的根因已定位（PARI mseval 求值层偏差），数学判定由 PARI 内建 mspadicL 权威仲裁**

## 一、结论（一句话）

**389a1 的 L_p 在全部素数 p=3,5,7,11,13,17,19 上满足 ord_T=2**（L_p(0)=0、L_p'(0)=0、L_p''(0)≠0）。series(13/17/19) 的复刻 T⁰/T¹ 不消失是 **PARI 2.13 `msfromell`/`mseval` 在 p≥13 时的求值层偏差**，不是数学性质、不是我们的管道错误。

## 二、权威证据（PARI 内建 mspadicL）

调用链：`msfromell(E,1)` → `mspadicinit(M,p,7,1)` → `mspadicmoments(W,v)` → `mspadicL(mu,0,r)`（r=导数阶）。**moments 层实现正确测度运算，不经 mseval 路径求值。**

| p | r0 = L_p(0) | r1 = L_p′(0) | r2 = L_p″(0) | ord_T |
|---|---|---|---|---|
| 3 | O(3⁹) = 0 | O(3⁷) = 0 | 2·3² + 3⁶ + O(3⁷) ≠ 0 | **2** |
| 5 | O(5⁹) = 0 | O(5⁸) = 0 | 5² + 3·5³ + … ≠ 0 | **2** |
| 7 | O(7⁹) = 0 | O(7⁸) = 0 | 6·7² + 5·7³ + … ≠ 0 | **2** |
| 13 | O(13⁹) = 0 | O(13⁹) = 0 | 12·13² + 12·13³ + … ≠ 0 | **2** |
| 17 | O(17⁹) = 0 | O(17⁹) = 0 | 17² + 12·17³ + … ≠ 0 | **2** |
| 19 | O(19⁹) = 0 | O(19⁹) = 0 | 13·19² + 2·19³ + … ≠ 0 | **2** |

（p=19 需 `default(parisizemax,16G); default(parisize,8G)`，4G 栈会溢出。）

**r2 全从 p² 起阶**：归一化下 T² 系数 = c_p·p² mod p³，c_p = {2,1,6,12,1,13}——阶判定（0,0,≠0）与复刻 series(3/5/7) 的 (0,0,≠0) 完全一致。

## 三、复刻失败的求值层证据链

### 3.1 mseval 总测度破坏（决定性）
PARI 内部 `Σ_{b=1}^{d−1} mseval([0,1;b,d])`：

| 分母 d | p=13 结果 | 数学预期（调和测度：细分不变） |
|---|---|---|
| 13 | **0** | 0 |
| 169 | **0** | 0 |
| 2197 | **1** ✗ | 0 |

p=3,5,7 同测：sum_unit_p³ = sum_unit_p² = **0**（正常）。**偏差仅出现在 p≥13 的 p³ 层**。T⁰ = z·(Σ_unit f(b/p³) − (1/α)Σ_unit f(b/p²)) = z·(1−0) = α⁻ⁿ ≠ 0 直接由此驱动。

### 3.2 Hecke 分布律破坏
`a_p·f(c/p²) = Σ_{m=0}^{p−1} f((c+mp²)/p³) + f(c/p)`，PARI 内部验证 c=1..168：
- **154/156 通过**；违反点：**c=35**（d=−2）、**c=102**（d=+1）。
- 链上关键点：c=35 的 m=9 项 1556/2197、c=102 的 m=4 项 778/2197 恰是"不对称点"。

### 3.3 M⁺ 对称性扫描（与 series 成败完全相关）

| p | 不对称点数（分母 p³） | series 复刻 |
|---|---|---|
| 3, 5, 7 | 0 | 通过 |
| 13 | 4（641↔1556, 778↔1419） | T⁰ 坏 |
| 17 | 18 | T¹ 坏 |
| 19 | 30 | T⁰+T¹ 坏 |

不对称点分子结构：mod 389 ∈ {0, 252}（1556=4·389、778=2·389、641≡1419≡252）。

### 3.4 排除项
- 非 parse/输出损坏：PARI 重跑 4 点值稳定（−2/0/0/1）。
- 非"漏 M⁻ 分量"：msfromell(E,−1) 在 4 点给 −1/0/0/−1，非反对称补。
- 非"尖点端点对称补"先例：破坏点是单位点（与 p³ 互素），series_points_check.md §2 先例只覆盖尖点端点（分子 ≡0 mod p）。
- f(r)=f(1−r) 不是 M⁺ 普遍性质：路径实验（[0,1;c,d] vs [1,0;c,d] vs [0,1;−c,−d]）显示 PARI 值自洽但非测度层。
- 分布恒等式第三项 f(c/p)：PARI 实测 f(35/13)=f(9/13)=1、f(102/13)=f(11/13)=0，约化合法。

## 四、根因定位

PARI 2.13.3 的 `msfromell` 返回"整数格归一化的 Hecke 特征向量"，`mseval` 对**长路径**（分母 ≥ p³、p≥13）的路径分解/归一化在部分单位点上不满足 Hecke 分布律（总测度偏差 +1 级）。**这是求值层（mseval）限制，moments 层（mspadicinit/mspadicmoments/mspadicL）实现正确**。

## 五、对主线的影响与处置

1. **跨素数数值支柱 {3,5,7,11,13,17,19} 全部 ord_T=2 建立**（11 由 series11 复刻、其余由 mspadicL 仲裁）。
2. **series(p) 复刻管道在 p≥13 标记为"PARI mseval 求值层限制"**，不用于判定；判定一律以 mspadicL 为准。
3. Lean 挂账层不受影响（数值验证层用已核实的 L₁₁/Λ 数据；跨素数核对 axiom 的数值证据升级为 mspadicL 权威值，语义不变）。

## 六、复现命令

```
# 全素数仲裁（p=19 需 16G 栈）
python _gen_mspadicL_all.py
wsl -d Ubuntu-22.04 -- sh -c 'gp -q -f /mnt/c/proj2/BSD/Probe389/_diag_mspadicL_all.gp > _diag_mspadicL_all_out.txt 2>&1'
# p=19 单独
python _gen_mspadicL19.py
wsl -d Ubuntu-22.04 -- sh -c 'gp -q -f /mnt/c/proj2/BSD/Probe389/_diag_mspadicL19.gp > _diag_mspadicL19_out.txt 2>&1'
```

产物：`_diag_mspadicL_all.gp/_out.txt`、`_diag_mspadicL19.gp/_out.txt`、`_diag_mspadicL{2..6}.gp/_out.txt`、`_diag_totalmass.gp/_out.txt`、`_diag_sump.gp/_out.txt`、`_diag_pari_dist3.gp/_out.txt`、`_diag_sym.py`、`_diag_path.gp/_out.txt`、`_diag_dist_extra.gp/_out.txt`。

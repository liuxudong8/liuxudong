# series(5) 复刻：389a1/p=5 跨素数数值推广（ord_T = 2）

> 日期：2026-10-15 | 管道：PARI 真模符号（msfromell + mseval）→ Python series_lp 复刻
> 目标：验证 389a1 的 L₅(T) 在 T 处 ord_T = 2，与 series(3)/series(11) 同构，跨素数数值支柱扩展至 {3, 5, 11}

## 1. 参数表

| 参数 | 值 | 说明 |
|---|---|---|
| 曲线 | [0,1,1,−2,0] | 389a1 最小模型（§9.6 纠错后） |
| p / n / prec | 5 / 3 / 5 | Sage series 默认 n=3, prec=5 |
| padic_prec | 7 | max(e_bounds(2,5,5))+5 = 2+5；模 5⁷=78125 |
| a₅ | −3 | Hecke 特征值（T₅） |
| α₅ | 2 mod 5（Hensel 提升） | x²+3x+5=0 的单位根（f'(2)=7≢0 mod 5） |
| γ | 6 = 1+p | 主循环单位（6²⁵ ≡ 1 mod 125） |
| w | 25 = p^{n−1} | 分母 p·w=125 与 w=25 |
| 点集 | j=0..24, a=1..4 | b = teich[a]·γ^j；100 r125 点（全 distinct）+ 100 r25 点（20 distinct） |
| real_components | 2 | Δ=389>0 |
| M(0) | 0 | PARI 实测（rank 2 自洽） |

## 2. series(5) 复刻结果

```
L_5(T) = 0 + 0T + (4 + 4·5)T² + (2 + 4·5)T³ + 3T⁴   (mod 5^k)
T^0: c = 0 mod 5^5   (v_5 ≥ 5)
T^1: c = 0 mod 5^2   (v_5 ≥ 2)
T^2: c = 24 mod 25  (mod 5 = 4 ≠ 0)
T^3: c = 22 mod 25
T^4: c = 3 mod 25
```

**ord_T 判定**：T⁰≡0 mod 5⁵ ∧ T¹≡0 mod 5² ∧ T²≢0 mod 5 ⟹ **ord_T = 2**

**注**：389a1 的 series(5) 无可用 Sage docstring 靶（本地无 Sage/eclib），判定独立于 docstring
（结构判据：T⁰,T¹ 消失 + T² 非零）。e_bounds(2,5,5) = [2,2,2,2] ⟹ T³/T⁴ 精度 5²（
binom(25,j) 的 v₅：j=1..4 全为 2；对比 p=3 时 binom(9,3) v₃=1 故 series(3) 的 T³ 精度 3¹）。

## 3. 数据一致性

- 100 个 r125 点（c = b mod 125，均与 125 互素 ⟹ 非尖点端点，无需对称补）
- 100 个 r25 点：20 个 distinct（与 25 互素的剩余类），各重复 5 次（j≡0 mod 5 同点），重复点值全一致
- M(0)=0（与 series(3)/series(11) 一致）

## 4. 跨素数核对（λ 不变量 = rank）

| 素数 | 对象 | 值 | 来源 |
|---|---|---|---|
| 3 | λ₃(E) = ord_T L₃ | **2** | series(3) 复刻（series3_389_check.md） |
| 5 | λ₅(E) = ord_T L₅ | **2** | 本次本地复刻 |
| 11 | λ₁₁(E) = ord_T L₁₁ | 2 | series(11) 复刻（series11_389_check.md） |
| — | rank(E/ℚ) | 2 | rank_389a1 |
| 11 | λ(E^χ)（twist） | 0 | cross_prime_lambda_check.md |
| 11 | λ(E/K) = λ(E)+λ(E^χ) | 2 | 特征分解 |

**结论**：跨素数 {3, 5, 11} 上 λ_p(E) = rank = 2 一致。389a1 的 ordinary 素中已复刻 3 个
（3, 5, 11）；待推广：7, 13, 17, 19（a_p 已知，同管道）。

## 5. 四方交叉互证

1. series(3) docstring（Sage）：T²≡2+2·3 mod 9 ⟹ mod 3 ≠ 0
2. series(11) 复刻（本地）：ord_T = 2 @ p=11
3. series(5) 复刻（本地）：ord_T = 2 @ p=5（本次）
4. M(0) = 0（PARI 实测 ×3 素数）：rank 2 ⟹ 常数项消失自洽

## 6. 复现命令

```
python gen_ms389a1_gp5.py      # 生成 ms389a1_series5.gp（209 行）
wsl gp -q -f ms389a1_series5.gp  # PARI 求值 200+1 点（直写 /mnt/c，防 WSL /tmp 丢失）
python read_pari_series5.py    # 复刻 series(5) + ord_T 判定
```

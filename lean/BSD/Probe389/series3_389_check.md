# series(3) 复刻：389a1/p=3 跨素数数值推广（ord_T = 2）

> 日期：2026-10-15 | 管道：PARI 真模符号（msfromell + mseval）→ Python series_lp 复刻
> 目标：验证 389a1 的 L₃(T) 在 T 处 ord_T = 2，与 series(11) 复刻同构，形成跨素数数值支柱

## 1. 参数表

| 参数 | 值 | 说明 |
|---|---|---|
| 曲线 | [0,1,1,−2,0] | 389a1 最小模型（§9.6 纠错后） |
| p / n / prec | 3 / 3 / 5 | Sage series 默认 n=3, prec=5 |
| padic_prec | 7 | max(e_bounds(2,5,3))+5 = 2+5；模 3⁷=2187 |
| a₃ | −2 | Hecke 特征值（T₃） |
| α₃ | 1 mod 3（Hensel 提升） | x²+2x+3=0 的单位根 |
| γ | 4 = 1+p | 主循环单位 |
| w | 9 = p^{n−1} | 分母 p·w=27 与 w=9 |
| 点集 | j=0..8, a=1..2 | b = teich[a]·γ^j；18 r27 点 + 18 r9 点（6 distinct） |
| real_components | 2 | Δ=389>0 |
| M(0) | 0 | PARI 实测（rank 2 自洽，无常数校正） |

## 2. series(3) 复刻结果

```
L_3(T) = 0 + 0T + (2 + 2·3)T² + 2T³ + 1T⁴   (mod 3^k)
T^0: c = 0 mod 3^5   (v_3 ≥ 5)
T^1: c = 0 mod 3^2   (v_3 ≥ 2)
T^2: c = 8 mod 9     (mod 3 = 2 ≠ 0)
T^3: c = 2 mod 3
T^4: c = 1 mod 3
```

**ord_T 判定**：T⁰≡0 mod 3⁵ ∧ T¹≡0 mod 3² ∧ T²≢0 mod 3 ⟹ **ord_T = 2**

## 3. Sage docstring 靶对照（精确命中）

Sage `series(3)` docstring：`O(3^5) + O(3^2)T + (2+2*3+O(3^2))T^2 + O(3)T^3 + O(3)T^4`

| 系数 | 本地复刻 | docstring 靶 | 判定 |
|---|---|---|---|
| T⁰ | 0 mod 3⁵ | O(3⁵) | ✓ |
| T¹ | 0 mod 3² | O(3²)T | ✓ |
| T² | 8 = 2+2·3 mod 9 | (2+2·3+O(3²))T² | ✓ **精确** |
| T³ | 2 mod 3 | O(3)T³ | ✓ |
| T⁴ | 1 mod 3 | O(3)T⁴ | ✓ |

## 4. 数据一致性

- 18 个 r27 点（c = b mod 27，均与 27 互素 ⟹ 非尖点端点，无需对称补）
- 18 个 r9 点：{1/9,4/9,7/9,2/9,5/9,8/9} 各重复 3 次（j≡0,3,6 / 1,4,7 / 2,5,8 同点），重复点值全一致
- M(0)=0（与 series(11) 一致）

## 5. 跨素数核对（λ 不变量 = rank）

| 素数 | 对象 | 值 | 来源 |
|---|---|---|---|
| 3 | λ₃(E) = ord_T L₃ | **2** | 本次本地复刻 |
| 11 | λ₁₁(E) = ord_T L₁₁ | 2 | series(11) 复刻（series11_389_check.md） |
| — | rank(E/ℚ) | 2 | rank_389a1 |
| 11 | λ(E^χ)（twist） | 0 | cross_prime_lambda_check.md |
| 11 | λ(E/K) = λ(E)+λ(E^χ) | 2 | 特征分解 |

**结论**：跨素数 {3, 11} 上 λ_p(E) = rank = 2 一致；series(3) 复刻把 docstring 数值升级为本地复刻证据，Sha11_389.lean 的跨素数核对层（LambdaEKTwo389）获得第二素数支柱。

## 6. 四方交叉互证

1. series(3) docstring（Sage）：T²≡2+2·3 mod 9 ⟹ mod 3 ≠ 0
2. series(11) 复刻（本地）：ord_T = 2 @ p=11
3. L″/2 = 0.759316500288（区间算术）：389a1 秩 2 正性
4. M(0) = 0（PARI 实测）：rank 2 ⟹ 常数项消失自洽

## 7. 复现命令

```
python gen_ms389a1_gp3.py      # 生成 ms389a1_series3.gp（45 行）
wsl gp -q -f ms389a1_series3.gp  # PARI 求值 36+1 点（输出写 /tmp，需回读）
python read_pari_series3.py    # 复刻 series(3) + ord_T 判定
```

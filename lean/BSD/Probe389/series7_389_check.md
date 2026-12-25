# series(7) 复刻备查 — 389a1 跨素数推广

日期：2026-10-15 · 项目：C:\proj2\BSD\Probe389
判定：**ord_T = 2 通过**（与 series(3/5/11) 一致）

## 参数表

| 参数 | 值 | 说明 |
|---|---|---|
| 曲线 | 389a1 [0,1,1,−2,0] | y²+y=x³+x²−2x |
| p | 7 | good ordinary（a₇=−5，7∤389） |
| n | 3 | 分母 p³=343 / p²=49 |
| prec | 5 | 级数截断 5 项（T⁰..T⁴） |
| padic_prec | 7 | 7⁷=823543，求值模 7⁷ |
| α | 2 | Hensel 根 x²+5x+7=0，f'(2)=9≢0 mod 7 |
| γ | 8 | 1+p，单位根生成元 |
| w | 49 | p^(n−1) |
| b | teich(a)·γ^j mod 343 | j=0..48, a=1..6 |
| 点数 | 6·49=294（r343）+ 6·7=42（r49 中 6 个 distinct） | 294+6=300 有效点 |
| M(0) | 0 | msfromell 单位点值（需 default(parisize,4G)） |

## series 复刻结果

```
L₇(T) = 0 + 0·T + (5+4·7)T² + (3+6·7)T³ + (6+3·7)T⁴  (mod 7² 每项)
```

- **T⁰ = 0** ✓（rank 2 ⟹ L(E,1)=0 ⟹ L_p(0)=0）
- **T¹ = 0** ✓
- **T² = 5+4·7 = 33 ≡ 5 mod 7 ≠ 0** ⟹ **ord_T = 2** ✓
- T³、T⁴ 精度 7²（e_bounds(2,5,7)=[2,2,2,2]）

## 交叉核验（PARI mspadicL 权威仲裁）

mspadicL(mu,0,r)（mspadicinit(M,7,7,1)+mspadicmoments）：

```
r0 = O(7^9)        L_p(0) = 0
r1 = O(7^8)        L_p'(0) = 0
r2 = 6·7² + 5·7³ + 5·7⁴ + 4·7⁵ + 6·7⁶ + O(7⁸) ≠ 0
```

⟹ **ord_T = 2 确认**。复刻与内建一致。

## M⁺ 对称性（求值层健康检查）

p=7 分母 343：**0 个不对称点**（全对称）——求值层无 mseval 偏差，复刻可信。
（对照：p=13 有 4 个、p=17 有 18 个、p=19 有 30 个不对称点——PARI mseval 在 p≥13 的求值层偏差，见 mspadicL_cross_prime_check.md。）

## 复现命令

```
python gen_series_p.py 7 -5        # 生成 GP（print+重定向）
wsl -d Ubuntu-22.04 -- sh -c 'gp -q -f /mnt/c/proj2/BSD/Probe389/ms389a1_series7.gp > /mnt/c/proj2/BSD/Probe389/ms389a1_series7_out.txt 2>/dev/null'
python read_series_p.py 7 -5      # 复刻 series 展开
```

产物：`ms389a1_series7.gp`、`ms389a1_series7_out.txt`（590 行）、`gen_series_p.py`、`read_series_p.py`。

## 跨素数汇总（截至 2026-10-15）

| p | a_p | α | 复刻 T² | mspadicL r2 | ord_T |
|---|---|---|---|---|---|
| 3 | −2 | 1 | 2+2·3=8 mod 9 | 2·3²+… | 2 |
| 5 | −3 | 2 | 4+4·5=24 mod 25 | 5²+… | 2 |
| 7 | −5 | 2 | 5+4·7=33 mod 49 | 6·7²+… | 2 |
| 11 | −4 | — | 9 mod 11（series11） | — | 2 |
| 13 | −3 | 10 | 复刻坏（mseval 偏差） | 12·13²+… | 2 |
| 17 | −6 | 11 | 复刻坏（mseval 偏差） | 17²+… | 2 |
| 19 | 5 | 5 | 复刻坏（mseval 偏差） | 13·19²+… | 2 |

**跨素数支柱 {3,5,7,11,13,17,19} 全部 ord_T = 2。**

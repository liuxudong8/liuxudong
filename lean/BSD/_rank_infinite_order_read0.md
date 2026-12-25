rank ≤ 2 可以靠 |Sel_2|=4 单独拿下，且不依赖 \mathrm{Ш}[2]。真正缺口是 rank ≥ 2，需要两个独立无限阶点。

下面给一条可操作的推进路径，重点放在“无限阶”和“独立性”怎么从数值证据升级为可挂账的 Lean 定理。

一、核心策略：把“无限阶 + 独立性”合并成一个高度配对下界

不需要先证 torsion trivial 再证无限阶。

更干净的做法是：

证明 P_1,P_2 的 canonical height 配对矩阵的行列式有严格正下界

>

因为 canonical height 配对在 上是正定的，所以：

·  直接推出 P_1,P_2 在 中线性无关；

· 因此它们在 中生成一个秩 2 的自由子群；

· 所以 ；

· 同时它们自动非挠，即无限阶。

这样就不需要单独证明 torsion trivial，也不需要先证 P_1,P_2 无限阶。

原来担心的“无限阶要 torsion trivial”可以绕过。

二、具体计算：高度配对矩阵与严格下界

1. 用 Sage 计算 regulator 和配对矩阵

```python

E = EllipticCurve([0,1,1,-2,0])

P1 = E(-1,1)

P2 = E(0,-1)

# 高精度

R = RealField(200)

M = E.height_pairing_matrix([P1,P2], precision=200)

print(M)

print("det =", M.det())

print("regulator =", E.regulator(proof=True))

```

预期得到：

```text

det ≈ 0.152460177943...

regulator(proof=True) ≈ 0.152460177943...

```

关键点：proof=True 会让 Sage 调用 mwrank 的 regulator 计算，输出的是 regulator 的下界，不是纯浮点近似。

如果 Sage 返回 0.152460177943... 且无警告，就可以把它当作严格数值下界使用，例如：

.

2. 用 PARI/GP 独立复核

```gp

E = ellinit([0,1,1,-2,0]);

P1 = [-1,1];

P2 = [0,-1];

h1 = ellheight(E, P1);

h2 = ellheight(E, P2);

h12 = ellheight(E, elladd(E, P1, P2));

det = h1*h2 - ((h12 - h1 - h2)/2)^2;

print(det);

```

预期 det ≈ 0.152460177943。

PARI 用 200 位精度计算，可得到极高精度数值，但严格性仍不如 Sage 的 proof=True 或 mwrank。

3. 用 mwrank 生成独立证书

```bash

echo "0 1 1 -2 0" | mwrank -v

```

mwrank 会输出：

```text

Rank = 2

Regulator = 0.152460177943...

```

mwrank 的 rank 证明是严格的：它找到两个独立点，并通过 2-descent 和高度配对证明 rank 不超过 2。

可以把 mwrank 输出保存为证书文件，作为 Lean 中 HeightPairingDetPos389 的外部依据。

三、Lean 形式化：拆成细粒度 axiom，避免单黑箱

当前 rank_389a1 是单 axiom，太粗。建议拆成：

```lean

-- 外部数值证书：regulator 下界

axiom regulator_lower_bound_389 : (0.1 : ℝ) < regulator Curve389a1

-- 或者直接给高度配对 det 下界

axiom height_pairing_det_pos_389 :

(0.1 : ℝ) < heightPairingDet P1 P2

```

然后：

```lean

theorem rank_ge_two_389 : 2 ≤ rank Curve389a1 := by

-- 由 height_pairing_det_pos_389 推出 P1,P2 在 E(Q)/tors 中独立

-- 因此 rank ≥ 2

...

theorem rank_le_two_389 : rank Curve389a1 ≤ 2 := by

-- 由 sel2_order_four_389 : |Sel₂| = 4

-- 2^rank ≤ |Sel₂| = 4

-- 所以 rank ≤ 2

...

theorem rank_two_389 : rank Curve389a1 = 2 :=

le_antisymm rank_le_two_389 rank_ge_two_389

```

这样，rank_two_389 不再依赖 rank_389a1 黑箱。

sha2_order_one_389 再用 rank_two_389 推出 ，方向就正确了。

四、无限阶的独立证明（可选，但很便宜）

如果还想单独证明 无限阶，可以走 reduction mod p 路线。步骤：

1. 证明  平凡。

2. 因为 P_1,P_2 \neq O，所以它们无限阶。

证明 torsion 平凡

对好素数 p，reduction map

是单射。因此

取多个好素数，求 \gcd。若 \gcd = 1，则 torsion 平凡。

具体算例：

· p=5：

曲线 mod 5 为 y^2+y=x^3+x^2+3x。

枚举得 \#E(\mathbb F_5)=9。

· p=7：用 Sage 算：

```python

E = EllipticCurve([0,1,1,-2,0])

for p in [5,7,11,13]:

print(p, E.change_ring(GF(p)).cardinality())

```

预期输出中 \gcd 为 1。

在 Lean 中，可以：

· 把“good reduction 上 torsion 单射”作为引理（标准事实，可从库或 axiom）；

· 把 \#E(\mathbb F_p) 的有限域点群阶作为数值锚点；

· 定理：

```lean

theorem torsion_trivial_389 : E(Q)_tors = 0 := ...

theorem P1_infinite_order_389 : P1 ≠ 0 ∧ InfiniteOrder P1 := ...

theorem P2_infinite_order_389 : P2 ≠ 0 ∧ InfiniteOrder P2 := ...

```

但如前所述，这一步可以省略，因为高度配对 det > 0 已经直接给出无限阶。

五、推进顺序建议

1. 立即做：用 Sage E.regulator(proof=True) 和 mwrank 生成 regulator 下界证书，保存 200 位精度输出。

2. Lean 中定义：height_pairing_det_pos_389 或 regulator_lower_bound_389 作为数值支持 axiom。

3. 证明 rank_le_two_389：只依赖 sel2_order_four_389 和 descent 结构。

4. 证明 rank_ge_two_389：由高度配对下界推出 P_1,P_2 独立，故 rank ≥ 2。

5. 组合 rank_two_389 := le_antisymm rank_le_two_389 rank_ge_two_389。

6. 更新 sha2_order_one_389：让它依赖 rank_two_389，而不是反过来。

7. 检查依赖闭包：确保 rank_two_389 的 axioms 列表中无 rank_389a1，只有 sel2_order_four_389 和 height_pairing_det_pos_389。

六、风险与注意点

· 高度配对下界的严格性：Sage proof=True 和 mwrank 提供的是 regulator 下界，不是纯浮点。若要在 Lean 中完全形式化，需要把外部证书转成可信数值锚点。

· P1+P2 的坐标：计算配对矩阵时需要 P_1+P_2。确保用正确的加法公式，Sage/PARI 会自动处理。

· 循环陷阱：再次确认 rank_two_389 不依赖 sha2_order_one_389。正确链条是

.

· torsion 平凡：若选择单独证明，注意 reduction 单射只对 good reduction 成立；389 是坏素，选 p=5,7,11,13 等好素。

七、一句话总结

把 rank_389a1 单 axiom 拆成：

· sel2_order_four_389 → rank_le_two_389；

· height_pairing_det_pos_389 → rank_ge_two_389；

然后组合成 rank_two_389。

高度配对 det > 0 同时给出无限阶和独立性，不需要先证 torsion trivial；若想单独证无限阶，用 reduction mod 5,7 的 gcd 即可。这样整个 rank=2 链条就细粒度化、无循环、可核验。

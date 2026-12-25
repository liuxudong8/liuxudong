# -*- coding: utf-8 -*-
"""
Manin M-symbols 空间构造 (Cremona, "Algorithms for modular elliptic curves", Ch.2)
N = 389 (prime level), weight 2, Gamma_0(N).

- 生成元列表: (c:1), 0<=c<N  + (1:0)   -> 共 N+1 = 390 个 M-symbols
- 关系:
    2-term: (c:d) + (-d:c) = 0
    3-term: (c:d) + (c+d:-c) + (d:-c-d) = 0
- 边界: delta((c:d)) = [a/c] - [b/d], M = (a b; c d)
  对素数 N: 尖点类只有 [0] (denominator = 0 mod N) 与 [infinity] (otherwise)
- H(N) = ker(delta) / relations  ~  H_1(X_0(N), Q),  dim = 2g, g = genus X_0(389) = 32

输出: 核基 B (rank x 390, fractions), 以及每个 M-symbol -> 核坐标的投影方法留待 hecke 阶段。
"""
import sys, time
from fractions import Fraction as F

N = 389

def modinv(a, m):
    # 精确 mod 逆 (m prime)
    return pow(a % m, m - 2, m)

def norm(c, d):
    """(c:d) mod N -> 规范代表元, 返回 (c', d') 其中 (d'=1) 或 (1,0)."""
    c %= N; d %= N
    if d == 0:
        return (1, 0)
    return (c * modinv(d, N) % N, 1)

def build_reps():
    reps = [(c, 1) for c in range(N)] + [(1, 0)]
    idx = {}
    for i, (c, d) in enumerate(reps):
        assert norm(c, d) == (c, d), (c, d)
        idx[(c, d)] = i
    # 检查覆盖: 每个 norm 结果都在 reps 中
    for c in range(N):
        for d in range(N):
            if c == 0 and d == 0:
                continue
            n = norm(c, d)
            assert n in idx, n
    return reps, idx

def gaussian_elim(A, ncols):
    """行梯消元. A: list of (coeff dict {col: Fraction}, 常数项 Fraction=0).
    返回 (pivot_cols, row_echelon, rank) 及自由变量集。
    这里方程右边全部为 0, 只需行梯。"""
    rows = [[F(x) for x in row] + [F(0)] for row in A]
    m = len(rows); n = ncols
    pivot_cols = []
    r = 0
    for c in range(n):
        # 找主元行
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        pivot_cols.append(c)
        r += 1
        if r == m:
            break
    return rows[:r], pivot_cols

def kernel_basis(rows_echelon, ncols):
    """由行梯阵给出核基 (每行一个核向量, 坐标在 ncols 个变量上)。"""
    pivots = []
    for row in rows_echelon:
        for c in range(ncols):
            if row[c] != 0:
                pivots.append(c); break
    free = [c for c in range(ncols) if c not in set(pivots)]
    basis = []
    for f in free:
        v = [F(0)] * ncols
        v[f] = F(1)
        for row in rows_echelon:
            # 该行主元列 p: 解 row[p]*v[p] + sum_{free} row[j]*v[j] = 0
            p = None
            for c in range(ncols):
                if row[c] != 0:
                    p = c; break
            # v[p] 已在 free 中时跳过 (自由变量不作约束)
            if p in free:
                continue
            s = sum(row[j] * v[j] for j in range(ncols))
            v[p] = -s / row[p]
        basis.append(v)
    return basis

def main():
    reps, idx = build_reps()
    n = len(reps)
    print("M-symbols count =", n)

    # ---- 关系方程组 ----
    # 2-term: 每对 (s, partner) 一条: s + t = 0
    eq2 = []
    seen = set()
    for i, (c, d) in enumerate(reps):
        if i in seen:
            continue
        t = norm(-d, c)
        j = idx[t]
        if j != i:
            row = [F(0)] * n
            row[i] = F(1); row[j] = F(1)
            eq2.append(row)
            seen.add(i); seen.add(j)
        else:
            # 不动点: 2*s = 0 -> s = 0
            row = [F(0)] * n
            row[i] = F(1)
            eq2.append(row)
            seen.add(i)
    print("2-term equations:", len(eq2))

    # 3-term: 对每个 rep: s + t1 + t2 = 0
    eq3 = []
    for i, (c, d) in enumerate(reps):
        t1 = norm(c + d, -c)
        t2 = norm(d, -c - d)
        j1 = idx[t1]; j2 = idx[t2]
        row = [F(0)] * n
        row[i] = F(1); row[j1] = F(1); row[j2] = F(1)
        eq3.append(row)
    print("3-term equations:", len(eq3))

    # ---- 消元: 2-term + 3-term 联合 ----
    A = eq2 + eq3
    ech, pivots = gaussian_elim(A, n)
    print("rank(relations) =", len(pivots), " free generators r =", n - len(pivots))

    # ---- 边界映射 ----
    # delta((c:d)) = [a/c]-[b/d]; 对素数 N: c==0(mod N) -> [0], else [inf]; d 同理
    # 记 C0 基: e0 = [0], e1 = [inf]  (delta 值 -> 2-向量)
    def delta_rep(i):
        c, d = reps[i]
        a_c = 0 if c % N == 0 else 1
        b_d = 0 if d % N == 0 else 1
        return (a_c, b_d)  # [a/c] - [b/d]

    # 在自由生成元上计算 delta; 通过行梯阵把任意向量约化到 pivot 变量表达
    # 简化: 直接在整个 n 维空间上求 delta 的像, 再与关系空间联合消元求核
    # 核 = { x : relations*x = 0 且 delta(x) = 0 }
    A2 = A + [[delta_rep(i)[0] for i in range(n)] for _ in [0]] if False else None
    # 做法: 把 delta 的两个分量作为额外"方程"不行(它们不是零方程), 而是:
    # 构造增广矩阵: 变量 x, 关系 = 0; 然后求满足 delta=0 的子空间:
    # 用拉格朗日: 直接联合消元: 在自由变量上施加 delta 约束
    # 更直接: 构造关系 + 2 个 delta 分量方程 = 0 的"核":
    # 不能直接加 delta=0 作为行(那要求 delta(x)=0 是线性方程, 是: delta1(x)=0 且 delta2(x)=0)
    eq_d = []
    for k in (0, 1):
        row = [F(0)] * n
        for i in range(n):
            row[i] = F(delta_rep(i)[k])
        eq_d.append(row)
    # 核基: 在关系空间上再求与 delta 核的交 —— 合并所有方程求核:
    Aall = eq2 + eq3 + eq_d
    ech_all, pivots_all = gaussian_elim(Aall, n)
    print("rank(all incl delta) =", len(pivots_all))
    ker = kernel_basis(ech_all, n)
    print("dim H(N) =", len(ker), " (expect 2g = 64, g = 32)")
    assert len(ker) == 64, "dim mismatch!"

    # 保存核基
    import json
    data = {"reps": reps, "ker": [[str(x) for x in v] for v in ker]}
    with open(r"C:\proj2\BSD\Probe389\msymbols_ker.json", "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)
    print("saved msymbols_ker.json")

if __name__ == "__main__":
    t0 = time.time()
    main()
    print("time %.1fs" % (time.time() - t0))

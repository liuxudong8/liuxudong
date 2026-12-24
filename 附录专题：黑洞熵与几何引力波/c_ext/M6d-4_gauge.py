# -*- coding: utf-8 -*-
"""M6d-4 判别实验：γ-lift（相干态代表相位）对 a 的作用  (MD §19)

背景：coherent_intertwiner.py 的 LS 相干态用 D^{(j)}_{m j}(α,β,0)，
即第三 Euler 角 γ = 0。γ 是可自由选取的代表相位：
    |j,n> -> e^{-i j γ} |j,n>   （同一射线）
它使每个相干分量多一个 j-线性精确相位，故 c_a(k) -> e^{-i j Σ_i γ_i} c_a(k)，
A(j) -> e^{-i j Σγ} A(j)。|A| 逐位不变，a 平移 Σγ。

判据：
  - 若 a 可被 γ 自由平移而 |A| 逐位不变 ⇒ a 是代表/规范量，无不变含义；
  - 若 a 不动 ⇒ a 是物理的。

用法：python M6d-4_gauge.py <gam> <jmax>
"""
import os
import sys
import itertools
import numpy as np
import importlib.util
import functools

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def load(name, fname):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


cv = load("cv", "coherent_vertex.py")
ci = cv.ci
geom = cv.geom
fj = cv.fj
eng = load("eng", "wigxjpf_engine.py")

OUT = os.path.join(ROOT, "output")


@functools.lru_cache(maxsize=None)
def dmat(j, beta):
    return ci.small_d(j, beta)


def comp(j, n, m, gam):
    """<m|j,n> · e^{-i j gam}"""
    al, be = n
    d = dmat(j, be)
    return np.exp(-1j * m * al) * d[int(m + j), int(2 * j)] * np.exp(-1j * j * gam)


def coeffs(j_list, n_list, gams):
    out = {}
    for k in fj.spin_values(2 * j_list[0]):
        s = 0.0
        for q in fj.mvals(k):
            left = 0.0
            for m1 in fj.mvals(j_list[0]):
                for m2 in fj.mvals(j_list[1]):
                    c12 = fj.cg(j_list[0], m1, j_list[1], m2, k, q)
                    if c12:
                        left += c12 * comp(j_list[0], n_list[0], m1, gams[0]) \
                                    * comp(j_list[1], n_list[1], m2, gams[1])
            right = 0.0
            for m3 in fj.mvals(j_list[2]):
                for m4 in fj.mvals(j_list[3]):
                    c34 = fj.cg(j_list[2], m3, j_list[3], m4, k, -q)
                    if c34:
                        right += c34 * comp(j_list[2], n_list[2], m3, gams[2]) \
                                     * comp(j_list[3], n_list[3], m4, gams[3])
            s += (-1) ** (k - q) * left * right
        out[k] = s / np.sqrt(2 * k + 1)
    return out


def A_of(j, gam, verbose=False):
    """5 节点相干顶点，所有 20 个相干分量同取代表相位 gam。"""
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        co = coeffs([j] * 4, n_list, [gam] * 4)
        node_ks[a] = [k for k in co if abs(co[k]) > 1e-12]
        node_coeffs[a] = co
    total = 0.0 + 0.0j
    terms = []
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a + 1: combo[a] for a in range(5)}
        cp = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        s15 = eng.n15({e: j for e in fj.EDGES}, nk)
        t = cp * s15
        total += t
        terms.append((combo, t))
    if verbose:
        terms.sort(key=lambda x: -abs(x[1]))
        print(f"   组合数 {len(terms)}；|A|={abs(total):.4e}")
        for c, t in terms[:4]:
            print(f"     k={c}  |term|={abs(t):.3e}  arg={np.angle(t):+.6f}"
                  f"  占 |A| 的 {abs(t)/abs(total)*100:.1f}%")
    return total


def main():
    gam = float(sys.argv[1]) if len(sys.argv) > 1 else 0.0
    jmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    ref = {int(k): (r + 1j * i) for k, r, i in zip(d["js"], d["re"], d["im"])}
    print(f"gamma = {gam}   jmax = {jmax}   预测相位平移 = -20*gamma*j")
    print("  j    Re A          Im A          |A|        arg A      "
          "arg-pred     |A|/ref-1")
    for j in range(1, jmax + 1):
        A = A_of(j, gam, verbose=(j == 1))
        pred = None
        if j in ref:
            pred = np.angle(ref[j]) - 20 * gam * j
            pred = (pred + np.pi) % (2 * np.pi) - np.pi
            rr = abs(A) / abs(ref[j]) - 1.0
        else:
            rr = float("nan")
        print(f"  {j:2d}  {A.real:+.6e}  {A.imag:+.6e}  {abs(A):.4e}  "
              f"{np.angle(A):+.6f}  {pred if pred is None else f'{pred:+.6f}'}  "
              f"{rr:+.1e}")


if __name__ == "__main__":
    main()

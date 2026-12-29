# -*- coding: utf-8 -*-
"""M7a-0：规则 4-simplex 单胞腔选择关卡。

不引入新势能，复用现有 SU(2) 相干顶点作用量：
1. 检查规则胞腔是否为驻点；
2. 用法坐标 Hessian 检查局部涨落是否存在零模/变号；
3. 检查 10 个三角面能否直接等于 Fibonacci 自复制词长。

结论只针对规则单胞腔的局部选择能力，不是多胞腔的全局否证。
"""
from pathlib import Path

import numpy as np

import cx_action as cx

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output"
OUT.mkdir(exist_ok=True)


def fibonacci_word_lengths(nmax=12):
    """w0=A, w1=AB, w_{n+1}=w_n w_{n-1}。"""
    words = ["A", "AB"]
    for _ in range(2, nmax + 1):
        words.append(words[-1] + words[-2])
    return np.array([len(w) for w in words], dtype=int)


def main():
    m0 = np.zeros(cx.N, dtype=complex)
    grad = float(np.abs(cx.grad_W(m0)).max())
    steps = np.array([1e-3, 3e-4, 1e-4, 3e-5])
    real_eigs = []
    complex_eigs = []
    imag_max = []
    for h in steps:
        H = cx.hess_at(m0, h=float(h))
        Hr = 0.5 * (H.real + H.real.T)
        real_eigs.append(np.linalg.eigvalsh(Hr))
        complex_eigs.append(np.linalg.eigvals(H))
        imag_max.append(float(np.abs(H.imag).max()))
    real_eigs = np.asarray(real_eigs)
    complex_eigs = np.asarray(complex_eigs)
    imag_max = np.asarray(imag_max)

    lengths = fibonacci_word_lengths()
    print("规则 4-simplex：10 个三角面，5 个四面体")
    print(f"|grad W| = {grad:.3e}")
    print("\n法坐标 Hessian（实对称部分）步长自查：")
    for h, w, im in zip(steps, real_eigs, imag_max):
        print(f"h={h:.1e}: min={w.min():+.10f}, max={w.max():+.10f}, "
              f"min|lambda|={np.min(np.abs(w)):.10f}, max|Im H|={im:.6e}")
        print("  ", np.array2string(w, precision=8))
    print("\nFibonacci 自复制词长：", lengths.tolist())
    print("10 是否为词长：", bool(np.any(lengths == 10)))
    print("最近的词长：", int(lengths[np.argmin(np.abs(lengths - 10))]))

    np.savez(
        OUT / "M7a-0_single_cell_gate.npz",
        gradient=grad,
        steps=steps,
        real_eigenvalues=real_eigs,
        complex_eigenvalues=complex_eigs,
        imaginary_max=imag_max,
        fibonacci_lengths=lengths,
        simplex_triangle_count=10,
    )


if __name__ == "__main__":
    main()

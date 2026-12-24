# -*- coding: utf-8 -*-
"""M6d-4 步骤23：从精确振幅**反演指数谱**（ESPRIT/Prony），再与鞍点库对表。

模型：A(j)*j^6 ≈ (2*pi)^6 * Σ_σ c_σ λ_σ^j,  λ_σ = e^{i S_σ}
  |λ_σ| = e^{-Im S_σ}  -> 衰减
  arg λ_σ = Re S_σ (mod 2*pi) -> 相位
这一步不依赖任何鞍点清单，纯粹从 20 个精确值里读数，用来判定
"周期 5 的调制"究竟来自哪个指数，以及它是否在鞍点库里。
"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TP = 2 * np.pi


def esprit(y, order):
    """对 y[0..N-1] 做 ESPRIT，返回 (λ, amp) 前 order 个。"""
    N = len(y)
    L = N // 2
    H = np.array([y[i:i + L] for i in range(N - L + 1)])   # (N-L+1, L)
    U, s, Vh = np.linalg.svd(H, full_matrices=False)
    s = s[:order]
    Us = U[:, :order]
    U1, U2 = Us[:-1], Us[1:]
    Z = np.linalg.lstsq(U1, U2, rcond=None)[0]
    ev = np.linalg.eigvals(Z)
    # 幅度：对给定 λ 做最小二乘
    V = np.array([ev ** np.arange(N) for ev in ev]).T
    amp, *_ = np.linalg.lstsq(V, y, rcond=None)
    order_idx = np.argsort(-np.abs(amp))
    return s, ev[order_idx], amp[order_idx]


def main():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]
    B = A * js.astype(float) ** 6

    print("精确 B(j) = A(j)·j^6 :")
    for j, b in zip(js, B):
        print(f"  j={j:2d}  |B|={abs(b):.4e}  arg={np.angle(b):+.4f}")

    for order in (4, 6, 8):
        s, ev, amp = esprit(B, order)
        print(f"\n=== ESPRIT order {order} ===   (奇异值前 {order}: "
              + " ".join(f"{x:.2e}" for x in s) + ")")
        print("   #   |λ|      e^{-Im S}    argλ=Re S   Re S/(2pi/5)   |c|e6")
        for i, (lam, a) in enumerate(zip(ev, amp)):
            r = np.angle(lam)
            print(f"  {i:2d}  {abs(lam):.4f}   {-np.log(abs(lam)):+8.4f}   "
                  f"{r:+8.4f}   {r/(TP/5):+8.4f}     {abs(a):.3e}")
        # 重建误差
        V = np.array([ev ** np.arange(len(B)) for ev in ev]).T
        rec = V @ amp
        print(f"  重建残差/||B|| = {np.linalg.norm(rec-B)/np.linalg.norm(B):.3e}")


if __name__ == "__main__":
    main()

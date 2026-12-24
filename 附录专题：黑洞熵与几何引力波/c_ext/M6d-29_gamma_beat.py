# -*- coding: utf-8 -*-
"""
M6d-29  规格脚本：两扇区 gamma 检验（设计版，当前成本下不运行）
================================================================
设备思想见 M6d-29_gamma_beat.md §3/§5。本文件只保留"该怎样算"，
不承担"现在算得动"：精确相干顶点 lambda=20 单点 8546 s（2.4 h），
gamma=1/2 全扫描（17 点）>=50 h。

阻塞点不在 6j 环，而在每个节点的标签 5 重相乘（标签数 ~ lambda）。
解法（§5）：把 node_ks 的截断从"系数模>1e-12"改成 |k-<k>| <= 3*sqrt(lambda/3)。
先做 j=1..8 的回归比对，再放开跑。

用法：
    python M6d-29_gamma_beat.py            # 只打印设计、成本、判据（安全）
    python M6d-29_gamma_beat.py --run      # 真跑（>=50 h，勿轻启）
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import dense_lambda_run as dlr

OUT = os.path.join(ROOT, "output")
OMEGA = 0.614787253

COST = {5: 234, 6: 658, 7: 1508, 8: 3111,
        17: 3141, 18: 4553, 19: 5839, 20: 8546}


def amp(lam):
    return abs(dlr.coherent_vertex(float(lam)))


def plan(gamma):
    """gamma 扫描需要的 (k, j+, j-) 清单。"""
    step = 4.0 if abs(gamma - 0.5) < 1e-9 else 3.0
    rows = []
    for k in np.arange(step, 40.0 + 1e-9, step):
        jp, jm = 0.5 * (1 + gamma) * k, 0.5 * (1 - gamma) * k
        if jp > 30.0 + 1e-9:
            continue
        rows.append((k, jp, jm))
    return rows


def main():
    if "--run" not in sys.argv:
        print("=" * 72)
        print("M6d-29 规格：gamma 作为两扇区频率比  omega_slow/omega_fast")
        print("=" * 72)
        print("\n成本（秒/点，取自 dense_lambda_run.npz 的 ts）：")
        for j, t in COST.items():
            print(f"  j={j:3d}  {t:6d} s  ({t/3600:.2f} h)")
        for g in (0.5, 1.0 / 3.0):
            rows = plan(g)
            need = sorted({round(r[1], 6) for r in rows} | {round(r[2], 6) for r in rows})
            print(f"\ngamma={g:.4f}: {len(rows)} 个 k 点, 需 lambda = "
                  f"{need[0]:.1f}..{need[-1]:.1f}（{len(need)} 个不同值）")
            big = [l for l in need if l > 8]
            est = sum(COST.get(int(round(l)), 8546) for l in big if abs(l - round(l)) < 1e-9)
            print(f"  其中 >8 的整点：{['%.0f' % l for l in big]}  "
                  f"保守下界 {est/3600:.1f} h")
        print("\n判据（写死）：gamma=1/2 的峰高序列应为 0.562,0.562,0.562,1.000；")
        print("            四峰等高到 10% 以内 => gamma=1/2 排除。")
        print("\n未加 --run，不计算。")
        return

    t0 = time.perf_counter()
    for g in (0.5,):
        rows = plan(g)
        need = sorted({round(r[1], 6) for r in rows} | {round(r[2], 6) for r in rows})
        cache = {}
        for lam in need:
            cache[lam] = amp(lam)
            print(f"  lam={lam:5.1f}  |A|={cache[lam]:.6e}  "
                  f"({time.perf_counter()-t0:.0f}s)", flush=True)
        ks = np.array([r[0] for r in rows])
        P = np.array([cache[r[1]] * cache[r[2]] for r in rows])
        np.savez(os.path.join(OUT, "gamma_beat.npz"), gamma=g, ks=ks, P=P)
        print("saved", os.path.join(OUT, "gamma_beat.npz"))


if __name__ == "__main__":
    main()
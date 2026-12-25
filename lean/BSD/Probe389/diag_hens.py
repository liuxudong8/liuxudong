# -*- coding: utf-8 -*-
"""Hensel 版 p=2 平方判定 (初始近似 mod 2^3 + Newton) — 快且严格"""
from fractions import Fraction as Fr
import sel2_local as L

def sq2_fast(z, K=7):
    vs = [L.v_p_frac(c, 2) for c in z]
    m0 = 0
    for v in vs:
        if v is not None and v < 0 and -v > m0:
            m0 = -v
    zp = [c * Fr(2)**m0 for c in z]
    vp = None
    for i, c in enumerate(zp):
        v2 = L.v_p_frac(c, 2)
        if v2 is None:
            continue
        cand = 3*v2 + i
        if vp is None or cand < vp:
            vp = cand
    if vp is None:
        return False
    if m0 % 2 == 1 or vp % 2 == 1:
        return False
    if vp > 3*K:
        return False
    b = [Fr(0), Fr(1), Fr(0)]
    binv = L.inv_frac(b)
    w = z
    for _ in range(vp):
        w = L.mul(w, binv)
    # 初始近似: 暴力 y ∈ O_A/2^3, y^2 ≡ w mod 2^3 (v ≥ 9 ≥ 6 -> Newton 收敛)
    for c0 in range(0, 8):
        for c1 in range(8):
            for c2 in range(8):
                y = [Fr(c0), Fr(c1), Fr(c2)]
                y2 = L.mul(y, y)
                if not L.congruent(y2, w, 2, 3):
                    continue
                # Newton 提升 (完全分歧 e=3: 每轮 +3 赋值)
                yn = y
                ok = True
                for _ in range(K + 6):
                    try:
                        yinv = L.inv_frac(yn)
                    except ZeroDivisionError:
                        ok = False; break
                    yn = L.scale(L.add(yn, L.mul(w, yinv)), Fr(1, 2))
                if ok and L.congruent(L.mul(yn, yn), w, 2, K):
                    return True
    return False

if __name__ == "__main__":
    import sel2_run as R
    print("== sq2_fast vs 旧判定 (8 个测试) ==")
    for idx in (0, 8, 1, 9):
        d = R.CAND[idx]
        deltaF = [Fr(x) for x in d]
        for x in (0, 1, 2, 5):
            xb = [Fr(x), Fr(-1, 2), Fr(0)]
            inv = L.inv_frac(xb)
            s = L.mul(deltaF, inv)
            r_new = sq2_fast(s)
            r_old = L.is_square_2(s)
            flag = "  <-- 不一致!" if r_new != r_old else ""
            print(f"  #{idx} x={x}: fast={r_new} old={r_old}{flag}")

# -*- coding: utf-8 -*-
"""M6d-22 两顶点（菱形）振幅 v2：两个规则 4-simplex 共一个四面体（节点 5）
================================================================================
记 T(k1..k5) = prod_a c_a(k_a) * 15j_raw(j;k)   —— 与 coherent_vertex 同一约定（"A 约定"）
    T^(k)    = T(k) * prod_a (2k_a+1)            —— 归一化 intertwinner 基下的同一振幅

留出共享索引 k5：
    w(k5)   = sum_{k1..k4} prod_{a<=4} c_a * raw
    A_1     = sum_k5 c_5(k5) * w(k5)              <== 必须等于 coherent_vertex(j)
    v(k5)   = c_5(k5) * w(k5)                     —— 顶点振幅作为"内面态"的函数
    A_2     = sum_k5 v(k5)^2                      —— 两顶点（对称粘合，不共轭）
    nn      = sum_k5 |v(k5)|^2
    kappa2  = A_2 / A_1^2 ,  kappa2n = nn / |A_1|^2
归一化基下的对应量用 ^ 标出。
"""
import numpy as np, itertools, importlib.util, os, sys
HERE = r"H:\lean\work\bh_entropy_benchmark"
if HERE not in sys.path: sys.path.insert(0, HERE)
def load(n, f):
    s = importlib.util.spec_from_file_location(n, os.path.join(HERE, f))
    m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
ci   = load("ci",   "coherent_intertwiner.py")
geom = load("geom", "simplex_geometry.py")
cv   = load("cv",   "coherent_vertex.py")
import wigxjpf_engine as we

def build(j):
    pts = geom.regular_4simplex(1.0); C, K = {}, {}
    for a in range(5):
        nrm = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        c = ci.analytic_coefficients([float(j)]*4, [ci.vec_to_angles(nrm[b]) for b in others])
        C[a] = c; K[a] = sorted(k for k in c if abs(c[k]) > 1e-12)
    return C, K

def two_vertex(j, verbose=True):
    C, K = build(j)
    e = {k: float(j) for k in we.EDGES}
    w, wh = {}, {}
    for k5 in K[4]:
        s1 = 0.0+0.0j; s2 = 0.0+0.0j; nt = 0
        for k1, k2, k3, k4 in itertools.product(K[0], K[1], K[2], K[3]):
            r = we.fast_15j_raw(e, {1: k1, 2: k2, 3: k3, 4: k4, 5: k5})
            if r == 0.0: continue
            p = C[0][k1]*C[1][k2]*C[2][k3]*C[3][k4]*r
            s1 += p
            s2 += p*(2*k1+1)*(2*k2+1)*(2*k3+1)*(2*k4+1)*(2*k5+1)
            nt += 1
        w[k5] = s1; wh[k5] = s2
    v  = {k: C[4][k]*w[k]  for k in w}
    vh = {k: C[4][k]*wh[k] for k in w}
    A1  = sum(v.values());  A2  = sum(x*x for x in v.values());  nn  = sum(abs(x)**2 for x in v.values())
    A1h = sum(vh.values()); A2h = sum(x*x for x in vh.values()); nnh = sum(abs(x)**2 for x in vh.values())
    if verbose:
        for k in sorted(w):
            print(f"    k5={k:4.1f}: v={v[k]:+.6e} ({abs(v[k]):.3e})   v^={vh[k]:+.6e} ({abs(vh[k]):.3e})")
    return dict(A1=A1, A2=A2, nn=nn, A1h=A1h, A2h=A2h, nnh=nnh, v=v, vh=vh)

if __name__ == "__main__":
    js = [int(x) for x in sys.argv[1:]] or [1, 2, 3]
    rows = []
    for j in js:
        print(f"\n--- j = {j} ---")
        r = two_vertex(j)
        ref = cv.coherent_vertex(j) if j <= 3 else None
        ok = "OK" if ref is not None and abs(r['A1']-ref) < 1e-12*max(1, abs(ref)) else "对拍缺"
        print(f"  A_1  = {r['A1']:+.10e}    (coherent_vertex: {ref if ref is None else format(ref,'+.10e')}  {ok})")
        print(f"  A_1^ = {r['A1h']:+.10e}")
        print(f"  A_2  = {r['A2']:+.10e}   |A_2|={abs(r['A2']):.4e}   A_2/A_1^2      = {r['A2']/r['A1']**2:+.8f}")
        print(f"  nn   = {r['nn']:.10e}      nn/|A_1|^2    = {r['nn']/abs(r['A1'])**2:+.8f}")
        print(f"  A_2^ = {r['A2h']:+.10e}   A_2^/A_1^2    = {r['A2h']/r['A1h']**2:+.8f}")
        print(f"  nn^  = {r['nnh']:.10e}     nn^/|A_1^|^2  = {r['nnh']/abs(r['A1h'])**2:+.8f}")
        share = max(abs(x)**2 for x in r['v'].values())/r['nn']
        print(f"  最大内面分量占比 = {share:.4f}   （k5 个数 {len(r['v'])}）")
        rows.append((j, r['A1'], r['A2'], r['nn'], r['A2']/r['A1']**2, r['nn']/abs(r['A1'])**2,
                     r['A2h']/r['A1h']**2, r['nnh']/abs(r['A1h'])**2, share))
    print("\n" + "="*104)
    print(f"{'j':>2} {'|A_1|':>12} {'|A_2|':>12} {'A_2/A_1^2':>21} {'nn/|A1|^2':>12} {'A2^/A1^2':>21} {'nn^/|A1^|^2':>12} {'max占比':>8}")
    for r in rows:
        print(f"{r[0]:2d} {abs(r[1]):12.4e} {abs(r[2]):12.4e} {r[4]:12.6f}{r[5]:+9.3f}j {r[5]:12.6f} {r[6]:12.6f}{r[7]:+9.3f}j {r[7]:12.6f} {r[8]:8.4f}")
    np.savez(os.path.join(HERE, "output", "two_vertex.npz"),
             **{k: [r[i] for r in rows] for i, k in enumerate(
                 ['j','A1','A2','nn','k2','k2n','k2h','k2nh','share'])})
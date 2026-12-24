# -*- coding: utf-8 -*-
"""M6d-32 探针：theta 通道结案的全部数字
用法:  python M6d-32_theta_probe.py [angles|lam|close|gauge|finger|all]
"""
import sys, numpy as np, fast_vertex as fv, coeffs_vec as cvm, pentagon_15j as p15
import small_d_fast as sdf, coherent_intertwiner as ci
from dense_lambda_run import geom
cv = fv.cv
TH = 0.04345418075272767          # 由 pentagon_Y_1_40.jsonl 的相位步长给出


def pole_alphas(pts=None):
    if pts is None:
        pts = geom.regular_4simplex(1.0)
    al = []
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        al.append(ci.vec_to_angles(normals[others[3]])[0])
    return np.array(al)


def sec_angles():
    pts = geom.regular_4simplex(1.0)
    print('== A  20 条腿的角度 ==')
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        for i, b in enumerate(others):
            n = np.asarray(normals[b], float)
            u, v = ci.vec_to_angles(n)
            print('  node %d leg %d (b=%d)  n=%s  alpha=%+.9f  beta/pi=%+.9f'
                  % (a, i, b, np.array2string(n, precision=3, suppress_small=False), u, v/np.pi))
    print('  pole 腿的法向（5 个节点）:')
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n = np.asarray(normals[others[3]], float)
        print('    node %d  (%+.2e, %+.2e, %+.12f)   atan2(ny,nx)=%+.12f'
              % (a, n[0], n[1], n[2], np.arctan2(n[1], n[0])))
    print('  sum alpha = %.15f' % pole_alphas(pts).sum())


def sec_lam(jmax=14):
    print('== B  每个节点的相位斜率 lambda_a ==')
    KS = [0, 1, 2, 3, 4]
    JS = list(range(2, jmax + 1))
    seq = {a: {k: [] for k in KS} for a in range(5)}
    for j in JS:
        amps, jl, nl = fv.node_amps(j)
        co = cvm.coeffs_vec(j, amps, jl, nl)
        for a in range(5):
            for k in KS:
                seq[a][k].append(np.angle(co[a].get(k, 0.0)))
    al = pole_alphas()
    for a in range(5):
        ss = np.array([np.polyfit(JS, np.unwrap(np.array(seq[a][k])), 1)[0] for k in KS])
        print('  a=%d  lambda=%+.12f  各k散布=%.2e   lambda-(alpha-pi/2)=%.2e'
              % (a, ss.mean(), ss.std(), ss.mean() - (al[a] - np.pi/2)))


def sec_close():
    print('== C  闭式 ==')
    al = pole_alphas()
    print('  alpha_pole = %s' % np.array2string(al, precision=12))
    print('  sum alpha      = %.15f' % al.sum())
    print('  sum alpha-7pi/6= %.15f' % (al.sum() - 7*np.pi/6))
    print('  theta 实测      = %.15f' % TH)
    print('  差             = %.3e' % (al.sum() - 7*np.pi/6 - TH))
    print('  sum alpha-5pi/2= %.15f   ( = sum lambda )' % (al.sum() - 5*np.pi/2))
    print('  theta-sumlambda= %.15f   4pi/3 = %.15f   差=%.2e'
          % (TH - (al.sum() - 5*np.pi/2), 4*np.pi/3, TH - (al.sum() - 5*np.pi/2) - 4*np.pi/3))


def A_fix(j, pa=0.0):
    _, jl, nl = fv.node_amps(j)
    amps = [[sdf.coherent_amp(j, ((pa if abs(nl[a][b][1] - np.pi) < 1e-9 else nl[a][b][0]), nl[a][b][1]))
             for b in range(4)] for a in range(5)]
    A, _ = p15.pentagon_sum(cvm.coeffs_vec(j, amps, jl, nl), j)
    return A


def sec_gauge(jmax=12):
    print('== D  规范固定 alpha_pole=0 ==')
    worst = 0.0
    for j in range(1, jmax + 1):
        a0, jl0, nl0 = fv.node_amps(j)
        A0, _ = p15.pentagon_sum(cvm.coeffs_vec(j, a0, jl0, nl0), j)
        Af = A_fix(j)
        d = abs(abs(Af) - abs(A0)) / abs(A0)
        worst = max(worst, d)
        q = np.angle(Af) / (np.pi/6)
        print('  j=%2d |A|=%.10e  rel=%.2e  arg=%+.12f  arg/(pi/6)=%+9.6f  dev=%.1e'
              % (j, abs(Af), d, np.angle(Af), q, abs(q - round(q))*np.pi/6))
    print('  max rel(|A|差) = %.3e' % worst)


def sec_finger():
    print('== E  几何微扰指纹 ==')
    base = geom.regular_4simplex(1.0).copy()
    orig = geom.regular_4simplex
    def A_nl(j, nl):
        amps = [[sdf.coherent_amp(j, tuple(nl[a][b])) for b in range(4)] for a in range(5)]
        A, _ = p15.pentagon_sum(cvm.coeffs_vec(j, amps, None, nl), j)
        return A
    ref = None
    for eps in (0.0, 1e-16, 1e-15, 3e-15, 1e-14, 1e-13):
        pts = base.copy()
        if eps > 0:
            pts[4] = pts[4] + eps*np.array([1.0, 0.7, -0.5, 0.3])
        geom.regular_4simplex = lambda s, _p=pts: _p
        try:
            _, _, nl6 = fv.node_amps(6)
            _, _, nl7 = fv.node_amps(7)
        finally:
            geom.regular_4simplex = orig
        A6 = A_nl(6, nl6); A7 = A_nl(7, nl7)
        if ref is None:
            ref = abs(A6)
        print('  eps=%8.1e  alpha_pole=%+.12f  theta(6->7)=%+.12f  |A(6)|=%.10e  rel=%.1e'
              % (eps, nl6[0][3][0], np.angle(A7/A6), abs(A6), abs(abs(A6)-ref)/ref))


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('angles', 'all'): sec_angles()
    if what in ('lam', 'all'):    sec_lam()
    if what in ('close', 'all'):  sec_close()
    if what in ('gauge', 'all'):  sec_gauge()
    if what in ('finger', 'all'): sec_finger()
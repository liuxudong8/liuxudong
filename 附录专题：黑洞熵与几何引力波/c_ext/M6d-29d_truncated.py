# -*- coding: utf-8 -*-
"""
M6d-29d  truncation test: node-label cut at |k-<k>| <= ncut*sigma, sigma=sqrt(lam/3)
Compares against the stored full-cut values in output/dense_lambda_run.npz.
NOTE: the stored values already use the |coeff|>1e-12 cut, so every number here is
an INCREMENTAL error relative to that reference, not an error relative to truth.
"""
import os, sys, time, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import dense_lambda_run as dlr

ci, geom, fj, eng = dlr.ci, dlr.geom, dlr.fj, dlr.eng
D = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
REF = {int(j): complex(r, i) for j, r, i in zip(D["js"], D["re"], D["im"])}

_cocache = {}

def coeffs_of(face_j):
    if face_j in _cocache: return _cocache[face_j]
    pts = geom.regular_4simplex(1.0)
    out = []
    for a in range(5):
        normals = dlr.__dict__["cv"].node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        out.append(ci.analytic_coefficients([face_j]*4, n_list))
    _cocache[face_j] = out
    return out

def labels(face_j, ncut):
    co = coeffs_of(face_j)
    sig = np.sqrt(face_j/3.0)
    res = []
    for c in co:
        kc = max(c, key=lambda k: abs(c[k]))
        keep = [k for k in c if abs(k-kc) <= ncut*sig + 1e-9 and abs(c[k]) > 1e-14]
        res.append((sorted(keep), c))
    return res

def vertex(face_j, ncut):
    lab = labels(face_j, ncut)
    tot = 0.0 + 0.0j
    n = 0
    for combo in itertools.product(*[l[0] for l in lab]):
        nk = {a+1: combo[a] for a in range(5)}
        cprod = np.prod([lab[a][1][combo[a]] for a in range(5)])
        tot += cprod * eng.n15({e: face_j for e in fj.EDGES}, nk)
        n += 1
    return tot, n, [len(l[0]) for l in lab]

def main():
    js = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [2, 9]
    ncuts = [float(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [8.0]
    for face_j in js:
        ref = REF.get(face_j)
        for nc in ncuts:
            t0 = time.perf_counter()
            A, n, lab = vertex(face_j, nc)
            dt = time.perf_counter() - t0
            s = f"j={face_j:2d} ncut={nc:4.1f} labels={lab} combos={n:>9d} {dt:8.1f}s"
            if ref is not None:
                s += f"  |A|={abs(A):.6e}  ref={abs(ref):.6e}  rel={abs(A)/abs(ref)-1:+.3e}"
                s += f"  darg={np.angle(A/ref):+.3e}"
            print(s, flush=True)

if __name__ == "__main__":
    main()
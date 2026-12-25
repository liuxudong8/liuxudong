"""BCHB 数值定标：LC.1 矩数值积分。
口径（独立定标，Conrey 标准型）：
- T 取 1e5 / 2e5；L=log(T/2pi)；sigma0 = 1/2 - R/L，R=13/10
- Q(x)=1-2x+2x^2（对称二次，Q(0)=1）⟹ V = f + (2/L)f' + (2/L^2)f''，f=zeta 或 L(chi5)
- mollifier: psi(s)=sum_{n<=N} a_n n^{-s}, a_n=mu(n)*log(N/n)/log N, N=floor(T^theta)
- 比值口径: c~_XY = (1/T)∫|V_X psi|^2 / (1/T)∫|psi|^2  (均值比)
- 交叉: c~_cross = (1/T)∫ 2Re[V_zeta psi conj(V_L psi)] / (1/T)∫|psi|^2
输出 JSON: bchb_calib.json
"""
import numpy as np, json, time
from zem import zeta_and_derivs, Lchi5_and_derivs

R = 13.0/10.0

def mobius_sieve(nmax):
    mu = np.ones(nmax+1, dtype=int)
    isprime = np.ones(nmax+1, dtype=bool)
    mu[0] = 0
    for p in range(2, nmax+1):
        if isprime[p]:
            for m in range(p, nmax+1, p):
                mu[m] *= -1
                isprime[m] = False
            pp = p*p
            for m in range(pp, nmax+1, pp):
                mu[m] = 0
    mu[1] = 1
    return mu

def psi_value(s, a_n, n_arr):
    """psi(s) = sum a_n n^{-s}"""
    pows = n_arr ** (-s)
    return np.dot(a_n, pows)

def run(T, theta, h, Nt, mu_cache, nmax_mu):
    L = np.log(T/(2*np.pi))
    sigma0 = 0.5 - R/L
    N = int(T**theta)
    if N > nmax_mu:
        raise ValueError("N too large")
    mu = mu_cache[:N+1]
    logN = np.log(N)
    n_arr = np.arange(1, N+1, dtype=np.float64)
    a_n = mu[1:].astype(np.float64) * np.log(N/n_arr) / logN
    c2 = 2.0/L
    c3 = 2.0/(L*L)
    ts = np.linspace(T, 2*T, Nt)
    fzz = np.zeros(Nt); fll = np.zeros(Nt); fcr = np.zeros(Nt); fps = np.zeros(Nt)
    t0 = time.time()
    for i, t in enumerate(ts):
        s = complex(sigma0, t)
        z, zp, zpp = zeta_and_derivs(s, h)
        ll, lp, lpp = Lchi5_and_derivs(s, h)
        Vz = z + c2*zp + c3*zpp
        Vl = ll + c2*lp + c3*lpp
        ps = psi_value(s, a_n, n_arr)
        p2 = abs(ps)**2
        fps[i] = p2
        fzz[i] = abs(Vz*ps)**2
        fll[i] = abs(Vl*ps)**2
        fcr[i] = 2*np.real(Vz*ps*np.conj(Vl*ps))
    mean_psi = fps.mean()
    c_zz = fzz.mean()/mean_psi
    c_ll = fll.mean()/mean_psi
    c_cr = fcr.mean()/mean_psi
    c_tot = c_zz + c_ll + c_cr
    eta = -c_cr
    dNK = -0.0338  # 旧读数 T=6e5 (l4_multit 收敛值), 跨 T 标注
    kappa = eta/abs(dNK)
    return dict(T=T, theta=theta, N=N, sigma0=sigma0, L=L, Nt=Nt,
                c_zz=float(c_zz), c_ll=float(c_ll), c_cross=float(c_cr),
                c_tot=float(c_tot), eta=float(eta), kappa_crossT=float(kappa),
                H2_sign=('neg' if c_cr < 0 else 'pos'),
                wall_s=round(time.time()-t0,1))

def main():
    nmax = int(2e5**0.6)+10
    mu = mobius_sieve(nmax)
    out = {}
    for T in (1e5, 2e5):
        for theta in (0.4, 0.5, 0.6):
            for h in (0.02, 0.05):
                r = run(T, theta, h, Nt=160, mu_cache=mu, nmax_mu=nmax)
                out[f"T{T:.0e}_t{theta}_h{h}"] = r
                print(r)
    with open("bchb_calib.json", "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
    print("saved bchb_calib.json")

if __name__ == "__main__":
    main()

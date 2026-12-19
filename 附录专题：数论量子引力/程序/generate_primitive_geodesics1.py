import math

sqrt5 = math.sqrt(5)
phi = (1 + sqrt5) / 2

def norm(a: int, b: int) -> int:
    """O_K = Z[phi] 范数 N(a+bφ) = a² + ab - b²"""
    return a*a + a*b - b*b

def is_prime_int(n: int) -> bool:
    """判断整数是否素数(素理想筛选用)"""
    if n <= 1:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    lim = int(math.isqrt(n)) + 1
    for d in range(3, lim, 2):
        if n % d == 0:
            return False
    return True

def generate_ideals(max_abs_coeff: int):
    """遍历系数|a|,|b| ≤ max_abs_coeff,收集非单位代数整数"""
    ideals_raw = []
    for a in range(-max_abs_coeff, max_abs_coeff + 1):
        for b in range(-max_abs_coeff, max_abs_coeff + 1):
            n = norm(a, b)
            if abs(n) <= 1:
                continue
            ideals_raw.append((a, b, abs(n)))
    unique_dict = {}
    for a,b,n in ideals_raw:
        if n not in unique_dict:
            unique_dict[n] = (a,b)
    sorted_n = sorted(unique_dict.keys())
    out = []
    for n in sorted_n:
        a,b = unique_dict[n]
        out.append((a,b,n))
    return out

def filter_prime_norm_ideals(ideal_list):
    """仅保留范数为素/素平方(对应K中素理想)"""
    prime_ideal = []
    for a,b,n in ideal_list:
        if is_prime_int(n):
            prime_ideal.append((a,b,n))
            continue
        s = math.isqrt(n)
        if s*s == n and is_prime_int(s):
            prime_ideal.append((a,b,n))
    return prime_ideal

def geodesic_length(N: float) -> float:
    """
    N:素理想范数 N>1
    算术双曲3流形本原测地线长度
    l = 2 arccosh( (sqrt(N)+1/sqrt(N)) / 2 )
    """
    sqrtN = math.sqrt(N)
    arg = ( sqrtN + 1.0 / sqrtN) / 2.0
    return 2.0 * math.acosh(arg)

def match_geodesic_prime(M: int, max_coeff=300):
    all_ideals = generate_ideals(max_coeff)
    prime_ideals = filter_prime_norm_ideals(all_ideals)
    match_list = []
    for idx, (a,b,N) in enumerate(prime_ideals):
        l = geodesic_length(float(N))
        match_list.append((idx+1, N, l))
        if len(match_list) >= M:
            break
    return match_list

if __name__ == "__main__":
    M_target = 100
    table = match_geodesic_prime(M_target, max_coeff=400)
    print(f"===== 前{M_target}组 Q(√5)素理想 ↔ 算术双曲3流形本原测地线匹配表 =====")
    print("-"*45)
    print(f"{'k':>4} | {'素理想范数N':>10} | {'测地线长度l_k':>12}")
    for k, N, l in table:
        print(f"{k:4d} | {N:10d} | {l:12.6f}")

    lengths = [item[2] for item in table]
    strictly_inc = all( lengths[i] < lengths[i+1] - 1e-9 for i in range(len(lengths)-1) )
    print("\n【校验结论】")
    print(f"前{M_target}条测地线长度严格递增无重复:{strictly_inc}")
    print(f"最小范数 N_min = {table[0][1]}, 对应长度 l_min = {table[0][2]:.6f}")

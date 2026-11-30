#!/usr/bin/env python3
"""
Independent pure-stdlib Python verifier for ORB-PHYS-82.
Zero third-party dependencies (uses only math, cmath, fractions).
"""
import math
import cmath
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Pure-stdlib exact polynomial arithmetic over Q and Z[x]
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)

def poly_sub(a, b):
    return poly_add(a, [-c for c in b])

def poly_mul(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res)

def poly_pow(a, e):
    res = [Fraction(1)]
    base = poly_trim(a)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res

def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    assert b, "Division by zero polynomial"
    if len(a) < len(b):
        return [], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = list(a)
    lb = b[-1]
    db = len(b) - 1
    for i in range(len(a) - len(b), -1, -1):
        if len(r) <= i + db:
            continue
        coeff = r[i + db] / lb
        q[i] = coeff
        for j in range(db + 1):
            r[i + j] -= coeff * b[j]
    return poly_trim(q), poly_trim(r)

def poly_mod(a, m):
    _, r = poly_divmod(a, m)
    return r

def poly_inv_mod(a, m):
    """Extended Euclidean algorithm in Q[x]."""
    r0, r1 = poly_trim(m), poly_mod(a, m)
    t0, t1 = [], [Fraction(1)]
    while r1:
        q, r2 = poly_divmod(r0, r1)
        t2 = poly_sub(t0, poly_mul(q, t1))
        r0, r1 = r1, r2
        t0, t1 = t1, t2
    assert len(r0) == 1, "Polynomial not invertible mod m"
    inv_lc = Fraction(1) / r0[0]
    return [c * inv_lc for c in t0]

def cyclotomic_poly(N):
    """Compute Phi_N(x) via x^N - 1 = prod_{d|N} Phi_d(x)."""
    cache = {}
    def get_phi(n):
        if n in cache:
            return cache[n]
        # x^n - 1
        p = [Fraction(-1)] + [Fraction(0)] * (n - 1) + [Fraction(1)]
        for d in range(1, n):
            if n % d == 0:
                p, rem = poly_divmod(p, get_phi(d))
                assert not rem
        cache[n] = p
        return p
    return get_phi(N)

def is_prime_power(m):
    if m <= 1:
        return None
    d = 2
    x = m
    while d * d <= x:
        if x % d == 0:
            a = 0
            while x % d == 0:
                x //= d
                a += 1
            return (d, a) if x == 1 else None
        d += 1
    return (x, 1)

def phi_totient(p, a):
    return (p - 1) * (p ** (a - 1))

# ---------------------------------------------------------------------------
# 2. Leading coefficient & exact p-adic valuation engine
# ---------------------------------------------------------------------------

def leading_coeff_data(N, k, c, d):
    """Assume 0 <= c <= N//2 and gcd(c, d, N) == 1."""
    num_terms = [(k - 1, 1), (k + 1, 1), (2, 2)]
    den_terms = [(1, 1), (3, 1), (k, 2)]
    v0 = 0
    zeta_pow = 0
    sign = 1
    factor_exps = {}

    def add_factor(r, mult):
        r %= N
        assert r != 0, f"Degenerate factor at N={N}, k={k}, c={c}, d={d}"
        factor_exps[r] = factor_exps.get(r, 0) + mult

    def process(m, mult):
        nonlocal v0, zeta_pow, sign
        if c == 0:
            add_factor(m * d, mult)
        if c > 0:
            mc = m * c
            for n in range(1, mc // N + 1):
                s = N * n - mc
                if s < 0:
                    v0 += mult * s
                    zeta_pow += mult * (-m * d)
                    if mult % 2 != 0:
                        sign *= -1
                elif s == 0:
                    add_factor(-m * d, mult)

    for m, mult in num_terms:
        process(m, mult)
    for m, mult in den_terms:
        process(m, -mult)

    factor_exps = {r: e for r, e in factor_exps.items() if e != 0}
    return v0, zeta_pow % N, sign, factor_exps

def exact_p_valuations(N, factor_exps):
    vals = {}
    for r, e in factor_exps.items():
        m = N // math.gcd(r, N)
        pp = is_prime_power(m)
        if pp is not None:
            p, a = pp
            vals[p] = vals.get(p, Fraction(0)) + Fraction(e, phi_totient(p, a))
    return {p: v for p, v in vals.items() if v != 0}

def is_cyclotomic_int_exact(N, factor_exps):
    if not factor_exps:
        return True
    phiN = cyclotomic_poly(N)
    num = [Fraction(1)]
    den = [Fraction(1)]
    for r, e in factor_exps.items():
        fac = [Fraction(1)] + [Fraction(0)] * (r - 1) + [Fraction(-1)]  # 1 - x^r
        if e > 0:
            num = poly_mod(poly_mul(num, poly_pow(fac, e)), phiN)
        elif e < 0:
            den = poly_mod(poly_mul(den, poly_pow(fac, -e)), phiN)
    inv_den = poly_inv_mod(den, phiN)
    res = poly_mod(poly_mul(num, inv_den), phiN)
    return all(c.denominator == 1 for c in res)

def primitive_cusps(N):
    pairs = []
    seen = set()
    for c in range(N):
        for d in range(N):
            if math.gcd(math.gcd(c, d), N) != 1:
                continue
            neg = ((-c) % N, (-d) % N)
            if (c, d) in seen or neg in seen:
                continue
            seen.add((c, d))
            c0, d0 = (N - c, (-d) % N) if 2 * c > N else (c, d)
            pairs.append((c0, d0))
    return pairs

# ---------------------------------------------------------------------------
# 3. Formal q-series engine in Q(zeta_N)((q))
# ---------------------------------------------------------------------------

def series_mul(A, B, deg, phiN):
    res = [[] for _ in range(deg)]
    for i in range(deg):
        if not A[i]:
            continue
        for j in range(deg - i):
            if not B[j]:
                continue
            prod = poly_mod(poly_mul(A[i], B[j]), phiN)
            res[i + j] = poly_add(res[i + j], prod)
    return res

def series_inv_unit(U, deg, phiN):
    """Invert U(q) = 1 + q * (...) mod q^deg."""
    assert U[0] == [Fraction(1)]
    inv = [[] for _ in range(deg)]
    inv[0] = [Fraction(1)]
    for k in range(1, deg):
        acc = []
        for j in range(1, k + 1):
            if U[j] and inv[k - j]:
                acc = poly_add(acc, poly_mod(poly_mul(U[j], inv[k - j]), phiN))
        inv[k] = [-c for c in acc]
    return inv

def compute_normalized_qseries(N, k, c, d, deg=20):
    """
    Compute U(q) in 1 + q*Z[zeta_N][[q]] such that Lambda_k o A = c0 * q^v0 * U(q).
    Verify all coefficients of U(q) are in Z[zeta_N]!
    """
    phiN = cyclotomic_poly(N)
    num_terms = [(k - 1, 1), (k + 1, 1), (2, 2)]
    den_terms = [(1, 1), (3, 1), (k, 2)]

    U = [[] for _ in range(deg)]
    U[0] = [Fraction(1)]

    def mul_one_minus_zeta_q(r, s, power_sign):
        nonlocal U
        r %= N
        assert s > 0
        if s >= deg:
            return
        # factor is (1 - x^r * q^s)
        zr = [Fraction(0)] * r + [Fraction(1)]
        zr = poly_mod(zr, phiN)
        fac = [[] for _ in range(deg)]
        fac[0] = [Fraction(1)]
        fac[s] = [-c for c in zr]
        if power_sign < 0:
            fac = series_inv_unit(fac, deg, phiN)
        for _ in range(abs(power_sign)):
            U = series_mul(U, fac, deg, phiN)

    def process_series(m, mult):
        # n = 0: (1 - zeta^{md} q^{mc})
        if c > 0:
            mul_one_minus_zeta_q(m * d, m * c, mult)
        # n >= 1 positive: (1 - zeta^{md} q^{Nn + mc})
        n = 1
        while N * n + m * c < deg:
            mul_one_minus_zeta_q(m * d, N * n + m * c, mult)
            n += 1
        # n >= 1 negative: (1 - zeta^{-md} q^{Nn - mc})
        n = 1
        while N * n - m * c < deg:
            s = N * n - m * c
            if s > 0:
                mul_one_minus_zeta_q(-m * d, s, mult)
            elif s < 0:
                # 1 - zeta^{-md} q^s = -zeta^{-md} q^s * (1 - zeta^{md} q^{-s})
                mul_one_minus_zeta_q(m * d, -s, mult)
            n += 1

    for m, mult in num_terms:
        process_series(m, mult)
    for m, mult in den_terms:
        process_series(m, -mult)

    for i in range(deg):
        for coeff in U[i]:
            assert coeff.denominator == 1, f"Non-integral U[{i}] at N={N},k={k},c={c},d={d}"
    return U

# ---------------------------------------------------------------------------
# 4. Numerical CM evaluation (pure cmath) for minimal polynomial checks
# ---------------------------------------------------------------------------

def eval_lambda_A_tau_cmath(N, k, c, d, tau):
    def wp_val(m):
        mc = (m * c) % N
        md = (m * d) % N
        if 2 * mc > N:
            mc = N - mc
            md = (-md) % N
        a = mc / N
        b = md / N
        q_tau = cmath.exp(2j * math.pi * tau)
        u = cmath.exp(2j * math.pi * (a * tau + b))
        s = 1.0 / 12.0 + u / (1.0 - u) ** 2
        for n in range(1, 50):
            qn = q_tau ** n
            s += n * qn / (1.0 - qn) * (u ** n + u ** (-n) - 2.0)
        return s
    return (wp_val(k) - wp_val(1)) / (wp_val(2) - wp_val(1))

def main():
    print("[1/4] Verifying exact cyclotomic integer criterion vs p-adic valuation formula for 7 <= N <= 22...")
    for N in range(7, 23):
        cusps = primitive_cusps(N)
        for k in range(3, (N + 1) // 2):
            delta = math.gcd(k, N)
            expected_part_a = (delta <= 2) or (is_prime_power(N // delta) is None)
            all_cusps_ok = True
            for c, d in cusps:
                _, _, _, fexps = leading_coeff_data(N, k, c, d)
                vals = exact_p_valuations(N, fexps)
                ok_val = all(v >= 0 for v in vals.values())
                ok_exact = is_cyclotomic_int_exact(N, fexps)
                assert ok_val == ok_exact, f"Valuation mismatch at N={N},k={k},c={c},d={d}"
                if not ok_exact:
                    all_cusps_ok = False
            assert all_cusps_ok == expected_part_a, f"Dichotomy mismatch at N={N}, k={k}"
    print("  PASS: Exact cyclotomic check matches theorem for all 7 <= N <= 22!")

    print("[2/4] Verifying Part (a) dichotomy & norm constant C(N,k) valuations for 7 <= N <= 80...")
    count_pairs = 0
    count_pos_excl = 0
    count_fail_excl = 0
    for N in range(7, 81):
        cusps = primitive_cusps(N)
        for k in range(3, (N + 1) // 2):
            count_pairs += 1
            delta = math.gcd(k, N)
            nd_pp = is_prime_power(N // delta)
            expected_holds = (delta <= 2) or (nd_pp is None)
            total_v0 = 0
            total_vals = {}
            all_ok = True
            for c, d in cusps:
                v0, _, _, fexps = leading_coeff_data(N, k, c, d)
                total_v0 += v0
                vals = exact_p_valuations(N, fexps)
                if any(v < 0 for v in vals.values()):
                    all_ok = False
                for p, v in vals.items():
                    total_vals[p] = total_vals.get(p, Fraction(0)) + v
            assert total_v0 == 0, f"Nonzero total_v0 at N={N}, k={k}"
            assert all_ok == expected_holds, f"Part (a) dichotomy failed at N={N}, k={k}"
            if delta > 1 and (delta % 3 == 0 or nd_pp is not None):
                if expected_holds:
                    count_pos_excl += 1
                else:
                    count_fail_excl += 1
                    p = nd_pp[0]
                    assert total_vals.get(p, 0) <= -12, f"Expected v_p(C) <= -12 at N={N}, k={k}"
                    # Check A = I (c=0, d=1) fails specifically
                    _, _, _, fexps0 = leading_coeff_data(N, k, 0, 1)
                    vals0 = exact_p_valuations(N, fexps0)
                    assert vals0.get(p, 0) < 0, f"Expected A=I failure at N={N}, k={k}"
    print(f"  PASS: Verified all {count_pairs} pairs (7 <= N <= 80): "
          f"{count_pos_excl} positive & {count_fail_excl} failing pairs in excluded regime!")

    print("[3/4] Verifying formal q-series U(q) in 1 + q*Z[zeta_N][[q]] for sample cusps...")
    for N, k in [(9, 3), (10, 4), (12, 3), (12, 4), (18, 3)]:
        for c, d in [(0, 1), (1, 0), (1, 2), (N // 3 if N % 3 == 0 else 1, 1)]:
            if math.gcd(math.gcd(c, d), N) != 1:
                continue
            compute_normalized_qseries(N, k, c, d, deg=16)
    print("  PASS: All normalized q-series lie in 1 + q*Z[zeta_N][[q]]!")

    print("[4/4] Verifying explicit CM counterexample polynomials at rho = (-1 + sqrt(-3))/2...")
    rho = complex(-0.5, math.sqrt(3.0) / 2.0)

    # N=9, k=3, c=0, d=1 (tau = rho)
    z9_01 = eval_lambda_A_tau_cmath(9, 3, 0, 1, rho)
    p9_01 = (9*z9_01**9 - 54*z9_01**8 + 135*z9_01**7 - 207*z9_01**6
             + 243*z9_01**5 - 216*z9_01**4 + 144*z9_01**3 - 81*z9_01**2 + 27*z9_01 - 1)
    assert abs(p9_01) < 1e-11, f"p9_01 err = {abs(p9_01)}"

    # N=9, k=3, c=1, d=2 -> A = [[0, -1], [1, 2]], A*rho = -1/(rho + 2)
    z9_12 = eval_lambda_A_tau_cmath(9, 3, 1, 2, rho)
    p9_12 = 9 * z9_12**3 - 18 * z9_12**2 + 9 * z9_12 - 1
    assert abs(p9_12) < 1e-12, f"p9_12 err = {abs(p9_12)}"

    # N=12, k=3, c=1, d=2 (deg 4) and c=0, d=1 (deg 12)
    z12_3_12 = eval_lambda_A_tau_cmath(12, 3, 1, 2, rho)
    p12_3_12 = 2 * z12_3_12**4 - 6 * z12_3_12 + 3
    assert abs(p12_3_12) < 1e-12, f"p12_3_12 err = {abs(p12_3_12)}"

    z12_3_01 = eval_lambda_A_tau_cmath(12, 3, 0, 1, rho)
    p12_3_01 = (8*z12_3_01**12 - 96*z12_3_01**11 + 528*z12_3_01**10 - 1848*z12_3_01**9
                + 4668*z12_3_01**8 - 8640*z12_3_01**7 + 11304*z12_3_01**6 - 9960*z12_3_01**5
                + 5550*z12_3_01**4 - 1752*z12_3_01**3 + 252*z12_3_01**2 - 18*z12_3_01 + 3)
    assert abs(p12_3_01) < 1e-10, f"p12_3_01 err = {abs(p12_3_01)}"

    # N=12, k=4, c=1, d=2 (deg 4)
    z12_4_12 = eval_lambda_A_tau_cmath(12, 4, 1, 2, rho)
    p12_4_12 = 9 * z12_4_12**4 - 18 * z12_4_12**3 + 12 * z12_4_12**2 - 6 * z12_4_12 + 1
    assert abs(p12_4_12) < 1e-12, f"p12_4_12 err = {abs(p12_4_12)}"

    # Positive excluded-regime norm constants at rho:
    for (N, k, expected_const) in [(10, 4, 4096), (14, 4, 1), (16, 6, 1), (18, 3, 729)]:
        cusps = primitive_cusps(N)
        prod_val = 1.0 + 0j
        for c, d in cusps:
            prod_val *= eval_lambda_A_tau_cmath(N, k, c, d, rho)
        assert abs(prod_val - expected_const) < 1e-8, f"Norm mismatch at ({N},{k}): {prod_val}"

    print("  PASS: All explicit CM minimal polynomials and positive norm constants verified!")
    print("\nALL INDEPENDENT VERIFICATION CHECKS PASSED.")

if __name__ == "__main__":
    main()

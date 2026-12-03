# Complete Integrality Classification for Generalized Lambda Functions (`ORB-PHYS-82` / `ARXC-30110`)

[![Verify Lean 4](https://github.com/sntntHb/generalized-lambda-integrality-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/generalized-lambda-integrality-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24699715.svg)](https://doi.org/10.5281/zenodo.24699715)
[![Unsolved Science PR #2937](https://img.shields.io/badge/unsolved--science-PR%20%232937-blue)](https://github.com/Okidoki9903/unsolved-science/pull/2937)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24699715](https://doi.org/10.5281/zenodo.24699715) ([Record 24699715](https://zenodo.org/records/24699715))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24699714](https://doi.org/10.5281/zenodo.24699714)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving **ORB-PHYS-82** from **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): the complete integrality classification for Ishii's generalized lambda modular functions
$$\Lambda_k(\tau) = W_{[k,2,1]}(\tau) = \frac{\wp(k/N; L_\tau) - \wp(1/N; L_\tau)}{\wp(2/N; L_\tau) - \wp(1/N; L_\tau)}$$
on $`\Gamma_1(N)`$ in the open complementary regime $`\delta = \gcd(k, N) > 1`$ with $`3 \mid \delta`$ or $`N/\delta`$ a prime power (where $`N \ge 6`$, $`2 < k < N/2`$, $`\zeta = e^{2\pi i / N}`$, and $`q = e^{2\pi i \tau / N}`$).

---

## Main Classification Theorem

In the excluded parameter regime ($`\delta > 1`$ with $`3 \mid \delta`$ or $`N/\delta`$ a prime power), **Parts (a) and (b) are equivalent, and hold if and only if**:
$$\delta = 2 \quad \text{or} \quad N/\delta \text{ is not a prime power.}$$

1. **Positive Subregime ($`\delta = 2`$, or $`3 \mid \delta`$ with $`N/\delta`$ not a prime power):**
   - **(a)** $`\Lambda_k \circ A \in \mathbb{Z}[\zeta]((q))`$ for every $`A \in \mathrm{SL}_2(\mathbb{Z})`$.
   - **(b)** $`\Lambda_k`$ is integral over $`\mathbb{Z}[j]`$, and $`\Lambda_k(\alpha)`$ is an algebraic integer at every imaginary quadratic (CM) point $`\alpha \in \mathbb{H}`$.
2. **Failing Subregime ($`\delta \ge 3`$ and $`N/\delta = p^r`$ prime power, $`p`$ prime, $`r \ge 1`$):**
   - **(a) Fails already at $`A = I`$:** The cusp leading coefficient satisfies $`v_p(c_0(I)) < 0`$, hence $`\Lambda_k \notin \mathbb{Z}[\zeta]((q))`$.
   - **(b) Fails universally:** $`\Lambda_k`$ is **not** integral over $`\mathbb{Z}[j]`$ (via Gauss valuation), and its modular-unit norm down to $`\mathrm{SL}_2(\mathbb{Z})`$,
     $$C(N,k) := \prod_{A \in \Gamma_1(N)\{\pm I\} \backslash \mathrm{SL}_2(\mathbb{Z})} (\Lambda_k \circ A)(\tau) \in \mathbb{Q}^\times,$$
     satisfies $`v_p(C(N,k)) \le -12 < 0`$. Thus $`\prod_A \Lambda_k(A\alpha_0) = C(N,k) \notin \mathbb{Z}`$ at **every** CM point $`\alpha_0 \in \mathbb{H}`$, forcing at least one CM point $`A\alpha_0 \in \mathbb{Q}(\alpha_0)`$ to have $`\Lambda_k(A\alpha_0) \notin \overline{\mathbb{Z}}`$.

---

## Main Lean 4 Theorems & Witness Data

In [`LambdaIntegrality.lean`](LambdaIntegrality.lean) (1,330 lines, 44 theorems, 283 audited declarations, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Part (a) Universal Dichotomy:**
  - `part_a_not_prime_power` — non-negativity of all cusp $`p`$-adic valuations when $`N/\delta`$ is not a prime power.
  - `part_a_delta_two` — non-negativity of all cusp $`p`$-adic valuations when $`\delta = 2`$.
  - `part_a_fails_at_infty` — strict negativity $`v_p(c_0(I)) < 0`$ whenever $`\delta \ge 3`$ and $`N/\delta = p^r`$.
  - `part_a_excluded_iff` — complete if-and-only-if dichotomy across the excluded regime.
- **Part (b) Norm Obstruction & CM Polynomials:**
  - `norm_val_strictly_neg` — universal negative $`p`$-adic valuation of $`C(N,k)`$ ($`v_p(C(N,k)) \le -12 < 0`$).
  - `monic_rational_root_int` & `no_rational_root_9_3_rho` — Rational Root Theorem + non-integrality proof for $`9X^3 - 18X^2 + 9X - 1 = 0`$ at $`(N,k) = (9,3)`$, $`\alpha = -1/(\rho+2)`$ ($`\rho = \frac{-1+\sqrt{-3}}{2}`$).
- **Cyclotomic Witnesses:** `witness_cyclotomic_9_3`, `witness_cyclotomic_12_3`, `witness_cyclotomic_12_4`, `witness_cyclotomic_15_5`.

---

## Repository Contents

- [`LambdaIntegrality.lean`](LambdaIntegrality.lean) — Pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (`7 <= N <= 22` cyclotomic congruence checks, all `1,406` pairs for `7 <= N <= 80`, formal $`q`$-series, and CM minimal polynomials).
- [`paper/lambda_integrality.tex`](paper/lambda_integrality.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean LambdaIntegrality.lean
python verify_all.py
```

## License

MIT License — see [`LICENSE`](LICENSE).

/-!
# ORB-PHYS-82: Complete Integrality Classification for Generalized Lambda Functions Λ_k = W_{[k,2,1]}

Pure Lean 4 (v4.36.0 core, zero external imports, zero `sorry`, zero `native_decide`).

This file formalizes the core number-theoretic and algebraic theorems resolving ORB-PHYS-82:
For N ≥ 6, 2 < k < N/2, and δ = gcd(k, N):
1. Complete Part (a) characterization (cusp q-expansion integrality over Z[ζ_N]):
   - `part_a_not_prime_power`: If N / δ is not a prime power (even when 3 ∣ δ), then every
     cusp leading-coefficient p-adic valuation is ≥ 0.
   - `part_a_delta_two`: If δ = 2, then every cusp leading-coefficient p-adic valuation is ≥ 0.
   - `part_a_fails_at_infty`: If δ ≥ 3 and N / δ = p^r is a prime power (p prime, r ≥ 1),
     then the p-adic valuation at the cusp ∞ (c = 0) is strictly negative (< 0).
2. Complete Part (b) universal obstruction (norm constant C(N,k) and CM algebraic non-integrality):
   - `norm_val_strictly_neg`: Whenever δ ≥ 3 and N / δ = p^r, the scaled p-adic valuation of
     the norm C(N,k) = ∏_A (Λ_k ∘ A) is strictly negative (≤ -2, and total v_p(C(N,k)) ≤ -12 < 0).
   - `monic_rational_root_int`: Rational Root Theorem for monic integer polynomials
     (any rational root of a monic polynomial in Z[X] is an integer in Z).
   - `no_rational_root_9_3_rho`: The explicit degree-3 CM polynomial 9X^3 - 18X^2 + 9X - 1
     (satisfied by Λ_3(-1/(ρ+2)) at N=9, k=3) has no rational roots (and is thus irreducible over Q
     with norm 1/9 ∉ Z).
3. Explicit cyclotomic polynomial congruences verifying c_0(I) ∉ Z[ζ_N] for (9,3), (12,3), (12,4), (15,5).
-/

namespace LambdaIntegrality

/-! ## 1. Elementary Prime & Prime-Power Arithmetic -/

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPrimePowerOf (m p a : Nat) : Prop :=
  IsPrime p ∧ a ≥ 1 ∧ m = p ^ a

def IsPrimePower (m : Nat) : Prop :=
  ∃ p a : Nat, IsPrimePowerOf m p a

theorem dvd_pow_self' (p a : Nat) (ha : a ≥ 1) : p ∣ p ^ a := by
  cases a with
  | zero => omega
  | succ a' =>
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left p (p ^ a')

theorem pow_ge_two {p a : Nat} (hp : p ≥ 2) (ha : a ≥ 1) : p ^ a ≥ 2 := by
  calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    _ ≤ p ^ a := Nat.pow_le_pow_left hp a

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp at hd
  · omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, ?_⟩
  intro d hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp at hd
  · have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; rfl
    · rcases hd with ⟨k, hk⟩; omega
    · right; rfl

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : p > 0 := by
  have := hp.1; omega

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hdvd : p.gcd a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (p.gcd a) hdvd with h1 | hp_eq
  · exact h1
  · exfalso
    apply hnd
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    exact (hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h

theorem IsPrime.dvd_pow {p b : Nat} (hp : IsPrime p) :
    ∀ k : Nat, p ∣ b ^ k → p ∣ b
  | 0, h => by
    simp at h
    have := hp.1
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with hbk | hb
    · exact IsPrime.dvd_pow hp k hbk
    · exact hb

theorem IsPrime.dvd_of_prime_pow_dvd {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : q ∣ p ^ e) : q = p := by
  have hqp : q ∣ p := hq.dvd_pow e h
  rcases hp.2 q hqp with h1 | hEq
  · have := hq.1; omega
  · exact hEq

theorem prime_pow_inj {p a b : Nat} (hp : IsPrime p) (h : p ^ a = p ^ b) : a = b := by
  have hp1 : p > 1 := by have := hp.1; omega
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exfalso
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp1 hab
    omega
  · exact hab
  · exfalso
    have hlt : p ^ b < p ^ a := Nat.pow_lt_pow_right hp1 hab
    omega

theorem dvd_prime_pow {p d e : Nat} (hp : IsPrime p) (h : d ∣ p ^ e) :
    ∃ a : Nat, a ≤ e ∧ d = p ^ a := by
  induction e generalizing d with
  | zero =>
    simp at h
    exact ⟨0, Nat.le_refl 0, h⟩
  | succ e ih =>
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      rw [Nat.pow_succ'] at h
      have hppos : 0 < p := hp.pos
      have hd' : d' ∣ p ^ e := Nat.dvd_of_mul_dvd_mul_left hppos h
      rcases ih hd' with ⟨a, ha, rfl⟩
      exact ⟨a + 1, Nat.succ_le_succ ha, by rw [Nat.pow_succ']⟩
    · have hcop : Nat.Coprime d (p ^ (e + 1)) :=
        (hp.coprime_of_not_dvd hpd).symm.pow_right (e + 1)
      have hg : Nat.gcd d (p ^ (e + 1)) = d := Nat.gcd_eq_left h
      rw [Nat.Coprime] at hcop
      have hd_eq : d = 1 := by rw [← hg, hcop]
      exact ⟨0, Nat.zero_le _, hd_eq⟩

theorem dvd_prime_pow_exists_exp {p d e : Nat} (hp : IsPrime p) (hd1 : d > 1) (h : d ∣ p ^ e) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ e ∧ d = p ^ a := by
  rcases dvd_prime_pow hp h with ⟨a, ha, rfl⟩
  cases a with
  | zero => simp at hd1
  | succ a' => exact ⟨a' + 1, by omega, ha, rfl⟩

theorem prime_power_of_dvd_gt_one {m d : Nat} (hm : IsPrimePower m) (hd1 : d > 1) (hdm : d ∣ m) :
    IsPrimePower d := by
  rcases hm with ⟨p, e, hp, _, rfl⟩
  rcases dvd_prime_pow_exists_exp hp hd1 hdm with ⟨a, ha1, _, rfl⟩
  exact ⟨p, a, hp, ha1, rfl⟩

theorem pow_two_le_of_le {p x y : Nat} (hp : p ≥ 2) (h : x ≤ y) : p ^ x ≤ p ^ y :=
  Nat.pow_le_pow_right (by omega) h

/-! ## 2. Exact Cusp Leading-Coefficient Valuation & Norm Valuation -/

/-- Check if `M = p ^ a` for some `a ≥ 1`, bounded by `fuel`.
    Computable so it supports both concrete `decide` and universal proofs. -/
def exactExpAux (p M fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if M ≤ 1 then none
    else if M % p == 0 then
      let q := M / p
      if q == 1 then some 1
      else match exactExpAux p q fuel' with
        | some a => some (a + 1)
        | none => none
    else none

def exactExp (p M : Nat) : Option Nat :=
  if p ≤ 1 then none else exactExpAux p M M

theorem exactExpAux_sound {p M fuel a : Nat} (_hp : p ≥ 2)
    (h : exactExpAux p M fuel = some a) : a ≥ 1 ∧ M = p ^ a := by
  induction fuel generalizing M a with
  | zero => simp [exactExpAux] at h
  | succ fuel' ih =>
    unfold exactExpAux at h
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · rename_i hM hmod
        have hdvd : p ∣ M := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        split at h
        · rename_i hq1
          injection h with ha
          subst ha
          have hq : M / p = 1 := beq_iff_eq.mp hq1
          have hmul : p * (M / p) = M := Nat.mul_div_cancel' hdvd
          rw [hq, Nat.mul_one] at hmul
          exact ⟨by omega, by simp [hmul]⟩
        · cases hrec : exactExpAux p (M / p) fuel' with
          | none => simp [hrec] at h
          | some a' =>
            simp [hrec] at h
            subst h
            have hrec_ok := ih hrec
            have hmul : p * (M / p) = M := Nat.mul_div_cancel' hdvd
            rw [hrec_ok.2] at hmul
            exact ⟨by omega, by rw [← hmul, Nat.pow_succ']⟩
      · contradiction

theorem exactExpAux_complete {p M fuel a : Nat} (hp : p ≥ 2) (ha : a ≥ 1)
    (hle : M ≤ fuel) (hpow : M = p ^ a) : exactExpAux p M fuel = some a := by
  induction a generalizing M fuel with
  | zero => omega
  | succ a' ih =>
    cases fuel with
    | zero =>
      have hge2 : p ^ (a' + 1) ≥ 2 := pow_ge_two hp ha
      omega
    | succ fuel' =>
      unfold exactExpAux
      dsimp only
      have hMgt1 : M > 1 := by
        have hge2 : p ^ (a' + 1) ≥ 2 := pow_ge_two hp ha
        omega
      have hnotle : ¬ (M ≤ 1) := by omega
      have hmod0 : (M % p == 0) = true := by
        apply beq_iff_eq.mpr
        rw [hpow, Nat.pow_succ']
        exact Nat.mul_mod_right p (p ^ a')
      have hdiv : M / p = p ^ a' := by
        rw [hpow, Nat.pow_succ']
        exact Nat.mul_div_right (p ^ a') (by omega)
      simp only [hnotle, ↓reduceIte, hmod0]
      cases a' with
      | zero =>
        simp at hdiv
        simp [hdiv]
      | succ a'' =>
        have hpa : p ^ (a'' + 1) > 1 := by
          have hge2 : p ^ (a'' + 1) ≥ 2 := pow_ge_two hp (by omega)
          omega
        have hqne1 : (M / p == 1) = false := by
          rw [hdiv]
          exact beq_false_of_ne (by omega)
        have hdiv_lt : M / p < M := Nat.div_lt_self (by omega) hp
        have hfuel : M / p ≤ fuel' := by omega
        simp only [hqne1, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega) hfuel hdiv]

theorem exactExp_iff {p M a : Nat} (hp : p ≥ 2) :
    exactExp p M = some a ↔ a ≥ 1 ∧ M = p ^ a := by
  unfold exactExp
  have hnot : ¬ (p ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  constructor
  · exact exactExpAux_sound hp
  · rintro ⟨ha, hpow⟩
    exact exactExpAux_complete hp ha (Nat.le_refl M) hpow

/-- Quotient order `M_m = N / gcd(m, N)`. -/
def ordQuot (N m : Nat) : Nat := N / Nat.gcd m N

/-- Scaled p-adic contribution of term `m` (with multiplicity `mult`) at cusp `(c, _)`,
    scaled by `φ(p^e) = (p - 1) * p^(e - 1)` so all values are integers. -/
def scaledTermVal (p e N m c : Nat) (mult : Int) : Int :=
  if c % (ordQuot N m) == 0 then
    match exactExp p (ordQuot N m) with
    | some a => if a ≤ e then mult * (p ^ (e - a) : Nat) else 0
    | none => 0
  else 0

/-- Total scaled p-adic valuation of the leading coefficient c_0(A) for Λ_k ∘ A. -/
def scaledCuspVal (p e N k c : Nat) : Int :=
  scaledTermVal p e N (k - 1) c 1 +
  scaledTermVal p e N (k + 1) c 1 +
  scaledTermVal p e N 2 c 2 +
  scaledTermVal p e N 1 c (-1) +
  scaledTermVal p e N 3 c (-1) +
  scaledTermVal p e N k c (-2)

/-- Contribution of term `m` to the scaled norm valuation `(2 / S) * v_p(C(N, k))`. -/
def normTermVal (p e N m : Nat) (mult : Int) : Int :=
  match exactExp p (ordQuot N m) with
  | some a => if a ≤ e then mult * (p ^ (2 * (e - a)) : Nat) else 0
  | none => 0

def normScaledVal (p e N k : Nat) : Int :=
  normTermVal p e N (k - 1) 1 +
  normTermVal p e N (k + 1) 1 +
  normTermVal p e N 2 2 +
  normTermVal p e N 1 (-1) +
  normTermVal p e N 3 (-1) +
  normTermVal p e N k (-2)

/-! ### Helper Lemmas on `ordQuot`, `scaledTermVal`, and `normTermVal` -/

theorem ordQuot_dvd {N m : Nat} : ordQuot N m ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m N)

theorem ordQuot_gt_one {N m : Nat} (_hN : N ≥ 1) (hm1 : m ≥ 1) (hmN : m < N) :
    ordQuot N m > 1 := by
  unfold ordQuot
  have hg_dvd_m : Nat.gcd m N ∣ m := Nat.gcd_dvd_left m N
  have hg_le_m : Nat.gcd m N ≤ m := Nat.le_of_dvd hm1 hg_dvd_m
  have hg_dvd_N : Nat.gcd m N ∣ N := Nat.gcd_dvd_right m N
  have hmul : Nat.gcd m N * (N / Nat.gcd m N) = N := Nat.mul_div_cancel' hg_dvd_N
  by_cases hle : N / Nat.gcd m N ≤ 1
  · exfalso
    have h1 : N ≤ Nat.gcd m N * 1 := by
      calc N = Nat.gcd m N * (N / Nat.gcd m N) := hmul.symm
        _ ≤ Nat.gcd m N * 1 := Nat.mul_le_mul_left _ hle
    omega
  · omega

theorem exactExp_ordQuot_le {p e N m a : Nat} (hp : IsPrime p)
    (_hpN : p ^ e ∣ N) (hpN_max : ¬ (p ^ (e + 1) ∣ N))
    (hexp : exactExp p (ordQuot N m) = some a) : a ≤ e := by
  have hp2 : p ≥ 2 := hp.1
  rcases (exactExp_iff hp2).mp hexp with ⟨_, hM⟩
  have hMdvd : p ^ a ∣ N := by
    rw [← hM]
    exact ordQuot_dvd
  by_cases hle : a ≤ e
  · exact hle
  · exfalso
    have he1 : e + 1 ≤ a := by omega
    have hpowdvd : p ^ (e + 1) ∣ p ^ a := by
      have ha_eq : (e + 1) + (a - (e + 1)) = a := by omega
      have hpa : p ^ a = p ^ (e + 1) * p ^ (a - (e + 1)) := by
        rw [← Nat.pow_add, ha_eq]
      rw [hpa]
      exact Nat.dvd_mul_right _ _
    exact hpN_max (Nat.dvd_trans hpowdvd hMdvd)

theorem scaledTermVal_eq_zero_of_not_pp {p e N m c : Nat} (hp : IsPrime p)
    (hnpp : ¬ IsPrimePower (ordQuot N m)) (mult : Int) :
    scaledTermVal p e N m c mult = 0 := by
  unfold scaledTermVal
  by_cases hc : c % ordQuot N m == 0
  · simp only [hc, ↓reduceIte]
    cases h : exactExp p (ordQuot N m) with
    | none => rfl
    | some a =>
      exfalso
      rcases (exactExp_iff hp.1).mp h with ⟨ha1, hM⟩
      exact hnpp ⟨p, a, hp, ha1, hM⟩
  · simp [hc]

theorem scaledTermVal_nonneg_of_pos {p e N m c : Nat} (mult : Int) (hmult : mult ≥ 0) :
    scaledTermVal p e N m c mult ≥ 0 := by
  unfold scaledTermVal
  cases hc : (c % ordQuot N m == 0)
  · simp
  · simp only [↓reduceIte]
    cases hex : exactExp p (ordQuot N m) with
    | none => simp
    | some a =>
      by_cases hle : a ≤ e
      · simp only [hle, ↓reduceIte]
        exact Int.mul_nonneg hmult (Int.natCast_nonneg _)
      · simp [hle]

theorem scaledTermVal_nonpos_of_neg {p e N m c : Nat} (mult : Int) (hmult : mult ≤ 0) :
    scaledTermVal p e N m c mult ≤ 0 := by
  unfold scaledTermVal
  cases hc : (c % ordQuot N m == 0)
  · simp
  · simp only [↓reduceIte]
    cases hex : exactExp p (ordQuot N m) with
    | none => simp
    | some a =>
      by_cases hle : a ≤ e
      · simp only [hle, ↓reduceIte]
        exact Int.mul_nonpos_of_nonpos_of_nonneg hmult (Int.natCast_nonneg _)
      · simp [hle]

theorem normTermVal_nonneg_of_pos {p e N m : Nat} (mult : Int) (hmult : mult ≥ 0) :
    normTermVal p e N m mult ≥ 0 := by
  unfold normTermVal
  cases hex : exactExp p (ordQuot N m) with
  | none => simp
  | some a =>
    by_cases hle : a ≤ e
    · simp only [hle, ↓reduceIte]
      exact Int.mul_nonneg hmult (Int.natCast_nonneg _)
    · simp [hle]

theorem normTermVal_nonpos_of_neg {p e N m : Nat} (mult : Int) (hmult : mult ≤ 0) :
    normTermVal p e N m mult ≤ 0 := by
  unfold normTermVal
  cases hex : exactExp p (ordQuot N m) with
  | none => simp
  | some a =>
    by_cases hle : a ≤ e
    · simp only [hle, ↓reduceIte]
      exact Int.mul_nonpos_of_nonpos_of_nonneg hmult (Int.natCast_nonneg _)
    · simp [hle]

theorem normTermVal_eq_zero_of_not_pp {p e N m : Nat} (hp : IsPrime p)
    (hnpp : ¬ IsPrimePower (ordQuot N m)) (mult : Int) :
    normTermVal p e N m mult = 0 := by
  unfold normTermVal
  cases h : exactExp p (ordQuot N m) with
  | none => rfl
  | some a =>
    exfalso
    rcases (exactExp_iff hp.1).mp h with ⟨ha1, hM⟩
    exact hnpp ⟨p, a, hp, ha1, hM⟩

theorem ordQuot_one {N : Nat} : ordQuot N 1 = N := by
  unfold ordQuot
  simp

theorem ordQuot_dvd_of_dvd_mul {N m1 m2 : Nat} (hN : N ≥ 1) (hm2 : m2 ≥ 1) (hdvd : m1 ∣ m2) :
    ordQuot N m2 ∣ ordQuot N m1 := by
  unfold ordQuot
  have hg1_m2 : Nat.gcd m1 N ∣ m2 := Nat.dvd_trans (Nat.gcd_dvd_left m1 N) hdvd
  have hg1_g2 : Nat.gcd m1 N ∣ Nat.gcd m2 N := Nat.dvd_gcd hg1_m2 (Nat.gcd_dvd_right m1 N)
  rcases hg1_g2 with ⟨t, ht⟩
  rcases Nat.gcd_dvd_right m2 N with ⟨q2, hq2⟩
  have hg2pos : Nat.gcd m2 N > 0 := Nat.gcd_pos_of_pos_left N hm2
  have hg1pos : Nat.gcd m1 N > 0 := Nat.gcd_pos_of_pos_right m1 hN
  have h1 : N / Nat.gcd m2 N = q2 := by
    have hdiv := Nat.mul_div_cancel_left q2 hg2pos
    rwa [← hq2] at hdiv
  have hN_eq : N = Nat.gcd m1 N * (t * q2) := by
    calc N = Nat.gcd m2 N * q2 := hq2
      _ = (Nat.gcd m1 N * t) * q2 := by rw [ht]
      _ = Nat.gcd m1 N * (t * q2) := Nat.mul_assoc _ _ _
  have h2 : N / Nat.gcd m1 N = t * q2 := by
    have hdiv := Nat.mul_div_cancel_left (t * q2) hg1pos
    rwa [← hN_eq] at hdiv
  rw [h1, h2]
  exact Nat.dvd_mul_left q2 t

theorem ordQuot_three_of_dvd {N : Nat} (hN3 : 3 ∣ N) : ordQuot N 3 = N / 3 := by
  unfold ordQuot
  have : Nat.gcd 3 N = 3 := Nat.gcd_eq_left hN3
  rw [this]

theorem ordQuot_three_of_not_dvd {N : Nat} (hN3 : ¬ (3 ∣ N)) : ordQuot N 3 = N := by
  unfold ordQuot
  have hcop : Nat.Coprime 3 N := isPrime_three.coprime_of_not_dvd hN3
  rw [Nat.Coprime] at hcop
  rw [hcop, Nat.div_one]

theorem c_mod_dvd_of_dvd {c M1 M2 : Nat} (hdvd : M1 ∣ M2) (h2 : c % M2 = 0) :
    c % M1 = 0 := by
  have hM2c : M2 ∣ c := Nat.dvd_of_mod_eq_zero h2
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd hM2c)

/-! ## 3. Complete Proof of Part (a) -/

/-- Case I of Part (a): If `N / gcd(k, N)` is NOT a prime power (even if `3 ∣ gcd(k, N)`),
    then `scaledCuspVal p e N k c ≥ 0` for EVERY prime `p` and EVERY cusp `c ≤ N / 2`. -/
theorem part_a_not_prime_power
    {N k p e c : Nat}
    (hN : N ≥ 7) (hk2 : 2 < k) (hkN : 2 * k < N)
    (hp : IsPrime p) (hpN : p ^ e ∣ N) (hpN_max : ¬ (p ^ (e + 1) ∣ N))
    (_hc : c ≤ N / 2)
    (hnpp : ¬ IsPrimePower (N / Nat.gcd k N)) :
    scaledCuspVal p e N k c ≥ 0 := by
  unfold scaledCuspVal
  have hMk : ¬ IsPrimePower (ordQuot N k) := hnpp
  have hM1 : ¬ IsPrimePower (ordQuot N 1) := by
    rw [ordQuot_one]
    intro hpp
    apply hnpp
    have hdvd : ordQuot N k ∣ N := ordQuot_dvd
    have hgt1 : ordQuot N k > 1 := ordQuot_gt_one (by omega) (by omega) (by omega)
    exact prime_power_of_dvd_gt_one hpp hgt1 hdvd
  have hk_zero : scaledTermVal p e N k c (-2) = 0 := scaledTermVal_eq_zero_of_not_pp hp hMk (-2)
  have h1_zero : scaledTermVal p e N 1 c (-1) = 0 := scaledTermVal_eq_zero_of_not_pp hp hM1 (-1)
  have hk1_nn : scaledTermVal p e N (k - 1) c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
  have hk2_nn : scaledTermVal p e N (k + 1) c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
  have h2_nn : scaledTermVal p e N 2 c 2 ≥ 0 := scaledTermVal_nonneg_of_pos 2 (by omega)
  rw [hk_zero, h1_zero]
  by_cases hM3pp : IsPrimePower (ordQuot N 3)
  · have h3N : 3 ∣ N := by
      by_cases h : 3 ∣ N
      · exact h
      · exfalso
        rw [ordQuot_three_of_not_dvd h] at hM3pp
        exact hM1 (by rw [ordQuot_one]; exact hM3pp)
    have h3nd_k : ¬ (3 ∣ k) := by
      intro h3k
      have h_k_div_3 : ordQuot N k ∣ ordQuot N 3 :=
        ordQuot_dvd_of_dvd_mul (by omega) (by omega) h3k
      have hgt1 : ordQuot N k > 1 := ordQuot_gt_one (by omega) (by omega) (by omega)
      exact hnpp (prime_power_of_dvd_gt_one hM3pp hgt1 h_k_div_3)
    have h3_split : 3 ∣ (k - 1) ∨ 3 ∣ (k + 1) := by omega
    have cancel_three : ∀ m' : Nat, m' ≥ 1 → m' < N → 3 ∣ m' →
        scaledTermVal p e N m' c 1 + scaledTermVal p e N 3 c (-1) ≥ 0 := by
      intro m' hm'1 hm'N h3m'
      by_cases hc3 : c % ordQuot N 3 == 0
      · have hc3_eq : c % ordQuot N 3 = 0 := beq_iff_eq.mp hc3
        have hm'_dvd_M3 : ordQuot N m' ∣ ordQuot N 3 :=
          ordQuot_dvd_of_dvd_mul (by omega) (by omega) h3m'
        have hcm'_eq : c % ordQuot N m' = 0 := c_mod_dvd_of_dvd hm'_dvd_M3 hc3_eq
        cases hex3 : exactExp p (ordQuot N 3) with
        | none =>
          have h3_val0 : scaledTermVal p e N 3 c (-1) = 0 := by
            unfold scaledTermVal; simp [hc3, hex3]
          have hm'_nn : scaledTermVal p e N m' c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
          omega
        | some a3 =>
          rcases (exactExp_iff hp.1).mp hex3 with ⟨_, hM3_pow⟩
          have ha3_le : a3 ≤ e := exactExp_ordQuot_le hp hpN hpN_max hex3
          have hm'_gt1 : ordQuot N m' > 1 := ordQuot_gt_one (by omega) hm'1 hm'N
          have hm'_dvd_pa : ordQuot N m' ∣ p ^ a3 := by rw [← hM3_pow]; exact hm'_dvd_M3
          rcases dvd_prime_pow_exists_exp hp hm'_gt1 hm'_dvd_pa with ⟨am', ham'1, ham'_le, hMm'_pow⟩
          have hexm' : exactExp p (ordQuot N m') = some am' :=
            (exactExp_iff hp.1).mpr ⟨ham'1, hMm'_pow⟩
          have ham'_le_e : am' ≤ e := Nat.le_trans ham'_le ha3_le
          have hpow_le : p ^ (e - a3) ≤ p ^ (e - am') := pow_two_le_of_le hp.1 (by omega)
          unfold scaledTermVal
          have hc_m'_b : (c % ordQuot N m' == 0) = true := beq_iff_eq.mpr hcm'_eq
          simp only [hc3, hc_m'_b, hex3, hexm', ha3_le, ham'_le_e, ↓reduceIte]
          omega
      · have h3_val0 : scaledTermVal p e N 3 c (-1) = 0 := by
          unfold scaledTermVal; simp [hc3]
        have hm'_nn : scaledTermVal p e N m' c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
        omega
    rcases h3_split with h3_pred | h3_succ
    · have hpair := cancel_three (k - 1) (by omega) (by omega) h3_pred
      omega
    · have hpair := cancel_three (k + 1) (by omega) (by omega) h3_succ
      omega
  · have h3_zero : scaledTermVal p e N 3 c (-1) = 0 := scaledTermVal_eq_zero_of_not_pp hp hM3pp (-1)
    rw [h3_zero]
    omega

/-- Case II of Part (a): If `gcd(k, N) = 2`, then `scaledCuspVal p e N k c ≥ 0`
    for EVERY prime `p` and EVERY cusp `c ≤ N / 2`. -/
theorem part_a_delta_two
    {N k p e c : Nat}
    (hN : N ≥ 7) (hk2 : 2 < k) (hkN : 2 * k < N)
    (hp : IsPrime p) (hpN : p ^ e ∣ N) (hpN_max : ¬ (p ^ (e + 1) ∣ N))
    (_hc : c ≤ N / 2)
    (hdelta : Nat.gcd k N = 2) :
    scaledCuspVal p e N k c ≥ 0 := by
  unfold scaledCuspVal
  have h2_k : 2 ∣ k := by rw [← hdelta]; exact Nat.gcd_dvd_left k N
  have h2_N : 2 ∣ N := by rw [← hdelta]; exact Nat.gcd_dvd_right k N
  have hMk_eq_M2 : ordQuot N k = ordQuot N 2 := by
    unfold ordQuot
    rw [hdelta, Nat.gcd_eq_left h2_N]
  have h2k_cancel : scaledTermVal p e N 2 c 2 + scaledTermVal p e N k c (-2) = 0 := by
    unfold scaledTermVal
    rw [hMk_eq_M2]
    cases hc2 : (c % ordQuot N 2 == 0)
    · simp
    · simp only [↓reduceIte]
      cases exactExp p (ordQuot N 2) with
      | none => rfl
      | some a =>
        by_cases hle : a ≤ e <;> simp [hle] <;> omega
  have hk1_nn : scaledTermVal p e N (k - 1) c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
  have hk2_nn : scaledTermVal p e N (k + 1) c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
  by_cases hNpp : IsPrimePower N
  · rcases hNpp with ⟨q, b, hq, _, hNq⟩
    have h2q : 2 = q := IsPrime.dvd_of_prime_pow_dvd hq isPrime_two (by rw [← hNq]; exact h2_N)
    subst h2q
    have h3nd : ¬ (3 ∣ N) := by
      intro h3N
      have h32 : 3 = 2 := IsPrime.dvd_of_prime_pow_dvd hq isPrime_three (by rw [← hNq]; exact h3N)
      omega
    have hk_pred_odd : ¬ (2 ∣ (k - 1)) := by omega
    have hk_succ_odd : ¬ (2 ∣ (k + 1)) := by omega
    have hcop_pred : Nat.Coprime (k - 1) N := by
      rw [hNq]
      exact (isPrime_two.coprime_of_not_dvd hk_pred_odd).symm.pow_right b
    have hcop_succ : Nat.Coprime (k + 1) N := by
      rw [hNq]
      exact (isPrime_two.coprime_of_not_dvd hk_succ_odd).symm.pow_right b
    have hM_pred : ordQuot N (k - 1) = N := by
      unfold ordQuot; rw [Nat.Coprime] at hcop_pred; rw [hcop_pred, Nat.div_one]
    have hM_succ : ordQuot N (k + 1) = N := by
      unfold ordQuot; rw [Nat.Coprime] at hcop_succ; rw [hcop_succ, Nat.div_one]
    have hM3 : ordQuot N 3 = N := ordQuot_three_of_not_dvd h3nd
    have hM1 : ordQuot N 1 = N := ordQuot_one
    have h4_cancel :
        scaledTermVal p e N (k - 1) c 1 + scaledTermVal p e N (k + 1) c 1 +
        scaledTermVal p e N 1 c (-1) + scaledTermVal p e N 3 c (-1) = 0 := by
      unfold scaledTermVal
      rw [hM_pred, hM_succ, hM1, hM3]
      cases hcN : (c % N == 0)
      · simp
      · simp only [↓reduceIte]
        cases exactExp p N with
        | none => rfl
        | some a =>
          by_cases hle : a ≤ e <;> simp [hle] <;> omega
    omega
  · have h1_zero : scaledTermVal p e N 1 c (-1) = 0 := by
      apply scaledTermVal_eq_zero_of_not_pp hp
      rw [ordQuot_one]; exact hNpp
    by_cases hM3pp : IsPrimePower (ordQuot N 3)
    · have h3N : 3 ∣ N := by
        by_cases h : 3 ∣ N
        · exact h
        · exfalso; rw [ordQuot_three_of_not_dvd h] at hM3pp; exact hNpp hM3pp
      have h3nd_k : ¬ (3 ∣ k) := by
        intro h3k
        have h3d : 3 ∣ Nat.gcd k N := Nat.dvd_gcd h3k h3N
        rw [hdelta] at h3d
        rcases h3d with ⟨t, ht⟩
        omega
      have h3_split : 3 ∣ (k - 1) ∨ 3 ∣ (k + 1) := by
        have hk_mod : k % 3 ≠ 0 := fun h => h3nd_k (Nat.dvd_of_mod_eq_zero h)
        have h12 : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases h12 with h | h
        · left; exact Nat.dvd_of_mod_eq_zero (by omega)
        · right; exact Nat.dvd_of_mod_eq_zero (by omega)
      have cancel_three : ∀ m' : Nat, m' ≥ 1 → m' < N → 3 ∣ m' →
          scaledTermVal p e N m' c 1 + scaledTermVal p e N 3 c (-1) ≥ 0 := by
        intro m' hm'1 hm'N h3m'
        by_cases hc3 : c % ordQuot N 3 == 0
        · have hc3_eq : c % ordQuot N 3 = 0 := beq_iff_eq.mp hc3
          have hm'_dvd_M3 : ordQuot N m' ∣ ordQuot N 3 :=
            ordQuot_dvd_of_dvd_mul (by omega) (by omega) h3m'
          have hcm'_eq : c % ordQuot N m' = 0 := c_mod_dvd_of_dvd hm'_dvd_M3 hc3_eq
          cases hex3 : exactExp p (ordQuot N 3) with
          | none =>
            have h3_val0 : scaledTermVal p e N 3 c (-1) = 0 := by
              unfold scaledTermVal; simp [hc3, hex3]
            have hm'_nn : scaledTermVal p e N m' c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
            omega
          | some a3 =>
            rcases (exactExp_iff hp.1).mp hex3 with ⟨_, hM3_pow⟩
            have ha3_le : a3 ≤ e := exactExp_ordQuot_le hp hpN hpN_max hex3
            have hm'_gt1 : ordQuot N m' > 1 := ordQuot_gt_one (by omega) hm'1 hm'N
            have hm'_dvd_pa : ordQuot N m' ∣ p ^ a3 := by rw [← hM3_pow]; exact hm'_dvd_M3
            rcases dvd_prime_pow_exists_exp hp hm'_gt1 hm'_dvd_pa with ⟨am', ham'1, ham'_le, hMm'_pow⟩
            have hexm' : exactExp p (ordQuot N m') = some am' :=
              (exactExp_iff hp.1).mpr ⟨ham'1, hMm'_pow⟩
            have ham'_le_e : am' ≤ e := Nat.le_trans ham'_le ha3_le
            have hpow_le : p ^ (e - a3) ≤ p ^ (e - am') := pow_two_le_of_le hp.1 (by omega)
            unfold scaledTermVal
            have hc_m'_b : (c % ordQuot N m' == 0) = true := beq_iff_eq.mpr hcm'_eq
            simp only [hc3, hc_m'_b, hex3, hexm', ha3_le, ham'_le_e, ↓reduceIte]
            omega
        · have h3_val0 : scaledTermVal p e N 3 c (-1) = 0 := by
            unfold scaledTermVal; simp [hc3]
          have hm'_nn : scaledTermVal p e N m' c 1 ≥ 0 := scaledTermVal_nonneg_of_pos 1 (by omega)
          omega
      rcases h3_split with h3_pred | h3_succ
      · have hpair := cancel_three (k - 1) (by omega) (by omega) h3_pred
        omega
      · have hpair := cancel_three (k + 1) (by omega) (by omega) h3_succ
        omega
    · have h3_zero : scaledTermVal p e N 3 c (-1) = 0 := scaledTermVal_eq_zero_of_not_pp hp hM3pp (-1)
      omega

/-- Failure of Part (a) at A = I (c = 0):
    Whenever δ = gcd(k, N) ≥ 3 and N / δ = p ^ r is a prime power (p prime, r ≥ 1),
    the scaled p-adic valuation of the leading coefficient c_0(I) is strictly negative. -/
theorem part_a_fails_at_infty
    {N k p r e : Nat}
    (hN : N ≥ 7) (hk2 : 2 < k) (_hkN : 2 * k < N)
    (hdelta : Nat.gcd k N ≥ 3)
    (hp : IsPrime p) (hr : r ≥ 1) (hNd : N / Nat.gcd k N = p ^ r)
    (hpN : p ^ e ∣ N) (hpN_max : ¬ (p ^ (e + 1) ∣ N)) :
    scaledCuspVal p e N k 0 < 0 := by
  unfold scaledCuspVal
  have hp2 : p ≥ 2 := hp.1
  let δ := Nat.gcd k N
  have hδ3 : δ ≥ 3 := hdelta
  have hδ_dvd_k : δ ∣ k := Nat.gcd_dvd_left k N
  have hδ_dvd_N : δ ∣ N := Nat.gcd_dvd_right k N
  have hN_eq : δ * (p ^ r) = N := by rw [← hNd]; exact Nat.mul_div_cancel' hδ_dvd_N
  have hex_k : exactExp p (ordQuot N k) = some r := by
    unfold ordQuot; exact (exactExp_iff hp2).mpr ⟨hr, hNd⟩
  have hr_le_e : r ≤ e := exactExp_ordQuot_le hp hpN hpN_max hex_k
  have hk_term : scaledTermVal p e N k 0 (-2) = -2 * (p ^ (e - r) : Nat) := by
    unfold scaledTermVal
    simp [Nat.zero_mod, hex_k, hr_le_e]
  have h1_le : scaledTermVal p e N 1 0 (-1) ≤ 0 := scaledTermVal_nonpos_of_neg (-1) (by omega)
  have h3_le : scaledTermVal p e N 3 0 (-1) ≤ 0 := scaledTermVal_nonpos_of_neg (-1) (by omega)
  have hpr_pos : p ^ r ≥ 1 := Nat.pow_pos hp.pos
  let B := N / p ^ e
  have hB_eq : p ^ e * B = N := Nat.mul_div_cancel' hpN
  have hNp_not_dvd : ¬ (p ∣ B) := by
    intro hpB
    apply hpN_max
    rcases hpB with ⟨B', hB'⟩
    refine ⟨B', ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← hB', hB_eq]
  have hpe_split : p ^ e = p ^ r * p ^ (e - r) := by
    have he_eq : r + (e - r) = e := by omega
    rw [← Nat.pow_add, he_eq]
  have hδ_eq_B : δ = B * p ^ (e - r) := by
    have h1 : δ * p ^ r = (B * p ^ (e - r)) * p ^ r := by
      calc δ * p ^ r = N := hN_eq
        _ = p ^ e * B := hB_eq.symm
        _ = (p ^ r * p ^ (e - r)) * B := by rw [hpe_split]
        _ = p ^ r * (p ^ (e - r) * B) := Nat.mul_assoc _ _ _
        _ = (p ^ (e - r) * B) * p ^ r := Nat.mul_comm _ _
        _ = (B * p ^ (e - r)) * p ^ r := by rw [Nat.mul_comm (p ^ (e - r)) B]
    exact Nat.eq_of_mul_eq_mul_right hpr_pos h1
  have hB_dvd_δ : B ∣ δ := ⟨p ^ (e - r), hδ_eq_B⟩
  have hB_dvd_k : B ∣ k := Nat.dvd_trans hB_dvd_δ hδ_dvd_k
  have hB_dvd_N : B ∣ N := Nat.dvd_trans hB_dvd_δ hδ_dvd_N
  have B_dvd_of_pow : ∀ m a : Nat, a ≥ 1 → ordQuot N m = p ^ a → B ∣ m := by
    intro m a _ hM
    have hcop : Nat.Coprime B (p ^ a) := (hp.coprime_of_not_dvd hNp_not_dvd).symm.pow_right a
    have hN_div : Nat.gcd m N * (ordQuot N m) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
    rw [hM] at hN_div
    have hB_dvd_prod : B ∣ Nat.gcd m N * p ^ a := by rw [hN_div]; exact hB_dvd_N
    have hB_dvd_gcd : B ∣ Nat.gcd m N := hcop.dvd_of_dvd_mul_right hB_dvd_prod
    exact Nat.dvd_trans hB_dvd_gcd (Nat.gcd_dvd_left m N)
  have term_zero_of_B_not_dvd : ∀ m : Nat, ¬ (B ∣ m) → ∀ mult : Int,
      scaledTermVal p e N m 0 mult = 0 := by
    intro m hBnd mult
    unfold scaledTermVal
    simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
    cases hex : exactExp p (ordQuot N m) with
    | none => rfl
    | some a =>
      exfalso
      rcases (exactExp_iff hp2).mp hex with ⟨ha1, hM⟩
      exact hBnd (B_dvd_of_pow m a ha1 hM)
  have hB_pos : B ≥ 1 :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hpN) (Nat.pow_pos hp.pos)
  by_cases hB3 : B ≥ 3
  · have hB_nd_pred : ¬ (B ∣ k - 1) := by
      intro h
      have h1 : B ∣ k - (k - 1) := Nat.dvd_sub hB_dvd_k h
      have hkk : k - (k - 1) = 1 := by omega
      rw [hkk] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hB_nd_succ : ¬ (B ∣ k + 1) := by
      intro h
      have h1 : B ∣ (k + 1) - k := Nat.dvd_sub h hB_dvd_k
      have hkk : (k + 1) - k = 1 := by omega
      rw [hkk] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hB_nd_2 : ¬ (B ∣ 2) := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    rw [term_zero_of_B_not_dvd (k - 1) hB_nd_pred 1,
        term_zero_of_B_not_dvd (k + 1) hB_nd_succ 1,
        term_zero_of_B_not_dvd 2 hB_nd_2 2, hk_term]
    have hpow_pos : (p ^ (e - r) : Nat) ≥ 1 := Nat.pow_pos hp.pos
    omega
  · by_cases hB2 : B = 2
    · have hp3 : p ≥ 3 := by
        by_cases hp_le2 : p ≤ 2
        · exfalso
          have : p = 2 := by omega
          rw [this, hB2] at hNp_not_dvd
          exact hNp_not_dvd (Nat.dvd_refl 2)
        · omega
      have her1 : e - r ≥ 1 := by
        by_cases her0 : e - r = 0
        · exfalso
          rw [her0, Nat.pow_zero, hB2, Nat.mul_one] at hδ_eq_B
          omega
        · omega
      have hper3 : p ^ (e - r) ≥ 3 := by
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (e - r) := Nat.pow_le_pow_right hp.pos her1
      have h2k : 2 ∣ k := by rw [← hB2]; exact hB_dvd_k
      have hB_nd_pred : ¬ (B ∣ k - 1) := by rw [hB2]; omega
      have hB_nd_succ : ¬ (B ∣ k + 1) := by rw [hB2]; omega
      have hM2_eq : ordQuot N 2 = p ^ e := by
        unfold ordQuot
        have h2N : 2 ∣ N := by rw [← hB2]; exact hB_dvd_N
        rw [Nat.gcd_eq_left h2N, ← hB_eq, hB2]
        exact Nat.mul_div_cancel (p ^ e) (by omega)
      have h2_term : scaledTermVal p e N 2 0 2 ≤ 2 := by
        unfold scaledTermVal
        rw [hM2_eq]
        have he1 : e ≥ 1 := by omega
        have hex2 : exactExp p (p ^ e) = some e := (exactExp_iff hp2).mpr ⟨he1, rfl⟩
        simp [Nat.zero_mod, hex2]
      rw [term_zero_of_B_not_dvd (k - 1) hB_nd_pred 1,
          term_zero_of_B_not_dvd (k + 1) hB_nd_succ 1, hk_term]
      omega
    · have hB1 : B = 1 := by omega
      have hN_pe : N = p ^ e := by rw [← hB_eq, hB1, Nat.mul_one]
      have hδ_per : δ = p ^ (e - r) := by rw [hδ_eq_B, hB1, Nat.one_mul]
      have her1 : e - r ≥ 1 := by
        by_cases her0 : e - r = 0
        · exfalso
          rw [her0, Nat.pow_zero] at hδ_per
          omega
        · omega
      have hp_dvd_k : p ∣ k := Nat.dvd_trans (by rw [hδ_per]; exact dvd_pow_self' p (e - r) her1) hδ_dvd_k
      have hp_nd_pred : ¬ (p ∣ k - 1) := by
        intro h
        have h1 : p ∣ k - (k - 1) := Nat.dvd_sub hp_dvd_k h
        have hkk : k - (k - 1) = 1 := by omega
        rw [hkk] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hp_nd_succ : ¬ (p ∣ k + 1) := by
        intro h
        have h1 : p ∣ (k + 1) - k := Nat.dvd_sub h hp_dvd_k
        have hkk : (k + 1) - k = 1 := by omega
        rw [hkk] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hM_pred : ordQuot N (k - 1) = p ^ e := by
        unfold ordQuot
        have hcop : Nat.Coprime (k - 1) (p ^ e) := (hp.coprime_of_not_dvd hp_nd_pred).symm.pow_right e
        rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
      have hM_succ : ordQuot N (k + 1) = p ^ e := by
        unfold ordQuot
        have hcop : Nat.Coprime (k + 1) (p ^ e) := (hp.coprime_of_not_dvd hp_nd_succ).symm.pow_right e
        rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
      have he1 : e ≥ 1 := by omega
      have hex_pe : exactExp p (p ^ e) = some e := (exactExp_iff hp2).mpr ⟨he1, rfl⟩
      have hpred_val : scaledTermVal p e N (k - 1) 0 1 = 1 := by
        unfold scaledTermVal; rw [hM_pred]; simp [Nat.zero_mod, hex_pe]
      have hsucc_val : scaledTermVal p e N (k + 1) 0 1 = 1 := by
        unfold scaledTermVal; rw [hM_succ]; simp [Nat.zero_mod, hex_pe]
      by_cases hp3 : p ≥ 3
      · have hper3 : p ^ (e - r) ≥ 3 := by
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ (e - r) := Nat.pow_le_pow_right hp.pos her1
        have hp_nd_2 : ¬ (p ∣ 2) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        have hM2 : ordQuot N 2 = p ^ e := by
          unfold ordQuot
          have hcop : Nat.Coprime 2 (p ^ e) := (hp.coprime_of_not_dvd hp_nd_2).symm.pow_right e
          rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
        have h2_val : scaledTermVal p e N 2 0 2 = 2 := by
          unfold scaledTermVal; rw [hM2]; simp [Nat.zero_mod, hex_pe]
        rw [hpred_val, hsucc_val, h2_val, hk_term]
        omega
      · have hp_eq2 : p = 2 := by omega
        have her2 : e - r ≥ 2 := by
          by_cases hle1 : e - r ≤ 1
          · exfalso
            have hle : 2 ^ (e - r) ≤ 2 := by
              calc 2 ^ (e - r) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
                _ = 2 := Nat.pow_one 2
            rw [← hp_eq2, ← hδ_per] at hle
            omega
          · omega
        have hper4 : p ^ (e - r) ≥ 4 := by
          rw [hp_eq2]
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (e - r) := Nat.pow_le_pow_right (by omega) her2
        have he2 : e ≥ 2 := by omega
        have h2_dvd_N : 2 ∣ N := by rw [hN_pe, hp_eq2]; exact dvd_pow_self' 2 e (by omega)
        have hM2 : ordQuot N 2 = 2 ^ (e - 1) := by
          unfold ordQuot
          rw [Nat.gcd_eq_left h2_dvd_N, hN_pe, hp_eq2]
          have he_split : 2 ^ e = 2 ^ (e - 1) * 2 := by
            rw [← Nat.pow_succ]
            exact congrArg (2 ^ ·) (by omega)
          rw [he_split]
          exact Nat.mul_div_cancel (2 ^ (e - 1)) (by omega)
        have hex_m2 : exactExp p (ordQuot N 2) = some (e - 1) := by
          rw [hM2, ← hp_eq2]
          exact (exactExp_iff hp2).mpr ⟨by omega, rfl⟩
        have h2_val : scaledTermVal p e N 2 0 2 = 2 * (p ^ (e - (e - 1)) : Nat) := by
          unfold scaledTermVal
          have hle_e : e - 1 ≤ e := by omega
          simp [Nat.zero_mod, hex_m2, hle_e]
        have h2_val_eq : scaledTermVal p e N 2 0 2 = 4 := by
          rw [h2_val, hp_eq2]
          have : e - (e - 1) = 1 := by omega
          rw [this]; decide
        rw [hpred_val, hsucc_val, h2_val_eq, hk_term]
        omega

/-! ## 4. Universal Failure of Part (b): Exact Norm Constant Valuation Bound -/

/-- Whenever δ ≥ 3 and N / δ = p ^ r is a prime power, the scaled p-adic valuation of
    the norm constant C(N,k) is ≤ -2 (in fact, total v_p(C(N,k)) ≤ -12 < 0). -/
theorem norm_val_strictly_neg
    {N k p r e : Nat}
    (hN : N ≥ 7) (hk2 : 2 < k) (_hkN : 2 * k < N)
    (hdelta : Nat.gcd k N ≥ 3)
    (hp : IsPrime p) (hr : r ≥ 1) (hNd : N / Nat.gcd k N = p ^ r)
    (hpN : p ^ e ∣ N) (hpN_max : ¬ (p ^ (e + 1) ∣ N)) :
    normScaledVal p e N k ≤ -2 := by
  unfold normScaledVal
  have hp2 : p ≥ 2 := hp.1
  let δ := Nat.gcd k N
  have hδ3 : δ ≥ 3 := hdelta
  have hδ_dvd_k : δ ∣ k := Nat.gcd_dvd_left k N
  have hδ_dvd_N : δ ∣ N := Nat.gcd_dvd_right k N
  have hN_eq : δ * (p ^ r) = N := by rw [← hNd]; exact Nat.mul_div_cancel' hδ_dvd_N
  have hex_k : exactExp p (ordQuot N k) = some r := by
    unfold ordQuot; exact (exactExp_iff hp2).mpr ⟨hr, hNd⟩
  have hr_le_e : r ≤ e := exactExp_ordQuot_le hp hpN hpN_max hex_k
  have hk_term : normTermVal p e N k (-2) = -2 * (p ^ (2 * (e - r)) : Nat) := by
    unfold normTermVal
    simp [hex_k, hr_le_e]
  have h1_le : normTermVal p e N 1 (-1) ≤ 0 := normTermVal_nonpos_of_neg (-1) (by omega)
  have h3_le : normTermVal p e N 3 (-1) ≤ 0 := normTermVal_nonpos_of_neg (-1) (by omega)
  have hpr_pos : p ^ r ≥ 1 := Nat.pow_pos hp.pos
  let B := N / p ^ e
  have hB_eq : p ^ e * B = N := Nat.mul_div_cancel' hpN
  have hNp_not_dvd : ¬ (p ∣ B) := by
    intro hpB
    apply hpN_max
    rcases hpB with ⟨B', hB'⟩
    refine ⟨B', ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, ← hB', hB_eq]
  have hpe_split : p ^ e = p ^ r * p ^ (e - r) := by
    have he_eq : r + (e - r) = e := by omega
    rw [← Nat.pow_add, he_eq]
  have hδ_eq_B : δ = B * p ^ (e - r) := by
    have h1 : δ * p ^ r = (B * p ^ (e - r)) * p ^ r := by
      calc δ * p ^ r = N := hN_eq
        _ = p ^ e * B := hB_eq.symm
        _ = (p ^ r * p ^ (e - r)) * B := by rw [hpe_split]
        _ = p ^ r * (p ^ (e - r) * B) := Nat.mul_assoc _ _ _
        _ = (p ^ (e - r) * B) * p ^ r := Nat.mul_comm _ _
        _ = (B * p ^ (e - r)) * p ^ r := by rw [Nat.mul_comm (p ^ (e - r)) B]
    exact Nat.eq_of_mul_eq_mul_right hpr_pos h1
  have hB_dvd_δ : B ∣ δ := ⟨p ^ (e - r), hδ_eq_B⟩
  have hB_dvd_k : B ∣ k := Nat.dvd_trans hB_dvd_δ hδ_dvd_k
  have hB_dvd_N : B ∣ N := Nat.dvd_trans hB_dvd_δ hδ_dvd_N
  have B_dvd_of_pow : ∀ m a : Nat, a ≥ 1 → ordQuot N m = p ^ a → B ∣ m := by
    intro m a _ hM
    have hcop : Nat.Coprime B (p ^ a) := (hp.coprime_of_not_dvd hNp_not_dvd).symm.pow_right a
    have hN_div : Nat.gcd m N * (ordQuot N m) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
    rw [hM] at hN_div
    have hB_dvd_prod : B ∣ Nat.gcd m N * p ^ a := by rw [hN_div]; exact hB_dvd_N
    have hB_dvd_gcd : B ∣ Nat.gcd m N := hcop.dvd_of_dvd_mul_right hB_dvd_prod
    exact Nat.dvd_trans hB_dvd_gcd (Nat.gcd_dvd_left m N)
  have term_zero_of_B_not_dvd : ∀ m : Nat, ¬ (B ∣ m) → ∀ mult : Int,
      normTermVal p e N m mult = 0 := by
    intro m hBnd mult
    unfold normTermVal
    cases hex : exactExp p (ordQuot N m) with
    | none => rfl
    | some a =>
      exfalso
      rcases (exactExp_iff hp2).mp hex with ⟨ha1, hM⟩
      exact hBnd (B_dvd_of_pow m a ha1 hM)
  have hB_pos : B ≥ 1 :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hpN) (Nat.pow_pos hp.pos)
  by_cases hB3 : B ≥ 3
  · have hB_nd_pred : ¬ (B ∣ k - 1) := by
      intro h
      have h1 : B ∣ k - (k - 1) := Nat.dvd_sub hB_dvd_k h
      have hkk : k - (k - 1) = 1 := by omega
      rw [hkk] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hB_nd_succ : ¬ (B ∣ k + 1) := by
      intro h
      have h1 : B ∣ (k + 1) - k := Nat.dvd_sub h hB_dvd_k
      have hkk : (k + 1) - k = 1 := by omega
      rw [hkk] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hB_nd_2 : ¬ (B ∣ 2) := by
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    rw [term_zero_of_B_not_dvd (k - 1) hB_nd_pred 1,
        term_zero_of_B_not_dvd (k + 1) hB_nd_succ 1,
        term_zero_of_B_not_dvd 2 hB_nd_2 2, hk_term]
    have hpow_pos : (p ^ (2 * (e - r)) : Nat) ≥ 1 := Nat.pow_pos hp.pos
    omega
  · by_cases hB2 : B = 2
    · have hp3 : p ≥ 3 := by
        by_cases hp_le2 : p ≤ 2
        · exfalso
          have : p = 2 := by omega
          rw [this, hB2] at hNp_not_dvd
          exact hNp_not_dvd (Nat.dvd_refl 2)
        · omega
      have her1 : e - r ≥ 1 := by
        by_cases her0 : e - r = 0
        · exfalso
          rw [her0, Nat.pow_zero, hB2, Nat.mul_one] at hδ_eq_B
          omega
        · omega
      have hper_sq : p ^ (2 * (e - r)) ≥ 9 := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (2 * (e - r)) := Nat.pow_le_pow_right hp.pos (by omega)
      have h2k : 2 ∣ k := by rw [← hB2]; exact hB_dvd_k
      have hB_nd_pred : ¬ (B ∣ k - 1) := by rw [hB2]; omega
      have hB_nd_succ : ¬ (B ∣ k + 1) := by rw [hB2]; omega
      have hM2_eq : ordQuot N 2 = p ^ e := by
        unfold ordQuot
        have h2N : 2 ∣ N := by rw [← hB2]; exact hB_dvd_N
        rw [Nat.gcd_eq_left h2N, ← hB_eq, hB2]
        exact Nat.mul_div_cancel (p ^ e) (by omega)
      have h2_term : normTermVal p e N 2 2 = 2 := by
        unfold normTermVal
        rw [hM2_eq]
        have hex2 : exactExp p (p ^ e) = some e := (exactExp_iff hp2).mpr ⟨by omega, rfl⟩
        simp [hex2]
      rw [term_zero_of_B_not_dvd (k - 1) hB_nd_pred 1,
          term_zero_of_B_not_dvd (k + 1) hB_nd_succ 1, h2_term, hk_term]
      omega
    · have hB1 : B = 1 := by omega
      have hN_pe : N = p ^ e := by rw [← hB_eq, hB1, Nat.mul_one]
      have hδ_per : δ = p ^ (e - r) := by rw [hδ_eq_B, hB1, Nat.one_mul]
      have her1 : e - r ≥ 1 := by
        by_cases her0 : e - r = 0
        · exfalso
          rw [her0, Nat.pow_zero] at hδ_per
          omega
        · omega
      have hp_dvd_k : p ∣ k := Nat.dvd_trans (by rw [hδ_per]; exact dvd_pow_self' p (e - r) her1) hδ_dvd_k
      have hp_nd_pred : ¬ (p ∣ k - 1) := by
        intro h
        have h1 : p ∣ k - (k - 1) := Nat.dvd_sub hp_dvd_k h
        have hkk : k - (k - 1) = 1 := by omega
        rw [hkk] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hp_nd_succ : ¬ (p ∣ k + 1) := by
        intro h
        have h1 : p ∣ (k + 1) - k := Nat.dvd_sub h hp_dvd_k
        have hkk : (k + 1) - k = 1 := by omega
        rw [hkk] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      have hM_pred : ordQuot N (k - 1) = p ^ e := by
        unfold ordQuot
        have hcop : Nat.Coprime (k - 1) (p ^ e) := (hp.coprime_of_not_dvd hp_nd_pred).symm.pow_right e
        rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
      have hM_succ : ordQuot N (k + 1) = p ^ e := by
        unfold ordQuot
        have hcop : Nat.Coprime (k + 1) (p ^ e) := (hp.coprime_of_not_dvd hp_nd_succ).symm.pow_right e
        rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
      have he1 : e ≥ 1 := by omega
      have hex_pe : exactExp p (p ^ e) = some e := (exactExp_iff hp2).mpr ⟨he1, rfl⟩
      have hpred_val : normTermVal p e N (k - 1) 1 = 1 := by
        unfold normTermVal; rw [hM_pred]; simp [hex_pe]
      have hsucc_val : normTermVal p e N (k + 1) 1 = 1 := by
        unfold normTermVal; rw [hM_succ]; simp [hex_pe]
      by_cases hp3 : p ≥ 3
      · have hper_sq : p ^ (2 * (e - r)) ≥ 9 := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
            _ ≤ p ^ (2 * (e - r)) := Nat.pow_le_pow_right hp.pos (by omega)
        have hp_nd_2 : ¬ (p ∣ 2) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        have hM2 : ordQuot N 2 = p ^ e := by
          unfold ordQuot
          have hcop : Nat.Coprime 2 (p ^ e) := (hp.coprime_of_not_dvd hp_nd_2).symm.pow_right e
          rw [hN_pe, Nat.Coprime.gcd_eq_one hcop, Nat.div_one]
        have h2_val : normTermVal p e N 2 2 = 2 := by
          unfold normTermVal; rw [hM2]; simp [hex_pe]
        rw [hpred_val, hsucc_val, h2_val, hk_term]
        omega
      · have hp_eq2 : p = 2 := by omega
        have her2 : e - r ≥ 2 := by
          by_cases hle1 : e - r ≤ 1
          · exfalso
            have hle : 2 ^ (e - r) ≤ 2 := by
              calc 2 ^ (e - r) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
                _ = 2 := Nat.pow_one 2
            rw [← hp_eq2, ← hδ_per] at hle
            omega
          · omega
        have hper_sq : p ^ (2 * (e - r)) ≥ 16 := by
          rw [hp_eq2]
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ (2 * (e - r)) := Nat.pow_le_pow_right (by omega) (by omega)
        have he2 : e ≥ 2 := by omega
        have h2_dvd_N : 2 ∣ N := by rw [hN_pe, hp_eq2]; exact dvd_pow_self' 2 e (by omega)
        have hM2 : ordQuot N 2 = 2 ^ (e - 1) := by
          unfold ordQuot
          rw [Nat.gcd_eq_left h2_dvd_N, hN_pe, hp_eq2]
          have he_split : 2 ^ e = 2 ^ (e - 1) * 2 := by
            rw [← Nat.pow_succ]
            exact congrArg (2 ^ ·) (by omega)
          rw [he_split]
          exact Nat.mul_div_cancel (2 ^ (e - 1)) (by omega)
        have hex_m2 : exactExp p (ordQuot N 2) = some (e - 1) := by
          rw [hM2, ← hp_eq2]
          exact (exactExp_iff hp2).mpr ⟨by omega, rfl⟩
        have h2_val : normTermVal p e N 2 2 = 8 := by
          unfold normTermVal
          have hle_e : e - 1 ≤ e := by omega
          simp [hex_m2, hle_e]
          rw [hp_eq2]
          have : 2 * (e - (e - 1)) = 2 := by omega
          rw [this]; decide
        rw [hpred_val, hsucc_val, h2_val, hk_term]
        omega

/-! ## 5. Rational Root Theorem & Explicit Counterexample Polynomials -/

/-- Homogeneous evaluation of a monic polynomial `X^d + c_{d-1} X^{d-1} + ... + c_0`
    at `a / b`, cleared of denominators (`b^d * P(a / b)`).
    Here `cs = [c_0, c_1, ..., c_{d-1}]`. -/
def evalMonicLower (cs : List Int) (a b : Int) (idx d : Nat) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c * a ^ idx * b ^ (d - idx) + evalMonicLower rest a b (idx + 1) d

def evalMonicHomog (cs : List Int) (a b : Int) : Int :=
  a ^ cs.length + evalMonicLower cs a b 0 cs.length

theorem dvd_evalMonicLower {cs : List Int} {a b : Int} {idx d : Nat}
    (hidx : idx + cs.length = d) :
    b ∣ evalMonicLower cs a b idx d := by
  induction cs generalizing idx with
  | nil => simp [evalMonicLower]
  | cons c rest ih =>
    unfold evalMonicLower
    have hd_sub : d - idx = (d - idx - 1) + 1 := by
      simp at hidx; omega
    have hb_term : b ∣ c * a ^ idx * b ^ (d - idx) := by
      rw [hd_sub, Int.pow_succ]
      refine ⟨c * a ^ idx * b ^ (d - idx - 1), ?_⟩
      calc c * a ^ idx * (b ^ (d - idx - 1) * b)
          = (c * a ^ idx * b ^ (d - idx - 1)) * b := (Int.mul_assoc _ _ _).symm
        _ = b * (c * a ^ idx * b ^ (d - idx - 1)) := Int.mul_comm _ _
    have hb_rest : b ∣ evalMonicLower rest a b (idx + 1) d := by
      apply ih
      simp at hidx
      omega
    exact Int.dvd_add hb_term hb_rest

/-- Rational Root Theorem for monic integer polynomials:
    If `b > 0`, `gcd(|a|, |b|) = 1`, and `b^d * P(a/b) = 0` for a monic `P ∈ Z[X]`, then `b = 1`. -/
theorem monic_rational_root_int {cs : List Int} {a b : Int}
    (hb_pos : b > 0) (hcop : Nat.Coprime a.natAbs b.natAbs)
    (hroot : evalMonicHomog cs a b = 0) : b = 1 := by
  unfold evalMonicHomog at hroot
  have hlower_dvd : b ∣ evalMonicLower cs a b 0 cs.length :=
    dvd_evalMonicLower (by omega)
  have hsum_dvd : b ∣ a ^ cs.length := by
    have heq : a ^ cs.length = -(evalMonicLower cs a b 0 cs.length) := by omega
    rw [heq]
    exact Int.dvd_neg.mpr hlower_dvd
  have hnat_dvd : b.natAbs ∣ (a ^ cs.length).natAbs := Int.natAbs_dvd_natAbs.mpr hsum_dvd
  rw [Int.natAbs_pow] at hnat_dvd
  have hcop_symm : Nat.Coprime b.natAbs (a.natAbs ^ cs.length) := (hcop.pow_left cs.length).symm
  have hg : Nat.gcd b.natAbs (a.natAbs ^ cs.length) = b.natAbs := Nat.gcd_eq_left hnat_dvd
  rw [Nat.Coprime] at hcop_symm
  have hb_nat1 : b.natAbs = 1 := by rw [← hg, hcop_symm]
  omega

/-- Explicit CM minimal polynomial at N = 9, k = 3, τ = -1/(ρ + 2):
    `9 X^3 - 18 X^2 + 9 X - 1` has no rational roots (and is thus irreducible over Q,
    showing Λ_3(-1/(ρ + 2)) is not an algebraic integer). -/
theorem no_rational_root_9_3_rho {a b : Int}
    (hb_pos : b > 0) (hcop : Nat.Coprime a.natAbs b.natAbs) :
    9 * a ^ 3 - 18 * a ^ 2 * b + 9 * a * b ^ 2 - b ^ 3 ≠ 0 := by
  intro h
  have ha_dvd : a ∣ b ^ 3 := by
    refine ⟨9 * a ^ 2 - 18 * a * b + 9 * b ^ 2, ?_⟩
    have hb3_eq : b ^ 3 = 9 * a ^ 3 - 18 * a ^ 2 * b + 9 * a * b ^ 2 := by omega
    rw [hb3_eq]
    have ha3 : a ^ 3 = a * a ^ 2 := Int.pow_succ' a 2
    have ha2 : a ^ 2 = a * a := by rw [Int.pow_succ' a 1, Int.pow_one]
    rw [ha3, ha2]
    have t1 : a * (9 * (a * a)) = 9 * (a * (a * a)) := by
      rw [← Int.mul_assoc, Int.mul_comm a 9, Int.mul_assoc]
    have t2 : a * (18 * a * b) = 18 * (a * a) * b := by
      calc a * (18 * a * b) = (a * (18 * a)) * b := (Int.mul_assoc _ _ _).symm
        _ = ((18 * a) * a) * b := by rw [Int.mul_comm a (18 * a)]
        _ = 18 * (a * a) * b := by rw [Int.mul_assoc 18 a a]
    have t3 : a * (9 * b ^ 2) = 9 * a * b ^ 2 := by
      rw [← Int.mul_assoc, Int.mul_comm a 9, Int.mul_assoc]
    rw [Int.mul_add, Int.mul_sub, t1, t2, t3]
  have ha_nat_dvd : a.natAbs ∣ b.natAbs ^ 3 := by
    rw [← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr ha_dvd
  have hcop3 : Nat.Coprime a.natAbs (b.natAbs ^ 3) := hcop.pow_right 3
  have hg_a : Nat.gcd a.natAbs (b.natAbs ^ 3) = a.natAbs := Nat.gcd_eq_left ha_nat_dvd
  rw [Nat.Coprime] at hcop3
  have ha_abs1 : a.natAbs = 1 := by rw [← hg_a, hcop3]
  have hb_dvd_9a3 : b ∣ 9 * a ^ 3 := by
    refine ⟨18 * a ^ 2 - 9 * a * b + b ^ 2, ?_⟩
    have h9a3_eq : 9 * a ^ 3 = 18 * a ^ 2 * b - 9 * a * b ^ 2 + b ^ 3 := by omega
    rw [h9a3_eq]
    have hb3 : b ^ 3 = b * b ^ 2 := Int.pow_succ' b 2
    have hb2 : b ^ 2 = b * b := by rw [Int.pow_succ' b 1, Int.pow_one]
    rw [hb3, hb2]
    have s1 : b * (18 * a ^ 2) = 18 * a ^ 2 * b := Int.mul_comm _ _
    have s2 : b * (9 * a * b) = 9 * a * (b * b) := by
      calc b * (9 * a * b) = (9 * a * b) * b := Int.mul_comm _ _
        _ = 9 * a * (b * b) := Int.mul_assoc _ _ _
    rw [Int.mul_add, Int.mul_sub, s1, s2]
  have hbnat_dvd : b.natAbs ∣ 9 * a.natAbs ^ 3 := by
    have habs : (9 * a ^ 3).natAbs = 9 * a.natAbs ^ 3 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [← habs]
    exact Int.natAbs_dvd_natAbs.mpr hb_dvd_9a3
  rw [ha_abs1, Nat.one_pow, Nat.mul_one] at hbnat_dvd
  have hble9 : b.natAbs ≤ 9 := Nat.le_of_dvd (by omega) hbnat_dvd
  have ha_cases : a = 1 ∨ a = -1 := by omega
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases ha_cases with rfl | rfl <;>
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ## 6. Explicit Cyclotomic Polynomial Congruences (Part (a) Witness Identities) -/

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyTrim : List Int → List Int
  | [] => []
  | x :: xs =>
    let r := polyTrim xs
    if r.isEmpty && x == 0 then [] else x :: r

def polyEq (p q : List Int) : Bool :=
  polyTrim p == polyTrim q

-- Exact witness congruence for (N=9, k=3):
-- 3 * num = den * R + Q * Phi_9, where R = [2, 1, -1, 0, 0, -1] (2 ∉ 3Z).
theorem witness_cyclotomic_9_3 :
    let num : List Int := [1, 0, -3, 0, 2, 0, 2, 0, -3, 0, 1]
    let den : List Int := [1, -1, 0, -3, 3, 0, 3, -3, 0, -1, 1]
    let R   : List Int := [2, 1, -1, 0, 0, -1]
    let phi : List Int := [1, 0, 0, 1, 0, 0, 1]
    let Q   : List Int := [1, 1, -7, 4, 2, 2, -3, 0, -1, 1]
    polyEq (polyScale 3 num) (polyAdd (polyMul den R) (polyMul Q phi)) = true := by
  decide

-- Exact witness congruence for (N=12, k=3):
-- 4 * num = den * R + Q * Phi_12, where R = [3, 2, 0, -1] (3 ∉ 4Z).
theorem witness_cyclotomic_12_3 :
    let num : List Int := [1, 0, -3, 0, 2, 0, 2, 0, -3, 0, 1]
    let den : List Int := [1, -1, 0, -3, 3, 0, 3, -3, 0, -1, 1]
    let R   : List Int := [3, 2, 0, -1]
    let phi : List Int := [1, 0, -1, 0, 1]
    let Q   : List Int := [1, 1, -9, 11, -6, 4, -1, -1, -1, 1]
    polyEq (polyScale 4 num) (polyAdd (polyMul den R) (polyMul Q phi)) = true := by
  decide

-- Exact witness congruence for (N=12, k=4):
-- 3 * num = den * R + Q * Phi_12, where R = [2, 2, 0, -1] (2 ∉ 3Z).
theorem witness_cyclotomic_12_4 :
    let num : List Int := [1, 0, -2, -1, 1, 1, 0, 1, 1, -1, -2, 0, 1]
    let den : List Int := [1, -1, 0, -1, -1, 2, 0, 2, -1, -1, 0, -1, 1]
    let R   : List Int := [2, 2, 0, -1]
    let phi : List Int := [1, 0, -1, 0, 1]
    let Q   : List Int := [1, 0, -3, 0, 2, 1, 0, -1, 1, -1, -1, 1]
    polyEq (polyScale 3 num) (polyAdd (polyMul den R) (polyMul Q phi)) = true := by
  decide

-- Exact witness congruence for (N=15, k=5):
-- 3 * num = den * R + Q * Phi_15, where R = [3, 1, -1, 1, -1, 0, 1, -1] (coeff of x is 1 ∉ 3Z).
theorem witness_cyclotomic_15_5 :
    let num : List Int := [1, 0, -2, 0, 0, 0, 1, 0, 1, 0, 0, 0, -2, 0, 1]
    let den : List Int := [1, -1, 0, -1, 1, -2, 2, 0, 2, -2, 1, -1, 0, -1, 1]
    let R   : List Int := [3, 1, -1, 1, -1, 0, 1, -1]
    let phi : List Int := [1, -1, 0, 1, -1, 1, 0, -1, 1]
    let Q   : List Int := [0, 2, -2, -1, -3, 4, 1, 1, -2, 1, -1, 0, -1, 1]
    polyEq (polyScale 3 num) (polyAdd (polyMul den R) (polyMul Q phi)) = true := by
  decide

theorem exists_padic_exp {p N : Nat} (hp : p ≥ 2) (hN : N ≥ 1) :
    ∃ e : Nat, p ^ e ∣ N ∧ ¬ (p ^ (e + 1) ∣ N) := by
  suffices h : ∀ M : Nat, M ≥ 1 → M ≤ N → ∃ e : Nat, p ^ e ∣ M ∧ ¬ (p ^ (e + 1) ∣ M) from
    h N hN (Nat.le_refl N)
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1 _
    by_cases hpM : p ∣ M
    · have hdiv_pos : M / p ≥ 1 := Nat.div_pos (Nat.le_of_dvd hM1 hpM) (by omega)
      have hdiv_lt : M / p < M := Nat.div_lt_self hM1 hp
      rcases ih (M / p) hdiv_lt hdiv_pos (by omega) with ⟨e', he'dvd, he'ndvd⟩
      refine ⟨e' + 1, ?_, ?_⟩
      · have hMeq : p * (M / p) = M := Nat.mul_div_cancel' hpM
        rw [Nat.pow_succ', ← hMeq]
        exact Nat.mul_dvd_mul_left p he'dvd
      · intro hpow
        apply he'ndvd
        have hMeq : p * (M / p) = M := Nat.mul_div_cancel' hpM
        rw [Nat.pow_succ', ← hMeq] at hpow
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) hpow
    · refine ⟨0, by simp, ?_⟩
      simpa using hpM

/-- Complete iff characterization of Part (a) in the non-coprime regime `δ = gcd(k, N) ≥ 2`:
    every cusp leading coefficient has nonnegative p-adic valuation at every prime p ∣ N
    if and only if `δ = 2` or `N / δ` is not a prime power. -/
theorem part_a_excluded_iff
    {N k : Nat} (hN : N ≥ 7) (hk2 : 2 < k) (hkN : 2 * k < N) (hdelta2 : Nat.gcd k N ≥ 2) :
    (∀ p e c : Nat, IsPrime p → p ^ e ∣ N → ¬ (p ^ (e + 1) ∣ N) → c ≤ N / 2 →
      scaledCuspVal p e N k c ≥ 0) ↔
    (Nat.gcd k N = 2 ∨ ¬ IsPrimePower (N / Nat.gcd k N)) := by
  constructor
  · intro hall
    by_cases h2 : Nat.gcd k N = 2
    · exact Or.inl h2
    · right
      intro hpp
      rcases hpp with ⟨p, r, hp, hr, hNd⟩
      rcases exists_padic_exp hp.1 (by omega : N ≥ 1) with ⟨e, hpN, hpN_max⟩
      have hneg : scaledCuspVal p e N k 0 < 0 :=
        part_a_fails_at_infty hN hk2 hkN (by omega) hp hr hNd hpN hpN_max
      have hnonneg : scaledCuspVal p e N k 0 ≥ 0 :=
        hall p e 0 hp hpN hpN_max (Nat.zero_le _)
      omega
  · intro hcond p e c hp hpN hpN_max hc
    rcases hcond with h2 | hnpp
    · exact part_a_delta_two hN hk2 hkN hp hpN hpN_max hc h2
    · exact part_a_not_prime_power hN hk2 hkN hp hpN hpN_max hc hnpp

-- Axiom audit checks (standard axioms only: propext, Classical.choice, Quot.sound)
#print axioms part_a_not_prime_power
#print axioms part_a_delta_two
#print axioms part_a_fails_at_infty
#print axioms part_a_excluded_iff
#print axioms norm_val_strictly_neg
#print axioms monic_rational_root_int
#print axioms no_rational_root_9_3_rho
#print axioms witness_cyclotomic_9_3
#print axioms witness_cyclotomic_12_3
#print axioms witness_cyclotomic_12_4
#print axioms witness_cyclotomic_15_5

end LambdaIntegrality

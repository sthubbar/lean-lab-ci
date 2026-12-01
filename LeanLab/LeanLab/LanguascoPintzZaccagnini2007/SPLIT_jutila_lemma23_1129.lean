import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
Lemma-2 and Lemma-3 of Jutila 1977, Math. Scand. 41, pages 48 and 49, PROVED, with the algebra of
Lemma-1. They are the
elementary input of the evaluation of the bilinear form of display 3.7 on pages 52 and 53, the
step that `leaf_jutila_bilinear_p54_1129` leaves open: Lemma-2 expands `ψ_r ψ_{r'}(m)` as a
divisor sum of `h(d; r, r')`, and Lemma-3 evaluates `∑_d h(d; r, r') d⁻¹` and bounds
`∑_d |h(d; r, r')|`. The file also proves the two algebraic facts in the proof of Lemma-1, page 48,
in coefficient form: `jutPsi_mul1129`, `jutPsi_expand1129` and display 2.3 as
`jutila_lemma1_coeff1129`; they are input for a later split of `leaf_jutila_mellin211_1129`.
No open step is stated in this file.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- Euler product identity behind Lemma-2 and Lemma-3 of Jutila 1977 pages 48 and 49: for
`n ≥ 1`, `∑_{d ∣ n, d squarefree} ∏_{p ∣ d} c(p) = ∏_{p ∣ n} (1 + c(p))`. PROVED from the Mathlib
identity for squarefree `n`, applied to the product of the primes of `n`. -/
theorem jut_sum_sqfree_div1129 (c : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) =
      ∏ p ∈ n.primeFactors, (1 + c p) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ∏ p ∈ n.primeFactors, p := ⟨_, rfl⟩
  have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hmpf : m.primeFactors = n.primeFactors := by rw [hm]; exact Nat.primeFactors_prod hprime
  have hmdvd : m ∣ n := by rw [hm]; exact Nat.prod_primeFactors_dvd n
  have hm0 : m ≠ 0 := fun h => hn (by rw [h] at hmdvd; exact Nat.eq_zero_of_zero_dvd hmdvd)
  have hmsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h1 : p ∣ m := Dvd.dvd.trans (Dvd.intro _ rfl) hpp
    have hpm : p ∈ n.primeFactors := by rw [← hmpf]; exact Nat.mem_primeFactors.mpr ⟨hp, h1, hm0⟩
    rw [hm, ← Finset.mul_prod_erase _ _ hpm] at hpp
    have h2 : p ∣ ∏ x ∈ n.primeFactors.erase p, x := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h2
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact (Finset.ne_of_mem_erase hq) this.symm
  have hsub : m.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn hmdvd
  rw [← Finset.sum_subset hsub]
  · have key := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors
      c).prodPrimeFactors_one_add_of_squarefree hmsq
    have hprod : ∏ p ∈ m.primeFactors, (1 + c p) =
        ∏ p ∈ m.primeFactors, (1 + ArithmeticFunction.prodPrimeFactors c p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors,
        Finset.prod_singleton]
    rw [← hmpf, hprod, key]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => hm0 (by rw [h] at hdm; exact Nat.eq_zero_of_zero_dvd hdm)
    rw [ArithmeticFunction.prodPrimeFactors_apply hd0]
    simp [hmsq.squarefree_of_dvd hdm]
  · intro d hd hd'
    by_cases hsq : Squarefree d
    · exfalso
      apply hd'
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq, hm]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdn hn)
    · simp [hsq]

/-- Jutila 1977 page 48, Lemma-2: the coefficient of `p^(-s)` in the Euler factor at `p` of the
series defining `h(d; r, r')`. It is `f²(p) - 1` for `p ∣ (r, r')`, `f(p) - 1` for `p ∣ r r'` with
`p ∤ (r, r')`, and `0` for `p ∤ r r'`; `g p` stands for `f(p)`. -/
noncomputable def jutHc1129 (g : ℕ → ℝ) (r r' p : ℕ) : ℝ :=
  if p ∣ r then (if p ∣ r' then g p ^ 2 - 1 else g p - 1) else (if p ∣ r' then g p - 1 else 0)

/-- Jutila 1977 page 48, Lemma-2: the numbers `h(d; r, r')` defined by
`∏_{p ∣ r r', p ∤ (r, r')} (1 + (f(p) - 1) p^(-s)) ∏_{p ∣ (r, r')} (1 + (f²(p) - 1) p^(-s)) =
∑_d h(d; r, r') d^(-s)`. So `h` is supported on squarefree `d` and is the product of the
coefficients over the primes of `d`. -/
noncomputable def jutH1129 (g : ℕ → ℝ) (r r' d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, jutHc1129 g r r' p else 0

/-- Bookkeeping for Lemma-2: `∏_{p ∣ n, p ∣ r} g(p) = ∏_{p ∣ (r, n)} g(p)`. PROVED. -/
theorem jut_gcd_prod1129 (g : ℕ → ℝ) (r n : ℕ) (hr : r ≠ 0) (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (if p ∣ r then g p else 1) = ∏ p ∈ (Nat.gcd r n).primeFactors, g p := by
  classical
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hpn, hn0⟩, hpr⟩
    exact ⟨hp, Nat.dvd_gcd hpr hpn, Nat.gcd_ne_zero_left hr⟩
  · rintro ⟨hp, hpg, -⟩
    exact ⟨⟨hp, hpg.trans (Nat.gcd_dvd_right r n), hn0⟩, hpg.trans (Nat.gcd_dvd_left r n)⟩

/-- Jutila 1977 page 48, Lemma-2: `f_r f_{r'}(n) = ∑_{d ∣ n} h(d; r, r')`, where
`f_r(n) = f((r, n))` as in display 1.2 and `f` is multiplicative, so that for squarefree `r`
`f((r, n)) = ∏_{p ∣ (r, n)} f(p)`; `g p` stands for `f(p)`. PROVED. -/
theorem jutila_lemma2_1129 (g : ℕ → ℝ) (r r' n : ℕ) (hr : r ≠ 0) (hr' : r' ≠ 0) (hn : n ≠ 0) :
    (∏ p ∈ (Nat.gcd r n).primeFactors, g p) * (∏ p ∈ (Nat.gcd r' n).primeFactors, g p) =
      ∑ d ∈ n.divisors, jutH1129 g r r' d := by
  unfold jutH1129
  rw [jut_sum_sqfree_div1129 _ n hn, ← jut_gcd_prod1129 g r n hr hn, ← jut_gcd_prod1129 g r' n hr' hn,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold jutHc1129
  split_ifs <;> ring

/-- For squarefree `r`, `φ(r) = ∏_{p ∣ r} (p - 1)`, from Mathlib. PROVED. -/
theorem jut_totient_sqfree1129 (r : ℕ) (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_eq_div_primeFactors_mul r
  rw [Nat.prod_primeFactors_of_squarefree hr, Nat.div_self (Nat.pos_of_ne_zero hr.ne_zero),
    one_mul] at h
  rw [h, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

/-- Jutila 1977 page 49, Lemma-3, first statement, with `f = μ φ`, that is `f(p) = 1 - p`:
`∑_d h(d; r, r') d⁻¹ = δ_{r, r'} φ(r)` for squarefree `r, r'`. The sum over `d ∣ r r'` covers the
support of `h`, see `jutH_support1129`. PROVED. -/
theorem jutila_lemma3_sum1129 (r r' : ℕ) (hr : Squarefree r) (hr' : Squarefree r') :
    ∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d =
      if r = r' then (Nat.totient r : ℝ) else 0 := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hr'0 : r' ≠ 0 := hr'.ne_zero
  have hterm : ∀ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d =
      if Squarefree d then
        ∏ p ∈ d.primeFactors, (jutHc1129 (fun p => 1 - (p : ℝ)) r r' p / p) else 0 := by
    intro d _
    unfold jutH1129
    by_cases hsq : Squarefree d
    · have hd : ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) = d := by
        rw [Nat.prod_primeFactors_of_squarefree hsq]
      rw [Nat.cast_prod] at hd
      simp only [hsq, ite_true]
      rw [Finset.prod_div_distrib, hd]
    · simp [hsq]
  rw [Finset.sum_congr rfl hterm, jut_sum_sqfree_div1129 _ (r * r') (mul_ne_zero hr0 hr'0)]
  have hfac : ∀ p ∈ (r * r').primeFactors,
      1 + jutHc1129 (fun p => 1 - (p : ℝ)) r r' p / p =
        if p ∣ r ∧ p ∣ r' then (p : ℝ) - 1 else 0 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have hdv : p ∣ r ∨ p ∣ r' := (Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)
    unfold jutHc1129
    by_cases h1 : p ∣ r <;> by_cases h2 : p ∣ r'
    · simp only [h1, h2, and_self, ite_true]; field_simp; ring
    · simp only [h1, h2, and_false, ite_true, ite_false]; field_simp; ring
    · simp only [h1, h2, false_and, ite_true, ite_false]; field_simp; ring
    · exact absurd hdv (by tauto)
  rw [Finset.prod_congr rfl hfac]
  by_cases h : r = r'
  · subst h
    simp only [ite_true]
    rw [Nat.primeFactors_mul hr0 hr0, Finset.union_self, jut_totient_sqfree1129 r hr]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := Nat.dvd_of_mem_primeFactors hp
    simp [this]
  · simp only [h, ite_false]
    have hex : ∃ p ∈ (r * r').primeFactors, ¬ (p ∣ r ∧ p ∣ r') := by
      by_contra hcon
      push_neg at hcon
      apply h
      have hpf : r.primeFactors = r'.primeFactors := by
        ext p
        constructor
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h1 : p ∈ (r * r').primeFactors := Nat.mem_primeFactors.mpr
            ⟨hpp, (Nat.dvd_of_mem_primeFactors hp).mul_right r', mul_ne_zero hr0 hr'0⟩
          exact Nat.mem_primeFactors.mpr ⟨hpp, (hcon p h1).2, hr'0⟩
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h1 : p ∈ (r * r').primeFactors := Nat.mem_primeFactors.mpr
            ⟨hpp, (Nat.dvd_of_mem_primeFactors hp).mul_left r, mul_ne_zero hr0 hr'0⟩
          exact Nat.mem_primeFactors.mpr ⟨hpp, (hcon p h1).1, hr0⟩
      rw [← Nat.prod_primeFactors_of_squarefree hr, ← Nat.prod_primeFactors_of_squarefree hr', hpf]
    obtain ⟨p, hp, hnot⟩ := hex
    exact Finset.prod_eq_zero hp (by simp [hnot])

/-- Jutila 1977 page 50, Lemma-6: for squarefree `r` the Selberg pseudocharacter
`ψ_r(n) = μ((r, n)) φ((r, n))` is `∏_{p ∣ (r, n)} (1 - p)`, the form `f_r(n)` of Lemma-2 with
`f(p) = 1 - p`. PROVED. -/
theorem jutPsi_eq_prod1129 (r n : ℕ) (hr : Squarefree r) :
    jutPsi1129 r n = ∏ p ∈ (Nat.gcd r n).primeFactors, (1 - (p : ℝ)) := by
  unfold jutPsi1129
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = Nat.gcd r n := ⟨_, rfl⟩
  rw [← hmdef]
  have hm : Squarefree m := by rw [hmdef]; exact hr.squarefree_of_dvd (Nat.gcd_dvd_left r n)
  have hμ : ArithmeticFunction.moebius m = ∏ p ∈ m.primeFactors, (-1 : ℤ) := by
    have h := ArithmeticFunction.IsMultiplicative.map_prod_of_prime
      ArithmeticFunction.isMultiplicative_moebius m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hm] at h
    rw [h]
    exact Finset.prod_congr rfl fun p hp =>
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)
  rw [hμ, jut_totient_sqfree1129 m hm]
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by ring

/-- Jutila 1977 page 49, Lemma-3, second statement, with `f = μ φ`:
`∑_d |h(d; r, r')| ≤ ∏_{p ∣ r} (p + 1) ∏_{p ∣ r'} (p + 1)` for squarefree `r, r'`. PROVED. -/
theorem jutila_lemma3_abs1129 (r r' : ℕ) (hr : Squarefree r) (hr' : Squarefree r') :
    ∑ d ∈ (r * r').divisors, |jutH1129 (fun p => 1 - (p : ℝ)) r r' d| ≤
      (∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) * ∏ p ∈ r'.primeFactors, ((p : ℝ) + 1) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hr'0 : r' ≠ 0 := hr'.ne_zero
  have hrr : r * r' ≠ 0 := mul_ne_zero hr0 hr'0
  have hterm : ∀ d ∈ (r * r').divisors, |jutH1129 (fun p => 1 - (p : ℝ)) r r' d| =
      if Squarefree d then
        ∏ p ∈ d.primeFactors, |jutHc1129 (fun p => 1 - (p : ℝ)) r r' p| else 0 := by
    intro d _
    unfold jutH1129
    by_cases hsq : Squarefree d
    · simp only [hsq, ite_true]
      exact Finset.abs_prod _ _
    · simp [hsq]
  rw [Finset.sum_congr rfl hterm, jut_sum_sqfree_div1129 _ (r * r') hrr]
  have h1 := jut_gcd_prod1129 (fun p => (p : ℝ) + 1) r (r * r') hr0 hrr
  have h2 := jut_gcd_prod1129 (fun p => (p : ℝ) + 1) r' (r * r') hr'0 hrr
  rw [Nat.gcd_mul_right_right] at h1
  rw [Nat.gcd_mul_left_right] at h2
  rw [← h1, ← h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  unfold jutHc1129
  by_cases h1 : p ∣ r <;> by_cases h2 : p ∣ r'
  · simp only [h1, h2, ite_true]
    have e : (1 - (p : ℝ)) ^ 2 - 1 = (p : ℝ) * ((p : ℝ) - 2) := by ring
    rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  · simp only [h1, h2, ite_true, ite_false]
    have e : (1 - (p : ℝ)) - 1 = -(p : ℝ) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · simp only [h1, h2, ite_true, ite_false]
    have e : (1 - (p : ℝ)) - 1 = -(p : ℝ) := by ring
    rw [e, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · simp [h1, h2]

/-- The support of `h(d; r, r')`: it vanishes unless `d ∣ r r'`. So the sums over `d ∣ r r'` in
the two statements of Lemma-3 are the sums over all `d`. PROVED. -/
theorem jutH_support1129 (g : ℕ → ℝ) (r r' d : ℕ) (hrr : r * r' ≠ 0) (hd : ¬ d ∣ r * r') :
    jutH1129 g r r' d = 0 := by
  unfold jutH1129
  by_cases hsq : Squarefree d
  · simp only [hsq, ite_true]
    have hex : ∃ p ∈ d.primeFactors, ¬ p ∣ r * r' := by
      by_contra hcon
      push_neg at hcon
      apply hd
      have hsub : d.primeFactors ⊆ (r * r').primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hcon p hp, hrr⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
    obtain ⟨p, hp, hnd⟩ := hex
    refine Finset.prod_eq_zero hp ?_
    unfold jutHc1129
    have h1 : ¬ p ∣ r := fun h => hnd (h.mul_right r')
    have h2 : ¬ p ∣ r' := fun h => hnd (h.mul_left r)
    simp [h1, h2]
  · simp [hsq]

/-- Lemma-2 for the pseudocharacters of Lemma-6: for squarefree `r, r'` and `n ≥ 1`,
`ψ_r(n) ψ_{r'}(n) = ∑_{d ∣ n} h(d; r, r')` with `f = μ φ`. PROVED. -/
theorem jutila_lemma2_psi1129 (r r' n : ℕ) (hr : Squarefree r) (hr' : Squarefree r')
    (hn : n ≠ 0) :
    jutPsi1129 r n * jutPsi1129 r' n =
      ∑ d ∈ n.divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d := by
  rw [jutPsi_eq_prod1129 r n hr, jutPsi_eq_prod1129 r' n hr']
  exact jutila_lemma2_1129 (fun p => 1 - (p : ℝ)) r r' n hr.ne_zero hr'.ne_zero hn

/-- Jutila 1977 page 48, proof of Lemma-1, the relation `f_r(nd) = f_r(d) f_t(n)` with
`t = r / (r, d)`, "since r is square-free and f is multiplicative", for `f = μ φ`:
`ψ_r(d e) = ψ_r(d) ψ_t(e)`. PROVED. -/
theorem jutPsi_mul1129 (r d e : ℕ) (hr : Squarefree r) :
    jutPsi1129 r (d * e) = jutPsi1129 r d * jutPsi1129 (r / Nat.gcd r d) e := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Nat.gcd r d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = r / g := ⟨_, rfl⟩
  have hgr : g ∣ r := by rw [hg]; exact Nat.gcd_dvd_left r d
  have hgd : g ∣ d := by rw [hg]; exact Nat.gcd_dvd_right r d
  have hrgt : r = g * t := by rw [ht]; exact (Nat.mul_div_cancel' hgr).symm
  have htr : t ∣ r := Dvd.intro_left g hrgt.symm
  have ht0 : t ≠ 0 := fun h => hr0 (by rw [hrgt, h, mul_zero])
  have htsq : Squarefree t := hr.squarefree_of_dvd htr
  rw [← hg, ← ht, jutPsi_eq_prod1129 r (d * e) hr, jutPsi_eq_prod1129 r d hr,
    jutPsi_eq_prod1129 t e htsq, ← hg]
  have hdisj : Disjoint g.primeFactors (Nat.gcd t e).primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpp := Nat.prime_of_mem_primeFactors hp1
    have h1 : p ∣ g := Nat.dvd_of_mem_primeFactors hp1
    have h2 : p ∣ t := (Nat.dvd_of_mem_primeFactors hp2).trans (Nat.gcd_dvd_left t e)
    have h3 : p * p ∣ r := by rw [hrgt]; exact Nat.mul_dvd_mul h1 h2
    exact (Nat.squarefree_iff_prime_squarefree.mp hr) p hpp h3
  rw [← Finset.prod_union hdisj]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpg, -⟩
    have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_left r (d * e))
    have hpde : p ∣ d * e := hpg.trans (Nat.gcd_dvd_right r (d * e))
    by_cases hpd : p ∣ d
    · left
      refine ⟨hp, ?_, ?_⟩
      · rw [hg]; exact Nat.dvd_gcd hpr hpd
      · rw [hg]; exact Nat.gcd_ne_zero_left hr0
    · right
      have hpe : p ∣ e := ((Nat.Prime.dvd_mul hp).mp hpde).resolve_left hpd
      have hpt : p ∣ t := by
        rw [hrgt] at hpr
        exact ((Nat.Prime.dvd_mul hp).mp hpr).resolve_left fun h => hpd (h.trans hgd)
      exact ⟨hp, Nat.dvd_gcd hpt hpe, Nat.gcd_ne_zero_left ht0⟩
  · rintro (⟨hp, hpg, -⟩ | ⟨hp, hpg, -⟩)
    · refine ⟨hp, Nat.dvd_gcd (hpg.trans hgr) ((hpg.trans hgd).mul_right e), ?_⟩
      exact Nat.gcd_ne_zero_left hr0
    · refine ⟨hp, Nat.dvd_gcd ((hpg.trans (Nat.gcd_dvd_left t e)).trans htr)
        ((hpg.trans (Nat.gcd_dvd_right t e)).mul_left d), ?_⟩
      exact Nat.gcd_ne_zero_left hr0

/-- Jutila 1977 page 48, proof of Lemma-1, the Euler product for the generating function of
`χ(n) f_t(n)`, in coefficient form and for `f = μ φ`, where `f(p) - 1 = -p`: for squarefree `t`
and `m ≥ 1`, `ψ_t(m) = ∑_{e ∣ m, e squarefree} ∏_{p ∣ e} c(p)` with `c(p) = -p` for `p ∣ t` and
`c(p) = 0` otherwise. With the relation `jutPsi_mul1129` this gives display 2.2. PROVED. -/
theorem jutPsi_expand1129 (t m : ℕ) (ht : Squarefree t) (hm : m ≠ 0) :
    jutPsi1129 t m = ∑ e ∈ m.divisors,
      (if Squarefree e then ∏ p ∈ e.primeFactors, (if p ∣ t then -(p : ℝ) else 0) else 0) := by
  rw [jut_sum_sqfree_div1129 _ m hm, jutPsi_eq_prod1129 t m ht,
    ← jut_gcd_prod1129 (fun p => 1 - (p : ℝ)) t m ht.ne_zero hm]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- Jutila 1977 page 48, display 2.3 in coefficient form, for `f = μ φ`: for squarefree `r` and
any weights `ξ_d`, `(∑_{d ∣ n} ξ_d) ψ_r(n) = ∑_{d ∣ n} ξ_d ψ_r(d) ψ_{r/(r,d)}(n/d)`. This is the
coefficient of `χ(n) n^(-s)` on the two sides of display 2.2 before the Euler product is
inserted. PROVED. -/
theorem jutila_lemma1_coeff1129 (ξ : ℕ → ℝ) (r n : ℕ) (hr : Squarefree r) :
    (∑ d ∈ n.divisors, ξ d) * jutPsi1129 r n =
      ∑ d ∈ n.divisors, ξ d * (jutPsi1129 r d * jutPsi1129 (r / Nat.gcd r d) (n / d)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← jutPsi_mul1129 r d (n / d) hr, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jut_sum_sqfree_div1129
#print axioms LeanLab.LPZ2007.jut_gcd_prod1129
#print axioms LeanLab.LPZ2007.jutila_lemma2_1129
#print axioms LeanLab.LPZ2007.jut_totient_sqfree1129
#print axioms LeanLab.LPZ2007.jutila_lemma3_sum1129
#print axioms LeanLab.LPZ2007.jutPsi_eq_prod1129
#print axioms LeanLab.LPZ2007.jutila_lemma3_abs1129
#print axioms LeanLab.LPZ2007.jutH_support1129
#print axioms LeanLab.LPZ2007.jutila_lemma2_psi1129
#print axioms LeanLab.LPZ2007.jutPsi_mul1129
#print axioms LeanLab.LPZ2007.jutPsi_expand1129
#print axioms LeanLab.LPZ2007.jutila_lemma1_coeff1129

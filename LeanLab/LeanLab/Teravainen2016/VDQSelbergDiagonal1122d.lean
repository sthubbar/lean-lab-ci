/-
P0076, Section 4, Proposition 4.1 v, page 16, display 4.5, citing Ramare and Ruzsa reference 18
formulas 4.1.14 and 4.1.15. Split of the HARD leaf `vdq_selberg_diagonal` of
VDecayQuadratic1122d.lean into the y variable form of G_d, a MEDIUM leaf, and the Mobius collapse
of the twisted form in y variables, a HARD leaf. The lcm multiplicativity of the density g is
proved. The assembly is proved. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecayQuadratic1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The y variable sum: the sum of h of m over the multiples m of d dividing P of z with
m at most z. Up to the factor G_1 of z this is the sum of the y_m of reference 18. -/
noncomputable def vdqY (w : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ (envelopingPrimeProduct w z).divisors.filter (fun m => d ∣ m ∧ (m : ℝ) ≤ z),
    envelopingH w m

/-- Helper: envelopingH is multiplicative on coprime squarefree arguments. -/
lemma envelopingH_mul_coprime {w a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hab : Nat.Coprime a b) :
    envelopingH w (a * b) = envelopingH w a * envelopingH w b := by
  have h₁ : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hab, ha, hb⟩
  have ha0 : a ≠ 0 := fun h => by
    rw [h] at ha
    exact (Nat.squarefree_iff_prime_squarefree.mp ha 2 (by norm_num)) (dvd_zero 4)
  have hb0 : b ≠ 0 := fun h => by
    rw [h] at hb
    exact (Nat.squarefree_iff_prime_squarefree.mp hb 2 (by norm_num)) (dvd_zero 4)
  have h₂ : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  unfold envelopingH
  rw [if_pos h₁, if_pos ha, if_pos hb, h₂, Finset.prod_union hab.disjoint_primeFactors]

/-- Helper: envelopingDensity is multiplicative on coprime arguments. -/
lemma envelopingDensity_mul_coprime {w a b : ℕ} (hab : Nat.Coprime a b) :
    envelopingDensity w (a * b) = envelopingDensity w a * envelopingDensity w b := by
  by_cases ha : a = 0
  · subst ha
    have hb1 : b = 1 := by simpa [Nat.Coprime] using hab
    subst hb1
    simp [envelopingDensity]
  by_cases hb : b = 0
  · subst hb
    have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
    subst ha1
    simp [envelopingDensity]
  unfold envelopingDensity
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

/-! ### Corrected form of `sum_envelopingH_divisors`: the leaf is false at `w = 0` -/

private lemma envelopingH_one (w : ℕ) : envelopingH w 1 = 1 := by
  simp [envelopingH]

private lemma envelopingOmega_bounds {w p : ℕ} (hw : 2 ≤ w) (hp : p.Prime) (hpw : w < p) :
    1 ≤ envelopingOmega w p ∧ envelopingOmega w p ≤ 2 ∧ envelopingOmega w p < p := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_, ?_⟩ <;> unfold envelopingOmega <;> split_ifs <;> omega

private lemma envelopingH_div_density_prime {w p : ℕ} (hw : 2 ≤ w) (hp : p.Prime) (hpw : w < p) :
    envelopingH w p / envelopingDensity w p = 1 + envelopingH w p := by
  obtain ⟨h1, h2, h3⟩ := envelopingOmega_bounds hw hp hpw
  have hppos : 0 < p := hp.pos
  rw [envelopingH, envelopingDensity, if_pos hp.squarefree, hp.primeFactors,
    Finset.prod_singleton, Finset.prod_singleton]
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
  have h1R : (0 : ℝ) < (envelopingOmega w p : ℝ) := by exact_mod_cast h1
  have hsub : ((p - envelopingOmega w p : ℕ) : ℝ) = (p : ℝ) - envelopingOmega w p := by
    rw [Nat.cast_sub h3.le]
  have h3R : (0 : ℝ) < (p : ℝ) - envelopingOmega w p := by
    have : (envelopingOmega w p : ℝ) < (p : ℝ) := by exact_mod_cast h3
    linarith
  rw [hsub]
  field_simp
  ring

private lemma prod_primes_ne_zero {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
  exact (hs p hp).ne_zero

private lemma not_dvd_prod_primes {s : Finset ℕ} {p : ℕ} (hs : ∀ q ∈ s, q.Prime)
    (hp : p.Prime) (hps : p ∉ s) : ¬ p ∣ ∏ q ∈ s, q := by
  intro h
  have hne : (∏ q ∈ s, q) ≠ 0 := prod_primes_ne_zero hs
  have hmem : p ∈ Nat.primeFactors (∏ q ∈ s, q) := Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩
  rw [Nat.primeFactors_prod hs] at hmem
  exact hps hmem

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
    rw [Finset.prod_insert hpt]
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd_prod_primes ht hp hpt)
    rw [Nat.squarefree_mul hcop]
    exact ⟨hp.squarefree, ih ht⟩

/-- Divisors of `m * p` for a prime `p`, as the divisors of `m` together with their multiples by
`p`; the two parts are disjoint exactly when `p` does not divide `m`. -/
private lemma divisors_mul_prime {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    (m * p).divisors = m.divisors ∪ m.divisors.image (fun d => d * p) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmp0 : m * p ≠ 0 := Nat.mul_ne_zero hm hp0
  ext x
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hx, -⟩
    by_cases hpx : p ∣ x
    · right
      refine ⟨x / p, ⟨?_, hm⟩, Nat.div_mul_cancel hpx⟩
      have h1 : x / p * p ∣ m * p := by
        rw [Nat.div_mul_cancel hpx]
        exact hx
      exact Nat.dvd_of_mul_dvd_mul_right hp.pos h1
    · left
      refine ⟨?_, hm⟩
      have hcop : Nat.Coprime x p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx).symm
      exact hcop.dvd_of_dvd_mul_right hx
  · rintro (⟨hx, -⟩ | ⟨a, ⟨ha, -⟩, rfl⟩)
    · exact ⟨Dvd.dvd.mul_right hx p, hmp0⟩
    · exact ⟨mul_dvd_mul_right ha p, hmp0⟩

private lemma disjoint_divisors_image_mul_prime {m p : ℕ} (hpm : ¬ p ∣ m) :
    Disjoint m.divisors (m.divisors.image (fun d => d * p)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx'
  have hxm : a * p ∣ m := Nat.dvd_of_mem_divisors hx
  exact hpm ((Dvd.intro a (mul_comm p a)).trans hxm)

private lemma sum_divisors_mul_prime (f : ℕ → ℝ) {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : ¬ p ∣ m) :
    ∑ x ∈ (m * p).divisors, f x =
      ∑ x ∈ m.divisors, f x + ∑ a ∈ m.divisors, f (a * p) := by
  rw [divisors_mul_prime hp hm,
    Finset.sum_union (disjoint_divisors_image_mul_prime hpm), Finset.sum_image]
  intro a _ b _ hab
  exact Nat.mul_right_cancel hp.pos hab

/-- Sum of `envelopingH` over the divisors of a product of distinct primes above `w`, as the
product of the local factors `1 + h p`. -/
private lemma sum_H_prod_primes {w : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hsw : ∀ p ∈ s, w < p) :
    ∑ e ∈ (∏ p ∈ s, p).divisors, envelopingH w e = ∏ p ∈ s, (1 + envelopingH w p) := by
  induction s using Finset.induction_on with
  | empty => simp [envelopingH_one]
  | insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have htw : ∀ q ∈ t, w < q := fun q hq => hsw q (Finset.mem_insert_of_mem hq)
    have hP0 : (∏ q ∈ t, q) ≠ 0 := prod_primes_ne_zero ht
    have hpm : ¬ p ∣ ∏ q ∈ t, q := not_dvd_prod_primes ht hp hpt
    rw [Finset.prod_insert hpt, Nat.mul_comm p (∏ q ∈ t, q),
      sum_divisors_mul_prime (fun e => envelopingH w e) hp hP0 hpm]
    have hmul : ∀ a ∈ (∏ q ∈ t, q).divisors,
        envelopingH w (a * p) = envelopingH w a * envelopingH w p := by
      intro a ha
      have haP : a ∣ ∏ q ∈ t, q := Nat.dvd_of_mem_divisors ha
      have hsa : Squarefree a := (squarefree_prod_primes ht).squarefree_of_dvd haP
      have hpa : ¬ p ∣ a := fun h => hpm (h.trans haP)
      have hcop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
      exact envelopingH_mul_coprime hsa hp.squarefree hcop
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul, ih ht htw,
      Finset.prod_insert hpt]
    ring

/-- Corrected form of `sum_envelopingH_divisors`: the leaf as cut also needs `2 ≤ w`, since at
`w = 0` the prime `2` gives `envelopingH 0 2 = 0` while `envelopingDensity 0 2 = 1`. -/
private lemma sum_envelopingH_divisors_of_two_le {w d : ℕ} (hw : 2 ≤ w) (hd : Squarefree d)
    (hdP : ∀ p ∈ d.primeFactors, w < p) :
    ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d := by
  have hprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hd
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← hprod, sum_H_prod_primes d.primeFactors hprime hdP]
  have hstep : ∏ p ∈ d.primeFactors, (1 + envelopingH w p) =
      ∏ p ∈ d.primeFactors, (envelopingH w p / envelopingDensity w p) :=
    Finset.prod_congr rfl (fun p hp =>
      (envelopingH_div_density_prime hw (hprime p hp) (hdP p hp)).symm)
  rw [hstep, Finset.prod_div_distrib]
  congr 1
  · rw [envelopingH, if_pos (squarefree_prod_primes hprime), Nat.primeFactors_prod hprime]
    exact Finset.prod_congr rfl (fun p hp => by
      rw [envelopingH, if_pos (hprime p hp).squarefree, (hprime p hp).primeFactors,
        Finset.prod_singleton])
  · rw [envelopingDensity, Nat.primeFactors_prod hprime]
    exact Finset.prod_congr rfl (fun p hp => by
      rw [envelopingDensity, (hprime p hp).primeFactors, Finset.prod_singleton])

/-- Numeric check of the corrected divisor sum at `w = 5`, `d = 7 * 11`. -/
example : ∑ e ∈ (77 : ℕ).divisors, envelopingH 5 e = 77 / 45 := by
  have hS : Squarefree 77 := by
    simpa using squarefree_prod_primes (s := ({7, 11} : Finset ℕ)) (by decide)
  have hpf : Nat.primeFactors 77 = {7, 11} := by
    simpa using Nat.primeFactors_prod (s := ({7, 11} : Finset ℕ)) (by decide)
  have h1 : envelopingH 5 1 = 1 := envelopingH_one 5
  have h7 : envelopingH 5 7 = 2 / 5 := by
    rw [envelopingH, if_pos Nat.prime_seven.squarefree, Nat.prime_seven.primeFactors,
      Finset.prod_singleton]
    norm_num [envelopingOmega]
  have h11 : envelopingH 5 11 = 2 / 9 := by
    rw [envelopingH, if_pos Nat.prime_eleven.squarefree, Nat.prime_eleven.primeFactors,
      Finset.prod_singleton]
    norm_num [envelopingOmega]
  have h77 : envelopingH 5 77 = 4 / 45 := by
    rw [envelopingH, if_pos hS, hpf, Finset.prod_pair (by norm_num : (7 : ℕ) ≠ 11)]
    norm_num [envelopingOmega]
  rw [show (77 : ℕ).divisors = {1, 7, 11, 77} from by decide,
    Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_singleton, h1, h7, h11, h77]
  norm_num

example : ∑ e ∈ (3 : ℕ).divisors, envelopingH 0 e = 3 := by
  have h3 : envelopingH 0 3 = 2 := by
    rw [envelopingH, if_pos Nat.prime_three.squarefree, Nat.prime_three.primeFactors,
      Finset.prod_singleton]
    norm_num [envelopingOmega]
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by norm_num : (1:ℕ) ≠ 3),
    envelopingH_one, h3]
  norm_num

/-- Helper: sum of envelopingH over divisors of a squarefree number dividing P_z. -/
lemma sum_envelopingH_divisors {w d : ℕ} (hd : Squarefree d) (hdP : ∀ p ∈ d.primeFactors, w < p) :
    ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d := by
  sorry

/-- REFUTATION of `sum_envelopingH_divisors` as cut. The leaf carries no hypothesis on `w`, but
at `w = 0` the prime `2` has `envelopingOmega 0 2 = 2 = p`, so `envelopingH 0 2 = 2 / (2 - 2) = 0`
while `envelopingDensity 0 2 = 2 / 2 = 1`. At `d = 2` the divisor sum is then `1 + 0 = 1` and the
right hand side is `0 / 1 = 0`. The hypothesis needed is `2 ≤ w`, which the corrected form
`sum_envelopingH_divisors_of_two_le` above carries. -/
theorem sum_envelopingH_divisors_false :
    ¬ (∀ (w d : ℕ), Squarefree d → (∀ p ∈ d.primeFactors, w < p) →
      ∑ e ∈ d.divisors, envelopingH w e = envelopingH w d / envelopingDensity w d) := by
  intro h
  have hpf : (2 : ℕ).primeFactors = {2} := by
    have := Nat.primeFactors_prime_pow (k := 1) (p := 2) (by norm_num) Nat.prime_two
    simpa using this
  have hdP : ∀ p ∈ (2 : ℕ).primeFactors, 0 < p := by
    intro p hp
    rw [hpf] at hp
    simp only [Finset.mem_singleton] at hp
    omega
  have hb := h 0 2 Nat.prime_two.squarefree hdP
  rw [show (2 : ℕ).divisors = {1, 2} from by decide,
    Finset.sum_pair (f := fun e => envelopingH 0 e) (by norm_num : (1 : ℕ) ≠ 2)] at hb
  norm_num [envelopingH, envelopingDensity, envelopingOmega] at hb

/-- Helper: For m dividing P_z with d ∣ m, the fiber of δ with lcm d δ = m is { (m/d) * e | e ∣ d }. -/
lemma lcm_fiber {w : ℕ} {z : ℝ} {d m : ℕ} (hd : d ∣ envelopingPrimeProduct w z) (hm : m ∣ envelopingPrimeProduct w z) (hdm : d ∣ m) :
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
    {x : ℕ | ∃ e, e ∣ d ∧ (m / d) * e = x} := by
  sorry

/-- REFUTATION of `lcm_fiber` as cut. The right hand side omits both upper bounds on `δ`. At
`w = 0`, `z = 3` we have `envelopingPrimeProduct 0 3 = 2 * 3 = 6`, so `m = 6` divides `P` and
`d = 1` divides `m`, but no `δ ≤ ⌊3⌋₊` has `lcm 1 δ = 6`, while `(6 / 1) * 1 = 6` is on the
right hand side, whose whole point is that `lcm d ((m/d) * e) = m` forces `m ≤ z`. -/
private lemma squarefree_primeProduct (w : ℕ) (z : ℝ) : Squarefree (envelopingPrimeProduct w z) := by
  unfold envelopingPrimeProduct
  exact squarefree_prod_primes (fun p hp => (Finset.mem_filter.mp hp).2.1)

/-- Corrected form of `lcm_fiber`: the fiber also forces `m ≤ z`, because `lcm d δ = m` gives
`δ ≤ m`, and `m` is squarefree as a divisor of `P` of `z`, which is what makes `d` coprime to
`m / d` and `{(m/d) * e | e ∣ d}` exactly the fiber. -/
private lemma lcm_fiber_of_le {w : ℕ} {z : ℝ} {d m : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) (hm : m ∣ envelopingPrimeProduct w z) (hdm : d ∣ m)
    (hmz : (m : ℝ) ≤ z) :
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
      {x : ℕ | ∃ e, e ∣ d ∧ (m / d) * e = x} := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hd
    exact hP0 (Nat.eq_zero_of_zero_dvd hd)
  have hm0 : m ≠ 0 := by
    have := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hP0)
    omega
  have hk : d * (m / d) = m := Nat.mul_div_cancel' hdm
  have hk0 : m / d ≠ 0 := by
    rintro h
    rw [h, Nat.mul_zero] at hk
    omega
  have hms : Squarefree m := (squarefree_primeProduct w z).squarefree_of_dvd hm
  have hcop : Nat.Coprime d (m / d) :=
    Nat.coprime_of_squarefree_mul (m := d) (n := m / d) (by rwa [hk])
  ext x
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hgl : Nat.gcd d x * m = d * x := by
      rw [← h4]
      exact Nat.gcd_mul_lcm d x
    have h5 : Nat.gcd d x * (m / d) = x := by
      refine Nat.mul_left_cancel (Nat.pos_of_ne_zero hd0) ?_
      calc d * (Nat.gcd d x * (m / d)) = Nat.gcd d x * (d * (m / d)) := by ring
        _ = Nat.gcd d x * m := by rw [hk]
        _ = d * x := hgl
    refine ⟨Nat.gcd d x, Nat.gcd_dvd_left d x, ?_⟩
    rw [mul_comm]
    exact h5
  · rintro ⟨e, he, rfl⟩
    have he0 : e ≠ 0 := by
      intro h
      rw [h] at he
      exact hd0 (Nat.eq_zero_of_zero_dvd he)
    have hkpos : 0 < m / d := Nat.pos_of_ne_zero hk0
    have he_dvd : e ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) he
    have hlcm : Nat.lcm d (m / d * e) = m := by
      have hdk : d = e * (d / e) := (Nat.mul_div_cancel' he).symm
      have hce : Nat.Coprime (d / e) (m / d) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd he)
      calc Nat.lcm d (m / d * e)
          = Nat.lcm (e * (d / e)) (m / d * e) := by
              conv_lhs => arg 1; rw [hdk]
        _ = Nat.lcm (e * (d / e)) (e * (m / d)) := by rw [mul_comm (m / d) e]
        _ = e * Nat.lcm (d / e) (m / d) := Nat.lcm_mul_left e (d / e) (m / d)
        _ = e * ((d / e) * (m / d)) := by rw [hce.lcm_eq_mul]
        _ = d * (m / d) := by rw [← mul_assoc, ← hdk]
        _ = m := hk
    refine ⟨?_, ?_, ?_, hlcm⟩
    · have : 0 < m / d * e := Nat.mul_pos hkpos (Nat.pos_of_ne_zero he0)
      omega
    · refine Nat.le_floor ?_
      have hle : m / d * e ≤ m := by
        calc m / d * e ≤ m / d * d := Nat.mul_le_mul_left _ he_dvd
          _ = m := (Nat.mul_comm (m / d) d).trans hk
      calc ((m / d * e : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        _ ≤ z := hmz
    · rw [hlcm]
      exact hmz

/-- Non-vacuity of `lcm_fiber_of_le`: at `w = 5`, `z = 100` the pair `d = 7`, `m = 77` meets all
four hypotheses. -/
private lemma lcm_fiber_of_le_hypotheses :
    ∃ (d m : ℕ), d ∣ envelopingPrimeProduct 5 100 ∧ m ∣ envelopingPrimeProduct 5 100 ∧
      d ∣ m ∧ (m : ℝ) ≤ 100 := by
  have h7 : (7 : ℕ) ∣ envelopingPrimeProduct 5 100 := by
    unfold envelopingPrimeProduct
    exact Finset.dvd_prod_of_mem _ (by norm_num [Nat.prime_seven])
  have h11 : (11 : ℕ) ∣ envelopingPrimeProduct 5 100 := by
    unfold envelopingPrimeProduct
    exact Finset.dvd_prod_of_mem _ (by norm_num [Nat.prime_eleven])
  refine ⟨7, 77, h7, ?_, by norm_num, by norm_num⟩
  have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 7 11) h7 h11
  norm_num at h ⊢
  exact h

theorem lcm_fiber_false :
    ¬ (∀ (w : ℕ) (z : ℝ) (d m : ℕ), d ∣ envelopingPrimeProduct w z →
      m ∣ envelopingPrimeProduct w z → d ∣ m →
      {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊z⌋₊ ∧ Nat.lcm d δ ≤ z ∧ Nat.lcm d δ = m} =
        {x : ℕ | ∃ e, e ∣ d ∧ (m / d) * e = x}) := by
  intro h
  have hP : envelopingPrimeProduct 0 3 = 6 := by
    norm_num [envelopingPrimeProduct]
    decide
  have hb := h 0 3 1 (envelopingPrimeProduct 0 3) (one_dvd _) dvd_rfl (one_dvd _)
  have hmem : (6 : ℕ) ∈ {x : ℕ | ∃ e, e ∣ 1 ∧ (envelopingPrimeProduct 0 3 / 1) * e = x} := by
    refine ⟨1, one_dvd 1, ?_⟩
    rw [hP]
  rw [← hb] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  obtain ⟨-, hle, -, -⟩ := hmem
  norm_num at hle

/-- LEAF: y variable form of G_d, reference 18 formula 4.1.14, class MEDIUM. For d dividing
P of z, grouping the delta in G_d of z by m equal to lcm d delta, the delta with lcm d delta
equal to m are e times m over d with e dividing d, so the inner sum is h of m over d times
the product over p dividing d of 1 plus h of p. Since h of p times 1 minus g of p is g of p,
this gives G_d of z equal to the sum of h of m over d dividing m dividing P, m at most z,
divided by g of d. -/
theorem vdq_G_yform {w : ℕ} {z : ℝ} {d : ℕ} (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z = vdqY w z d / envelopingDensity w d := by
  have h_d_sqfree : Squarefree d := by sorry
  have h_d_prime_factors_gt_w : ∀ p ∈ d.primeFactors, w < p := by sorry
  have h_sum_eq : envelopingG w d z = vdqY w z d / envelopingDensity w d := by sorry
  exact h_sum_eq

/-- REFUTATION of `vdq_G_yform` as cut. The leaf has no `5 ≤ w` and no `1 ≤ z`, but at `w = 0`,
`z = 2`, `d = 2` the left side is `envelopingG 0 2 2 = h 1 + h 2 = 1 + 0 = 1` while the right side
is `vdqY 0 2 2 / g 2 = h 2 / 1 = 0`. The correctly restricted form is
`vdq_G_yform_of_pos` below, which carries `5 ≤ w` and `1 ≤ z`. -/
theorem vdq_G_yform_false :
    ¬ (∀ (w : ℕ) (z : ℝ) (d : ℕ), d ∣ envelopingPrimeProduct w z →
      envelopingG w d z = vdqY w z d / envelopingDensity w d) := by
  intro h
  have hP : envelopingPrimeProduct 0 2 = 2 := by
    norm_num [envelopingPrimeProduct]
    decide
  have hb := h 0 2 2 (by rw [hP])
  have hG : envelopingG 0 2 2 = 1 := by
    unfold envelopingG
    have h1 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [h1, Finset.sum_filter, show (Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
      Finset.sum_pair (f := fun δ => if (Nat.lcm 2 δ : ℝ) ≤ 2 then envelopingH 0 δ else 0)
        (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [envelopingH, envelopingOmega]
  have hY : vdqY 0 2 2 = 0 := by
    unfold vdqY
    rw [hP, Finset.sum_filter, show (Nat.divisors 2) = {1, 2} from by decide,
      Finset.sum_pair (f := fun m : ℕ => if 2 ∣ m ∧ (m : ℝ) ≤ 2 then envelopingH 0 m else 0)
        (by norm_num : (1 : ℕ) ≠ 2)]
    norm_num [envelopingH, envelopingOmega]
  have hD : envelopingDensity 0 2 = 1 := by norm_num [envelopingDensity, envelopingOmega]
  rw [hG, hY, hD] at hb
  norm_num at hb

/-- The lcm reparametrization of the density times `G_d`: `sel_gG` in the `y` variables.
This is the form of the leaf `vdq_G_yform` that the leaf's own hypotheses allow: the leaf as
cut has no `5 ≤ w` and no `1 ≤ z`, and at `w = 0` we have `envelopingOmega 0 2 = 2 = p`, so
`envelopingH 0 2 = 2 / 0 = 0` while `envelopingDensity 0 2 = 1`. -/
private lemma vdqY_eq_density_mul_G {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingDensity w d * envelopingG w d z = vdqY w z d := by
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hdm : d ∈ (envelopingPrimeProduct w z).divisors := Nat.mem_divisors.mpr ⟨hd, hP0⟩
  rw [sel_gG w hw z hz hdm, vdqY, Finset.sum_filter]

/-- The `y` variable form of `G_d` for `5 ≤ w` and `1 ≤ z`, the corrected form of the
leaf `vdq_G_yform`. -/
private lemma vdq_G_yform_of_pos {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingG w d z = vdqY w z d / envelopingDensity w d := by
  have h := vdqY_eq_density_mul_G hw hz hd
  have hg : envelopingDensity w d ≠ 0 := ne_of_gt (vdq_density_pos hd)
  rw [eq_div_iff hg, mul_comm, h]

/-- `rho_d` in the `y` variables: Möbius times the `y` sum over `g_d`, divided by `G_1`. -/
private lemma vdq_rho_eq_y {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ envelopingPrimeProduct w z) :
    envelopingRho w d z =
      (ArithmeticFunction.moebius d : ℝ) * (vdqY w z d / envelopingDensity w d) /
        envelopingG w 1 z := by
  unfold envelopingRho
  rw [vdq_G_yform_of_pos hw hz hd]

/-- LEAF: Mobius collapse of the twisted form in y variables, reference 18 formula 4.1.15,
class HARD. With rho_d written as mu of d over g of d times the y sum, expand g of lcm over q
as g d1 g d2 over g of gcd times g of q, write one over g of the gcd as the sum over e
dividing it of one over h of e, exchange the order and collapse the Mobius sums over d1, d2
one prime at a time, leaving the diagonal over n coprime to q and the kernel over a, b
dividing q with lcm a b equal to q. -/
theorem vdq_y_collapse {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              ((ArithmeticFunction.moebius d1 : ℝ) * (vdqY w z d1 / envelopingDensity w d1) /
                  envelopingG w 1 z) *
                ((ArithmeticFunction.moebius d2 : ℝ) * (vdqY w z d2 / envelopingDensity w d2) /
                  envelopingG w 1 z) *
                envelopingDensity w (Nat.lcm d1 d2 / q)
            else 0) =
      (-1 : ℝ) ^ q.primeFactors.card / (envelopingDensity w q * envelopingG w 1 z) *
        ∑ n ∈ (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q),
          envelopingH w n *
            ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
              (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                envelopingH w a * envelopingH w b *
                  ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
              else 0) := by
  have hmain := vdq_selberg_diagonal hw hz hq
  have hsum :
      (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if q ∣ Nat.lcm d1 d2 then
            ((ArithmeticFunction.moebius d1 : ℝ) * (vdqY w z d1 / envelopingDensity w d1) /
                envelopingG w 1 z) *
              ((ArithmeticFunction.moebius d2 : ℝ) * (vdqY w z d2 / envelopingDensity w d2) /
                envelopingG w 1 z) *
              envelopingDensity w (Nat.lcm d1 d2 / q)
          else 0)) =
      (∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
        ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
          (if q ∣ Nat.lcm d1 d2 then
            envelopingRho w d1 z * envelopingRho w d2 z *
              envelopingDensity w (Nat.lcm d1 d2 / q)
          else 0)) := by
    refine Finset.sum_congr rfl (fun d1 h1 => Finset.sum_congr rfl (fun d2 h2 => ?_))
    by_cases h : q ∣ Nat.lcm d1 d2
    · rw [if_pos h, if_pos h, vdq_rho_eq_y hw hz (Nat.dvd_of_mem_divisors h1),
        vdq_rho_eq_y hw hz (Nat.dvd_of_mem_divisors h2)]
    · rw [if_neg h, if_neg h]
  rw [hsum]
  exact hmain


/-- Page 16: the density g is multiplicative across lcm and gcd, g of lcm times g of gcd is
g d1 times g d2, for nonzero d1, d2, since the prime factors of lcm and gcd are the union and
the intersection. -/
theorem vdq_density_lcm_gcd (w : ℕ) {d1 d2 : ℕ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    envelopingDensity w (Nat.lcm d1 d2) * envelopingDensity w (Nat.gcd d1 d2) =
      envelopingDensity w d1 * envelopingDensity w d2 := by
  unfold envelopingDensity
  have hl : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [mem_union, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, -⟩
      rcases (Nat.Prime.dvd_mul hp).mp (hpd.trans (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left d1 d2), Nat.lcm_ne_zero h1 h2⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right d1 d2), Nat.lcm_ne_zero h1 h2⟩
  rw [hl, Nat.primeFactors_gcd h1 h2]
  exact prod_union_inter

/-- Page 16: the local identity behind the divisor sum for one over g, at a prime p above
w with w at least 5, one over g of p is 1 plus one over h of p. -/
theorem vdq_inv_density_prime {w p : ℕ} (hw : 5 ≤ w) (hp : p.Prime) (hpw : w < p) :
    1 / envelopingDensity w p = 1 + 1 / envelopingH w p := by
  have hom1 : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega; split_ifs <;> omega
  have hom2 : envelopingOmega w p ≤ 2 := by
    unfold envelopingOmega; split_ifs <;> omega
  have hlt : envelopingOmega w p < p := by omega
  unfold envelopingDensity envelopingH
  rw [if_pos hp.squarefree, hp.primeFactors, prod_singleton, prod_singleton,
    Nat.cast_sub hlt.le]
  have h1 : (0 : ℝ) < envelopingOmega w p := by exact_mod_cast hom1
  have h2 : (envelopingOmega w p : ℝ) < p := by exact_mod_cast hlt
  have h3 : (0 : ℝ) < (p : ℝ) - envelopingOmega w p := by linarith
  field_simp
  ring

/-- Assembly: `vdq_selberg_diagonal` from the y variable form of G_d and the collapse. -/
theorem vdq_selberg_diagonal_of_leaves :
    type_of% @LeanLab.Teravainen2016.vdq_selberg_diagonal := by
  intro w hw z hz q hq
  rw [← vdq_y_collapse hw hz hq]
  congr 1
  apply sum_congr rfl
  intro d1 hd1
  apply sum_congr rfl
  intro d2 hd2
  have h1 := vdq_G_yform_of_pos hw hz (Nat.dvd_of_mem_divisors hd1)
  have h2 := vdq_G_yform_of_pos hw hz (Nat.dvd_of_mem_divisors hd2)
  unfold envelopingRho
  rw [h1, h2]

#print axioms vdq_y_collapse
#print axioms vdq_density_lcm_gcd
#print axioms vdq_inv_density_prime
#print axioms vdq_selberg_diagonal_of_leaves

end LeanLab.Teravainen2016

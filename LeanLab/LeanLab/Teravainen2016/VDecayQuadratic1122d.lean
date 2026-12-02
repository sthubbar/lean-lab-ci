/-
P0076, Section 4, Proposition 4.1 v, page 16, display 4.5.
Split of the HARD leaf `vdecay_quadratic_bound` of VDecay1122b.lean into the exact Selberg
diagonalization of the twisted quadratic form at q, a proved truncated mass bound by G_1,
and a local factor bound at the primes of q. The assembly is proved.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecay1122b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: Proposition 4.1 v, page 16, display 4.5 with w_q sharp from reference 18 formulas
4.1.14 and 4.1.15, class HARD. The Selberg diagonalization with y variables y_m equal to
h of m over G 1 of z for m dividing P of z with m at most z, so that rho_d is mu of d over
g of d times the sum of y_m over the multiples m of d. Writing g of lcm d1 d2 as g d1 g d2
over g of gcd d1 d2 and one over g of a square free k as the sum over e dividing k of one
over h of e, the twisted form at q collapses to the diagonal sum over n coprime to q of
h of n times a kernel over pairs a, b of divisors of q with lcm a b equal to q. Checked with
exact rationals for w equal 5, 6, 10, integer z up to 31 and every q dividing P of z. -/
theorem vdq_selberg_diagonal {w : ℕ} (hw : 5 ≤ w) {z : ℝ} (hz : 1 ≤ z) {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    envelopingG w 1 z *
        ∑ d1 ∈ (envelopingPrimeProduct w z).divisors,
          ∑ d2 ∈ (envelopingPrimeProduct w z).divisors,
            (if q ∣ Nat.lcm d1 d2 then
              envelopingRho w d1 z * envelopingRho w d2 z *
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
  sorry

/-! ### Helpers for `vdq_local_factor` -/

private theorem vdq_lf_prime {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

private theorem vdq_lf_gt {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : w < p :=
  efs_prime_gt (vdq_lf_prime hp) (Nat.dvd_of_mem_primeFactors hp)

private theorem vdq_lf_omega_pos {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : 1 ≤ envelopingOmega w p := by
  have hwp : w < p := vdq_lf_gt hp
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> omega

private theorem vdq_lf_omega_le_two {w : ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) : envelopingOmega w p ≤ 2 := by
  have hwp : w < p := vdq_lf_gt hp
  unfold envelopingOmega
  rw [if_neg (by omega)]
  split_ifs <;> omega

/-- `h` at a prime is `omega / (p - omega)`. -/
private theorem vdq_lf_Hpp {w : ℕ} {p : ℕ} (hp : p.Prime) :
    envelopingH w p = (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
  unfold envelopingH
  rw [if_pos hp.squarefree, hp.primeFactors, Finset.prod_singleton]

private theorem vdq_lf_prod_ne (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hpt => (hp p hpt).ne_zero)

/-- The lcm of two squarefree prime products is the product over the union. -/
private theorem vdq_lf_lcm {u1 u2 : Finset ℕ} (h1 : ∀ p ∈ u1, p.Prime)
    (h2 : ∀ p ∈ u2, p.Prime) :
    Nat.lcm (∏ p ∈ u1, p) (∏ p ∈ u2, p) = ∏ p ∈ u1 ∪ u2, p := by
  have hne1 : (∏ p ∈ u1, p) ≠ 0 := vdq_lf_prod_ne u1 h1
  have hne2 : (∏ p ∈ u2, p) ≠ 0 := vdq_lf_prod_ne u2 h2
  have hneU : (∏ p ∈ u1 ∪ u2, p) ≠ 0 :=
    vdq_lf_prod_ne _ (fun p hpt => by
      rcases Finset.mem_union.mp hpt with h | h
      · exact h1 p h
      · exact h2 p h)
  refine Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hne1 hne2) hneU (fun p => ?_)
  rw [Nat.factorization_lcm hne1 hne2, Finsupp.sup_apply]
  have hsingle : ∀ (u : Finset ℕ), (∀ q ∈ u, q.Prime) →
      (∏ q ∈ u, q).factorization p = if p ∈ u then 1 else 0 := by
    intro u hu
    rw [Nat.factorization_prod_apply (g := fun x => x) (fun x hx => (hu x hx).ne_zero)]
    rw [Finset.sum_congr rfl (fun q hq => by
      rw [(hu q hq).factorization, Finsupp.single_apply])]
    rw [Finset.sum_ite_eq' u p (fun _ => (1 : ℕ))]
  rw [hsingle u1 h1, hsingle u2 h2, hsingle (u1 ∪ u2) (fun p hpt => by
    rcases Finset.mem_union.mp hpt with h | h
    · exact h1 p h
    · exact h2 p h)]
  by_cases h1p : p ∈ u1 <;> by_cases h2p : p ∈ u2 <;>
    simp [h1p, h2p]

/-- The local bound at one prime of `q`. -/
private theorem vdq_lf_local {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {p : ℕ}
    (hp : p ∈ (envelopingPrimeProduct w z).primeFactors) :
    envelopingH w p * envelopingH w p * |1 - 1 / envelopingH w p| +
        envelopingH w p + envelopingH w p ≤
      (21 / 5 : ℝ) * ((envelopingOmega w p : ℝ) / p) := by
  have hpp : p.Prime := vdq_lf_prime hp
  have hwp : w < p := vdq_lf_gt hp
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hom1 : (1 : ℝ) ≤ (envelopingOmega w p : ℝ) := by
    exact_mod_cast vdq_lf_omega_pos hp
  have hom2 : (envelopingOmega w p : ℝ) ≤ 2 := by
    exact_mod_cast vdq_lf_omega_le_two hp
  have hlep : envelopingOmega w p ≤ p := by
    have : (6 : ℕ) ≤ p := by omega
    have := vdq_lf_omega_le_two hp
    omega
  set a : ℝ := (envelopingOmega w p : ℝ) / p with hadef
  have ha0 : 0 < a := by
    rw [hadef]
    positivity
  have ha13 : a ≤ 1 / 3 := by
    rw [hadef, div_le_div_iff₀ hp0 (by norm_num)]
    nlinarith
  have h1a : 0 < 1 - a := by linarith
  have hane : (1 - a) ≠ 0 := ne_of_gt h1a
  have hane2 : (1 - a) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hH : envelopingH w p = a / (1 - a) := by
    rw [vdq_lf_Hpp hpp, hadef, Nat.cast_sub hlep]
    field_simp
  have hHpos : 0 < envelopingH w p := by
    rw [hH]
    positivity
  have hinv : 1 / envelopingH w p = (1 - a) / a := by
    rw [hH]
    field_simp
  have hane' : a ≠ 0 := ne_of_gt ha0
  have habs : |1 - 1 / envelopingH w p| = (1 - 2 * a) / a := by
    rw [hinv]
    have h2a : 2 * a - 1 < 0 := by linarith
    have heq : 1 - (1 - a) / a = (2 * a - 1) / a := by field_simp; ring
    rw [heq, abs_of_neg (by rw [div_neg_iff]; right; exact ⟨by linarith, ha0⟩)]
    field_simp
    ring
  rw [habs, hH]
  have key : (a / (1 - a)) * (a / (1 - a)) * ((1 - 2 * a) / a) + a / (1 - a) + a / (1 - a)
      = a * (3 - 4 * a) / (1 - a) ^ 2 := by
    field_simp
    ring
  rw [key]
  have hquad : 3 - 4 * a ≤ (15 / 4) * (1 - a) ^ 2 := by
    have hprod : 0 ≤ (1 / 3 - a) * (3 / 5 - a) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hstep : a * (3 - 4 * a) / (1 - a) ^ 2 ≤ (15 / 4) * a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hquad, ha0.le, sq_nonneg (1 - a)]
  nlinarith [hstep, ha0.le]

/-- The double subset sum over pairs covering the whole set is the product of the local
sums over the three states of a prime. -/
private theorem vdq_lf_pair (s : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0))
      = ∏ p ∈ s, (f p * f p * g p + f p + f p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hinj : ∀ u v : Finset ℕ, u ⊆ s → v ⊆ s → (insert a u = insert a v ↔ u = v) := by
      intro u v hu hv
      constructor
      · intro h
        ext x
        constructor
        · intro hx
          have hx' : x ∈ insert a v := by rw [← h]; exact Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with h' | h'
          · rw [h'] at hx; exact absurd (hu hx) ha
          · exact h'
        · intro hx
          have hx' : x ∈ insert a u := by rw [h]; exact Finset.mem_insert_of_mem hx
          rcases Finset.mem_insert.mp hx' with h' | h'
          · rw [h'] at hx; exact absurd (hv hx) ha
          · exact h'
      · intro h; rw [h]
    have hzero : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) = 0 := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      rw [if_neg]
      intro h
      have hmem : a ∈ t1 ∪ t2 := by rw [h]; exact Finset.mem_insert_self a s
      rcases Finset.mem_union.mp hmem with h' | h'
      · exact ha (h1 h')
      · exact ha (h2 h')
    have hsecond : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p) else 0)
        = f a * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hcond : (t1 ∪ insert a t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [Finset.union_insert]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hpi : t1 ∩ insert a t2 = t1 ∩ t2 := Finset.inter_insert_of_notMem hana
      have hpr : ∏ p ∈ insert a t2, f p = f a * ∏ p ∈ t2, f p := Finset.prod_insert hana2
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hpr]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hfirst : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if insert a t1 ∪ t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ insert a t1 ∩ t2, g p) else 0)
        = f a * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hcond : (insert a t1 ∪ t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [Finset.insert_union]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hpi : insert a t1 ∩ t2 = t1 ∩ t2 := by
        rw [Finset.inter_comm (insert a t1) t2, Finset.inter_insert_of_notMem hana2,
          Finset.inter_comm t2 t1]
      have hpr : ∏ p ∈ insert a t1, f p = f a * ∏ p ∈ t1, f p := Finset.prod_insert hana
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hpr]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hboth : ∀ t1 ∈ s.powerset, ∀ t2 ∈ s.powerset,
        (if insert a t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ insert a t2, f p) *
            (∏ p ∈ insert a t1 ∩ insert a t2, g p) else 0)
        = (f a * f a * g a) * (if t1 ∪ t2 = s then
            (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0) := by
      intro t1 ht1 t2 ht2
      have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
      have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
      have h1u : t1 ∪ t2 ⊆ s := Finset.union_subset h1 h2
      have hana : a ∉ t1 := fun h => ha (h1 h)
      have hana2 : a ∉ t2 := fun h => ha (h2 h)
      have hun : insert a t1 ∪ insert a t2 = insert a (t1 ∪ t2) := by
        rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
      have hcond : (insert a t1 ∪ insert a t2 = insert a s) ↔ (t1 ∪ t2 = s) := by
        rw [hun]
        exact hinj (t1 ∪ t2) s h1u (Finset.Subset.refl s)
      have hpi : insert a t1 ∩ insert a t2 = insert a (t1 ∩ t2) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases hx1 with rfl | hx1
          · exact Or.inl rfl
          rcases hx2 with hx2 | hx2
          · rw [hx2] at hx1; exact absurd hx1 hana
          · exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr hx1, Or.inr hx2⟩
      have hp1 : ∏ p ∈ insert a t1, f p = f a * ∏ p ∈ t1, f p := Finset.prod_insert hana
      have hp2 : ∏ p ∈ insert a t2, f p = f a * ∏ p ∈ t2, f p := Finset.prod_insert hana2
      have hpg : ∏ p ∈ insert a (t1 ∩ t2), g p = g a * ∏ p ∈ t1 ∩ t2, g p := by
        exact Finset.prod_insert (fun h => ha (h1 (Finset.mem_inter.mp h).1))
      by_cases hc : t1 ∪ t2 = s
      · rw [if_pos (hcond.mpr hc), if_pos hc, hpi, hp1, hp2, hpg]; ring
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
    have hinner1 : ∀ t1 : Finset ℕ, (∑ t2 ∈ (insert a s).powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0))
        = ∑ t2 ∈ s.powerset,
          ((if t1 ∪ t2 = insert a s then
              (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)
            + (if t1 ∪ insert a t2 = insert a s then
              (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p)
              else 0)) :=
      fun t1 => by rw [Finset.sum_powerset_insert ha, Finset.sum_add_distrib]
    rw [Finset.sum_powerset_insert ha]
    simp only [hinner1, Finset.sum_add_distrib]
    have e1 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun t1 ht1 => ?_)
      exact Finset.sum_eq_zero (fun t2 ht2 => hzero t1 ht1 t2 ht2)
    have e2 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ t1, f p) * (∏ p ∈ insert a t2, f p) * (∏ p ∈ t1 ∩ insert a t2, g p) else 0))
        = f a * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hsecond t1 ht1 t2 ht2)
    have e3 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if insert a t1 ∪ t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ insert a t1 ∩ t2, g p) else 0))
        = f a * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hfirst t1 ht1 t2 ht2)
    have e4 : (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if insert a t1 ∪ insert a t2 = insert a s then
          (∏ p ∈ insert a t1, f p) * (∏ p ∈ insert a t2, f p) *
            (∏ p ∈ insert a t1 ∩ insert a t2, g p) else 0))
        = (f a * f a * g a) * (∑ t1 ∈ s.powerset, ∑ t2 ∈ s.powerset,
        (if t1 ∪ t2 = s then
          (∏ p ∈ t1, f p) * (∏ p ∈ t2, f p) * (∏ p ∈ t1 ∩ t2, g p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t1 ht1 => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t2 ht2 => hboth t1 ht1 t2 ht2)
    rw [e1, e2, e3, e4, ih, Finset.prod_insert ha]
    ring

/-- LEAF: Proposition 4.1 v, page 16, the local factor of w_q sharp at the primes of q, as
in reference 18 formula 4.1.18, class MEDIUM. The kernel of the diagonalization in absolute
value, summed over pairs a, b of divisors of q with lcm a b equal to q, is multiplicative in
q with local factor 2 h of p plus h of p times the absolute value of h of p minus 1 at each
prime p of q. Since h of p is at most 2 over 5 and g of p is h of p times 1 minus g of p,
this local factor over g of p is at most 3 over 1 minus g of p, at most 21 over 5. -/
theorem vdq_local_factor {w : ℕ} (hw : 5 ≤ w) {z : ℝ} {q : ℕ}
    (hq : q ∣ envelopingPrimeProduct w z) :
    ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q then
          envelopingH w a * envelopingH w b *
            |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
        else 0) ≤
      (21 / 5 : ℝ) ^ q.primeFactors.card * envelopingDensity w q := by
  have hsq : Squarefree q := (enveloping_divisor_support (J := 5) hw hq).1
  have hP0 : envelopingPrimeProduct w z ≠ 0 := envelopingPrimeProduct_ne_zero w z
  have hQsub : q.primeFactors ⊆ (envelopingPrimeProduct w z).primeFactors :=
    Nat.primeFactors_mono hq hP0
  have hterm : ∀ t1 ∈ q.primeFactors.powerset, ∀ t2 ∈ q.primeFactors.powerset,
      (if Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = q then
          envelopingH w (∏ p ∈ t1, p) * envelopingH w (∏ p ∈ t2, p) *
            |∏ p ∈ (Nat.gcd (∏ p ∈ t1, p) (∏ p ∈ t2, p)).primeFactors,
                (1 - 1 / envelopingH w p)|
        else 0)
      = if t1 ∪ t2 = q.primeFactors then
          (∏ p ∈ t1, envelopingH w p) * (∏ p ∈ t2, envelopingH w p) *
            (∏ p ∈ t1 ∩ t2, |1 - 1 / envelopingH w p|) else 0 := by
    intro t1 ht1 t2 ht2
    have h1 : t1 ⊆ q.primeFactors := Finset.mem_powerset.mp ht1
    have h2 : t2 ⊆ q.primeFactors := Finset.mem_powerset.mp ht2
    have hpr1 : ∀ p ∈ t1, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (h1 hp)
    have hpr2 : ∀ p ∈ t2, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (h2 hp)
    have hprU : ∀ p ∈ t1 ∪ t2, p.Prime := fun p hp =>
      (Finset.mem_union.mp hp).elim (hpr1 p) (hpr2 p)
    have hne1 : (∏ p ∈ t1, p) ≠ 0 := vdq_lf_prod_ne t1 hpr1
    have hne2 : (∏ p ∈ t2, p) ≠ 0 := vdq_lf_prod_ne t2 hpr2
    have hlcm : Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = ∏ p ∈ t1 ∪ t2, p :=
      vdq_lf_lcm hpr1 hpr2
    have hQprod : (∏ p ∈ q.primeFactors, p) = q := Nat.prod_primeFactors_of_squarefree hsq
    have hcond : (Nat.lcm (∏ p ∈ t1, p) (∏ p ∈ t2, p) = q) ↔ (t1 ∪ t2 = q.primeFactors) := by
      rw [hlcm]
      constructor
      · intro h
        have hpf := congrArg Nat.primeFactors h
        rw [Nat.primeFactors_prod hprU] at hpf
        exact hpf
      · intro h
        rw [h, hQprod]
    have hH1 : envelopingH w (∏ p ∈ t1, p) = ∏ p ∈ t1, envelopingH w p := by
      rw [sel_h_prod w hsq h1]
      exact Finset.prod_congr rfl (fun p hp => (vdq_lf_Hpp (hpr1 p hp)).symm)
    have hH2 : envelopingH w (∏ p ∈ t2, p) = ∏ p ∈ t2, envelopingH w p := by
      rw [sel_h_prod w hsq h2]
      exact Finset.prod_congr rfl (fun p hp => (vdq_lf_Hpp (hpr2 p hp)).symm)
    have habs : |∏ p ∈ (Nat.gcd (∏ p ∈ t1, p) (∏ p ∈ t2, p)).primeFactors,
        (1 - 1 / envelopingH w p)| = ∏ p ∈ t1 ∩ t2, |1 - 1 / envelopingH w p| := by
      rw [Nat.primeFactors_gcd hne1 hne2, Nat.primeFactors_prod hpr1,
        Nat.primeFactors_prod hpr2, Finset.abs_prod]
    by_cases hc : t1 ∪ t2 = q.primeFactors
    · rw [if_pos (hcond.mpr hc), if_pos hc, hH1, hH2, habs]
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
  simp only [sel_sum_divisors hsq]
  rw [Finset.sum_congr rfl (fun t1 h1 => Finset.sum_congr rfl (fun t2 h2 => hterm t1 h1 t2 h2))]
  rw [vdq_lf_pair q.primeFactors (fun p => envelopingH w p)
    (fun p => |1 - 1 / envelopingH w p|)]
  have hR : (21 / 5 : ℝ) ^ q.primeFactors.card * envelopingDensity w q
      = ∏ p ∈ q.primeFactors, ((21 / 5 : ℝ) * ((envelopingOmega w p : ℝ) / p)) := by
    rw [envelopingDensity, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hR]
  apply Finset.prod_le_prod₀
  · intro p _
    have h1 := envelopingH_nonneg w p
    have h2 : 0 ≤ |1 - 1 / envelopingH w p| := abs_nonneg _
    have h3 : 0 ≤ envelopingH w p * envelopingH w p * |1 - 1 / envelopingH w p| :=
      mul_nonneg (mul_nonneg h1 h1) h2
    linarith
  · intro p hp
    exact vdq_lf_local hw (hQsub hp)


/-- Page 15: the diagonal mass of h over n dividing P of z with n at most z is at most G 1
of z, since each such n is one of the delta in the sum defining G 1 of z. -/
theorem vdq_truncated_mass (w : ℕ) {z : ℝ} (q : ℕ) :
    ∑ n ∈ ((envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q)).filter
        (fun n : ℕ => (n : ℝ) ≤ z), envelopingH w n ≤ envelopingG w 1 z := by
  unfold envelopingG
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, Nat.mem_divisors] at hn
    obtain ⟨⟨⟨hdvd, hP⟩, -⟩, hnz⟩ := hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hP (zero_dvd_iff.mp hdvd)
    simp only [mem_filter, mem_Icc, Nat.lcm_one_left]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_⟩, hnz⟩
    have hz0 : (0 : ℝ) ≤ z := le_trans (Nat.cast_nonneg n) hnz
    exact Nat.le_floor hnz
  · intro n _ _
    exact envelopingH_nonneg w n

/-- Page 16: the local density g of q is positive for q dividing P of z, since every prime
of q lies above w and so omega of p is 1 or 2. -/
theorem vdq_density_pos {w : ℕ} {z : ℝ} {q : ℕ} (hq : q ∣ envelopingPrimeProduct w z) :
    0 < envelopingDensity w q := by
  unfold envelopingDensity
  apply prod_pos
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.dvd_of_mem_primeFactors hp
  have hgt := efs_prime_gt hpp (dvd_trans hpq hq)
  have hom : 1 ≤ envelopingOmega w p := by
    unfold envelopingOmega
    split_ifs <;> omega
  have : (0 : ℝ) < envelopingOmega w p := by exact_mod_cast hom
  have : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  positivity

/-- The kernel at n vanishes unless n is at most z, and is bounded by the absolute kernel. -/
theorem vdq_kernel_abs_le {w : ℕ} {z : ℝ} {q n : ℕ} :
    |∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
          envelopingH w a * envelopingH w b *
            ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
        else 0)| ≤
      if (n : ℝ) ≤ z then
        ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
          (if Nat.lcm a b = q then
            envelopingH w a * envelopingH w b *
              |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
          else 0)
      else 0 := by
  split_ifs with hnz
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    split_ifs with h1 h2
    · rw [abs_mul, abs_mul, abs_of_nonneg (envelopingH_nonneg w a),
        abs_of_nonneg (envelopingH_nonneg w b)]
    · exact absurd h1.1 h2
    · rw [abs_zero]
      have := envelopingH_nonneg w a
      have := envelopingH_nonneg w b
      positivity
    · rw [abs_zero]
  · rw [abs_nonpos_iff]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right_iff]
    rintro ⟨-, h2, -⟩
    exfalso
    apply hnz
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors ha))
    have : n ≤ n * a := Nat.le_mul_of_pos_right n ha1
    have : (n : ℝ) ≤ ((n * a : ℕ) : ℝ) := by exact_mod_cast this
    linarith

/-- Assembly: the exact statement of `vdecay_quadratic_bound` with K equal to 21 over 5,
from the diagonalization leaf, the local factor leaf and the proved truncated mass bound. -/
theorem vdecay_quadratic_bound_of_leaves :
    type_of% @LeanLab.Teravainen2016.vdecay_quadratic_bound := by
  refine ⟨21 / 5, by norm_num, ?_⟩
  intro w hw z hz q hq
  have hwBig : (5 : ℝ) ≤ wBig := by
    calc (5 : ℝ) ≤ 10 := by norm_num
      _ = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))
  have hw5 : 5 ≤ w := by exact_mod_cast (hwBig.trans hw)
  rw [vdq_selberg_diagonal hw5 hz hq]
  set U := ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q then
          envelopingH w a * envelopingH w b *
            |∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)|
        else 0) with hU
  have hg := vdq_density_pos hq
  have hG := envelopingG_one_le w hz
  have hG0 : 0 < envelopingG w 1 z := by linarith
  have hU0 : 0 ≤ U := by
    apply sum_nonneg; intro a _; apply sum_nonneg; intro b _
    split_ifs
    · have := envelopingH_nonneg w a
      have := envelopingH_nonneg w b
      positivity
    · exact le_refl 0
  have hloc := vdq_local_factor hw5 (z := z) hq
  rw [← hU] at hloc
  set S := (envelopingPrimeProduct w z).divisors.filter (fun n => Nat.Coprime n q) with hS
  have hsum : |∑ n ∈ S, envelopingH w n *
      ∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
        (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
          envelopingH w a * envelopingH w b *
            ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
        else 0)| ≤ envelopingG w 1 z * U := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ n ∈ S, (if (n : ℝ) ≤ z then envelopingH w n * U else 0) := by
          apply sum_le_sum
          intro n _
          rw [abs_mul, abs_of_nonneg (envelopingH_nonneg w n)]
          have hk := vdq_kernel_abs_le (w := w) (z := z) (q := q) (n := n)
          rw [← hU] at hk
          have hh := envelopingH_nonneg w n
          split_ifs at hk ⊢
          · exact mul_le_mul_of_nonneg_left hk hh
          · have : |∑ a ∈ q.divisors, ∑ b ∈ q.divisors,
                (if Nat.lcm a b = q ∧ ((n * a : ℕ) : ℝ) ≤ z ∧ ((n * b : ℕ) : ℝ) ≤ z then
                  envelopingH w a * envelopingH w b *
                    ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - 1 / envelopingH w p)
                else 0)| = 0 := le_antisymm hk (abs_nonneg _)
            rw [this, mul_zero]
      _ = (∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ z), envelopingH w n) * U := by
          rw [← sum_filter, sum_mul]
      _ ≤ envelopingG w 1 z * U :=
          mul_le_mul_of_nonneg_right (vdq_truncated_mass w q) hU0
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hg hG0)]
  calc 1 / (envelopingDensity w q * envelopingG w 1 z) * |_|
      ≤ 1 / (envelopingDensity w q * envelopingG w 1 z) * (envelopingG w 1 z * U) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = U / envelopingDensity w q := by field_simp
    _ ≤ (21 / 5 : ℝ) ^ q.primeFactors.card := by
        rw [div_le_iff₀ hg]; exact hloc

#print axioms vdq_truncated_mass
#print axioms vdq_density_pos
#print axioms vdq_kernel_abs_le
#print axioms vdecay_quadratic_bound_of_leaves

end LeanLab.Teravainen2016

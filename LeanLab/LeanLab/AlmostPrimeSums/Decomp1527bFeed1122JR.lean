/-
P0002 J.-R. Chen 1973, unit U-1527 file b, burst-20261122 feed1122 split of the two deep
main-term leaves `Decomp1527b.jr_mainSum_upper` and `Decomp1527b.jr_mainSum_lower`.

The split follows the proof of the linear sieve main term in Iwaniec-Kowalski, Section 6.4
equations (6.6)-(6.8) and Theorem 11.13, and Friedlander-Iwaniec, Opera de Cribro,
Section 6.3 and Chapter 11: the Rosser sum `Σ_{d∣P} λ^±_d g(d)` equals `V(z)` minus the
Buchstab tail `Σ_{e ∈ B^±} μ(e) g(e) V(p(e))`, where `B^±` is the set of first failures of the
Rosser cut-off and `p(e)` is the least prime factor of `e`; the sign of `μ(e)` on `B^±` is fixed
by the parity of the failing index; the analytic heart is the bound of the tail by
`V(z)(F(s) - 1 + O((log D)^{-1/3}))`, respectively `V(z)(1 - f(s) + O((log D)^{-1/3}))`.

This file imports `Decomp1527b`, which defines `rosserWeight` and `LinearDensity`, so the
original file cannot import it back; the parents are proved here as `jr_mainSum_upper_of_leaves`
and `jr_mainSum_lower_of_leaves`, with exactly the statements of the parents.

AI-written Lean code, Claude, 2026-11-22. Binary Goldbach is OPEN; nothing here is progress on it.
-/
import LeanLab.AlmostPrimeSums.Decomp1527b

namespace LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR
open Finset Real ArithmeticFunction BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a
open LeanLab.AlmostPrimeSums.Decomp1527b
attribute [local instance] Classical.propDecidable

/-- `λ_1 = 1` for Rosser's weights. Helper for IK (6.6)-(6.7). -/
private theorem jr_rw_one (D : ℝ) (b : Bool) : rosserWeight D b 1 = 1 := by
  simp [rosserWeight, decPrimes]

/-- A nonzero Rosser weight equals `μ(d)`, IK (6.30). -/
private theorem jr_rw_eq_moebius_of_ne (D : ℝ) (b : Bool) {d : ℕ} (h : rosserWeight D b d ≠ 0) :
    rosserWeight D b d = (moebius d : ℝ) := by
  unfold rosserWeight at *
  split_ifs at * with h1
  · rfl
  · exact absurd rfl h

/-- Rosser's weights vanish off squarefree `d`, IK (6.30). -/
private theorem jr_rw_nonsq (D : ℝ) (b : Bool) {d : ℕ} (h : ¬ Squarefree d) : rosserWeight D b d = 0 := by
  unfold rosserWeight; simp [h]

/-- Removing the least prime of a squarefree `n ≠ 1`, the induction step behind IK (6.6)-(6.7). -/
private theorem jr_split_least {n : ℕ} (hn : Squarefree n) (h1 : n ≠ 1) :
    n = n / n.minFac * n.minFac ∧ n / n.minFac < n ∧ Squarefree (n / n.minFac) ∧
    ∀ q ∈ (n / n.minFac).primeFactors, n.minFac < q := by
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  have hn0 : n ≠ 0 := hn.ne_zero
  have hed : n = n / n.minFac * n.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
  have hde : n / n.minFac ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  refine ⟨hed, Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt, hn.squarefree_of_dvd hde, ?_⟩
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hle : n.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le (hqd.trans hde)
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have h2 : n.minFac * n.minFac ∣ n / n.minFac * n.minFac := Nat.mul_dvd_mul_right (h ▸ hqd) _
    rw [← hed] at h2
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hn _ h2))

/-- The divisors of `m p` prime to `p` are the divisors of `m`, when `p` is below every prime of `m`. -/
private theorem jr_divisors_filter_not_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hmin : ∀ q ∈ m.primeFactors, p < q) :
    (m * p).divisors.filter (fun d => ¬ p ∣ d) = m.divisors := by
  have hpm : ¬ p ∣ m := fun h =>
    lt_irrefl p (hmin p (Nat.mem_primeFactors.mpr ⟨hp, h, hm⟩))
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hpd⟩
    exact ⟨((Nat.Coprime.dvd_mul_right ((hp.coprime_iff_not_dvd.mpr hpd).symm)).mp hd), hm⟩
  · rintro ⟨hd, -⟩
    exact ⟨⟨hd.mul_right p, mul_ne_zero hm hp.ne_zero⟩, fun h => hpm (h.trans hd)⟩

/-- `μ(d p) g(d p) = -g(p) μ(d) g(d)` for a prime `p ∤ d` and multiplicative `g`. -/
private theorem jr_mu_g_mul {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {d p : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) :
    (moebius (d * p) : ℝ) * g (d * p) = -(g p * ((moebius d : ℝ) * g d)) := by
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp,
    hg.map_mul_of_coprime hcop]
  push_cast; ring

/-- Appending a new least prime `p` makes it the least prime factor. -/
private theorem jr_minFac_mul_smallest {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime)
    (hmin : ∀ q ∈ d.primeFactors, p < q) : (d * p).minFac = p := by
  have h1 : d * p ≠ 1 := by
    intro h; exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left h)
  have hq := Nat.minFac_prime h1
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p d)) ?_
  rcases (Nat.Prime.dvd_mul hq).mp (Nat.minFac_dvd (d * p)) with h | h
  · exact (hmin _ (Nat.mem_primeFactors.mpr ⟨hq, h, hd⟩)).le
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).ge

/-- One Euler factor of the inner sum `Σ_{f ∣ P(r)} μ(f) g(f)`, IK (6.8). -/
private theorem jr_inner_step {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {m p : ℕ} (hm : m ≠ 0)
    (hp : p.Prime) (hmin : ∀ q ∈ m.primeFactors, p < q) (r : ℕ) (hr : p < r) :
    ∑ f ∈ (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < r),
        (moebius f : ℝ) * g f =
      (1 - g p) * ∑ f ∈ m.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < r),
        (moebius f : ℝ) * g f := by
  rw [Finset.sum_filter, Finset.sum_filter,
    sum_divisors_pair_of_squarefree_support (m * p) p (mul_ne_zero hm hp.ne_zero) hp
      (dvd_mul_left p m) _ (fun d hd => by simp [moebius_eq_zero_of_not_squarefree hd]),
    jr_divisors_filter_not_dvd hm hp hmin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfm := Nat.dvd_of_mem_divisors hf
  have hpf : ¬ p ∣ f := fun h => lt_irrefl p
    (hmin p (Nat.mem_primeFactors.mpr ⟨hp, h.trans hfm, hm⟩))
  have hf0 : f ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hf)
  have hpfac : (f * p).primeFactors = f.primeFactors ∪ {p} := by
    rw [Nat.primeFactors_mul hf0 hp.ne_zero, hp.primeFactors]
  have hiff : (∀ q ∈ (f * p).primeFactors, q < r) ↔ ∀ q ∈ f.primeFactors, q < r := by
    rw [hpfac]; simp [hr]
  rw [if_congr hiff rfl rfl, jr_mu_g_mul hg hp hpf]
  split_ifs <;> ring

/-- Induction step for the regrouping identity IK (6.6)-(6.7): adjoining a new least prime `p`. -/
private theorem jr_regroup_step (D : ℝ) (b : Bool) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative)
    {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) (hmin : ∀ q ∈ m.primeFactors, p < q)
    (ih : ∑ d ∈ m.divisors, ((moebius d : ℝ) - rosserWeight D b d) * g d =
      ∑ e ∈ m.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (moebius e : ℝ) * g e *
          ∑ f ∈ m.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < e.minFac),
            (moebius f : ℝ) * g f) :
    ∑ d ∈ (m * p).divisors, ((moebius d : ℝ) - rosserWeight D b d) * g d =
      ∑ e ∈ (m * p).divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (moebius e : ℝ) * g e *
          ∑ f ∈ (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < e.minFac),
            (moebius f : ℝ) * g f := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hn0 : m * p ≠ 0 := mul_ne_zero hm0 hp.ne_zero
  rw [Finset.sum_filter] at ih ⊢
  rw [sum_divisors_pair_of_squarefree_support (m * p) p hn0 hp (dvd_mul_left p m) _
      (fun d hd => by simp [moebius_eq_zero_of_not_squarefree hd, jr_rw_nonsq D b hd]),
    sum_divisors_pair_of_squarefree_support (m * p) p hn0 hp (dvd_mul_left p m) _
      (fun d hd => by simp [moebius_eq_zero_of_not_squarefree hd]),
    jr_divisors_filter_not_dvd hm0 hp hmin]
  let Y : ℕ → ℝ := fun d =>
    if ¬ ((b = true ↔ (decPrimes d).length % 2 = 0) → (d : ℝ) * (p : ℝ) ^ 3 < D)
    then -(g p * (rosserWeight D b d * g d)) else 0
  have hL : ∀ d ∈ m.divisors,
      ((moebius d : ℝ) - rosserWeight D b d) * g d +
        ((moebius (d * p) : ℝ) - rosserWeight D b (d * p)) * g (d * p) =
      (1 - g p) * (((moebius d : ℝ) - rosserWeight D b d) * g d) + Y d := by
    intro d hd
    have hdm := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hdsq : Squarefree d := hm.squarefree_of_dvd hdm
    have hdmin : ∀ q ∈ d.primeFactors, p < q := fun q hq =>
      hmin q (Nat.primeFactors_mono hdm hm0 hq)
    have hpd : ¬ p ∣ d := fun h => lt_irrefl p
      (hdmin p (Nat.mem_primeFactors.mpr ⟨hp, h, hd0⟩))
    have hmg := jr_mu_g_mul hg hp hpd
    have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
    simp only [sub_mul]
    rw [hmg, rosserWeight_mul_smallest D b hdsq hp hdmin, hg.map_mul_of_coprime hcop]
    have hwd : rosserWeight D b d ≠ 0 → rosserWeight D b d = (moebius d : ℝ) :=
      jr_rw_eq_moebius_of_ne D b
    simp only [Y]
    split_ifs with hc
    · ring
    · by_cases h0 : rosserWeight D b d = 0
      · rw [h0]; ring
      · rw [hwd h0]; ring
  have hR : ∀ d ∈ m.divisors,
      ((if rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 then
        (moebius d : ℝ) * g d *
          ∑ f ∈ (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < d.minFac),
            (moebius f : ℝ) * g f else 0) +
      (if rosserWeight D b (d * p) = 0 ∧ rosserWeight D b (d * p / (d * p).minFac) ≠ 0 then
        (moebius (d * p) : ℝ) * g (d * p) *
          ∑ f ∈ (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < (d * p).minFac),
            (moebius f : ℝ) * g f else 0)) =
      (1 - g p) * (if rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 then
        (moebius d : ℝ) * g d *
          ∑ f ∈ m.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < d.minFac),
            (moebius f : ℝ) * g f else 0) + Y d := by
    intro d hd
    have hdm := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hdsq : Squarefree d := hm.squarefree_of_dvd hdm
    have hdmin : ∀ q ∈ d.primeFactors, p < q := fun q hq =>
      hmin q (Nat.primeFactors_mono hdm hm0 hq)
    have hpd : ¬ p ∣ d := fun h => lt_irrefl p
      (hdmin p (Nat.mem_primeFactors.mpr ⟨hp, h, hd0⟩))
    have hmf : (d * p).minFac = p := jr_minFac_mul_smallest hd0 hp hdmin
    have hone : (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < p) = {1} := by
      ext f
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hf, -⟩, hq⟩
        by_contra hf1
        have hqp := Nat.minFac_prime hf1
        have hf0 : f ≠ 0 := by rintro rfl; exact hn0 (Nat.eq_zero_of_zero_dvd hf)
        have := hq _ (Nat.mem_primeFactors.mpr ⟨hqp, Nat.minFac_dvd f, hf0⟩)
        rcases (Nat.Prime.dvd_mul hqp).mp ((Nat.minFac_dvd f).trans hf) with h | h
        · exact lt_asymm this (hmin _ (Nat.mem_primeFactors.mpr ⟨hqp, h, hm0⟩))
        · exact lt_irrefl _ (((Nat.prime_dvd_prime_iff_eq hqp hp).mp h) ▸ this)
      · rintro rfl
        exact ⟨⟨one_dvd _, hn0⟩, by simp⟩
    rw [hmf, Nat.mul_div_cancel d hp.pos, hone, Finset.sum_singleton, jr_mu_g_mul hg hp hpd]
    simp only [moebius_apply_one, Int.cast_one, hg.map_one, mul_one]
    have hfirst : (if rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 then
        (moebius d : ℝ) * g d *
          ∑ f ∈ (m * p).divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < d.minFac),
            (moebius f : ℝ) * g f else 0) =
      (1 - g p) * (if rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 then
        (moebius d : ℝ) * g d *
          ∑ f ∈ m.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < d.minFac),
            (moebius f : ℝ) * g f else 0) := by
      by_cases hd1 : d = 1
      · subst hd1; simp [jr_rw_one]
      · have hlt : p < d.minFac := hdmin _
          (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd1, Nat.minFac_dvd d, hd0⟩)
        rw [jr_inner_step hg hm0 hp hmin _ hlt]
        split_ifs <;> ring
    rw [hfirst, rosserWeight_mul_smallest D b hdsq hp hdmin]
    have hwd : rosserWeight D b d ≠ 0 → rosserWeight D b d = (moebius d : ℝ) :=
      jr_rw_eq_moebius_of_ne D b
    simp only [Y]
    congr 1
    split_ifs with h1 h2 h2 <;> simp_all
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih]

/-- The regrouping identity IK (6.6)-(6.7) for any squarefree `n` and multiplicative `g`, by
induction removing the least prime. -/
private theorem jr_regroup_general (D : ℝ) (b : Bool) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative)
    (n : ℕ) (hn : Squarefree n) :
    ∑ d ∈ n.divisors, ((moebius d : ℝ) - rosserWeight D b d) * g d =
      ∑ e ∈ n.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (moebius e : ℝ) * g e *
          ∑ f ∈ n.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < e.minFac),
            (moebius f : ℝ) * g f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      simp [jr_rw_one, Finset.filter_singleton]
    · obtain ⟨hed, hlt, hmsq, hmin⟩ := jr_split_least hn h1
      have := jr_regroup_step D b hg hmsq (Nat.minFac_prime h1) hmin (ih _ hlt hmsq)
      rwa [← hed] at this

/-- LEAF: Iwaniec-Kowalski (6.6)-(6.7), Opera de Cribro Section 6.3, regrouping of the divisors
that fail the Rosser cut-off. Class MEDIUM, a finite combinatorial identity. Every `d ∣ P` with
`λ_d = 0` factors uniquely as `d = e f` with `e` its prefix of largest primes up to the first
failing prime, so `e ∈ B^b`, and `f ∣ P` having all prime factors below `p(e)`; conversely each
such `e f` fails. Hence `Σ_{d∣P} (μ(d) - λ^b_d) g(d) = Σ_{e ∈ B^b} μ(e) g(e) Σ_{f ∣ P(p(e))} μ(f) g(f)`. -/
private theorem jr_rosser_failure_regroup (s : BoundingSieve) (D : ℝ) (b : Bool) :
    ∑ d ∈ s.prodPrimes.divisors, ((ArithmeticFunction.moebius d : ℝ) - rosserWeight D b d) * s.nu d =
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (ArithmeticFunction.moebius e : ℝ) * s.nu e *
          ∑ f ∈ s.prodPrimes.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < e.minFac),
            (ArithmeticFunction.moebius f : ℝ) * s.nu f :=
  jr_regroup_general D b s.nu_mult _ s.prodPrimes_squarefree

/-- LEAF: Iwaniec-Kowalski (6.8), the Euler product for the sifting function at `p`:
`Σ_{f ∣ P, all prime factors of f below p} μ(f) g(f) = ∏_{q ∣ P, q < p} (1 - g(q)) = V(p)`.
Class EASY, from multiplicativity of `g` and `Squarefree P`. -/
private theorem jr_sum_moebius_below_eq_prod (s : BoundingSieve) (p : ℕ) :
    ∑ f ∈ s.prodPrimes.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < p),
        (ArithmeticFunction.moebius f : ℝ) * s.nu f =
      ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q) := by
  set S := s.prodPrimes.primeFactors.filter (fun q => q < p) with hS
  have hSP : ∀ q ∈ S, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_squarefree.ne_zero
  have hnP : (∏ q ∈ S, q) ∣ s.prodPrimes := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hnsq : Squarefree (∏ q ∈ S, q) := s.prodPrimes_squarefree.squarefree_of_dvd hnP
  have hpf : (∏ q ∈ S, q).primeFactors = S := Nat.primeFactors_prod hSP
  have hdiv : (∏ q ∈ S, q).divisors =
      s.prodPrimes.divisors.filter (fun f => ∀ q ∈ f.primeFactors, q < p) := by
    ext f
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hf, hn0⟩
      refine ⟨⟨hf.trans hnP, hP0⟩, fun q hq => ?_⟩
      have : q ∈ (∏ q ∈ S, q).primeFactors := Nat.primeFactors_mono hf hn0 hq
      rw [hpf] at this
      exact (Finset.mem_filter.mp this).2
    · rintro ⟨⟨hfP, -⟩, hq⟩
      refine ⟨?_, hnsq.ne_zero⟩
      have hfsq : Squarefree f := s.prodPrimes_squarefree.squarefree_of_dvd hfP
      rw [← Nat.prod_primeFactors_of_squarefree hfsq]
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun q hqf => ?_
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hfP hP0 hqf, hq q hqf⟩
  have key := s.nu_mult.prodPrimeFactors_one_sub_of_squarefree _ hnsq
  rw [hpf] at key
  rw [← hdiv, key]

/-- LEAF: Iwaniec-Kowalski (6.6)-(6.8), Buchstab decomposition of a Rosser sum; Opera de Cribro
Section 6.3. Class MEDIUM, a finite combinatorial identity. For every level `D` and either
sign `b`, `Σ_{d∣P} λ^b_d g(d) = V(P) - Σ_{e ∈ B^b} μ(e) g(e) V(p(e))`, where `B^b` is the set of
divisors `e ∣ P` that fail the Rosser cut-off while `e / p(e)` passes it, `p(e) = e.minFac` is
the least prime factor, and `V(p) = ∏_{q ∣ P, q < p} (1 - g(q))`. Proof: every `d ∣ P` failing
the cut-off factors uniquely as `d = e f` with `e ∈ B^b` its prefix up to the first failing
prime and `f ∣ P(p(e))`, and `Σ_{f ∣ P(p)} μ(f) g(f) = V(p)`. -/
theorem rosser_mainSum_buchstab (s : BoundingSieve) (D : ℝ) (b : Bool) :
    s.mainSum (rosserWeight D b) = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) -
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (ArithmeticFunction.moebius e : ℝ) * s.nu e *
          ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
  have h1 := s.nu_mult.prodPrimeFactors_one_sub_of_squarefree _ s.prodPrimes_squarefree
  have h2 := jr_rosser_failure_regroup s D b
  simp only [jr_sum_moebius_below_eq_prod] at h2
  rw [h1, ← h2, ← Finset.sum_sub_distrib]
  unfold BoundingSieve.mainSum
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- LEAF: Iwaniec-Kowalski (6.30) and the remark after it, parity of the first failure of the
Rosser cut-off; Opera de Cribro Section 6.3. Class MEDIUM. If `e ∣ P` fails the cut-off while
`e / p(e)` passes it, the failing index is the last one, so the number of prime factors of `e`
is odd for the upper weights and even for the lower weights: `μ(e) = -1` for `b = true` and
`μ(e) = 1` for `b = false`. -/
theorem moebius_of_first_failure (s : BoundingSieve) (D : ℝ) (b : Bool) {e : ℕ}
    (he : e ∈ s.prodPrimes.divisors.filter
      (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0)) :
    (ArithmeticFunction.moebius e : ℝ) = if b = true then -1 else 1 := by
  obtain ⟨hediv, hw0, hw1⟩ := Finset.mem_filter.mp he
  have hdvdP : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hediv
  have hsq : Squarefree e := Squarefree.squarefree_of_dvd hdvdP s.prodPrimes_squarefree
  have hne1 : e ≠ 1 := by
    rintro rfl
    rw [Nat.minFac_one, Nat.div_one] at hw1
    exact hw1 hw0
  have hp : e.minFac.Prime := Nat.minFac_prime hne1
  obtain ⟨d, hdef⟩ : ∃ d, d = e / e.minFac := ⟨_, rfl⟩
  rw [← hdef] at hw1
  have hed : e = d * e.minFac := by
    rw [hdef]; exact (Nat.div_mul_cancel (Nat.minFac_dvd e)).symm
  have hde : d ∣ e := ⟨e.minFac, hed⟩
  have hdsq : Squarefree d := hsq.squarefree_of_dvd hde
  have hmin : ∀ q ∈ d.primeFactors, e.minFac < q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hle : e.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le (hqd.trans hde)
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : e.minFac * e.minFac ∣ d * e.minFac := Nat.mul_dvd_mul_right (h ▸ hqd) _
      rw [← hed] at h2
      have := Nat.isUnit_iff.mp (hsq _ h2)
      exact hp.one_lt.ne' this
  have hw := rosserWeight_mul_smallest D b hdsq hp hmin
  rw [← hed] at hw
  rw [hw] at hw0
  by_cases hc : ((b = true ↔ (decPrimes d).length % 2 = 0) →
      (d : ℝ) * (e.minFac : ℝ) ^ 3 < D)
  · rw [if_pos hc, neg_eq_zero] at hw0
    exact absurd hw0 hw1
  obtain ⟨hpar, -⟩ := not_imp.mp hc
  have hnot : ¬ e.minFac ∣ d := fun h =>
    lt_irrefl _ (hmin _ (Nat.mem_primeFactors.mpr ⟨hp, h, hdsq.ne_zero⟩))
  have hcop : d.Coprime e.minFac := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hmue : (moebius e : ℝ) = -(moebius d : ℝ) := by
    rw [hed, isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp]
    push_cast
    ring
  have hcard : cardFactors d = (decPrimes d).length := by
    have hh := (cardDistinctFactors_eq_cardFactors_iff_squarefree hdsq.ne_zero).mpr hdsq
    rw [← hh]
    simp only [decPrimes, Finset.length_sort, ← Nat.toFinset_factors,
      List.card_toFinset, cardDistinctFactors_apply]
  have hmu : (moebius d : ℝ) = (-1 : ℝ) ^ (decPrimes d).length := by
    rw [moebius_apply_of_squarefree hdsq]
    push_cast
    rw [hcard]
  rw [hmue, hmu, neg_one_pow_eq_pow_mod_two]
  cases b
  · have h1 : (decPrimes d).length % 2 = 1 := by simp at hpar; omega
    simp [h1]
  · have h0 : (decPrimes d).length % 2 = 0 := by simpa using hpar
    simp [h0]

/-- LEAF: Iwaniec-Kowalski Theorem 11.13 and its proof via the iterated
Buchstab bounds `T_n` and the delay differential equations for `F`, `f`; Halberstam-Richert
Theorem 8.4; Opera de Cribro Chapter 11. Class HARD. Upper Buchstab tail: given `K ≥ 0` there
is `C > 0` with `Σ_{e ∈ B^+} g(e) V(p(e)) ≤ V(z)(F(s) - 1 + C (log D)^{-1/3})`,
`s = log D / log z`, for every sieve problem with all primes of `P` below `z`, density
`Ω₁(K)` and `2 ≤ z ≤ D ≤ z⁵`. -/
theorem rosser_upper_tail_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D true e = 0 ∧ rosserWeight D true (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) - 1 + C * log D ^ (-(1 / 3 : ℝ))) := by
  sorry

/-- LEAF: Iwaniec-Kowalski Theorem 11.13 and its proof, lower half; Halberstam-Richert
Theorem 8.3; Opera de Cribro Chapter 11. Class HARD. Lower Buchstab tail: given `K ≥ 0` there
is `C > 0` with `Σ_{e ∈ B^-} g(e) V(p(e)) ≤ V(z)(1 - f(s) + C (log D)^{-1/3})`,
`s = log D / log z`, for every sieve problem with all primes of `P` below `z`, density
`Ω₁(K)`, `2 ≤ z` and `z² ≤ D ≤ z⁴`. -/
theorem rosser_lower_tail_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D false e = 0 ∧ rosserWeight D false (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (1 - fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  sorry

/-- The Rosser sum in terms of the unsigned Buchstab tail, from the two combinatorial leaves. -/
theorem rosser_mainSum_eq_tail (s : BoundingSieve) (D : ℝ) (b : Bool) :
    s.mainSum (rosserWeight D b) = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) -
      (if b = true then -1 else 1) *
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
  rw [rosser_mainSum_buchstab, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [moebius_of_first_failure s D b he, mul_assoc]

/-- **Parent `Decomp1527b.jr_mainSum_upper`, assembled from the leaves** `rosser_mainSum_buchstab`,
`moebius_of_first_failure`, `rosser_upper_tail_le`. Same statement as the parent. -/
theorem jr_mainSum_upper_of_leaves (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      s.mainSum (rosserWeight D true) ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, h⟩ := rosser_upper_tail_le K hK
  refine ⟨C, hC, fun s z D hz hzD hDz hP hden => ?_⟩
  have ht := h s z D hz hzD hDz hP hden
  rw [rosser_mainSum_eq_tail]
  simp only [if_true]
  linarith

/-- **Parent `Decomp1527b.jr_mainSum_lower`, assembled from the leaves** `rosser_mainSum_buchstab`,
`moebius_of_first_failure`, `rosser_lower_tail_le`. Same statement as the parent. -/
theorem jr_mainSum_lower_of_leaves (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ))) ≤ s.mainSum (rosserWeight D false) := by
  obtain ⟨C, hC, h⟩ := rosser_lower_tail_le K hK
  refine ⟨C, hC, fun s z D hz hzD hDz hP hden => ?_⟩
  have ht := h s z D hz hzD hDz hP hden
  rw [rosser_mainSum_eq_tail]
  simp only [Bool.false_eq_true, if_false]
  linarith

end LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR

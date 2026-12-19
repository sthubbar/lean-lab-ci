/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the MEDIUM LEAF `T131SixPrimeNonprincipal1208.leaf_sixPrime_nonprincipal_summation`, on
branch claude/BHP1997-S3-01-nonprinc. The declaration `sixPrime_nonprincipal_summation_of_leaf`
has its exact statement and is proved from one new LEAF piece and a proved twisted count swap:
- the twisted p6 sum bound: the sum over ordered prime 5 tuples of chi of m times the twisted
  sum over the primes p6 is at most the I1 width times every power of log x, MEDIUM.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131SixPrimeChar1208
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeTwisted1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-- P0069 page 42, the ordered prime 5 tuples p1 at most p5, each at most x, with exponents
in D, over which the page 42 integral is a Riemann sum. -/
local notation "tuples5" D:max x:max => ((Fintype.piFinset fun _ : Fin 5 => Finset.range (⌊x⌋₊ + 1)).filter
  (fun t : Fin 5 → ℕ => (∀ i, (t i).Prime) ∧ Monotone t ∧
    D (fun i : Fin 5 => Real.log (t i : ℝ) / Real.log x)))

/-- P0069 page 42, the primes p6 at least p5 that complete the 5 tuple t to a product in I1. -/
local notation "p6set" t:max x:max => ((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ =>
  p.Prime ∧ t 4 ≤ p ∧ (∏ i, t i) * p ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊))

/-- P0069 page 42, the twisted count swap: the sum over I1 of the six prime count against chi
is the sum over ordered prime 5 tuples of chi of m times the sum of chi over the primes p6, by
the bijection of `T131SixPrimeCountSwap1208.sixPrime_count_swap` and the multiplicativity of chi. -/
theorem sixPrime_twisted_swap (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ) (hx : 2 ≤ x) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (((sixPrime D) x k : ℝ) : ℂ) * χ (k : ZMod q) =
      ∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) * ∑ p ∈ p6set t x, χ (p : ZMod q) := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨fun i => a.2 i.castSucc, a.2 5⟩)
    (fun b _ => ⟨(∏ i, b.1 i) * b.2, Fin.snoc b.1 b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors,
      Finset.mem_Ioc, Finset.mem_range] at h ⊢
    obtain ⟨⟨hk1, hk2⟩, hdiv, hprod, hDn, hpr, h45⟩ := h
    have hk0 : k ≠ 0 := by omega
    have hle : ∀ i, n i ≤ ⌊x⌋₊ := fun i => (Nat.le_of_dvd (by omega) (hdiv i).1).trans hk2
    have hreg := hD _ hDn
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
    have hmono : ∀ i j : Fin 6, Real.log (n i) / Real.log x ≤ Real.log (n j) / Real.log x →
        n i ≤ n j := by
      intro i j hij
      rw [div_le_div_iff_of_pos_right hlx] at hij
      have := (Real.log_le_log_iff (by exact_mod_cast (hpr i).pos)
        (by exact_mod_cast (hpr j).pos)).1 hij
      exact_mod_cast this
    have hp6 : (∏ i, n (Fin.castSucc i)) * n 5 = k := by
      rw [← hprod]; exact (Fin.prod_univ_castSucc n).symm
    refine ⟨⟨fun i => by have := hle i.castSucc; omega, fun i => hpr _, ?_, hDn⟩,
      by have := hle 5; omega, hpr 5, h45, ?_, ?_⟩
    · rw [Fin.monotone_iff_le_succ]
      intro i
      match i with
      | 0 => exact hmono 0 1 hreg.1
      | 1 => exact hmono 1 2 hreg.2.1
      | 2 => exact hmono 2 3 hreg.2.2.1
      | 3 => exact hmono 3 4 hreg.2.2.2.1
    · rw [hp6]; exact hk1
    · rw [hp6]; exact hk2
  · rintro ⟨t, p⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors,
      Finset.mem_Ioc, Finset.mem_range] at h ⊢
    obtain ⟨⟨_, htp, _, hDt⟩, _, hp, h4p, hm1, hm2⟩ := h
    have hk0 : (∏ i, t i) * p ≠ 0 := by omega
    refine ⟨⟨hm1, hm2⟩, fun i => ⟨?_, hk0⟩, ?_, ?_, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact dvd_mul_left _ _
      · simp only [Fin.snoc_castSucc]
        exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_right _
    · rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]; exact hDt
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; exact hp
      · simp only [Fin.snoc_castSucc]; exact htp j
    · exact h4p
  · rintro ⟨k, n⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter] at h
    obtain ⟨_, _, hprod, _⟩ := h
    have : Fin.snoc (fun i : Fin 5 => n i.castSucc) (n 5) = n := Fin.snoc_init_self n
    simp only [Sigma.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [← hprod]; exact (Fin.prod_univ_castSucc n).symm
    · rw [this]
  · rintro ⟨t, p⟩ _
    have h5 : (Fin.snoc t p : Fin 6 → ℕ) 5 = p := Fin.snoc_last (α := fun _ => ℕ) p t
    simp only [Fin.snoc_castSucc, h5]
  · rintro ⟨k, n⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter] at h
    obtain ⟨_, _, hprod, _⟩ := h
    have hp6 : (∏ i, n (Fin.castSucc i)) * n 5 = k := by
      rw [← hprod]; exact (Fin.prod_univ_castSucc n).symm
    simp only
    rw [← map_mul, ← Nat.cast_mul, hp6]

/-- LEAF: P0069 page 42, the twisted p6 sum. Class MEDIUM. For each tuple with product m the
primes p6 run over an interval ending at x over m, which lies between x to the 1 over 6 and x
in the region, so the short interval Siegel Walfisz bound at a larger exponent gives C over m
times the width times log x to the power minus A for the inner sum; the sum of 1 over m over the
tuples is at most a power of log x. -/
theorem leaf_twisted_p6_sum (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) * ∑ p ∈ p6set t x, χ (p : ZMod q)‖ ≤
          C * referenceWidth x * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, h⟩ := T131SixPrimeChar1208.leaf_sixPrime_nonprincipal D hD A hA
  refine ⟨C, max X 2, fun x hx q hq hqA χ hχ => ?_⟩
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hw : 0 < referenceWidth x := referenceWidth_pos (by linarith)
  have ha := h x ((le_max_left _ _).trans hx) q hq hqA χ hχ
  unfold referenceAverage at ha
  rw [sixPrime_twisted_swap D hD x hx2 χ, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, div_le_iff₀ hw] at ha
  simpa only [mul_right_comm] using ha

/-- P0069 page 42, the exact statement of
`T131SixPrimeNonprincipal1208.leaf_sixPrime_nonprincipal_summation`, proved from the LEAF above
and the twisted count swap. -/
theorem sixPrime_nonprincipal_summation_of_leaf (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (sixPrime D) x χ‖ ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, h⟩ := leaf_twisted_p6_sum D hD hSW A hA
  refine ⟨C, max X 2, fun x hx q hq hqA χ hχ => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hw : 0 < referenceWidth x := by unfold referenceWidth; positivity
  unfold referenceAverage
  rw [sixPrime_twisted_swap D hD x hx2 χ, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, div_le_iff₀ hw]
  have := h x (le_trans (le_max_left _ _) hx) q hq hqA χ hχ
  linarith

end LeanLab.BHP1997.T131SixPrimeTwisted1208

#print axioms LeanLab.BHP1997.T131SixPrimeTwisted1208.sixPrime_twisted_swap
#print axioms LeanLab.BHP1997.T131SixPrimeTwisted1208.sixPrime_nonprincipal_summation_of_leaf

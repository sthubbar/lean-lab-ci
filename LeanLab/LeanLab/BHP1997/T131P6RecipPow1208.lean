/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

A second reduction of the MEDIUM LEAF `T131P6Interval1208.leaf_twisted_interval_sum`, on branch
claude/BHP1997-S3-01-interval. The declaration `twisted_interval_sum_of_per_tuple` has its exact
statement and is proved from the per tuple LEAF alone, the same statement as
`T131P6PerTuple1208.leaf_twisted_per_tuple`, repeated so that this file merges on its own. The
reciprocal sum is bounded here, in `tuples5_recip_le`, by 3 to the 5 times log x to the 5, from
the proved bound `S4Rough.sum_inv_primes_le`; the per tuple LEAF at exponent A plus 4 absorbs
that power. So the EASY LEAF `leaf_tuples5_recip_sum` is not needed on this route.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131PrincipalKernel1208
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.S4RoughMertens

import LeanLab.BHP1997.T131SixPrimeNonprincipal1208

namespace LeanLab.BHP1997.T131P6RecipPow1208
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

/-- LEAF: P0069 page 42, the per tuple twisted bound. Class MEDIUM. For a tuple with product m
the primes run over an integer interval ending at the floor of x over m, at least x to the 1
over 6 in the region; the short interval Siegel Walfisz bound at exponent A plus 1, with w the
floor of x over m, gives C times 1 over m times the width times log x to the power minus A
minus 1. -/
theorem leaf_twisted_per_tuple (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t ∈ tuples5 D x, ‖∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * (1 / ∏ i, (t i : ℝ)) * referenceWidth x * Real.log x ^ (-(A + 1)) := by
  intro A hA
  obtain ⟨C, X, hC⟩ := hSW (A + 1) (by linarith)
  refine ⟨C, max X (Real.exp 1), fun x hx q hq hqA χ hχ t ht => ?_⟩
  have hX : X ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hxe
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hxe
  have hq' : (q : ℝ) ≤ Real.log x ^ (A + 1) :=
    hqA.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  obtain ⟨_, hp, _, hd⟩ := Finset.mem_filter.mp ht
  have hr := hD _ hd
  have hR := (T131PrincipalKernel1208.region42_bounds hr).2
  let m : ℕ := ∏ i, t i
  let w : ℝ := x / m
  let u : ℝ := max ((t 4 - 1 : ℕ) : ℝ) ((x - referenceWidth x) / m)
  have hm : 0 < m := Finset.prod_pos fun i _ => (hp i).pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hwm : w ≤ x := div_le_self hx0.le hm1
  have hw0 : 0 < w := div_pos hx0 hm0
  have hlogm : Real.log (m : ℝ) = ∑ i, Real.log (t i : ℝ) := by
    rw [show (m : ℝ) = ∏ i, (t i : ℝ) from Nat.cast_prod _ _, Real.log_prod]
    exact fun i _ => by exact_mod_cast (hp i).ne_zero
  have hlogw : Real.log w = (1 - ∑ i, Real.log (t i : ℝ) / Real.log x) * Real.log x := by
    rw [show w = x / m from rfl, Real.log_div hx0.ne' hm0.ne', hlogm, ← Finset.sum_div]
    field_simp
  have hwlow : x ^ (0.15 : ℝ) ≤ w := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) hw0).mp
    rw [Real.log_rpow hx0, hlogw]
    exact mul_le_mul_of_nonneg_right (show (0.15 : ℝ) ≤
      1 - ∑ i, Real.log (t i : ℝ) / Real.log x by linarith only [hR]) hL.le
  have h4 : (t 4 : ℝ) ≤ w := by
    apply (Real.log_le_log_iff (by exact_mod_cast (hp 4).pos) hw0).mp
    rw [hlogw]
    exact (div_le_iff₀ hL).mp hr.2.2.2.2.1
  have h4' : ((t 4 - 1 : ℕ) : ℝ) ≤ (t 4 : ℝ) := by exact_mod_cast Nat.sub_le (t 4) 1
  have huw : u ≤ w := max_le (h4'.trans h4)
    (div_le_div_of_nonneg_right (sub_le_self _ (referenceWidth_pos hx0).le) hm0.le)
  have huEq : ⌊u⌋₊ = max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / m) := by
    dsimp only [u]
    rw [(show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_le_floor h).map_max,
      Nat.floor_natCast, Nat.floor_div_natCast]
  have hW : ⌊w⌋₊ = ⌊x⌋₊ / m := Nat.floor_div_natCast x m
  have hwx : w / x = 1 / ∏ i, (t i : ℝ) := by
    rw [← Nat.cast_prod]
    change (x / (m : ℝ)) / x = 1 / (m : ℝ)
    field_simp
  have h := hC x hX q hq hq' χ hχ u w hwlow hwm huw
  rwa [huEq, hW, hwx] at h

/-- P0069 page 42, the reciprocal sum over the tuples is at most 3 to the 5 times log x to the
5: it is at most the fifth power of the sum of 1 over p for p at most x, which is at most 1
plus log of the floor of x plus 1. -/
theorem tuples5_recip_le (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (hx : 3 ≤ x) :
    ∑ t ∈ tuples5 D x, 1 / ∏ i, (t i : ℝ) ≤ 3 ^ 5 * Real.log x ^ 5 := by
  set P := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  have hsub : tuples5 D x ⊆ Fintype.piFinset fun _ : Fin 5 => P := by
    intro t ht
    obtain ⟨hr, hp, _⟩ := Finset.mem_filter.1 ht
    rw [Fintype.mem_piFinset] at hr ⊢
    exact fun i => Finset.mem_filter.2 ⟨hr i, hp i⟩
  have h1 : ∑ t ∈ tuples5 D x, 1 / ∏ i, (t i : ℝ) ≤
      ∑ t ∈ Fintype.piFinset (fun _ : Fin 5 => P), ∏ i, ((t i : ℕ) : ℝ)⁻¹ := by
    simp only [one_div, ← Finset.prod_inv_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ t ∈ Fintype.piFinset (fun _ : Fin 5 => P), ∏ i, ((t i : ℕ) : ℝ)⁻¹ =
      (∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹) ^ 5 := by
    rw [← Finset.prod_univ_sum (fun _ : Fin 5 => P) (fun _ p => ((p : ℕ) : ℝ)⁻¹)]
    simp
  have h3 := LeanLab.BHP1997.S4Rough.sum_inv_primes_le (⌊x⌋₊ + 1) (by omega)
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact Real.exp_one_lt_d9.trans_le (by norm_num) |>.trans_le hx
  have h4 : 1 + Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    have hf : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by
      push_cast; linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ x)]
    have := Real.log_le_log (by positivity) hf
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ ∑ p ∈ P, ((p : ℕ) : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (3 * Real.log x) ^ 5 := pow_le_pow_left₀ h0 (h3.trans h4) 5
    _ = 3 ^ 5 * Real.log x ^ 5 := by ring

/-- P0069 page 42, the exact statement of `T131P6Interval1208.leaf_twisted_interval_sum`, proved
from the per tuple LEAF above and `tuples5_recip_le`. -/
theorem twisted_interval_sum_of_per_tuple (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) *
            ∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * referenceWidth x * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ := leaf_twisted_per_tuple D hD hSW (A + 4) (by linarith)
  refine ⟨max C1 0 * 3 ^ 5, max X1 3, fun x hx q hq hqA χ hχ => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hw : 0 < referenceWidth x := by unfold referenceWidth; positivity
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans_le (by norm_num)).le.trans hx3
  have hL : 0 < Real.log x := by linarith
  have hqA' : (q : ℝ) ≤ Real.log x ^ (A + 4) :=
    hqA.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  set w := referenceWidth x
  set L := Real.log x
  have hK : 0 ≤ max C1 0 * w * L ^ (-(A + 4 + 1)) := by positivity
  calc _ ≤ ∑ t ∈ tuples5 D x, ‖χ ((∏ i, t i : ℕ) : ZMod q) *
          ∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ tuples5 D x, max C1 0 * w * L ^ (-(A + 4 + 1)) * (1 / ∏ i, (t i : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [norm_mul]
        have hc := DirichletCharacter.norm_le_one χ ((∏ i, t i : ℕ) : ZMod q)
        have hb := h1 x hx1 q hq hqA' χ hχ t ht
        have hs := norm_nonneg (∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q))
        have hC : C1 * (1 / ∏ i, (t i : ℝ)) * w * L ^ (-(A + 4 + 1)) ≤
            max C1 0 * w * L ^ (-(A + 4 + 1)) * (1 / ∏ i, (t i : ℝ)) := by
          have : 0 ≤ (1 / ∏ i, (t i : ℝ)) * w * L ^ (-(A + 4 + 1)) := by positivity
          nlinarith [le_max_left C1 0]
        calc _ ≤ 1 * ‖∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ :=
              mul_le_mul_of_nonneg_right hc hs
          _ ≤ _ := by linarith
    _ = max C1 0 * w * L ^ (-(A + 4 + 1)) * ∑ t ∈ tuples5 D x, 1 / ∏ i, (t i : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ max C1 0 * w * L ^ (-(A + 4 + 1)) * (3 ^ 5 * L ^ 5) :=
        mul_le_mul_of_nonneg_left (tuples5_recip_le D x hx3) hK
    _ = max C1 0 * 3 ^ 5 * w * (L ^ (-(A + 4 + 1)) * L ^ ((5 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = max C1 0 * 3 ^ 5 * w * L ^ (-A) := by
        rw [← Real.rpow_add hL]; congr 2; push_cast; ring

/-- P0069 page 42, the ordered sixth prime interval estimate with the
short interval Siegel Walfisz input supplied by the established theorem. -/
theorem twisted_per_tuple (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t ∈ tuples5 D x, ‖∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * (1 / ∏ i, (t i : ℝ)) * referenceWidth x * Real.log x ^ (-(A + 1)) := by
  exact leaf_twisted_per_tuple D hD T131SixPrimeNonprincipal1208.leaf_siegelWalfisz_short

end LeanLab.BHP1997.T131P6RecipPow1208

#print axioms LeanLab.BHP1997.T131P6RecipPow1208.tuples5_recip_le
#print axioms LeanLab.BHP1997.T131P6RecipPow1208.twisted_interval_sum_of_per_tuple

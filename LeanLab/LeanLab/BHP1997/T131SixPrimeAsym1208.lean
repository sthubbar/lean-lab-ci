/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the MEDIUM LEAF `T131SixPrimeToRiemann1208.leaf_sixPrime_count_asymptotic`, on branch
claude/BHP1997-S3-01-toriemann. The declaration `sixPrime_count_asymptotic_of_leaf` has its
exact statement and is proved from one new LEAF piece and the prime sum limit:
- the summed short interval count: the weighted count of p6 differs from the I1 width times
  the prime sum by at most the width times every power of log x, MEDIUM.
The rest is algebra. This file does not import the split files, so that it can merge on its
own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeAsym1208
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

/-- LEAF: P0069 page 42, the summed short interval count for p6. Class MEDIUM. For a tuple
with product m, at most x to the 5 over 6 in the region, the p6 lie in an interval of length
the I1 width over m ending at x over m, at least x to the 1 over 6; the short interval prime number theorem counts them
as that length over log of x over m, up to the width over m times every power of log x, and
the constraint p6 at least p5 cuts only a negligible set; summing over tuples costs one more
power of log x. -/
theorem leaf_p6_count_sum (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hPNT : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w →
      w ≤ x → 2 ≤ u → u ≤ w →
        |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ t in u..w, 1 / Real.log t| ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ)) - referenceWidth x *
        (∑ t ∈ tuples5 D x, 1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ))))| ≤
        C * referenceWidth x * Real.log x ^ (-A) := by
  sorry

theorem referenceWidth_pos (x : ℝ) (hx : 0 < x) : 0 < referenceWidth x := by
  unfold referenceWidth; positivity

/-- P0069 page 42, the exact statement of
`T131SixPrimeToRiemann1208.leaf_sixPrime_count_asymptotic`, proved from the LEAF above and the
prime sum limit. -/
theorem sixPrime_count_asymptotic_of_leaf (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hPNT : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w →
      w ≤ x → 2 ≤ u → u ≤ w →
        |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ t in u..w, 1 / Real.log t| ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A))
    (v : ℝ)
    (hR : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        |Real.log x * (∑ t ∈ tuples5 D x,
            1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ)))) - v| ≤
          C * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ)) / referenceWidth x -
        v / Real.log x| ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ := leaf_p6_count_sum D hD hPNT A hA
  obtain ⟨C2, X2, h2⟩ := hR A hA
  refine ⟨C1 + C2, max (max X1 X2) 3, fun x hx => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hw := referenceWidth_pos x (by linarith)
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx3
  set S := ∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ)
  set R := ∑ t ∈ tuples5 D x, 1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ)))
  set w := referenceWidth x
  set L := Real.log x
  have e : S / w - v / L = (S - w * R) / w + (L * R - v) / L := by
    field_simp; ring
  have b1 : |(S - w * R) / w| ≤ C1 * L ^ (-A) := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    linarith [h1 x hx1]
  have b2 : |(L * R - v) / L| ≤ C2 * L ^ (-A) := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < L), div_le_iff₀ (by linarith)]
    have := h2 x hx2
    have h0 : 0 ≤ |L * R - v| := abs_nonneg _
    nlinarith
  rw [e]
  calc _ ≤ |(S - w * R) / w| + |(L * R - v) / L| := abs_add_le _ _
    _ ≤ C1 * L ^ (-A) + C2 * L ^ (-A) := add_le_add b1 b2
    _ = (C1 + C2) * L ^ (-A) := by ring

end LeanLab.BHP1997.T131SixPrimeAsym1208

#print axioms LeanLab.BHP1997.T131SixPrimeAsym1208.sixPrime_count_asymptotic_of_leaf
#print axioms LeanLab.BHP1997.T131SixPrimeAsym1208.referenceWidth_pos

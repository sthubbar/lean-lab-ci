/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Interval reduction of two MEDIUM LEAFs: `T131SixPrimeTwisted1208.leaf_twisted_p6_sum`, on branch
claude/BHP1997-S3-01-twist, and `T131SixPrimeAsym1208.leaf_p6_count_sum`, on branch
claude/BHP1997-S3-01-asym. The declarations `twisted_p6_sum_of_leaf` and `p6_count_sum_of_leaf`
have their exact statements. Each is proved from the proved identity `p6set_eq`, which writes
the set of p6 as the primes in an integer interval, and one new LEAF in that interval form:
- `leaf_twisted_interval_sum`, MEDIUM;
- `leaf_p6_interval_count_sum`, MEDIUM.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131P6Interval1208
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

/-- P0069 page 42, the set of p6 for a prime 5 tuple t with product m is the set of primes in
the integer interval from the larger of p5 minus 1 and the floor of x minus the width, divided
by m, exclusive, to the floor of x divided by m. -/
theorem p6set_eq (t : Fin 5 → ℕ) (ht : ∀ i, (t i).Prime) (x : ℝ) :
    p6set t x = (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i))
      (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime := by
  have hm : 0 < ∏ i, t i := Finset.prod_pos fun i _ => (ht i).pos
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, max_lt_iff]
  rw [Nat.div_lt_iff_lt_mul hm, Nat.le_div_iff_mul_le hm]
  have h4 := (ht 4).two_le
  constructor
  · rintro ⟨_, hp, h4p, h1, h2⟩
    exact ⟨⟨⟨by omega, by rw [mul_comm]; exact h1⟩, by rw [mul_comm]; exact h2⟩, hp⟩
  · rintro ⟨⟨⟨h4p, h1⟩, h2⟩, hp⟩
    have hle : p ≤ (∏ i, t i) * p := Nat.le_mul_of_pos_left p hm
    refine ⟨by rw [mul_comm] at h2; omega, hp, by omega, by rw [mul_comm]; exact h1,
      by rw [mul_comm]; exact h2⟩

theorem tuples5_prime {D : (Fin 5 → ℝ) → Prop} {x : ℝ} {t : Fin 5 → ℕ} (ht : t ∈ tuples5 D x) :
    ∀ i, (t i).Prime := (Finset.mem_filter.1 ht).2.1

/-- LEAF: P0069 page 42, the twisted p6 sum in interval form. Class MEDIUM. For each tuple with
product m the inner sum is over the primes in an integer interval ending at the floor of x over
m, which lies between x to the 1 over 6 and x in the region; the short interval Siegel Walfisz
bound at a larger exponent gives C over m times the width times log x to the power minus A, and
the sum of 1 over m over the tuples is at most a power of log x. -/
theorem leaf_twisted_interval_sum (D : (Fin 5 → ℝ) → Prop)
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
  sorry

/-- P0069 page 42, the exact statement of `T131SixPrimeTwisted1208.leaf_twisted_p6_sum`, proved
from the LEAF above and `p6set_eq`. -/
theorem twisted_p6_sum_of_leaf (D : (Fin 5 → ℝ) → Prop)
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
  obtain ⟨C, X, h⟩ := leaf_twisted_interval_sum D hD hSW A hA
  refine ⟨C, X, fun x hx q hq hqA χ hχ => ?_⟩
  have e : ∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) * ∑ p ∈ p6set t x, χ (p : ZMod q) =
      ∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) *
        ∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q) :=
    Finset.sum_congr rfl fun t ht => by rw [p6set_eq t (tuples5_prime ht) x]
  rw [e]
  exact h x hx q hq hqA χ hχ

/-- LEAF: P0069 page 42, the summed p6 count in interval form. Class MEDIUM. For each tuple with
product m the count is the number of primes in an integer interval of length about the width
over m ending at the floor of x over m, at least x to the 1 over 6 in the region; the short
interval prime number theorem counts them as the width over m over log of x over m up to the
width over m times every power of log x; the lower end p5 minus 1 cuts only a negligible set,
and floors cost at most one prime per tuple, at most x to the 5 over 6 in all. -/
theorem leaf_p6_interval_count_sum (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hPNT : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w →
      w ≤ x → 2 ≤ u → u ≤ w →
        |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ t in u..w, 1 / Real.log t| ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ t ∈ tuples5 D x, ((((Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime).card : ℕ) : ℝ)) - referenceWidth x *
        (∑ t ∈ tuples5 D x, 1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ))))| ≤
        C * referenceWidth x * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 42, the exact statement of `T131SixPrimeAsym1208.leaf_p6_count_sum`, proved from
the LEAF above and `p6set_eq`. -/
theorem p6_count_sum_of_leaf (D : (Fin 5 → ℝ) → Prop)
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
  intro A hA
  obtain ⟨C, X, h⟩ := leaf_p6_interval_count_sum D hD hPNT A hA
  refine ⟨C, X, fun x hx => ?_⟩
  have e : ∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ) =
      ∑ t ∈ tuples5 D x, ((((Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime).card : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun t ht => by rw [p6set_eq t (tuples5_prime ht) x]
  rw [e]
  exact h x hx

end LeanLab.BHP1997.T131P6Interval1208

#print axioms LeanLab.BHP1997.T131P6Interval1208.p6set_eq
#print axioms LeanLab.BHP1997.T131P6Interval1208.twisted_p6_sum_of_leaf
#print axioms LeanLab.BHP1997.T131P6Interval1208.p6_count_sum_of_leaf

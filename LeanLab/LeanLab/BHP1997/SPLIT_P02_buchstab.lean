/-
P0069, pages 24 to 41. Job P02. Split of the selected lower Buchstab data along display 4.24.

The sealed target is `LowerSupply795.leaf_selected_lower_buchstab_data` in
`SPLIT_Decomp312a_lower_mean_value_supply`. This file sits upstream of that file, so the
target can follow from the leaves here with no open step of its own. The two definitions
`piece` and `coeff` repeat `LowerSupply795.buchstabPiece` and `LowerSupply795.lowerCoefficient`
word for word, because those live in the target file and cannot be imported here.

Open leaves, each smaller than the target:
* `leaf_c1_tail_supplied`, pages 26 to 31, Lemmas 13 to 16 with M and N equal to one: the
  Buchstab remainder of the first term of display 4.24, between the Lemma 12 cutoff and x
  to the power 11/90, is a finite signed list of retained pieces with display 4.1.
* `leaf_c2_c3_selected`, pages 32 to 41: the second and third terms of display 4.24 minus the
  discarded sums are such a list, and the discarded sums are a finite sum of prime cell counts
  whose principal mass on I1 is below 0.0047.
* `leaf_prime_cell_reference_density`, page 33: a prime cell count has a reference density.

Everything else in this file is PROVED. In particular `base_supplied` proves that the
Lemma 12 term of the first Buchstab step, psi of k at the Lemma 12 cutoff, is supplied: its
truncation has display 4.1 by `base_meanValue41`, from the lab height integral for tapered
periodic coefficients. So `c1_supplied` needs only the tail leaf.
The reference density one of the primes on I1 comes
from `SPLIT_P02_prime_density`, a transplant of the lab proof, which could not be imported
because its file imports the target file. The assembly is `selected_lower_buchstab_data`.
It is CONDITIONAL on Theorem 4 and on the three leaves.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Regions1209
import LeanLab.BHP1997.Decomp528g
import LeanLab.BHP1997.Decomp312aSupplyAdd
import LeanLab.BHP1997.SPLIT_P02_prime_density
import LeanLab.BHP1997.Section4ZeroOuter860

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-! ### Definitions -/

/-- P0069 page 32 display 4.25 and page 26 display 4.7. Word for word the definition
`LowerSupply795.buchstabPiece` of the target file. -/
noncomputable def piece (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
      (fun n => (∏ i, n i) = k ∧ R x n),
    (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
      weight x (n (Fin.last j)) (z x n (Fin.last j))

/-- P0069 pages 32 and 33, display 4.25. Word for word the definition
`LowerSupply795.lowerCoefficient` of the target file. -/
noncomputable def coeff (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else lowerMinorant D4 lowerCut4 D6 z6 x k

/-- P0069 page 32, display 4.25. The data of one retained region: its depth, its region
predicate, its cutoffs and the truncation level used for its last factor. -/
structure Piece where
  /-- The depth. The region has one more coordinate than this. -/
  j : ℕ
  /-- The region predicate. It may depend on x. -/
  R : ℝ → (Fin (j + 1) → ℕ) → Prop
  /-- The cutoffs. Each may depend on x and on the whole tuple. -/
  z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ
  /-- The truncation level for the last factor. -/
  γ : ℝ → ℝ

/-- The exactly sifted coefficient of a retained region. -/
noncomputable def Piece.raw (P : Piece) : ℝ → ℕ → ℝ :=
  piece P.j P.R P.z (fun _ n t => siftedWeight n ⌈t⌉₊)

/-- The coefficient of a retained region with its last factor truncated. -/
noncomputable def Piece.trunc (P : Piece) : ℝ → ℕ → ℝ :=
  piece P.j P.R P.z (fun x n t => Decomp528a.truncatedRough n t (P.γ x))

/-- The divisor band that bounds the cost of truncating the last factor. -/
noncomputable def Piece.band (P : Piece) : ℝ → ℕ → ℝ :=
  piece P.j P.R P.z (fun x n t => Decomp528a.roughBand n t (P.γ x))

/-- P0069 pages 24 to 27. What the target asks of one retained region: depth at most six,
truncation level at least one, display 4.1 for the tapered truncated coefficient, and
either the Lemma 12 cutoff with the Lemma 12 level or direct band savings on I and I1. -/
def Piece.Good (ε : ℝ) (P : Piece) : Prop :=
  P.j ≤ 6 ∧ (∀ᶠ x : ℝ in atTop, 1 ≤ P.γ x) ∧
  MeanValue41 ε (fun x k => (-1 : ℝ) ^ P.j * Decomp528a.tapered P.trunc x k) ∧
  (((∀ᶠ x : ℝ in atTop, ∀ n, P.R x n →
        P.z x n (Fin.last P.j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
      (∀ᶠ x : ℝ in atTop, P.γ x = x ^ (ε / 12))) ∨
    ((∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ leftInterval ε x, P.band x k) ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
      (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, P.band x k) ≤
          C * referenceWidth x * Real.log x ^ (-A))))

/-- P0069 pages 25 and 26, the supply of sequences. A family is supplied when, for all
large x and every k in I1, it is a fixed finite signed sum of exactly sifted retained
regions, each of which is good. For large x the interval I1 contains I. -/
def Supplied (ε : ℝ) (c : ℝ → ℕ → ℝ) : Prop :=
  ∃ (J : ℕ) (P : Fin J → Piece), (∀ i, (P i).Good ε) ∧
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k

/-- P0069 page 33. An affine cell counts ordered prime tuples with product k. Each prime is
at least x to the power δ. Each row gives a normal vector, a bound and a flag for a strict
boundary, applied to the exponents log p over log x. Same definition as
`LowerSupply795.Recut888.primeCellCount`. -/
noncomputable def primeCellCount (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (x : ℝ) (k : ℕ) : ℝ :=
  (((Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card : ℝ)

/-! ### The open leaves -/

/-- P0069 pages 27 and 30, identity 4.14 applied to the first term of display 4.24. Minus
the sum over primes p from the Lemma 12 cutoff up to x to the power 11/90 with p h equal to
k of psi of h and p. Adding psi of k at the Lemma 12 cutoff gives the first term. -/
noncomputable def c1Tail (x : ℝ) (k : ℕ) : ℝ :=
  -∑ p ∈ (lowCut x).primesBelow.filter
      (fun p => ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p ∧ p ∣ k),
    roughIndicator (k / p) p

/-- LEAF. P0069 pages 28 to 31, Lemmas 13 to 16, used on page 32 for the first term of
display 4.24. Class HARD. In the proofs of Lemmas 15 and 16 with M and N equal to one, the
sums written r k and t k are covered by repeated use of 4.14, Lemma 12, Lemma 13, Lemma 14
and Theorem 4. In the form used here: for every small positive ε the Buchstab remainder
`c1Tail` is a fixed finite signed sum of retained regions of depth at most six, exact for
k in I1, and each region has display 4.1 after truncation, with the Lemma 12 cutoff or its
own band savings. No term is discarded. -/
theorem leaf_c1_tail_supplied (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → Supplied ε c1Tail := by
  sorry

/-- LEAF. P0069 pages 32 to 41, displays 4.24 and 4.25, Lemmas 17 to 27 and the regions of
Diagram 1. Class HARD. Choose the discarded data of depths four and six. The second and
third terms of display 4.24 minus the discarded sums are supplied. On I1 the discarded
sums are a finite sum of prime cell counts with exponents at least δ, and the principal
mass of that sum on I1 is at most b over log x with b below 0.0047, the total of the five
printed budgets on page 41. -/
theorem leaf_c2_c3_selected (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (δ : ℝ) (N : ℕ) (r : Fin N → ℕ)
      (rows : (l : Fin N) → List ((Fin (r l) → ℝ) × ℝ × Bool)) (b : ℝ),
      let lost (x : ℝ) (k : ℕ) :=
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k
      (∀ a, D4 a → lowerDiscard4 w a) ∧ 0 < δ ∧ b < 0.0047 ∧
      (∀ᶠ x : ℝ in atTop,
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          ∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) / referenceWidth x ≤
            b / Real.log x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) = lost x k) ∧
      Supplied ε (fun x k => lowerC2 x k + lowerC3 x k - lost x k) := by
  sorry

/-- LEAF. P0069 page 33, the reference interval use of Siegel Walfisz. Class HARD.
A fixed affine cell in the exponents of a bounded number of primes, each at least a fixed
positive power of x, has a reference density uniform over characters. Same statement as
`LowerSupply795.Recut888.leaf_prime_cell_reference_density`, which is also open. -/
theorem leaf_prime_cell_reference_density (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  sorry

/-- P0069 page 33, Siegel Walfisz on I1. The primes have reference density one. PROVED in
`SPLIT_P02_prime_density`, a transplant of `Decomp312bFeed1122.t131_prime_density_I1`. -/
theorem prime_density_I1 : ReferenceDensity 1 (fun _ k => primeWeight k) :=
  P02PrimeDensity.t131_prime_density_I1

/-! ### Proved glue: the supply is closed under addition -/

/-- P0069 pages 25 and 26. Two supplied families add to a supplied family. PROVED. -/
theorem supplied_add {ε : ℝ} {a b : ℝ → ℕ → ℝ} (ha : Supplied ε a) (hb : Supplied ε b) :
    Supplied ε (fun x k => a x k + b x k) := by
  obtain ⟨J₁, P₁, hg₁, h₁⟩ := ha
  obtain ⟨J₂, P₂, hg₂, h₂⟩ := hb
  refine ⟨J₁ + J₂, Fin.addCases P₁ P₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.addCases_left] using hg₁ i
    · simpa only [Fin.addCases_right] using hg₂ i
  · filter_upwards [h₁, h₂] with x hx₁ hx₂ k hk
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [hx₁ k hk, hx₂ k hk]

/-- P0069 pages 25 and 26. A family that agrees on I1, for all large x, with a supplied
family is supplied. PROVED. -/
theorem supplied_congr {ε : ℝ} {a b : ℝ → ℕ → ℝ} (ha : Supplied ε a)
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, b x k = a x k) :
    Supplied ε b := by
  obtain ⟨J, P, hg, hid⟩ := ha
  refine ⟨J, P, hg, ?_⟩
  filter_upwards [hid, h] with x hx hab k hk
  rw [hab k hk, hx k hk]

/-! ### Proved: the Lemma 12 term of the first Buchstab step is supplied -/

/-- P0069 page 32, display 4.25 at depth zero. With a region condition that always holds and a cutoff that
depends on x alone, the piece at a positive k is its last weight at k. PROVED. -/
theorem piece_depth_zero (R : ℝ → (Fin (0 + 1) → ℕ) → Prop) (hR : ∀ x n, R x n)
    (z : ℝ → ℝ) (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    piece 0 R (fun x _ _ => z x) weight x k = weight x k (z x) := by
  unfold piece
  rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
  · simp
  · intro n hn hne
    exfalso
    apply hne
    have hprod : n 0 = k := by
      rw [Finset.mem_filter] at hn
      have h := hn.2.1
      rwa [Fin.prod_univ_one] at h
    funext i
    rw [Fin.eq_zero i, hprod]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun _ => Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩, Fin.prod_univ_one _, hR x _⟩

/-- P0069 pages 26 and 27, the polynomial after display 4.12 with M and N equal to one.
The height polynomial of the tapered truncated rough coefficient is at most the sum, over
the truncated divisors d, of the tapered polynomials restricted to multiples of d. PROVED,
after `LowerSupply795.section4Block_zero_outer_scales_polynomial_le`. -/
theorem base_polynomial_le (ε x t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((Decomp528a.taper x k * Decomp528a.truncatedRough k
          (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) : ℝ) : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ ≤
      ∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
          (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (Decomp528a.taper x k : ℂ) * (if d ∣ k then χ (k : ZMod q) else 0) /
            (k : ℂ) ^ Thm4.half t‖ := by
  set D := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)) with hD
  set S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ with hS
  let p (d k : ℕ) : ℂ := (Decomp528a.taper x k : ℂ) *
    (if d ∣ k then χ (k : ZMod q) else 0) / (k : ℂ) ^ Thm4.half t
  let m (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℂ)
  have hpoly : (∑ k ∈ S, ((Decomp528a.taper x k * Decomp528a.truncatedRough k
      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) : ℝ) : ℂ) *
        χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t) = ∑ d ∈ D, m d * ∑ k ∈ S, p d k := by
    calc
      _ = ∑ k ∈ S, ∑ d ∈ D, m d * p d k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1).ne'
        rw [LowerSupply795.truncatedRough_eq_primorial_divisor_sum hk0, Complex.ofReal_mul,
          Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hdk : d ∣ k
        · simp only [p, m, ite_eq_left hdk, Complex.ofReal_intCast, div_eq_mul_inv]
          ring
        · simp only [p, m, ite_eq_right hdk, Complex.ofReal_zero, mul_zero, zero_mul,
            zero_div]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  rw [hpoly]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  dsimp only [m]
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

open MeasureTheory in
/-- P0069 page 24, display 4.1, and pages 26 and 27, display 4.10 of Lemma 12 with M and N
equal to one. The tapered rough coefficient at the Lemma 12 cutoff, truncated at the
Lemma 12 level, satisfies the height integral bound. PROVED from the lab height integral
for tapered periodic coefficients, after
`LowerSupply795.section4Block_zero_outer_scales_meanValue41`. -/
theorem base_meanValue41 {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10) :
    MeanValue41 ε (Decomp528a.tapered (fun x k => Decomp528a.truncatedRough k
      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)))) := by
  intro A _
  obtain ⟨K, C, X, hK, hC, h⟩ :=
    LowerSupply795.tapered_periodic_height_integral hε hεu (A + 1)
  have hθ : (0 : ℝ) < 0.45 - 2 * ε / 3 := by linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (2 * A) (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨8 * K + 4 * C, eventually_atTop.mp ?_⟩
  filter_upwards [hLog, eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1),
    Decomp312aSupplyAdd.eventually_lower_le_upper hθ] with x hLog hxX hx horder
  intro q hq hqlog χ σ hσ
  let lo := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let hi := x ^ (0.45 - 2 * ε / 3)
  let L := Real.log x
  let G := x ^ (ε / 12)
  let D := (Thm2.primorialBelow (Real.exp (L ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => (d : ℝ) ≤ G)
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let c (d k : ℕ) : ℂ := if d ∣ k then χ (k : ZMod q) else 0
  let p (d : ℕ) (t : ℝ) :=
    ‖∑ k ∈ S, (Decomp528a.taper x k : ℂ) * c d k / (k : ℂ) ^ Thm4.half (σ * t)‖
  let f (t : ℝ) :=
    ‖∑ k ∈ S, (Decomp528a.tapered (fun x k => Decomp528a.truncatedRough k
      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half (σ * t)‖
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hG : 1 ≤ G := Real.one_le_rpow hx1 (by positivity)
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hGx : G ≤ x := by
    change x ^ (ε / 12) ≤ x
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := Real.rpow_one x
  have hlog : L ^ (2 * A) ≤ x ^ (1 / 10 : ℝ) := by
    simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hLog
  have hlogG : 1 + Real.log G ≤ 2 * L := by linarith [Real.log_le_log hG0 hGx]
  obtain ⟨hrecip4, hmass4⟩ := LowerSupply795.truncated_divisor_period_sums
    (Thm2.primorialBelow (Real.exp (L ^ (9 / 10 : ℝ)))) hG
  have hrecip : (∑ d ∈ D, (d : ℝ)⁻¹) ≤ 4 * (1 + Real.log G) := by
    have he : (∑ d ∈ D, (d : ℝ)⁻¹) = 4 * ∑ d ∈ D, ((4 * d : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      push_cast
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hrecip4 (by norm_num)
  have hmass : (∑ d ∈ D, (d : ℝ)) ≤ 4 * G ^ 2 := by
    refine (Finset.sum_le_sum fun d _ => ?_).trans hmass4
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hpoint (t : ℝ) : f t ≤ ∑ d ∈ D, p d t := base_polynomial_le ε x (σ * t) χ
  have hf : Continuous f := Decomp312aSupplyAdd.integrand_continuous _ x σ χ
  have hp (d : ℕ) : Continuous (p d) := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun y k => if d ∣ k then Decomp528a.taper y k else 0) x σ χ
    convert hcont using 2
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hdk : d ∣ k <;> simp [c, hdk]
  have hsumCont : Continuous (fun t => ∑ d ∈ D, p d t) :=
    continuous_finsetSum _ (fun d _ => hp d)
  have hI := intervalIntegral.integral_mono_on (μ := volume) horder (hf.intervalIntegrable lo hi)
    (hsumCont.intervalIntegrable lo hi) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_finsetSum
    (fun d _ => (hp d).intervalIntegrable lo hi)] at hI
  have hP (d : ℕ) (hd : d ∈ D) :
      (∫ t in lo..hi, p d t) ≤
        K * (d : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * ((q * d : ℕ) : ℝ) * x ^ (0.4 - 4 * ε / 3) := by
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hq0 : 0 < q := by omega
    obtain ⟨hper, hnorm, havg⟩ :=
      LowerSupply795.divisor_supported_character_period q d hq0 hd0 χ
    refine (h x hxX _ (Nat.mul_pos hq0 hd0) (c d) hper hnorm σ hσ).trans ?_
    gcongr
  have htotal : (∑ d ∈ D, ∫ t in lo..hi, p d t) ≤
      K * (4 * (1 + Real.log G)) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
        C * q * (4 * G ^ 2) * x ^ (0.4 - 4 * ε / 3) := by
    calc
      _ ≤ ∑ d ∈ D, (K * (d : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * ((q * d : ℕ) : ℝ) * x ^ (0.4 - 4 * ε / 3)) :=
        Finset.sum_le_sum hP
      _ = K * (∑ d ∈ D, (d : ℝ)⁻¹) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) +
          C * q * (∑ d ∈ D, (d : ℝ)) * x ^ (0.4 - 4 * ε / 3) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Nat.cast_mul, mul_assoc]
      _ ≤ _ := by gcongr
  have hLmul : L * L ^ (-(A + 1)) = L ^ (-A) := calc
    _ = L ^ (1 : ℝ) * L ^ (-(A + 1)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hmain : K * (4 * (1 + Real.log G)) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) ≤
      (8 * K) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := calc
    _ ≤ K * (4 * (2 * L)) * x ^ (1 / 2 : ℝ) * L ^ (-(A + 1)) := by gcongr
    _ = (8 * K) * (x ^ (1 / 2 : ℝ) * (L * L ^ (-(A + 1)))) := by ring
    _ = _ := by rw [hLmul]
  have hGpow : G ^ 2 * x ^ (0.4 - 4 * ε / 3) ≤ x ^ (2 / 5 : ℝ) := by
    change (x ^ (ε / 12)) ^ (2 : ℕ) * x ^ (0.4 - 4 * ε / 3) ≤ x ^ (2 / 5 : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have herror : C * q * (4 * G ^ 2) * x ^ (0.4 - 4 * ε / 3) ≤
      (4 * C) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := by
    have hqpow : (q : ℝ) * (G ^ 2 * x ^ (0.4 - 4 * ε / 3)) ≤
        x ^ (1 / 2 : ℝ) * L ^ (-A) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).mpr
      have hqL : (q : ℝ) * L ^ A ≤ x ^ (1 / 10 : ℝ) := calc
        _ ≤ L ^ A * L ^ A := mul_le_mul_of_nonneg_right hqlog (by positivity)
        _ = L ^ (2 * A) := by rw [← Real.rpow_add hL0]; congr 1; ring
        _ ≤ _ := hlog
      calc
        _ = ((q : ℝ) * L ^ A) * (G ^ 2 * x ^ (0.4 - 4 * ε / 3)) := by ring
        _ ≤ x ^ (1 / 10 : ℝ) * x ^ (2 / 5 : ℝ) :=
          mul_le_mul hqL hGpow (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hx0]; norm_num
    calc
      _ = (4 * C) * (q * (G ^ 2 * x ^ (0.4 - 4 * ε / 3))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqpow (by positivity)
  change (∫ t in lo..hi, f t) ≤ (8 * K + 4 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A)
  refine hI.trans ?_
  calc
    _ ≤ (8 * K) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) +
        (4 * C) * (x ^ (1 / 2 : ℝ) * L ^ (-A)) := htotal.trans (add_le_add hmain herror)
    _ = _ := by ring

/-- P0069 pages 26 and 27, Lemma 12 with M and N equal to one. The retained region of
depth zero with no region condition, the Lemma 12 cutoff and the Lemma 12 level. -/
noncomputable def basePiece (ε : ℝ) : Piece where
  j := 0
  R := fun _ _ => True
  z := fun x _ _ => Real.exp (Real.log x ^ (9 / 10 : ℝ))
  γ := fun x => x ^ (ε / 12)

/-- The truncated coefficient of the base piece is the truncated rough coefficient at
every k, zero included. PROVED. -/
theorem basePiece_trunc (ε : ℝ) :
    (basePiece ε).trunc = fun x k => Decomp528a.truncatedRough k
      (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) := by
  funext x k
  by_cases hk : k = 0
  · subst hk
    simp [Piece.trunc, piece, Decomp528a.truncatedRough]
  · exact piece_depth_zero _ (fun _ _ => trivial) _ _ x hk

/-- P0069 pages 26 and 27, Lemma 12 with M and N equal to one. The base piece is good:
display 4.1 holds for its tapered truncation and its cutoff is the Lemma 12 cutoff. PROVED. -/
theorem basePiece_good {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10) : (basePiece ε).Good ε := by
  refine ⟨Nat.zero_le _, ?_, ?_, Or.inl ⟨Eventually.of_forall fun _ _ _ => le_rfl,
    Eventually.of_forall fun _ => rfl⟩⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.one_le_rpow hx (by positivity)
  · have he : (fun x k => (-1 : ℝ) ^ (basePiece ε).j *
        Decomp528a.tapered (basePiece ε).trunc x k) =
        Decomp528a.tapered (fun x k => Decomp528a.truncatedRough k
          (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) := by
      rw [basePiece_trunc]
      funext x k
      change (-1 : ℝ) ^ (0 : ℕ) * _ = _
      rw [pow_zero, one_mul]
    rw [he]
    exact base_meanValue41 hε hεu

/-- P0069 pages 26 and 27, Lemma 12 with M and N equal to one. The sequence psi of k at
the Lemma 12 cutoff is supplied, by the single base piece. PROVED. -/
theorem base_supplied {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10) :
    Supplied ε (fun x k => roughIndicator k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊) := by
  refine ⟨1, fun _ => basePiece ε, fun _ => basePiece_good hε hεu, ?_⟩
  filter_upwards with x k hk
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  rw [Fin.sum_univ_one]
  change _ = (-1 : ℝ) ^ (0 : ℕ) * (basePiece ε).raw x k
  rw [pow_zero, one_mul]
  exact (piece_depth_zero _ (fun _ _ => trivial) (fun x => Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (fun _ n t => siftedWeight n ⌈t⌉₊) x hk0).symm

/-- P0069 pages 25 and 32. For large x the Lemma 12 cutoff is at most the lower cutoff of
display 4.24. PROVED. -/
theorem eventually_outer_cut_le_lowCut :
    ∀ᶠ x : ℝ in atTop, ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ lowCut x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((90 / 11 : ℝ) ^ (10 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with x hL hx1
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos hx1
  have h10 : (90 / 11 : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num,
      Real.rpow_one] at h
  have h9 : 0 ≤ Real.log x ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL0.le _
  have hsplit : Real.log x = Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hsmall : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x * (11 / 90) := by
    have := mul_le_mul_of_nonneg_left h10 h9
    linarith
  have hexp : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ x ^ (11 / 90 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_le_exp.mpr hsmall
  exact Nat.ceil_mono hexp

/-- P0069 page 32, the first term of display 4.24. CONDITIONAL on `leaf_c1_tail_supplied`.
Identity 4.14 splits the first term into the Lemma 12 term, which is supplied by
`base_supplied`, and the Buchstab remainder. -/
theorem c1_supplied (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → Supplied ε lowerC1 := by
  obtain ⟨η, hη, htail⟩ := leaf_c1_tail_supplied h4
  refine ⟨min η (1 / 10), lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη
  have hsum := supplied_add (base_supplied hε (hεη.trans_le (min_le_right _ _)))
    (htail ε hε (hεη.trans_le (min_le_left _ _)))
  refine supplied_congr hsum ?_
  filter_upwards [eventually_outer_cut_le_lowCut] with x hcut k _
  rw [lowerC1, rough_buchstab_finite k _ (lowCut x) hcut, c1Tail]
  ring

/-! ### Proved glue: algebra of the reference density

The next five results repeat `Decomp312a.reference_density_add`, `reference_density_neg`,
`reference_density_sum`, `Decomp312bFeed1122.t131_referenceDensity_of_eventually_eq` and
`LowerSupply795.Recut888.leaf_density_le_principal_bound`. Those files import the target
file, so the proofs are repeated here. -/

/-- Pages 32 and 33, addition preserves the reference density estimate. PROVED. -/
theorem reference_density_add {u v : ℝ} {a b : ℝ → ℕ → ℝ}
    (ha : ReferenceDensity u a) (hb : ReferenceDensity v b) :
    ReferenceDensity (u + v) (fun x k => a x k + b x k) := by
  intro A hA
  obtain ⟨Ca, Xa, ha⟩ := ha A hA
  obtain ⟨Cb, Xb, hb⟩ := hb A hA
  refine ⟨Ca + Cb, max Xa Xb, ?_⟩
  intro x hx q hq hqx χ
  have hadd : referenceAverage (fun x k => a x k + b x k) x χ =
      referenceAverage a x χ + referenceAverage b x χ := by
    simp only [referenceAverage, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, add_div]
  have he : referenceAverage (fun x k => a x k + b x k) x χ -
      Thm2.delta χ * (u + v) / Real.log x =
      (referenceAverage a x χ - Thm2.delta χ * u / Real.log x) +
      (referenceAverage b x χ - Thm2.delta χ * v / Real.log x) := by
    rw [hadd]
    ring
  simp only [Complex.ofReal_add]
  rw [he]
  calc
    _ ≤ ‖referenceAverage a x χ - Thm2.delta χ * u / Real.log x‖ +
        ‖referenceAverage b x χ - Thm2.delta χ * v / Real.log x‖ := norm_add_le _ _
    _ ≤ Ca * Real.log x ^ (-A) + Cb * Real.log x ^ (-A) :=
      add_le_add (ha x ((le_max_left _ _).trans hx) q hq hqx χ)
        (hb x ((le_max_right _ _).trans hx) q hq hqx χ)
    _ = _ := by ring

/-- Pages 32 and 33, a sign reversal preserves the reference density estimate. PROVED. -/
theorem reference_density_neg {u : ℝ} {a : ℝ → ℕ → ℝ}
    (ha : ReferenceDensity u a) : ReferenceDensity (-u) (fun x k => -a x k) := by
  intro A hA
  obtain ⟨C, X, hC⟩ := ha A hA
  refine ⟨C, X, ?_⟩
  intro x hx q hq hqx χ
  have he : referenceAverage (fun x k => -a x k) x χ -
      Thm2.delta χ * (-u) / Real.log x =
      -(referenceAverage a x χ - Thm2.delta χ * u / Real.log x) := by
    simp only [referenceAverage, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
      neg_div, mul_neg]
    ring
  simp only [Complex.ofReal_neg]
  rw [he, norm_neg]
  exact hC x hx q hq hqx χ

/-- Page 33, the zero family has reference density zero. PROVED. -/
theorem reference_density_zero : ReferenceDensity 0 (fun _ _ => 0) := by
  intro A _
  refine ⟨0, 1, fun x _ q _ _ χ => ?_⟩
  simp [referenceAverage]

/-- Pages 32 and 33, a finite sum of families has the summed density. PROVED. -/
theorem reference_density_sum {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (a : ι → ℝ → ℕ → ℝ) (h : ∀ i ∈ S, ReferenceDensity (u i) (a i)) :
    ReferenceDensity (∑ i ∈ S, u i) (fun x k => ∑ i ∈ S, a i x k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reference_density_zero
  | @insert i S hi ih =>
    have hS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using
      reference_density_add (h i (Finset.mem_insert_self _ _)) hS

/-- Page 33, agreement on I1 for all large x transfers the reference density. PROVED. -/
theorem reference_density_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-- Pages 33 and 41, the mass budget on I1. A bound on the normalized count for the
trivial character bounds the reference density. PROVED. -/
theorem density_le_principal_bound {a : ℝ → ℕ → ℝ} {u b : ℝ}
    (hu : ReferenceDensity u a)
    (hb : ∀ᶠ x : ℝ in atTop,
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) / referenceWidth x ≤
        b / Real.log x) :
    u ≤ b := by
  by_contra! hub
  obtain ⟨C, X, hCX⟩ := hu 2 (by norm_num)
  have hL := Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (C / (u - b)))
  have hall : ∀ᶠ x : ℝ in atTop, X ≤ x ∧ 0 < x ∧
      max 1 (C / (u - b)) < Real.log x ∧
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) / referenceWidth x ≤
        b / Real.log x := by
    filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ), hL, hb]
      with x hx hx0 hlog hmass
    exact ⟨hx, hx0, hlog, hmass⟩
  obtain ⟨x, hx, _, hlog, hmass⟩ := hall.exists
  have hlog1 : 1 < Real.log x := (le_max_left _ _).trans_lt hlog
  have hlog0 : 0 < Real.log x := by linarith
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    push_cast
    nlinarith
  have h := hCX x hx 1 le_rfl hq (1 : DirichletCharacter ℂ 1)
  have hχ (k : ℕ) : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
    rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
  have hδ : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by simp [Thm2.delta]
  simp only [referenceAverage, hχ, mul_one, hδ, one_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_neg hlog0.le, Real.rpow_two, ← div_eq_mul_inv] at h
  have hs : (u - b) / Real.log x ≤ C / Real.log x ^ 2 := by
    calc
      _ ≤ u / Real.log x -
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) / referenceWidth x := by
        rw [sub_div]
        linarith
      _ ≤ |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) / referenceWidth x -
          u / Real.log x| := by
        simpa only [neg_sub] using
          neg_le_abs ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) /
            referenceWidth x - u / Real.log x)
      _ ≤ _ := h
  have hbad : C < Real.log x * (u - b) :=
    (div_lt_iff₀ (sub_pos.mpr hub)).mp ((le_max_right _ _).trans_lt hlog)
  have hle := (le_div_iff₀ (sq_pos_of_pos hlog0)).mp hs
  rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hlog0.ne'] at hle
  linarith only [hbad, hle]

/-! ### Proved glue: the top sieve on I and on I1 -/

/-- P0069 page 32, display 4.24. The two cutoffs of display 4.24 are in order. PROVED. -/
theorem lowCut_le_topCut {x : ℝ} (hx : 1 ≤ x) : lowCut x ≤ topCut x := by
  have h : x ^ (11 / 90 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  unfold lowCut topCut
  exact (Nat.ceil_mono h).trans (Nat.ceil_le_floor_add_one _)

/-- P0069 pages 25 and 32. For large x the outer sift cutoff is at most the top cutoff.
PROVED. -/
theorem eventually_outer_cut_le_topCut :
    ∀ᶠ x : ℝ in atTop, ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ topCut x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1024 : ℝ),
    eventually_gt_atTop (0 : ℝ)] with x hL hx0
  have hL0 : 0 ≤ Real.log x := by linarith
  have h10 : (2 : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) := by
    have h2 : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h2]
    exact Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have hsplit : Real.log x = Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h9 : 0 ≤ Real.log x ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL0 _
  have hhalf : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x / 2 := by
    have := mul_le_mul_of_nonneg_left h10 h9
    linarith
  have hexp : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ Real.sqrt x := by
    calc
      _ ≤ Real.exp (Real.log x / 2) := Real.exp_le_exp.mpr hhalf
      _ = Real.sqrt x := by rw [Real.exp_half, Real.exp_log hx0]
  unfold topCut
  exact (Nat.ceil_mono hexp).trans (Nat.ceil_le_floor_add_one _)

/-- P0069 pages 32 and 33, display 4.24. On I1 the top roughness cutoff cuts out exactly
the composites. PROVED, repeating `Task795.lower_rho_eq_prime_on_reference`. -/
theorem lowerRho_eq_prime_on_reference {x : ℝ} (hx : 4 ≤ x) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) :
    lowerRho x k = primeWeight k := by
  have hx0 : 0 ≤ x := by linarith
  have hk' := Finset.mem_Ioc.mp hk
  have hkn : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hkn).mp hk'.1
  have hhi := (Nat.le_floor_iff hx0).mp hk'.2
  have hwidth := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
  have hhalf : x / 2 < (k : ℝ) := by linarith
  have hk2 : 2 ≤ k := by
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  by_cases hp : k.Prime
  · have hs : Real.sqrt x ≤ x / 2 := by
      have h := mul_nonneg hx0 (sub_nonneg.mpr hx)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hcut : topCut x ≤ k := Nat.succ_le_of_lt ((Nat.floor_lt' hkn).mpr (hs.trans_lt hhalf))
    simp [lowerRho, primeWeight, hp, roughIndicator, hcut]
  · have hle := lowerRho_le_primeWeight hk2 hhi
    have hnonneg : 0 ≤ lowerRho x k := (roughIndicator_mem _ _).1
    simp only [primeWeight, ite_eq_right hp] at hle ⊢
    exact le_antisymm hle hnonneg

/-- P0069 page 33. The top sieve has reference density one. PROVED. -/
theorem lowerRho_reference_density : ReferenceDensity 1 lowerRho := by
  refine reference_density_of_eventually_eq ?_ prime_density_I1
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx k hk
  exact lowerRho_eq_prime_on_reference hx hk

/-! ### Proved glue: I inside I1 and the outer sift -/

/-- P0069 pages 24 and 25. For large x the interval I lies inside I1. PROVED. -/
theorem eventually_left_subset_reference {ε : ℝ} (hε : ε < 9 / 20) :
    ∀ᶠ x : ℝ in atTop,
      leftInterval ε x ⊆ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊ := by
  have hβ : (11 / 20 + ε + 1) / 2 < (1 : ℝ) := by linarith
  have hgap : 0 < (11 / 20 + ε + 1) / 2 - (11 / 20 + ε) := by linarith
  filter_upwards [Decomp528f.referenceWidth_eventually_ge_power hβ,
    (tendsto_rpow_atTop hgap).eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)]
    with x hw h2 hx0
  have hpow : 2 * x ^ (11 / 20 + ε) ≤ referenceWidth x := by
    calc
      2 * x ^ (11 / 20 + ε) ≤
          x ^ ((11 / 20 + ε + 1) / 2 - (11 / 20 + ε)) * x ^ (11 / 20 + ε) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = x ^ ((11 / 20 + ε + 1) / 2) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      _ ≤ referenceWidth x := hw
  intro k hk
  rw [leftInterval, Finset.mem_Ioc] at hk
  rw [Finset.mem_Ioc]
  exact ⟨(Nat.floor_mono (by linarith)).trans_lt hk.1, hk.2⟩

/-- P0069 page 33. A prime cell count vanishes at every k with a prime factor below the
cell threshold. PROVED. -/
theorem primeCellCount_eq_zero {r : ℕ} {δ : ℝ} (rows : List ((Fin r → ℝ) × ℝ × Bool))
    {x : ℝ} {k q : ℕ} (hq : q.Prime) (hqk : q ∣ k)
    (hlt : Real.log q / Real.log x < δ) : primeCellCount r δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hprod, hall, -⟩
  have hdvd : q ∣ ∏ i, p i := hprod ▸ hqk
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hq) _).mp hdvd
  have hqi : q = p i := (Nat.prime_dvd_prime_iff_eq hq (hall i).1).mp hi
  have := (hall i).2
  rw [← hqi] at this
  linarith

/-- P0069 pages 25 and 33. For large x every natural number below the outer sift cutoff
has exponent below any fixed positive δ. PROVED. -/
theorem eventually_outer_cut_exponent_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0 < q →
      q < ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ → Real.log q / Real.log x < δ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop ((1 / δ) ^ (10 : ℝ)),
    Real.tendsto_log_atTop.eventually_gt_atTop (0 : ℝ)] with x hL hL0 q hq hqw
  have hinv : 0 ≤ 1 / δ := by positivity
  have h10 : 1 / δ < Real.log x ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hinv _) hL (by norm_num : (0 : ℝ) < 1 / 10)
    rwa [← Real.rpow_mul hinv, show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have h9 : 0 < Real.log x ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hsplit : Real.log x = Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hsmall : Real.log x ^ (9 / 10 : ℝ) < δ * Real.log x := by
    have h := mul_lt_mul_of_pos_left h10 h9
    have h' := mul_lt_mul_of_pos_left h hδ
    rw [← hsplit] at h'
    have he : δ * (Real.log x ^ (9 / 10 : ℝ) * (1 / δ)) = Real.log x ^ (9 / 10 : ℝ) := by
      field_simp
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqlt : (q : ℝ) < Real.exp (Real.log x ^ (9 / 10 : ℝ)) := Nat.lt_ceil.mp hqw
  have hlog : Real.log q < Real.log x ^ (9 / 10 : ℝ) := by
    have h := Real.log_lt_log hqpos hqlt
    rwa [Real.log_exp] at h
  rw [div_lt_iff₀ hL0]
  linarith

/-! ### The assembly -/

/-- P0069 pages 24 to 41. The statement of the sealed target, with `piece` and `coeff` in
place of their word for word twins in the target file. CONDITIONAL on Theorem 4 and on the
three leaves of this file. It has no open step of its own. -/
theorem selected_lower_buchstab_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
      (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
      (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
      (γ : Fin J → ℝ → ℝ) (d2 d3 d4 gamma d6 : ℝ),
      let raw i := piece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
      let trunc i := piece (j i) (R i) (z i)
        (fun x n t => Decomp528a.truncatedRough n t (γ i x))
      let band i := piece (j i) (R i) (z i)
        (fun x n t => Decomp528a.roughBand n t (γ i x))
      (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧
      (0 ≤ d2 ∧ d2 < 0.0003) ∧ (0 ≤ d3 ∧ d3 < 0.002) ∧
      (0 ≤ d4 ∧ d4 < 0.002) ∧ (0 ≤ gamma ∧ gamma < 0.0003) ∧
      (0 ≤ d6 ∧ d6 < 0.0001) ∧
      (∀ᶠ x : ℝ in atTop, ∀ i, 1 ≤ γ i x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        section4SiftedFamily (coeff D4 D6 z6) x k =
          ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) x k)) ∧
      ReferenceDensity (1 - (d2 + d3 + d4 + gamma + d6))
        (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, ((∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
          z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
          (∀ᶠ x : ℝ in atTop, γ i x = x ^ (ε / 12))) ∨
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, band i x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, band i x k) ≤
            C * referenceWidth x * Real.log x ^ (-A))) := by
  obtain ⟨η₁, hη₁, hc1⟩ := c1_supplied h4
  obtain ⟨η₂, hη₂, hrest⟩ := leaf_c2_c3_selected h4
  refine ⟨min (min η₁ η₂) (9 / 20), lt_min (lt_min hη₁ hη₂) (by norm_num), ?_⟩
  intro ε hε hεη
  have hε₁ : ε < η₁ := hεη.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε < η₂ := hεη.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε₃ : ε < 9 / 20 := hεη.trans_le (min_le_right _ _)
  obtain ⟨w, D4, D6, z6, δ, N, r, rows, b, hD4, hδ, hb, hprin, hloss, hsup⟩ :=
    hrest ε hε hε₂
  obtain ⟨J, P, hgood, hid⟩ := supplied_add (hc1 ε hε hε₁) hsup
  -- the discarded mass
  choose v hv0 hvd using fun l : Fin N =>
    leaf_prime_cell_reference_density (r l) hδ (rows l)
  have hd : ReferenceDensity (∑ l : Fin N, v l)
      (fun x k => ∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) :=
    reference_density_sum Finset.univ v
      (fun l => primeCellCount (r l) δ (rows l)) (fun l _ => hvd l)
  have hd0 : 0 ≤ ∑ l : Fin N, v l := Finset.sum_nonneg (fun l _ => hv0 l)
  have hdb : (∑ l : Fin N, v l) < 0.0047 := (density_le_principal_bound hd hprin).trans_lt hb
  -- the signed list equals the top sieve minus the discarded sums on I1
  have hwin : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) =
        lowerRho x k - (buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) := by
    filter_upwards [hid, eventually_ge_atTop (1 : ℝ)] with x hx hx1 k hk
    rw [← hx k hk, lower_display_424 x k (lowCut_le_topCut hx1)]
    ring
  -- the discarded sums vanish on I at every k that fails the outer sift
  have hsift : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      siftedWeight k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 0 →
        buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k = 0 := by
    filter_upwards [hloss, eventually_outer_cut_exponent_lt hδ] with x hl hq k hk hsw
    have hno : ¬(k = 1 ∨ ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k.minFac) := by
      intro h
      rw [siftedWeight, ite_eq_left h] at hsw
      exact one_ne_zero hsw
    have hk1 : k ≠ 1 := fun h => hno (Or.inl h)
    have hmin : k.minFac < ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ :=
      lt_of_not_ge fun h => hno (Or.inr h)
    have hprime := Nat.minFac_prime hk1
    rw [← hl k hk]
    exact Finset.sum_eq_zero fun l _ =>
      primeCellCount_eq_zero (rows l) hprime (Nat.minFac_dvd k)
        (hq k.minFac hprime.pos hmin)
  have href : ReferenceDensity (1 - ∑ l : Fin N, v l)
      (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) := by
    have hsub : ReferenceDensity (1 + -∑ l : Fin N, v l)
        (fun x k => lowerRho x k +
          -∑ l : Fin N, primeCellCount (r l) δ (rows l) x k) :=
      reference_density_add lowerRho_reference_density (reference_density_neg hd)
    rw [sub_eq_add_neg]
    refine reference_density_of_eventually_eq ?_ hsub
    filter_upwards [hwin, hloss] with x hx hl k hk
    rw [hx k hk, hl k hk]
    ring
  set d : ℝ := ∑ l : Fin N, v l with hddef
  refine ⟨w, D4, D6, z6, J, fun i => (P i).j, fun i => (P i).R, fun i => (P i).z,
    fun i => (P i).γ, d * (3 / 47), d * (20 / 47), d * (20 / 47), d * (3 / 47),
    d * (1 / 47), ?_⟩
  intro raw trunc band
  refine ⟨hD4, fun i => (hgood i).1, ⟨by positivity, by linarith⟩,
    ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩,
    ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩,
    eventually_all.mpr (fun i => (hgood i).2.1), ?_, fun i => (hgood i).2.2.1, ?_,
    fun i => (hgood i).2.2.2⟩
  · filter_upwards [hwin, hsift, eventually_left_subset_reference hε₃,
      eventually_outer_cut_le_topCut] with x hx hs hsub hcut k hkI
    have hk := hsub hkI
    have hkn : k ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hraw : (∑ i : Fin J, (-1 : ℝ) ^ (P i).j * raw i x k) =
        lowerRho x k - (buchstabSum 4 D4 lowerCut4 x k + buchstabSum 6 D6 z6 x k) :=
      hx k hk
    rw [hraw]
    unfold section4SiftedFamily coeff
    rw [ite_eq_right hkn, lowerMinorant]
    by_cases hsw : k = 1 ∨ ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k.minFac
    · rw [siftedWeight, ite_eq_left hsw]
      ring
    · have hsw0 : siftedWeight k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 0 := by
        rw [siftedWeight, ite_eq_right hsw]
      have hρ : lowerRho x k = 0 := by
        have hno : ¬(k = 1 ∨ topCut x ≤ k.minFac) := by
          rintro (h1 | htop)
          · exact hsw (Or.inl h1)
          · exact hsw (Or.inr (hcut.trans htop))
        rw [lowerRho, roughIndicator, ite_eq_right hno]
      rw [hsw0, hρ, hs k hk hsw0]
      ring
  · have he : d * (3 / 47) + d * (20 / 47) + d * (20 / 47) + d * (3 / 47) + d * (1 / 47) =
        d := by ring
    rw [he]
    exact href

end LeanLab.BHP1997.P02Buchstab

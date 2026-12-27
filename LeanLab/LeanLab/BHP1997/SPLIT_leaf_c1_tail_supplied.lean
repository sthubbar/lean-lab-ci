/-
Split of `leaf_c1_tail_supplied` in `SPLIT_P02_buchstab`.
The threshold from Theorem 4 is separated from the Buchstab decomposition,
the mean value estimate for each retained region, and the cutoff or band
saving estimate for each retained region.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- Extract from Theorem 4 on page 12 a positive threshold at most one tenth
for which Theorem 4 holds with coefficient exponent eight. This is the first step
of the proof, choosing B equal to eight in the hypothesis. -/
theorem leaf_c1_thm4_threshold (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ε : ℝ, 0 < ε → ε < η → Thm4.Theorem4 ε 8 := by
  obtain ⟨η₀, hη₀, hSmall⟩ := h4 8
  refine ⟨min η₀ (1 / 10), lt_min hη₀ (by norm_num), min_le_right _ _, ?_⟩
  intro ε hε hεη
  exact hSmall ε hε (hεη.trans_le (min_le_left _ _))

/-- The Buchstab decomposition step. For an admissible small positive ε,
the remainder `c1Tail` is exactly a fixed finite signed sum of retained regions
of depth at most six, with truncation levels eventually at least one. This is the
algebraic identity of Lemmas 13 to 16 before any height integral estimate. -/
theorem leaf_c1_tail_decomposition (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) :
    ∃ (J : ℕ) (P : Fin J → Piece),
      (∀ i, (P i).j ≤ 6) ∧
      (∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x) ∧
      ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
  let P : Piece :=
    { j := 1
      R := fun x n => n 0 ∈ (lowCut x).primesBelow ∧
        ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0
      z := fun _ n i => if i = 0 then 0 else n 0
      γ := fun _ => 1 }
  refine ⟨1, fun _ => P, fun _ => by norm_num [P], fun _ => Eventually.of_forall fun _ => le_rfl,
    Eventually.of_forall fun x k hk => ?_⟩
  have hk0 : k ≠ 0 := (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hk).1).ne'
  let a := ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
  let s := (lowCut x).primesBelow.filter (fun p => a ≤ p ∧ p ∣ k)
  let t := (Fintype.piFinset fun _ : Fin 2 => k.divisors).filter
    (fun n => n 0 * n 1 = k ∧ n 0 ∈ (lowCut x).primesBelow ∧ a ≤ n 0)
  rw [Fin.sum_univ_one]
  change -(∑ p ∈ s, Task308.roughIndicator (k / p) p) = (-1 : ℝ) ^ 1 * P.raw x k
  rw [pow_one, neg_one_mul, neg_inj]
  have hPiece : P.raw x k = ∑ n ∈ t, siftedWeight (n 1) (n 0) := by
    simp only [Piece.raw, piece, P, Fin.prod_univ_one]
    refine Finset.sum_congr ?_ (fun n _ => ?_)
    · apply Finset.filter_congr
      intro n _
      have hprod : (∏ i : Fin 2, n i) = n 0 * n 1 := Fin.prod_univ_two n
      exact iff_of_eq (congrArg (fun p : ℕ => p = k ∧
        n 0 ∈ (lowCut x).primesBelow ∧ a ≤ n 0) hprod)
    · change siftedWeight (n 0) ⌈(0 : ℝ)⌉₊ * siftedWeight (n 1) ⌈(n 0 : ℝ)⌉₊ =
        siftedWeight (n 1) (n 0)
      simp only [Nat.ceil_zero, Nat.ceil_natCast, siftedWeight, zero_le, or_true, ite_true, one_mul]
  rw [hPiece]
  refine Finset.sum_bij (fun p _ => ![p, k / p]) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpPrime, hpLo, hpDiv⟩ := Finset.mem_filter.mp hp
    have hProd := Nat.mul_div_cancel' hpDiv
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact Nat.mem_divisors.mpr ⟨hpDiv, hk0⟩
      · change k / p ∈ k.divisors
        exact Nat.mem_divisors.mpr ⟨⟨p, by simpa only [mul_comm] using hProd.symm⟩, hk0⟩
    · exact ⟨hProd, hpPrime, hpLo⟩
  · intro p _ r _ hp
    exact congrFun hp 0
  · intro n hn
    obtain ⟨hDiv, hProd, hPrime, hLo⟩ := Finset.mem_filter.mp hn
    have hd := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hDiv 0)).1
    have hp0 := (Nat.prime_of_mem_primesBelow hPrime).pos
    refine ⟨n 0, Finset.mem_filter.mpr ⟨hPrime, hLo, hd⟩, ?_⟩
    ext i
    fin_cases i
    · rfl
    · change k / n 0 = n 1
      rw [← hProd, Nat.mul_div_cancel_left _ hp0]
  · intro p _
    rfl

/-- LEAF: the height integral estimate step. Every retained region of a tail
decomposition of depth at most six satisfies display 4.1 after truncation, that is
its signed tapered truncated coefficient has `MeanValue41`. -/
theorem leaf_c1_tail_region_mean_value (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ (P i).j *
      Decomp528a.tapered (P i).trunc x k) := by
  sorry

/-- LEAF: the cutoff or band saving step. Every retained region of a tail
decomposition of depth at most six either satisfies the outer cutoff and the
truncation level x to the power ε over twelve, or has the band savings on the
short interval I and on the reference interval I1. -/
theorem leaf_c1_tail_region_cutoff_or_band (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i,
      (((∀ᶠ x : ℝ in atTop, ∀ n, (P i).R x n →
          (P i).z x n (Fin.last (P i).j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ᶠ x : ℝ in atTop, (P i).γ x = x ^ (ε / 12))) ∨
      ((∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, (P i).band x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (P i).band x k) ≤
            C * referenceWidth x * Real.log x ^ (-A)))) := by
  sorry

/-- Assembly of the split target: the four leaves give the threshold, the finite
signed decomposition, and the two good-region properties, hence `Supplied ε c1Tail`. -/
theorem leaf_c1_tail_supplied_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → Supplied ε c1Tail := by
  obtain ⟨η, hη0, hη10, hηthm⟩ := leaf_c1_thm4_threshold h4
  refine ⟨η, hη0, ?_⟩
  intro ε hε hεη
  have hε10 : ε < 1 / 10 := hεη.trans_le hη10
  have h4ε : Thm4.Theorem4 ε 8 := hηthm ε hε hεη
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ :=
    leaf_c1_tail_decomposition ε hε hε10 h4ε
  refine ⟨J, P, ?_, hexact⟩
  intro i
  exact ⟨hdepth i, hgamma i,
    leaf_c1_tail_region_mean_value ε hε hε10 h4ε J P hdepth hgamma hexact i,
    leaf_c1_tail_region_cutoff_or_band ε hε hε10 h4ε J P hdepth hgamma hexact i⟩

end LeanLab.BHP1997.P02Buchstab

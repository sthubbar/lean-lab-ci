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

/-- LEAF: extract from Theorem 4 on page 3 a positive threshold at most one tenth
for which Theorem 4 holds with coefficient exponent eight. This is the first step
of the proof, choosing B equal to eight in the hypothesis. -/
theorem leaf_c1_thm4_threshold (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ε : ℝ, 0 < ε → ε < η → Thm4.Theorem4 ε 8 := by
  obtain ⟨ε₀, hε₀, hε₀thm⟩ := h4 8
  refine ⟨min ε₀ (1 / 10), lt_min hε₀ (by norm_num), min_le_right _ _, ?_⟩
  intro ε hε hεη
  exact hε₀thm ε hε (hεη.trans_le (min_le_left _ _))

/-- A depth one region has one sifted first factor at the cutoff of its first
coordinate and the weight of its second coordinate at the cutoff of the last
coordinate. PROVED helper. -/
private theorem piece_one_q127d (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (1 + 1) → ℕ) → Fin (1 + 1) → ℝ) (w : ℝ → ℕ → ℝ → ℝ) (x : ℝ)
    (k : ℕ) :
    piece 1 R z w x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) ⌈z x n (Fin.castSucc (0 : Fin 1))⌉₊ *
          w x (n (Fin.last (1 : ℕ))) (z x n (Fin.last (1 : ℕ))) := by
  unfold piece
  apply Finset.sum_congr rfl
  intro n _
  rw [Fin.prod_univ_one]
  have h0 : (Fin.castSucc (0 : Fin 1)) = (0 : Fin (1 + 1)) := by decide
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  rw [h0, h1]

/-- For a tuple with positive first coordinate the second coordinate is the quotient.
PROVED helper. -/
private theorem coord_one_eq_div_q127d {k n₀ n₁ : ℕ} (hn₀ : n₀ ≠ 0) (h : n₀ * n₁ = k) :
    n₁ = k / n₀ :=
  (Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hn₀)).mp (by rw [h]; exact (Nat.mul_div_cancel' (h ▸ dvd_mul_right n₀ n₁)).symm)

/-- For an abstract region predicate the tuple sum is the prime sum: the map taking a
tuple to its first coordinate is a bijection from the retained tuples onto the primes of
the outer range dividing k, and at a retained tuple the first factor is one and the second
factor is the rough indicator of the cofactor at the prime. PROVED helper. -/
private theorem tuple_sum_eq_prime_sum_q127d (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (hRsub : ∀ n, R x n → (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x)
    (hRmk : ∀ p : ℕ, p.Prime → ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p → p < lowCut x →
      R x (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p)) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) (n 0) * siftedWeight (n 1) (n 0) =
      ∑ p ∈ (lowCut x).primesBelow.filter
        (fun p => ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p ∧ p ∣ k),
        roughIndicator (k / p) p := by
  have hfirst : ∀ m : ℕ, m.Prime → siftedWeight m m = 1 := by
    intro m hm
    unfold siftedWeight
    rw [ite_eq_left (Or.inr (le_of_eq (Nat.Prime.minFac_eq hm).symm))]
  refine Finset.sum_bij (fun n _ => n 0) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0dvd : n 0 ∣ k := by
      rw [← hprod]
      exact dvd_mul_right (n 0) (n 1)
    refine Finset.mem_filter.mpr ⟨?_, hR.2.1, hn0dvd⟩
    exact Nat.mem_primesBelow.mpr ⟨hR.2.2, hR.1⟩
  · intro n hn m hm hnm
    have hn' := Finset.mem_filter.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hprod_n := hn'.2.1
    have hprod_m := hm'.2.1
    rw [Fin.prod_univ_two] at hprod_n hprod_m
    have hn0 : n 0 ≠ 0 := fun h => (hRsub n hn'.2.2).1.ne_zero h
    have hm0 : m 0 ≠ 0 := fun h => (hRsub m hm'.2.2).1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_q127d hn0 hprod_n
    have e2 : m 1 = k / m 0 := coord_one_eq_div_q127d hm0 hprod_m
    funext i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with h | h
    · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
      exact hnm
    · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h, e1, e2, hnm]
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpp : p ∈ (lowCut x).primesBelow := hpf.1
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hpp).2
    have hlt : p < lowCut x := (Nat.mem_primesBelow.mp hpp).1
    have hdvd : p ∣ k := hpf.2.2
    refine ⟨fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro i
        have hiv : i.val = 0 ∨ i.val = 1 := by omega
        rcases hiv with h | h
        · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨hdvd, hk⟩
        · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hk⟩
      · have hprod : (∏ i : Fin (1 + 1),
            (if i = (0 : Fin (1 + 1)) then p else k / p)) =
            (if (0 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) *
              (if (1 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) :=
          Fin.prod_univ_two _
        rw [hprod]
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        exact Nat.mul_div_cancel' hdvd
      · exact hRmk p hprime hpf.2.1 hlt
    · exact ite_eq_left rfl
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0 : n 0 ≠ 0 := fun h => hR.1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_q127d hn0 hprod
    rw [hfirst _ hR.1, one_mul, e1]
    rfl

/-- The Buchstab remainder is minus the exactly sifted coefficient of the depth one
region whose first coordinate is a prime in the outer range and whose last cutoff
is that prime. The identity holds at every x and every positive k. PROVED helper. -/
private theorem c1Tail_eq_neg_raw_q127d (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    c1Tail x k = (-1 : ℝ) ^ 1 *
      ((⟨1, fun x n => (n 0).Prime ∧
          ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
        fun _ n _ => (n 0 : ℝ), fun _ => 1⟩ : Piece).raw) x k := by
  have hceil : ∀ m : ℕ, (⌈(m : ℝ)⌉₊ : ℕ) = m := fun m => Nat.ceil_natCast m
  -- the depth one formula for the raw coefficient, with both cutoffs reduced
  simp only [Piece.raw]
  rw [piece_one_q127d]
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  simp only [h1, hceil]
  -- the tuple sum is the prime sum of the Buchstab remainder
  rw [tuple_sum_eq_prime_sum_q127d x hk (fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x)
    (fun _ h => h) (fun _ hp hle hlt => ⟨hp, hle, hlt⟩)]
  rw [pow_one, neg_one_mul]
  unfold c1Tail
  rfl

/-- LEAF: the Buchstab decomposition step. For an admissible small positive ε,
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
  refine ⟨1, fun _ => ⟨1, fun x n => (n 0).Prime ∧
      ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ n 0 ∧ n 0 < lowCut x,
    fun _ n _ => (n 0 : ℝ), fun _ => 1⟩, ?_, ?_, ?_⟩
  · intro i
    show (1 : ℕ) ≤ 6
    decide
  · intro i
    exact Eventually.of_forall fun _ => le_rfl
  · refine Eventually.of_forall fun x k hk => ?_
    have hk0 : k ≠ 0 := by
      have hlt := (Finset.mem_Ioc.mp hk).1
      omega
    rw [Fin.sum_univ_one]
    exact c1Tail_eq_neg_raw_q127d x hk0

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

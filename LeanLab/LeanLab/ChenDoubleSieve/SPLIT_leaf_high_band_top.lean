import LeanLab.ChenDoubleSieve.SPLIT_pair_high_upper
import LeanLab.ChenDoubleSieve.SPLIT_leaf_high_band_mid_Aux2_w3n8r

/-!
Split of the top first-prime band of the high range into three sub-bands.
Each sub-band leaf is one finite switched prime-sum upper estimate, and the
assembly combines the three leaves with no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF. Step one of the top-band assembly: the first slice of the top
first-prime band, the range N^(1/4) < p1 ≤ N^(1/3), satisfies the switched
finite prime-sum upper estimate with one third of the error budget. This is
the first summand of the partition cut of the sealed statement. -/
theorem leaf_high_band_top_fourth_third :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hq4 : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hq4 (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step two of the top-band assembly: the middle slice of the top
first-prime band, the range N^(1/3) < p1 ≤ N^(1/2), satisfies the switched
finite prime-sum upper estimate with one third of the error budget. This is
the second summand of the partition cut of the sealed statement. -/
theorem leaf_high_band_top_third_half :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hq3 : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hq3 (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step three of the top-band assembly: the top slice of the top
first-prime band, the range p1 > N^(1/2), satisfies the switched finite
prime-sum upper estimate with one third of the error budget. This is the
third summand of the partition cut of the sealed statement. -/
theorem leaf_high_band_top_above_half :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hq2 : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := (Finset.mem_filter.mp hq).2
    intro hle
    exact hq2 (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- Glue: splitting a finite sum along three ordered cuts of a real threshold. -/
private theorem sum_top_three_bands {α : Type*} (s : Finset α) (x a : α → ℝ) (A B C : ℝ)
    (hAB : A ≤ B) (hBC : B ≤ C) :
    ∑ q ∈ s.filter (fun q => ¬ x q ≤ A), a q =
      ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ C), a q := by
  let H : α → Prop := fun q => ¬ x q ≤ A
  let P : α → Prop := fun q => x q ≤ B
  let Q : α → Prop := fun q => x q ≤ C
  have h1 : (s.filter H).filter P = s.filter (fun q => H q ∧ P q) := by
    ext q
    simp [Finset.mem_filter, and_assoc]
  have h2 : ((s.filter H).filter (fun q => ¬ P q)).filter Q =
      s.filter (fun q => ¬ P q ∧ Q q) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hq, _⟩, hP⟩, hQ⟩
      exact ⟨hq, hP, hQ⟩
    · rintro ⟨hq, hP, hQ⟩
      refine ⟨⟨⟨hq, ?_⟩, hP⟩, hQ⟩
      intro hle
      exact hP (le_trans hle hAB)
  have h3 : ((s.filter H).filter (fun q => ¬ P q)).filter (fun q => ¬ Q q) =
      s.filter (fun q => ¬ Q q) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hq, _⟩, _⟩, hQ⟩
      exact ⟨hq, hQ⟩
    · rintro ⟨hq, hQ⟩
      refine ⟨⟨⟨hq, ?_⟩, ?_⟩, hQ⟩
      · intro hle
        exact hQ (le_trans (le_trans hle hAB) hBC)
      · intro hle
        exact hQ (le_trans hle hBC)
  have hL : ∑ q ∈ s.filter (fun q => ¬ x q ≤ A), a q = ∑ q ∈ s.filter H, a q := rfl
  rw [hL, ← sum_filter_add_sum_filter_not (s.filter H) P a,
    ← sum_filter_add_sum_filter_not ((s.filter H).filter (fun q => ¬ P q)) Q a,
    h1, h2, h3]
  simp [H, P, Q]
  rw [add_assoc]

/-- Assembly of the top-band switched estimate from the three slice leaves. -/
theorem leaf_high_band_top_split :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N → ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)), (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤ CN N * N / log N * ∑ q ∈ (refinedPairs N).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)), refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) + η * Θ N := by
  intro η hη
  have h3 : 0 < η / 3 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_high_band_top_fourth_third (η / 3) h3
  obtain ⟨A2, hA2⟩ := leaf_high_band_top_third_half (η / 3) h3
  obtain ⟨A3, hA3⟩ := leaf_high_band_top_above_half (η / 3) h3
  refine ⟨max (max A1 A2) (max A3 2), ?_⟩
  intro N hE hN
  have hN1 : 1 ≤ N := by
    have h2 : 2 ≤ N :=
      le_trans (le_max_right A3 2)
        (le_trans (le_max_right (max A1 A2) (max A3 2)) hN)
    omega
  have hA1' : A1 ≤ N :=
    le_trans (le_max_left A1 A2)
      (le_trans (le_max_left (max A1 A2) (max A3 2)) hN)
  have hA2' : A2 ≤ N :=
    le_trans (le_max_right A1 A2)
      (le_trans (le_max_left (max A1 A2) (max A3 2)) hN)
  have hA3' : A3 ≤ N :=
    le_trans (le_max_left A3 2)
      (le_trans (le_max_right (max A1 A2) (max A3 2)) hN)
  have h1 := hA1 N hE hA1'
  have h2 := hA2 N hE hA2'
  have h3' := hA3 N hE hA3'
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hAB : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hBC : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hS := sum_top_three_bands (refinedPairs N) (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ))
    ((N : ℝ) ^ (1 / 4 : ℝ)) ((N : ℝ) ^ (1 / 3 : ℝ)) ((N : ℝ) ^ (1 / 2 : ℝ)) hAB hBC
  have hW := sum_top_three_bands (refinedPairs N) (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
    ((N : ℝ) ^ (1 / 4 : ℝ)) ((N : ℝ) ^ (1 / 3 : ℝ)) ((N : ℝ) ^ (1 / 2 : ℝ)) hAB hBC
  rw [hS, hW, mul_add, mul_add]
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite

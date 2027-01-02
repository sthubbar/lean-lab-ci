import LeanLab.ChenDoubleSieve.SPLIT_pair_high_upper
import LeanLab.ChenDoubleSieve.SPLIT_leaf_high_band_mid_Aux2_w3n8r

/-!
Split of `leaf_high_band_mid` from SPLIT_pair_high_upper.
The middle first-prime band N^(1/6) < p1 ≤ N^(1/4) is cut at the two
intermediate exponents N^(1/5) and N^(2/9), giving three switched
upper estimates whose sum is the sealed statement.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF. Step one of the middle-band assembly: the lowest part of the middle first-prime band, the range N^(1/6) < p1 ≤ N^(1/5), satisfies the switched upper estimate with one third of the error budget. This is the bottom slice of the band cut of the sealed statement. -/
theorem leaf_high_band_mid_low :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step two of the middle-band assembly: the central part of the middle first-prime band, the range N^(1/5) < p1 ≤ N^(2/9), satisfies the switched upper estimate with one third of the error budget. This is the middle slice of the band cut of the sealed statement. -/
theorem leaf_high_band_mid_mid :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step three of the middle-band assembly: the top part of the middle first-prime band, the range N^(2/9) < p1 ≤ N^(1/4), satisfies the switched upper estimate with one third of the error budget. This is the top slice of the band cut of the sealed statement. -/
theorem leaf_high_band_mid_high :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_w3n8r η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- Glue: splitting a finite sum along three ordered cuts of a real threshold inside a bounded band. -/
private theorem sum_mid_three_bands {α : Type*} (s : Finset α) (x a : α → ℝ)
    (A B C D : ℝ) (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) :
    ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ D), a q =
      ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D), a q := by
  have h1 : (s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ D)).filter (fun q => x q ≤ B) =
      s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, ⟨hA, _⟩⟩, hB⟩
      exact ⟨hq, hA, hB⟩
    · rintro ⟨hq, hA, hB⟩
      exact ⟨⟨hq, ⟨hA, le_trans hB (le_trans hBC hCD)⟩⟩, hB⟩
  have h2 : (s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ D)).filter (fun q => ¬ x q ≤ B) =
      s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ D) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, ⟨_, hD⟩⟩, hB⟩
      exact ⟨hq, hB, hD⟩
    · rintro ⟨hq, hB, hD⟩
      exact ⟨⟨hq, ⟨fun hle => hB (le_trans hle hAB), hD⟩⟩, hB⟩
  have h3 : (s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ D)).filter (fun q => x q ≤ C) =
      s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, ⟨hB, _⟩⟩, hC⟩
      exact ⟨hq, hB, hC⟩
    · rintro ⟨hq, hB, hC⟩
      exact ⟨⟨hq, ⟨hB, le_trans hC hCD⟩⟩, hC⟩
  have h4 : (s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ D)).filter (fun q => ¬ x q ≤ C) =
      s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, ⟨_, hD⟩⟩, hC⟩
      exact ⟨hq, hC, hD⟩
    · rintro ⟨hq, hC, hD⟩
      exact ⟨⟨hq, ⟨fun hle => hC (le_trans hle hBC), hD⟩⟩, hC⟩
  rw [← sum_filter_add_sum_filter_not (s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ D))
        (fun q => x q ≤ B) a, h1,
    ← sum_filter_add_sum_filter_not ((s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ D)).filter
        (fun q => ¬ x q ≤ B)) (fun q => x q ≤ C) a, h2, h3, h4, add_assoc]

/-- Assembly of the middle band switched estimate from the three slice leaves. -/
theorem leaf_high_band_mid_split :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  have h3 : 0 < η / 3 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_high_band_mid_low (η / 3) h3
  obtain ⟨A2, hA2⟩ := leaf_high_band_mid_mid (η / 3) h3
  obtain ⟨A3, hA3⟩ := leaf_high_band_mid_high (η / 3) h3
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
  have hAB : (N : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hBC : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (2 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hCD : (N : ℝ) ^ (2 / 9 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hS := sum_mid_three_bands (refinedPairs N) (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ))
    ((N : ℝ) ^ (1 / 6 : ℝ)) ((N : ℝ) ^ (1 / 5 : ℝ)) ((N : ℝ) ^ (2 / 9 : ℝ))
    ((N : ℝ) ^ (1 / 4 : ℝ)) hAB hBC hCD
  have hW := sum_mid_three_bands (refinedPairs N) (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
    ((N : ℝ) ^ (1 / 6 : ℝ)) ((N : ℝ) ^ (1 / 5 : ℝ)) ((N : ℝ) ^ (2 / 9 : ℝ))
    ((N : ℝ) ^ (1 / 4 : ℝ)) hAB hBC hCD
  rw [hS, hW, mul_add, mul_add]
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite

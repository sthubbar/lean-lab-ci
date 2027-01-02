import LeanLab.ChenDoubleSieve.SPLIT_pair_high_upper
import LeanLab.ChenDoubleSieve.SPLIT_leaf_high_band_low_Aux2_q7v4t9

/-!
Split of the lowest high first-prime band into four sub-bands.
Each band leaf is one finite switched prime-sum upper estimate.
The assembly combines the four band leaves with no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF. Step one: the lowest sub-band of the band, with first prime
`N^(1/10) < p1 ≤ N^(1/9)`, satisfies the switched finite prime-sum upper
estimate with the full error budget. -/
theorem leaf_high_band_low_band_one :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_q7v4t9 η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step two: the second sub-band of the band, with first prime
`N^(1/9) < p1 ≤ N^(1/8)`, satisfies the switched finite prime-sum upper
estimate with the full error budget. -/
theorem leaf_high_band_low_band_two :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_q7v4t9 η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step three: the third sub-band of the band, with first prime
`N^(1/8) < p1 ≤ N^(1/7)`, satisfies the switched finite prime-sum upper
estimate with the full error budget. -/
theorem leaf_high_band_low_band_three :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_q7v4t9 η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- LEAF. Step four: the top sub-band of the band, with first prime
`N^(1/7) < p1 ≤ N^(1/6)`, satisfies the switched finite prime-sum upper
estimate with the full error budget. -/
theorem leaf_high_band_low_band_four :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  obtain ⟨N0, hN0⟩ := pair_high_upper_P_q7v4t9 η hη
  refine ⟨max N0 2, fun N hE hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
  set P : Finset (ℕ × ℕ) := (refinedPairs N).filter
      (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) ∧
        (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ)) with hPdef
  have hPsub : ∀ q ∈ P, q ∈ refinedPairs N := fun q hq => (Finset.mem_filter.mp hq).1
  have hPnot : ∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro q hq
    have hqcut : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
      (Finset.mem_filter.mp hq).2.1
    intro hle
    exact hqcut (le_trans hle hpow)
  simpa [P] using hN0 N hE hN0' P hPsub hPnot

/-- Glue: splitting a finite sum on a bounded interval along four ordered
real thresholds. -/
private theorem sum_four_bands_high_low {α : Type*} (s : Finset α) (x a : α → ℝ)
    (A B C D E : ℝ) (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) (hDE : D ≤ E) :
    ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ E), a q =
      ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ D ∧ x q ≤ E), a q := by
  let H : α → Prop := fun q => ¬ x q ≤ A ∧ x q ≤ E
  let P : α → Prop := fun q => x q ≤ B
  let Q : α → Prop := fun q => x q ≤ C
  let R : α → Prop := fun q => x q ≤ D
  have h1 : (s.filter H).filter P = s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hH⟩, hB⟩
      exact ⟨hq, hH.1, hB⟩
    · rintro ⟨hq, hA, hB⟩
      exact ⟨⟨hq, ⟨hA, le_trans hB (le_trans hBC (le_trans hCD hDE))⟩⟩, hB⟩
  have h2 : ((s.filter H).filter (fun q => ¬ P q)).filter Q =
      s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hq, hH⟩, hB⟩, hC⟩
      exact ⟨hq, hB, hC⟩
    · rintro ⟨hq, hB, hC⟩
      have hA : ¬ x q ≤ A := fun hle => hB (le_trans hle hAB)
      have hE : x q ≤ E := le_trans hC (le_trans hCD hDE)
      exact ⟨⟨⟨hq, ⟨hA, hE⟩⟩, hB⟩, hC⟩
  have h3 : (((s.filter H).filter (fun q => ¬ P q)).filter (fun q => ¬ Q q)).filter R =
      s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hq, hH⟩, hB⟩, hC⟩, hD⟩
      exact ⟨hq, hC, hD⟩
    · rintro ⟨hq, hC, hD⟩
      have hB : ¬ x q ≤ B := fun hle => hC (le_trans hle hBC)
      have hA : ¬ x q ≤ A := fun hle => hC (le_trans (le_trans hle hAB) hBC)
      have hE : x q ≤ E := le_trans hD hDE
      exact ⟨⟨⟨⟨hq, ⟨hA, hE⟩⟩, hB⟩, hC⟩, hD⟩
  have h4 : ((((s.filter H).filter (fun q => ¬ P q)).filter (fun q => ¬ Q q)).filter
      (fun q => ¬ R q)) = s.filter (fun q => ¬ x q ≤ D ∧ x q ≤ E) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hq, hH⟩, hB⟩, hC⟩, hD⟩
      exact ⟨hq, hD, hH.2⟩
    · rintro ⟨hq, hD, hE⟩
      have hC : ¬ x q ≤ C := fun hle => hD (le_trans hle hCD)
      have hB : ¬ x q ≤ B := fun hle => hD (le_trans (le_trans hle hBC) hCD)
      have hA : ¬ x q ≤ A := fun hle => hD (le_trans (le_trans (le_trans hle hAB) hBC) hCD)
      exact ⟨⟨⟨⟨hq, ⟨hA, hE⟩⟩, hB⟩, hC⟩, hD⟩
  have hL : ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ E), a q = ∑ q ∈ s.filter H, a q := rfl
  rw [hL,
    ← sum_filter_add_sum_filter_not (s.filter H) P a,
    ← sum_filter_add_sum_filter_not ((s.filter H).filter (fun q => ¬ P q)) Q a,
    ← sum_filter_add_sum_filter_not (((s.filter H).filter (fun q => ¬ P q)).filter
      (fun q => ¬ Q q)) R a,
    h1, h2, h3, h4]
  ring

/-- Assembly of the lowest high first-prime band estimate from the four
sub-band leaves with the target statement unchanged. -/
theorem leaf_high_band_low_split :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  have h4 : 0 < η / 4 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_high_band_low_band_one (η / 4) h4
  obtain ⟨A2, hA2⟩ := leaf_high_band_low_band_two (η / 4) h4
  obtain ⟨A3, hA3⟩ := leaf_high_band_low_band_three (η / 4) h4
  obtain ⟨A4, hA4⟩ := leaf_high_band_low_band_four (η / 4) h4
  refine ⟨max (max (max A1 A2) A3) (max A4 2), ?_⟩
  intro N hE hN
  have hN2 : 2 ≤ N :=
    le_trans (le_max_right A4 2)
      (le_trans (le_max_right (max (max A1 A2) A3) (max A4 2)) hN)
  have h1N : A1 ≤ N :=
    le_trans (le_max_left A1 A2)
      (le_trans (le_max_left (max A1 A2) A3)
        (le_trans (le_max_left (max (max A1 A2) A3) (max A4 2)) hN))
  have h2N : A2 ≤ N :=
    le_trans (le_max_right A1 A2)
      (le_trans (le_max_left (max A1 A2) A3)
        (le_trans (le_max_left (max (max A1 A2) A3) (max A4 2)) hN))
  have h3N : A3 ≤ N :=
    le_trans (le_max_right (max A1 A2) A3)
      (le_trans (le_max_left (max (max A1 A2) A3) (max A4 2)) hN)
  have h4N : A4 ≤ N :=
    le_trans (le_max_left A4 2)
      (le_trans (le_max_right (max (max A1 A2) A3) (max A4 2)) hN)
  have h1' := hA1 N hE h1N
  have h2' := hA2 N hE h2N
  have h3' := hA3 N hE h3N
  have h4' := hA4 N hE h4N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hAB : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hBC : (N : ℝ) ^ (1 / 9 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hCD : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hDE : (N : ℝ) ^ (1 / 7 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hS := sum_four_bands_high_low (refinedPairs N)
    (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ))
    ((N : ℝ) ^ (1 / 10 : ℝ)) ((N : ℝ) ^ (1 / 9 : ℝ)) ((N : ℝ) ^ (1 / 8 : ℝ))
    ((N : ℝ) ^ (1 / 7 : ℝ)) ((N : ℝ) ^ (1 / 6 : ℝ)) hAB hBC hCD hDE
  have hW := sum_four_bands_high_low (refinedPairs N)
    (fun q : ℕ × ℕ => (q.1 : ℝ))
    (fun q => refinedWeight N q.1 /
      (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))))
    ((N : ℝ) ^ (1 / 10 : ℝ)) ((N : ℝ) ^ (1 / 9 : ℝ)) ((N : ℝ) ^ (1 / 8 : ℝ))
    ((N : ℝ) ^ (1 / 7 : ℝ)) ((N : ℝ) ^ (1 / 6 : ℝ)) hAB hBC hCD hDE
  rw [hS, hW, mul_add, mul_add, mul_add]
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite

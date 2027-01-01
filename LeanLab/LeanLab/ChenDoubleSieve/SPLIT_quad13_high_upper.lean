import LeanLab.ChenDoubleSieve.Decomp349cSplitFinite

/-!
Split of `quad13_high_upper` from Decomp349cSplitFinite.
The high first-prime range N^(1/10) < p1 < N^(29/250) is cut at the
three intermediate exponents N^(21/200), N^(11/100) and N^(113/1000),
giving four finite switched linear-sieve upper estimates whose sum is
the sealed statement.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- LEAF. Step one: the lowest band of the high first-prime range,
N^(1/10) < p1 ≤ N^(21/200), satisfies the switched linear-sieve upper
estimate with the full error budget. -/
theorem leaf_quad13_high_p1_band_one (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (21 / 200 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (21 / 200 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF. Step two: the second band of the high first-prime range,
N^(21/200) < p1 ≤ N^(11/100), satisfies the switched linear-sieve upper
estimate with the full error budget. -/
theorem leaf_quad13_high_p1_band_two (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (21 / 200 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (11 / 100 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (21 / 200 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (11 / 100 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF. Step three: the third band of the high first-prime range,
N^(11/100) < p1 ≤ N^(113/1000), satisfies the switched linear-sieve upper
estimate with the full error budget. -/
theorem leaf_quad13_high_p1_band_three (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (11 / 100 : ℝ) ∧
            (q.1 : ℝ) ≤ (N : ℝ) ^ (113 / 1000 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (11 / 100 : ℝ) ∧
                (q.1 : ℝ) ≤ (N : ℝ) ^ (113 / 1000 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- LEAF. Step four: the top band of the high first-prime range,
p1 > N^(113/1000), satisfies the switched linear-sieve upper estimate
with the full error budget. -/
theorem leaf_quad13_high_p1_band_four (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (113 / 1000 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter
              (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (113 / 1000 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  sorry

/-- Glue: splitting a finite sum along three ordered real thresholds. -/
private theorem sum_four_bands_quad13 {α : Type*} (s : Finset α) (x a : α → ℝ)
    (A B C D : ℝ) (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) :
    ∑ q ∈ s.filter (fun q => ¬ x q ≤ A), a q =
      ∑ q ∈ s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D), a q
      + ∑ q ∈ s.filter (fun q => ¬ x q ≤ D), a q := by
  let H : α → Prop := fun q => ¬ x q ≤ A
  let P : α → Prop := fun q => x q ≤ B
  let Q : α → Prop := fun q => x q ≤ C
  let R : α → Prop := fun q => x q ≤ D
  have h1 : (s.filter H).filter P = s.filter (fun q => ¬ x q ≤ A ∧ x q ≤ B) := by
    ext q
    simp [H, P, Finset.mem_filter, and_assoc]
  have h2 : ((s.filter H).filter (fun q => ¬ P q)).filter Q =
      s.filter (fun q => ¬ x q ≤ B ∧ x q ≤ C) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hq, _⟩, hP⟩, hQ⟩
      exact ⟨hq, hP, hQ⟩
    · rintro ⟨hq, hP, hQ⟩
      refine ⟨⟨⟨hq, ?_⟩, hP⟩, hQ⟩
      intro hle
      exact hP (le_trans hle hAB)
  have h3 : (((s.filter H).filter (fun q => ¬ P q)).filter (fun q => ¬ Q q)).filter R =
      s.filter (fun q => ¬ x q ≤ C ∧ x q ≤ D) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hq, _⟩, _⟩, hQ⟩, hR⟩
      exact ⟨hq, hQ, hR⟩
    · rintro ⟨hq, hQ, hR⟩
      refine ⟨⟨⟨⟨hq, ?_⟩, ?_⟩, hQ⟩, hR⟩
      · intro hle
        exact hQ (le_trans (le_trans hle hAB) hBC)
      · intro hle
        exact hQ (le_trans hle hBC)
  have h4 : ((((s.filter H).filter (fun q => ¬ P q)).filter (fun q => ¬ Q q)).filter
      (fun q => ¬ R q)) = s.filter (fun q => ¬ x q ≤ D) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨⟨hq, _⟩, _⟩, _⟩, hR⟩
      exact ⟨hq, hR⟩
    · rintro ⟨hq, hR⟩
      refine ⟨⟨⟨⟨hq, ?_⟩, ?_⟩, ?_⟩, hR⟩
      · intro hle
        exact hR (le_trans (le_trans (le_trans hle hAB) hBC) hCD)
      · intro hle
        exact hR (le_trans (le_trans hle hBC) hCD)
      · intro hle
        exact hR (le_trans hle hCD)
  have hL : ∑ q ∈ s.filter (fun q => ¬ x q ≤ A), a q = ∑ q ∈ s.filter H, a q := rfl
  rw [hL,
    ← sum_filter_add_sum_filter_not (s.filter H) P a,
    ← sum_filter_add_sum_filter_not ((s.filter H).filter (fun q => ¬ P q)) Q a,
    ← sum_filter_add_sum_filter_not (((s.filter H).filter (fun q => ¬ P q)).filter
      (fun q => ¬ Q q)) R a,
    h1, h2, h3, h4]
  ring

/-- Assembly of the high first-prime switched estimate from the four band leaves. -/
theorem quad13_high_upper_split (ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedQuads N 10).filter (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
              (quadProduct q * log q.2.1)
          + η * Θ N := by
  intro η hη
  have h4 : 0 < η / 4 := by linarith
  obtain ⟨A1, hA1⟩ := leaf_quad13_high_p1_band_one ω hω (η / 4) h4
  obtain ⟨A2, hA2⟩ := leaf_quad13_high_p1_band_two ω hω (η / 4) h4
  obtain ⟨A3, hA3⟩ := leaf_quad13_high_p1_band_three ω hω (η / 4) h4
  obtain ⟨A4, hA4⟩ := leaf_quad13_high_p1_band_four ω hω (η / 4) h4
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
  have hA1' := hA1 N hE h1N
  have hA2' := hA2 N hE h2N
  have hA3' := hA3 N hE h3N
  have hA4' := hA4 N hE h4N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hAB : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (21 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hBC : (N : ℝ) ^ (21 / 200 : ℝ) ≤ (N : ℝ) ^ (11 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hCD : (N : ℝ) ^ (11 / 100 : ℝ) ≤ (N : ℝ) ^ (113 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNpos (by norm_num)
  have hS := sum_four_bands_quad13 (refinedQuads N 10)
    (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℝ))
    (fun q => (S (primeSequence N) (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) (N * q.1) q.2.1 : ℝ))
    ((N : ℝ) ^ (1 / 10 : ℝ)) ((N : ℝ) ^ (21 / 200 : ℝ))
    ((N : ℝ) ^ (11 / 100 : ℝ)) ((N : ℝ) ^ (113 / 1000 : ℝ)) hAB hBC hCD
  have hW := sum_four_bands_quad13 (refinedQuads N 10)
    (fun q : ℕ × ℕ × ℕ × ℕ => (q.1 : ℝ))
    (fun q => refinedWeight N q.1 * ω (log ((N : ℝ) / quadProduct q) / log q.2.1) /
      (quadProduct q * log q.2.1))
    ((N : ℝ) ^ (1 / 10 : ℝ)) ((N : ℝ) ^ (21 / 200 : ℝ))
    ((N : ℝ) ^ (11 / 100 : ℝ)) ((N : ℝ) ^ (113 / 1000 : ℝ)) hAB hBC hCD
  rw [hS, hW, mul_add, mul_add, mul_add]
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite

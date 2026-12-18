/-
Split of the double-zero estimate in the intermediate-margin case.
The modulus sum is divided into its principal and remaining parts.  Two partial
estimates add at the fixed endpoint l = 0.001, while a separate logarithmic
threshold places that endpoint above the required lower bound.
-/
import LeanLab.ExceptionalSet.DecompF10158

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: modulus partition of the double-zero term. For every N and k, majorD4 N k
is the sum of its q = 1 part and its q ≠ 1 part, with both parts expanded as filtered
sums over moduli, reduced residue classes and the two real integrals. This additive
identity is the first step before either part is estimated. -/
theorem LEAF_major84_d4_case3_modulus_split (N k : ℕ) :
    let D4part : (ℕ → Prop) → ℂ := fun p =>
      ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
    majorD4 N k = D4part (fun q => q = 1) + D4part (fun q => q ≠ 1) := by
  unfold majorD4
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊PP N⌋₊) (fun q => q = 1)]
  congr 1
  · refine Finset.sum_congr ?_ (fun x _ => rfl)
    congr 1
  · refine Finset.sum_congr ?_ (fun x _ => rfl)
    congr 1

private theorem d4_case3_principal_moduli {N : ℕ} (hP : 1 ≤ ⌊PP N⌋₊) :
    (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1) = {1} := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  omega

private theorem d4_case3_principal_part_eq (N k : ℕ) (hP : 1 ≤ ⌊PP N⌋₊) :
    (∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter (fun q => q = 1),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
    ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
      ∫ t in aa N..bb N,
        majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
          majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
          Lu2010Orth.ee (-(k : ℝ) * z) := by
  rw [d4_case3_principal_moduli hP]
  simp

private theorem d4_case3_principal_part_eq_let (N k : ℕ) (hP : 1 ≤ ⌊PP N⌋₊) :
    let D4part : (ℕ → Prop) → ℂ := fun p =>
      ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
        ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
          ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
            ∫ t in aa N..bb N,
              majorJ N q h (t * dd N + dd N) (t * dd N) z *
                majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
    D4part (fun q => q = 1) =
      ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z) := by
  dsimp only
  apply Eq.trans ?_ (d4_case3_principal_part_eq N k hP)
  refine Finset.sum_congr ?_ (fun x _ => rfl)
  congr 1

private theorem d4_case3_one_le_floor_PP {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊PP N⌋₊ := by
  apply Nat.one_le_floor_iff _ |>.2
  apply Real.one_le_rpow
  · exact_mod_cast hN
  · unfold c
    norm_num

private theorem d4_case3_principal_of_single_integral
    (C : ℝ) (hC : 0 ≤ C) (N0 : ℕ)
    (hbound : ∀ N : ℕ, 1 ≤ N → N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ‖∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
        ∫ t in aa N..bb N,
          majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
            majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
            Lu2010Orth.ee (-(k : ℝ) * z)‖ < S * (0.4995 + E) + R / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4part (fun q => q = 1)‖ < S * (0.4995 + E) + R / 2 := by
  refine ⟨C, hC, max 1 N0, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N0 ≤ N := le_trans (le_max_right _ _) hN
  dsimp only
  exact (congrArg norm (d4_case3_principal_part_eq_let N k (d4_case3_one_le_floor_PP hN1))).trans_lt
    (hbound N hN1 hN0 hexc k hk hke)

/-- LEAF: principal-modulus half of the intermediate-margin estimate. For large N,
under ¬ SmallExc N and even k in Win N, the q = 1 part is strictly below majorScale
times (0.4995 + C (log log N)^(-1/2)) plus half the printed remainder. The constant
and threshold are independent of N and k. -/
theorem LEAF_major84_d4_case3_principal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4part (fun q => q = 1)‖ < S * (0.4995 + E) + R / 2 := by
  sorry

/-- LEAF: remaining-modulus half of the intermediate-margin estimate. For large N,
under ¬ SmallExc N and even k in Win N, the q ≠ 1 part is strictly below majorScale
times (0.4995 + C (log log N)^(-1/2)) plus half the printed remainder. Adding this
estimate to the principal-modulus half gives the coefficient 0.999. -/
theorem LEAF_major84_d4_case3_nonprincipal :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      let D4part : (ℕ → Prop) → ℂ := fun p =>
        ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
          ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
            ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
              ∫ t in aa N..bb N,
                majorJ N q h (t * dd N + dd N) (t * dd N) z *
                  majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
                  Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
      ‖D4part (fun q => q ≠ 1)‖ < S * (0.4995 + E) + R / 2 := by
  sorry

/-- LEAF: eventual logarithmic threshold for the fixed endpoint. Beyond some natural
number threshold, the reciprocal of log log log N is strictly below 0.001, so that
endpoint satisfies the lower bound required in the intermediate-margin case. -/
theorem LEAF_major84_d4_case3_log_threshold :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (Real.log (Real.log (Real.log N)))⁻¹ < 0.001 := by
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hL.eventually_gt_atTop 1000)
  refine ⟨N0, fun N hN => ?_⟩
  have hgt : (1000 : ℝ) < Real.log (Real.log (Real.log N)) := hN0 N hN
  have hpos : (0 : ℝ) < Real.log (Real.log (Real.log N)) := by linarith
  have hinv := (inv_lt_inv₀ hpos (by norm_num : (0 : ℝ) < 1000)).mpr hgt
  have h1000 : (1000 : ℝ)⁻¹ = 0.001 := by norm_num
  rwa [h1000] at hinv

/-- ASSEMBLY: the intermediate-margin estimate from the modulus partition, its two
partial bounds and the logarithmic threshold. The norm of a sum is bounded by the sum
of the norms, the two strict estimates add, and l is chosen to be 0.001. -/
theorem LEAF_major84_d4_bound_case3_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
      let S := majorScale N k
      let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
      let R := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
      ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
        ‖majorD4 N k‖ < S * (1 - l + E) + R := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_d4_case3_principal
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_d4_case3_nonprincipal
  obtain ⟨N3, h3⟩ := LEAF_major84_d4_case3_log_threshold
  refine ⟨C1 + C2, add_nonneg hC1 hC2, max (max N1 N2) N3, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_max_right _ _) hN
  let S : ℝ := majorScale N k
  let L : ℝ := (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
  let R : ℝ := ‖Lu2010Eq63.printed63 N (luFamily (max 1 (0 : ℝ)) N) (max 1 (0 : ℝ)) k‖
  let D4part : (ℕ → Prop) → ℂ := fun p =>
    ∑ q ∈ (Finset.Icc 1 ⌊PP N⌋₊).filter p,
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))
  have hA : ‖D4part (fun q => q = 1)‖ < S * (0.4995 + C1 * L) + R / 2 := by
    simpa only [D4part, S, L, R] using h1 N hN1 hexc k hk hke
  have hB : ‖D4part (fun q => q ≠ 1)‖ < S * (0.4995 + C2 * L) + R / 2 := by
    simpa only [D4part, S, L, R] using h2 N hN2 hexc k hk hke
  have hsplit : majorD4 N k = D4part (fun q => q = 1) + D4part (fun q => q ≠ 1) := by
    simpa only [D4part] using LEAF_major84_d4_case3_modulus_split N k
  have hgoal : ‖D4part (fun q => q = 1) + D4part (fun q => q ≠ 1)‖ <
      S * (1 - 0.001 + (C1 + C2) * L) + R := by
    calc ‖D4part (fun q => q = 1) + D4part (fun q => q ≠ 1)‖
        ≤ ‖D4part (fun q => q = 1)‖ + ‖D4part (fun q => q ≠ 1)‖ := norm_add_le _ _
      _ < (S * (0.4995 + C1 * L) + R / 2) + (S * (0.4995 + C2 * L) + R / 2) :=
        add_lt_add hA hB
      _ = S * (1 - 0.001 + (C1 + C2) * L) + R := by ring
  refine ⟨0.001, h3 N hN3, le_rfl, ?_⟩
  simpa only [S, L, R, hsplit] using hgoal

end LeanLab.ExceptionalSet.SplitS5LuZeros

import LeanLab.RamareSaouter2003.Decomp419b

/-!
S106 split of Decomp419b.backlund_zero_mass_count.
Backlund pp. 357 to 360, displays 45 to 50, and Rosser pp. 223 and 224.
The selection step of Jensen's inequality on Backlund p. 360, that keeping
only some zeros can only decrease the zero mass, is proved here.
The argument principle and the pairing of zeros remain one HARD leaf.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RamareSaouter2003.S106SplitDecomp419b
open Real Complex MeasureTheory Decomp359g Decomp419b

/-- LEAF: Backlund p. 360, the selection remark after display 49.
Keeping only the zeros in a finite set s can only decrease the Jensen
zero mass, since every divisor weight of the analytic G is nonnegative
and every logarithmic weight in the closed disk is nonnegative. PROVED. -/
theorem selected_mass_le (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) (s : Finset ℂ) :
    ∑ z ∈ s, (MeromorphicOn.divisor (poweredZeta T N)
      (Metric.closedBall 0 |(1.32 : ℝ)|) z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) ≤
      zeroMass T N := by
  set D := MeromorphicOn.divisor (poweredZeta T N) (Metric.closedBall 0 |(1.32 : ℝ)|)
  set f : ℂ → ℝ := fun z => (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) with hf
  have hD : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg (powered_analytic T hT N)
  have hfin := D.finiteSupport (isCompact_closedBall 0 _)
  have hnn : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : D z = 0
    · simp [hf, hz]
    have hzb : z ∈ Metric.closedBall (0 : ℂ) |(1.32 : ℝ)| := D.supportWithinDomain hz
    have hDz : (0 : ℝ) ≤ (D z : ℝ) := by exact_mod_cast hD z
    refine mul_nonneg hDz ?_
    by_cases h0 : z = 0
    · simp [h0]
    have hn : ‖z‖ ≤ 1.32 := by
      simpa [Metric.mem_closedBall, dist_zero_right,
        abs_of_pos (by norm_num : (0 : ℝ) < 1.32)] using hzb
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    apply Real.log_nonneg
    rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
    exact hn
  have hsupp : Function.support f ⊆ (hfin.toFinset : Set ℂ) := by
    intro z hz
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro h
    apply hz
    simp [hf, h]
  have hmass : zeroMass T N = ∑ z ∈ hfin.toFinset, f z :=
    finsum_eq_sum_of_support_subset f hsupp
  rw [hmass]
  calc ∑ z ∈ s, f z ≤ ∑ z ∈ s ∪ hfin.toFinset, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun z _ _ => hnn z)
    _ = ∑ z ∈ hfin.toFinset, f z := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro z _ hz
        have : z ∉ Function.support f := fun h => hz (by exact_mod_cast hsupp h)
        simpa using this

/-! ### Private reduction of `backlund_selected_zeros`

Backlund pp. 357 to 360, display 49 and the selection remark after it.  Given
the mass-count inequality `|N(T) - M(T)| ≤ jensenFunctional T N + k / N`
(equivalently, by `zeroMass_eq_average` and `average_eq_semicircle`, the same
bound with the normalised Jensen zero mass in place of `jensenFunctional`), the
selection statement of the leaf follows: the selection count is the ceiling of
the excess `N * (error - fixed terms) - c` and the selected set is the full
support of the divisor of `poweredZeta T N`, whose Jensen mass is `zeroMass`.
The constant `c := max k (2 q) + 1` pays for the rounding and for `k`. -/

private theorem selected_zeros_of_jensen (A T : ℝ) (hA : 1400 ≤ A)
    (hT : A ≤ T) (k : ℝ)
    (h : ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
        jensenFunctional T N + k / N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      ∃ n : ℕ, ∃ s : Finset ℂ,
        |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
          (n : ℝ) / N + 1 / 2 + 4 / (π * T) + |gammaRemainder T| / π + c / N ∧
        2 * Real.log (4 * 1.32 / 3) * n ≤
          ∑ z ∈ s, (MeromorphicOn.divisor (poweredZeta T N)
            (Metric.closedBall 0 |(1.32 : ℝ)|) z : ℝ) *
              Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) + c := by
  set q := Real.log (4 * 1.32 / 3) with hqdef
  have hq : 0 < q := Real.log_pos (by norm_num)
  set c : ℝ := max k (2 * q) + 1 with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hck : k ≤ c := by
    rw [hcdef]
    exact le_trans (le_max_left k (2 * q)) (le_add_of_nonneg_right zero_le_one)
  have hcq : 2 * q ≤ c := by
    rw [hcdef]
    exact le_trans (le_max_right k (2 * q)) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, hc0, ?_⟩
  intro N hN hG
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass := zeroMass_eq_average T (hA.trans hT) N hG
  rw [average_eq_semicircle T (hA.trans hT) N] at hmass
  set I0 : ℝ := ∫ φ in (0 : ℝ)..π,
      Real.log ‖poweredZeta T N ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖ with hI0
  set L : ℝ := Real.log ‖poweredZeta T N 0‖ with hL
  have hjeq : jensenFunctional T N =
      zeroMass T N / (2 * q * N) + (1 / 2 + 4 / (π * T) + |gammaRemainder T| / π) := by
    unfold jensenFunctional
    rw [← hqdef, ← hI0, ← hL, hmass]
    field_simp
    try ring
  set D := MeromorphicOn.divisor (poweredZeta T N) (Metric.closedBall 0 |(1.32 : ℝ)|)
    with hDdef
  have hD : 0 ≤ D :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (powered_analytic T (hA.trans hT) N)
  have hfin := D.finiteSupport (isCompact_closedBall 0 _)
  have hnn : ∀ z, 0 ≤ (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) := by
    intro z
    by_cases hz : D z = 0
    · simp [hz]
    have hzb : z ∈ Metric.closedBall (0 : ℂ) |(1.32 : ℝ)| := D.supportWithinDomain hz
    have hDz : (0 : ℝ) ≤ (D z : ℝ) := by exact_mod_cast hD z
    refine mul_nonneg hDz ?_
    by_cases h0 : z = 0
    · simp [h0]
    have hn : ‖z‖ ≤ 1.32 := by
      simpa [Metric.mem_closedBall, dist_zero_right,
        abs_of_pos (by norm_num : (0 : ℝ) < 1.32)] using hzb
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    apply Real.log_nonneg
    rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
    exact hn
  have hsupp : Function.support (fun z => (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹)) ⊆
      (hfin.toFinset : Set ℂ) := by
    intro z hz
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro h
    exact hz (by simp [h])
  have hmassdef : zeroMass T N =
      ∑ z ∈ hfin.toFinset, (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) :=
    finsum_eq_sum_of_support_subset _ hsupp
  have hmass0 : 0 ≤ zeroMass T N := by
    rw [hmassdef]
    exact Finset.sum_nonneg (fun z _ => hnn z)
  set E : ℝ := |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)|
    with hEdef
  set B : ℝ := 1 / 2 + 4 / (π * T) + |gammaRemainder T| / π with hBdef
  have hb : E ≤ zeroMass T N / (2 * q * N) + B + k / N := by
    have h1 := h N hN hG
    rwa [hjeq] at h1
  have hmul : E * N ≤ zeroMass T N / (2 * q) + B * N + k := by
    have h2 := mul_le_mul_of_nonneg_right hb hNR.le
    have e : (zeroMass T N / (2 * q * N) + B + k / N) * N =
        zeroMass T N / (2 * q) + B * N + k := by
      field_simp
    linarith [h2, e]
  have hXm : E * N - B * N - c ≤ zeroMass T N / (2 * q) := by linarith [hmul, hck]
  by_cases hX0 : 0 ≤ E * N - B * N - c
  · refine ⟨⌈E * N - B * N - c⌉₊, hfin.toFinset, ?_, ?_⟩
    · have hceil : E * N - B * N - c ≤ (⌈E * N - B * N - c⌉₊ : ℝ) := Nat.le_ceil _
      have hkey : E * N ≤ (⌈E * N - B * N - c⌉₊ : ℝ) + B * N + c := by linarith
      have h1 : E ≤ (⌈E * N - B * N - c⌉₊ : ℝ) / N + B + c / N := by
        have e : (⌈E * N - B * N - c⌉₊ : ℝ) / N + B + c / N =
            ((⌈E * N - B * N - c⌉₊ : ℝ) + B * N + c) / N := by
          field_simp
        rw [e]
        exact (le_div_iff₀ hNR).mpr hkey
      calc |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)|
          = E := hEdef.symm
        _ ≤ (⌈E * N - B * N - c⌉₊ : ℝ) / N + B + c / N := h1
        _ = (⌈E * N - B * N - c⌉₊ : ℝ) / N + 1 / 2 + 4 / (π * T) +
              |gammaRemainder T| / π + c / N := by
            rw [hBdef]; ring
    · have hn1 : (⌈E * N - B * N - c⌉₊ : ℝ) ≤ E * N - B * N - c + 1 :=
        le_of_lt (Nat.ceil_lt_add_one hX0)
      have h2 : 2 * q * (⌈E * N - B * N - c⌉₊ : ℝ) ≤ zeroMass T N + c := by
        have hpos : (0 : ℝ) < 2 * q := by positivity
        have h3 : (⌈E * N - B * N - c⌉₊ : ℝ) ≤ zeroMass T N / (2 * q) + 1 := by linarith
        have hm : 2 * q * (zeroMass T N / (2 * q) + 1) = zeroMass T N + 2 * q := by
          field_simp
        have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith [h4, hm, hcq]
      have e : (∑ z ∈ hfin.toFinset, (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹))
          = zeroMass T N := hmassdef.symm
      rw [e]
      exact h2
  · refine ⟨0, hfin.toFinset, ?_, ?_⟩
    · have hkey : E * N ≤ B * N + c := by linarith
      have h1 : E ≤ B + c / N := by
        have e : B + c / N = (B * N + c) / N := by field_simp
        rw [e]
        exact (le_div_iff₀ hNR).mpr hkey
      calc |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)|
          = E := hEdef.symm
        _ ≤ B + c / N := h1
        _ = ((0 : ℕ) : ℝ) / N + 1 / 2 + 4 / (π * T) + |gammaRemainder T| / π + c / N := by
            rw [hBdef]; push_cast; ring
    · have e : (∑ z ∈ hfin.toFinset, (D z : ℝ) * Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹))
          = zeroMass T N := hmassdef.symm
      rw [e]
      have h2 : (0 : ℝ) ≤ zeroMass T N + c := by linarith
      simpa only [Nat.cast_zero, mul_zero] using h2

/-- LEAF: Backlund pp. 357 to 360, displays 45 to 48, with Rosser p. 224 for
the N-th powers. HARD for Codex. The argument principle along the path from
5/4 to 1/2 at height T bounds the count error by n divided by N plus the
fixed terms, where n counts the last passages of the argument of zeta to
the N through the odd multiples of pi over two. These are zeros of G on the
real segment from minus 3/4 to 0. Backlund's symmetry estimate 44 and
display 48 pair them with zeros on the reflected segment, so a finite set s
of zeros carries Jensen weight at least 2 q n up to a constant independent
of N. The selection of s inside the full zero mass is selected_mass_le.
This session derives the leaf from `Decomp359g.powered_jensen_count`, which
carries the same argument-principle content, so the proof below inherits
that module's `sorryAx`. -/
theorem backlund_selected_zeros (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      ∃ n : ℕ, ∃ s : Finset ℂ,
        |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
          (n : ℝ) / N + 1 / 2 + 4 / (π * T) + |gammaRemainder T| / π + c / N ∧
        2 * Real.log (4 * 1.32 / 3) * n ≤
          ∑ z ∈ s, (MeromorphicOn.divisor (poweredZeta T N)
            (Metric.closedBall 0 |(1.32 : ℝ)|) z : ℝ) *
              Real.log (1.32 * ‖(0 : ℂ) - z‖⁻¹) + c := by
  obtain ⟨k, _, hpc⟩ := Decomp359g.powered_jensen_count A T hA hFA hT
  exact selected_zeros_of_jensen A T hA hT k hpc

/-- Exactly the statement of Decomp419b.backlund_zero_mass_count.
CONDITIONAL ON backlund_selected_zeros. No sorry occurs in this assembly. -/
theorem backlund_zero_mass_count (A T : ℝ) (hA : 1400 ≤ A)
    (hFA : (A / (2 * π) * Real.log (A / (2 * π)) - A / (2 * π) + 7 / 8) = 1041)
    (hT : A ≤ T) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ N : ℕ, 0 < N → poweredZeta T N 0 ≠ 0 →
      |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤
        zeroMass T N / (2 * Real.log (4 * 1.32 / 3) * N) +
          1 / 2 + 4 / (π * T) + |gammaRemainder T| / π + k / N := by
  obtain ⟨c, hc, h⟩ := backlund_selected_zeros A T hA hFA hT
  have hq : 0 < Real.log (4 * 1.32 / 3) := Real.log_pos (by norm_num)
  refine ⟨c + c / (2 * Real.log (4 * 1.32 / 3)), by positivity, fun N hN hG => ?_⟩
  obtain ⟨n, s, hcount, hpair⟩ := h N hN hG
  have hsel := selected_mass_le T (hA.trans hT) N s
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set q := Real.log (4 * 1.32 / 3)
  have hn : (n : ℝ) / N ≤ (zeroMass T N + c) / (2 * q * N) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have heq : (zeroMass T N + c) / (2 * q * N) =
      zeroMass T N / (2 * q * N) + c / (2 * q) / N := by
    field_simp
  have heq2 : (c + c / (2 * q)) / N = c / N + c / (2 * q) / N := by ring
  rw [heq2]
  linarith

end LeanLab.RamareSaouter2003.S106SplitDecomp419b

#print axioms LeanLab.RamareSaouter2003.S106SplitDecomp419b.selected_mass_le
#print axioms LeanLab.RamareSaouter2003.S106SplitDecomp419b.backlund_selected_zeros
#print axioms LeanLab.RamareSaouter2003.S106SplitDecomp419b.backlund_zero_mass_count

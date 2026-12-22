import LeanLab.BhowmikGrimmelt2026.Prop81MergedS10
import LeanLab.BhowmikGrimmelt2026.Prop81MinorUniform897

namespace LeanLab.BhowmikGrimmelt2026

attribute [local instance] Classical.propDecidable

/-- The assembly of display 8.3, pages 30 and 31, when the major arc input
supplies one admissible cutoff for the whole even window. The threshold
exponent in the conclusion depends on the requested count exponent. -/
theorem prop81_of_window_cutoff897 (ϑ : ℝ)
    (hMajor : ∃ h c εMajor CMajor : ℝ, 0 < h ∧ 0 < c ∧ 0 < εMajor ∧
      ∀ X : ℝ, 2 ≤ X →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
        χ.IsPrimitive → IsRealChar χ → (r : ℝ) ≤ X ^ ϑ →
        0 < δ → δ < h / Real.log X →
        DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ) = 0 →
        ∃ P : ℝ, X ^ (2 / 5 : ℝ) ≤ P ∧ P ≤ X ^ (4 / 9 : ℝ) ∧
          ∀ N ∈ Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊, Even N →
            ‖rMajorS10 ⌊X⌋₊ P N - singular N * N -
                genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                  (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖ ≤
              CMajor * (singular N * X * (δ * Real.log X) ^ c +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 + X ^ (1 - εMajor))) :
    ∃ h c C : ℝ, 0 < h ∧ 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ∃ ε₀ Cε : ℝ, 0 < ε₀ ∧
        ∀ X : ℝ, 2 ≤ X →
        ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
          χ.IsPrimitive → IsRealChar χ → (r : ℝ) ≤ X ^ ϑ →
          0 < δ → δ < h / Real.log X →
          DirichletCharacter.LFunction χ ((1 - δ : ℝ) : ℂ) = 0 →
          (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter (fun N => Even N ∧
            C * (singular N * X * (δ * Real.log X) ^ c +
                singular N * N * r / (Nat.totient r : ℝ) ^ 2 + X ^ (1 - ε₀)) <
              ‖(r2 N : ℂ) - singular N * N -
                genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
                  (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)‖)).card : ℝ) ≤
            Cε * X ^ (3 / 5 + ε) := by
  obtain ⟨h, c, εMajor, CMajor, hh, hc, hεMajor, hM⟩ := hMajor
  refine ⟨h, c, |CMajor| + 1, hh, hc, ?_⟩
  intro ε hε
  obtain ⟨Cε, hCount⟩ := minor_count_uniform897 ε hε
  refine ⟨min εMajor (ε / 4), Cε, lt_min hεMajor (by positivity), ?_⟩
  intro X hX r _inst χ δ hprim hreal hr hδ hδh hL
  obtain ⟨P, hPlo, hPhi, hAtP⟩ := hM X hX r χ δ hprim hreal hr hδ hδh hL
  have hXone : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlo : 1 ≤ ⌈X / 2⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    rw [Nat.ceil_eq_zero] at hzero
    linarith
  have hpowMajor : X ^ (1 - εMajor) ≤ X ^ (1 - min εMajor (ε / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_left εMajor (ε / 4)])
  have hpowMinor : X ^ (1 - ε / 4) ≤ X ^ (1 - min εMajor (ε / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by linarith [min_le_right εMajor (ε / 4)])
  refine le_trans ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card ?_))
    (hCount X hX P hPlo hPhi)
  intro N hN
  rw [Finset.mem_filter] at hN ⊢
  obtain ⟨hNW, heven, hbad⟩ := hN
  obtain ⟨hNlo, hNhi⟩ := Finset.mem_Icc.mp hNW
  have hNpos : 0 < N := hlo.trans hNlo
  refine ⟨Finset.mem_Icc.mpr ⟨hNpos, hNhi⟩, heven, ?_⟩
  by_contra! hminor
  have hsing : 1 ≤ singular N := singular_ge_one461 N heven hNpos
  have hδlog : 0 ≤ δ * Real.log X :=
    mul_nonneg hδ.le (Real.log_nonneg hXone)
  let E := singular N * X * (δ * Real.log X) ^ c +
    singular N * N * r / (Nat.totient r : ℝ) ^ 2
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  let S : ℂ := singular N * N
  let Z : ℂ := genSing χ χ N * betaC ((1 - δ : ℝ) : ℂ) ((1 - δ : ℝ) : ℂ) *
    (N : ℂ) ^ (2 * ((1 - δ : ℝ) : ℂ) - 1)
  have hmajor : ‖rMajorS10 ⌊X⌋₊ P N - S - Z‖ ≤ CMajor * (E + X ^ (1 - εMajor)) :=
    hAtP N hNW heven
  apply (not_lt_of_ge ?_) hbad
  change ‖(r2 N : ℂ) - S - Z‖ ≤ (|CMajor| + 1) * (E + X ^ (1 - min εMajor (ε / 4)))
  rw [r2_major_minor_S10 hNhi P]
  calc
    _ = ‖(rMajorS10 ⌊X⌋₊ P N - S - Z) + rMinor ⌊X⌋₊ P N‖ := by congr 1; ring
    _ ≤ ‖rMajorS10 ⌊X⌋₊ P N - S - Z‖ + ‖rMinor ⌊X⌋₊ P N‖ := norm_add_le _ _
    _ ≤ CMajor * (E + X ^ (1 - εMajor)) + X ^ (1 - ε / 4) := add_le_add hmajor hminor
    _ ≤ |CMajor| * (E + X ^ (1 - min εMajor (ε / 4))) + X ^ (1 - min εMajor (ε / 4)) := by
      apply add_le_add _ hpowMinor
      calc
        _ ≤ |CMajor| * (E + X ^ (1 - εMajor)) := by
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := by gcongr
    _ ≤ (|CMajor| + 1) * (E + X ^ (1 - min εMajor (ε / 4))) := by linarith

end LeanLab.BhowmikGrimmelt2026

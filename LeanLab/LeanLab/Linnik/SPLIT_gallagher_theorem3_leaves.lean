/-
Leaves moved out of `LeanLab.Linnik.Decomp466a.split_exceptional_conductor_lt_scale`.

The branch `free-nv-9/task11892` added a partial proof of the existing leaf
`split_exceptional_conductor_lt_scale` to `SPLIT_gallagher_theorem3.lean`, which
introduced new `sorry` placeholders in that existing file. This new file carries
the proved helper reductions and the isolated LEAF step. The existing declaration
keeps its main statement and is proved from the leaf below.

AI-written Lean code. Checked only by the Lean kernel. Goldbach is open.
-/
import LeanLab.Linnik.Decomp466a

namespace LeanLab.Linnik.Decomp466a

open Finset MeasureTheory
open LeanLab.Linnik.Decomp1532b (majorArcs Jn singSeries excSet)
open LeanLab.Linnik.U7204 (Sg)

/-- Helper. The only conductor bound that membership in `excSet` gives: the conductor
is at most the height, never the scale below it. -/
theorem excSet_conductor_le_height_t11892 {b T : ℝ} {x : Σ q : ℕ, DirichletCharacter ℂ (q + 1)}
    (hx : x ∈ excSet b T) : (x.1 : ℝ) + 1 ≤ T := hx.1

/-- Helper, scope reduction of the leaf. Forward direction. If no primitive character
of conductor at least two has a real zero with `1 - exceptionalStrip / log (conductor) ≤ β`,
then the leaf holds. This is the exact missing input: the lab proves uniqueness with
`Decomp1532b.page_subsingleton`, reality with `Decomp1532b.page_real` and logarithmic
growth with `Decomp1532b.exceptional_conductor_log_growth`, and none of these bounds
the conductor above. -/
theorem split_conductor_scale_of_no_deep_zero_t11892 :
    (∀ x : Σ q : ℕ, DirichletCharacter ℂ (q + 1), x.2.IsPrimitive → 2 ≤ x.1 + 1 →
      ∀ β : ℝ, x.2.LFunction (β : ℂ) = 0 →
        β < 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1)) →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ := by
  intro hzero θ hθ hθ₁ N x hx
  obtain ⟨ρ, hρ0, hρre, hρim⟩ := hx.2.2
  have hmem : (x.1 : ℝ) + 1 ≤ (((N : ℝ) ^ θ) ^ 5 : ℝ) := hx.1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exfalso
    rw [hN] at hmem
    simp [Real.zero_rpow hθ.ne'] at hmem
    have hpos : (0 : ℝ) < (x.1 : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast Nat.zero_le x.1
      linarith
    linarith
  have hbase : (1 : ℝ) ≤ (N : ℝ) := by
    have hN1 : 1 ≤ N := hN
    exact_mod_cast hN1
  have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := by
    have h := Real.rpow_le_rpow (by norm_num) hbase hθ.le
    rwa [Real.one_rpow] at h
  rcases Nat.eq_zero_or_pos x.1 with hx0 | hx1
  · simpa [hx0] using hpow1
  · exfalso
    have hq2 : 2 ≤ x.1 + 1 := by omega
    have hu : (2 : ℝ) ≤ (x.1 : ℝ) + 1 := by
      have h : ((2 : ℕ) : ℝ) ≤ ((x.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hq2
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hT2 : (2 : ℝ) ≤ (((N : ℝ) ^ θ) ^ 5 : ℝ) := by linarith
    have hposq : (0 : ℝ) < (x.1 : ℝ) + 1 := by
      have h1 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast hx1
      linarith
    have hlogT : 0 < Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) := Real.log_pos (by linarith)
    have hlogq : Real.log ((x.1 : ℝ) + 1) ≤ Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) :=
      Real.log_le_log hposq (by simpa using hmem)
    let br : ℝ := Classical.choose LeanLab.Linnik.Decomp1532b.page_real
    have hbr0 : 0 < br :=
      (Classical.choose_spec LeanLab.Linnik.Decomp1532b.page_real).1
    have hpage := (Classical.choose_spec LeanLab.Linnik.Decomp1532b.page_real).2
    have hmin : exceptionalStrip ≤ br := by
      dsimp only [br]
      unfold exceptionalStrip
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hxbr : x ∈ excSet br (((N : ℝ) ^ θ) ^ 5 : ℝ) :=
      LeanLab.Linnik.Decomp1532b.excSet_mono hmin hT2 hx
    have hreal := hpage (((N : ℝ) ^ θ) ^ 5) hT2 x hxbr
    have hbT : exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤
        br / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) :=
      div_le_div_of_nonneg_right hmin hlogT.le
    have hre' : 1 - br / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤ ρ.re := by linarith
    have him : ρ.im = 0 := hreal.2 ρ hρ0 hre' hρim
    have hβeq : (ρ.re : ℂ) = ρ := by
      apply Complex.ext <;> simp [him]
    have hz : x.2.LFunction (ρ.re : ℂ) = 0 := by rw [hβeq]; exact hρ0
    have hdeep := hzero x hx.2.1 hq2 ρ.re hz
    have hlogqpos : 0 < Real.log ((x.1 : ℝ) + 1) := Real.log_pos (by linarith)
    have hbq : exceptionalStrip / Real.log (((N : ℝ) ^ θ) ^ 5 : ℝ) ≤
        exceptionalStrip / Real.log ((x.1 : ℝ) + 1) :=
      div_le_div_of_nonneg_left exceptionalStrip_pos.le hlogqpos hlogq
    linarith

/-- Helper, scope reduction of the leaf. Converse direction. The leaf implies that no
primitive character of conductor at least two has a real zero with
`1 - exceptionalStrip / log (conductor) ≤ β`. Together with the previous reduction the
leaf is equivalent to the absence of such deep zeros, which is the Siegel zero question
at the fixed strip width `exceptionalStrip` and is open. -/
theorem split_no_deep_zero_of_conductor_scale_t11892 :
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ) →
    ∀ x : Σ q : ℕ, DirichletCharacter ℂ (q + 1), x.2.IsPrimitive → 2 ≤ x.1 + 1 →
      ∀ β : ℝ, x.2.LFunction (β : ℂ) = 0 →
        β < 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1) := by
  intro h x hprim hq2 β hβ
  by_contra hbad
  have hstriple : 1 - exceptionalStrip / Real.log ((x.1 : ℝ) + 1) ≤ β := not_lt.mp hbad
  have hu : (2 : ℝ) ≤ (x.1 : ℝ) + 1 := by
    have h : ((2 : ℕ) : ℝ) ≤ ((x.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hq2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hpos : (0 : ℝ) < (x.1 : ℝ) + 1 := by linarith
  have hTval : (((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ 5 = (x.1 : ℝ) + 1 := by
    rw [← Real.rpow_mul_natCast (by linarith) ((1 : ℝ) / 5) 5]
    rw [show ((1 : ℝ) / 5) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hmem : x ∈ excSet exceptionalStrip ((((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ 5 : ℝ) := by
    refine ⟨?_, hprim, ⟨(β : ℂ), hβ, ?_, ?_⟩⟩
    · rw [hTval]
    · rw [hTval]; exact hstriple
    · have hβim : (β : ℂ).im = 0 := by simp
      rw [hTval, hβim]
      simpa using hpos.le
  have hle_raw := h ((1 : ℝ) / 5) (by norm_num) (by norm_num) (x.1 + 1) x
    (by simpa [Nat.cast_add, Nat.cast_one] using hmem)
  have hle : (x.1 : ℝ) + 1 ≤ ((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5) := by
    simpa [Nat.cast_add, Nat.cast_one] using hle_raw
  have hu5 : ((x.1 : ℝ) + 1) ^ (((5 : ℕ) : ℝ)) ≤
      (((x.1 : ℝ) + 1) ^ ((1 : ℝ) / 5)) ^ (((5 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by linarith) hle (by norm_num)
  simp only [Real.rpow_natCast] at hu5
  rw [hTval] at hu5
  have h5mul : ((x.1 : ℝ) + 1) ^ 5 = ((x.1 : ℝ) + 1) * ((x.1 : ℝ) + 1) ^ 4 := by ring
  rw [h5mul] at hu5
  have h4le : ((x.1 : ℝ) + 1) ^ 4 ≤ 1 := by
    have hm : ((x.1 : ℝ) + 1) * ((x.1 : ℝ) + 1) ^ 4 ≤ ((x.1 : ℝ) + 1) * 1 := by
      simpa using hu5
    exact le_of_mul_le_mul_left hm hpos
  have hu16 : (16 : ℝ) ≤ ((x.1 : ℝ) + 1) ^ 4 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ ((x.1 : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hu 4
  linarith

/-- LEAF: The exceptional conductor is smaller than the scale. A member of the
exceptional set at height `(N ^ θ) ^ 5`, with `θ` in `(0, 1]`, has conductor one more
than its first coordinate, and that conductor is already at most `N ^ θ`. This is the
estimate that lets the selected radius enter the error bound. -/
theorem split_exceptional_conductor_lt_scale_t11892 :
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ N : ℕ,
      ∀ x ∈ excSet exceptionalStrip (((N : ℝ) ^ θ) ^ 5), (x.1 : ℝ) + 1 ≤ (N : ℝ) ^ θ := by
  sorry

end LeanLab.Linnik.Decomp466a

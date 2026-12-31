/-
Matomäki and Shao, arXiv:1512.03213v2, Lemma B.4, pages 37 to 38.
The reduction is used in Teräväinen, arXiv:1611.08585v2, display 8.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIISquareExpansion
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset LeanLab.PNTPort.Vinogradov

namespace LeanLab.Teravainen2016.P06

/-- Replace a compatible nonzero difference by the product of its quotient
and the two secondary moduli. The least common multiple cancels from the phase. -/
theorem typeII_pair_kernel_to_quadratic {D r s : ℕ} (hD : 0 < D) (hr : 0 < r) (hs : 0 < s)
    {n₁ n₂ : ℤ} (hneq : n₁ ≠ n₂)
    (hmod : n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)])
    {M X : ℝ} (hM : (D : ℝ) * r * s ≤ M) (hspan : |(n₁ : ℝ) - n₂| * M ≤ X)
    (α : ℝ) :
    let L := (D : ℝ) * (r.lcm s : ℝ)
    ∃ k : ℤ, n₁ - n₂ = ((D : ℤ) * (r.gcd s : ℤ)) * k ∧
      let j := k * (r : ℤ) * s
      j ≠ 0 ∧ |(j : ℝ)| ≤ X * r * s / ((D : ℝ) * M) ∧
      G (1 + M / L) (L * (((n₁ : ℝ) - n₂) * α)) ≤
        G (2 * X / ((D : ℝ) ^ 2 * |(j : ℝ)|)) (((D : ℝ) ^ 2 * α) * (j : ℝ)) := by
  intro L
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hMp := (show 0 < (D : ℝ) * r * s by positivity).trans_le hM
  have hX : 0 ≤ X := (mul_nonneg (abs_nonneg _) hMp.le).trans hspan
  have hlcmp : (0 : ℝ) < (r.lcm s : ℝ) := by exact_mod_cast Nat.lcm_pos hr hs
  have hLp : 0 < L := by dsimp [L]; positivity
  have hlcmle : (r.lcm s : ℝ) ≤ (r : ℝ) * s := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hr hs) (Nat.lcm_dvd_mul r s)
  have hLM : L ≤ M := (mul_le_mul_of_nonneg_left hlcmle hDp.le).trans (by simpa [mul_assoc] using hM)
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  let j := k * (r : ℤ) * s
  have hk₀ : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hneq (sub_eq_zero.mp hk)
  have hj₀ : j ≠ 0 := mul_ne_zero (mul_ne_zero hk₀ (by exact_mod_cast hr.ne')) (by exact_mod_cast hs.ne')
  have hjp : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj₀)
  have hδ : (n₁ : ℝ) - n₂ = (D : ℝ) * (r.gcd s : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hgcdlcm : (r.gcd s : ℝ) * (r.lcm s : ℝ) = (r : ℝ) * s := by
    exact_mod_cast Nat.gcd_mul_lcm r s
  have hproduct : L * ((n₁ : ℝ) - n₂) = (D : ℝ) ^ 2 * (j : ℝ) := by
    rw [hδ]
    dsimp [L, j]
    push_cast
    calc
      _ = (D : ℝ) ^ 2 * (k : ℝ) * ((r.gcd s : ℝ) * (r.lcm s : ℝ)) := by ring
      _ = _ := by rw [hgcdlcm]; ring
  have hproductAbs : L * |(n₁ : ℝ) - n₂| = (D : ℝ) ^ 2 * |(j : ℝ)| := by
    have he := congrArg abs hproduct
    simpa only [abs_mul, abs_of_pos hLp, abs_of_nonneg (sq_nonneg (D : ℝ))] using he
  have hlength : (1 + M / L) ≤ 2 * X / ((D : ℝ) ^ 2 * |(j : ℝ)|) := by
    calc
      _ ≤ 2 * (M / L) := by
        linarith only [(le_div_iff₀ hLp).mpr (by simpa using hLM : 1 * L ≤ M)]
      _ ≤ _ := by
        apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hDp) hjp)).mpr
        rw [← hproductAbs]
        calc
          _ = 2 * (|(n₁ : ℝ) - n₂| * M) := by field_simp
          _ ≤ _ := by gcongr
  have hindex : |(j : ℝ)| ≤ X * r * s / ((D : ℝ) * M) := by
    apply (le_div_iff₀ (mul_pos hDp hMp)).mpr
    refine le_of_mul_le_mul_left ?_ hDp
    calc
      _ = ((D : ℝ) ^ 2 * |(j : ℝ)|) * M := by ring
      _ = L * (|(n₁ : ℝ) - n₂| * M) := by rw [← hproductAbs]; ring
      _ ≤ L * X := mul_le_mul_of_nonneg_left hspan hLp.le
      _ ≤ ((D : ℝ) * ((r : ℝ) * s)) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlcmle hDp.le) hX
      _ = _ := by ring
  refine ⟨k, hk, hj₀, hindex, ?_⟩
  have hphase : L * (((n₁ : ℝ) - n₂) * α) = ((D : ℝ) ^ 2 * α) * (j : ℝ) := by
    rw [← mul_assoc, hproduct]
    ring
  rw [hphase]
  exact G_mono hlength _

/-- The diagonal secondary moduli contribute at most the cube of a
harmonic sum. The gcd and both reduced factors determine the pair. -/
theorem typeII_diagonal_lcm_sum_le (R : ℕ) :
    (∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 R, 1 / (r.lcm s : ℝ)) ≤ (1 + Real.log R) ^ 3 := by
  let S := Icc 1 R
  let F (p : ℕ × ℕ) := 1 / (p.1.lcm p.2 : ℝ)
  let G' (v : ℕ × ℕ × ℕ) := 1 / (v.1 : ℝ) * (1 / (v.2.1 : ℝ)) * (1 / (v.2.2 : ℝ))
  let f (p : ℕ × ℕ) := (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  have hf₁ (p : ℕ × ℕ) : (f p).2.1 * (f p).1 = p.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hf₂ (p : ℕ × ℕ) : (f p).2.2 * (f p).1 = p.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hinj : Set.InjOn f ↑(S ×ˢ S) := by
    intro p _ r _ he
    refine Prod.ext ?_ ?_
    · rw [← hf₁ p, ← hf₁ r, he]
    · rw [← hf₂ p, ← hf₂ r, he]
  have hmaps : (S ×ˢ S).image f ⊆ S ×ˢ (S ×ˢ S) := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hp₁pos, hp₁R⟩ := mem_Icc.mp hp₁
    obtain ⟨hp₂pos, hp₂R⟩ := mem_Icc.mp hp₂
    have hl := Nat.gcd_dvd_left p.1 p.2
    have hr := Nat.gcd_dvd_right p.1 p.2
    have hg := Nat.gcd_pos_of_pos_left p.2 hp₁pos
    have hgl := Nat.le_of_dvd hp₁pos hl
    have hgr := Nat.le_of_dvd hp₂pos hr
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hg, hgl.trans hp₁R⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hgl hg, (Nat.div_le_self ..).trans hp₁R⟩,
        mem_Icc.mpr ⟨Nat.div_pos hgr hg, (Nat.div_le_self ..).trans hp₂R⟩⟩⟩
  have hweight (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : F p ≤ G' (f p) := by
    have hp₁ := (mem_Icc.mp (mem_product.mp hp).1).1
    have hp₂ := (mem_Icc.mp (mem_product.mp hp).2).1
    have hg : (0 : ℝ) < (f p).1 := by exact_mod_cast Nat.gcd_pos_of_pos_left p.2 hp₁
    have he : (p.1.lcm p.2 : ℝ) = (f p).1 * (f p).2.1 * (f p).2.2 := by
      refine mul_right_cancel₀ hg.ne' ?_
      calc
        _ = (p.1 : ℝ) * p.2 := by exact_mod_cast Nat.lcm_mul_gcd p.1 p.2
        _ = ((f p).2.1 * (f p).1 : ℕ) * (((f p).2.2 * (f p).1 : ℕ) : ℝ) := by rw [hf₁, hf₂]
        _ = _ := by push_cast; ring
    simp only [F, G', he, one_div, mul_inv_rev]
    apply le_of_eq
    ring
  have hgroup := sum_le_sum_of_injOn (f := F) (g := G') f hinj hmaps hweight
    (fun v _ _ => by dsimp [G']; positivity)
  have hh : ∑ i ∈ S, (1 / (i : ℝ)) = (harmonic R : ℝ) := by
    simp only [S, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  calc
    _ = ∑ p ∈ S ×ˢ S, F p := by simp only [S, F, sum_product]
    _ ≤ ∑ v ∈ S ×ˢ (S ×ˢ S), G' v := hgroup
    _ = (harmonic R : ℝ) ^ 3 := by
      simp only [G', sum_product]
      calc
        _ = ∑ x ∈ S, ∑ y ∈ S, (1 / (x : ℝ)) * (1 / (y : ℝ)) * (harmonic R : ℝ) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [← mul_sum, hh]
        _ = (∑ x ∈ S, 1 / (x : ℝ)) * (∑ y ∈ S, 1 / (y : ℝ)) * (harmonic R : ℝ) := by
          rw [sum_mul_sum]
          simp only [sum_mul]
        _ = _ := by rw [hh]; ring
    _ ≤ _ := pow_le_pow_left₀ (by rw [← hh]; positivity) (harmonic_le_one_add_log R) _

end LeanLab.Teravainen2016.P06

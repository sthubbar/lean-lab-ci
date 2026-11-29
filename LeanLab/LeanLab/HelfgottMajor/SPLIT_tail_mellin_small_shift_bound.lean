import LeanLab.HelfgottMajor.SPLIT_tail_mellin_mass_summable
import LeanLab.HelfgottMajor.SPLIT_exp_tail_abs_shell_count
import LeanLab.HelfgottMajor.SPLIT_exp_tail_integral_lower
import LeanLab.HelfgottMajor.SPLIT_mellin_norm_le_exp_of_small_shift

/-!
The small shift quantitative case of the high zero Mellin tail estimate.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c
open Real MeasureTheory Prep1121TailRepair SplitGaussian123

private theorem shifted_shell_polynomial_le (k : ℕ) :
    ((k : ℝ) + 101) ^ 3 * exp (-0.32 * ((k : ℝ) + 100)) ≤
      101 ^ 3 * exp (-32) * exp (-0.1 * (k : ℝ)) := by
  have hbase := add_one_le_exp ((k : ℝ) / 101)
  have hpow := pow_le_pow_left₀
    (show 0 ≤ (k : ℝ) / 101 + 1 by positivity) hbase 3
  rw [← exp_nat_mul] at hpow
  norm_num only [Nat.cast_ofNat] at hpow
  have hscale : (3 : ℝ) * ((k : ℝ) / 101) ≤ 0.03 * (k : ℝ) := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  have hc := hpow.trans (exp_le_exp.mpr hscale)
  have hpoly : ((k : ℝ) + 101) ^ 3 ≤ 101 ^ 3 * exp (0.03 * (k : ℝ)) := by
    calc
      _ = 101 ^ 3 * (((k : ℝ) / 101 + 1) ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)
  calc
    _ ≤ (101 ^ 3 * exp (0.03 * (k : ℝ))) *
        exp (-0.32 * ((k : ℝ) + 100)) := mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)
    _ = (101 : ℝ) ^ 3 *
        exp (0.03 * (k : ℝ) + -0.32 * ((k : ℝ) + 100)) := by rw [exp_add, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      linarith only [Nat.cast_nonneg (α := ℝ) k]

/-- When the paper cutoff is at least 25 times the square of pi times the shift,
the high zero Mellin mass fits in the exponential integral alone. Use the small shift regime of P0014 page 9
displays 3.2 and 3.3, and the density of page 41 display 4.35. -/
theorem tail_mellin_small_shift_bound
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hδ : 25 * (π * δ) ^ 2 ≤ T) (hcut : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * TailIntegral123.expTailIntegral q T := by
  classical
  have hT : 100 ≤ T := (le_max_right _ _).trans hcut
  have hT0 : 0 ≤ T := by linarith
  refine ⟨tail_mellin_mass_summable q χ δ T hcut, ?_⟩
  let L := 1 + log (q : ℝ)
  let R := exp (-0.1 : ℝ)
  let C := 32000 * (101 : ℝ) ^ 3 * exp (-32) * exp (-0.1598 * T) * L
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg hq
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR0 : 0 ≤ R := exp_nonneg _
  have hRlt : R < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hRle : R ≤ (10 / 11 : ℝ) := by
    dsimp [R]
    rw [exp_neg]
    simpa only [one_div, show (10 / 11 : ℝ) = 1 / 1.1 by norm_num] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1.1)
        (by linarith [add_one_le_exp (0.1 : ℝ)])
  have hE32 : exp (-32) ≤ ((2.7 : ℝ) ^ 32)⁻¹ := by
    rw [exp_neg]
    apply inv_anti₀ (by positivity)
    rw [show (32 : ℝ) = (32 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 32
  have hgeom : (∑' k : ℕ, C * R ^ k) ≤ 0.02 * exp (-0.1598 * T) * L := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hRlt]
    have hi : (1 - R)⁻¹ ≤ (11 : ℝ) := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 11)
        (show (1 : ℝ) / 11 ≤ 1 - R by linarith)
      simpa only [one_div, inv_inv] using h
    calc
      _ ≤ C * 11 := mul_le_mul_of_nonneg_left hi hC
      _ ≤ 32000 * (101 : ℝ) ^ 3 * ((2.7 : ℝ) ^ 32)⁻¹ *
          exp (-0.1598 * T) * L * 11 := by
        dsimp [C]
        gcongr
      _ = (32000 * (101 : ℝ) ^ 3 * ((2.7 : ℝ) ^ 32)⁻¹ * 11) *
          (exp (-0.1598 * T) * L) := by ring
      _ ≤ 0.02 * (exp (-0.1598 * T) * L) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  let shell (ρ : TailIdx χ T) := ⌊|ρ.val.im|⌋₊ - 100
  have hfloor (ρ : TailIdx χ T) : 100 ≤ ⌊|ρ.val.im|⌋₊ :=
    Nat.le_floor (hT.trans ρ.property.2.2.2.le)
  have hindex (ρ : TailIdx χ T) (k : ℕ) (hk : shell ρ = k) :
      ⌊|ρ.val.im|⌋₊ = k + 100 := by
    rw [← hk]
    exact (Nat.sub_add_cancel (hfloor ρ)).symm
  have hnorm (ρ : TailIdx χ T) (k : ℕ) (hk : shell ρ = k) :
      ‖gaussianMellin δ ρ.val‖ ≤
        10 * ((k : ℝ) + 101) * exp (-0.1598 * T) *
          exp (-0.32 * ((k : ℝ) + 100)) := by
    let t := |ρ.val.im|
    have htt : T < t := ρ.property.2.2.2
    have hlow := Nat.floor_le (show 0 ≤ t from abs_nonneg _)
    have hhigh := Nat.lt_floor_add_one t
    have hcurrent : ⌊t⌋₊ = k + 100 := hindex ρ k hk
    rw [hcurrent] at hlow hhigh
    push_cast at hlow hhigh
    have he : exp (-0.4798 * t) ≤
        exp (-0.1598 * T) * exp (-0.32 * ((k : ℝ) + 100)) := by
      rw [← exp_add, exp_le_exp]
      linarith
    have h := mellin_norm_le_exp_of_small_shift δ ρ.val ρ.property.2.1.le
      ρ.property.2.2.1.le (by rw [max_comm]; exact hcut.trans htt.le) (hδ.trans htt.le)
    calc
      _ ≤ 10 * t * exp (-0.4798 * t) := h
      _ ≤ 10 * ((k : ℝ) + 101) *
        (exp (-0.1598 * T) * exp (-0.32 * ((k : ℝ) + 100))) := by
        gcongr
        linarith
      _ = _ := by ring
  have hfinite (S : Finset (TailIdx χ T)) :
      (∑ ρ ∈ S, mellinMassTerm χ δ ρ.val) ≤ 0.02 * exp (-0.1598 * T) * L := by
    have hshell (k : ℕ) :
        (∑ ρ ∈ S.filter (fun ρ => shell ρ = k), mellinMassTerm χ δ ρ.val) ≤ C * R ^ k := by
      let F := S.filter (fun ρ => shell ρ = k)
      let N := (k : ℝ) + 101
      have hc0 := exp_tail_abs_shell_count q χ T hT0 (k + 100) (F.image Subtype.val) (by
        intro z hz
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨ρ.property.1, ρ.property.2.1, ρ.property.2.2.1, ρ.property.2.2.2,
          hindex ρ k (Finset.mem_filter.mp hρ).2⟩)
      rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)] at hc0
      push_cast at hc0
      have hc0' : (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
          3200 * (N * (log ((q : ℝ) * N) + 1)) := by simpa [N, add_assoc, show (100 : ℝ) + 1 = 101 by norm_num] using hc0
      have hN1 : 1 ≤ N := by
        dsimp [N]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hN0 : 0 < N := by linarith
      have hlogn : log ((q : ℝ) * N) + 1 ≤ L * N := by
        rw [log_mul (by positivity : (q : ℝ) ≠ 0) hN0.ne']
        have h := log_le_sub_one_of_pos hN0
        dsimp [L]
        nlinarith only [h, mul_nonneg hlogq (sub_nonneg.mpr hN1)]
      have hc : (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ.val : ℝ)) ≤ 3200 * (L * N ^ 2) := by
        refine hc0'.trans ?_
        have h := mul_le_mul_of_nonneg_left hlogn hN0.le
        nlinarith only [h]
      let P := 10 * N * exp (-0.1598 * T) * exp (-0.32 * ((k : ℝ) + 100))
      have hP : 0 ≤ P := by dsimp [P]; positivity
      calc
        _ ≤ P * ∑ ρ ∈ F, (ZeroCount1623.mult χ ρ.val : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h := hnorm ρ k (Finset.mem_filter.mp hρ).2
          change (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ≤ _
          rw [mul_comm P]
          exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ ≤ P * (3200 * (L * N ^ 2)) := mul_le_mul_of_nonneg_left hc hP
        _ = (32000 * exp (-0.1598 * T) * L) *
            (N ^ 3 * exp (-0.32 * ((k : ℝ) + 100))) := by dsimp [P]; ring
        _ ≤ C * R ^ k := by
          have h := mul_le_mul_of_nonneg_left (shifted_shell_polynomial_le k)
            (show 0 ≤ 32000 * exp (-0.1598 * T) * L by positivity)
          refine h.trans_eq ?_
          dsimp [C, R]
          rw [← exp_nat_mul]
          rw [show (k : ℝ) * -0.1 = -0.1 * k by ring]
          ring
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image shell) (g := shell)
      (f := fun ρ => mellinMassTerm χ δ ρ.val) (fun ρ hρ => Finset.mem_image_of_mem shell hρ)]
    refine (Finset.sum_le_sum fun k _ => hshell k).trans ?_
    exact ((summable_geometric_of_lt_one hR0 hRlt).mul_left C).sum_le_tsum _
      (fun _ _ => mul_nonneg hC (pow_nonneg hR0 _)) |>.trans hgeom
  have hx := Real.tsum_le_of_sum_le (fun ρ : TailIdx χ T => by
    unfold mellinMassTerm
    positivity) hfinite
  have harg : (3 : ℝ) ≤ T / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_lt_four]
  have hL' : L ≤ log ((q : ℝ) * T / (2 * π)) := by
    rw [mul_div_assoc, log_mul (by positivity : (q : ℝ) ≠ 0)
      (ne_of_gt (by linarith : 0 < T / (2 * π)))]
    have h := log_le_log (exp_pos 1) (exp_one_lt_three.le.trans harg)
    rw [log_exp] at h
    dsimp [L]
    linarith
  have hie := exp_tail_integral_lower q T hT
  have hscaled := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 0.1 * exp (-0.1598 * T) by positivity)
  have hi0 : 0 ≤ TailIntegral123.expTailIntegral q T :=
    (show 0 ≤ 0.1 * exp (-0.1598 * T) * L by positivity).trans (hscaled.trans hie)
  linarith only [hx, hie, hscaled, hi0]

end LeanLab.HelfgottMajor.Decomp269c

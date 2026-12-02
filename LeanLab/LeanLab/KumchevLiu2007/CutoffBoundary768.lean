/-
The endpoint prime in the rough weight of P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SmallThreshold768

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter Finset Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 pages 4 and 8, displays 10, 34 and 35. The two choices for
the prime at the rough cutoff change the representation count by at
most square root Y divided by that cutoff. -/
theorem rough_cutoff_endpoint_cost (X Y P : ℝ) (n : ℕ) (hY : 0 < Y)
    (hz : 0 < Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)) :
    let z := Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)
    let strict := ((windowPairs X Y n).filter (fun v => v.1.Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ v.2 → z < (p : ℝ))).card
    (strict : ℝ) ≤ roughCount X Y P n ∧
      (roughCount X Y P n : ℝ) ≤ strict + Real.sqrt Y / z := by
  let T := Real.sqrt Y
  let z := Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)
  let S := (windowPairs X Y n).filter (fun v => v.1.Prime ∧
    ∀ p : ℕ, p.Prime → p ∣ v.2 → z ≤ (p : ℝ))
  let D := (windowPairs X Y n).filter (fun v => v.1.Prime ∧
    ∀ p : ℕ, p.Prime → p ∣ v.2 → z < (p : ℝ))
  have hT : 0 < T := Real.sqrt_pos.mpr hY
  have hsub : D ⊆ S := by
    intro v hv
    simp only [D, S, Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, fun p hp hd => (hv.2.2 p hp hd).le⟩
  have hboundary (v : ℕ × ℕ) (hv : v ∈ S \ D) :
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) = z ∧ p ∣ v.2 := by
    obtain ⟨hs, hd⟩ := Finset.mem_sdiff.mp hv
    simp only [S, Finset.mem_filter] at hs
    have hnot : ¬ ∀ p : ℕ, p.Prime → p ∣ v.2 → z < (p : ℝ) := by
      intro hp
      apply hd
      exact Finset.mem_filter.mpr ⟨hs.1, hs.2.1, hp⟩
    push Not at hnot
    obtain ⟨p, hp, hd, hle⟩ := hnot
    exact ⟨p, hp, le_antisymm hle (hs.2.2 p hp hd), hd⟩
  have hc : ((S \ D).card : ℝ) ≤ T / z := by
    by_cases hex : ∃ p : ℕ, p.Prime ∧ (p : ℝ) = z
    · obtain ⟨p, hp, hpz⟩ := hex
      let M := (Finset.Ioc 0 ⌊T⌋₊).filter fun k => p ∣ k
      have hc := window_card_le_roots (X := X) (Y := Y) (n := n) (S \ D) M
        (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1) (by
          intro v hv
          obtain ⟨q, _, hq, hqd⟩ := hboundary v hv
          have hqp : q = p := by exact_mod_cast hq.trans hpz.symm
          obtain ⟨_, _, _, hlo, hhi, _⟩ := Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
          have hpos : (0:ℝ) < v.2 := (half_pos hT).trans_le hlo
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by exact_mod_cast hpos,
            Nat.le_floor hhi.le⟩, hqp ▸ hqd⟩)
      apply ((Nat.cast_le (α := ℝ)).mpr hc).trans
      dsimp [M]
      rw [Nat.Ioc_filter_dvd_card_eq_div, ← hpz]
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hT.le) (by positivity))
    · have hempty : S \ D = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨p, hp, hpz, _⟩ := hboundary v hv
        exact hex ⟨p,hp,hpz⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg hT.le hz.le
  have hcard : ((S \ D).card : ℝ) + D.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  change (D.card : ℝ) ≤ S.card ∧ (S.card : ℝ) ≤ D.card + T/z
  exact ⟨Nat.cast_le.mpr (Finset.card_le_card hsub), by linarith⟩

/-- P0088 pages 4, 8 and 16, displays 10, 34 and 53. The prime at
the endpoint of the rough cutoff costs less than any fixed logarithmic
saving, uniformly in the represented integer. -/
theorem rough_cutoff_endpoint_negligible (A B : ℝ) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
      let Y := windowY X ε
      let L := Real.log X
      let P := L ^ B
      let z := Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)
      let strict := ((windowPairs X Y n).filter (fun v => v.1.Prime ∧
        ∀ p : ℕ, p.Prime → p ∣ v.2 → z < (p : ℝ))).card
      |(roughCount X Y P n : ℝ) - strict| ≤ κ * Real.sqrt Y * L ^ (-A) := by
  let θ := (7/12 + ε/2)/4
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hh := (isLittleO_log_rpow_rpow_atTop (A + 2*B) hθ).bound hκ
  filter_upwards [hh, eventually_gt_atTop (1:ℝ)] with X hb hX
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let z := Y ^ (1/4 : ℝ) * P ^ (-2 : ℤ)
  have hX0 := zero_lt_one.trans hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL : 0 < L := Real.log_pos hX
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hz : 0 < z := by dsimp [z]; positivity
  have he : Y ^ (1/4 : ℝ) = X ^ θ := by
    dsimp [Y,windowY,θ]; rw [← Real.rpow_mul hX0.le]; congr 1; ring
  have hcost : L ^ A ≤ κ * z := by
    change ‖L ^ (A+2*B)‖ ≤ κ * ‖X^θ‖ at hb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), Real.rpow_add hL] at hb
    have hs : L ^ (2*B) = P ^ (2:ℕ) := by
      dsimp [P]; rw [mul_comm, ← Real.rpow_mul_natCast hL.le]; norm_num
    rw [hs, ← he] at hb
    dsimp [z]; rw [zpow_neg, zpow_ofNat, ← mul_assoc, ← div_eq_mul_inv]
    exact (le_div_iff₀ (sq_pos_of_pos hP)).mpr hb
  intro n
  obtain ⟨hlo, hhi⟩ := rough_cutoff_endpoint_cost X Y P n hY hz
  apply (le_of_eq (abs_of_nonneg (sub_nonneg.mpr hlo))).trans
  apply (sub_le_iff_le_add.mpr (hhi.trans_eq (add_comm _ _))).trans
  change Real.sqrt Y / z ≤ κ * Real.sqrt Y * L ^ (-A)
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hz (Real.rpow_pos_of_pos hL A)).mpr
  calc
    Real.sqrt Y * L ^ A ≤ Real.sqrt Y * (κ*z) :=
      mul_le_mul_of_nonneg_left hcost (Real.sqrt_nonneg _)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.rough_cutoff_endpoint_cost

#print axioms LeanLab.KumchevLiu2007.Task768.rough_cutoff_endpoint_negligible

/-
The prime term of corrected A1.2 on P0088 pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ThetaPrime749
import LeanLab.PNTSieve.BrunTitchmarsh

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real
open LeanLab.PNTSieve.BrunTitchmarsh

/-- Apply the interval Selberg sieve to the unsigned prime contribution. The bound
holds for all characters and all finite subsets of the interval. -/
theorem thetaDiscrepancyOn_sieve {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) {u H X z : ℝ} (hu : 0 < u) (hH : 0 < H) (hz : 1 < z)
    (hX : 1 ≤ X) (hS : ∀ m ∈ S, u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + H ∧ (m : ℝ) ≤ X) :
    ‖thetaDiscrepancyOn χ S‖ ≤
      (2 * H / Real.log z + 6 * z * (1 + Real.log z) ^ 3) * Real.log X + S.card := by
  classical
  have hsub : S.filter Nat.Prime ⊆
      (Finset.Icc ⌈u⌉₊ ⌊u + H⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpS, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi, -⟩ := hS p hpS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩, hprime⟩
  have hcard : ((S.filter Nat.Prime).card : ℝ) ≤ (primesBetween u (u + H) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (thetaDiscrepancyOn_le_counts χ S (fun p hp _ => (hS p hp).2.2)).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (hcard.trans (primesBetween_le u H z hu hH hz)) (Real.log_nonneg hX)) le_rfl)

/-- A sieve level X to the one eighth bounds the centered sum on any interval
of width H by sixteen H, the fourth root of X, and its integer count. -/
theorem thetaDiscrepancyOn_linear :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ (u H : ℝ), 0 < u → 0 < H →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (S : Finset ℕ),
      (∀ m ∈ S, u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + H ∧ (m : ℝ) ≤ X) →
      ‖thetaDiscrepancyOn χ S‖ ≤ 16 * H + X ^ (1 / 4 : ℝ) + S.card := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 8)).bound
    (by norm_num : (0 : ℝ) < 1 / 48)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (1 : ℝ)] with X hsmall hlog hX
  intro u H hu hH q χ S hS
  let L := Real.log X
  let z := X ^ (1 / 8 : ℝ)
  have hx0 : 0 < X := by linarith
  have hL : 1 ≤ L := hlog
  have hLp : 0 < L := by linarith
  have hz : 1 < z := Real.one_lt_rpow hX (by norm_num)
  have hzlog : Real.log z = L / 8 := by dsimp only [z, L]; rw [Real.log_rpow hx0]; ring
  have hpoly : 48 * L ^ (4 : ℕ) ≤ z := by
    change ‖L ^ (4 : ℝ)‖ ≤ 1 / 48 * ‖z‖ at hsmall
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _), Real.norm_of_nonneg (by linarith : 0 ≤ z), Real.rpow_ofNat] at hsmall
    linarith
  have hz2 : z * z = X ^ (1 / 4 : ℝ) := by
    dsimp only [z]
    rw [← Real.rpow_add hx0]
    norm_num
  have hpow : (1 + L / 8) ^ 3 ≤ (2 * L) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have herr : 6 * z * (1 + L / 8) ^ 3 * L ≤ X ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ 6 * z * (2 * L) ^ 3 * L := by gcongr
      _ = z * (48 * L ^ 4) := by ring
      _ ≤ z * z := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = _ := hz2
  have h := thetaDiscrepancyOn_sieve χ S hu hH hz hX.le hS
  rw [hzlog, add_mul] at h
  change ‖thetaDiscrepancyOn χ S‖ ≤ 2 * H / (L / 8) * L +
    6 * z * (1 + L / 8) ^ 3 * L + S.card at h
  have he : 2 * H / (L / 8) * L = 16 * H := by field_simp; ring
  linarith

end LeanLab.KumchevLiu2007.Split1122A12Corr

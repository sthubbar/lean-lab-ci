/-
P0069 pages 3 and 43. The diagonal scale for the weighted character moment.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S64PerronBase
import LeanLab.BHP1997.EnergyLogC165

namespace LeanLab.BHP1997
open DecompC165b

/-- The diagonal scale in display 5.1 has an extra factor of one over Q.
It absorbs any fixed logarithmic growth in the coefficient energy. -/
theorem lemma34_diagonal_scale {ε : ℝ} (hε : 0 < ε) (D A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Y / ((q : ℝ) * sieveQ ε x)
      (q : ℝ) / T * Real.log x ^ D ≤ Y / T ^ 2 * Real.log x ^ (-A) := by
  have hθ : 0 < (11 / 20 + ε : ℝ) := by linarith
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    (S64LowExcCharNP.sieveQ_eventually_ge_log_power_mul hθ (D + A) 1)
  refine ⟨max C (Real.exp 1), fun x hx q hq hqQ => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let T := Y / ((q : ℝ) * sieveQ ε x)
  change (q : ℝ) / T * Real.log x ^ D ≤ Y / T ^ 2 * Real.log x ^ (-A)
  have hxe := (le_max_right C (Real.exp 1)).trans hx
  have hxpos := (Real.exp_pos 1).trans_le hxe
  have hlog := lt_of_lt_of_le zero_lt_one ((Real.le_log_iff_exp_le hxpos).mpr hxe)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQpos : (0 : ℝ) < sieveQ ε x := by
    exact_mod_cast (show 0 < sieveQ ε x by omega)
  have hT : 0 < T := div_pos (Real.rpow_pos_of_pos hxpos _) (mul_pos hqpos hQpos)
  have hQ : Real.log x ^ (D + A) ≤ (sieveQ ε x : ℝ) := by
    simpa only [one_mul] using hC x ((le_max_left _ _).trans hx)
  have henergy : Real.log x ^ D ≤ (sieveQ ε x : ℝ) * Real.log x ^ (-A) := by
    calc
      Real.log x ^ D = Real.log x ^ (D + A) * Real.log x ^ (-A) := by
        rw [← Real.rpow_add hlog]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hlog.le _)
  have hTY : T * ((q : ℝ) * sieveQ ε x) = Y :=
    div_mul_cancel₀ _ (mul_pos hqpos hQpos).ne'
  have hscale : (q : ℝ) / T * (sieveQ ε x : ℝ) = Y / T ^ 2 := by
    rw [← hTY]
    field_simp [hT.ne']
  exact (mul_le_mul_of_nonneg_left henergy (div_nonneg hqpos.le hT.le)).trans_eq
    (by rw [← mul_assoc, hscale])

/-- A divisor-bounded coefficient on the right interval has arbitrary
logarithmic saving in the diagonal part of display 5.1. -/
theorem lemma34_divisor_weighted_diagonal_le {ε : ℝ} (hε : 0 < ε)
    (c : ℝ → ℕ → ℝ) {B C : ℝ}
    (hc : ∀ x m, m ∈ rightInterval ε x → |c x m| ≤ C * (m.divisors.card : ℝ) ^ B)
    (A : ℝ) :
    ∃ K X : ℝ, 0 ≤ K ∧ ∀ x ≥ X, ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let T := Y / ((q : ℝ) * sieveQ ε x)
      (q : ℝ) / T * (∑ m ∈ rightInterval ε x, (c x m) ^ 2 / (m : ℝ)) ≤
        K * (Y / T ^ 2 * Real.log x ^ (-A)) := by
  let θ : ℝ := 11 / 20 + ε
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let k : ℕ := ⌈2 * B⌉₊
  let d : ℕ := 2 ^ k
  let R := ((1 + |Real.log 2|) / Real.log 2 + 1) * θ
  have hR : 0 < R := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    exact mul_pos (by positivity) hθ
  obtain ⟨XY, hXY⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨X₀, hX₀⟩ := lemma34_diagonal_scale hε (d : ℝ) A
  refine ⟨C ^ 2 * R ^ d, max X₀ (max XY (Real.exp 1)), by positivity, ?_⟩
  intro x hx q hq hqQ
  let Y := x ^ θ
  let N := ⌊2 * Y⌋₊
  let T := Y / ((q : ℝ) * sieveQ ε x)
  have hY : 2 ≤ Y := hXY x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hT : 0 ≤ T := div_nonneg (by linarith) (by positivity)
  have hN1n : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1n
  have hlogN := Real.log_nonneg hN1
  have hlog : 1 + Real.log (N : ℝ) ≤ R * Real.log x := by
    have h := EnergyLogC165.one_add_log_floor_le 2 Y hY
    change 1 + Real.log (N : ℝ) ≤ ((1 + |Real.log 2|) / Real.log 2 + 1) * Real.log Y at h
    rw [show Real.log Y = θ * Real.log x from Real.log_rpow hxpos θ] at h
    simpa only [R, mul_comm, mul_assoc, mul_left_comm] using h
  have hsub : rightInterval ε x ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [rightInterval, Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
  have hsq (m : ℕ) (hm : m ∈ rightInterval ε x) :
      (c x m) ^ 2 ≤ C ^ 2 * (m.divisors.card : ℝ) ^ k := by
    have hm1 := (Finset.mem_Icc.mp (hsub hm)).1
    have hτ1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hk : 2 * B ≤ (k : ℝ) := Nat.le_ceil (2 * B)
    calc
      (c x m) ^ 2 ≤ (C * (m.divisors.card : ℝ) ^ B) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc x m hm) 2
      _ = C ^ 2 * (m.divisors.card : ℝ) ^ (B * 2) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _) B 2]
        norm_num
      _ ≤ C ^ 2 * (m.divisors.card : ℝ) ^ k := by
        have hle := Real.rpow_le_rpow_of_exponent_le hτ1 (show B * 2 ≤ (k : ℝ) by linarith)
        rw [Real.rpow_natCast] at hle
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have henergy : (∑ m ∈ rightInterval ε x, (c x m) ^ 2 / (m : ℝ)) ≤
      (C ^ 2 * R ^ d) * Real.log x ^ (d : ℝ) := by
    calc
      _ ≤ ∑ m ∈ rightInterval ε x, C ^ 2 * ((m.divisors.card : ℝ) ^ k / (m : ℝ)) :=
        Finset.sum_le_sum (fun m hm => by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hsq m hm) (Nat.cast_nonneg _))
      _ ≤ C ^ 2 * EnergyLogC165.harmonicDivisorMoment k N := by
        rw [← Finset.mul_sum, EnergyLogC165.harmonicDivisorMoment]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (sq_nonneg _)
      _ ≤ C ^ 2 * (1 + Real.log (N : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left (EnergyLogC165.harmonicDivisorMoment_le k N) (sq_nonneg _)
      _ ≤ C ^ 2 * (R * Real.log x) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog d) (sq_nonneg _)
      _ = _ := by rw [mul_pow, Real.rpow_natCast]; ring
  have hscale := hX₀ x ((le_max_left _ _).trans hx) q hq hqQ
  change (q : ℝ) / T * Real.log x ^ (d : ℝ) ≤ Y / T ^ 2 * Real.log x ^ (-A) at hscale
  change (q : ℝ) / T * (∑ m ∈ rightInterval ε x, (c x m) ^ 2 / (m : ℝ)) ≤ _
  calc
    _ ≤ (q : ℝ) / T * ((C ^ 2 * R ^ d) * Real.log x ^ (d : ℝ)) :=
      mul_le_mul_of_nonneg_left henergy (div_nonneg (Nat.cast_nonneg _) hT)
    _ = (C ^ 2 * R ^ d) * ((q : ℝ) / T * Real.log x ^ (d : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

end LeanLab.BHP1997

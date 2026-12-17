/-
Kumchev and Liu, P0088 page 16 display 57.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SemiprimeCharacterTransfer858
import Mathlib.NumberTheory.Chebyshev

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task506b Task556a

/-- P0088 page 16 display 57. The number of semiprime products in the square
window is bounded by the main-term scale, by counting possible cofactors. -/
theorem semiprime_window_card_le_mass_scale (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ((semiprimes X B ε).card : ℝ) ≤ C * massScale X ε := by
  classical
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le one_pos)
  have hP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop T)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp
    ((prime_reciprocal_bound B ε hB hε).and
      ((semiprime_cutoff_above_moduli B ε hε).and (hP.and (eventually_gt_atTop (1 : ℝ)))))
  let K := 32 * (Real.log 4 + 1)
  refine ⟨K * (32 * (2 * B + 18)), X0, by dsimp [K]; positivity, ?_⟩
  intro X hX
  obtain ⟨⟨hL, hlogs, hsum⟩, hcut, hP, hX1⟩ := hX0 X hX
  let R := Real.sqrt (Y X ε)
  let L := Real.log X
  let S := primeWindow X B ε
  let F (p : ℕ) := (Nat.primesLE ⌊R / p⌋₊).image (fun r : ℕ => p * r)
  have hR : 0 < R := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have hRoot : (Y X ε ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = R := by
    change (Y X ε ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt (Y X ε)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Real.sqrt_pos.mp hR).le]
    congr 1
    norm_num
  have hp0 (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) := by
     exact_mod_cast ((Finset.mem_filter.mp hp).2.1.pos)
  have hsub : semiprimes X B ε ⊆ S.biUnion F := by
    intro m hm
    obtain ⟨_, _, hmhi, p, hp, r, hr, hpr, rfl⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
    have hlt : (r : ℝ) < R / p := (lt_div_iff₀ (hp0 p hp)).2 (by
      simpa only [Nat.cast_mul, mul_comm (p : ℝ) (r : ℝ)] using hmhi)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt.le, hr⟩
  have hbound (p : ℕ) (hp : p ∈ S) : (F p).card ≤ (K * R / L) * (1 / p) := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hpp : (p : ℝ) ≤ R / p := (le_div_iff₀ (hp0 p hp)).2 (by
      rw [← pow_two, ← hRoot]
      exact pow_le_pow_left₀ (hp0 p hp).le hp'.2.2.le 2)
    have hLp : L / 32 ≤ Real.log (R / p) :=
      (hlogs p hp).trans (Real.log_le_log (hp0 p hp) hpp)
    have hA : T ≤ R / p := hP.trans (hcut.le.trans (hp'.2.1.trans hpp))
    have hcard : ((F p).card : ℝ) ≤ ⌊R / p⌋₊.primeCounting := by
      exact_mod_cast (Finset.card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le :
        (F p).card ≤ ⌊R / p⌋₊.primeCounting)
    calc
      _ ≤ (Real.log 4 + 1) * (R / p) / Real.log (R / p) := hcard.trans (hT _ hA)
      _ ≤ (Real.log 4 + 1) * (R / p) / (L / 32) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hLp
      _ = _ := by dsimp [K]; ring
  have hcount : ((semiprimes X B ε).card : ℝ) ≤ ∑ p ∈ S, ((F p).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  calc
    _ ≤ ∑ p ∈ S, (K * R / L) * (1 / (p : ℝ)) := hcount.trans (Finset.sum_le_sum hbound)
    _ = (K * R / L) * ∑ p ∈ S, 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (K * R / L) * (32 * (2 * B + 18) * Real.log L / L) :=
      mul_le_mul_of_nonneg_left hsum (by dsimp [K, L]; positivity)
    _ = _ := by
      have hY : 0 ≤ Y X ε := Real.rpow_nonneg (by linarith) _
      rw [massScale, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_two]
      change _ = _ * (Y X ε ^ (1 / 2 : ℝ) * (L ^ 2)⁻¹ * Real.log L)
      rw [← Real.sqrt_eq_rpow]
      dsimp only [R]
      ring

/-- Hypothesis A2.2. If each window contains at most M elements of the
support, the square energy is bounded by M times the integrated support count. -/
theorem relative_square_energy_le_of_support_count {Y δ M : ℝ} {c : ℕ → ℂ}
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (S : Finset ℕ) (hS : S ⊆ squareWindow Y) (hc : ∀ m ∈ S, ‖c m‖ ≤ 1)
    (hcount : ∀ t ∈ Icc (Y / 4) Y,
      ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card : ℝ) ≤ M) :
    relativeSquareEnergy Y δ (fun m => if m ∈ S then c m else 0) ≤
      M * (S.card : ℝ) * (δ * Y) := by
  classical
  let W := δ * Y
  let I (m : ℕ) : Set ℝ := Ico ((m : ℝ) ^ 2 - W) ((m : ℝ) ^ 2)
  let f (m : ℕ) (t : ℝ) : ℝ := (I m).indicator (fun _ => 1) t
  have hab : Y / 4 ≤ Y := by linarith
  have hf (m : ℕ) : Integrable (f m) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hf0 (m : ℕ) (t : ℝ) : 0 ≤ f m t := by
    simp only [f, Set.indicator]
    split_ifs <;> norm_num
  have hle (m : ℕ) : (∫ t in Y / 4..Y, f m t) ≤ W := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ t : ℝ, f m t := setIntegral_le_integral (hf m) (Eventually.of_forall (hf0 m))
      _ = _ := by
        dsimp [f, I]
        rw [integral_indicator_const _ measurableSet_Ico,
          Real.volume_real_Ico_of_le (by linarith [mul_nonneg hδ hY]), smul_eq_mul, mul_one]
        ring
  have hI : IntervalIntegrable (fun t => ∑ m ∈ S, f m t) volume (Y / 4) Y :=
    (integrable_finsetSum S (fun m _ => hf m)).intervalIntegrable
  have hpoint (t : ℝ) (ht : t ∈ Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t),
        (if m ∈ S then c m else 0)‖ ^ 2 ≤ M * ∑ m ∈ S, f m t := by
    let P (m : ℕ) := t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t
    let A := S.filter P
    have hA : ((squareWindow Y).filter P).filter (· ∈ S) = A := by
      ext m
      simp only [A, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hS h.1, h.2⟩, h.1⟩⟩
    have hn : ‖∑ m ∈ A, c m‖ ≤ (A.card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        norm_sum_le_of_le A (fun m hm => hc m (Finset.mem_filter.mp hm).1)
    have hmass : (A.card : ℝ) ≤ ∑ m ∈ S, f m t := calc
      _ = ∑ m ∈ A, f m t := by
        have h1 (m : ℕ) (hm : m ∈ A) : f m t = 1 := by
          have h := (Finset.mem_filter.mp hm).2
          exact Set.indicator_of_mem (show t ∈ I m from
            ⟨by dsimp [I, W]; linarith [h.2, mul_le_mul_of_nonneg_left ht.2 hδ], h.1⟩) _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun m _ _ => hf0 m t)
    change ‖∑ m ∈ (squareWindow Y).filter P, (if m ∈ S then c m else 0)‖ ^ 2 ≤ _
    rw [← Finset.sum_filter, hA, pow_two]
    exact mul_le_mul (hn.trans (hcount t ht)) (hn.trans hmass) (norm_nonneg _) hM
  have hInt := intervalIntegral.integral_mono_on hab
    (relativeSquareEnergy_integrable Y δ (fun m => if m ∈ S then c m else 0))
    (hI.const_mul M) hpoint
  change relativeSquareEnergy Y δ _ ≤ _ at hInt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun m _ => (hf m).intervalIntegrable)] at hInt
  calc
    _ ≤ M * ∑ m ∈ S, ∫ t in Y / 4..Y, f m t := hInt
    _ ≤ M * ∑ _m ∈ S, W := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hle m)) hM
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end LeanLab.KumchevLiu2007.BlockSplit628

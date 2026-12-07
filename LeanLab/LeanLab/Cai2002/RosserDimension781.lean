/-
Cai 2002 page 598, the two cutoff dimension estimate for the reciprocal totient
density of display 4.3, page 601.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The Cai density satisfies the product version of the two cutoff
dimension condition. Derived from Cai page 598 hypothesis A2 and page 601
display 4.3. The constant is uniform over all finite subsets of odd primes. -/
theorem cai_reciprocal_totient_dimension781 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p) →
      ∀ y x : ℝ, 2 ≤ y → y < x →
        ∏ p ∈ S.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) < x),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log x / log y * (1 + K / log y) := by
  classical
  let K : ℝ := 20 * exp (20 / log 2)
  refine ⟨K, by positivity, ?_⟩
  intro S hS y x hy hyx
  let m := ⌊y⌋₊
  let n := ⌊x⌋₊
  let T := (Ioc m n).filter Nat.Prime
  let Q := S.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) < x)
  let r : ℕ → ℝ := fun p => (1 : ℝ) / p + 3 * (1 / ((p : ℝ) * ((p : ℝ) - 1)))
  have hm : 2 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hly := log_pos (by linarith : 1 < y)
  have hlx := log_pos (by linarith : 1 < x)
  have hQ : Q ⊆ insert m T := by
    intro p hp
    obtain ⟨hpS, hyp, hpx⟩ := mem_filter.mp hp
    have hmp : m ≤ p := Nat.cast_le.mp ((Nat.floor_le (by linarith : 0 ≤ y)).trans hyp)
    rcases lt_or_eq_of_le hmp with hlt | rfl
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hlt, Nat.le_floor hpx.le⟩, (hS p hpS).1⟩)
    · exact mem_insert_self m T
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < 1 - 1 / ((p : ℝ) - 1) := by
    have hpR : (2 : ℝ) < p := by exact_mod_cast (hS p (mem_filter.mp hp).1).2
    exact sub_pos.mpr ((div_lt_one (show 0 < (p : ℝ) - 1 by linarith)).mpr (by linarith))
  have hlocal (p : ℕ) (hp : p ∈ Q) : log ((1 - 1 / ((p : ℝ) - 1))⁻¹) ≤ r p := by
    have hp3 : 3 ≤ p := by
      have := (hS p (mem_filter.mp hp).1).2
      omega
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hp2 : 0 < (p : ℝ) - 2 := by linarith
    have h := (LeanLab.AlmostPrimes.Decomp1528b.neg_log_one_sub_inv_bounds
      (show (2 : ℝ) ≤ (p : ℝ) - 1 by linarith)).2
    have hsplit : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    have hcorr : 1 / (2 * ((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤
        2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hp1.le (show 0 ≤ 3 * (p : ℝ) - 8 by linarith)]
    rw [log_inv]
    dsimp only [r]
    rw [show (p : ℝ) - 1 - 1 = (p : ℝ) - 2 by ring, hsplit] at h
    rw [hsplit]
    simp only [div_eq_mul_inv, one_mul] at h hcorr ⊢
    linarith only [h, hcorr]
  have hsum : ∑ p ∈ Q, r p ≤ log (log x / log y) + 20 / log y := by
    have hsub : ∑ p ∈ Q, r p ≤ ∑ p ∈ insert m T, r p := by
      refine sum_le_sum_of_subset_of_nonneg hQ ?_
      intro p hp _
      have hp2 : 2 ≤ p := by
        rcases mem_insert.mp hp with rfl | hp
        · exact hm
        · exact hm.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
      dsimp only [r]
      positivity
    have hmT : m ∉ T := fun hp => lt_irrefl _ (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hmpos : (0 : ℝ) < m := by linarith
    have hmain := (abs_le.mp (LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy hyx.le)).2
    have htail := LeanLab.AlmostPrimes.Decomp1528b.sum_inv_pp1_tail m n
      (le_trans (by norm_num) hm)
    have hmterm : r m ≤ 4 / (m : ℝ) := by
      dsimp only [r]
      have hden : (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
      have hfrac := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hmpos hden
      calc
        _ ≤ 1 / (m : ℝ) + 3 * (1 / (m : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ 3 by norm_num)) _
        _ = _ := by ring
    have hmy : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
    have hlogm : log y ≤ 2 * (m : ℝ) := by
      linarith [log_le_sub_one_of_pos (show 0 < y by linarith)]
    have hmerr : (7 : ℝ) / m ≤ 16 / log y := by
      rw [div_le_div_iff₀ hmpos hly]
      linarith
    rw [log_div hlx.ne' hly.ne']
    rw [sum_insert hmT] at hsub
    simp only [r, sum_add_distrib, ← mul_sum] at hsub ⊢
    change (∑ p ∈ T, (1 : ℝ) / p) - (log (log x) - log (log y)) ≤ 4 / log y at hmain
    change ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / (m : ℝ) at htail
    dsimp only [r] at hmterm
    simp only [div_eq_mul_inv, one_mul] at hsub hmterm hmerr hmain htail ⊢
    linarith only [hsub, hmterm, hmerr, hmain, htail]
  have hprod : 0 < ∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    prod_pos fun p hp => inv_pos.mpr (hpos p hp)
  have hpLog : log (∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      log (log x / log y) + 20 / log y := by
    rw [log_prod fun p hp => (inv_pos.mpr (hpos p hp)).ne']
    exact (sum_le_sum hlocal).trans hsum
  have hlog2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have ht0 : 0 ≤ 20 / log y := by positivity
  have ht : 20 / log y ≤ 20 / log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2
      (log_le_log (by norm_num) hy)
  have he : exp (20 / log y) ≤ 1 + K / log y := by
    let t := 20 / log y
    change exp t ≤ 1 + K / log y
    have hp := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hp
    have he1 : exp t ≤ 1 + t * exp t := by linarith
    refine he1.trans ?_
    have he2 : t * exp t ≤ K / log y := by
      calc
        _ ≤ t * exp (20 / log 2) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) ht0
        _ = _ := by dsimp only [t, K]; ring
    linarith
  change ∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ _
  calc
    _ = exp (log (∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))⁻¹)) := (exp_log hprod).symm
    _ ≤ exp (log (log x / log y) + 20 / log y) := exp_le_exp.mpr hpLog
    _ = log x / log y * exp (20 / log y) := by rw [exp_add, exp_log (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end LeanLab.Cai2002

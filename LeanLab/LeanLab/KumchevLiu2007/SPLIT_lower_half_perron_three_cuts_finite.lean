/-
Kumchev and Liu 2007, arXiv 0801.0130.
Kumchev 2006, DOI 10.1307/mmj/1156345592.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_perron_one_cut

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Classical

set_option maxHeartbeats 1600000 in
/-- P0088 page 12 Case 3. Three cuts on separate sums of logarithms
cost six logarithmic powers in the squared energy of a finite weighted
family. A polynomial truncation height makes the accumulated error
bounded. The dyadic split of the first variable is a separate step. -/
theorem perron_three_cuts_finite :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      ∀ (S R J : Finset ℕ) (lo hi : Fin 3 → ℝ) (u v : Fin 3 → ℕ → ℝ)
        (w : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℂ) (E : ℝ),
      (∀ j ∈ J, 0 ≤ w j) → (∑ j ∈ J, w j) ≤ U →
      (∀ j ∈ J, (∑ m ∈ S, ∑ n ∈ R, ‖F j m n‖) ≤ U ^ (3 : ℕ)) →
      (∀ k, lo k < hi k ∧ (hi k - lo k) / 2 ≤ U) →
      (∀ k, ∀ m ∈ S, ∀ n ∈ R,
        1 / U ≤ |u k m + v k n - lo k| ∧ 1 / U ≤ |u k m + v k n - hi k|) →
      (∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
        ∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * F i m n‖ ^ 2 ≤ E) →
      (∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R,
        if ∀ k : Fin 3, lo k < u k m + v k n ∧ u k m + v k n < hi k
        then F i m n else 0‖ ^ 2) ≤ C * Real.log U ^ (6 : ℕ) * E + C := by
  obtain ⟨c, hc, hOne⟩ := perron_one_cut_energy
  let scale : ℝ := 2 * 44 ^ (2 : ℕ)
  let C₁ := scale ^ (3 : ℕ)
  let C₂ := 2 * c ^ 2 * (scale ^ 2 + scale + 1)
  refine ⟨C₁ + C₂ + 1, by dsimp [C₁, C₂, scale]; positivity, ?_⟩
  intro U hU S R J lo hi u v w F E hw hvol hF hEnds hGap hB
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hL0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hLU : Real.log U ≤ U := by linarith [Real.log_le_sub_one_of_pos hU0]
  let T := U ^ (20 : ℕ)
  let δ := 1 / U
  let K := scale * Real.log U ^ (2 : ℕ)
  let err := 2 * c ^ 2 / U ^ (30 : ℕ)
  have hT : 1 ≤ T := one_le_pow₀ hU1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK : 0 ≤ K := by dsimp [K, scale]; positivity
  have he : 0 ≤ err := by dsimp [err]; positivity
  let good (G : ℕ → ℕ → ℕ → ℂ) (e : ℝ) := ∀ a b : ℕ → ℂ,
    (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * G i m n‖ ^ 2 ≤ e
  let bounded (G : ℕ → ℕ → ℕ → ℂ) := ∀ i ∈ J, (∑ m ∈ S, ∑ n ∈ R, ‖G i m n‖) ≤ U ^ (3 : ℕ)
  let cut (k : Fin 3) (G : ℕ → ℕ → ℕ → ℂ) (i m n : ℕ) :=
    if lo k < u k m + v k n ∧ u k m + v k n < hi k then G i m n else 0
  have bound_cut (k : Fin 3) (G : ℕ → ℕ → ℕ → ℂ) (hG : bounded G) :
      bounded (cut k G) := by
    intro i hi'
    refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_).trans (hG i hi')
    dsimp [cut]
    split_ifs <;> simp
  have good_nonneg (G : ℕ → ℕ → ℕ → ℂ) (e : ℝ) (hG : good G e) : 0 ≤ e := by
    simpa using hG (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  have step (k : Fin 3) (G : ℕ → ℕ → ℕ → ℂ) (e : ℝ)
      (hG : bounded G) (hg : good G e) : good (cut k G) (K * e + err) := by
    intro a b ha hb
    let G₁ (i m n : ℕ) := a m * b n * G i m n
    have hg₁ : good G₁ e := by
      intro a' b' ha' hb'
      have ha₁ (m : ℕ) : ‖a' m * a m‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans (ha' m)
      have hb₁ (n : ℕ) : ‖b' n * b n‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hb n)).trans (hb' n)
      have h := hg (fun m => a' m * a m) (fun n => b' n * b n) ha₁ hb₁
      have hid (i m n : ℕ) :
          a' m * b' n * G₁ i m n = a' m * a m * (b' n * b n) * G i m n := by
        dsimp [G₁]
        ring
      simpa only [hid] using h
    have hG₁ : bounded G₁ := by
      intro i hi'
      refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_).trans (hG i hi')
      dsimp [G₁]
      rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) (hb n)).trans (ha m))
    let β := (hi k - lo k) / 2
    have hβ : 0 < β := by dsimp [β]; linarith [(hEnds k).1]
    let d (t : ℝ) := 2 / Real.pi * (β / (1 + β * |t|))
    have hd : Continuous d := by
      dsimp [d]
      apply Continuous.const_mul
      apply Continuous.div continuous_const (by fun_prop)
      intro t
      exact ne_of_gt (by positivity)
    have hd0 (t : ℝ) : 0 ≤ d t := by dsimp [d]; positivity
    have hD : 0 < ∫ t in -T..T, d t :=
      intervalIntegral.integral_pos (by linarith) hd.continuousOn (fun t _ => hd0 t)
        ⟨0, ⟨by linarith, by linarith⟩, by dsimp [d]; positivity⟩
    have hDle : (∫ t in -T..T, d t) ≤ 44 * Real.log U := by
      have hmass : (∫ t in -T..T, d t) ≤ 2 * Real.log (1 + β * T) := by
        have hNeg : (∫ t in -T..0, d t) = ∫ t in 0..T, d t := by
          have hh := intervalIntegral.integral_comp_neg (a := 0) (b := T) d
          simpa only [d, abs_neg, neg_zero] using hh.symm
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hd.intervalIntegrable (-T) 0) (hd.intervalIntegrable 0 T), hNeg]
        change _ + (∫ t in 0..T, 2 / Real.pi * (β / (1 + β * |t|))) ≤ _
        rw [LeanLab.PNTPort.Perron.integral_majorant_half β T hβ (by linarith)]
        have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
        have hz : 0 ≤ Real.log (1 + β * T) := Real.log_nonneg (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_right hpi hz]
      have hpower : 1 + β * T ≤ U ^ (22 : ℕ) := by
        have hp : 1 ≤ U ^ (21 : ℕ) := one_le_pow₀ hU1
        calc
          _ ≤ 1 + U * T := by gcongr; exact (hEnds k).2
          _ = 1 + U ^ (21 : ℕ) := by dsimp [T]; ring
          _ ≤ U * U ^ (21 : ℕ) := by nlinarith [mul_le_mul_of_nonneg_right hU (pow_nonneg hU0.le 21)]
          _ = _ := by ring
      have hl := Real.log_le_log (by positivity : 0 < 1 + β * T) hpower
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith
    have h := hOne (lo k) (hi k) T δ (hEnds k).1 hT hδ S R J (u k) (v k) w G₁ e d hw
      (hGap k) hg₁ hd hd0 hD (fun t => LeanLab.PNTPort.Perron.abs_sin_div_le β t hβ)
    have hEq (i m n : ℕ) : a m * b n * cut k G i m n = cut k G₁ i m n := by
      dsimp [cut, G₁]
      split_ifs <;> simp
    simp_rw [hEq]
    refine h.trans (add_le_add ?_ ?_)
    · have he0 := good_nonneg G e hg
      have hh := pow_le_pow_left₀ hD.le hDle 2
      dsimp [K, scale]
      calc
        _ ≤ 2 * (44 * Real.log U) ^ 2 * e := by gcongr
        _ = _ := by ring
    · have hS : ∑ i ∈ J, w i * (∑ m ∈ S, ∑ n ∈ R, ‖G₁ i m n‖) ^ 2 ≤ U ^ (7 : ℕ) := by
        calc
          _ ≤ ∑ i ∈ J, w i * (U ^ (3 : ℕ)) ^ 2 :=
            Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (hG₁ i hi') 2) (hw i hi'))
          _ = (∑ i ∈ J, w i) * (U ^ (3 : ℕ)) ^ 2 := by rw [Finset.sum_mul]
          _ ≤ U * (U ^ (3 : ℕ)) ^ 2 := by gcongr
          _ = _ := by ring
      calc
        _ ≤ 2 * (c / (T * δ)) ^ 2 * U ^ (7 : ℕ) := by gcongr
        _ = (2 * c ^ 2 / U ^ (31 : ℕ)) := by
          dsimp [T, δ]
          field_simp
        _ ≤ err := by
          dsimp [err]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hU1 (by norm_num))
  have h0 := step 0 F E hF hB
  have hF0 := bound_cut 0 F hF
  have h1 := step 1 (cut 0 F) (K * E + err) hF0 h0
  have h2 := step 2 (cut 1 (cut 0 F)) (K * (K * E + err) + err)
    (bound_cut 1 (cut 0 F) hF0) h1
  have hh := h2 (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simp only [one_mul] at hh
  have hmask (i m n : ℕ) : cut 2 (cut 1 (cut 0 F)) i m n =
      if ∀ k : Fin 3, lo k < u k m + v k n ∧ u k m + v k n < hi k
      then F i m n else 0 := by
    simp [cut, Fin.forall_fin_succ]
    split_ifs <;> simp_all
  simp_rw [← hmask]
  refine hh.trans ?_
  have hKle : K ≤ scale * U ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLU 2) (by dsimp [scale]; positivity)
  have heBound : (K ^ 2 + K + 1) * err ≤ C₂ := by
    have hU2 : U ^ (2 : ℕ) ≤ U ^ (4 : ℕ) := pow_le_pow_right₀ hU1 (by norm_num)
    have hU4 : 1 ≤ U ^ (4 : ℕ) := one_le_pow₀ hU1
    have hscale : 0 ≤ scale := by dsimp [scale]; positivity
    have hsum : K ^ 2 + K + 1 ≤ (scale ^ 2 + scale + 1) * U ^ (4 : ℕ) := by
      have hsq := pow_le_pow_left₀ hK hKle 2
      have hlin := hKle.trans (mul_le_mul_of_nonneg_left hU2 hscale)
      nlinarith
    calc
      _ ≤ (scale ^ 2 + scale + 1) * U ^ (4 : ℕ) * err :=
        mul_le_mul_of_nonneg_right hsum he
      _ ≤ C₂ := by
        have hPow : U ^ (4 : ℕ) ≤ U ^ (30 : ℕ) := pow_le_pow_right₀ hU1 (by norm_num)
        dsimp [err, C₂]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hPow (show 0 ≤ 2 * c ^ 2 * (scale ^ 2 + scale + 1) by positivity)]
  have hE : 0 ≤ E := good_nonneg F E hB
  calc
    _ = C₁ * Real.log U ^ (6 : ℕ) * E + (K ^ 2 + K + 1) * err := by
      dsimp [C₁, K]
      ring
    _ ≤ (C₁ + C₂ + 1) * Real.log U ^ (6 : ℕ) * E + (C₁ + C₂ + 1) := by
      have hC₁ : 0 ≤ C₁ := by dsimp [C₁, scale]; positivity
      have hC₂ : 0 ≤ C₂ := by dsimp [C₂, scale]; positivity
      apply add_le_add _ (heBound.trans (by linarith))
      gcongr
      linarith

end LeanLab.KumchevLiu2007.BlockSplit628

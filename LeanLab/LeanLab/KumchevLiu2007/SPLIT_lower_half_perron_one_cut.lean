/-
Kumchev and Liu 2007, arXiv 0801.0130.
Kumchev 2006, DOI 10.1307/mmj/1156345592.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_perron_twist_energy

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex MeasureTheory
open scoped BigOperators Classical

set_option maxHeartbeats 1000000 in
/-- P0088 page 10 Lemma 3.3 and page 12 Case 3. Remove one cut in a
finite weighted family of bilinear forms. The uncut energy is bounded
uniformly under unit modulus twists on each index. The truncation
error is the separate term with the sum of the coefficient norms. -/
theorem perron_one_cut_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r T δ : ℝ), l < r → 1 ≤ T → 0 < δ →
      ∀ (S R J : Finset ℕ) (u v : ℕ → ℝ) (w : ℕ → ℝ)
        (F : ℕ → ℕ → ℕ → ℂ) (E : ℝ) (d : ℝ → ℝ),
        (∀ i ∈ J, 0 ≤ w i) →
        (∀ m ∈ S, ∀ n ∈ R, δ ≤ |u m + v n - l| ∧ δ ≤ |u m + v n - r|) →
        (∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
          ∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * F i m n‖ ^ 2 ≤ E) →
        Continuous d → (∀ t, 0 ≤ d t) → (0 < ∫ t in -T..T, d t) →
        (∀ t, |Real.sin (((r - l) / 2) * t) / (Real.pi * t)| ≤ d t) →
        (∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R,
          if l < u m + v n ∧ u m + v n < r then F i m n else 0‖ ^ 2) ≤
          2 * (∫ t in -T..T, d t) ^ 2 * E +
            2 * (C / (T * δ)) ^ 2 * ∑ i ∈ J, w i * (∑ m ∈ S, ∑ n ∈ R, ‖F i m n‖) ^ 2 := by
  obtain ⟨C, hC, hCut⟩ := perron_log_window_cutoff
  refine ⟨C, hC, ?_⟩
  intro l r T δ hlr hT hδ S R J u v w F E d hw hGap hBound hd hd0 hD hDom
  have hTT : -T ≤ T := by linarith
  let β := (r - l) / 2
  let c := (l + r) / 2
  let err := C / (T * δ)
  have herr : 0 ≤ err := by dsimp [err]; positivity
  let a (t : ℝ) (m : ℕ) := Complex.exp (Complex.I * (u m * t : ℝ))
  let b (t : ℝ) (n : ℕ) := Complex.exp (Complex.I * (v n * t : ℝ))
  let k (t : ℝ) := Complex.exp (Complex.I * (-c * t : ℝ)) *
    ((Real.sin (β * t) / (Real.pi * t) : ℝ) : ℂ)
  let G (i : ℕ) (t : ℝ) := ∑ m ∈ S, ∑ n ∈ R, a t m * b t n * F i m n
  let L (i : ℕ) := ∑ m ∈ S, ∑ n ∈ R, ‖F i m n‖
  let full (i : ℕ) := ∫ t in -T..T, k t * G i t
  let cut (i : ℕ) := ∑ m ∈ S, ∑ n ∈ R, if l < u m + v n ∧ u m + v n < r then F i m n else 0
  let app (m n : ℕ) := ∫ t in -T..T, (a t m * b t n) * k t
  have normPhase (s : ℝ) : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I s
  have ha (t : ℝ) (m : ℕ) : ‖a t m‖ = 1 := normPhase _
  have hb (t : ℝ) (n : ℕ) : ‖b t n‖ = 1 := normPhase _
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hkd (t : ℝ) : ‖k t‖ ≤ d t := by
    dsimp [k]
    rw [norm_mul, normPhase, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hDom t
  have hG (i : ℕ) : Continuous (G i) := by dsimp [G, a, b]; fun_prop
  have hE (t : ℝ) (_ : t ∈ Set.Icc (-T) T) : ∑ i ∈ J, w i * ‖G i t‖ ^ 2 ≤ E :=
    hBound (a t) (b t) (fun m => (ha t m).le) (fun n => (hb t n).le)
  have hFull : ∑ i ∈ J, w i * ‖full i‖ ^ 2 ≤ (∫ t in -T..T, d t) ^ 2 * E :=
    perron_twist_energy_le J w hw hTT d hd hd0 hD k hk hkd G (fun i _ => hG i) E hE
  have hRep (i : ℕ) : full i = ∑ m ∈ S, ∑ n ∈ R, app m n * F i m n := by
    have hInt (m n : ℕ) : IntervalIntegrable
        (fun t => ((a t m * b t n) * k t) * F i m n) volume (-T) T := by
      refine ((hd.mul continuous_const :
        Continuous (fun t => d t * ‖F i m n‖)).intervalIntegrable (-T) T).mono_fun' ?_ ?_
      · have ha' : Measurable (fun t => a t m) := by dsimp [a]; fun_prop
        have hb' : Measurable (fun t => b t n) := by dsimp [b]; fun_prop
        exact (((ha'.mul hb').mul hk).mul_const _).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun t => ?_)
        change ‖((a t m * b t n) * k t) * F i m n‖ ≤ d t * ‖F i m n‖
        simp only [norm_mul, ha, hb, one_mul]
        exact mul_le_mul_of_nonneg_right (hkd t) (norm_nonneg _)
    have hi (m : ℕ) :
        IntervalIntegrable (fun t => ∑ n ∈ R, ((a t m * b t n) * k t) * F i m n)
          volume (-T) T := by
      convert IntervalIntegrable.sum R (fun n _ => hInt m n) using 1
      ext t
      exact (Finset.sum_apply t R (fun n t => ((a t m * b t n) * k t) * F i m n)).symm
    dsimp only [full, app]
    have heq (t : ℝ) : k t * G i t =
        ∑ m ∈ S, ∑ n ∈ R, ((a t m * b t n) * k t) * F i m n := by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => by ring))
    simp_rw [heq]
    rw [intervalIntegral.integral_finsetSum (fun m _ => hi m)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun n _ => hInt m n)]
    exact Finset.sum_congr rfl (fun n _ => intervalIntegral.integral_mul_const _ _)
  have hErr (i : ℕ) : ‖full i - cut i‖ ≤ err * L i := by
    rw [hRep]
    have hcut : cut i = ∑ m ∈ S, ∑ n ∈ R, (if l < u m + v n ∧ u m + v n < r then (1 : ℂ) else 0) * F i m n := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hcut, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul, L, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
    rw [norm_mul]
    obtain ⟨hlo, hhi⟩ := hGap m hm n hn
    exact mul_le_mul_of_nonneg_right (hCut l r T δ hlr hT hδ (u m) (v n) hlo hhi) (norm_nonneg _)
  have hSq (i : ℕ) : ‖cut i‖ ^ 2 ≤ 2 * ‖full i‖ ^ 2 + 2 * err ^ 2 * (L i) ^ 2 := by
    have he : cut i = full i - (full i - cut i) := by ring
    have ht : ‖cut i‖ ≤ ‖full i‖ + err * L i := by
      rewrite [he]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hErr i))
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    nlinarith [sq_nonneg (‖full i‖ - err * L i)]
  change (∑ i ∈ J, w i * ‖cut i‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ J, w i * (2 * ‖full i‖ ^ 2 + 2 * err ^ 2 * (L i) ^ 2) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hSq i) (hw i hi))
    _ = 2 * (∑ i ∈ J, w i * ‖full i‖ ^ 2) + 2 * err ^ 2 * ∑ i ∈ J, w i * (L i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := by
      change _ ≤ 2 * (∫ t in -T..T, d t) ^ 2 * E + 2 * err ^ 2 * ∑ i ∈ J, w i * (L i) ^ 2
      linarith [mul_le_mul_of_nonneg_left hFull (by norm_num : (0 : ℝ) ≤ 2)]

end LeanLab.KumchevLiu2007.BlockSplit628

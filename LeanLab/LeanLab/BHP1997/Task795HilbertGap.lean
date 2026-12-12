/-
Montgomery and Vaughan 1974 page 76, real line form of Lemma 2.
The bounds are used on the route to P0069 page 52 display 5.21.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

namespace LeanLab.BHP1997.Task795

open Classical MeasureTheory Set
open scoped BigOperators Interval

private theorem inverse_square_interval_ge {d w : ℝ} (hw : 0 < w) (hd : 0 < d - w / 2) :
    w / d ^ 2 ≤ ∫ t in Ioo (d - w / 2) (d + w / 2), t ^ (-2 : ℝ) := by
  have hab : d - w / 2 ≤ d + w / 2 := by linarith
  have hb : 0 < d + w / 2 := hd.trans_le hab
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  rw [integral_rpow (Or.inr ⟨by norm_num, by simp [uIcc_of_le hab, not_le_of_gt hd]⟩)]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  have he : ((d + w / 2)⁻¹ - (d - w / 2)⁻¹) / (-1 : ℝ) =
      w / ((d - w / 2) * (d + w / 2)) := by
    simp only [← one_div]
    calc
      _ = 1 / (d - w / 2) - 1 / (d + w / 2) := by ring
      _ = (1 * (d + w / 2) - (d - w / 2) * 1) / ((d - w / 2) * (d + w / 2)) :=
        div_sub_div _ _ hd.ne' hb.ne'
      _ = _ := by congr 1; ring
  rw [he]
  exact div_le_div_of_nonneg_left hw.le (mul_pos hd hb) (by nlinarith [sq_nonneg w])

variable {ι : Type*}

private theorem inverse_square_one_side (T : Finset ι) (d w : ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ r ∈ T, 0 < w r) (hl : ∀ r ∈ T, a ≤ d r - w r / 2)
    (hs : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → (w r + w s) / 2 ≤ |d r - d s|) :
    (∑ r ∈ T, w r / d r ^ 2) ≤ 1 / a := by
  let I (r : ι) := Ioo (d r - w r / 2) (d r + w r / 2)
  let f (t : ℝ) := t ^ (-2 : ℝ)
  have hmeas (r : ι) : MeasurableSet (I r) := measurableSet_Ioo
  have hsub (r : ι) (hr : r ∈ T) : I r ⊆ Ioi a :=
    fun t ht => (hl r hr).trans_lt ht.1
  have hdis : Set.Pairwise (↑T) (fun r s => Disjoint (I r) (I s)) := by
    intro r hr s hs' hrs
    apply disjoint_left.mpr
    intro t ht ht'
    have sep := hs r hr s hs' hrs
    have hx₁ : d r - w r / 2 < t := ht.1
    have hx₂ : t < d r + w r / 2 := ht.2
    have hy₁ : d s - w s / 2 < t := ht'.1
    have hy₂ : t < d s + w s / 2 := ht'.2
    rcases le_total (d r) (d s) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
      linarith
  have hfi : IntegrableOn f (Ioi a) := integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi a)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi a))]
      with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  have hbig : (⋃ r ∈ T, I r) ⊆ Ioi a := by
    exact iUnion₂_subset hsub
  calc
    _ ≤ ∑ r ∈ T, ∫ t in I r, f t := by
      exact Finset.sum_le_sum fun r hr => inverse_square_interval_ge (hw r hr) (ha.trans_le (hl r hr))
    _ = ∫ t in ⋃ r ∈ T, I r, f t :=
      (integral_biUnion_finset T (fun r _ => hmeas r) hdis (fun r hr => hfi.mono_set (hsub r hr))).symm
    _ ≤ ∫ t in Ioi a, f t := setIntegral_mono_set hfi hnonneg (Filter.Eventually.of_forall hbig)
    _ = _ := by
      dsimp only [f]
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
      norm_num [Real.rpow_neg_one, one_div]

variable [DecidableEq ι]

/-- Montgomery and Vaughan 1974 page 76 Lemma 2 on the real line.
Inserting disjoint intervals about the sample points bounds the inverse square
weighted row by four times the reciprocal of the spacing at its center. -/
theorem weighted_inverse_square_gap_bound (S : Finset ι) (lam δ : ι → ℝ) (s : ι) (hs : s ∈ S)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ t ∈ S, r ≠ t → δ r ≤ |lam r - lam t|) :
    (∑ r ∈ S.erase s, δ r / |lam r - lam s| ^ 2) ≤ 4 / δ s := by
  let T := S.erase s
  let g (r : ι) := |lam r - lam s|
  let P := T.filter fun r => lam s ≤ lam r
  let N := T.filter fun r => ¬ lam s ≤ lam r
  have hside (U : Finset ι) (hU : U ⊆ T)
      (hsame : ∀ r ∈ U, ∀ t ∈ U, |g r - g t| = |lam r - lam t|) :
      (∑ r ∈ U, δ r / g r ^ 2) ≤ 1 / (δ s / 2) := by
    apply inverse_square_one_side U g δ (by linarith [hδ s hs])
    · exact fun r hr => hδ r (Finset.mem_of_mem_erase (hU hr))
    · intro r hr
      have he := Finset.mem_erase.mp (hU hr)
      have hr := hgap r he.2 s hs he.1
      have hsr := hgap s hs r he.2 he.1.symm
      rw [abs_sub_comm] at hsr
      change δ s / 2 ≤ |lam r - lam s| - δ r / 2
      linarith
    · intro r hr t ht hne
      have hrS := Finset.mem_of_mem_erase (hU hr)
      have htS := Finset.mem_of_mem_erase (hU ht)
      have hr' := hgap r hrS t htS hne
      have ht' := hgap t htS r hrS hne.symm
      rw [abs_sub_comm (lam t) (lam r)] at ht'
      rw [hsame r hr t ht]
      linarith
  have hp : (∑ r ∈ P, δ r / g r ^ 2) ≤ 1 / (δ s / 2) := by
    apply hside P (Finset.filter_subset _ _)
    intro r hr t ht
    have hr' := (Finset.mem_filter.mp hr).2
    have ht' := (Finset.mem_filter.mp ht).2
    dsimp only [g]
    rw [abs_of_nonneg (sub_nonneg.mpr hr'), abs_of_nonneg (sub_nonneg.mpr ht')]
    congr 1
    ring
  have hn : (∑ r ∈ N, δ r / g r ^ 2) ≤ 1 / (δ s / 2) := by
    apply hside N (Finset.filter_subset _ _)
    intro r hr t ht
    have hr' := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2)
    have ht' := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2)
    dsimp only [g]
    rw [abs_of_nonpos (sub_nonpos.mpr hr'), abs_of_nonpos (sub_nonpos.mpr ht'), abs_sub_comm (lam r)]
    congr 1
    ring
  change (∑ r ∈ T, δ r / g r ^ 2) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not T (fun r => lam s ≤ lam r)]
  refine (add_le_add hp hn).trans_eq ?_
  ring

/-- Montgomery and Vaughan 1974 pages 76 to 77, a real line fourth power bound.
The inverse square bound and the spacing at the center give constant four. -/
theorem weighted_inverse_fourth_gap_bound (S : Finset ι) (lam δ : ι → ℝ) (s : ι) (hs : s ∈ S)
    (hδ : ∀ r ∈ S, 0 < δ r)
    (hgap : ∀ r ∈ S, ∀ t ∈ S, r ≠ t → δ r ≤ |lam r - lam t|) :
    (∑ r ∈ S.erase s, δ r / |lam r - lam s| ^ 4) ≤ 4 / δ s ^ 3 := by
  have hs0 := hδ s hs
  calc
    _ ≤ ∑ r ∈ S.erase s, (δ r / |lam r - lam s| ^ 2) * (1 / δ s ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Finset.mem_erase.mp hr
      have hdist := hgap s hs r hr'.2 hr'.1.symm
      rw [abs_sub_comm] at hdist
      set d := |lam r - lam s| with hd
      have hd0 : 0 < d := hs0.trans_le hdist
      have hp : δ s ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hs0.le hdist _
      have hdiv := one_div_le_one_div_of_le (sq_pos_of_pos hs0) hp
      calc
        δ r / d ^ 4 = (δ r / d ^ 2) * (1 / d ^ 2) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (div_nonneg (hδ r hr'.2).le (sq_nonneg d))
    _ = (∑ r ∈ S.erase s, δ r / |lam r - lam s| ^ 2) * (1 / δ s ^ 2) :=
      by rw [Finset.sum_mul]
    _ ≤ (4 / δ s) * (1 / δ s ^ 2) :=
      mul_le_mul_of_nonneg_right (weighted_inverse_square_gap_bound S lam δ s hs hδ hgap)
        (by positivity)
    _ = _ := by
      field_simp

/-- The absolute inverse gap row is unbounded for unit spaced frequencies.
This is the row that an entrywise absolute estimate would need to bound. -/
theorem absolute_inverse_gap_row_unbounded (C : ℝ) :
    ∃ n : ℕ, C < ∑ r ∈ Finset.Icc 1 n, (|(r : ℝ) - 0|)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp C)
  refine ⟨n, ?_⟩
  have hn' : Real.exp C < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlog := Real.log_lt_log (Real.exp_pos C) hn'
  rw [Real.log_exp] at hlog
  have hh := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    C < ∑ r ∈ Finset.Icc 1 n, (r : ℝ)⁻¹ := hlog.trans_le hh
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg r)]

end LeanLab.BHP1997.Task795

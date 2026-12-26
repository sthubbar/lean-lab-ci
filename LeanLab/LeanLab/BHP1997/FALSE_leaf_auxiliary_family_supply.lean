/-
P0069, pages 24 to 27. FALSE witness for leaf_auxiliary_family_supply of
LeanLab.BHP1997.SPLIT_lower_mean_value_supply. The target statement is refuted
through the established Perron transfer and the zero sifted family. No existing
statement is changed and no sorry is used. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_lower_mean_value_supply

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- Standard real analysis. No constant bounds log x for all large x. -/
private theorem exists_large_log_gt_k7q2 (C X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧ 3 ≤ x ∧ C < Real.log x := by
  refine ⟨max (max X 3) (Real.exp (C + 1)), ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · have h1 : Real.exp (C + 1) ≤ max (max X 3) (Real.exp (C + 1)) := le_max_right _ _
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith

/-- Standard real analysis. A bound u / log x <= C (log x)^(-2) for all large x
is impossible for positive u. -/
private theorem no_log_saving_two_k7q2 {u : ℝ} (hu : 0 < u) (C X : ℝ)
    (h : ∀ x : ℝ, X ≤ x → 3 ≤ x → u / Real.log x ≤ C * Real.log x ^ (-(2 : ℝ))) :
    False := by
  obtain ⟨x, hX, h3, hC⟩ := exists_large_log_gt_k7q2 (max (C / u) 1) X
  have hl1 : 1 < Real.log x := (le_max_right _ _).trans_lt hC
  have hl0 : 0 < Real.log x := by linarith
  have hCu : C / u < Real.log x := (le_max_left _ _).trans_lt hC
  have hb := h x hX h3
  have e : Real.log x ^ (-(2 : ℝ)) = (Real.log x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hl0.le]
    norm_num
  rw [e, div_le_iff₀ hl0] at hb
  have e2 : C * (Real.log x ^ 2)⁻¹ * Real.log x = C / Real.log x := by
    field_simp
  rw [e2, le_div_iff₀ hl0] at hb
  have : C < u * Real.log x := by
    have := (div_lt_iff₀ hu).mp hCu
    linarith
  linarith

/-- FALSE as stated, conditional on the Perron transfer at exponent 1. -/
private theorem leaf_auxiliary_family_supply_false_of_perron_k7q2
    (hP : ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ a : ℝ → ℕ → ℝ,
        (∃ C : ℝ, ∀ x k, |a x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) →
        MeanValue41 ε a → RelativeDistribution ε a) :
    ¬ (type_of% @leaf_auxiliary_family_supply) := by
  intro H
  obtain ⟨η, hη, hP⟩ := hP
  set ε : ℝ := min (η / 2) (1 / 10) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεη : ε < η := (min_le_left _ _).trans_lt (by linarith)
  have hε10 : ε ≤ 1 / 10 := min_le_right _ _
  have hz : ∀ x k, section4SiftedFamily (fun _ _ => (0 : ℝ)) x k = 0 := by
    intro x k
    simp [section4SiftedFamily]
  obtain ⟨b, hb, hm, hd, happ⟩ := H 1 le_rfl ε hε hε10 1 (by norm_num) le_rfl
    (fun _ _ => 0) ⟨0, fun x k => by simp [hz]⟩
  have hr := hP ε hε hεη b hb hm
  have hcd : CharacterDistribution ε 1 (section4SiftedFamily fun _ _ => (0 : ℝ)) :=
    distribution_of_approximation happ (distribution_of_reference hε.le hr hd)
  obtain ⟨C, hC⟩ := hcd 2 (by norm_num)
  refine no_log_saving_two_k7q2 (u := 1 / 2) (by norm_num) C C ?_
  intro x hx h3
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
  have hl0 : (0 : ℝ) < Real.log x := by linarith
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    have := Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2)
    simpa using this
  have hmain := hC x hx 1 le_rfl hq 1 x le_rfl
  have hfil : (leftInterval ε x).filter (fun k : ℕ => (k : ℝ) ≤ x) = leftInterval ε x := by
    apply Finset.filter_true_of_mem
    intro k hk
    have hk2 := (Finset.mem_Ioc.mp hk).2
    exact (Nat.cast_le.mpr hk2).trans (Nat.floor_le hx0.le)
  have hterm : ∀ k ∈ leftInterval ε x,
      ((section4SiftedFamily (fun _ _ => (0 : ℝ)) x k : ℂ) *
        (1 : DirichletCharacter ℂ 1) (k : ZMod 1) -
        Thm2.delta (1 : DirichletCharacter ℂ 1) * (1 : ℝ) / Real.log x) =
      -(((1 / Real.log x : ℝ)) : ℂ) := by
    intro k _
    rw [hz]
    simp [Thm2.delta]
  rw [hfil, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, norm_mul,
    norm_neg, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hmain
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYx : Y ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by linarith : 11 / 20 + ε ≤ 1)
    rwa [Real.rpow_one] at this
  have hfY : Y / 2 ≤ (⌊Y⌋₊ : ℝ) := by
    have h1 : Y - 1 < (⌊Y⌋₊ : ℝ) := Nat.sub_one_lt_floor Y
    have h2 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
      exact_mod_cast Nat.floor_pos.mpr hY1
    linarith
  have hfx : (⌊Y⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.floor_le_floor hYx)
  have hcard : Y / 2 ≤ ((leftInterval ε x).card : ℝ) := by
    rw [leftInterval, Nat.card_Ioc]
    have hle : ⌊x - 2 * Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hle]
    have h1 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have h2 : (⌊x - 2 * Y⌋₊ : ℝ) ≤ max (x - 2 * Y) 0 := by
      rcases le_total 0 (x - 2 * Y) with h | h
      · exact (Nat.floor_le h).trans (le_max_left _ _)
      · rw [Nat.floor_of_nonpos h]
        simp
    rcases max_cases (x - 2 * Y) 0 with ⟨hm1, _⟩ | ⟨hm1, hm2⟩
    · rw [hm1] at h2
      linarith
    · rw [hm1] at h2
      linarith
  have hYpos : 0 < Y := by linarith
  have hlogpow : 0 ≤ Real.log x ^ (-(2 : ℝ)) := Real.rpow_nonneg hl0.le _
  have hstep : Y / 2 * (1 / Real.log x) ≤ C * Y * Real.log x ^ (-(2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hmain
  have : Y * (1 / 2 / Real.log x) ≤ Y * (C * Real.log x ^ (-(2 : ℝ))) := by
    calc Y * (1 / 2 / Real.log x) = Y / 2 * (1 / Real.log x) := by ring
      _ ≤ C * Y * Real.log x ^ (-(2 : ℝ)) := hstep
      _ = Y * (C * Real.log x ^ (-(2 : ℝ))) := by ring
  exact le_of_mul_le_mul_left this hYpos

/-- FALSE as stated: leaf_auxiliary_family_supply. -/
theorem not_leaf_auxiliary_family_supply :
    ¬ (type_of% @leaf_auxiliary_family_supply) :=
  leaf_auxiliary_family_supply_false_of_perron_k7q2 (perron_transfer 1)

end LeanLab.BHP1997.Decomp312a

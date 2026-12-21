/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 7 display 2.47, page 11 Theorem 3.2 part d
and Table 2 on page 13. ROUTE BURST S1 burst-20261127, unit S1-05 p7.
PROVES the HARD leaves endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10 of the high
rows 58, 59, 60 and 150, under new names with identical statements, CONDITIONAL ON the cited
Rosser count published_zero_count only. The proofs are those of p4, p5 and p6 made generic in m,
H and the bound, with the numeric core redone for m from 61 to 64 and half the bound per sign.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.PROOF_power_tail_generic_task4515

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64 Task259 Task399

/-- Numeric core of display 2.47 at U = H - 1 for m from 61 to 64, with half the bound: the Rosser window bound at U is below 1 / H^m. -/
theorem window_numeric_high_S1k {m : ℕ} (hm5 : 61 ≤ m) (hm59 : m ≤ 64) {H : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000) :
    (1 / (2 * π) + countQ (H - 1)) *
        ((1 + (m : ℝ) * Real.log ((H - 1) / (2 * π))) / ((m : ℝ) ^ 2 * (H - 1) ^ m)) +
      2 * countRemainder (H - 1) * (1 / (H - 1) ^ (m + 1)) ≤ 1 / (2 * H ^ m) := by
  set U := H - 1 with hUdef
  have hU0 : (30610000000 - 1 : ℝ) ≤ U := by rcases hH with rfl | rfl <;> norm_num [hUdef]
  have hU1 : U ≤ (3000000000000 - 1 : ℝ) := by rcases hH with rfl | rfl <;> norm_num [hUdef]
  have hUpos : 0 < U := by linarith
  have hpi := Real.pi_gt_d2
  have hpi4 := Real.pi_lt_four
  -- log bounds
  have he := Real.exp_one_gt_d9
  have hlogU : Real.log U < 29 := by
    rw [Real.log_lt_iff_lt_exp hUpos]
    have h1 : (2.7182818283 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 :=
      pow_le_pow_left₀ (by norm_num) he.le 29
    rw [Real.exp_one_pow] at h1
    have h2 : (3000000000000 - 1 : ℝ) < (2.7182818283 : ℝ) ^ 29 := by norm_num
    push_cast at h1
    linarith
  have hlogU1 : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hUpos]
    have := Real.exp_one_lt_d9
    linarith
  have h2pi : 0 < 2 * π := by positivity
  have hℓ1 : 1 ≤ Real.log (U / (2 * π)) := by
    have hq : 0 < U / (2 * π) := by positivity
    rw [Real.le_log_iff_exp_le hq, le_div_iff₀ h2pi]
    have := Real.exp_one_lt_d9
    nlinarith
  have hℓ29 : Real.log (U / (2 * π)) ≤ 29 := by
    have : U / (2 * π) ≤ U := div_le_self hUpos.le (by linarith)
    have := Real.log_le_log (by positivity) this
    linarith
  -- countQ and countRemainder
  have hQ : countQ U ≤ 5 / U := by
    unfold countQ
    rw [div_le_div_iff₀ (by positivity) hUpos]
    have h1 : 0.137 * Real.log U + 0.443 ≤ 5 := by norm_num; linarith
    have h2 : U ≤ U * Real.log U * Real.log (U / (2 * π)) := by
      have : 1 ≤ Real.log U * Real.log (U / (2 * π)) := by nlinarith
      nlinarith
    have h3 : 0 ≤ 0.137 * Real.log U + 0.443 := by positivity
    nlinarith
  have hloglog : Real.log (Real.log U) ≤ 28 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log U)
    linarith
  have hloglog0 : 0 ≤ Real.log (Real.log U) := Real.log_nonneg hlogU1
  have hR : countRemainder U ≤ 18 := by
    unfold countRemainder; norm_num; nlinarith
  have hR0 : 0 ≤ countRemainder U := by unfold countRemainder; positivity
  have hQ0 : 0 ≤ countQ U := by
    unfold countQ
    have : 0 ≤ Real.log (U / (2 * π)) := by linarith
    have : 0 ≤ Real.log U := by linarith
    positivity
  have hinvpi : 1 / (2 * π) ≤ 15916 / 100000 := by
    rw [div_le_div_iff₀ h2pi (by norm_num)]
    have := Real.pi_gt_d4
    nlinarith
  -- the m factor
  have hmR : (61 : ℝ) ≤ m := by exact_mod_cast hm5
  have hfac : (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2) ≤ 48 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set P := U ^ m with hP
  have hP0 : 0 < P := by positivity
  have hHU : H ^ m * (93 / 100) ≤ P := by
    have hHU1 : H = U + 1 := by rw [hUdef]; ring
    have hb : (H / U) ^ m ≤ (H / U) ^ (59 + 5) :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hUpos]; linarith) (hm59.trans (by norm_num : 64 ≤ 59 + 5))
    have hc : (H / U) ^ (59 + 5) ≤ 101 / 100 := by
      rcases hH with rfl | rfl <;> norm_num [hUdef]
    have hd : (H / U) ^ m = H ^ m / P := by rw [div_pow]
    rw [hd, div_le_iff₀ hP0] at hb
    nlinarith
  have hA : (1 / (2 * π) + countQ U) * ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * P))
      ≤ (15916 / 100000 + 5 / U) * (48 / 100) / P := by
    rw [show (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * P) =
      ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2)) / P by field_simp]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hP0.le
    apply mul_le_mul (by linarith) hfac _ (by positivity)
    apply div_nonneg _ (by positivity)
    nlinarith
  have hB : 2 * countRemainder U * (1 / U ^ (m + 1)) ≤ 36 / U / P := by
    rw [pow_succ, ← hP]
    rw [show 2 * countRemainder U * (1 / (P * U)) = 2 * countRemainder U / U / P by
      field_simp]
    apply div_le_div_of_nonneg_right _ hP0.le
    apply div_le_div_of_nonneg_right _ hUpos.le
    linarith
  have hsmall : (15916 / 100000 + 5 / U) * (48 / 100) + 36 / U ≤ 46 / 100 := by
    have h1 : 5 / U ≤ 5 / (30610000000 - 1) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hU0
    have h2 : 36 / U ≤ 36 / (30610000000 - 1) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hU0
    norm_num at h1 h2 ⊢
    linarith
  have hfin : (15916 / 100000 + 5 / U) * (48 / 100) / P + 36 / U / P ≤ 1 / (2 * H ^ m) := by
    have hH0 : 0 < H := by linarith
    have hHm : 0 < 2 * H ^ m := by positivity
    rw [← add_div, div_le_div_iff₀ hP0 hHm]
    nlinarith
  linarith

/-- The proof of endpoint_power_window_proved_S1k with the numeric bound as a hypothesis. -/
theorem power_window_generic_S1k_dup {m : ℕ} (hm0 : 0 < m) {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000) {V : ℝ} (hV : H ≤ V)
    (hN : (1 / (2 * π) + countQ (H - 1)) *
        ((1 + (m : ℝ) * Real.log ((H - 1) / (2 * π))) / ((m : ℝ) ^ 2 * (H - 1) ^ m)) +
      2 * countRemainder (H - 1) * (1 / (H - 1) ^ (m + 1)) ≤ C) :
    positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C := by
  classical
  have hH1 : (30610000000 : ℝ) ≤ H := by rcases hH with rfl | rfl <;> norm_num
  set U := H - 1 with hUdef
  have hU : (1132491 : ℝ) ≤ U := by linarith
  have hU0 : (0 : ℝ) < U := by linarith
  have hUV : U ≤ V := by linarith
  -- step A: the window [H, V) lies in (U, V]
  have hA : positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤
      positiveZeroSum (fun z => if U < z.im ∧ z.im ≤ V then 1 / z.im ^ (m + 1) else 0) := by
    rw [positiveZeroSum_eq_finite (V + 1) _ ?_, positiveZeroSum_eq_finite (V + 1) _ ?_]
    · apply Finset.sum_le_sum
      intro ρ hρ
      obtain ⟨hp, _⟩ := mem_positiveZerosBelow.mp hρ
      have hmult : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left _ hmult
      by_cases h : H ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < V
      · have h' : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V := ⟨by linarith [h.1], h.2.le⟩
        rw [if_pos h, if_pos h']
      · rw [if_neg h]
        split_ifs
        · positivity
        · exact le_rfl
    · intro ρ hρ
      have : ¬ ((ρ : ℂ).im ≤ V) := by linarith
      simp [this]
    · intro ρ hρ
      have : ¬ ((ρ : ℂ).im < V) := by linarith
      simp [this]
  -- step B: the Rosser window bound on (U, V]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ (m + 1)) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 1)
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hcont' : ContinuousOn (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2)) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (m + 2)
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2)) volume U V :=
    hcont'.intervalIntegrable_of_Icc hUV
  have hderiv : ∀ t ∈ Icc U V,
      HasDerivAt (fun t : ℝ => 1 / t ^ (m + 1)) (-((m : ℝ) + 1) / t ^ (m + 2)) t :=
    fun t ht => reciprocal_power_derivative m (hU0.trans_le ht.1)
  have hnn : ∀ t ∈ Icc U V, 0 ≤ 1 / t ^ (m + 1) := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    positivity
  have hnp : ∀ t ∈ Icc U V, -((m : ℝ) + 1) / t ^ (m + 2) ≤ 0 := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    have h2 : (0 : ℝ) < t ^ (m + 2) := by positivity
    have h3 : (-((m : ℝ) + 1)) ≤ 0 := by
      have : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
    exact div_nonpos_of_nonpos_of_nonneg h3 h2.le
  have hB := rosser_window_bound_S1k (U := U) (V := V)
    (φ := fun t : ℝ => 1 / t ^ (m + 1)) (φ' := fun t : ℝ => -((m : ℝ) + 1) / t ^ (m + 2))
    hU hUV hcont hderiv hi hnn hnp published_zero_count
  -- step C: the closed form integral, dropping the nonpositive upper end term
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hint : (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) ≤
      (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m) := by
    have h := integral_log_div_power_S1k hm0 h2pi hU0 hUV
    have he : (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) =
        ∫ t in U..V, Real.log (t / (2 * π)) / t ^ (m + 1) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [mul_one_div]
    rw [he, h]
    have hV0 : 0 < V := by linarith
    have hlogV : 0 ≤ Real.log (V / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ h2pi]
      have := Real.pi_lt_four
      linarith
    have : 0 ≤ (1 + (m : ℝ) * Real.log (V / (2 * π))) / ((m : ℝ) ^ 2 * V ^ m) := by positivity
    linarith
  have hQ0 : 0 ≤ 1 / (2 * π) + countQ U := by
    have hlU : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have hlq : 0 ≤ Real.log (U / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ h2pi]
      have := Real.pi_lt_four
      linarith
    have : 0 ≤ countQ U := by unfold countQ; positivity
    positivity
  calc positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0)
      ≤ positiveZeroSum (fun z => if U < z.im ∧ z.im ≤ V then 1 / z.im ^ (m + 1) else 0) := hA
    _ ≤ (1 / (2 * π) + countQ U) * (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ (m + 1))) +
        2 * countRemainder U * (1 / U ^ (m + 1)) := hB
    _ ≤ (1 / (2 * π) + countQ U) *
          ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m)) +
        2 * countRemainder U * (1 / U ^ (m + 1)) := by
        gcongr
    _ ≤ C := hN

/-- The proof of endpoint_power_tail_pos_split_S1k with the window bound as a hypothesis. -/
theorem power_tail_pos_generic_S1k_dup {m : ℕ} {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000)
    (hwin : ∀ V : ℝ, H ≤ V →
      positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (m + 1) else 0) ≤ C)
    (t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      C := by
  classical
  have hH0 : 0 < H := by rcases hH with rfl | rfl <;> norm_num
  set V : ℝ := H + 1 + ∑ ρ ∈ t, |ρ.1.im| with hVdef
  have hsum0 : 0 ≤ ∑ ρ ∈ t, |ρ.1.im| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hHV : H ≤ V := by linarith
  have hlt : ∀ ρ ∈ t, ρ.1.im < V := by
    intro ρ hρ
    have h1 : |ρ.1.im| ≤ ∑ ρ ∈ t, |ρ.1.im| :=
      Finset.single_le_sum (f := fun ρ => |ρ.1.im|) (fun _ _ => abs_nonneg _) hρ
    have h2 := le_abs_self ρ.1.im
    linarith
  set g := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) with hg
  have hsub : t.filter (fun ρ => H < ρ.1.im) ⊆
      (positiveZerosBelow V).filter (fun ρ => H ≤ (ρ : ℂ).im) := by
    intro ρ hρ
    obtain ⟨hmem, hH'⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr ⟨mem_positiveZerosBelow.mpr ⟨by linarith, hlt ρ hmem⟩, hH'.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := g) (fun ρ _ _ => by simp only [hg]; positivity)
  refine hle.trans (le_of_eq_of_le ?_ (hwin V hHV))
  rw [positiveZeroSum_eq_finite V _ ?_, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨hp, hv⟩ := mem_positiveZerosBelow.mp hρ
    by_cases hHρ : H ≤ (ρ : ℂ).im
    · simp only [hg, hHρ, hv, and_self, if_true, abs_of_pos hp]
      ring
    · simp [hHρ]
  · intro ρ hρ
    have : ¬ (ρ : ℂ).im < V := not_lt.mpr hρ
    simp [this]

/-- The proof of endpoint_power_tail_low_split_S1k with the one sign bound as a hypothesis. -/
theorem power_tail_both_generic_S1k_dup {m : ℕ} {H C : ℝ}
    (hH : H = 30610000000 ∨ H = 3000000000000)
    (hone : ∀ t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ∑ ρ ∈ t.filter (fun ρ => H < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤ C)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) ≤
      2 * C := by
  have hH0 : 0 ≤ H := by rcases hH with rfl | rfl <;> norm_num
  set f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1) with hf
  set u := s.filter (fun ρ => ¬ |ρ.1.im| ≤ H) with hu
  rw [← Finset.sum_filter_add_sum_filter_not u (fun ρ => H < ρ.1.im)]
  have hpos : u.filter (fun ρ => H < ρ.1.im) = s.filter (fun ρ => H < ρ.1.im) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [abs_of_pos (by linarith)]
      linarith
  have hneg : u.filter (fun ρ => ¬ H < ρ.1.im) = s.filter (fun ρ => ρ.1.im < -H) := by
    rw [hu, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h1, h2⟩
      push_neg at h1 h2
      rcases le_or_gt 0 ρ.1.im with h0 | h0
      · rw [abs_of_nonneg h0] at h1; linarith
      · rw [abs_of_neg h0] at h1; linarith
    · intro h
      refine ⟨?_, by linarith⟩
      rw [abs_of_neg (by linarith)]
      linarith
  rw [hpos, hneg]
  have h1 := hone s
  set t := (s.filter (fun ρ => ρ.1.im < -H)).image stripZeroConjS1k with ht
  have hsum : ∑ ρ ∈ s.filter (fun ρ => ρ.1.im < -H), f ρ = ∑ ρ ∈ t, f ρ := by
    rw [ht, Finset.sum_image (fun a _ b _ hab => stripZeroConjS1k_injective hab)]
    apply Finset.sum_congr rfl
    intro ρ _
    have hne : (ρ : ℂ) ≠ 1 := by
      intro h1; have := ρ.2.2.2; rw [h1] at this; norm_num at this
    simp only [hf, stripZeroConjS1k, Complex.conj_im, abs_neg]
    rw [analyticOrderNatAt_zeta_conj_S1k hne]
  have htf : t.filter (fun ρ => H < ρ.1.im) = t := by
    apply Finset.filter_true_of_mem
    intro ρ hρ
    rw [ht, Finset.mem_image] at hρ
    obtain ⟨a, ha, rfl⟩ := hρ
    have := (Finset.mem_filter.mp ha).2
    simp only [stripZeroConjS1k, Complex.conj_im]
    linarith
  have h2 := hone t
  rw [htf] at h2
  rw [hsum]
  have e : (2 : ℝ) * C = C + C := by ring
  rw [e]
  exact add_le_add h1 h2

/-- The m of the four rows of log index at least 58 is 61 or 64. -/
theorem row_m_high_S1k : ∀ r ∈ tableTwo, 58 ≤ r.logIndex → 61 ≤ r.m ∧ r.m ≤ 64 := by
  decide +kernel

/-- Both signs at height H for rows 58 to 150, from the window form with half the bound. -/
theorem high_power_tail_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / H ^ r.m := by
  obtain ⟨h61, h64⟩ := row_m_high_S1k r hr hhigh
  have hm0 : 0 < r.m := by omega
  have h := power_tail_both_generic_S1k_dup (m := r.m) (C := 1 / (2 * H ^ r.m)) hH
    (fun t => power_tail_pos_generic_S1k_dup hH
      (fun V hV => power_window_generic_S1k_dup hm0 hH hV (window_numeric_high_S1k h61 h64 hH)) t) s
  have hH0 : 0 < H := by rcases hH with rfl | rfl <;> norm_num
  have e : 2 * (1 / (2 * H ^ r.m)) = 1 / H ^ r.m := by
    have : H ^ r.m ≠ 0 := pow_ne_zero _ hH0.ne'
    field_simp
  linarith

/-- PROVED form of the LEAF endpoint_mid_power_tail_S10 of
SPLIT_endpoint_mid_height_zero_sum_high.lean, page 7 display 2.47 at H = 3.061e10 for both signs
and rows 58, 59, 60 and 150, with the identical statement. CONDITIONAL ON the cited Rosser count
published_zero_count only. -/
theorem endpoint_mid_power_tail_S10_proved_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / (30610000000 : ℝ) ^ r.m :=
  high_power_tail_S1k hr hhigh (Or.inl rfl) s

/-- PROVED form of the LEAF endpoint_top_power_tail_S10 of
SPLIT_endpoint_top_height_zero_tail_high.lean, page 7 display 2.47 at H = 3e12 for both signs and
rows 58, 59, 60 and 150, with the identical statement. CONDITIONAL ON the cited Rosser count
published_zero_count only. -/
theorem endpoint_top_power_tail_S10_proved_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / (3000000000000 : ℝ) ^ r.m :=
  high_power_tail_S1k hr hhigh (Or.inr rfl) s

#print axioms window_numeric_high_S1k
#print axioms power_window_generic_S1k_dup
#print axioms power_tail_pos_generic_S1k_dup
#print axioms power_tail_both_generic_S1k_dup
#print axioms row_m_high_S1k
#print axioms high_power_tail_S1k
#print axioms endpoint_mid_power_tail_S10_proved_S1k
#print axioms endpoint_top_power_tail_S10_proved_S1k

end LeanLab.KadiriLumley2014.Task92

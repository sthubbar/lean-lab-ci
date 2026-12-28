import LeanLab.BhowmikGrimmelt2026.SPLIT_minor_bare_multi525
import LeanLab.BhowmikGrimmelt2026.SPLIT_minor_bare_multi_denominator451


namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## Helper lemmas for a Lean-checked refutation of `nonprime_defect_log5_525` -/

/-- The additive exponential has modulus one. -/
private theorem norm_ee_z4m7 (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

/-- Multiplication of the additive exponential adds its real arguments (symmetry form). -/
private theorem ee_add_z4m7 (x y : ℝ) : ee (x + y) = ee x * ee y :=
  (ee_mul x y).symm

/-- On the unit major arc, a bounded phase correction has real part at least one half. -/
private theorem major_one_phase_re_ge_z4m7 {X : ℝ} (hX : 2 ≤ X) {j : ℤ}
    (hj : |(j : ℝ)| ≤ X / 8) {α : ℝ} (hα : MajorArc X 1 α) :
    1 / 2 ≤ (ee ((j : ℝ) * α)).re := by
  obtain ⟨q, hq1, hq2, a, _, ha⟩ := hα
  have hq : q = 1 := by
    have : q ≤ 1 := by exact_mod_cast hq2
    omega
  subst q
  have hαa : |α - (a : ℝ)| ≤ 1 / X := by simpa using ha
  have hXpos : 0 < X := by linarith
  have hsmall : |(j : ℝ) * (α - a)| ≤ 1 / 8 := by
    rw [abs_mul]
    calc
      _ ≤ (X / 8) * (1 / X) := mul_le_mul hj hαa (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  let t := (j : ℝ) * (α - a)
  have hphase : |2 * Real.pi * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ (2 * Real.pi) * (1 / 8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ 1 := by linarith [Real.pi_lt_four]
  have hsq : (2 * Real.pi * t) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hphase 2
  have hperiod : ee ((j * a : ℤ) : ℝ) = 1 := by
    simpa using ee_int (j * a)
  rw [show (j : ℝ) * α = t + ((j * a : ℤ) : ℝ) by dsimp [t]; push_cast; ring,
    ← ee_mul, hperiod, mul_one]
  have hre : (ee t).re = Real.cos (2 * Real.pi * t) := by
    simp [ee, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  rw [hre]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t)]

/-- If every pair of frequencies stays within the aligned range of the unit major arc,
the minor arc integral of the negative product against the phase has size at least the
square of the total mass divided by twice the scale. -/
private theorem unit_major_mask_lower_z4m7 (s t : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) {X : ℝ} (hX : 2 ≤ X) (N : ℕ)
    (hfreq : ∀ n ∈ s, ∀ k ∈ t, n + k ≠ N ∧ |(((n : ℤ) + k - N : ℤ) : ℝ)| ≤ X / 8) :
    (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / (2 * X) ≤
      ‖∫ α in (0 : ℝ)..1, if MajorArc X 1 α then 0 else
          -(∑ n ∈ s, (w n : ℂ) * ee ((n : ℝ) * α)) *
            (∑ n ∈ t, (w n : ℂ) * ee ((n : ℝ) * α)) * ee (-(N * α))‖ := by
  classical
  let P (u : Finset ℕ) (α : ℝ) : ℂ := ∑ n ∈ u, (w n : ℂ) * ee ((n : ℝ) * α)
  let J : ℝ → ℂ := fun α => P s α * P t α * ee (-(N * α))
  let S : Set ℝ := {α | MajorArc X 1 α}
  let H : ℝ → ℂ := S.indicator J
  let C : ℝ := (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / 2
  have hnonneg (u : Finset ℕ) : 0 ≤ ∑ n ∈ u, w n := Finset.sum_nonneg (fun n _ => hw n)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (hnonneg s) (hnonneg t)) (by norm_num)
  have hXpos : 0 < X := by linarith
  have hS : MeasurableSet S := measurableSet_majorArc84 X 1
  have hP (u : Finset ℕ) : Continuous (P u) := continuous_finsetSum _ fun n _ =>
    continuous_const.mul (ee_contDiff.continuous.comp (continuous_const.mul continuous_id))
  have hJ : Continuous J := ((hP s).mul (hP t)).mul
    (ee_contDiff.continuous.comp (continuous_const.mul continuous_id).neg)
  have hiJ : IntervalIntegrable J volume 0 1 := hJ.intervalIntegrable 0 1
  have hiH : IntervalIntegrable H volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hJ.integrableOn_Ioc.indicator hS
  have hexpand (α : ℝ) : J α = ∑ n ∈ s, ∑ k ∈ t,
      (w n * w k : ℝ) * ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α) := by
    simp only [J, P]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    calc
      _ = (w n * w k : ℂ) * ((ee ((n : ℝ) * α) * ee ((k : ℝ) * α)) * ee (-(N * α))) := by ring
      _ = _ := by
        rw [ee_mul, ee_mul]
        congr 2
        ring
  have hzero : (∫ α in (0 : ℝ)..1, J α) = 0 := by
    let F (n k : ℕ) (α : ℝ) : ℂ :=
      (w n * w k : ℝ) * ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α)
    have hF (n k : ℕ) : Continuous (F n k) := continuous_const.mul
      (ee_contDiff.continuous.comp (continuous_const.mul continuous_id))
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (s := s)
      (f := fun n α => ∑ k ∈ t, F n k α)
      (fun n _ => (continuous_finsetSum _ fun k _ => hF n k).intervalIntegrable 0 1)]
    apply Finset.sum_eq_zero
    intro n hn
    rw [intervalIntegral.integral_finsetSum (s := t) (f := fun k α => F n k α)
      (fun k _ => (hF n k).intervalIntegrable 0 1)]
    apply Finset.sum_eq_zero
    intro k hk
    have hj : (n : ℤ) + k - N ≠ 0 := by
      have hne := (hfreq n hn k hk).1
      omega
    unfold F
    rw [intervalIntegral.integral_const_mul, integral_ee_int,
      ite_eq_right hj, mul_zero]
  have hJre (α : ℝ) (hα : α ∈ S) : C ≤ (J α).re := by
    rw [hexpand]
    change C ≤ Complex.reCLM (∑ n ∈ s, ∑ k ∈ t,
      (w n * w k : ℝ) * ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α))
    simp only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [C]
    calc
      _ = ∑ n ∈ s, ∑ k ∈ t, (w n * w k) * (1 / 2 : ℝ) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (major_one_phase_re_ge_z4m7 hX (hfreq n hn k hk).2 hα)
          (mul_nonneg (hw n) (hw k))
  have hr (α : ℝ) (hα : α ∈ Set.Icc 0 1) :
      ({x : ℝ | x ≤ 1 / X} : Set ℝ).indicator (fun _ => C) α ≤ (H α).re := by
    by_cases ha : α ≤ 1 / X
    · have hmaj : α ∈ S := by
        refine ⟨1, le_rfl, by norm_num, 0, by simp, ?_⟩
        simpa [abs_of_nonneg hα.1] using ha
      rw [Set.indicator_of_mem (show α ∈ {x : ℝ | x ≤ 1 / X} from ha)]
      simpa [H, Set.indicator_of_mem hmaj] using hJre α hmaj
    · rw [Set.indicator_of_notMem (show α ∉ {x : ℝ | x ≤ 1 / X} from ha)]
      by_cases hsα : α ∈ S
      · exact hC.trans (by simpa [H, hsα] using hJre α hsα)
      · simp [H, hsα]
  have hiR : IntervalIntegrable (fun α => (H α).re) volume 0 1 :=
    ⟨hiH.1.re, hiH.2.re⟩
  have hiC : IntervalIntegrable
      (({x : ℝ | x ≤ 1 / X} : Set ℝ).indicator (fun _ => C)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact continuous_const.integrableOn_Ioc.indicator measurableSet_Iic
  have hI := intervalIntegral.integral_mono_on zero_le_one hiC hiR hr
  have hsingle : 1 / X ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ hXpos).mpr (by linarith)⟩
  have hRe : (∫ α in (0 : ℝ)..1, (H α).re) = (∫ α in (0 : ℝ)..1, H α).re :=
    Complex.reCLM.intervalIntegral_comp_comm hiH
  rw [intervalIntegral.integral_indicator hsingle, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, hRe] at hI
  have hwhole : (∫ α in (0 : ℝ)..1,
      if MajorArc X 1 α then 0 else -P s α * P t α * ee (-(N * α))) = ∫ α in (0 : ℝ)..1, H α := by
    calc
      _ = ∫ α in (0 : ℝ)..1, H α - J α := by
        apply intervalIntegral.integral_congr
        intro α _
        by_cases hα : MajorArc X 1 α
        · have hαS : α ∈ S := hα
          simp [H, Set.indicator_of_mem hαS, hα]
        · have hαS : α ∉ S := hα
          simp [H, Set.indicator_of_notMem hαS, hα, J, neg_mul]
      _ = _ := by rw [intervalIntegral.integral_sub hiH hiJ, hzero, sub_zero]
  rw [hwhole]
  have hstart : (∑ n ∈ s, w n) * (∑ n ∈ t, w n) / (2 * X) = 1 / X * C := by
    dsimp [C]
    field_simp
  rw [hstart]
  exact hI.trans (Complex.re_le_norm _)

/-- A reduced prime-over-integer fraction determines its numerator and denominator. -/
private theorem ratio_eq_of_div_eq_z4m7 {p1 p2 N1 N2 : ℕ}
    (hp1 : p1.Prime) (hN1pos : 0 < N1) (hN1p : N1 < p1)
    (hp2 : p2.Prime) (hN2pos : 0 < N2) (hN2p : N2 < p2)
    (h : (p1 : ℝ) / (N1 : ℝ) = (p2 : ℝ) / (N2 : ℝ)) :
    p1 = p2 ∧ N1 = N2 := by
  have hN1R : (N1 : ℝ) ≠ 0 := by exact_mod_cast hN1pos.ne'
  have hN2R : (N2 : ℝ) ≠ 0 := by exact_mod_cast hN2pos.ne'
  have hcross : (p1 : ℝ) * (N2 : ℝ) = (p2 : ℝ) * (N1 : ℝ) := by
    rw [div_eq_div_iff hN1R hN2R] at h
    exact h
  have hnat : p1 * N2 = p2 * N1 := by exact_mod_cast hcross
  by_cases hp : p1 = p2
  · subst p2
    have hcancel : N2 = N1 := by
      have hpos : 0 < p1 := hp1.pos
      exact Nat.eq_of_mul_eq_mul_left hpos hnat
    exact ⟨rfl, hcancel.symm⟩
  · exfalso
    have hdvd : p1 ∣ p2 * N1 := ⟨N2, hnat.symm⟩
    rcases hp1.dvd_mul.mp hdvd with h12 | h1N
    · have hprime := (Nat.dvd_prime hp2).mp h12
      rcases hprime with h1 | h12'
      · exact hp1.ne_one h1
      · exact hp h12'
    · have hle : p1 ≤ N1 := Nat.le_of_dvd hN1pos h1N
      omega


/-- The odd integers in `{1, ..., 2k}` are exactly the numbers `2 i + 1` for `i < k`. -/
private theorem card_odd_Icc_z4m7 (k : ℕ) :
    ((Finset.Icc 1 (2 * k)).filter (fun N => N % 2 = 1)).card = k := by
  have himg : (Finset.Icc 1 (2 * k)).filter (fun N => N % 2 = 1) =
      (Finset.range k).image (fun i : ℕ => 2 * i + 1) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hodd⟩
      refine ⟨(N - 1) / 2, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      constructor
      · constructor <;> omega
      · omega
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b h
    dsimp only at h
    omega

/-! ## Refutation of the defect leaf without a support condition -/

/-- FALSE: `nonprime_defect_log5_525` as stated, with only a bound on the smoothing,
fails. The smoothing is one up to `2^216` and zero above, so the prime sum over all
primes up to `X = 2^220` retains primes beyond every cutoff `N`. The minor arc
integral at each odd cutoff `N` up to `2^214` is bounded below on the unit major arc,
giving a total of order `X^3`, while the right hand side grows like `X^(13/5)`.
This theorem is the Lean-checked negation of the leaf. -/
theorem not_nonprime_defect_log5_525 :
    ¬ (type_of% @nonprime_defect_log5_525) := by
  intro h
  generalize hYdef : (2 ^ 216 : ℕ) = Y
  generalize hXdef : (16 * Y : ℕ) = X
  let Good : ℝ → Prop := fun x =>
    ∃ N p : ℕ, N ≤ Y / 4 ∧ N % 2 = 1 ∧ p.Prime ∧ N < p ∧ p ≤ Y ∧ p ≠ 2 ∧
      x = (p : ℝ) / (N : ℝ)
  let ϕ : ℝ → ℝ := fun x => if Good x then 1 else 0
  have hYcast : (Y : ℝ) = (2 : ℝ) ^ (216 : ℕ) := by
    rw [← hYdef]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  have hXcast : (X : ℝ) = (2 : ℝ) ^ (220 : ℕ) := by
    rw [← hXdef]
    push_cast
    rw [hYcast]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← pow_add]
  have hXbig : 2 ≤ X := by
    rw [← hXdef, ← hYdef]
    norm_num
  have hYX : Y ≤ X := by
    rw [← hXdef]
    omega
  have hYdiv : Y / 4 = 2 ^ 214 := by
    rw [← hYdef, show (216 : ℕ) = 214 + 2 by norm_num, pow_add]
    norm_num
  have hYdivR : ((Y / 4 : ℕ) : ℝ) = (Y : ℝ) / 4 := by
    rw [hYdiv, hYcast, show (216 : ℕ) = 214 + 2 by norm_num, pow_add]
    norm_num
  have h214 : (2 : ℕ) ^ 214 = 2 * (2 : ℕ) ^ 213 := by
    rw [show (214 : ℕ) = 213 + 1 by norm_num, pow_succ]
    ring
  have hphi : ∀ x, |ϕ x| ≤ 1 := by
    intro x
    dsimp [ϕ]
    split_ifs <;> norm_num
  have hGood_imp_gt_one : ∀ {x : ℝ}, Good x → 1 < x := by
    intro x hx
    rcases hx with ⟨N, p, hNle, hNodd, hp, hNp, hpY, hp2, rfl⟩
    have hNpos : 0 < N := by omega
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    rw [one_lt_div hNposR]
    exact_mod_cast hNp
  have hphi_zero_le : ∀ {x : ℝ}, x ≤ 1 → ϕ x = 0 := by
    intro x hx
    dsimp [ϕ]
    have hng : ¬ Good x := fun hg => not_lt_of_ge hx (hGood_imp_gt_one hg)
    simp only [if_neg hng]
  have hphi_one : ∀ {N p : ℕ}, N ≤ Y / 4 → N % 2 = 1 → p.Prime → N < p → p ≤ Y → p ≠ 2 →
      ϕ ((p : ℝ) / (N : ℝ)) = 1 := by
    intro N p hNle hNodd hp hNp hpY hp2
    dsimp [ϕ]
    have hg : Good ((p : ℝ) / (N : ℝ)) :=
      ⟨N, p, hNle, hNodd, hp, hNp, hpY, hp2, rfl⟩
    simp only [if_pos hg]
  have hphi_zero_other : ∀ {N p : ℕ}, 1 ≤ N → N ≤ Y / 4 → N % 2 = 1 → p.Prime →
      ¬ (N < p ∧ p ≤ Y ∧ p ≠ 2) → ϕ ((p : ℝ) / (N : ℝ)) = 0 := by
    intro N p hN1 hNle hNodd hp hnot
    by_cases hpNle : p ≤ N
    · have hNpos : 0 < N := by omega
      have hle : (p : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hNpos)]
        exact_mod_cast hpNle
      exact hphi_zero_le hle
    · have hNp : N < p := by omega
      dsimp [ϕ]
      have hnotgood : ¬ Good ((p : ℝ) / (N : ℝ)) := by
        intro hg
        rcases hg with ⟨N', p', hN'le, hN'odd, hp', hN'p', hp'Y, hp'2, heq⟩
        have hN'pos : 0 < N' := by omega
        have hNpos : 0 < N := by omega
        have huniq := ratio_eq_of_div_eq_z4m7 hp' hN'pos hN'p' hp hNpos hNp heq.symm
        rcases huniq with ⟨hpEq, hNEq⟩
        subst p'
        subst N'
        exact hnot ⟨hNp, hp'Y, hp'2⟩
      simp only [if_neg hnotgood]
  -- instantiate the false leaf at phi, M = 1, X = 2^220, theta = 0
  have hspec := h (ϕ := ϕ) (M := 1) (by norm_num : (0 : ℝ) ≤ 1) hphi (X := X) hXbig (0 : ℝ)
  let coeff (N : ℕ) : ℂ :=
    ∫ α in (0 : ℝ)..1,
      if MajorArc (X : ℝ) 1 α then 0 else
        (Sphi ϕ N α ^ 2 -
          (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
          ee (-(N * α))
  have hspec_coeff : ∑ N ∈ Finset.Icc 1 X, ‖coeff N‖ ^ 2 ≤
      192 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log (X : ℝ) ^ 5 := by
    have hpowzero : ((X : ℝ) ^ (0 : ℝ)) = 1 := Real.rpow_zero _
    have hterm_eq : ∀ N : ℕ,
        (∫ α in (0 : ℝ)..1,
          if MajorArc (X : ℝ) ((X : ℝ) ^ (0 : ℝ)) α then 0 else
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α))) = coeff N := by
      intro N
      apply intervalIntegral.integral_congr
      intro α _
      rw [hpowzero]
    simp_rw [hterm_eq] at hspec
    simpa only [one_pow, mul_one] using hspec
  -- lower bound for one admissible cutoff N
  have hterm_lower : ∀ N : ℕ, N ≤ Y / 4 → N % 2 = 1 →
      (Y : ℝ) / 512 ≤ ‖coeff N‖ := by
    intro N hNle hNodd
    have hN1 : 1 ≤ N := by omega
    have hNpos : 0 < N := by omega
    let sN : Finset ℕ := (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ N < p ∧ p ≠ 2 ∧ p ≤ Y)
    have hSphi_zero : ∀ α : ℝ, Sphi ϕ N α = 0 := by
      intro α
      unfold Sphi
      apply Finset.sum_eq_zero
      intro n hn
      have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hle : (n : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNposR]
        exact_mod_cast hnle
      have hphi0 := hphi_zero_le hle
      simp [hphi0]
    have hprime_eq : ∀ α : ℝ,
        (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) =
          ∑ p ∈ sN, (vonMangoldt p : ℂ) * ee ((p : ℝ) * α) := by
      intro α
      have hsubset : sN ⊆ (Finset.range (X + 1)).filter (fun n => n.Prime) := by
        intro p hp
        simp only [sN, Finset.mem_filter, Finset.mem_range] at hp ⊢
        rcases hp with ⟨hpr, hpprime, hNp, hp2, hpY⟩
        exact ⟨Nat.lt_succ_of_le (le_trans hpY hYX), hpprime⟩
      have hzero : ∀ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime), n ∉ sN →
          ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n) = 0 := by
        intro n hn hns
        have hnp : n.Prime := (Finset.mem_filter.mp hn).2
        have hnot : ¬ (N < n ∧ n ≤ Y ∧ n ≠ 2) := by
          intro hcon
          apply hns
          simp only [sN, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (le_trans hcon.2.1 hYX), hnp, hcon.1, hcon.2.2, hcon.2.1⟩
        have hphi0 := hphi_zero_other hN1 hNle hNodd hnp hnot
        simp [hphi0]
      calc
        (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n))
            = ∑ p ∈ sN, ((vonMangoldt p * ϕ (p / N) : ℝ) : ℂ) * ee (α * p) := by
              exact (Finset.sum_subset hsubset hzero).symm
        _ = ∑ p ∈ sN, (vonMangoldt p : ℂ) * ee ((p : ℝ) * α) := by
              apply Finset.sum_congr rfl
              intro p hp
              simp only [sN, Finset.mem_filter, Finset.mem_range] at hp
              rcases hp with ⟨hpr, hpprime, hNp, hp2, hpY⟩
              have hphi1 := hphi_one hNle hNodd hpprime hNp hpY hp2
              rw [hphi1, mul_one]
              congr 1
              rw [mul_comm (α : ℝ) (p : ℝ)]
    have hcoeff_eq : coeff N =
        ∫ α in (0 : ℝ)..1,
          if MajorArc (X : ℝ) 1 α then 0 else
            - (∑ p ∈ sN, (vonMangoldt p : ℂ) * ee ((p : ℝ) * α)) *
              (∑ p ∈ sN, (vonMangoldt p : ℂ) * ee ((p : ℝ) * α)) * ee (-(N * α)) := by
      unfold coeff
      apply intervalIntegral.integral_congr
      intro α _
      have hS := hSphi_zero α
      have hP := hprime_eq α
      by_cases hm : MajorArc (X : ℝ) 1 α
      · simp [hm]
      · have hl : ¬ MajorArc (X : ℝ) 1 α := hm
        simp only [if_neg hl]
        rw [hS, hP]
        ring
    -- compare the prime mass with theta(Y) - theta(N)
    let tN : Finset ℕ := Y.primesLE.filter (fun p => N < p ∧ p ≠ 2)
    have hidx : sN = tN := by
      ext p
      simp only [sN, tN, Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
      constructor
      · rintro ⟨hlt, hp, hNp, hp2, hpY⟩
        exact ⟨⟨hpY, hp⟩, hNp, hp2⟩
      · rintro ⟨⟨hpY, hp⟩, hNp, hp2⟩
        exact ⟨Nat.lt_succ_of_le (le_trans hpY hYX), hp, hNp, hp2, hpY⟩
    have hsum_log : ∑ p ∈ sN, vonMangoldt p = ∑ p ∈ tN, Real.log (p : ℝ) := by
      rw [hidx]
      apply Finset.sum_congr rfl
      intro p hp
      have hpprime : p.Prime := (Nat.mem_primesLE.mp ((Finset.mem_filter.mp hp).1)).2
      exact vonMangoldt_apply_prime hpprime
    have hthetaN_le : Chebyshev.theta (N : ℝ) ≤ (Real.log 2 / 2) * (Y : ℝ) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg N)
      have h2 : (N : ℝ) ≤ (Y : ℝ) / 4 := by
        rw [← hYdivR]
        exact_mod_cast hNle
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hlogpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) := h1
        _ = (2 * Real.log 2) * (N : ℝ) := by rw [hlog4]
        _ ≤ (2 * Real.log 2) * ((Y : ℝ) / 4) := by
              exact mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (Real.log 2 / 2) * (Y : ℝ) := by ring
    have hthetaY_ge : (Y : ℝ) * Real.log 2 - (2 : ℝ) ^ (118 : ℕ) ≤
        Chebyshev.theta (Y : ℝ) := by
      have hge := Chebyshev.theta_ge Y
      have hlogY1 : Real.log ((Y : ℝ) + 1) ≤ 217 := by
        have hYp : ((Y : ℝ) + 1) ≤ (2 : ℝ) ^ (217 : ℕ) := by
          rw [hYcast]
          norm_num only [Nat.cast_pow, Nat.cast_ofNat]
        have hpos : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
        calc Real.log ((Y : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (217 : ℕ)) :=
              Real.log_le_log hpos hYp
          _ = 217 * Real.log 2 := by rw [Real.log_pow]; norm_num
          _ ≤ 217 := by
              have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              nlinarith
      have hlogY : Real.log (Y : ℝ) ≤ 216 := by
        calc Real.log (Y : ℝ) = Real.log ((2 : ℝ) ^ (216 : ℕ)) := by rw [hYcast]
          _ = 216 * Real.log 2 := by rw [Real.log_pow]; norm_num
          _ ≤ 216 := by
              have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              nlinarith
      have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hsqrtY : Real.sqrt (Y : ℝ) ≤ (2 : ℝ) ^ (108 : ℕ) := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · rw [hYcast, ← pow_mul]
      have herr : Real.log ((Y : ℝ) + 1) + 2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) +
          Real.log 2 ≤ (2 : ℝ) ^ (118 : ℕ) := by
        have hlogY0 : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
        have hprod : 2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ≤
            2 * (2 : ℝ) ^ (108 : ℕ) * 216 := by
          have hs2 : 2 * Real.sqrt (Y : ℝ) ≤ 2 * (2 : ℝ) ^ (108 : ℕ) := by linarith
          exact mul_le_mul hs2 hlogY hlogY0 (by positivity)
        have hmain : (2 : ℝ) * (2 : ℝ) ^ (108 : ℕ) * 216 + 217 + 1 ≤
            (2 : ℝ) ^ (118 : ℕ) := by norm_num
        linarith
      have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [hge, herr, hlog2nn]
    have hU_theta : Chebyshev.theta (Y : ℝ) - Chebyshev.theta (N : ℝ) - Real.log 2 ≤
        ∑ p ∈ tN, Real.log (p : ℝ) := by
      have hpart := Finset.sum_filter_add_sum_filter_not (s := Y.primesLE)
        (f := fun p : ℕ => Real.log (p : ℝ)) (p := fun p => p ≤ N)
      have hAeq : Y.primesLE.filter (fun p => p ≤ N) = N.primesLE := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hpY, hp⟩, hpN⟩
          exact ⟨hpN, hp⟩
        · rintro ⟨hpN, hp⟩
          exact ⟨⟨le_trans hpN (le_trans hNle (Nat.div_le_self Y 4)), hp⟩, hpN⟩
      have hB_eq : Y.primesLE.filter (fun p => ¬ p ≤ N) =
          Y.primesLE.filter (fun p => N < p) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, hnot⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hgt⟩
          exact ⟨hp, by omega⟩
      have hsplitB := Finset.sum_filter_add_sum_filter_not
        (s := Y.primesLE.filter (fun p => N < p))
        (f := fun p : ℕ => Real.log (p : ℝ)) (p := fun p => p ≠ 2)
      have hBt : (Y.primesLE.filter (fun p => N < p)).filter (fun p => p ≠ 2) = tN := by
        ext p
        simp only [tN, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, hgt⟩, hne⟩
          exact ⟨hp, hgt, hne⟩
        · rintro ⟨hp, hgt, hne⟩
          exact ⟨⟨hp, hgt⟩, hne⟩
      have hBtwo : (Y.primesLE.filter (fun p => N < p)).filter (fun p => ¬ p ≠ 2) ⊆ {2} := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        have hpEq : p = 2 := by simpa using hp.2
        simp [hpEq]
      have hBtwo_le : ∑ p ∈ (Y.primesLE.filter (fun p => N < p)).filter (fun p => p = 2),
          Real.log (p : ℝ) ≤ Real.log 2 := by
        have hsub : (Y.primesLE.filter (fun p => N < p)).filter (fun p => p = 2) ⊆
            ({2} : Finset ℕ) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
          exact hp.2
        calc ∑ p ∈ (Y.primesLE.filter (fun p => N < p)).filter (fun p => p = 2),
              Real.log (p : ℝ)
            ≤ ∑ p ∈ ({2} : Finset ℕ), Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun p _ _ => Real.log_natCast_nonneg p)
          _ = Real.log 2 := by simp
      have hB_two_eq : (Y.primesLE.filter (fun p => N < p)).filter (fun p => ¬ p ≠ 2) =
          (Y.primesLE.filter (fun p => N < p)).filter (fun p => p = 2) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, hnot⟩
          exact ⟨hp, by simpa using hnot⟩
        · rintro ⟨hp, hpeq⟩
          exact ⟨hp, by simp [hpeq]⟩
      have hthetaY_sum : Chebyshev.theta (Y : ℝ) = ∑ p ∈ Y.primesLE, Real.log (p : ℝ) :=
        Chebyshev.theta_eq_sum_primesLE_log Y
      have hthetaN_sum : Chebyshev.theta (N : ℝ) = ∑ p ∈ N.primesLE, Real.log (p : ℝ) :=
        Chebyshev.theta_eq_sum_primesLE_log N
      have hnot_le : ∑ x ∈ (Y.primesLE.filter (fun p => N < p)).filter (fun p => ¬ p ≠ 2),
          Real.log (x : ℝ) ≤ Real.log 2 := by
        rw [hB_two_eq]
        exact hBtwo_le
      have hsumB_le : ∑ p ∈ Y.primesLE.filter (fun p => N < p), Real.log (p : ℝ) ≤
          (∑ p ∈ tN, Real.log (p : ℝ)) + Real.log 2 := by
        have hsplitB' := hsplitB
        rw [hBt] at hsplitB'
        linarith [hsplitB', hnot_le]
      rw [hB_eq, hAeq] at hpart
      rw [← hthetaY_sum, ← hthetaN_sum] at hpart
      linarith
    have hU_ge : (Y : ℝ) / 4 ≤ ∑ p ∈ sN, vonMangoldt p := by
      have hlog2pos : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      have hlog2lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
      have hYlarge : (2 : ℝ) ^ (118 : ℕ) + 1 ≤ (Y : ℝ) / 20 := by
        have hpow1 : (2 : ℝ) ^ (118 : ℕ) + 1 ≤ (2 : ℝ) ^ (119 : ℕ) := by
          have h2 : (2 : ℝ) ^ (119 : ℕ) = (2 : ℝ) ^ (118 : ℕ) * 2 := by
            rw [show (119 : ℕ) = 118 + 1 by norm_num, pow_succ]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (118 : ℕ) := by positivity
          linarith [h2, hpos]
        have hsmall : (20 : ℝ) * (2 : ℝ) ^ (119 : ℕ) ≤ (2 : ℝ) ^ (216 : ℕ) := by
          have h20 : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
          calc (20 : ℝ) * (2 : ℝ) ^ (119 : ℕ)
              ≤ (2 : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ (119 : ℕ) :=
                mul_le_mul_of_nonneg_right h20 (by positivity)
            _ = (2 : ℝ) ^ (124 : ℕ) := by rw [← pow_add]
            _ ≤ (2 : ℝ) ^ (216 : ℕ) :=
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (124 : ℕ) ≤ 216)
        rw [hYcast]
        have hdiv : (2 : ℝ) ^ (119 : ℕ) ≤ (2 : ℝ) ^ (216 : ℕ) / 20 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
          have hcomm : (2 : ℝ) ^ (119 : ℕ) * 20 = 20 * (2 : ℝ) ^ (119 : ℕ) := by ring
          linarith [hsmall, hcomm]
        linarith [hpow1, hdiv]
      have hmargin : (Y : ℝ) / 20 ≤ (Y : ℝ) * (Real.log 2 / 2 - 1 / 4) := by
        have hcoef : (1 / 20 : ℝ) ≤ Real.log 2 / 2 - 1 / 4 := by linarith
        calc (Y : ℝ) / 20 = (Y : ℝ) * (1 / 20) := by ring
          _ ≤ (Y : ℝ) * (Real.log 2 / 2 - 1 / 4) :=
              mul_le_mul_of_nonneg_left hcoef hYpos.le
      have hmargin' : (Y : ℝ) / 20 ≤ (Y : ℝ) * (Real.log 2 / 2) - (Y : ℝ) / 4 := by
        have hlin : (Y : ℝ) * (Real.log 2 / 2 - 1 / 4) =
            (Y : ℝ) * (Real.log 2 / 2) - (Y : ℝ) / 4 := by ring
        linarith [hmargin, hlin]
      have h2' : Chebyshev.theta (N : ℝ) ≤ ((Y : ℝ) * Real.log 2) / 2 := by
        have hcomm : (Real.log 2 / 2) * (Y : ℝ) = ((Y : ℝ) * Real.log 2) / 2 := by ring
        linarith [hthetaN_le, hcomm]
      have hmargin'' : (Y : ℝ) / 20 ≤ ((Y : ℝ) * Real.log 2) / 2 - (Y : ℝ) / 4 := by
        have hcomm2 : (Y : ℝ) * (Real.log 2 / 2) = ((Y : ℝ) * Real.log 2) / 2 := by ring
        linarith [hmargin', hcomm2]
      have hcore : Chebyshev.theta (Y : ℝ) - Chebyshev.theta (N : ℝ) - Real.log 2 ≥
          (Y : ℝ) / 4 := by
        have h1 := hthetaY_ge
        have hclog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith [h1, h2', hmargin'', hYlarge, hclog]
      have htheta_ge_sum : (Y : ℝ) / 4 ≤ ∑ p ∈ tN, Real.log (p : ℝ) := by
        linarith [hU_theta, hcore]
      rw [hsum_log]
      exact htheta_ge_sum
    have hXreal : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXbig
    have hfreq : ∀ n ∈ sN, ∀ k ∈ sN, n + k ≠ N ∧
        |(((n : ℤ) + k - N : ℤ) : ℝ)| ≤ (X : ℝ) / 8 := by
      intro n hn k hk
      simp only [sN, Finset.mem_filter, Finset.mem_range] at hn hk
      rcases hn with ⟨hnrange, hnp, hNn, hn2, hnY⟩
      rcases hk with ⟨hkrange, hkp, hNk, hk2, hkY⟩
      have hnodd : n % 2 = 1 := (hnp.eq_two_or_odd).resolve_left hn2
      have hkodd : k % 2 = 1 := (hkp.eq_two_or_odd).resolve_left hk2
      constructor
      · omega
      · have hX8 : (X : ℝ) / 8 = 2 * (Y : ℝ) := by
          rw [← hXdef]
          push_cast
          ring
        rw [hX8, abs_le]
        have hnleR : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnY
        have hkleR : (k : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hkY
        have hNleR : (N : ℝ) ≤ (Y : ℝ) / 4 := by
          rw [← hYdivR]
          exact_mod_cast hNle
        have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hknonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hYnonneg : (0 : ℝ) ≤ (Y : ℝ) := by positivity
        constructor <;> push_cast <;> linarith
    have hlower := unit_major_mask_lower_z4m7 sN sN (fun p => vonMangoldt p)
      (fun p => vonMangoldt_nonneg) (X := (X : ℝ)) hXreal N hfreq
    have hU2 : ((Y : ℝ) / 4) * ((Y : ℝ) / 4) / (2 * (X : ℝ)) ≤
        (∑ p ∈ sN, vonMangoldt p) * (∑ p ∈ sN, vonMangoldt p) / (2 * (X : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hU_ge hU_ge (by positivity) (by positivity)
    have hcoeff_bound : ((Y : ℝ) / 4) * ((Y : ℝ) / 4) / (2 * (X : ℝ)) ≤ ‖coeff N‖ := by
      rw [hcoeff_eq]
      exact le_trans hU2 hlower
    have hnum : ((Y : ℝ) / 4) * ((Y : ℝ) / 4) / (2 * (X : ℝ)) = (Y : ℝ) / 512 := by
      have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
      rw [← hXdef]
      push_cast
      field_simp [hYpos.ne']
      ring
    rw [← hnum]
    exact hcoeff_bound
  -- sum over the odd cutoffs in the first quarter
  let T : Finset ℕ := (Finset.Icc 1 (Y / 4)).filter (fun N => N % 2 = 1)
  have hYdiv2 : Y / 4 = 2 * (2 ^ 213) := by
    rw [hYdiv]
    rw [show (214 : ℕ) = 213 + 1 by norm_num, pow_succ]
    ring
  have hTcard : T.card = 2 ^ 213 := by
    dsimp [T]
    rw [hYdiv2]
    exact card_odd_Icc_z4m7 (2 ^ 213)
  have hTsub : T ⊆ Finset.Icc 1 X := by
    intro N hN
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    exact ⟨hN.1.1, le_trans hN.1.2 (le_trans (Nat.div_le_self Y 4) hYX)⟩
  have hterm_all : ∀ N ∈ T,
      (Y : ℝ) ^ 2 / (2 : ℝ) ^ (18 : ℕ) ≤ ‖coeff N‖ ^ 2 := by
    intro N hN
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hN
    have hlow := hterm_lower N hN.1.2 hN.2
    have hnum18 : (2 : ℝ) ^ (18 : ℕ) = (512 : ℝ) ^ 2 := by norm_num
    calc (Y : ℝ) ^ 2 / (2 : ℝ) ^ (18 : ℕ)
        = ((Y : ℝ) / 512) ^ 2 := by rw [hnum18, div_pow]
      _ ≤ ‖coeff N‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
  have hsum_T_lower : (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ) ≤ ∑ N ∈ T, ‖coeff N‖ ^ 2 := by
    calc (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ)
        = ∑ N ∈ T, (Y : ℝ) ^ 2 / (2 : ℝ) ^ (18 : ℕ) := by
          rw [Finset.sum_const, hTcard, nsmul_eq_mul]
          have hcast213 : ((2 ^ 213 : ℕ) : ℝ) = (2 : ℝ) ^ (213 : ℕ) := by
            rw [Nat.cast_pow]
            rfl
          rw [hcast213]
          have h213 : (2 : ℝ) ^ (213 : ℕ) = (Y : ℝ) / 8 := by
            rw [hYcast]
            have h2 : (2 : ℝ) ^ (216 : ℕ) = (2 : ℝ) ^ (213 : ℕ) * 8 := by
              rw [show (216 : ℕ) = 213 + 3 by norm_num, pow_add]
              norm_num
            rw [h2]
            field_simp
          rw [h213]
          have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
          have h18 : (2 : ℝ) ^ (18 : ℕ) = 262144 := by norm_num
          have h21 : (2 : ℝ) ^ (21 : ℕ) = 2097152 := by norm_num
          rw [h18, h21]
          field_simp [hYpos.ne']
          ring
      _ ≤ ∑ N ∈ T, ‖coeff N‖ ^ 2 := Finset.sum_le_sum hterm_all
  have hsum_lower : (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ) ≤
      ∑ N ∈ Finset.Icc 1 X, ‖coeff N‖ ^ 2 := by
    refine le_trans hsum_T_lower ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun N _ _ => by positivity)
  -- compare the bounds at X = 2^220, Y = 2^216
  have hlogX_le : Real.log (X : ℝ) ≤ 220 := by
    rw [hXcast, Real.log_pow]
    have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    norm_num
    nlinarith
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hXrpow : (X : ℝ) ^ ((13 : ℝ) / 5) = (2 : ℝ) ^ (572 : ℕ) := by
    rw [hXcast]
    have h1 : (2 : ℝ) ^ (220 : ℕ) = (2 : ℝ) ^ ((220 : ℕ) : ℝ) :=
      (Real.rpow_natCast (2 : ℝ) 220).symm
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((220 : ℕ) : ℝ) * ((13 : ℝ) / 5) = ((572 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_natCast (2 : ℝ) 572
  have hRHS_le : 192 * (X : ℝ) ^ ((13 : ℝ) / 5) * Real.log (X : ℝ) ^ 5 ≤
      192 * (2 : ℝ) ^ (572 : ℕ) * (220 : ℝ) ^ 5 := by
    rw [hXrpow]
    have hlogpow : Real.log (X : ℝ) ^ 5 ≤ (220 : ℝ) ^ 5 :=
      pow_le_pow_left₀ hlogX_nonneg hlogX_le 5
    exact mul_le_mul_of_nonneg_left hlogpow (by positivity)
  have hRHS_strict : 192 * (2 : ℝ) ^ (572 : ℕ) * (220 : ℝ) ^ 5 <
      (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ) := by
    have hnum : 192 * (220 : ℝ) ^ 5 < (2 : ℝ) ^ (47 : ℕ) := by norm_num
    have hstep : 192 * (2 : ℝ) ^ (572 : ℕ) * (220 : ℝ) ^ 5 < (2 : ℝ) ^ (619 : ℕ) := by
      calc 192 * (2 : ℝ) ^ (572 : ℕ) * (220 : ℝ) ^ 5
          = (2 : ℝ) ^ (572 : ℕ) * (192 * (220 : ℝ) ^ 5) := by
              rw [mul_comm 192 ((2 : ℝ) ^ (572 : ℕ)), mul_assoc]
        _ < (2 : ℝ) ^ (572 : ℕ) * (2 : ℝ) ^ (47 : ℕ) := by
            exact mul_lt_mul_of_pos_left hnum (by positivity)
        _ = (2 : ℝ) ^ (619 : ℕ) := by rw [← pow_add]
    have hYrhs : (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ) = (2 : ℝ) ^ (627 : ℕ) := by
      rw [hYcast, ← pow_mul]
      rw [show (216 : ℕ) * 3 = 648 by norm_num]
      rw [show (648 : ℕ) = 627 + 21 by norm_num, pow_add]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (21 : ℕ) := by positivity
      field_simp
    rw [hYrhs]
    exact lt_trans hstep (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (619 : ℕ) < 627))
  have hstrict : 192 * (X : ℝ) ^ ((13 : ℝ) / 5) * Real.log (X : ℝ) ^ 5 <
      ∑ N ∈ Finset.Icc 1 X, ‖coeff N‖ ^ 2 := by
    calc 192 * (X : ℝ) ^ ((13 : ℝ) / 5) * Real.log (X : ℝ) ^ 5
        ≤ 192 * (2 : ℝ) ^ (572 : ℕ) * (220 : ℝ) ^ 5 := hRHS_le
      _ < (Y : ℝ) ^ 3 / (2 : ℝ) ^ (21 : ℕ) := hRHS_strict
      _ ≤ ∑ N ∈ Finset.Icc 1 X, ‖coeff N‖ ^ 2 := hsum_lower
  linarith


/-- The identical unrestricted defect for the earlier split is false.
The same example with X equal to two to power 220 applies. -/
theorem not_nonprime_defect_log5_451_930 :
    ¬ (type_of% @nonprime_defect_log5_451) :=
  not_nonprime_defect_log5_525

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.not_nonprime_defect_log5_525

#print axioms LeanLab.BhowmikGrimmelt2026.not_nonprime_defect_log5_451_930

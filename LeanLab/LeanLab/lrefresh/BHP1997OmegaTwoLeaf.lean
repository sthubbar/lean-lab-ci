import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor
import LeanLab.lrefresh.UpperCompositeOmegaHelper_r6v2
namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open MeasureTheory Filter
open scoped ENNReal
private lemma lref_snoc_chain_five_r6v2 (p0 p1 p2 p3 p4 : ℝ) :
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin 0 => i.elim0) p0) p1) p2) p3) p4 =
      ![p0, p1, p2, p3, p4] := by
  funext i
  fin_cases i <;> rfl

private theorem lref_pi_prime_five_r6v2 {t : ℝ} {F : (Fin 5 → ℝ) → ℝ}
    (hF : Measurable F) {C : ℝ} (hb : ∀ u, ‖F u‖ ≤ C) :
    (∫ u, F u ∂Measure.pi (fun _ : Fin 5 =>
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ)))) =
      ∑ p4 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              ∑ p0 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                F ![p0, p1, p2, p3, p4] := by
  rw [omg_pi_prime_peel_last_r6v2 (n := 4) hF hb]
  refine Finset.sum_congr rfl (fun p4 _ => ?_)
  rw [omg_pi_prime_peel_last_r6v2 (n := 3)
    (F := fun u : Fin 4 → ℝ => F (Fin.snoc u (p4 : ℝ)))
    (hF.comp (omg_measurable_snoc_r6v2 (p4 : ℝ))) (fun u => hb _)]
  refine Finset.sum_congr rfl (fun p3 _ => ?_)
  rw [omg_pi_prime_peel_last_r6v2 (n := 2)
    (F := fun u : Fin 3 → ℝ => F (Fin.snoc (Fin.snoc u (p3 : ℝ)) (p4 : ℝ)))
    ((hF.comp (omg_measurable_snoc_r6v2 (p4 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p3 : ℝ))) (fun u => hb _)]
  refine Finset.sum_congr rfl (fun p2 _ => ?_)
  rw [omg_pi_prime_peel_last_r6v2 (n := 1)
    (F := fun u : Fin 2 → ℝ =>
      F (Fin.snoc (Fin.snoc (Fin.snoc u (p2 : ℝ)) (p3 : ℝ)) (p4 : ℝ)))
    (((hF.comp (omg_measurable_snoc_r6v2 (p4 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p3 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p2 : ℝ))) (fun u => hb _)]
  refine Finset.sum_congr rfl (fun p1 _ => ?_)
  rw [omg_pi_prime_peel_last_r6v2 (n := 0)
    (F := fun u : Fin 1 → ℝ =>
      F (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u (p1 : ℝ)) (p2 : ℝ)) (p3 : ℝ))
        (p4 : ℝ)))
    ((((hF.comp (omg_measurable_snoc_r6v2 (p4 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p3 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p2 : ℝ))).comp
      (omg_measurable_snoc_r6v2 (p1 : ℝ))) (fun u => hb _)]
  refine Finset.sum_congr rfl (fun p0 _ => ?_)
  simp only [omg_integral_pi_zero_r6v2]
  rw [lref_snoc_chain_five_r6v2 p0 p1 p2 p3 p4]

private theorem lref_pi_log_five_r6v2 {t : ℝ} (ht : 2 ≤ t)
    {F : (Fin 5 → ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ u, ‖F u‖ ≤ C) :
    (∫ u, F u ∂Measure.pi (fun _ : Fin 5 =>
        ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
          ENNReal.ofReal (1 / Real.log y)))) =
      (∫ z0 in (2 : ℝ)..t,
        (∫ z1 in (2 : ℝ)..t,
          (∫ z2 in (2 : ℝ)..t,
            (∫ z3 in (2 : ℝ)..t,
              (∫ z4 in (2 : ℝ)..t,
                F ![z0, z1, z2, z3, z4] /
                  (Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 *
                    Real.log z4)))))) := by
  let F1 : (Fin 4 → ℝ) → ℝ := fun u =>
    ∫ z in (2 : ℝ)..t, F (Fin.snoc u z) / Real.log z
  let F2 : (Fin 3 → ℝ) → ℝ := fun u =>
    ∫ z in (2 : ℝ)..t, F1 (Fin.snoc u z) / Real.log z
  let F3 : (Fin 2 → ℝ) → ℝ := fun u =>
    ∫ z in (2 : ℝ)..t, F2 (Fin.snoc u z) / Real.log z
  let F4 : (Fin 1 → ℝ) → ℝ := fun u =>
    ∫ z in (2 : ℝ)..t, F3 (Fin.snoc u z) / Real.log z
  let F5 : (Fin 0 → ℝ) → ℝ := fun u =>
    ∫ z in (2 : ℝ)..t, F4 (Fin.snoc u z) / Real.log z
  have hC0 : (0 : ℝ) ≤ |C| := abs_nonneg C
  have hb0 : ∀ u, ‖F u‖ ≤ |C| := fun u => le_trans (hb u) (le_abs_self C)
  obtain ⟨hF1m, C1, hC1, hb1⟩ := omg_interval_step_r6v2 (n := 4) ht hF hC0 hb0
  obtain ⟨hF2m, C2, hC2, hb2⟩ := omg_interval_step_r6v2 (n := 3) ht hF1m hC1 hb1
  obtain ⟨hF3m, C3, hC3, hb3⟩ := omg_interval_step_r6v2 (n := 2) ht hF2m hC2 hb2
  obtain ⟨hF4m, C4, hC4, hb4⟩ := omg_interval_step_r6v2 (n := 1) ht hF3m hC3 hb3
  obtain ⟨hF5m, C5, hC5, hb5⟩ := omg_interval_step_r6v2 (n := 0) ht hF4m hC4 hb4
  rw [omg_pi_log_peel_last_r6v2 (n := 4) ht hF hb0]
  change (∫ u : Fin 4 → ℝ, F1 u ∂Measure.pi (fun _ : Fin 4 =>
    ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
      ENNReal.ofReal (1 / Real.log y)))) = _
  rw [omg_pi_log_peel_last_r6v2 (n := 3) ht hF1m hb1]
  change (∫ u : Fin 3 → ℝ, F2 u ∂Measure.pi (fun _ : Fin 3 =>
    ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
      ENNReal.ofReal (1 / Real.log y)))) = _
  rw [omg_pi_log_peel_last_r6v2 (n := 2) ht hF2m hb2]
  change (∫ u : Fin 2 → ℝ, F3 u ∂Measure.pi (fun _ : Fin 2 =>
    ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
      ENNReal.ofReal (1 / Real.log y)))) = _
  rw [omg_pi_log_peel_last_r6v2 (n := 1) ht hF3m hb3]
  change (∫ u : Fin 1 → ℝ, F4 u ∂Measure.pi (fun _ : Fin 1 =>
    ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
      ENNReal.ofReal (1 / Real.log y)))) = _
  rw [omg_pi_log_peel_last_r6v2 (n := 0) ht hF4m hb4]
  change (∫ u : Fin 0 → ℝ, F5 u ∂Measure.pi (fun _ : Fin 0 =>
    ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
      ENNReal.ofReal (1 / Real.log y)))) = _
  rw [omg_integral_pi_zero_r6v2]
  dsimp [F5, F4, F3, F2, F1]
  simp_rw [← intervalIntegral.integral_div]
  have hlog_ne : ∀ z ∈ Set.uIcc (2 : ℝ) t, Real.log z ≠ 0 := by
    intro z hz
    rw [Set.uIcc_of_le ht] at hz
    exact (Real.log_pos (by linarith [hz.1])).ne'
  apply intervalIntegral.integral_congr
  intro z0 hz0
  dsimp only
  apply intervalIntegral.integral_congr
  intro z1 hz1
  dsimp only
  apply intervalIntegral.integral_congr
  intro z2 hz2
  dsimp only
  apply intervalIntegral.integral_congr
  intro z3 hz3
  dsimp only
  apply intervalIntegral.integral_congr
  intro z4 hz4
  dsimp only
  field_simp [hlog_ne z0 hz0, hlog_ne z1 hz1, hlog_ne z2 hz2,
    hlog_ne z3 hz3, hlog_ne z4 hz4]
  rw [lref_snoc_chain_five_r6v2]

private lemma lref_integral_exp_mul_subst_r6v2 {L : ℝ} (hL : 0 < L) (G : ℝ → ℝ)
    (hG : ∀ u : ℝ, u ≤ 0 → G u = 0) :
    (∫ u : ℝ, G u) = ∫ a : ℝ, L * (Real.exp (L * a) * G (Real.exp (L * a))) := by
  have h1 : (∫ u : ℝ, G u) = ∫ u in Set.Ioi (0 : ℝ), G u := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    exact hG x (le_of_not_gt (by simpa using hx))
  have h2 : (∫ u in Set.Ioi (0 : ℝ), G u) = ∫ s : ℝ, Real.exp s * G (Real.exp s) := by
    have h := MeasureTheory.integral_comp_exp (g := G)
    simpa [smul_eq_mul] using h.symm
  have h3 : (∫ s : ℝ, Real.exp s * G (Real.exp s))
      = L * ∫ a : ℝ, Real.exp (L * a) * G (Real.exp (L * a)) := by
    have h := Measure.integral_comp_mul_left
      (g := fun s : ℝ => Real.exp s * G (Real.exp s)) L
    rw [abs_of_pos (inv_pos.mpr hL), smul_eq_mul] at h
    rw [h]
    field_simp [hL.ne']
  rw [h1, h2, h3, ← integral_const_mul]

private lemma lref_integral_div_scale_r6v2 {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ) :
    (∫ v : ℝ, G v) = c⁻¹ * ∫ m : ℝ, G (m / c) := by
  have h := Measure.integral_comp_div (g := G) c
  rw [abs_of_pos hc, smul_eq_mul] at h
  rw [h]
  field_simp [hc.ne']

private lemma lref_integral_four_exp_r6v2 {L : ℝ} (hL : 0 < L)
    (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hG : ∀ u0 u1 u2 u3 : ℝ, (u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0) →
      G u0 u1 u2 u3 = 0) :
    (∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ s : ℝ,
          (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
            ((L * Real.exp (L * c)) * ((L * Real.exp (L * s)) *
              G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))
                (Real.exp (L * s))))) := by
  have h3 : ∀ u0 u1 u2 : ℝ, (∫ u3 : ℝ, G u0 u1 u2 u3)
      = ∫ s : ℝ, L * (Real.exp (L * s) * G u0 u1 u2 (Real.exp (L * s))) := by
    intro u0 u1 u2
    exact lref_integral_exp_mul_subst_r6v2 hL _ (fun u3 hu3 =>
      hG u0 u1 u2 u3 (Or.inr (Or.inr (Or.inr hu3))))
  have h3z : ∀ u0 u1 u2 : ℝ, u2 ≤ 0 → (∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := by
    intro u0 u1 u2 hu2
    have hz : (fun u3 : ℝ => G u0 u1 u2 u3) = fun _ => 0 := by
      funext u3
      exact hG u0 u1 u2 u3 (Or.inr (Or.inr (Or.inl hu2)))
    simp [hz]
  have h2 : ∀ u0 u1 : ℝ, (∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3)
      = ∫ c : ℝ, ∫ s : ℝ, (L * Real.exp (L * c)) *
          ((L * Real.exp (L * s)) * G u0 u1 (Real.exp (L * c)) (Real.exp (L * s))) := by
    intro u0 u1
    rw [lref_integral_exp_mul_subst_r6v2 hL (fun u2 => ∫ u3, G u0 u1 u2 u3) (h3z u0 u1)]
    apply integral_congr_ae
    filter_upwards with c
    rw [h3 u0 u1 (Real.exp (L * c))]
    rw [show L * (Real.exp (L * c) * ∫ s : ℝ,
        L * (Real.exp (L * s) * G u0 u1 (Real.exp (L * c)) (Real.exp (L * s))))
        = (L * Real.exp (L * c)) * ∫ s : ℝ,
          L * (Real.exp (L * s) * G u0 u1 (Real.exp (L * c)) (Real.exp (L * s))) by ring]
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  have h2z : ∀ u0 u1 : ℝ, u1 ≤ 0 → (∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := by
    intro u0 u1 hu1
    have hz : ∀ u2 : ℝ, (∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := fun u2 => by
      have h0 : (fun u3 : ℝ => G u0 u1 u2 u3) = fun _ => 0 := by
        funext u3
        exact hG u0 u1 u2 u3 (Or.inr (Or.inl hu1))
      simp [h0]
    simp [hz]
  have h1 : ∀ u0 : ℝ, (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3)
      = ∫ b : ℝ, ∫ c : ℝ, ∫ s : ℝ,
          (L * Real.exp (L * b)) * ((L * Real.exp (L * c)) *
            ((L * Real.exp (L * s)) *
              G u0 (Real.exp (L * b)) (Real.exp (L * c)) (Real.exp (L * s)))) := by
    intro u0
    rw [lref_integral_exp_mul_subst_r6v2 hL
      (fun u1 => ∫ u2, ∫ u3, G u0 u1 u2 u3) (h2z u0)]
    apply integral_congr_ae
    filter_upwards with b
    rw [h2 u0 (Real.exp (L * b))]
    rw [show L * (Real.exp (L * b) * ∫ c : ℝ, ∫ s : ℝ,
        (L * Real.exp (L * c)) * ((L * Real.exp (L * s)) *
          G u0 (Real.exp (L * b)) (Real.exp (L * c)) (Real.exp (L * s))))
        = (L * Real.exp (L * b)) * ∫ c : ℝ, ∫ s : ℝ,
          (L * Real.exp (L * c)) * ((L * Real.exp (L * s)) *
            G u0 (Real.exp (L * b)) (Real.exp (L * c)) (Real.exp (L * s))) by ring]
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards with c
    rw [← MeasureTheory.integral_const_mul]
  have h0z : ∀ u0 : ℝ, u0 ≤ 0 → (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := by
    intro u0 hu0
    have hz : ∀ u1 : ℝ, (∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := fun u1 => by
      have h0 : ∀ u2 : ℝ, (∫ u3 : ℝ, G u0 u1 u2 u3) = 0 := fun u2 => by
        have h00 : (fun u3 : ℝ => G u0 u1 u2 u3) = fun _ => 0 := by
          funext u3
          exact hG u0 u1 u2 u3 (Or.inl hu0)
        simp [h00]
      simp [h0]
    have hz1 : (fun u1 : ℝ => ∫ u2 : ℝ, ∫ u3 : ℝ, G u0 u1 u2 u3) = fun _ => 0 := by
      funext u1
      exact hz u1
    simp [hz1]
  rw [lref_integral_exp_mul_subst_r6v2 hL
    (fun u0 => ∫ u1, ∫ u2, ∫ u3, G u0 u1 u2 u3) h0z]
  apply integral_congr_ae
  filter_upwards with a
  rw [h1 (Real.exp (L * a))]
  rw [show L * (Real.exp (L * a) * ∫ b : ℝ, ∫ c : ℝ, ∫ s : ℝ,
      (L * Real.exp (L * b)) * ((L * Real.exp (L * c)) *
        ((L * Real.exp (L * s)) *
          G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)) (Real.exp (L * s)))))
      = (L * Real.exp (L * a)) * ∫ b : ℝ, ∫ c : ℝ, ∫ s : ℝ,
        (L * Real.exp (L * b)) * ((L * Real.exp (L * c)) *
          ((L * Real.exp (L * s)) *
            G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)) (Real.exp (L * s))))
      by ring]
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with c
  rw [← MeasureTheory.integral_const_mul]

private lemma lref_nested4_interval_eq_univ5_r6v2 (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hzero : ∀ u0 u1 u2 u3 m : ℝ,
      u0 ∉ Set.Ioc a b ∨ u1 ∉ Set.Ioc a b ∨ u2 ∉ Set.Ioc a b ∨ u3 ∉ Set.Ioc a b →
        K u0 u1 u2 u3 m = 0) :
    (∫ u0 in a..b, ∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b,
        ∫ m : ℝ, K u0 u1 u2 u3 m)
      = ∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m := by
  have h3 : ∀ u0 u1 u2 : ℝ, (∫ u3 in a..b, ∫ m : ℝ, K u0 u1 u2 u3 m)
      = ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m := by
    intro u0 u1 u2
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun m : ℝ => K u0 u1 u2 x m) = fun _ => 0 := by
      funext m
      exact hzero u0 u1 u2 x m (Or.inr (Or.inr (Or.inr hx)))
    simp [hz]
  simp_rw [h3]
  have h2 : ∀ u0 u1 : ℝ, (∫ u2 in a..b, ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m)
      = ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m := by
    intro u0 u1
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun u3 : ℝ => ∫ m : ℝ, K u0 u1 x u3 m) = fun _ => 0 := by
      funext u3
      have hz2 : (fun m : ℝ => K u0 u1 x u3 m) = fun _ => 0 := by
        funext m
        exact hzero u0 u1 x u3 m (Or.inr (Or.inr (Or.inl hx)))
      simp [hz2]
    simp [hz]
  simp_rw [h2]
  have h1 : ∀ u0 : ℝ, (∫ u1 in a..b, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m)
      = ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, K u0 u1 u2 u3 m := by
    intro u0
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun u2 : ℝ => ∫ u3 : ℝ, ∫ m : ℝ, K u0 x u2 u3 m) = fun _ => 0 := by
      funext u2
      have hz2 : (fun u3 : ℝ => ∫ m : ℝ, K u0 x u2 u3 m) = fun _ => 0 := by
        funext u3
        have hz3 : (fun m : ℝ => K u0 x u2 u3 m) = fun _ => 0 := by
          funext m
          exact hzero u0 x u2 u3 m (Or.inr (Or.inl hx))
        simp [hz3]
      simp [hz2]
    simp [hz]
  simp_rw [h1]
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : (fun u1 : ℝ => ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, K x u1 u2 u3 m) = fun _ => 0 := by
    funext u1
    have hz2 : (fun u2 : ℝ => ∫ u3 : ℝ, ∫ m : ℝ, K x u1 u2 u3 m) = fun _ => 0 := by
      funext u2
      have hz3 : (fun u3 : ℝ => ∫ m : ℝ, K x u1 u2 u3 m) = fun _ => 0 := by
        funext u3
        have hz4 : (fun m : ℝ => K x u1 u2 u3 m) = fun _ => 0 := by
          funext m
          exact hzero x u1 u2 u3 m (Or.inl hx)
        simp [hz4]
      simp [hz3]
    simp [hz2]
  simp [hz]

private lemma lref_integral_u5_change_r6v2 (K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ u0 u1 u2 u3 u4 : ℝ,
      (u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 ∨ u4 ≤ 0) → K u0 u1 u2 u3 u4 = 0)
    (u0 u1 u2 u3 : ℝ) :
    (∫ u4 : ℝ, K u0 u1 u2 u3 u4)
      = ∫ m : ℝ, if 0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3 then
          (u0 * u1 * u2 * u3)⁻¹ * K u0 u1 u2 u3 (m / (u0 * u1 * u2 * u3)) else 0 := by
  by_cases hpos : 0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3
  · have hc : 0 < u0 * u1 * u2 * u3 :=
      mul_pos (mul_pos (mul_pos hpos.1 hpos.2.1) hpos.2.2.1) hpos.2.2.2
    have h := lref_integral_div_scale_r6v2 hc (fun v => K u0 u1 u2 u3 v)
    simp only [hpos, and_self, if_true]
    rw [h, MeasureTheory.integral_const_mul]
  · have hzeroK : (fun u4 : ℝ => K u0 u1 u2 u3 u4) = fun _ => 0 := by
      funext u4
      have hle : u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 := by
        by_contra hcon
        push Not at hcon
        exact hpos ⟨hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2⟩
      have hle4 : u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 ∨ u4 ≤ 0 := by
        rcases hle with h|h|h|h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inl h)))]
      exact hK u0 u1 u2 u3 u4 hle4
    have hz : (∫ m : ℝ, if 0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3 then
        (u0 * u1 * u2 * u3)⁻¹ * K u0 u1 u2 u3 (m / (u0 * u1 * u2 * u3)) else 0) = 0 := by
      simp [hpos]
    rw [hzeroK, hz]
    simp

private lemma lref_integrable_box5_r6v2 (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2))
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 M : ℝ}
    (hbound : ∀ u0 u1 u2 u3 u4 : ℝ, |F u0 u1 u2 u3 u4| ≤ M)
    (hzero : ∀ u0 u1 u2 u3 u4 : ℝ,
      ¬ (u0 ∈ Set.Icc a0 b0 ∧ u1 ∈ Set.Icc a1 b1 ∧ u2 ∈ Set.Icc a2 b2 ∧
          u3 ∈ Set.Icc a3 b3 ∧ u4 ∈ Set.Icc a4 b4) → F u0 u1 u2 u3 u4 = 0) :
    Integrable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) volume := by
  let B : Set ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) :=
    (((Set.Icc a0 b0 ×ˢ Set.Icc a1 b1) ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3) ×ˢ
      Set.Icc a4 b4
  have hBmeas : MeasurableSet B := by simp only [B]; measurability
  have hfin : volume B ≠ ⊤ := by
    simp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc, ENNReal.mul_eq_top]
  have hBint : IntegrableOn (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) B volume := by
    refine Measure.integrableOn_of_bounded (M := M) hfin hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hbound z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2
  have hind := hBint.integrable_indicator hBmeas
  refine hind.congr ?_
  filter_upwards with z
  by_cases hz : z ∈ B
  · simp [Set.indicator_of_mem hz]
  · have hzz : ¬ (z.1.1.1.1 ∈ Set.Icc a0 b0 ∧ z.1.1.1.2 ∈ Set.Icc a1 b1 ∧
        z.1.1.2 ∈ Set.Icc a2 b2 ∧ z.1.2 ∈ Set.Icc a3 b3 ∧ z.2 ∈ Set.Icc a4 b4) := by
      intro h; exact hz (by simp only [B, Set.mem_prod]; tauto)
    simp [Set.indicator_of_notMem hz, hzero _ _ _ _ _ hzz]

private lemma lref_integrable_box4_r6v2 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2))
    {a0 b0 a1 b1 a2 b2 a3 b3 M : ℝ}
    (hbound : ∀ u0 u1 u2 u3 : ℝ, |F u0 u1 u2 u3| ≤ M)
    (hzero : ∀ u0 u1 u2 u3 : ℝ,
      ¬ (u0 ∈ Set.Icc a0 b0 ∧ u1 ∈ Set.Icc a1 b1 ∧ u2 ∈ Set.Icc a2 b2 ∧
          u3 ∈ Set.Icc a3 b3) → F u0 u1 u2 u3 = 0) :
    Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) => F z.1.1.1 z.1.1.2 z.1.2 z.2) volume := by
  let B : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    ((Set.Icc a0 b0 ×ˢ Set.Icc a1 b1) ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3
  have hBmeas : MeasurableSet B := by simp only [B]; measurability
  have hfin : volume B ≠ ⊤ := by
    simp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc, ENNReal.mul_eq_top]
  have hBint : IntegrableOn (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2) B volume := by
    refine Measure.integrableOn_of_bounded (M := M) hfin hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hbound z.1.1.1 z.1.1.2 z.1.2 z.2
  have hind := hBint.integrable_indicator hBmeas
  refine hind.congr ?_
  filter_upwards with z
  by_cases hz : z ∈ B
  · simp [Set.indicator_of_mem hz]
  · have hzz : ¬ (z.1.1.1 ∈ Set.Icc a0 b0 ∧ z.1.1.2 ∈ Set.Icc a1 b1 ∧
        z.1.2 ∈ Set.Icc a2 b2 ∧ z.2 ∈ Set.Icc a3 b3) := by
      intro h; exact hz (by simp only [B, Set.mem_prod]; tauto)
    simp [Set.indicator_of_notMem hz, hzero _ _ _ _ hzz]

private lemma lref_integral_three_eq_prod_r6v2 (G : ℝ → ℝ → ℝ → ℝ)
    (hG : Integrable (fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) volume) :
    (∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, G u0 u1 u2)
      = ∫ z : (ℝ × ℝ) × ℝ, G z.1.1 z.1.2 z.2 := by
  have h1 : (∫ z : (ℝ × ℝ) × ℝ, G z.1.1 z.1.2 z.2)
      = ∫ x : ℝ × ℝ, ∫ u2 : ℝ, G x.1 x.2 u2 := by
    simpa only [Measure.volume_eq_prod] using
      (MeasureTheory.integral_prod (μ := volume) (ν := volume)
        (fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) hG)
  have h2int : Integrable (fun x : ℝ × ℝ => ∫ u2 : ℝ, G x.1 x.2 u2) volume := by
    simpa only [Measure.volume_eq_prod] using
      (Integrable.integral_prod_left (μ := volume) (ν := volume)
        (f := fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) hG)
  have h2 : (∫ x : ℝ × ℝ, ∫ u2 : ℝ, G x.1 x.2 u2)
      = ∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, G u0 u1 u2 := by
    have hh := MeasureTheory.integral_prod (μ := volume) (ν := volume)
      (fun x : ℝ × ℝ => ∫ u2 : ℝ, G x.1 x.2 u2) h2int
    simpa only [Measure.volume_eq_prod] using hh
  rw [h1, h2]

private lemma lref_integral_four_eq_prod_r6v2 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2) volume) :
    (∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, F u0 u1 u2 u3)
      = ∫ z : (((ℝ × ℝ) × ℝ) × ℝ), F z.1.1.1 z.1.1.2 z.1.2 z.2 := by
  have h1 : (∫ z : (((ℝ × ℝ) × ℝ) × ℝ), F z.1.1.1 z.1.1.2 z.1.2 z.2)
      = ∫ x : (ℝ × ℝ) × ℝ, ∫ u3 : ℝ, F x.1.1 x.1.2 x.2 u3 := by
    simpa only [Measure.volume_eq_prod] using
      (MeasureTheory.integral_prod (μ := volume) (ν := volume)
        (fun z : (((ℝ × ℝ) × ℝ) × ℝ) => F z.1.1.1 z.1.1.2 z.1.2 z.2) hF)
  have h2int : Integrable (fun x : (ℝ × ℝ) × ℝ => ∫ u3 : ℝ, F x.1.1 x.1.2 x.2 u3) volume := by
    simpa only [Measure.volume_eq_prod] using
      (Integrable.integral_prod_left (μ := volume) (ν := volume)
        (f := fun z : (((ℝ × ℝ) × ℝ) × ℝ) => F z.1.1.1 z.1.1.2 z.1.2 z.2) hF)
  have h2 : (∫ x : (ℝ × ℝ) × ℝ, ∫ u3 : ℝ, F x.1.1 x.1.2 x.2 u3)
      = ∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, F u0 u1 u2 u3 := by
    have hh := lref_integral_three_eq_prod_r6v2
      (fun u0 u1 u2 => ∫ u3 : ℝ, F u0 u1 u2 u3) h2int
    exact hh.symm
  rw [h1, h2]

private lemma lref_integral_five_reorder_r6v2 (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hInt : Integrable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      H z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) volume)
    (hslice : ∀ m : ℝ, Integrable (fun x : (((ℝ × ℝ) × ℝ) × ℝ) =>
      H x.1.1.1 x.1.1.2 x.1.2 x.2 m) volume) :
    (∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, H u0 u1 u2 u3 m)
      = ∫ m : ℝ, ∫ u0 : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, H u0 u1 u2 u3 m := by
  let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun u0 u1 u2 u3 =>
    ∫ m : ℝ, H u0 u1 u2 u3 m
  have hFint : Integrable (fun x : (((ℝ × ℝ) × ℝ) × ℝ) =>
      ∫ m : ℝ, H x.1.1.1 x.1.1.2 x.1.2 x.2 m) volume := by
    have h := Integrable.integral_prod_left (μ := volume) (ν := volume)
      (f := fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
        H z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) hInt
    simpa only [Measure.volume_eq_prod] using h
  have hFprod : Integrable (Function.uncurry (fun x : (((ℝ × ℝ) × ℝ) × ℝ) => fun m : ℝ =>
      H x.1.1.1 x.1.1.2 x.1.2 x.2 m)) (volume.prod volume) := by
    change Integrable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      H z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) (volume.prod volume)
    simpa only [Measure.volume_eq_prod] using hInt
  rw [lref_integral_four_eq_prod_r6v2 F hFint]
  have hswap := MeasureTheory.integral_integral_swap (μ := volume) (ν := volume)
    (f := fun x : (((ℝ × ℝ) × ℝ) × ℝ) => fun m : ℝ =>
      H x.1.1.1 x.1.1.2 x.1.2 x.2 m) hFprod
  change (∫ x : (((ℝ × ℝ) × ℝ) × ℝ), ∫ m : ℝ,
      H x.1.1.1 x.1.1.2 x.1.2 x.2 m) = _
  rw [hswap]
  apply integral_congr_ae
  filter_upwards with m
  exact (lref_integral_four_eq_prod_r6v2 (fun u0 u1 u2 u3 => H u0 u1 u2 u3 m)
    (hslice m)).symm

private lemma lref_vol_affine_r6v2 (α β γ c : ℝ) (hα : α ≠ 0) :
    (volume : Measure (ℝ × ℝ × ℝ))
      {p | α * p.1 + β * p.2.1 + γ * p.2.2 = c} = 0 := by
  let S : Set (ℝ × ℝ × ℝ) := {p | α * p.1 + β * p.2.1 + γ * p.2.2 = c}
  have hmeas : MeasurableSet S :=
    (isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      α * p.1 + β * p.2.1 + γ * p.2.2) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hfib : ∀ y : ℝ × ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' S) = 0 := by
    intro y
    have hset : (fun x : ℝ => (x, y)) ⁻¹' S =
        {((c - β * y.1 - γ * y.2) / α : ℝ)} := by
      ext x
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h; field_simp [hα]; linear_combination h
      · intro h; rw [h]; field_simp [hα]; ring
    rw [hset]; exact measure_singleton _
  simp only [funext hfib]; simp

private theorem lref_grid_eq_strict_r6v2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0
            else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                (1 / ((1 - a - b - c) / c)) *
                  ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                    (if (1 : ℝ) ≤ t then 1 / t else 0)
              else 0) / (a * b * c ^ 2)
          else 0)
    = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
        if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) then
          Real.log ((1 - a - b - c - c) / c) / (a * b * c * (1 - a - b - c))
        else 0 := by
  classical
  let g0 : ℝ := upperGridReal 0
  let g64 : ℝ := upperGridReal 64
  let Pgrid : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c then
      if (1 - a - b - c) / c < 1 then 0
      else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
          (1 / ((1 - a - b - c) / c)) *
            ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
              (if (1 : ℝ) ≤ t then 1 / t else 0)
        else 0) / (a * b * c ^ 2)
    else 0
  let Pstrict : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) then
      Real.log ((1 - a - b - c - c) / c) / (a * b * c * (1 - a - b - c))
    else 0
  have hg : g0 ≤ g64 := by simp only [g0, g64, upperGridReal, upperGridPoint]; norm_num
  have hg0pos : (0 : ℝ) < g0 := by simp only [g0, upperGridReal, upperGridPoint]; norm_num
  have hg0c1 : g0 < upperC1 ε := by
    simp only [g0, upperGridReal, upperGridPoint, upperC1]; norm_num; linarith
  have hc4g : upperC4 ε < g64 := by
    simp only [g64, upperGridReal, upperGridPoint, upperC4]; norm_num; linarith
  have hPgrid_zero : ∀ a b c : ℝ,
      (c ∉ Set.Ioc g0 g64 ∨ b ∉ Set.Ioc g0 g64 ∨ a ∉ Set.Ioc g0 g64) →
        Pgrid a b c = 0 := by
    intro a b c h
    have hnot : ¬ (upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c) := by
      rintro ⟨h1, h2, h3, h4, _⟩
      rcases h with hc | hb | ha
      · exact hc ⟨by linarith [hg0c1, h1], by linarith [h2, h3, h4, hc4g]⟩
      · exact hb ⟨by linarith [hg0c1, h1, h2], by linarith [h3, h4, hc4g]⟩
      · exact ha ⟨by linarith [hg0c1, h1, h2, h3], by linarith [h4, hc4g]⟩
    simp only [Pgrid, if_neg hnot]
  have hwhole : ∀ P : ℝ → ℝ → ℝ → ℝ,
      (∀ a b c, (c ∉ Set.Ioc g0 g64 ∨ b ∉ Set.Ioc g0 g64 ∨ a ∉ Set.Ioc g0 g64) →
        P a b c = 0) →
      (∫ a in g0..g64, ∫ b in g0..g64, ∫ c in g0..g64, P a b c)
        = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, P a b c := by
    intro P hz
    have h3 : ∀ a b : ℝ, (∫ c in g0..g64, P a b c) = ∫ c : ℝ, P a b c := by
      intro a b; rw [intervalIntegral.integral_of_le hg]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx; exact hz a b x (Or.inl hx)
    simp_rw [h3]
    have h2 : ∀ a : ℝ, (∫ b in g0..g64, ∫ c : ℝ, P a b c)
        = ∫ b : ℝ, ∫ c : ℝ, P a b c := by
      intro a; rw [intervalIntegral.integral_of_le hg]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h0 : (fun c : ℝ => P a x c) = fun _ => 0 := by
        funext c; exact hz a x c (Or.inr (Or.inl hx))
      simp [h0]
    simp_rw [h2]
    rw [intervalIntegral.integral_of_le hg]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h0 : (fun b : ℝ => ∫ c : ℝ, P x b c) = fun _ => 0 := by
      funext b
      have h00 : (fun c : ℝ => P x b c) = fun _ => 0 := by
        funext c; exact hz x b c (Or.inr (Or.inr hx))
      simp [h00]
    simp [h0]
  have hpt : ∀ a b c : ℝ, a ≠ upperC4 ε → b ≠ a → c ≠ b →
      Pgrid a b c = Pstrict a b c := by
    intro a b c ha hba hcb
    by_cases hgrid : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c
    · have hcpos : 0 < c := by linarith [hg0pos, hg0c1, hgrid.1]
      by_cases hlt : (1 - a - b - c) / c < 1
      · have hgfalse : ¬ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) := by
          rintro ⟨_, _, _, _, _, h2c⟩
          rw [div_lt_one hcpos] at hlt
          linarith
        simp only [Pgrid, Pstrict, if_pos hgrid, if_pos hlt, if_neg hgfalse]
      · by_cases hu : ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c
        · have hu2 : (2 : ℝ) ≤ (1 - a - b - c) / c := by simpa using hu
          have h2c : 2 * c ≤ 1 - a - b - c := (le_div_iff₀ hcpos).mp hu2
          have hcb' : c < b := lt_of_le_of_ne hgrid.2.1 hcb
          have hba' : b < a := lt_of_le_of_ne hgrid.2.2.1 hba
          have hac4 : a < upperC4 ε := lt_of_le_of_ne hgrid.2.2.2.1 ha
          have hPtrue : upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c :=
            ⟨hgrid.1, hcb', hba', hac4, hgrid.2.2.2.2, h2c⟩
          have hu1 : (1 : ℝ) ≤ (1 - a - b - c) / c - 1 := by
            rw [le_sub_iff_add_le, le_div_iff₀ hcpos]; linarith
          have hint : (∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
              (if (1 : ℝ) ≤ t then 1 / t else 0)) =
              Real.log ((1 - a - b - c) / c - 1) := by
            have e : (∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                (if (1 : ℝ) ≤ t then 1 / t else 0)) =
                ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1), t⁻¹ := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [Set.uIcc_of_le (by linarith [hu1])] at ht
              simp [ht.1]
            rw [e, integral_inv_of_pos one_pos (by linarith [hu1])]
            simp
          simp only [Pgrid, Pstrict, if_pos hgrid, if_neg hlt, if_pos hu,
            if_pos hPtrue, hint]
          have hlog : Real.log ((1 - a - b - c) / c - 1) =
              Real.log ((1 - a - b - c - c) / c) := by
            congr 1; field_simp [hcpos.ne']
          rw [hlog]
          have hdne : 1 - a - b - c ≠ 0 := by linarith
          field_simp [hcpos.ne', hdne]
        · have hgfalse : ¬ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) := by
            rintro ⟨_, _, _, _, _, h2c⟩
            apply hu
            have h2le : (2 : ℝ) ≤ (1 - a - b - c) / c := (le_div_iff₀ hcpos).mpr h2c
            simpa using h2le
          simp only [Pgrid, Pstrict, if_pos hgrid, if_neg hlt, if_neg hu, if_neg hgfalse, zero_div]
    · have hgfalse : ¬ (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
          ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) := by
        rintro ⟨h1, h2, h3, h4, h5, _⟩
        exact hgrid ⟨h1, h2.le, h3.le, h4.le, h5⟩
      simp only [Pgrid, Pstrict, if_neg hgrid, if_neg hgfalse]
  rw [hwhole Pgrid hPgrid_zero]
  change (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Pgrid a b c)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Pstrict a b c
  apply integral_congr_ae
  have hae_a : ∀ᵐ a : ℝ, a ≠ upperC4 ε := by
    have h : volume ({a : ℝ | a = upperC4 ε}) = 0 := by
      rw [show {a : ℝ | a = upperC4 ε} = {upperC4 ε} by ext a; simp]
      exact measure_singleton _
    rw [measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with a ha hEq
    exact ha (by simpa using hEq)
  filter_upwards [hae_a] with a ha
  apply integral_congr_ae
  have hae_b : ∀ᵐ b : ℝ, b ≠ a := by
    have h : volume ({b : ℝ | b = a}) = 0 := by
      rw [show {b : ℝ | b = a} = {a} by ext b; simp [eq_comm]]
      exact measure_singleton _
    rw [measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with b hb hEq
    exact hb (by simpa using hEq)
  filter_upwards [hae_b] with b hb
  apply integral_congr_ae
  have hae_c : ∀ᵐ c : ℝ, c ≠ b := by
    have h : volume ({c : ℝ | c = b}) = 0 := by
      rw [show {c : ℝ | c = b} = {b} by ext c; simp [eq_comm]]
      exact measure_singleton _
    rw [measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with c hc hEq
    exact hc (by simpa using hEq)
  filter_upwards [hae_c] with c hc
  exact hpt a b c ha hb hc

private lemma lref_s_integral_r6v2 {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∫ s : ℝ, if c < s ∧ s < d - s then 1 / (s * (d - s)) else 0)
      = if 2 * c ≤ d then Real.log ((d - c) / c) / d else 0 := by
  have hcond : ∀ s : ℝ, (c < s ∧ s < d - s) ↔ (c < s ∧ s < d / 2) := by
    intro s; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  by_cases h2cd : 2 * c ≤ d
  · rw [if_pos h2cd]
    by_cases hlt : c < d / 2
    · have hci : c ≤ d / 2 := le_of_lt hlt
      have hwhole : (∫ s : ℝ, if c < s ∧ s < d - s then 1 / (s * (d - s)) else 0)
          = ∫ s in c..d/2, 1 / (s * (d - s)) := by
        rw [intervalIntegral.integral_of_le hci, ← integral_indicator measurableSet_Ioc]
        have hae_b : ∀ᵐ s : ℝ, s ≠ d / 2 := by
          have h : volume ({s : ℝ | s = d / 2}) = 0 := by
            rw [show {s : ℝ | s = d / 2} = {d / 2} by ext s; simp]; exact measure_singleton _
          rw [measure_eq_zero_iff_ae_notMem] at h
          filter_upwards [h] with s hs hEq; exact hs (by simpa using hEq)
        apply integral_congr_ae
        filter_upwards [hae_b] with s hsne
        by_cases hs : s ∈ Set.Ioc c (d / 2)
        · rw [if_pos ((hcond s).mpr ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩), Set.indicator_of_mem hs]
        · rw [if_neg, Set.indicator_of_notMem hs]
          rintro ⟨h1, h2⟩
          exact hs ⟨h1, le_of_lt ((hcond s).mp ⟨h1, h2⟩).2⟩
      rw [hwhole]
      have hci_lt : c < d / 2 := hlt
      have hint : IntervalIntegrable (fun s : ℝ => 1 / (s * (d - s))) volume c (d / 2) := by
        apply ContinuousOn.intervalIntegrable
        intro s hs
        rw [Set.uIcc_of_le hci] at hs
        have hs0 : 0 < s := lt_of_lt_of_le hc hs.1
        have hds : 0 < d - s := by linarith [hs.2]
        have hne : s * (d - s) ≠ 0 := (mul_pos hs0 hds).ne'
        exact (continuousAt_const.div
          (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)) hne).continuousWithinAt
      have hderiv : ∀ s ∈ Set.uIcc c (d / 2),
          HasDerivAt (fun x : ℝ => (Real.log x - Real.log (d - x)) / d)
            (1 / (s * (d - s))) s := by
        intro s hs
        rw [Set.uIcc_of_le hci] at hs
        have hs0 : 0 < s := lt_of_lt_of_le hc hs.1
        have hds : 0 < d - s := by linarith [hs.2]
        have h1 : HasDerivAt (fun x : ℝ => Real.log x) s⁻¹ s := Real.hasDerivAt_log hs0.ne'
        have hlin : HasDerivAt (fun x : ℝ => d - x) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub d
        have h2 : HasDerivAt (fun x : ℝ => Real.log (d - x)) (-(d - s)⁻¹) s := by
          have h := (Real.hasDerivAt_log hds.ne').comp s hlin
          simpa [Function.comp_def] using h
        have h3 := (h1.sub h2).div_const d
        convert h3 using 1
        field_simp [hs0.ne', hds.ne', hd.ne']
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hval : ((Real.log (d / 2) - Real.log (d - d / 2)) / d -
          (Real.log c - Real.log (d - c)) / d) = Real.log ((d - c) / c) / d := by
        have hdc : 0 < d - c := by linarith
        rw [show d - d / 2 = d / 2 by ring, sub_self, Real.log_div hdc.ne' hc.ne']
        ring
      exact hval
    · have heq : c = d / 2 := le_antisymm (by linarith) (le_of_not_gt hlt)
      have hzero : (fun s : ℝ => if c < s ∧ s < d - s then 1 / (s * (d - s)) else 0)
          = fun _ => 0 := by
        funext s
        have hnot : ¬ (c < s ∧ s < d - s) := by rintro ⟨h1, h2⟩; linarith
        simp [if_neg hnot]
      rw [hzero, show (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from rfl]
      simp only [integral_zero]
      have hratio : (d - c) / c = 1 := by field_simp [hc.ne']; linarith
      rw [hratio, Real.log_one]; simp
  · have hzero : (fun s : ℝ => if c < s ∧ s < d - s then 1 / (s * (d - s)) else 0)
        = fun _ => 0 := by
      funext s
      have hnot : ¬ (c < s ∧ s < d - s) := by rintro ⟨h1, h2⟩; linarith
      simp [if_neg hnot]
    rw [hzero]; simp [if_neg h2cd]

set_option maxHeartbeats 2000000 in
private theorem lref_change_of_variables_five_r6v2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (Reg : ℝ → ℝ → (Fin 5 → ℝ) → Prop)
    (hReg : ∀ x t w, Reg x t w ↔
      (∀ j, 2 < w j) ∧
      Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w 2) ∧
      Real.log (w 2) < Real.log (w 1) ∧ Real.log (w 1) < Real.log (w 0) ∧
      Real.log (w 0) < upperC4 ε * Real.log (∏ j, w j) ∧
      Real.log (w 2) < Real.log (w 3) ∧ Real.log (w 3) < Real.log (w 4) ∧
      (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε (Real.log (w 0) / Real.log (∏ j, w j))
        (Real.log (w 1) / Real.log (∏ j, w j)) (Real.log (w 2) / Real.log (∏ j, w j))) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u, (if Reg x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin 5 =>
        ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
          ENNReal.ofReal (1 / Real.log y)))) =
      (∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                ¬ upperPrimeCovered ε a b c then
              if (1 - a - b - c) / c < 1 then 0
              else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                  (1 / ((1 - a - b - c) / c)) *
                    ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                      (if (1 : ℝ) ≤ t then 1 / t else 0)
                else 0) / (a * b * c ^ 2)
            else 0) *
        ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
  classical
  refine ⟨Real.exp 30, fun x hx t ht1 ht2 => ?_⟩
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hlogx : 30 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 30) hx
  have hY2 : 2 ≤ Y := by
    have h2 : Real.log 2 ≤ Real.log Y := by
      rw [show Y = x ^ (11 / 20 + ε) from rfl, Real.log_rpow hx0]
      nlinarith [Real.log_two_lt_d9]
    have := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hY0] at this
  have h2t : 2 ≤ t := le_trans hY2 ht1
  have hc1pos : 0 < upperC1 ε := by unfold upperC1; norm_num; linarith
  have hc1ge : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; norm_num; linarith
  have hc4pos : 0 < upperC4 ε := by unfold upperC4; norm_num; linarith
  have hc4le1 : upperC4 ε ≤ 1 := by unfold upperC4; norm_num; linarith
  have hc4three : 3 * upperC4 ε < 1 := by unfold upperC4; norm_num; linarith
  have hY3 : (2 : ℝ) < Y ^ upperC1 ε := by
    have hlogY : (33 / 2 : ℝ) ≤ Real.log Y := by
      rw [show Y = x ^ (11 / 20 + ε) from rfl, Real.log_rpow hx0]
      nlinarith [Real.log_two_lt_d9]
    have hlog_lt : Real.log (2 : ℝ) < Real.log (Y ^ upperC1 ε) := by
      rw [Real.log_rpow hY0]; nlinarith [Real.log_two_lt_d9]
    exact (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2)
      (Real.rpow_pos_of_pos hY0 _)).mp hlog_lt
  let F : (Fin 5 → ℝ) → ℝ := fun u => if Reg x t u then (1 : ℝ) else 0
  let H0 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun z0 z1 z2 z3 z4 =>
    F ![z0, z1, z2, z3, z4] /
      (Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 * Real.log z4)
  have hRegSet : MeasurableSet {w : Fin 5 → ℝ | Reg x t w} := by
    have hEq : {w : Fin 5 → ℝ | Reg x t w} = {w : Fin 5 → ℝ |
      (∀ j, 2 < w j) ∧ Real.log Y < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w 2) ∧
      Real.log (w 2) < Real.log (w 1) ∧ Real.log (w 1) < Real.log (w 0) ∧
      Real.log (w 0) < upperC4 ε * Real.log (∏ j, w j) ∧
      Real.log (w 2) < Real.log (w 3) ∧ Real.log (w 3) < Real.log (w 4) ∧
      (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε (Real.log (w 0) / Real.log (∏ j, w j))
        (Real.log (w 1) / Real.log (∏ j, w j)) (Real.log (w 2) / Real.log (∏ j, w j))} := by
      ext w; exact hReg x t w
    rw [hEq]; unfold upperPrimeCovered upperPairRegion; measurability
  have hFmeas : Measurable F := Measurable.ite hRegSet measurable_const measurable_const
  have hFb : ∀ u, ‖F u‖ ≤ 1 := fun u => by dsimp [F]; split_ifs <;> norm_num
  rw [show (∫ u, (if Reg x t u then (1 : ℝ) else 0) ∂Measure.pi (fun _ : Fin 5 =>
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y)))) = ∫ u, F u ∂Measure.pi (fun _ : Fin 5 =>
      ((volume.restrict (Set.Ioc (2 : ℝ) t)).withDensity fun y =>
        ENNReal.ofReal (1 / Real.log y))) from rfl]
  rw [lref_pi_log_five_r6v2 h2t hFmeas hFb]
  change (∫ z0 in (2 : ℝ)..t, ∫ z1 in (2 : ℝ)..t, ∫ z2 in (2 : ℝ)..t,
      ∫ z3 in (2 : ℝ)..t, ∫ z4 in (2 : ℝ)..t, H0 z0 z1 z2 z3 z4) = _
  have hsupp : ∀ u : Fin 5 → ℝ, Reg x t u → ∀ j, u j ∈ Set.Ioc (2 : ℝ) t := by
    intro u hu j
    have hstd := (hReg x t u).mp hu
    have hgt2 : ∀ i, 2 < u i := hstd.1
    have hpos : ∀ i, 0 < u i := fun i => by linarith [hgt2 i]
    have hprodpos : 0 < ∏ i : Fin 5, u i := Finset.prod_pos (fun i _ => hpos i)
    have hprodle : ∏ i : Fin 5, u i ≤ t :=
      (Real.log_le_log_iff hprodpos (by linarith)).mp hstd.2.2.1
    refine ⟨hgt2 j, ?_⟩
    set q := ∏ i ∈ Finset.univ.erase j, u i
    have hqeq : u j * q = ∏ i : Fin 5, u i := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
    have hqge : (1 : ℝ) < q := by
      have hcard : (Finset.univ.erase j).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
      have hprod2 : ∏ i ∈ Finset.univ.erase j, (2 : ℝ) ≤ q :=
        Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => by linarith [hgt2 i])
      have h16 : (16 : ℝ) ≤ q := by
        have h := hprod2
        rw [Finset.prod_const, hcard] at h
        norm_num at h; exact h
      linarith only [h16]
    have hprodgt : u j < ∏ i : Fin 5, u i := by
      rw [← hqeq]; simpa only [mul_one] using mul_lt_mul_of_pos_left hqge (hpos j)
    exact le_of_lt (lt_of_lt_of_le hprodgt hprodle)
  have hH0_supp : ∀ z0 z1 z2 z3 z4 : ℝ,
      (z0 ∉ Set.Ioc (2 : ℝ) t ∨ z1 ∉ Set.Ioc (2 : ℝ) t ∨ z2 ∉ Set.Ioc (2 : ℝ) t ∨
        z3 ∉ Set.Ioc (2 : ℝ) t ∨ z4 ∉ Set.Ioc (2 : ℝ) t) →
        H0 z0 z1 z2 z3 z4 = 0 := by
    intro z0 z1 z2 z3 z4 h
    have hnot : ¬ Reg x t ![z0, z1, z2, z3, z4] := by
      intro hR
      have hall : ∀ i, ![z0, z1, z2, z3, z4] i ∈ Set.Ioc (2 : ℝ) t :=
        fun i => hsupp _ hR i
      rcases h with h0 | h1 | h2 | h3 | h4
      · exact h0 (by simpa using hall 0)
      · exact h1 (by simpa using hall 1)
      · exact h2 (by simpa using hall 2)
      · exact h3 (by simpa using hall 3)
      · exact h4 (by simpa using hall 4)
    simp [H0, F, hnot]
  have hExt4 : ∀ z0 z1 z2 z3 : ℝ,
      (∫ z4 in (2 : ℝ)..t, H0 z0 z1 z2 z3 z4) = ∫ z4 : ℝ, H0 z0 z1 z2 z3 z4 := by
    intro z0 z1 z2 z3
    rw [intervalIntegral.integral_of_le h2t]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      hH0_supp z0 z1 z2 z3 x (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
  simp_rw [hExt4]
  let K : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun z0 z1 z2 z3 m =>
    if 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧ 0 < z3 then
      (z0 * z1 * z2 * z3)⁻¹ * H0 z0 z1 z2 z3 (m / (z0 * z1 * z2 * z3)) else 0
  have hch4 : ∀ z0 z1 z2 z3 : ℝ,
      (∫ z4 : ℝ, H0 z0 z1 z2 z3 z4) = ∫ m : ℝ, K z0 z1 z2 z3 m := by
    intro z0 z1 z2 z3
    have hK : ∀ u0 u1 u2 u3 u4 : ℝ,
        (u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 ∨ u4 ≤ 0) →
          H0 u0 u1 u2 u3 u4 = 0 := by
      intro u0 u1 u2 u3 u4 h
      apply hH0_supp
      rcases h with h0 | h1 | h2 | h3 | h4
      · left; intro hm; linarith [hm.1]
      · right; left; intro hm; linarith [hm.1]
      · right; right; left; intro hm; linarith [hm.1]
      · right; right; right; left; intro hm; linarith [hm.1]
      · right; right; right; right; intro hm; linarith [hm.1]
    simpa only [K] using lref_integral_u5_change_r6v2 H0 hK z0 z1 z2 z3
  simp_rw [hch4]
  have hKzero : ∀ z0 z1 z2 z3 m : ℝ,
      z0 ∉ Set.Ioc (2 : ℝ) t ∨ z1 ∉ Set.Ioc (2 : ℝ) t ∨ z2 ∉ Set.Ioc (2 : ℝ) t ∨
        z3 ∉ Set.Ioc (2 : ℝ) t → K z0 z1 z2 z3 m = 0 := by
    intro z0 z1 z2 z3 m h
    have h0 : H0 z0 z1 z2 z3 (m / (z0 * z1 * z2 * z3)) = 0 := by
      apply hH0_supp
      rcases h with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases hp : 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧ 0 < z3 <;> simp [K, hp, h0]
  rw [lref_nested4_interval_eq_univ5_r6v2 K h2t hKzero]
  have htupleK : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      (![z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2,
        z.2 / (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2)] : Fin 5 → ℝ)) := by
    rw [measurable_pi_iff]; intro j; fin_cases j <;> simp; all_goals fun_prop
  have hFKmeas : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      F ![z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2,
        z.2 / (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2)]) := hFmeas.comp htupleK
  have hKmeas5 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      K z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by
    have hz0 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => z.1.1.1.1) := by fun_prop
    have hz1 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => z.1.1.1.2) := by fun_prop
    have hz2 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => z.1.1.2) := by fun_prop
    have hz3 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => z.1.2) := by fun_prop
    have h1 : MeasurableSet {z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) |
        0 < z.1.1.1.1 ∧ 0 < z.1.1.1.2 ∧ 0 < z.1.1.2 ∧ 0 < z.1.2} := by
      have zc : Measurable (fun _ : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => (0 : ℝ)) := measurable_const
      have a0 := measurableSet_lt zc hz0
      have a1 := measurableSet_lt zc hz1
      have a2 := measurableSet_lt zc hz2
      have a3 := measurableSet_lt zc hz3
      exact a0.inter (a1.inter (a2.inter a3))
    have h2 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
        (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2)⁻¹) :=
      (((hz0.mul hz1).mul hz2).mul hz3).inv
    have hlog0 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => Real.log z.1.1.1.1) :=
      Real.measurable_log.comp hz0
    have hlog1 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => Real.log z.1.1.1.2) :=
      Real.measurable_log.comp hz1
    have hlog2 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => Real.log z.1.1.2) :=
      Real.measurable_log.comp hz2
    have hlog3 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) => Real.log z.1.2) :=
      Real.measurable_log.comp hz3
    have hz4m : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
        z.2 / (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2)) :=
      measurable_snd.div (((hz0.mul hz1).mul hz2).mul hz3)
    have hlog4 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
        Real.log (z.2 / (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2))) :=
      Real.measurable_log.comp hz4m
    have h3 : Measurable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
        Real.log z.1.1.1.1 * Real.log z.1.1.1.2 * Real.log z.1.1.2 * Real.log z.1.2 *
          Real.log (z.2 / (z.1.1.1.1 * z.1.1.1.2 * z.1.1.2 * z.1.2))) :=
      (((hlog0.mul hlog1).mul hlog2).mul hlog3).mul hlog4
    simp only [K, H0]
    exact Measurable.ite h1 (h2.mul (hFKmeas.div h3)) measurable_const
  have hlog_ge_half : ∀ y : ℝ, 2 < y → (1 / 2 : ℝ) ≤ Real.log y := by
    intro y hy
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy.le
    linarith [Real.log_two_gt_d9]
  have hKbound : ∀ z0 z1 z2 z3 m : ℝ, |K z0 z1 z2 z3 m| ≤ 32 := by
    intro z0 z1 z2 z3 m
    by_cases hp : 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧ 0 < z3
    · by_cases hR : Reg x t ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)]
      · have hstd := (hReg x t _).mp hR
        have hgt2 : ∀ i, 2 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] i := hstd.1
        have hz0 : 2 < z0 := by simpa using hgt2 0
        have hz1 : 2 < z1 := by simpa using hgt2 1
        have hz2 : 2 < z2 := by simpa using hgt2 2
        have hz3 : 2 < z3 := by simpa using hgt2 3
        have hz4 : 2 < m / (z0 * z1 * z2 * z3) := by simpa using hgt2 4
        have hl0 := hlog_ge_half z0 hz0
        have hl1 := hlog_ge_half z1 hz1
        have hl2 := hlog_ge_half z2 hz2
        have hl3 := hlog_ge_half z3 hz3
        have hl4 := hlog_ge_half _ hz4
        have hz01 : 1 < z0 * z1 := by nlinarith only [hz0, hz1]
        have hz23 : 1 < z2 * z3 := by nlinarith only [hz2, hz3]
        have hprod1 : 1 < z0 * z1 * z2 * z3 := by
          have hz01p : 0 < z0 * z1 := by positivity
          calc (1 : ℝ) < z0 * z1 := hz01
            _ = (z0 * z1) * 1 := by ring
            _ < (z0 * z1) * (z2 * z3) := mul_lt_mul_of_pos_left hz23 hz01p
            _ = z0 * z1 * z2 * z3 := by ring
        have hlogprod : (1 / 32 : ℝ) ≤ Real.log z0 * Real.log z1 * Real.log z2 *
            Real.log z3 * Real.log (m / (z0 * z1 * z2 * z3)) := by
          have h01 : (1 / 4 : ℝ) ≤ Real.log z0 * Real.log z1 := by
            have h := mul_le_mul hl0 hl1 (by norm_num) (by linarith only [hl0])
            linarith only [h]
          have h23 : (1 / 4 : ℝ) ≤ Real.log z2 * Real.log z3 := by
            have h := mul_le_mul hl2 hl3 (by norm_num) (by linarith only [hl2])
            linarith only [h]
          have h0123 : (1 / 16 : ℝ) ≤ Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 := by
            have h := mul_le_mul h01 h23 (by norm_num) (by linarith only [h01])
            calc (1 / 16 : ℝ) = (1 / 4) * (1 / 4) := by norm_num
              _ ≤ (Real.log z0 * Real.log z1) * (Real.log z2 * Real.log z3) := h
              _ = Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 := by ring
          have h := mul_le_mul h0123 hl4 (by norm_num) (by linarith only [h0123])
          calc (1 / 32 : ℝ) = (1 / 16) * (1 / 2) := by norm_num
            _ ≤ (Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3) *
                Real.log (m / (z0 * z1 * z2 * z3)) := h
            _ = Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 *
                Real.log (m / (z0 * z1 * z2 * z3)) := by ring
        have hval : K z0 z1 z2 z3 m =
            1 / (z0 * z1 * z2 * z3 * (Real.log z0 * Real.log z1 * Real.log z2 *
              Real.log z3 * Real.log (m / (z0 * z1 * z2 * z3)))) := by
          simp only [K, H0, F, if_pos hp, if_pos hR]
          have hne : z0 * z1 * z2 * z3 ≠ 0 := by positivity
          have hne2 : Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 *
              Real.log (m / (z0 * z1 * z2 * z3)) ≠ 0 := by linarith
          field_simp [hne, hne2]
        rw [hval, abs_of_pos (by positivity)]
        have hden : (1 / 32 : ℝ) ≤ z0 * z1 * z2 * z3 *
            (Real.log z0 * Real.log z1 * Real.log z2 * Real.log z3 *
              Real.log (m / (z0 * z1 * z2 * z3))) := by
          have h := mul_le_mul_of_nonneg_left hlogprod (by linarith : (0 : ℝ) ≤ z0 * z1 * z2 * z3)
          nlinarith only [h, hprod1]
        rw [div_le_iff₀ (by linarith)]; linarith
      · simp only [K, H0, F, if_pos hp, if_neg hR, zero_div, mul_zero, abs_zero]; norm_num
    · simp only [K, if_neg hp, abs_zero]; norm_num
  have hKzero5 : ∀ u0 u1 u2 u3 m : ℝ,
      ¬ (u0 ∈ Set.Icc (2 : ℝ) t ∧ u1 ∈ Set.Icc (2 : ℝ) t ∧ u2 ∈ Set.Icc (2 : ℝ) t ∧
          u3 ∈ Set.Icc (2 : ℝ) t ∧ m ∈ Set.Icc Y t) → K u0 u1 u2 u3 m = 0 := by
    intro u0 u1 u2 u3 m h
    by_cases hprod0 : u0 * u1 * u2 * u3 = 0
    · by_cases hp : 0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3
      · have hne : u0 * u1 * u2 * u3 ≠ 0 :=
          (mul_pos (mul_pos (mul_pos hp.1 hp.2.1) hp.2.2.1) hp.2.2.2).ne'
        exact absurd hprod0 hne
      · simp [K, hp]
    · have hregfalse : ¬ Reg x t ![u0, u1, u2, u3, m / (u0 * u1 * u2 * u3)] := by
        intro hR
        have hstd := (hReg x t _).mp hR
        have hprod_eq : u0 * u1 * u2 * u3 * (m / (u0 * u1 * u2 * u3)) = m :=
          mul_div_cancel₀ m hprod0
        have h0 : 0 < u0 := by
          simpa using lt_trans (by norm_num : (0:ℝ) < 2) (hstd.1 0)
        have h1 : 0 < u1 := by
          simpa using lt_trans (by norm_num : (0:ℝ) < 2) (hstd.1 1)
        have h2 : 0 < u2 := by
          simpa using lt_trans (by norm_num : (0:ℝ) < 2) (hstd.1 2)
        have h3 : 0 < u3 := by
          simpa using lt_trans (by norm_num : (0:ℝ) < 2) (hstd.1 3)
        have h4' : 0 < m / (u0 * u1 * u2 * u3) := by
          simpa using lt_trans (by norm_num : (0:ℝ) < 2) (hstd.1 4)
        have hmpos : 0 < m := by
          have h0123 : 0 < u0 * u1 * u2 * u3 := by positivity
          simpa [hprod_eq] using mul_pos h0123 h4'
        have hprodpos : 0 < ∏ i : Fin 5,
            ![u0, u1, u2, u3, m / (u0 * u1 * u2 * u3)] i := by
          rw [Fin.prod_univ_five]
          simp
          rw [hprod_eq]; exact hmpos
        have hm_box : m ∈ Set.Icc Y t := by
          refine ⟨?_, ?_⟩
          · have hlt : Y < ∏ i : Fin 5,
                ![u0, u1, u2, u3, m / (u0 * u1 * u2 * u3)] i :=
              (Real.log_lt_log_iff hY0 hprodpos).mp hstd.2.1
            rw [Fin.prod_univ_five] at hlt
            simp at hlt
            have hlt' : Y < u0 * u1 * u2 * u3 * (m / (u0 * u1 * u2 * u3)) := by
              simpa using hlt
            rw [hprod_eq] at hlt'; exact hlt'.le
          · have hle : ∏ i : Fin 5, ![u0, u1, u2, u3, m / (u0 * u1 * u2 * u3)] i ≤ t :=
              (Real.log_le_log_iff hprodpos (by linarith)).mp hstd.2.2.1
            rw [Fin.prod_univ_five] at hle
            simp at hle
            have hle' : u0 * u1 * u2 * u3 * (m / (u0 * u1 * u2 * u3)) ≤ t := by
              simpa using hle
            rw [hprod_eq] at hle'; exact hle'
        have hall := fun i => hsupp _ hR i
        have hc0 : (2 : ℝ) < u0 ∧ u0 ≤ t := by
          have := hall ⟨0, by norm_num⟩; simpa using this
        have hc1 : (2 : ℝ) < u1 ∧ u1 ≤ t := by
          have := hall ⟨1, by norm_num⟩; simpa using this
        have hc2 : (2 : ℝ) < u2 ∧ u2 ≤ t := by
          have := hall ⟨2, by norm_num⟩; simpa using this
        have hc3 : (2 : ℝ) < u3 ∧ u3 ≤ t := by
          have := hall ⟨3, by norm_num⟩; simpa using this
        exact h ⟨⟨le_of_lt hc0.1, hc0.2⟩, ⟨le_of_lt hc1.1, hc1.2⟩,
          ⟨le_of_lt hc2.1, hc2.2⟩, ⟨le_of_lt hc3.1, hc3.2⟩, hm_box⟩
      by_cases hp : 0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3 <;> simp [K, H0, F, hp, hregfalse]
  have hInt : Integrable (fun z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) =>
      K z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) volume :=
    lref_integrable_box5_r6v2 K hKmeas5 (a0 := 2) (b0 := t) (a1 := 2) (b1 := t)
      (a2 := 2) (b2 := t) (a3 := 2) (b3 := t) (a4 := Y) (b4 := t) (M := 32)
      hKbound hKzero5
  have hslice : ∀ m : ℝ, Integrable (fun x' : (((ℝ × ℝ) × ℝ) × ℝ) =>
      K x'.1.1.1 x'.1.1.2 x'.1.2 x'.2 m) volume := by
    intro m
    have hmeas_sl : Measurable (fun x' : (((ℝ × ℝ) × ℝ) × ℝ) =>
        K x'.1.1.1 x'.1.1.2 x'.1.2 x'.2 m) := by
      have hcomp := hKmeas5.comp
        (measurable_id.prodMk (measurable_const : Measurable fun _ : (((ℝ × ℝ) × ℝ) × ℝ) => m))
      simpa only [Function.comp_def, id_eq] using hcomp
    exact lref_integrable_box4_r6v2 (fun u0 u1 u2 u3 => K u0 u1 u2 u3 m)
      hmeas_sl (a0 := 2) (b0 := t) (a1 := 2) (b1 := t)
      (a2 := 2) (b2 := t) (a3 := 2) (b3 := t) (M := 32)
      (fun u0 u1 u2 u3 => hKbound u0 u1 u2 u3 m)
      (fun u0 u1 u2 u3 h => by
        apply hKzero5
        rintro ⟨h0, h1, h2, h3, _⟩
        exact h ⟨h0, h1, h2, h3⟩)
  rw [lref_integral_five_reorder_r6v2 K hInt hslice]
  let Gs : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ 2 * c ≤ 1 - a - b - c) then
      Real.log ((1 - a - b - c - c) / c) / (a * b * c * (1 - a - b - c)) else 0
  have hGs : (∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0
            else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                (1 / ((1 - a - b - c) / c)) *
                  ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                    (if (1 : ℝ) ≤ t then 1 / t else 0)
              else 0) / (a * b * c ^ 2)
          else 0) = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Gs a b c := by
    simpa only [Gs] using lref_grid_eq_strict_r6v2 hε hε8
  have hInner : ∀ m : ℝ, (∫ z0 : ℝ, ∫ z1 : ℝ, ∫ z2 : ℝ, ∫ z3 : ℝ, K z0 z1 z2 z3 m)
      = if Y < m ∧ m ≤ t then (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Gs a b c) / Real.log m else 0 := by
    intro m
    by_cases hm : Y < m ∧ m ≤ t
    · have hm1 : 1 < m := lt_of_le_of_lt (by linarith) hm.1
      have hm0 : 0 < m := by linarith
      have hL : 0 < Real.log m := Real.log_pos hm1
      have hzero4 : ∀ u0 u1 u2 u3 : ℝ,
          (u0 ≤ 0 ∨ u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0) → K u0 u1 u2 u3 m = 0 := by
        intro u0 u1 u2 u3 hle
        have hnp : ¬ (0 < u0 ∧ 0 < u1 ∧ 0 < u2 ∧ 0 < u3) := by
          rintro ⟨h0, h1, h2, h3⟩; rcases hle with h | h | h | h <;> linarith
        simp [K, hnp]
      rw [if_pos hm, lref_integral_four_exp_r6v2 hL (fun u0 u1 u2 u3 => K u0 u1 u2 u3 m) hzero4]
      let exps : ℝ → ℝ → ℝ → ℝ → Fin 5 → ℝ := fun a b c s =>
        ![a, b, c, s, 1 - a - b - c - s]
      let Sc : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c s =>
        upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c ∧
        c < s ∧ s < 1 - a - b - c - s
      let Dc : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c s =>
        ∀ j k : Fin 5, j ≠ k → exps a b c s j ≠ exps a b c s k
      have hlogexp : ∀ y : ℝ, Real.log (Real.exp (Real.log m * y)) = Real.log m * y :=
        fun _ => Real.log_exp _
      have hprodlog : ∀ a b c s : ℝ,
          Real.log (∏ j : Fin 5, Real.exp (Real.log m * exps a b c s j)) = Real.log m := by
        intro a b c s
        rw [Real.log_prod (fun j _ => (Real.exp_pos _).ne')]
        rw [Fin.sum_univ_five]
        simp [exps, Real.log_exp]
        ring
      have hgt2_of_Sc : ∀ a b c s : ℝ, Sc a b c s →
          ∀ j : Fin 5, 2 < Real.exp (Real.log m * exps a b c s j) := by
        intro a b c s hS j
        have hle_c : c ≤ exps a b c s j := by
          fin_cases j <;> simp [exps] <;> linarith [hS.1, hS.2.1, hS.2.2.1,
            hS.2.2.2.2.2.1, hS.2.2.2.2.2.2]
        have hmc1 : Y ^ upperC1 ε < m ^ upperC1 ε :=
          (Real.rpow_lt_rpow_iff hY0.le hm0.le hc1pos).mpr hm.1
        have hle1 : m ^ upperC1 ε ≤ m ^ exps a b c s j :=
          Real.rpow_le_rpow_of_exponent_le hm1.le (le_trans hS.1 hle_c)
        have hexp_eq : Real.exp (Real.log m * exps a b c s j) = m ^ exps a b c s j := by
          rw [Real.rpow_def_of_pos hm0]
        rw [hexp_eq]; linarith
      have hDcLog : ∀ a b c s : ℝ, (∀ j k : Fin 5, j ≠ k →
          Real.log m * exps a b c s j ≠ Real.log m * exps a b c s k) ↔ Dc a b c s := by
        intro a b c s
        constructor
        · intro h j k hjk; intro heq
          exact h j k hjk (by rw [heq])
        · intro h j k hjk heq; exact h j k hjk (mul_left_cancel₀ hL.ne' heq)
      have hRegEq : ∀ a b c s : ℝ,
          Reg x t (fun j => Real.exp (Real.log m * exps a b c s j)) ↔
            Sc a b c s ∧ Dc a b c s := by
        intro a b c s
        have hYm : Real.log Y < Real.log m := (Real.log_lt_log_iff hY0 hm0).mpr hm.1
        have hmt : Real.log m ≤ Real.log t := (Real.log_le_log_iff hm0 (by linarith)).mpr hm.2
        have hle_mul : ∀ p q : ℝ, Real.log m * p ≤ Real.log m * q ↔ p ≤ q := by
          intro p q; constructor
          · intro h; by_contra hc; push Not at hc
            have := mul_lt_mul_of_pos_left hc hL; linarith
          · intro h; exact mul_le_mul_of_nonneg_left h hL.le
        have hlt_mul : ∀ p q : ℝ, Real.log m * p < Real.log m * q ↔ p < q := by
          intro p q; constructor
          · intro h; by_contra hc; push Not at hc
            have := mul_le_mul_of_nonneg_left hc hL.le; linarith
          · intro h; exact mul_lt_mul_of_pos_left h hL
        have hYm' : Real.log (x ^ (11 / 20 + ε)) < Real.log m := hYm
        have hEq1 : Reg x t (fun j => Real.exp (Real.log m * exps a b c s j)) ↔
            (∀ j, 2 < Real.exp (Real.log m * exps a b c s j)) ∧ Sc a b c s ∧
              (∀ j k : Fin 5, j ≠ k →
                Real.log m * exps a b c s j ≠ Real.log m * exps a b c s k) := by
          rw [hReg x t]
          have hprod_exp_eq : (∏ j : Fin 5, Real.exp (Real.log m * exps a b c s j)) = m := by
            have hpos : 0 < ∏ j : Fin 5, Real.exp (Real.log m * exps a b c s j) :=
              Finset.prod_pos (fun j _ => Real.exp_pos _)
            have hlogeq := hprodlog a b c s
            calc (∏ j : Fin 5, Real.exp (Real.log m * exps a b c s j))
                = Real.exp (Real.log (∏ j : Fin 5, Real.exp (Real.log m * exps a b c s j))) :=
                  (Real.exp_log hpos).symm
              _ = Real.exp (Real.log m) := by rw [hlogeq]
              _ = m := Real.exp_log hm0
          have hlog_eq : ∀ j : Fin 5, Real.log (Real.exp (Real.log m * exps a b c s j)) =
              Real.log m * exps a b c s j := fun j => hlogexp _
          have hw0 : Real.log m * exps a b c s 0 = Real.log m * a := by simp [exps]
          have hw1 : Real.log m * exps a b c s 1 = Real.log m * b := by simp [exps]
          have hw2 : Real.log m * exps a b c s 2 = Real.log m * c := by simp [exps]
          have hw3 : Real.log m * exps a b c s 3 = Real.log m * s := by simp [exps]
          have hw4 : Real.log m * exps a b c s 4 =
              Real.log m * (1 - a - b - c - s) := by simp [exps]
          have hdiv : ∀ x : ℝ, (Real.log m * x) / Real.log m = x := fun x => by
            rw [mul_comm (Real.log m) x, mul_div_cancel_right₀ x hL.ne']
          have hcov : upperPrimeCovered ε ((Real.log m * a) / Real.log m)
              ((Real.log m * b) / Real.log m) ((Real.log m * c) / Real.log m) ↔
              upperPrimeCovered ε a b c := by
            rw [hdiv a, hdiv b, hdiv c]
          simp only [hlog_eq, Real.log_exp, hprod_exp_eq, hYm', hmt, hle_mul, hlt_mul,
            mul_comm (upperC1 ε) (Real.log m), mul_comm (upperC4 ε) (Real.log m),
            hw0, hw1, hw2, hw3, hw4, hcov]
          simp only [Sc]
          constructor <;> intro h <;> tauto
        constructor
        · intro h
          obtain ⟨hgt, hSc, hDl⟩ := hEq1.mp h
          exact ⟨hSc, (hDcLog a b c s).mp hDl⟩
        · rintro ⟨hSc, hD⟩
          exact hEq1.mpr ⟨hgt2_of_Sc a b c s hSc, hSc, (hDcLog a b c s).mpr hD⟩
      have hpt : ∀ a b c s : ℝ,
          (Real.log m * Real.exp (Real.log m * a)) *
            ((Real.log m * Real.exp (Real.log m * b)) *
              ((Real.log m * Real.exp (Real.log m * c)) *
                ((Real.log m * Real.exp (Real.log m * s)) *
                  K (Real.exp (Real.log m * a)) (Real.exp (Real.log m * b))
                    (Real.exp (Real.log m * c)) (Real.exp (Real.log m * s)) m))) =
          (1 / Real.log m) * (if Sc a b c s ∧ Dc a b c s then
            1 / (a * b * c * s * (1 - a - b - c - s)) else 0) := by
        intro a b c s
        have hp : 0 < Real.exp (Real.log m * a) ∧ 0 < Real.exp (Real.log m * b) ∧
            0 < Real.exp (Real.log m * c) ∧ 0 < Real.exp (Real.log m * s) :=
          ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
        have hexp_sum : Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
            Real.exp (Real.log m * c) * Real.exp (Real.log m * s) =
            Real.exp (Real.log m * (a + b + c + s)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hz4 : m / (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
            Real.exp (Real.log m * c) * Real.exp (Real.log m * s)) =
            Real.exp (Real.log m * exps a b c s 4) := by
          have hpos : 0 < m / (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s)) := by positivity
          rw [← Real.exp_log hpos, Real.log_div hm0.ne' (by positivity)]
          rw [show Real.log (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s)) =
              Real.log m * (a + b + c + s) from by rw [hexp_sum, Real.log_exp]]
          simp [exps]; ring
        have htuple_eq : (![Real.exp (Real.log m * a), Real.exp (Real.log m * b),
            Real.exp (Real.log m * c), Real.exp (Real.log m * s),
            m / (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s))] : Fin 5 → ℝ) =
            fun j => Real.exp (Real.log m * exps a b c s j) := by
          funext j; fin_cases j <;> simp [exps, hz4]
        by_cases hcond : Sc a b c s ∧ Dc a b c s
        · have hR := (hRegEq a b c s).mpr hcond
          have hlogP : Real.log (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s)) =
              Real.log m * (a + b + c + s) := by rw [hexp_sum, Real.log_exp]
          have hlog_div : Real.log (m / (Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s))) =
              Real.log m * (1 - a - b - c - s) := by
            rw [Real.log_div hm0.ne' (by positivity), hlogP]; ring
          have hKval : K (Real.exp (Real.log m * a)) (Real.exp (Real.log m * b))
              (Real.exp (Real.log m * c)) (Real.exp (Real.log m * s)) m =
              (Real.exp (Real.log m * (a + b + c + s)))⁻¹ *
                (1 / (Real.log m * a * (Real.log m * b) * (Real.log m * c) *
                  (Real.log m * s) * (Real.log m * (1 - a - b - c - s)))) := by
            simp only [K, H0, F, if_pos hp]
            rw [htuple_eq, if_pos hR]
            simp only [hlogexp]
            rw [hlog_div, hexp_sum]
          obtain ⟨hc1s, hcbs, hbas, hc4s, hcovs, hcss, hsds⟩ := hcond.1
          have ha0 : a ≠ 0 := by linarith [hc1pos, hc1s, hcbs, hbas]
          have hb0 : b ≠ 0 := by linarith [hc1pos, hc1s, hcbs]
          have hc0 : c ≠ 0 := by linarith [hc1pos, hc1s]
          have hs0 : s ≠ 0 := by linarith [hc1pos, hc1s, hcss]
          have hd0 : 1 - a - b - c - s ≠ 0 := by linarith [hc1pos, hc1s, hcss, hsds]
          have hEa : Real.exp (Real.log m * a) ≠ 0 := (Real.exp_pos _).ne'
          have hEb : Real.exp (Real.log m * b) ≠ 0 := (Real.exp_pos _).ne'
          have hEc : Real.exp (Real.log m * c) ≠ 0 := (Real.exp_pos _).ne'
          have hEs : Real.exp (Real.log m * s) ≠ 0 := (Real.exp_pos _).ne'
          have hP : Real.exp (Real.log m * a) * Real.exp (Real.log m * b) *
              Real.exp (Real.log m * c) * Real.exp (Real.log m * s) ≠ 0 := by positivity
          rw [hKval, if_pos hcond, ← hexp_sum]
          field_simp [hL.ne', ha0, hb0, hc0, hs0, hd0, hEa, hEb, hEc, hEs, hP]
          try ring
        · have hR : ¬ Reg x t (fun j => Real.exp (Real.log m * exps a b c s j)) :=
            fun h => hcond ((hRegEq a b c s).mp h)
          have hK0 : K (Real.exp (Real.log m * a)) (Real.exp (Real.log m * b))
              (Real.exp (Real.log m * c)) (Real.exp (Real.log m * s)) m = 0 := by
            simp only [K, H0, F, if_pos hp]
            rw [htuple_eq, if_neg hR]
            simp
          rw [if_neg hcond, hK0]; ring
      simp_rw [hpt]
      simp_rw [MeasureTheory.integral_const_mul]
      have hdrop : ∀ a b c : ℝ,
          (∫ s : ℝ, if Sc a b c s ∧ Dc a b c s then
              1 / (a * b * c * s * (1 - a - b - c - s)) else 0) =
            ∫ s : ℝ, if Sc a b c s then
              1 / (a * b * c * s * (1 - a - b - c - s)) else 0 := by
        intro a b c
        apply integral_congr_ae
        have hne : ∀ x : ℝ, ∀ᵐ s : ℝ, s ≠ x := by
          intro x
          have h : volume ({s : ℝ | s = x}) = 0 := by
            rw [show {s : ℝ | s = x} = {x} by ext s; simp]; exact measure_singleton _
          rw [measure_eq_zero_iff_ae_notMem] at h
          filter_upwards [h] with s hs hEq; exact hs (by simpa using hEq)
        filter_upwards [hne a, hne b, hne (1 - a - b - c - a), hne (1 - a - b - c - b)]
          with s h1 h2 h3 h4
        by_cases hS : Sc a b c s
        · have hD : Dc a b c s := by
            intro j k hjk
            fin_cases j <;> fin_cases k <;> simp [exps] at hjk ⊢
            all_goals
              first
              | exact absurd rfl hjk
              | (intro heq; first
                | exact h1 heq
                | exact h1 heq.symm
                | exact h2 heq
                | exact h2 heq.symm
                | exact h3 (by linarith [heq])
                | exact h4 (by linarith [heq])
                | linarith [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, heq])
          simp [hS, hD]
        · simp [hS]
      simp_rw [hdrop]
      have hinner3 : ∀ a b c : ℝ,
          (∫ s : ℝ, if Sc a b c s then
              1 / (a * b * c * s * (1 - a - b - c - s)) else 0) = Gs a b c := by
        intro a b c
        by_cases hR : upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c
        · have hcpos : 0 < c := by linarith [hc1pos, hR.1]
          have hdpos : 0 < 1 - a - b - c := by nlinarith [hR.2.1, hR.2.2.1, hR.2.2.2.1, hc4three]
          have hfac : (fun s : ℝ => if Sc a b c s then
                1 / (a * b * c * s * (1 - a - b - c - s)) else 0) =
              fun s : ℝ => (1 / (a * b * c)) *
                (if c < s ∧ s < 1 - a - b - c - s then
                  1 / (s * (1 - a - b - c - s)) else 0) := by
            funext s
            by_cases hs : c < s ∧ s < 1 - a - b - c - s
            · have hS : Sc a b c s := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, hs.1, hs.2⟩
              rw [if_pos hS, if_pos hs]; field_simp [hcpos.ne', hdpos.ne']
            · have hS : ¬ Sc a b c s := fun h => hs ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
              rw [if_neg hS, if_neg hs, mul_zero]
          rw [hfac, integral_const_mul, lref_s_integral_r6v2 hcpos hdpos]
          have hGsdef : Gs a b c = if 2 * c ≤ 1 - a - b - c then
              Real.log ((1 - a - b - c - c) / c) / (a * b * c * (1 - a - b - c)) else 0 := by
            simp only [Gs]
            by_cases h2 : 2 * c ≤ 1 - a - b - c
            · rw [if_pos ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2, h2⟩, if_pos h2]
            · rw [if_neg (by rintro ⟨_, _, _, _, _, h⟩; exact h2 h), if_neg h2]
          rw [hGsdef]
          by_cases h2 : 2 * c ≤ 1 - a - b - c
          · rw [if_pos h2, if_pos h2]; field_simp [hcpos.ne', hdpos.ne']
          · rw [if_neg h2, if_neg h2, mul_zero]
        · have hSfalse : ∀ s, ¬ Sc a b c s := fun s h =>
            hR ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          have hz : (∫ s : ℝ, if Sc a b c s then
              1 / (a * b * c * s * (1 - a - b - c - s)) else 0) = 0 := by simp [hSfalse]
          have hGs0 : Gs a b c = 0 := by
            simp only [Gs]
            rw [if_neg]
            rintro ⟨h1, h2, h3, h4, h5, _⟩
            exact hR ⟨h1, h2, h3, h4, h5⟩
          rw [hz, hGs0]
      simp_rw [hinner3]
      field_simp
    · have hzero : ∀ z0 z1 z2 z3 : ℝ, K z0 z1 z2 z3 m = 0 := by
        intro z0 z1 z2 z3
        by_cases hp : 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧ 0 < z3
        · have hprod0 : z0 * z1 * z2 * z3 ≠ 0 :=
            (mul_pos (mul_pos (mul_pos hp.1 hp.2.1) hp.2.2.1) hp.2.2.2).ne'
          have hR : ¬ Reg x t ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] := by
            intro hR
            have hstd := (hReg x t _).mp hR
            have hprod_eq : z0 * z1 * z2 * z3 * (m / (z0 * z1 * z2 * z3)) = m :=
              mul_div_cancel₀ m hprod0
            have hprodpos : 0 < ∏ i : Fin 5, ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] i := by
              rw [Fin.prod_univ_five]
              have h0 : 0 < z0 := hp.1
              have h1 : 0 < z1 := hp.2.1
              have h2 : 0 < z2 := hp.2.2.1
              have h3 : 0 < z3 := hp.2.2.2
              have h4 : 0 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] 4 := by
                linarith [hstd.1 4]
              simp
              rw [hprod_eq]
              have hmpos : 0 < m := by
                have h0 : 0 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] 0 := by
                  linarith [hstd.1 0]
                have h1 : 0 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] 1 := by
                  linarith [hstd.1 1]
                have h2 : 0 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] 2 := by
                  linarith [hstd.1 2]
                have h3 : 0 < ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] 3 := by
                  linarith [hstd.1 3]
                simp at h0 h1 h2 h3 h4
                rw [← hprod_eq]; positivity
              exact hmpos
            have hYm : Y < m := by
              have hlt : Y < ∏ i : Fin 5, ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] i :=
                (Real.log_lt_log_iff hY0 hprodpos).mp hstd.2.1
              rw [Fin.prod_univ_five] at hlt
              simp at hlt
              rw [hprod_eq] at hlt; exact hlt
            have hmt : m ≤ t := by
              have hle : ∏ i : Fin 5, ![z0, z1, z2, z3, m / (z0 * z1 * z2 * z3)] i ≤ t :=
                (Real.log_le_log_iff hprodpos (by linarith)).mp hstd.2.2.1
              rw [Fin.prod_univ_five] at hle
              simp at hle
              rw [hprod_eq] at hle; exact hle
            exact hm ⟨hYm, hmt⟩
          simp [K, H0, F, hp, hR]
        · simp [K, hp]
      simp only [hzero, integral_zero, if_neg hm]
  have hOuter : (∫ m : ℝ, ∫ z0 : ℝ, ∫ z1 : ℝ, ∫ z2 : ℝ, ∫ z3 : ℝ, K z0 z1 z2 z3 m)
      = (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Gs a b c) * ∫ u in Y..t, 1 / Real.log u := by
    rw [show (∫ m : ℝ, ∫ z0 : ℝ, ∫ z1 : ℝ, ∫ z2 : ℝ, ∫ z3 : ℝ, K z0 z1 z2 z3 m)
        = ∫ m : ℝ, if Y < m ∧ m ≤ t then (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Gs a b c) /
            Real.log m else 0 from by
      apply integral_congr_ae; filter_upwards with m; exact hInner m]
    set S : ℝ := ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Gs a b c
    have h1 : (∫ m : ℝ, if Y < m ∧ m ≤ t then S / Real.log m else 0)
        = ∫ m in Set.Ioc Y t, S / Real.log m := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc Y t)
        (fun m hm => if_neg (by simpa [Set.mem_Ioc] using hm))]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro m hm
      rw [Set.mem_Ioc] at hm
      exact if_pos hm
    rw [h1, ← intervalIntegral.integral_of_le ht1]
    have h2 : (∫ m in Y..t, S / Real.log m) = S * ∫ u in Y..t, 1 / Real.log u := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro m hm
      dsimp only
      rw [div_eq_mul_inv]; ring
    exact h2
  rw [hOuter, hGs]

set_option maxHeartbeats 4000000 in
private theorem lref_k2_prefix_r6v2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((∑ p1 ∈ m.primeFactors.filter
              (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
            ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
              ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                    (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                    ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                  then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
            (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
              then 1 else 0)) -
          (∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0
                  else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                      (1 / ((1 - a - b - c) / c)) *
                        ∫ u in (1 : ℝ)..((1 - a - b - c) / c - 1),
                          (if (1 : ℝ) ≤ u then 1 / u else 0)
                    else 0) / (a * b * c ^ 2)
                else 0) *
            ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  let Reg5 : ℝ → ℝ → (Fin 5 → ℝ) → Prop := fun x' t' w =>
    (∀ j, 2 < w j) ∧
    Real.log (x' ^ (11 / 20 + ε)) < Real.log (∏ j, w j) ∧
    Real.log (∏ j, w j) ≤ Real.log t' ∧
    upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w 2) ∧
    Real.log (w 2) < Real.log (w 1) ∧ Real.log (w 1) < Real.log (w 0) ∧
    Real.log (w 0) < upperC4 ε * Real.log (∏ j, w j) ∧
    Real.log (w 2) < Real.log (w 3) ∧ Real.log (w 3) < Real.log (w 4) ∧
    (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
    ¬ upperPrimeCovered ε (Real.log (w 0) / Real.log (∏ j, w j))
      (Real.log (w 1) / Real.log (∏ j, w j)) (Real.log (w 2) / Real.log (∏ j, w j))
  let S5 : ℝ → ℝ → (Fin 5 → ℝ) → Prop := fun x t u => 0 < x ∧ 0 < t ∧ Reg5 x t u
  have hmeasR : ∀ x t : ℝ, Measurable (fun u : Fin 5 → ℝ => if Reg5 x t u then (1 : ℝ) else 0) := by
    intro x t
    have hset : MeasurableSet {w : Fin 5 → ℝ | Reg5 x t w} := by
      dsimp only [Reg5]
      unfold upperPrimeCovered upperPairRegion
      measurability
    exact Measurable.ite hset measurable_const measurable_const
  have hSmeas : ∀ x t : ℝ, Measurable (fun u : Fin 5 → ℝ =>
      @ite ℝ (S5 x t u) (Classical.propDecidable (S5 x t u)) (1 : ℝ) 0) := by
    intro x t
    by_cases hxt : 0 < x ∧ 0 < t
    · have hEq : (fun u : Fin 5 → ℝ => @ite ℝ (S5 x t u) (Classical.propDecidable (S5 x t u)) (1 : ℝ) 0) =
          (fun u : Fin 5 → ℝ => @ite ℝ (Reg5 x t u) (Classical.propDecidable (Reg5 x t u)) (1 : ℝ) 0) := by
        funext u
        have hiff : S5 x t u ↔ Reg5 x t u := by dsimp only [S5]; simp [hxt.1, hxt.2]
        by_cases hp : S5 x t u
        · have hp' : Reg5 x t u := hiff.mp hp
          simp [hp, hp']
        · have hp' : ¬ Reg5 x t u := fun h => hp (hiff.mpr h)
          simp [hp, hp']
      rw [hEq]
      exact Measurable.ite (by
        have hset : MeasurableSet {w : Fin 5 → ℝ | Reg5 x t w} := by
          dsimp only [Reg5]
          unfold upperPrimeCovered upperPairRegion
          measurability
        exact hset) measurable_const measurable_const
    · have hzero : (fun u : Fin 5 → ℝ => @ite ℝ (S5 x t u) (Classical.propDecidable (S5 x t u)) (1 : ℝ) 0) =
          fun _ => (0 : ℝ) := by
        funext u
        have hnot : ¬ S5 x t u := fun h => hxt ⟨h.1, h.2.1⟩
        exact if_neg hnot
      rw [hzero]; exact measurable_const
  have hS2 : ∀ x t : ℝ, ∀ u : Fin 5 → ℝ, S5 x t u → ∀ i, 2 < u i := by
    intro x t u hu i
    dsimp only [S5, Reg5] at hu
    exact hu.2.2.1 i
  have hSupper : ∀ x t : ℝ, ∀ u : Fin 5 → ℝ, ∀ i, S5 x t u →
      u i ≤ t / ∏ j ∈ Finset.univ.erase i, u j := by
    intro x t u i hu
    obtain ⟨hxpos, htpos, hreg⟩ := hu
    dsimp only [Reg5] at hreg
    have hgt2 := hreg.1
    have hlogt := hreg.2.2.1
    have hpos : ∀ j : Fin 5, 0 < u j := fun j => by linarith [hgt2 j]
    have hprodpos : 0 < ∏ j : Fin 5, u j := Finset.prod_pos (fun j _ => hpos j)
    have hprodle : (∏ j : Fin 5, u j) ≤ t :=
      (Real.log_le_log_iff hprodpos htpos).mp hlogt
    have hqpos : 0 < ∏ j ∈ Finset.univ.erase i, u j := Finset.prod_pos (fun j _ => hpos j)
    have huq : u i * (∏ j ∈ Finset.univ.erase i, u j) = ∏ j : Fin 5, u j :=
      Finset.mul_prod_erase (Finset.univ : Finset (Fin 5)) u (Finset.mem_univ i)
    rw [le_div_iff₀ hqpos, huq]
    exact hprodle
  have hSlow : ∀ x t : ℝ, ∀ u : Fin 5 → ℝ, ∀ i, S5 x t u →
      x ^ (11 / 200 : ℝ) ≤ u i := by
    intro x t u i hu
    obtain ⟨hxpos, htpos, hreg⟩ := hu
    dsimp only [Reg5] at hreg
    have hgt2 := hreg.1
    have hlogY := hreg.2.1
    have h4 := hreg.2.2.2.1
    have h5 := hreg.2.2.2.2.1
    have h6 := hreg.2.2.2.2.2.1
    have h8 := hreg.2.2.2.2.2.2.2.2.1
    have h9 := hreg.2.2.2.2.2.2.2.2.2.1
    have hui2 : (2 : ℝ) < u i := hgt2 i
    by_cases hx1 : x ≤ 1
    · have hlow : x ^ (11 / 200 : ℝ) ≤ 1 :=
        Real.rpow_le_one hxpos.le hx1 (by norm_num)
      linarith
    · push Not at hx1
      have hc1ge : (1 / 10 : ℝ) ≤ upperC1 ε := by unfold upperC1; norm_num; linarith
      have hlogx : 0 < Real.log x := Real.log_pos hx1
      have hlogYeq : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x :=
        Real.log_rpow hxpos _
      have hprodpos : 0 < ∏ j : Fin 5, u j := Finset.prod_pos (fun j _ => by linarith [hgt2 j])
      have hc1pos : 0 < upperC1 ε := lt_of_lt_of_le (by norm_num) hc1ge
      have hc2lt : upperC1 ε * Real.log (x ^ (11 / 20 + ε)) <
          upperC1 ε * Real.log (∏ j : Fin 5, u j) :=
        mul_lt_mul_of_pos_left hlogY hc1pos
      have hlogu2 : upperC1 ε * Real.log (x ^ (11 / 20 + ε)) ≤ Real.log (u 2) :=
        le_trans hc2lt.le h4
      have hYlow : (11 / 200 : ℝ) * Real.log x ≤
          upperC1 ε * Real.log (x ^ (11 / 20 + ε)) := by
        rw [hlogYeq]
        have hmul : (1 / 10 : ℝ) * (11 / 20) ≤ upperC1 ε * (11 / 20 + ε) := by
          have h1 := mul_le_mul hc1ge (by linarith : (11 / 20 : ℝ) ≤ 11 / 20 + ε)
            (by norm_num) (le_trans (by norm_num) hc1ge)
          linarith
        have h2 : ((1 / 10 : ℝ) * (11 / 20)) * Real.log x ≤
            (upperC1 ε * (11 / 20 + ε)) * Real.log x :=
          mul_le_mul_of_nonneg_right hmul hlogx.le
        nlinarith
      have hlogui : Real.log (u 2) ≤ Real.log (u i) := by
        fin_cases i <;> simp
        · linarith
        · linarith
        · linarith
        · linarith
      have hloglow : (11 / 200 : ℝ) * Real.log x ≤ Real.log (u i) :=
        le_trans hYlow (le_trans hlogu2 hlogui)
      have hlogxr : Real.log (x ^ (11 / 200 : ℝ)) = (11 / 200 : ℝ) * Real.log x :=
        Real.log_rpow hxpos _
      rw [← hlogxr] at hloglow
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _)
        (lt_trans (by norm_num) hui2)).mp hloglow
  have hRegConv : ∀ (x t : ℝ) (w : Fin 5 → ℝ), Reg5 x t w ↔
      (∀ j, 2 < w j) ∧
      Real.log (x ^ (11 / 20 + ε)) < Real.log (∏ j, w j) ∧
      Real.log (∏ j, w j) ≤ Real.log t ∧
      upperC1 ε * Real.log (∏ j, w j) ≤ Real.log (w ⟨2, by omega⟩) ∧
      Real.log (w ⟨2, by omega⟩) < Real.log (w ⟨1, by omega⟩) ∧
      Real.log (w ⟨1, by omega⟩) < Real.log (w ⟨0, by omega⟩) ∧
      Real.log (w ⟨0, by omega⟩) < upperC4 ε * Real.log (∏ j, w j) ∧
      (∀ j : Fin 5, 3 ≤ j.val → Real.log (w ⟨2, by omega⟩) < Real.log (w j)) ∧
      (∀ j : Fin 5, 3 ≤ j.val → ∀ hj : j.val + 1 < 5,
        Real.log (w j) < Real.log (w ⟨j.val + 1, hj⟩)) ∧
      (∀ j k : Fin 5, j ≠ k → Real.log (w j) ≠ Real.log (w k)) ∧
      ¬ upperPrimeCovered ε
        (Real.log (w ⟨0, by omega⟩) / Real.log (∏ j, w j))
        (Real.log (w ⟨1, by omega⟩) / Real.log (∏ j, w j))
        (Real.log (w ⟨2, by omega⟩) / Real.log (∏ j, w j)) := by
    intro x t w
    dsimp only [Reg5]
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
      refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, h10, ?_⟩
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · intro j hj
        fin_cases j <;> simp at hj ⊢
        all_goals first | (simpa using h8) | (simpa using lt_trans h8 h9)
      · intro j hj hj'
        fin_cases j <;> simp at hj hj' ⊢
        all_goals simpa using h9
      · simpa using h11
    · intro h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
      refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, h10, ?_⟩
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · have := h8 3 (by norm_num); simpa using this
      · have := h9 3 (by norm_num) (by norm_num); simpa using this
      · simpa using h11
  have hRoot : ∀ x t : ℝ, ∀ i : Fin 5, ∀ u : Fin 4 → ℝ, (∀ j, 2 ≤ u j) →
      ∃ R : Finset ℝ, R.card ≤ 220 ∧ (2 : ℝ) ∈ R ∧ t / (∏ j, u j) ∈ R ∧
        ∀ v w : ℝ, 2 < v → 2 < w →
          (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) →
            (S5 x t (i.insertNth v u) ↔ S5 x t (i.insertNth w u)) := by
    intro x t i u hu
    by_cases hxt : 0 < x ∧ 0 < t
    · obtain ⟨hxpos, htpos⟩ := hxt
      have hregroot := omg_region_root_r6v2 (m := 4) (by norm_num) (by norm_num) hε8 x t i u hu
        (fun w => Reg5 x t w) (hRegConv x t)
      obtain ⟨R, hcard, h2R, hmemR, hcell⟩ := hregroot
      refine ⟨R, hcard, h2R, hmemR, fun v w hv hw hcellvw => ?_⟩
      have hiffv : ∀ z, S5 x t (i.insertNth z u) ↔ Reg5 x t (i.insertNth z u) := by
        intro z; dsimp only [S5]; simp [hxpos, htpos]
      rw [hiffv v, hiffv w]
      exact hcell v w hv hw hcellvw
    · refine ⟨{2, t / (∏ j : Fin 4, u j)}, ?_, by simp, by simp, ?_⟩
      · have hcard : ({2, t / (∏ j : Fin 4, u j)} : Finset ℝ).card ≤ 2 := by
          have := Finset.card_insert_le (2 : ℝ) {t / (∏ j : Fin 4, u j)}
          simpa using this
        omega
      · intro v w hv hw _
        have hfalse : ∀ z, ¬ S5 x t (i.insertNth z u) := by
          intro z hz; exact hxt ⟨hz.1, hz.2.1⟩
        exact iff_of_false (hfalse v) (hfalse w)
  obtain ⟨C0, hC0⟩ := lref_change_of_variables_five_r6v2 hε hε8
    (fun x' t' w => Reg5 x' t' w) (fun x' t' w => by dsimp only [Reg5]; exact Iff.rfl)
  obtain ⟨C1, hC1⟩ := omg_mixed_prime_vs_log_bound_r6v2 (m := 4) (N := 220) hε hε8
    prime_count_interval_log_saving_proved S5 hSmeas hS2 hSupper hSlow hRoot hA
  refine ⟨max (max C0 C1) (Real.exp 30), fun x hx t ht1 ht2 => ?_⟩
  have hxC0 : C0 ≤ x := le_trans (le_trans (le_max_left C0 C1) (le_max_left _ _)) hx
  have hxC1 : C1 ≤ x := le_trans (le_trans (le_max_right C0 C1) (le_max_left _ _)) hx
  have hxe : Real.exp 30 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 30) hxe
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have htpos : 0 < t := lt_of_lt_of_le hY0 ht1
  have hE := hC1 x hxC1 t ht1 ht2
  have hS_eq : ∀ (μ : Measure (Fin 5 → ℝ)),
      (∫ u, @ite ℝ (S5 x t u) (Classical.propDecidable (S5 x t u)) (1 : ℝ) 0 ∂μ) =
      (∫ u, @ite ℝ (Reg5 x t u) (Classical.propDecidable (Reg5 x t u)) (1 : ℝ) 0 ∂μ) := by
    intro μ
    apply integral_congr_ae
    filter_upwards with u
    have hiff : S5 x t u ↔ Reg5 x t u := by dsimp only [S5]; simp [hx0, htpos]
    by_cases hp : S5 x t u
    · have hp' : Reg5 x t u := hiff.mp hp
      simp [hp, hp']
    · have hp' : ¬ Reg5 x t u := fun h => hp (hiff.mpr h)
      simp [hp, hp']
  rw [hS_eq _, hS_eq _] at hE
  have hpi : (∫ u, @ite ℝ (Reg5 x t u) (Classical.propDecidable (Reg5 x t u)) (1 : ℝ) 0 ∂ Measure.pi (fun _ : Fin 5 =>
      (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), Measure.dirac (p : ℝ))))
      = ∑ p4 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                ∑ p0 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                  @ite ℝ (Reg5 x t ![p0, p1, p2, p3, p4]) (Classical.propDecidable (Reg5 x t ![p0, p1, p2, p3, p4])) (1 : ℝ) 0 := by
    rw [lref_pi_prime_five_r6v2 (t := t)
      (F := fun u : Fin 5 → ℝ => @ite ℝ (Reg5 x t u) (Classical.propDecidable (Reg5 x t u)) (1 : ℝ) 0)
      (by
        have hset : MeasurableSet {w : Fin 5 → ℝ | Reg5 x t w} := by
          dsimp only [Reg5]
          unfold upperPrimeCovered upperPairRegion
          measurability
        exact Measurable.ite hset measurable_const measurable_const)
      (C := 1) (by intro u; by_cases h : Reg5 x t u <;> simp [h])]
  have hsum5 := lref_sum_eq_five_r6v2 hε hε8 x t hxe ht1 ht2
    (fun w : Fin 5 → ℝ => Reg5 x t w) (fun w => by dsimp only [Reg5]; exact Iff.rfl)
  have hlogVal := hC0 x hxC0 t ht1 ht2
  rw [hpi, hlogVal] at hE
  rw [← hsum5] at hE
  have hlogx30 : (30 : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 30) hxe
  have hlnn : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hC1le : C1 ≤ max (max C0 C1) (Real.exp 30) :=
    le_trans (le_max_right C0 C1) (le_max_left _ _)
  have hmono : C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max (max C0 C1) (Real.exp 30) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply mul_le_mul_of_nonneg_right
    · apply mul_le_mul_of_nonneg_right hC1le hY0.le
    · exact hlnn
  exact le_trans hE hmono

private lemma lref_prefix_log_weight_abel_r6v2 (f : ℕ → ℝ) (d E Y : ℝ) (hY : 2 ≤ Y)
    (h : ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t), f m -
        d * ∫ u in Y..t, 1 / Real.log u| ≤ E) :
    ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
          Real.log (m : ℝ) * f m - d * (t - Y)| ≤ E * (Real.log (2 * Y) + 1) := by
  intro t hYt ht
  have hY0 : 0 ≤ Y := by linarith
  have ht0 : 0 ≤ t := by linarith
  set c : ℕ → ℝ := fun k => if ⌊Y⌋₊ < k then f k else 0 with hc
  set li : ℝ → ℝ := fun u => ∫ w in Y..u, 1 / Real.log w with hli
  have hF : ∀ u : ℝ, Y ≤ u → u ≤ 2 * Y → ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ u), f m := by
    intro u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    rw [hc, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans h1 (Nat.floor_le_floor hu2)⟩, (Nat.le_floor_iff hu0).mp h1⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨Nat.le_floor h3, h1⟩
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor ht)⟩, (Nat.le_floor_iff ht0).mp h2⟩
  have hcont : ∀ u : ℝ, 1 < u → ContinuousAt (fun w : ℝ => 1 / Real.log w) u := by
    intro u hu
    have hl : Real.log u ≠ 0 := (Real.log_pos hu).ne'
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) hl
  have hii : ∀ u : ℝ, Y ≤ u →
      IntervalIntegrable (fun w : ℝ => 1 / Real.log w) MeasureTheory.volume Y u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    intro w hw
    rw [Set.uIcc_of_le hu] at hw
    exact (hcont w (by linarith [hw.1])).continuousWithinAt
  have hmeas : Measurable (fun w : ℝ => 1 / Real.log w) := measurable_const.div Real.measurable_log
  have hdli : ∀ u : ℝ, Y ≤ u → HasDerivAt li (1 / Real.log u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right (hii u hu)
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hcont u (by linarith))
  have hG : ∀ u ∈ Set.uIcc Y t,
      HasDerivAt (fun u => Real.log u * li u - (u - Y)) (u⁻¹ * li u) u := by
    intro u hu
    rw [Set.uIcc_of_le hYt] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    have hl : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have h1 := (Real.hasDerivAt_log (ne_of_gt (by linarith))).mul (hdli u hu.1)
    have h2 := h1.sub ((hasDerivAt_id u).sub_const Y)
    exact h2.congr_deriv (by rw [mul_one_div_cancel hl]; ring)
  have hint1 : IntervalIntegrable (fun u => u⁻¹ * li u) MeasureTheory.volume Y t := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu' := hu
    rw [Set.uIcc_of_le hYt] at hu'
    have h0 : u ≠ 0 := ne_of_gt (by linarith [hu'.1])
    exact ((continuousAt_inv₀ h0).mul (hdli u hu'.1).continuousAt).continuousWithinAt
  have hibp : ∫ u in Y..t, u⁻¹ * li u = Real.log t * li t - (t - Y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint1]
    simp [hli]
  have hdi : MeasureTheory.IntegrableOn (deriv Real.log) (Set.Icc Y t) := by
    rw [Real.deriv_log']
    exact (continuousOn_inv₀.mono
      (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))).integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := Real.log) hY0 hYt
    (fun u hu => Real.differentiableAt_log (ne_of_gt (by linarith [hu.1]))) hdi
  have hint2 : IntervalIntegrable (fun u => u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
      MeasureTheory.volume Y t := by
    have h2 := integrableOn_mul_sum_Icc c (m := 0) hY0 hdi
    rw [Real.deriv_log'] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hYt).mpr h2
  have hzero : ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, c k = 0 := Finset.sum_eq_zero (fun k hk => by
    have hk' : ¬ ⌊Y⌋₊ < k := not_lt.mpr (Finset.mem_Icc.mp hk).2
    simp [hc, hk'])
  rw [hzero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hYt] at hab
  simp only [Real.deriv_log] at hab
  have hlhs : ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
      Real.log (m : ℝ) * f m = ∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, Real.log (k : ℝ) * c k := by
    rw [hset]
    exact Finset.sum_congr rfl (fun k hk => by simp [hc, (Finset.mem_Ioc.mp hk).1])
  have hR : ∀ u, Y ≤ u → u ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ E :=
    fun u h1 h2 => by
      have h3 := h u h1 (le_trans h2 ht)
      rwa [← hF u h1 (le_trans h2 ht)] at h3
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hR Y le_rfl hYt)
  have hsplit : ∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u) =
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) -
        d * (Real.log t * li t - (t - Y)) := by
    rw [← hibp, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint2 (hint1.const_mul d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  have hbd : |∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)| ≤ E := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := t) (C := E / Y)
      (f := fun u => u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) (fun u hu => by
        rw [Set.uIoc_of_le hYt] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
        have h1 : u⁻¹ ≤ Y⁻¹ := inv_anti₀ (by linarith) hu.1.le
        calc u⁻¹ * |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ Y⁻¹ * E :=
              mul_le_mul h1 (hR u hu.1.le hu.2) (abs_nonneg _) (by positivity)
          _ = E / Y := by ring)
    rw [Real.norm_eq_abs] at h5
    refine le_trans h5 ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t - Y), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : t - Y ≤ Y) hE0]
  rw [hlhs, hab]
  have hfin : Real.log t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * (t - Y) =
      Real.log t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - d * li t) +
        -(∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) := by
    rw [hsplit]
    ring
  rw [hfin]
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlt2 : Real.log t ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) ht
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hlt]
  have h6 := mul_le_mul_of_nonneg_left (hR t hYt le_rfl) hlt
  have h7 := mul_le_mul_of_nonneg_right hlt2 hE0
  linarith

private lemma lref_prefix_segment_card_r6v2 (Y t : ℝ) (hY : 0 ≤ Y) (hYt : Y ≤ t) (ht : t ≤ 2 * Y) :
    |(((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t)).card : ℝ) - (t - Y)| ≤ 1 := by
  have ht0 : 0 ≤ t := le_trans hY hYt
  have hfl : ⌊Y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hYt
  have hfl2 : ⌊t⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor ht
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 hfl2⟩, (Nat.le_floor_iff ht0).mp h2⟩
  rw [hset, Nat.card_Ioc, Nat.cast_sub hfl]
  have a1 := Nat.floor_le ht0
  have a2 := Nat.lt_floor_add_one t
  have a3 := Nat.floor_le hY
  have a4 := Nat.lt_floor_add_one Y
  rw [abs_le]
  constructor <;> linarith

private lemma lref_prime_cofactor_core_r6v2 (S : Finset ℕ) (f : ℕ → ℝ) (d L t Y B : ℝ) (hL : 1 ≤ L)
    (hB : 0 ≤ B)
    (hW : |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ B * (L + 2))
    (hcard : |(S.card : ℝ) - (t - Y)| ≤ 1) :
    ‖∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ))‖ ≤
      3 * B + |d| := by
  have hL0 : 0 < L := by linarith
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ)))
      = ((∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsum : ∑ m ∈ S, Real.log (m : ℝ) / L * f m = (1 / L) * ∑ m ∈ S, Real.log (m : ℝ) * f m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have e : ∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) =
      (1 / L) * (∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)) +
        (d / L) * ((t - Y) - (S.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), abs_div, abs_of_pos hL0]
  have h1 : 1 / L * |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ 3 * B := by
    calc _ ≤ 1 / L * (B * (L + 2)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ 1 / L * (B * (3 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) (by positivity)
      _ = 3 * B := by field_simp
  have h2 : |d| / L * |(t - Y) - (S.card : ℝ)| ≤ |d| := by
    have hc : |(t - Y) - (S.card : ℝ)| ≤ 1 := by rw [abs_sub_comm]; exact hcard
    calc _ ≤ |d| / L * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ |d| := by rw [mul_one]; exact div_le_self (abs_nonneg d) hL
  linarith

set_option maxHeartbeats 800000 in
private lemma lref_composite_bound_of_prefix_r6v2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hprefix :
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
            t ≤ 2 * x ^ (11 / 20 + ε) →
              |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
                    ((∑ p1 ∈ m.primeFactors.filter
                        (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                      ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                          (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                        ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                            (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                          if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                              (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                               ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                            then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                      (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                        then 1 else 0)) -
                  (∫ a in upperGridReal 0..upperGridReal 64,
                    ∫ b in upperGridReal 0..upperGridReal 64,
                      ∫ c in upperGridReal 0..upperGridReal 64,
                        if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                            ¬ upperPrimeCovered ε a b c then
                          if (1 - a - b - c) / c < 1 then 0 else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                          (1 / ((1 - a - b - c) / c)) *
                            ∫ u in (1 : ℝ)..((1 - a - b - c) / c - 1),
                              (if (1 : ℝ) ≤ u then 1 / u else 0)
                        else 0) / (a * b * c ^ 2)
                        else 0) *
                    ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u| ≤
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                          (1 / ((1 - a - b - c) / c)) *
                            ∫ u in (1 : ℝ)..((1 - a - b - c) / c - 1),
                              (if (1 : ℝ) ≤ u then 1 / u else 0)
                        else 0) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := hprefix (A + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := upper_self_scaled_power_saving hε hε8 A hA
    |∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else (if ((0 : ℕ) : ℝ) + 2 ≤ (1 - a - b - c) / c then
                          (1 / ((1 - a - b - c) / c)) *
                            ∫ u in (1 : ℝ)..((1 - a - b - c) / c - 1),
                              (if (1 : ℝ) ≤ u then 1 / u else 0)
                        else 0) / (a * b * c ^ 2)
                  else 0|
  refine ⟨max C2 (Real.exp 2) + 3 * |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hm0 : (0 : ℝ) ≤ max C2 (Real.exp 2) := le_trans (Real.exp_pos 2).le (le_max_right _ _)
  have hxC2 : C2 ≤ x := by
    linarith [le_max_left C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxe : Real.exp 2 ≤ x := by
    linarith [le_max_right C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL : 1 ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]
    nlinarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have h1 := Real.add_one_le_exp (Real.log (x ^ (11 / 20 + ε)))
    rw [Real.exp_log hY0] at h1
    linarith
  have hlA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hlA1 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlA10 : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by positivity
  have hpre : ∀ s : ℝ, x ^ (11 / 20 + ε) ≤ s → s ≤ 2 * x ^ (11 / 20 + ε) → _ ≤
      |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := fun s hs1 hs2 =>
    le_trans (hC1 x hxC1 s hs1 hs2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0.le) hlA10)
  have hW := lref_prefix_log_weight_abel_r6v2 _ _ _ _ hY2 hpre t htl htu
  have hlog2 : Real.log (2 * x ^ (11 / 20 + ε)) + 1 ≤ Real.log (x ^ (11 / 20 + ε)) + 2 := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith [Real.log_two_lt_d9]
  have hW' := le_trans hW (mul_le_mul_of_nonneg_left hlog2 hB0)
  have hcard := lref_prefix_segment_card_r6v2 (x ^ (11 / 20 + ε)) t hY0.le htl htu
  refine le_trans (lref_prime_cofactor_core_r6v2 _ _ _ _ t (x ^ (11 / 20 + ε)) _ hL hB0 hW' hcard) ?_
  have hc1 : upperC1 ε ≤ 1 := by unfold upperC1; norm_num; linarith
  have hYp : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hd := hC2 x hxC2
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0.le hlA0
  have h3 : |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) ≤
      |C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlA1 hY0.le) (abs_nonneg _)
  have h4 : ∀ D : ℝ, 0 ≤ D → D * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤
      C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) → D ≤ C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun D hD h => by nlinarith [mul_le_mul_of_nonneg_left hYp hD]
  have h5 := h4 _ (abs_nonneg _) hd
  have h6 : C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hYL
  have h7 : 0 ≤ max C2 (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_nonneg hm0 hYL
  calc _ ≤ 3 * (|C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by linarith
    _ ≤ (max C2 (Real.exp 2) + 3 * |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        linarith
    _ = _ := by ring

/-- LEAF: Baker Harman Pintz 1997, Section 5 page 53, the deleted density on the cofactors
n4 with exactly 2 prime factors counted with multiplicity, the k = 2 term of the Buchstab sum.
The statement is LEAF k = 2 of
`SPLIT_upper_self_scaled_deleted_composite_cofactor_omega`, with `upperBuchstabTerm 2` written
unfolded as `if 2 ≤ u then (1 / u) * ∫ t in 1..(u - 1), (if 1 ≤ t then 1 / t else 0) else 0`. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_two_bound_leaf
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else (if ((0 : ℕ) : ℝ) + 2 ≤ ((1 - a - b - c) / c) then
                        (1 / ((1 - a - b - c) / c)) *
                          ∫ t in (1 : ℝ)..((1 - a - b - c) / c - 1),
                            (if (1 : ℝ) ≤ t then 1 / t else 0)
                      else 0) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact lref_composite_bound_of_prefix_r6v2 hε hε8 (lref_k2_prefix_r6v2 hε hε8)

end LeanLab.BHP1997.Upper312Route

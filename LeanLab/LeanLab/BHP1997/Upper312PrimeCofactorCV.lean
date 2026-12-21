/-
Helper module: change of variables for the prime cofactor prefix count.
Extracted from the proved working file Upper312PrimeCofactorProofs.lean; no defs, no sorries.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving


namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open MeasureTheory

private lemma s219f_c4_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4; nlinarith [hε8]


private lemma s219f_rpow_prod {m a b c d : ℝ} (hm0 : 0 < m) (hs : a + b + c + d = 1) :
    m ^ a * m ^ b * m ^ c * m ^ d = m := by
  rw [← Real.rpow_add hm0 a b, ← Real.rpow_add hm0 (a + b) c,
    ← Real.rpow_add hm0 (a + b + c) d, hs, Real.rpow_one]


private lemma s219f_adm_rpow {ε x t m a b c d : ℝ} (hm : 1 < m) (hs : a + b + c + d = 1) :
    (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (m ^ a) (m ^ b) (m ^ c) (m ^ d) ↔
      (x ^ (11 / 20 + ε) < m ∧ m ≤ t ∧ upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ c < d) := by
  have hm0 : 0 < m := by linarith
  have hσ : (0 : ℝ) < Real.log m := Real.log_pos hm
  have hprod := s219f_rpow_prod hm0 hs
  have hdiv : ∀ y : ℝ, Real.log (m ^ y) / Real.log m = y := by
    intro y
    rw [Real.log_rpow hm0 y, mul_div_cancel_right₀ _ hσ.ne']
  have key : ∀ {y z : ℝ}, m ^ y ≤ m ^ z ↔ y ≤ z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact le_of_mul_le_mul_right h1 hσ
    · intro h
      exact Real.rpow_le_rpow_of_exponent_le hm.le h
  have key' : ∀ {y z : ℝ}, m ^ y < m ^ z ↔ y < z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact lt_of_mul_lt_mul_right h1 hσ.le
    · intro h
      exact Real.rpow_lt_rpow_of_exponent_lt hm h
  try dsimp only
  rw [hprod, hdiv a, hdiv b, hdiv c]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr key (and_congr key'
    (and_congr key' (and_congr key' (and_congr Iff.rfl key'))))))


private lemma s219f_c4_le_grid {ε : ℝ} (hε : 0 ≤ ε) :
    upperC4 ε ≤ upperGridReal 64 := by
  have h : (1 : ℝ) / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - 0
      ≤ (49996 + 879 * 64 : ℝ) / 400000 := by
    norm_num
  simp only [upperGridReal, upperGridPoint, upperC4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith


private lemma s219f_adm_box_mem {ε x t u1 u2 u3 v : ℝ}
    (hY2 : 2 ≤ x ^ (11 / 20 + ε)) (hY3 : 3 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε)
    (hc1pos : 0 < upperC1 ε) (hc4le1 : upperC4 ε ≤ 1)
    (hadm : (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v) :
    u1 ∈ Set.Ioc (2 : ℝ) t ∧ u2 ∈ Set.Ioc (2 : ℝ) t ∧ u3 ∈ Set.Ioc (2 : ℝ) t ∧
      v ∈ Set.Ioc (2 : ℝ) t := by
  try dsimp only at hadm
  obtain ⟨hmY, hmt, hc1, hu3u2, hu2u1, hu1c4, -, hu3v⟩ := hadm
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hm3 : (3 : ℝ) ≤ (u1 * u2 * u3 * v) ^ upperC1 ε :=
    le_trans hY3 (Real.rpow_le_rpow hY0 hmY.le hc1pos.le)
  have hm1 : (1 : ℝ) < u1 * u2 * u3 * v := by linarith
  have hu3 : 2 < u3 := by linarith
  have hu2 : 2 < u2 := by linarith
  have hu1 : 2 < u1 := by linarith
  have hv : 2 < v := by linarith
  have hu1t : u1 ≤ t := by
    have hle : (u1 * u2 * u3 * v) ^ upperC4 ε ≤ (u1 * u2 * u3 * v) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le hc4le1
    rw [Real.rpow_one] at hle
    linarith
  have h12 : (4 : ℝ) < u1 * u2 := by nlinarith [hu1, hu2]
  have h123 : (8 : ℝ) < u1 * u2 * u3 := by nlinarith [h12, hu3]
  have hprod : (1 : ℝ) ≤ u1 * u2 * u3 := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hvle : v ≤ u1 * u2 * u3 * v := by
    have h := mul_le_mul_of_nonneg_right hprod hv0.le
    simpa using h
  exact ⟨⟨hu1, hu1t⟩, ⟨hu2, by linarith⟩, ⟨hu3, by linarith⟩, ⟨hv, by linarith⟩⟩



private lemma priv_integral_exp_mul_subst {L : ℝ} (hL : 0 < L) (G : ℝ → ℝ)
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
    have : (∫ s : ℝ, Real.exp s * G (Real.exp s)) =
        (L * ∫ a : ℝ, Real.exp (L * a) * G (Real.exp (L * a))) := by
      rw [h]
      field_simp [hL.ne']
    exact this
  rw [h1, h2, h3, ← integral_const_mul]

private lemma priv_integral_div_scale {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ) :
    (∫ v : ℝ, G v) = c⁻¹ * ∫ m : ℝ, G (m / c) := by
  have h := Measure.integral_comp_div (g := G) c
  rw [abs_of_pos hc, smul_eq_mul] at h
  rw [h]
  field_simp [hc.ne']

private lemma priv_integral_three_exp {L : ℝ} (hL : 0 < L)
    (G : ℝ → ℝ → ℝ → ℝ)
    (hG : ∀ u1 u2 u3, (u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0) → G u1 u2 u3 = 0) :
    (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, G u1 u2 u3)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
          (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
            ((L * Real.exp (L * c)) *
              G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) := by
  have h3 : ∀ u1 u2 : ℝ, (∫ u3 : ℝ, G u1 u2 u3)
      = ∫ c : ℝ, L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c))) := by
    intro u1 u2
    exact priv_integral_exp_mul_subst hL (fun u3 => G u1 u2 u3)
      (fun u3 hu3 => hG u1 u2 u3 (Or.inr (Or.inr hu3)))
  have hH2 : ∀ u1 u2 : ℝ, u2 ≤ 0 →
      (∫ c : ℝ, L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c)))) = 0 := by
    intro u1 u2 hu2
    have hzero : (fun c : ℝ => L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c))))
        = fun _ => 0 := by
      funext c
      rw [hG u1 u2 (Real.exp (L * c)) (Or.inr (Or.inl hu2))]
      ring
    rw [hzero]
    simp
  have h2 : ∀ u1 : ℝ,
      (∫ u2 : ℝ, ∫ c : ℝ, L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c))))
        = ∫ b : ℝ, L * (Real.exp (L * b) *
            (∫ c : ℝ, L * (Real.exp (L * c) *
              G u1 (Real.exp (L * b)) (Real.exp (L * c))))) := by
    intro u1
    exact priv_integral_exp_mul_subst hL
      (fun u2 => ∫ c : ℝ, L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c))))
      (fun u2 hu2 => hH2 u1 u2 hu2)
  have hH1 : ∀ u1 : ℝ, u1 ≤ 0 →
      (∫ b : ℝ, L * (Real.exp (L * b) *
          (∫ c : ℝ, L * (Real.exp (L * c) *
            G u1 (Real.exp (L * b)) (Real.exp (L * c)))))) = 0 := by
    intro u1 hu1
    have h0 : ∀ b : ℝ, (∫ c : ℝ, L * (Real.exp (L * c) *
        G u1 (Real.exp (L * b)) (Real.exp (L * c)))) = 0 := by
      intro b
      have hzero : (fun c : ℝ => L * (Real.exp (L * c) *
          G u1 (Real.exp (L * b)) (Real.exp (L * c)))) = fun _ => 0 := by
        funext c
        rw [hG u1 (Real.exp (L * b)) (Real.exp (L * c)) (Or.inl hu1)]
        ring
      rw [hzero]
      simp
    have hz2 : (fun b : ℝ => L * (Real.exp (L * b) *
        (∫ c : ℝ, L * (Real.exp (L * c) *
          G u1 (Real.exp (L * b)) (Real.exp (L * c)))))) = fun _ => 0 := by
      funext b
      rw [h0 b]
      ring
    rw [hz2]
    simp
  have h1 : (∫ u1 : ℝ, ∫ b : ℝ, L * (Real.exp (L * b) *
          (∫ c : ℝ, L * (Real.exp (L * c) *
            G u1 (Real.exp (L * b)) (Real.exp (L * c))))))
        = ∫ a : ℝ, L * (Real.exp (L * a) *
            (∫ b : ℝ, L * (Real.exp (L * b) *
              (∫ c : ℝ, L * (Real.exp (L * c) *
                G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))))) := by
    exact priv_integral_exp_mul_subst hL
      (fun u1 => ∫ b : ℝ, L * (Real.exp (L * b) *
        (∫ c : ℝ, L * (Real.exp (L * c) *
          G u1 (Real.exp (L * b)) (Real.exp (L * c))))))
      (fun u1 hu1 => hH1 u1 hu1)
  calc (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, G u1 u2 u3)
      = ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ c : ℝ,
          L * (Real.exp (L * c) * G u1 u2 (Real.exp (L * c))) := by
        simp_rw [h3]
    _ = ∫ u1 : ℝ, ∫ b : ℝ, L * (Real.exp (L * b) *
          (∫ c : ℝ, L * (Real.exp (L * c) *
            G u1 (Real.exp (L * b)) (Real.exp (L * c))))) := by
        simp_rw [h2]
    _ = ∫ a : ℝ, L * (Real.exp (L * a) *
          (∫ b : ℝ, L * (Real.exp (L * b) *
            (∫ c : ℝ, L * (Real.exp (L * c) *
              G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))))) := h1
    _ = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
          (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
            ((L * Real.exp (L * c)) *
              G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) := by
        apply integral_congr_ae
        filter_upwards with a
        have hb : ∀ b : ℝ,
            (∫ c : ℝ, L * (Real.exp (L * c) *
                G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))
              = ∫ c : ℝ,
                  (L * Real.exp (L * c)) *
                    G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)) := by
          intro b
          apply integral_congr_ae
          filter_upwards with c
          ring
        have hb2 : ∀ b : ℝ,
            (L * Real.exp (L * a)) * (L * Real.exp (L * b)) *
              (∫ c : ℝ, L * (Real.exp (L * c) *
                G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))
              = ∫ c : ℝ,
                  (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
                    ((L * Real.exp (L * c)) *
                      G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) := by
          intro b
          obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun c : ℝ =>
              L * (Real.exp (L * c) *
                G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))) := ⟨_, rfl⟩
          rw [show (∫ c : ℝ, L * (Real.exp (L * c) *
                G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) =
              ∫ c : ℝ, f c from by rw [hf]]
          rw [← MeasureTheory.integral_const_mul (μ := volume)
            ((L * Real.exp (L * a)) * (L * Real.exp (L * b))) f]
          apply integral_congr_ae
          filter_upwards with c
          rw [hf]
          ring
        calc L * (Real.exp (L * a) *
              (∫ b : ℝ, L * (Real.exp (L * b) *
                (∫ c : ℝ, L * (Real.exp (L * c) *
                  G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))))))
            = (L * Real.exp (L * a)) *
              (∫ b : ℝ, L * (Real.exp (L * b) *
                (∫ c : ℝ, L * (Real.exp (L * c) *
                  G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))))) := by
              ring
          _ = ∫ b : ℝ, (L * Real.exp (L * a)) *
              (L * (Real.exp (L * b) *
                (∫ c : ℝ, L * (Real.exp (L * c) *
                  G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))))) := by
              rw [MeasureTheory.integral_const_mul (μ := volume)
                (L * Real.exp (L * a))
                (fun b : ℝ => L * (Real.exp (L * b) *
                  (∫ c : ℝ, L * (Real.exp (L * c) *
                    G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))))]
          _ = ∫ b : ℝ, ∫ c : ℝ,
                (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
                  ((L * Real.exp (L * c)) *
                    G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) := by
              apply integral_congr_ae
              filter_upwards with b
              rw [show (L * Real.exp (L * a)) *
                  (L * (Real.exp (L * b) *
                    (∫ c : ℝ, L * (Real.exp (L * c) *
                      G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))))))
                = (L * Real.exp (L * a)) * (L * Real.exp (L * b)) *
                  (∫ c : ℝ, L * (Real.exp (L * c) *
                    G (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)))) by ring]
              exact hb2 b

private lemma priv_integral_three_eq_prod (F : ℝ → ℝ → ℝ → ℝ)
    (hF : Integrable (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) volume) :
    (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, F u1 u2 u3)
      = ∫ z : (ℝ × ℝ) × ℝ, F z.1.1 z.1.2 z.2 := by
  have h1 : (∫ z : (ℝ × ℝ) × ℝ, F z.1.1 z.1.2 z.2)
      = ∫ x : ℝ × ℝ, ∫ u3 : ℝ, F x.1 x.2 u3 := by
    simpa only [Measure.volume_eq_prod] using
      (MeasureTheory.integral_prod (μ := volume) (ν := volume)
        (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) hF)
  have h2int : Integrable (fun x : ℝ × ℝ => ∫ u3 : ℝ, F x.1 x.2 u3) volume := by
    simpa only [Measure.volume_eq_prod] using
      (Integrable.integral_prod_left (μ := volume) (ν := volume)
        (f := fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) hF)
  have h2 : (∫ x : ℝ × ℝ, ∫ u3 : ℝ, F x.1 x.2 u3)
      = ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, F u1 u2 u3 := by
    have hh := MeasureTheory.integral_prod (μ := volume) (ν := volume)
      (fun x : ℝ × ℝ => ∫ u3 : ℝ, F x.1 x.2 u3) h2int
    simpa only [Measure.volume_eq_prod] using hh
  rw [h1, h2]

private lemma priv_integral_four_reorder (H : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hInt : Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
        H z.1.1.1 z.1.1.2 z.1.2 z.2) volume)
    (hslice : ∀ m : ℝ, Integrable (fun x : (ℝ × ℝ) × ℝ =>
        H x.1.1 x.1.2 x.2 m) volume) :
    (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, H u1 u2 u3 m)
      = ∫ m : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, H u1 u2 u3 m := by
  let F : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun x m => H x.1.1 x.1.2 x.2 m
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    change Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      H z.1.1.1 z.1.1.2 z.1.2 z.2) (volume.prod volume)
    simpa only [Measure.volume_eq_prod] using hInt
  have hswap := MeasureTheory.integral_integral_swap (μ := volume) (ν := volume)
    (f := F) hF
  have hL : (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, H u1 u2 u3 m)
      = ∫ x : (ℝ × ℝ) × ℝ, ∫ m : ℝ, F x m := by
    have hintX : Integrable (fun z : (ℝ × ℝ) × ℝ =>
        ∫ m : ℝ, H z.1.1 z.1.2 z.2 m) volume := by
      have h := Integrable.integral_prod_left (μ := volume) (ν := volume)
        (f := fun z : (((ℝ × ℝ) × ℝ) × ℝ) => H z.1.1.1 z.1.1.2 z.1.2 z.2) hInt
      simpa only [Measure.volume_eq_prod] using h
    have h33 := priv_integral_three_eq_prod
      (fun u1 u2 u3 => ∫ m : ℝ, H u1 u2 u3 m) hintX
    dsimp only [F]
    exact h33
  have hR : (∫ m : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, H u1 u2 u3 m)
      = ∫ m : ℝ, ∫ x : (ℝ × ℝ) × ℝ, F x m := by
    apply integral_congr_ae
    filter_upwards with m
    have h33 := priv_integral_three_eq_prod
      (fun u1 u2 u3 => H u1 u2 u3 m) (hslice m)
    dsimp only [F]
    exact h33
  rw [hL]
  rw [show (∫ x : (ℝ × ℝ) × ℝ, ∫ m : ℝ, F x m)
        = ∫ m : ℝ, ∫ x : (ℝ × ℝ) × ℝ, F x m from hswap]
  rw [← hR]

private lemma priv_covered_measurable (ε : ℝ) :
    MeasurableSet {q : ℝ × ℝ × ℝ | upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
  have hle : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | f q ≤ g q} := fun f g hf hg => (isClosed_le hf hg).measurableSet
  have hpair : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | upperPairRegion ε (f q) (g q)} := by
    intro f g hf hg
    unfold upperPairRegion
    refine (hle _ _ hg hf).inter ((hle _ _ hf continuous_const).inter
      ((hle _ _ continuous_const hg).inter ((hle _ _ hg continuous_const).inter ?_)))
    refine (((hle _ _ (by fun_prop) hf).inter (hle _ _ hf continuous_const)).union
      ((hle _ _ (by fun_prop) continuous_const).union (hle _ _ (by fun_prop) continuous_const)))
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  unfold upperPrimeCovered
  exact (hpair _ _ h1 h2).union ((hpair _ _ h2 h1).union ((hpair _ _ h1 h3).union
    ((hpair _ _ h3 h1).union ((hpair _ _ h2 h3).union ((hpair _ _ h3 h2).union
    ((hpair _ _ (h1.add h2) h3).union ((hpair _ _ h3 (h1.add h2)).union
    ((hpair _ _ (h1.add h3) h2).union ((hpair _ _ h2 (h1.add h3)).union
    ((hpair _ _ (h2.add h3) h1).union (hpair _ _ h1 (h2.add h3))))))))))))

private lemma priv_adm_measurable (ε x t : ℝ) :
    MeasurableSet {u : (((ℝ × ℝ) × ℝ) × ℝ) |
      x ^ (11 / 20 + ε) < u.1.1.1 * u.1.1.2 * u.1.2 * u.2 ∧
      u.1.1.1 * u.1.1.2 * u.1.2 * u.2 ≤ t ∧
      (u.1.1.1 * u.1.1.2 * u.1.2 * u.2) ^ upperC1 ε ≤ u.1.2 ∧
      u.1.2 < u.1.1.2 ∧ u.1.1.2 < u.1.1.1 ∧
      u.1.1.1 < (u.1.1.1 * u.1.1.2 * u.1.2 * u.2) ^ upperC4 ε ∧
      ¬ upperPrimeCovered ε
        (Real.log u.1.1.1 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))
        (Real.log u.1.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))
        (Real.log u.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2)) ∧
      u.1.2 < u.2} := by
  have hcov := priv_covered_measurable ε
  have hR : Measurable (fun u : ((ℝ × ℝ) × ℝ) × ℝ =>
      (Real.log u.1.1.1 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2),
       Real.log u.1.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2),
       Real.log u.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))) := by fun_prop
  have hnc : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ |
      ¬ upperPrimeCovered ε
        (Real.log u.1.1.1 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))
        (Real.log u.1.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))
        (Real.log u.1.2 / Real.log (u.1.1.1 * u.1.1.2 * u.1.2 * u.2))} := by
    convert (hcov.preimage hR).compl using 1
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  have hprod : Measurable (fun u : ((ℝ × ℝ) × ℝ) × ℝ =>
      u.1.1.1 * u.1.1.2 * u.1.2 * u.2) := by fun_prop
  have h1 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ |
      x ^ (11 / 20 + ε) < u.1.1.1 * u.1.1.2 * u.1.2 * u.2} :=
    measurableSet_lt measurable_const hprod
  have h2 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ |
      u.1.1.1 * u.1.1.2 * u.1.2 * u.2 ≤ t} :=
    measurableSet_le hprod measurable_const
  have h3 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ |
      (u.1.1.1 * u.1.1.2 * u.1.2 * u.2) ^ upperC1 ε ≤ u.1.2} := by
    exact measurableSet_le (hprod.pow_const (upperC1 ε)) (by fun_prop)
  have h4 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ | u.1.2 < u.1.1.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h5 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ | u.1.1.2 < u.1.1.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have h6 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ |
      u.1.1.1 < (u.1.1.1 * u.1.1.2 * u.1.2 * u.2) ^ upperC4 ε} := by
    exact measurableSet_lt (by fun_prop) (hprod.pow_const (upperC4 ε))
  have h8 : MeasurableSet {u : ((ℝ × ℝ) × ℝ) × ℝ | u.1.2 < u.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (hnc.inter h8))))))

private lemma priv_integrable_of_box_bound4
    (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
       F z.1.1.1 z.1.1.2 z.1.2 z.2))
    {a1 b1 a2 b2 a3 b3 a4 b4 M : ℝ}
    (hbound : ∀ u1 u2 u3 u4, |F u1 u2 u3 u4| ≤ M)
    (hzero : ∀ u1 u2 u3 u4, ¬ (u1 ∈ Set.Icc a1 b1 ∧ u2 ∈ Set.Icc a2 b2 ∧
      u3 ∈ Set.Icc a3 b3 ∧ u4 ∈ Set.Icc a4 b4) → F u1 u2 u3 u4 = 0) :
    Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2) volume := by
  let B : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    ((Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3) ×ˢ Set.Icc a4 b4
  have hBmeas : MeasurableSet B := by
    simp only [B]
    measurability
  have hfin : volume B ≠ ⊤ := by
    simp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc, ENNReal.mul_eq_top]
  have hBint : IntegrableOn (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2) B volume := by
    refine Measure.integrableOn_of_bounded (M := M) hfin hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hbound z.1.1.1 z.1.1.2 z.1.2 z.2
  have hind : Integrable (B.indicator (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      F z.1.1.1 z.1.1.2 z.1.2 z.2)) volume := hBint.integrable_indicator hBmeas
  refine hind.congr ?_
  filter_upwards with z
  by_cases hz : z ∈ B
  · simp [Set.indicator_of_mem hz]
  · have hzz : ¬ (z.1.1.1 ∈ Set.Icc a1 b1 ∧ z.1.1.2 ∈ Set.Icc a2 b2 ∧
        z.1.2 ∈ Set.Icc a3 b3 ∧ z.2 ∈ Set.Icc a4 b4) := by
      intro h
      exact hz (by simp only [B, Set.mem_prod]; tauto)
    simp [Set.indicator_of_notMem hz, hzero z.1.1.1 z.1.1.2 z.1.2 z.2 hzz]

private lemma priv_integrable_of_box_bound3
    (F : ℝ → ℝ → ℝ → ℝ)
    (hmeas : Measurable (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2))
    {a1 b1 a2 b2 a3 b3 M : ℝ}
    (hbound : ∀ u1 u2 u3, |F u1 u2 u3| ≤ M)
    (hzero : ∀ u1 u2 u3, ¬ (u1 ∈ Set.Icc a1 b1 ∧ u2 ∈ Set.Icc a2 b2 ∧
      u3 ∈ Set.Icc a3 b3) → F u1 u2 u3 = 0) :
    Integrable (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) volume := by
  let B : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2) ×ˢ Set.Icc a3 b3
  have hBmeas : MeasurableSet B := by
    simp only [B]
    measurability
  have hfin : volume B ≠ ⊤ := by
    simp only [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc, ENNReal.mul_eq_top]
  have hBint : IntegrableOn (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2) B volume := by
    refine Measure.integrableOn_of_bounded (M := M) hfin hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs] using hbound z.1.1 z.1.2 z.2
  have hind : Integrable (B.indicator (fun z : (ℝ × ℝ) × ℝ =>
      F z.1.1 z.1.2 z.2)) volume := hBint.integrable_indicator hBmeas
  refine hind.congr ?_
  filter_upwards with z
  by_cases hz : z ∈ B
  · simp [Set.indicator_of_mem hz]
  · have hzz : ¬ (z.1.1 ∈ Set.Icc a1 b1 ∧ z.1.2 ∈ Set.Icc a2 b2 ∧
        z.2 ∈ Set.Icc a3 b3) := by
      intro h
      exact hz (by simp only [B, Set.mem_prod]; tauto)
    simp [Set.indicator_of_notMem hz, hzero z.1.1 z.1.2 z.2 hzz]

private lemma priv_vol_affine_first (α β γ c : ℝ) (hα : α ≠ 0) :
    (volume : Measure (ℝ × ℝ × ℝ))
      {p | α * p.1 + β * p.2.1 + γ * p.2.2 = c} = 0 := by
  let S : Set (ℝ × ℝ × ℝ) := {p | α * p.1 + β * p.2.1 + γ * p.2.2 = c}
  have hmeas : MeasurableSet S := by
    exact (isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ =>
      α * p.1 + β * p.2.1 + γ * p.2.2) continuous_const).measurableSet
  have hS : volume S = ∫⁻ y : ℝ × ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' S) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  rw [hS]
  have hfib : ∀ y : ℝ × ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' S) = 0 := by
    intro y
    have hset : (fun x : ℝ => (x, y)) ⁻¹' S = {((c - β * y.1 - γ * y.2) / α : ℝ)} := by
      ext x
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        field_simp [hα]
        linear_combination h
      · intro h
        rw [h]
        field_simp [hα]
        ring
    rw [hset]
    exact measure_singleton _
  have hfun : (fun y : ℝ × ℝ => volume ((fun x : ℝ => (x, y)) ⁻¹' S)) = fun _ => 0 :=
    funext hfib
  rw [hfun]
  simp

private lemma priv_vol_diag : (volume : Measure (ℝ × ℝ)) {q | q.1 = q.2} = 0 := by
  let D : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hmeas : MeasurableSet D :=
    (isClosed_eq (by fun_prop : Continuous fun q : ℝ × ℝ => q.1) (by fun_prop)).measurableSet
  have hD : volume D = ∫⁻ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' D) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  rw [hD]
  have hfib : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' D) = 0 := by
    intro y
    have hset : (fun x : ℝ => (x, y)) ⁻¹' D = {y} := by
      ext x
      simp [D]
    rw [hset]
    exact measure_singleton y
  have hfun : (fun y : ℝ => volume ((fun x : ℝ => (x, y)) ⁻¹' D)) = fun _ => 0 :=
    funext hfib
  rw [hfun]
  simp

private lemma priv_vol_b_eq_c :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 = p.2.2} = 0 := by
  let S : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = p.2.2}
  have hmeas : MeasurableSet S :=
    (isClosed_eq (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1) (by fun_prop)).measurableSet
  have hS : volume S = ∫⁻ a : ℝ, volume ((fun q : ℝ × ℝ => (a, q)) ⁻¹' S) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  rw [hS]
  have hfib : ∀ a : ℝ, volume ((fun q : ℝ × ℝ => (a, q)) ⁻¹' S) = 0 := by
    intro a
    have hset : (fun q : ℝ × ℝ => (a, q)) ⁻¹' S = {q : ℝ × ℝ | q.1 = q.2} := by
      ext q; simp [S]
    rw [hset]
    exact priv_vol_diag
  have hfun : (fun a : ℝ => volume ((fun q : ℝ × ℝ => (a, q)) ⁻¹' S)) = fun _ => 0 :=
    funext hfib
  rw [hfun]
  simp

private lemma priv_nested4_interval_eq_univ (K : ℝ → ℝ → ℝ → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hzero : ∀ u1 u2 u3 u4, u1 ∉ Set.Ioc a b ∨ u2 ∉ Set.Ioc a b ∨
      u3 ∉ Set.Ioc a b ∨ u4 ∉ Set.Ioc a b → K u1 u2 u3 u4 = 0) :
    (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b, ∫ u4 in a..b, K u1 u2 u3 u4)
      = ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4 := by
  have h1 : ∀ u1 u2 u3, (∫ u4 in a..b, K u1 u2 u3 u4) = ∫ u4 : ℝ, K u1 u2 u3 u4 := by
    intro u1 u2 u3
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact hzero u1 u2 u3 x (Or.inr (Or.inr (Or.inr hx)))
  simp_rw [h1]
  have h2 : ∀ u1 u2, (∫ u3 in a..b, ∫ u4 : ℝ, K u1 u2 u3 u4)
      = ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4 := by
    intro u1 u2
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun u4 : ℝ => K u1 u2 x u4) = fun _ => 0 := by
      funext u4
      exact hzero u1 u2 x u4 (Or.inr (Or.inr (Or.inl hx)))
    rw [hz]
    simp
  simp_rw [h2]
  have h3 : ∀ u1, (∫ u2 in a..b, ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4)
      = ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4 := by
    intro u1
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun u3 : ℝ => ∫ u4 : ℝ, K u1 x u3 u4) = fun _ => 0 := by
      funext u3
      have hz2 : (fun u4 : ℝ => K u1 x u3 u4) = fun _ => 0 := by
        funext u4
        exact hzero u1 x u3 u4 (Or.inr (Or.inl hx))
      rw [hz2]
      simp
    rw [hz]
    simp
  simp_rw [h3]
  have h4 : (∫ u1 in a..b, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4)
      = ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ u4 : ℝ, K u1 u2 u3 u4 := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : (fun u2 : ℝ => ∫ u3 : ℝ, ∫ u4 : ℝ, K x u2 u3 u4) = fun _ => 0 := by
      funext u2
      have hz2 : (fun u3 : ℝ => ∫ u4 : ℝ, K x u2 u3 u4) = fun _ => 0 := by
        funext u3
        have hz3 : (fun u4 : ℝ => K x u2 u3 u4) = fun _ => 0 := by
          funext u4
          exact hzero x u2 u3 u4 (Or.inl hx)
        rw [hz3]
        simp
      rw [hz2]
      simp
    rw [hz]
    simp
  exact h4

private lemma priv_integral_u4_change (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hKnonpos : ∀ u1 u2 u3 u4, (u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 ∨ u4 ≤ 0) →
      K u1 u2 u3 u4 = 0)
    (u1 u2 u3 : ℝ) :
    (∫ u4 : ℝ, K u1 u2 u3 u4)
      = ∫ m : ℝ, if 0 < u1 ∧ 0 < u2 ∧ 0 < u3 then
          (u1 * u2 * u3)⁻¹ * K u1 u2 u3 (m / (u1 * u2 * u3)) else 0 := by
  by_cases hpos : 0 < u1 ∧ 0 < u2 ∧ 0 < u3
  · have hc : 0 < u1 * u2 * u3 := mul_pos (mul_pos hpos.1 hpos.2.1) hpos.2.2
    have h := priv_integral_div_scale hc (fun v => K u1 u2 u3 v)
    simp only [hpos, and_self, if_true]
    rw [h]
    rw [MeasureTheory.integral_const_mul (μ := volume)]
  · have hzeroK : (fun u4 : ℝ => K u1 u2 u3 u4) = fun _ => 0 := by
      funext u4
      have : u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hpos ⟨hcon.1, hcon.2.1, hcon.2.2⟩
      exact hKnonpos u1 u2 u3 u4 (by tauto)
    rw [hzeroK]
    simp [hpos]

private lemma priv_c1_bounds {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) :
    (1 / 10 : ℝ) ≤ upperC1 ε ∧ 0 < upperC1 ε := by
  constructor
  · unfold upperC1; norm_num; linarith
  · unfold upperC1; norm_num; linarith

private lemma priv_Y_support {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : Real.exp 30 ≤ x) :
    2 ≤ x ^ (11 / 20 + ε) ∧ 3 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 30 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 30) hx
    rwa [Real.log_exp] at h
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  constructor
  · have hlog : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x :=
      Real.log_rpow hx0 _
    have hge : (33 / 2 : ℝ) ≤ Real.log (x ^ (11 / 20 + ε)) := by
      rw [hlog]; nlinarith [Real.log_nonneg hx1]
    have hexp : Real.exp (33 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
      rw [← Real.exp_log hY0]
      exact Real.exp_le_exp.mpr hge
    have h2 : (2 : ℝ) ≤ Real.exp (33 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (33 / 2 : ℝ)
      norm_num at h ⊢
      linarith [Real.exp_pos 0]
    linarith
  · have hc := priv_c1_bounds hε8
    have h1 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≥ (x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 hc.1
    have h2 : (x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) = x ^ ((11 / 20 + ε) * (1 / 10)) := by
      rw [← Real.rpow_mul hx0.le]
    have h3 : (11 / 200 : ℝ) ≤ (11 / 20 + ε) * (1 / 10) := by nlinarith
    have h4 : x ^ (11 / 200 : ℝ) ≤ x ^ ((11 / 20 + ε) * (1 / 10)) := by
      exact Real.rpow_le_rpow_of_exponent_le hx1 h3
    have hlog : Real.log (x ^ (11 / 200 : ℝ)) = (11 / 200) * Real.log x := Real.log_rpow hx0 _
    have hge : (33 / 20 : ℝ) ≤ Real.log (x ^ (11 / 200 : ℝ)) := by
      rw [hlog]; nlinarith
    have hexp : Real.exp (33 / 20 : ℝ) ≤ x ^ (11 / 200 : ℝ) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hx0 _)]
      exact Real.exp_le_exp.mpr hge
    have h3le : (3 : ℝ) ≤ Real.exp (33 / 20 : ℝ) := by
      have hlog3 : Real.log 3 ≤ (33 / 20 : ℝ) := by
        linarith [Real.log_three_lt_d9]
      have h := Real.exp_le_exp.mpr hlog3
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h
    linarith

private lemma priv_vol_left_first (α β γ c : ℝ) (hα : α ≠ 0) :
    (volume : Measure ((ℝ × ℝ) × ℝ))
      {p | α * p.1.1 + β * p.1.2 + γ * p.2 = c} = 0 := by
  let e : ((ℝ × ℝ) × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_prodAssoc
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | α * q.1 + β * q.2.1 + γ * q.2.2 = c} :=
    (isClosed_eq (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
      α * q.1 + β * q.2.1 + γ * q.2.2) continuous_const).measurableSet
  have hpre : e ⁻¹' {q : ℝ × ℝ × ℝ | α * q.1 + β * q.2.1 + γ * q.2.2 = c}
      = {p : (ℝ × ℝ) × ℝ | α * p.1.1 + β * p.1.2 + γ * p.2 = c} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rfl
  rw [← hpre, he.measure_preimage hs.nullMeasurableSet]
  exact priv_vol_affine_first α β γ c hα

private lemma priv_vol_left_b_eq_c :
    (volume : Measure ((ℝ × ℝ) × ℝ)) {p | p.1.2 = p.2} = 0 := by
  let e : ((ℝ × ℝ) × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_prodAssoc
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 = q.2.2} :=
    (isClosed_eq (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop)).measurableSet
  have hpre : e ⁻¹' {q : ℝ × ℝ × ℝ | q.2.1 = q.2.2}
      = {p : (ℝ × ℝ) × ℝ | p.1.2 = p.2} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rfl
  rw [← hpre, he.measure_preimage hs.nullMeasurableSet]
  exact priv_vol_b_eq_c

private lemma priv_d1_eq_strict {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
          else 0)
    = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
        if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
          1 / (a * b * c * (1 - a - b - c)) else 0 := by
  classical
  let g0 : ℝ := upperGridReal 0
  let g64 : ℝ := upperGridReal 64
  have hg : g0 ≤ g64 := by
    simp only [g0, g64, upperGridReal, upperGridPoint]
    norm_num
  let Pgrid : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c then
      if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
    else 0
  let Pstrict : ℝ → ℝ → ℝ → ℝ := fun a b c =>
    if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
      1 / (a * b * c * (1 - a - b - c)) else 0
  let Ibox : ℝ → ℝ := fun x => if x ∈ Set.Ioc g0 g64 then 1 else 0
  have hExt : (∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64, Pgrid a b c)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Ibox a * (Ibox b * (Ibox c * Pgrid a b c)) := by
    change (∫ a in g0..g64, ∫ b in g0..g64, ∫ c in g0..g64, Pgrid a b c)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Ibox a * (Ibox b * (Ibox c * Pgrid a b c))
    have h1 : ∀ a b : ℝ, (∫ c in g0..g64, Pgrid a b c)
        = ∫ c : ℝ, Ibox c * Pgrid a b c := by
      intro a b
      rw [intervalIntegral.integral_of_le hg]
      rw [← integral_indicator measurableSet_Ioc (f := fun c : ℝ => Pgrid a b c)
        (μ := volume)]
      apply integral_congr_ae
      filter_upwards with c
      by_cases hc : c ∈ Set.Ioc g0 g64
      · simp only [Ibox, if_pos hc, one_mul, Set.indicator_of_mem hc]
      · simp only [Ibox, if_neg hc, zero_mul, Set.indicator_of_notMem hc]
    simp_rw [h1]
    have h2 : ∀ a : ℝ, (∫ b in g0..g64, ∫ c : ℝ, Ibox c * Pgrid a b c)
        = ∫ b : ℝ, Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c := by
      intro a
      rw [intervalIntegral.integral_of_le hg]
      rw [← integral_indicator measurableSet_Ioc (f := fun b : ℝ =>
        ∫ c : ℝ, Ibox c * Pgrid a b c) (μ := volume)]
      apply integral_congr_ae
      filter_upwards with b
      by_cases hb : b ∈ Set.Ioc g0 g64
      · simp only [Ibox, if_pos hb, one_mul, Set.indicator_of_mem hb]
      · simp only [Ibox, if_neg hb, zero_mul, Set.indicator_of_notMem hb]
    simp_rw [h2]
    have h3 : (∫ a in g0..g64, ∫ b : ℝ, Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c)
        = ∫ a : ℝ, Ibox a * ∫ b : ℝ, Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c := by
      rw [intervalIntegral.integral_of_le hg]
      rw [← integral_indicator measurableSet_Ioc (f := fun a : ℝ =>
        ∫ b : ℝ, Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c) (μ := volume)]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ Set.Ioc g0 g64
      · simp only [Ibox, if_pos ha, one_mul, Set.indicator_of_mem ha]
      · simp only [Ibox, if_neg ha, zero_mul, Set.indicator_of_notMem ha]
    have hR : (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
        Ibox a * (Ibox b * (Ibox c * Pgrid a b c)))
        = ∫ a : ℝ, Ibox a * ∫ b : ℝ, Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c := by
      apply integral_congr_ae
      filter_upwards with a
      rw [← MeasureTheory.integral_const_mul (μ := volume) (Ibox a)
        (fun b : ℝ => Ibox b * ∫ c : ℝ, Ibox c * Pgrid a b c)]
      apply integral_congr_ae
      filter_upwards with b
      rw [← MeasureTheory.integral_const_mul (μ := volume) (Ibox b)
        (fun c : ℝ => Ibox c * Pgrid a b c)]
      rw [← MeasureTheory.integral_const_mul (μ := volume) (Ibox a)
        (fun c : ℝ => Ibox b * (Ibox c * Pgrid a b c))]
    rw [h3]
    exact hR.symm
  change (∫ a in g0..g64, ∫ b in g0..g64, ∫ c in g0..g64, Pgrid a b c)
      = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, Pstrict a b c
  rw [hExt]
  have hg0pos : (0 : ℝ) < g0 := by
    simp only [g0, upperGridReal, upperGridPoint]
    norm_num
  have hg0_lt_c1 : g0 < upperC1 ε := by
    simp only [g0, upperGridReal, upperGridPoint, upperC1]
    norm_num
    linarith
  have hc1_pos : (0 : ℝ) < upperC1 ε := by
    have h := (priv_c1_bounds hε8).2
    exact h
  have hc4_le1 : upperC4 ε ≤ 1 := by unfold upperC4; norm_num; linarith
  have hc4_grid : upperC4 ε ≤ g64 := by
    have := s219f_c4_le_grid (le_of_lt hε)
    simpa only [g64] using this
  have hpoint : ∀ a b c : ℝ, a ≠ upperC4 ε → a ≠ b → b ≠ c →
      a + b + 2 * c ≠ 1 →
      Ibox a * (Ibox b * (Ibox c * Pgrid a b c)) = Pstrict a b c := by
    intro a b c ha4 hab hbc habc2
    by_cases hstrict : upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c
    · have hskeep := hstrict
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hstrict
      have hg0c : g0 < c := lt_of_lt_of_le hg0_lt_c1 h1
      have hg0b : g0 < b := lt_trans hg0c h2
      have hg0a : g0 < a := lt_trans hg0b h3
      have hca : (0 : ℝ) < c := lt_trans hg0pos hg0c
      have hcg64 : c < g64 := lt_of_lt_of_le (lt_trans (lt_trans h2 h3) h4) hc4_grid
      have hcbox : c ∈ Set.Ioc g0 g64 := ⟨hg0c, le_of_lt hcg64⟩
      have hbbox : b ∈ Set.Ioc g0 g64 :=
        ⟨hg0b, le_of_lt (lt_of_lt_of_le (lt_trans h3 h4) hc4_grid)⟩
      have habox : a ∈ Set.Ioc g0 g64 :=
        ⟨hg0a, le_of_lt (lt_of_lt_of_le h4 hc4_grid)⟩
      have hgrid : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
          ¬ upperPrimeCovered ε a b c :=
        ⟨h1, le_of_lt h2, le_of_lt h3, le_of_lt h4, h5⟩
      have hnotlt : ¬ ((1 - a - b - c) / c < 1) := by
        rw [div_lt_one hca]; linarith
      simp only [Ibox, if_pos habox, if_pos hbbox, if_pos hcbox, Pgrid, Pstrict,
        if_pos hgrid, if_pos hskeep, if_neg hnotlt, mul_one, one_mul]
    · by_cases hboxes : a ∈ Set.Ioc g0 g64 ∧ b ∈ Set.Ioc g0 g64 ∧ c ∈ Set.Ioc g0 g64
      · obtain ⟨haB,hbB,hcB⟩ := hboxes
        by_cases hgrid : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c
        · by_cases hlt : (1 - a - b - c) / c < 1
          · simp only [Ibox, if_pos haB, if_pos hbB, if_pos hcB, Pgrid, Pstrict,
              if_pos hgrid, if_neg hstrict, if_pos hlt, mul_zero, one_mul]
          · exfalso
            have hca : (0 : ℝ) < c := lt_trans hg0pos (lt_of_lt_of_le hg0_lt_c1 hgrid.1)
            have hdge : c ≤ 1 - a - b - c := by
              by_contra hcon
              push Not at hcon
              exact hlt ((div_lt_one hca).mpr hcon)
            have hcb : c < b := lt_of_le_of_ne hgrid.2.1 (Ne.symm hbc)
            have hba : b < a := lt_of_le_of_ne hgrid.2.2.1 (Ne.symm hab)
            have hac4 : a < upperC4 ε := lt_of_le_of_ne hgrid.2.2.2.1 ha4
            have hcd : c < 1 - a - b - c := by
              by_contra hle
              push Not at hle
              -- hle : 1 - a - b - c ≤ c, together with hdge gives equality -> a+b+2c=1
              have heq : a + b + 2 * c = 1 := by linarith
              exact habc2 heq
            exact hstrict ⟨hgrid.1, hcb, hba, hac4, hgrid.2.2.2.2, hcd⟩
        · simp only [Ibox, if_pos haB, if_pos hbB, if_pos hcB, Pgrid, Pstrict,
            if_neg hgrid, if_neg hstrict, mul_zero, one_mul]
      · simp only [Pstrict, if_neg hstrict]
        by_cases haB : a ∈ Set.Ioc g0 g64
        · by_cases hbB : b ∈ Set.Ioc g0 g64
          · have hcB : c ∉ Set.Ioc g0 g64 := fun hcB => hboxes ⟨haB,hbB,hcB⟩
            have hIbc : Ibox c = 0 := by simp only [Ibox, if_neg hcB]
            simp only [hIbc, zero_mul, mul_zero, Pstrict, if_neg hstrict]
          · have hIbb : Ibox b = 0 := by simp only [Ibox, if_neg hbB]
            simp only [hIbb, zero_mul, mul_zero, Pstrict, if_neg hstrict]
        · have hIba : Ibox a = 0 := by simp only [Ibox, if_neg haB]
          simp only [hIba, zero_mul, mul_zero, Pstrict, if_neg hstrict]
  -- a.e. reduction using singleton null sets
  have hae_a : ∀ᵐ a : ℝ, a ≠ upperC4 ε := by
    have h : volume ({a : ℝ | a = upperC4 ε}) = 0 := by
      rw [show {a : ℝ | a = upperC4 ε} = {upperC4 ε} by ext a; simp]
      exact measure_singleton _
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with a ha hEq
    exact ha (by simpa using hEq)
  apply integral_congr_ae
  filter_upwards [hae_a] with a ha4
  apply integral_congr_ae
  have hae_b : ∀ᵐ b : ℝ, b ≠ a := by
    have h : volume ({b : ℝ | b = a}) = 0 := by
      rw [show {b : ℝ | b = a} = {a} by ext b; simp [eq_comm]]
      exact measure_singleton _
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with b hb hEq
    exact hb (by simpa using hEq)
  filter_upwards [hae_b] with b hab
  apply integral_congr_ae
  have hae_c : ∀ᵐ c : ℝ, c ≠ b ∧ a + b + 2 * c ≠ 1 := by
    have h1 : volume ({c : ℝ | c = b}) = 0 := by
      rw [show {c : ℝ | c = b} = {b} by ext c; simp]
      exact measure_singleton _
    have h2 : volume ({c : ℝ | a + b + 2 * c = 1}) = 0 := by
      rw [show {c : ℝ | a + b + 2 * c = 1} = {((1 - a - b) / 2 : ℝ)} by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; linarith
        · intro h; linarith]
      exact measure_singleton _
    have h12 : volume ({c : ℝ | c = b} ∪ {c : ℝ | a + b + 2 * c = 1}) = 0 :=
      measure_union_null h1 h2
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at h12
    filter_upwards [h12] with c hc
    constructor
    · intro hcb; exact hc (Or.inl (by simpa using hcb))
    · intro hc2; exact hc (Or.inr (by simpa using hc2))
  filter_upwards [hae_c] with c hc
  exact hpoint a b c ha4 (Ne.symm hab) (Ne.symm hc.1) hc.2

set_option maxHeartbeats 4000000 in
theorem s219f_change_of_variables_aux
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          (∫ v in (2 : ℝ)..t,
              if (fun (ε x t u1 u2 u3 v : ℝ) =>
                  x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
                  (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
                  u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
                  ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
                    (Real.log u2 / Real.log (u1 * u2 * u3 * v))
                    (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)
                ε x t u1 u2 u3 v then 1 / Real.log v else 0) /
            (Real.log u1 * Real.log u2 * Real.log u3))
      = (∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                else 0) *
          ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
  refine ⟨Real.exp 30, fun x hx t ht1 ht2 => ?_⟩
  classical
  let Adm4 : ℝ → ℝ → ℝ → ℝ → Prop := fun u1 u2 u3 v =>
    x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
      (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
      u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
      ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
        (Real.log u2 / Real.log (u1 * u2 * u3 * v))
        (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v
  let Q : ℝ → ℝ → ℝ → ℝ → ℝ := fun u1 u2 u3 v =>
    if Adm4 u1 u2 u3 v then 1 else 0
  let K : ℝ → ℝ → ℝ → ℝ → ℝ := fun u1 u2 u3 v =>
    Q u1 u2 u3 v / (Real.log u1 * Real.log u2 * Real.log u3 * Real.log v)
  let H : ℝ → ℝ → ℝ → ℝ → ℝ := fun u1 u2 u3 m =>
    if 0 < u1 ∧ 0 < u2 ∧ 0 < u3 then
      (u1 * u2 * u3)⁻¹ * K u1 u2 u3 (m / (u1 * u2 * u3)) else 0
  let Y : ℝ := x ^ (11 / 20 + ε)
  obtain ⟨hY2, hY3⟩ := priv_Y_support hε hε8 hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hY0 : (0 : ℝ) < Y := by simp only [Y]; exact Real.rpow_pos_of_pos hx0 _
  have hc1 : 0 < upperC1 ε := (priv_c1_bounds hε8).2
  have hc4pos : 0 < upperC4 ε := s219f_c4_pos hε8
  have hc4le1 : upperC4 ε ≤ 1 := by unfold upperC4; norm_num; linarith
  have h2t : (2 : ℝ) ≤ t := le_trans hY2 ht1
  have hAdm_supp : ∀ u1 u2 u3 v : ℝ, Adm4 u1 u2 u3 v →
      u1 ∈ Set.Ioc (2 : ℝ) t ∧ u2 ∈ Set.Ioc (2 : ℝ) t ∧
        u3 ∈ Set.Ioc (2 : ℝ) t ∧ v ∈ Set.Ioc (2 : ℝ) t := by
    intro u1 u2 u3 v hv
    exact s219f_adm_box_mem (ε := ε) (x := x) (t := t) (u1 := u1) (u2 := u2)
      (u3 := u3) (v := v) hY2 hY3 hc1 hc4le1 (by simpa only [Adm4] using hv)
  have hKzero : ∀ u1 u2 u3 v : ℝ,
      u1 ∉ Set.Ioc (2 : ℝ) t ∨ u2 ∉ Set.Ioc (2 : ℝ) t ∨
        u3 ∉ Set.Ioc (2 : ℝ) t ∨ v ∉ Set.Ioc (2 : ℝ) t → K u1 u2 u3 v = 0 := by
    intro u1 u2 u3 v hv
    have hnot : ¬ Adm4 u1 u2 u3 v := fun hA => by
      obtain ⟨h1, h2, h3, h4⟩ := hAdm_supp u1 u2 u3 v hA
      rcases hv with h | h | h | h
      · exact h h1
      · exact h h2
      · exact h h3
      · exact h h4
    simp only [K, Q, if_neg hnot, zero_div]
  have hKnonpos : ∀ u1 u2 u3 v : ℝ,
      (u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0 ∨ v ≤ 0) → K u1 u2 u3 v = 0 := by
    intro u1 u2 u3 v hv
    have hnot : ¬ Adm4 u1 u2 u3 v := fun hA => by
      obtain ⟨h1, h2, h3, h4⟩ := hAdm_supp u1 u2 u3 v hA
      rcases hv with h | h | h | h
      · linarith [h1.1]
      · linarith [h2.1]
      · linarith [h3.1]
      · linarith [h4.1]
    simp only [K, Q, if_neg hnot, zero_div]
  have hquot : ∀ u1 u2 u3 : ℝ,
      (∫ v in (2 : ℝ)..t, if Adm4 u1 u2 u3 v then 1 / Real.log v else 0) /
        (Real.log u1 * Real.log u2 * Real.log u3)
      = ∫ v in (2 : ℝ)..t, K u1 u2 u3 v := by
    intro u1 u2 u3
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro v hv
    simp only [K, Q]
    by_cases hA : Adm4 u1 u2 u3 v
    · have hs := hAdm_supp u1 u2 u3 v hA
      have hl1 : Real.log u1 ≠ 0 := ne_of_gt (Real.log_pos (by linarith [hs.1.1]))
      have hl2 : Real.log u2 ≠ 0 := ne_of_gt (Real.log_pos (by linarith [hs.2.1.1]))
      have hl3 : Real.log u3 ≠ 0 := ne_of_gt (Real.log_pos (by linarith [hs.2.2.1.1]))
      have hl4 : Real.log v ≠ 0 := ne_of_gt (Real.log_pos (by linarith [hs.2.2.2.1]))
      simp only [if_pos hA]
      field_simp [hl1, hl2, hl3, hl4]
    · simp only [if_neg hA, zero_div]
  have hquot_f : ∀ u1 u2 u3 : ℝ,
      (∫ v in (2 : ℝ)..t,
          if (fun (ε x t u1 u2 u3 v : ℝ) =>
              x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
              (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
              u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
              ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
                (Real.log u2 / Real.log (u1 * u2 * u3 * v))
                (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)
            ε x t u1 u2 u3 v then 1 / Real.log v else 0) /
        (Real.log u1 * Real.log u2 * Real.log u3)
      = ∫ v in (2 : ℝ)..t, K u1 u2 u3 v := by
    intro u1 u2 u3
    simpa only [Adm4] using hquot u1 u2 u3
  simp_rw [hquot_f]
  rw [priv_nested4_interval_eq_univ K h2t hKzero]
  simp_rw [priv_integral_u4_change K hKnonpos]
  change (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, ∫ m : ℝ, H u1 u2 u3 m)
    = (∫ a in upperGridReal 0..upperGridReal 64,
          ∫ b in upperGridReal 0..upperGridReal 64,
            ∫ c in upperGridReal 0..upperGridReal 64,
              if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                  ¬ upperPrimeCovered ε a b c then
                if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
              else 0) *
        ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u
  have hAdmSet : MeasurableSet {z : (((ℝ × ℝ) × ℝ) × ℝ) |
      Adm4 z.1.1.1 z.1.1.2 z.1.2 z.2} := by
    change MeasurableSet {z : (((ℝ × ℝ) × ℝ) × ℝ) |
      x ^ (11 / 20 + ε) < z.1.1.1 * z.1.1.2 * z.1.2 * z.2 ∧
      z.1.1.1 * z.1.1.2 * z.1.2 * z.2 ≤ t ∧
      (z.1.1.1 * z.1.1.2 * z.1.2 * z.2) ^ upperC1 ε ≤ z.1.2 ∧
      z.1.2 < z.1.1.2 ∧ z.1.1.2 < z.1.1.1 ∧
      z.1.1.1 < (z.1.1.1 * z.1.1.2 * z.1.2 * z.2) ^ upperC4 ε ∧
      ¬ upperPrimeCovered ε
        (Real.log z.1.1.1 / Real.log (z.1.1.1 * z.1.1.2 * z.1.2 * z.2))
        (Real.log z.1.1.2 / Real.log (z.1.1.1 * z.1.1.2 * z.1.2 * z.2))
        (Real.log z.1.2 / Real.log (z.1.1.1 * z.1.1.2 * z.1.2 * z.2)) ∧
      z.1.2 < z.2}
    exact priv_adm_measurable ε x t
  have hHmeas : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      H z.1.1.1 z.1.1.2 z.1.2 z.2) := by
    have hAdmPre : MeasurableSet {z : (((ℝ × ℝ) × ℝ) × ℝ) |
        Adm4 z.1.1.1 z.1.1.2 z.1.2 (z.2 / (z.1.1.1 * z.1.1.2 * z.1.2))} := by
      have hmap : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
          (((z.1.1.1, z.1.1.2), z.1.2),
            z.2 / (z.1.1.1 * z.1.1.2 * z.1.2))) := by fun_prop
      have hset := hAdmSet.preimage hmap
      convert hset using 1
      ext z
      simp [Set.mem_preimage]
    have hcond : MeasurableSet {z : (((ℝ × ℝ) × ℝ) × ℝ) |
        0 < z.1.1.1 ∧ 0 < z.1.1.2 ∧ 0 < z.1.2} := by measurability
    have hA_if : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
        if Adm4 z.1.1.1 z.1.1.2 z.1.2 (z.2 / (z.1.1.1 * z.1.1.2 * z.1.2))
          then (1 : ℝ) else 0) :=
      Measurable.ite hAdmPre measurable_const measurable_const
    have hden : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
        Real.log z.1.1.1 * Real.log z.1.1.2 * Real.log z.1.2 *
          Real.log (z.2 / (z.1.1.1 * z.1.1.2 * z.1.2))) := by fun_prop
    have hinv : Measurable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
        (z.1.1.1 * z.1.1.2 * z.1.2)⁻¹) := by fun_prop
    simp only [H, K, Q]
    refine Measurable.ite hcond ?_ measurable_const
    exact hinv.mul (hA_if.div hden)
  have hlog_ge_half : ∀ y : ℝ, 2 ≤ y → (1 / 2 : ℝ) ≤ Real.log y := by
    intro y hy
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
    have h2 := Real.log_two_gt_d9
    linarith
  have hHbound : ∀ u1 u2 u3 m : ℝ, |H u1 u2 u3 m| ≤ 2 := by
    intro u1 u2 u3 m
    by_cases hpos : 0 < u1 ∧ 0 < u2 ∧ 0 < u3
    · by_cases hA : Adm4 u1 u2 u3 (m / (u1 * u2 * u3))
      · obtain ⟨hu1, hu2, hu3, hv⟩ := hAdm_supp u1 u2 u3 (m / (u1 * u2 * u3)) hA
        have hcpos : 0 < u1 * u2 * u3 :=
          mul_pos (mul_pos hpos.1 hpos.2.1) hpos.2.2
        have hcge : (8 : ℝ) ≤ u1 * u2 * u3 := by
          have h1 : (2 : ℝ) ≤ u1 := le_of_lt hu1.1
          have h2 : (2 : ℝ) ≤ u2 := le_of_lt hu2.1
          have h3 : (2 : ℝ) ≤ u3 := le_of_lt hu3.1
          have h12 : (4 : ℝ) ≤ u1 * u2 := by
            have := mul_le_mul h1 h2 (by norm_num) (by linarith)
            norm_num at this
            linarith
          have h123 : (8 : ℝ) ≤ u1 * u2 * u3 := by
            have := mul_le_mul h12 h3 (by norm_num)
              (le_of_lt (mul_pos hpos.1 hpos.2.1))
            norm_num at this
            linarith
          exact h123
        have hl1 : (1 / 2 : ℝ) ≤ Real.log u1 := hlog_ge_half u1 (le_of_lt hu1.1)
        have hl2 : (1 / 2 : ℝ) ≤ Real.log u2 := hlog_ge_half u2 (le_of_lt hu2.1)
        have hl3 : (1 / 2 : ℝ) ≤ Real.log u3 := hlog_ge_half u3 (le_of_lt hu3.1)
        have hl4 : (1 / 2 : ℝ) ≤ Real.log (m / (u1 * u2 * u3)) :=
          hlog_ge_half _ (le_of_lt hv.1)
        have a1 : (0 : ℝ) ≤ Real.log u1 := by linarith
        have a2 : (0 : ℝ) ≤ Real.log u2 := by linarith
        have a3 : (0 : ℝ) ≤ Real.log u3 := by linarith
        have a4 : (0 : ℝ) ≤ Real.log (m / (u1 * u2 * u3)) := by linarith
        have m12 : (1 / 4 : ℝ) ≤ Real.log u1 * Real.log u2 := by
          have := mul_le_mul hl1 hl2 (by norm_num) (by linarith)
          norm_num at this
          linarith
        have m34 : (1 / 4 : ℝ) ≤ Real.log u3 * Real.log (m / (u1 * u2 * u3)) := by
          have := mul_le_mul hl3 hl4 (by norm_num) (by linarith)
          norm_num at this
          linarith
        have hprodlog : (1 / 16 : ℝ) ≤ Real.log u1 * Real.log u2 * Real.log u3 *
            Real.log (m / (u1 * u2 * u3)) := by
          have := mul_le_mul m12 m34 (by norm_num) (mul_nonneg a1 a2)
          norm_num at this
          convert this using 1
          ring
        have hHval : H u1 u2 u3 m =
            (u1 * u2 * u3)⁻¹ * (1 / (Real.log u1 * Real.log u2 * Real.log u3 *
              Real.log (m / (u1 * u2 * u3)))) := by
          simp only [H, K, Q, if_pos hpos, if_pos hA, div_one]
        rw [hHval, abs_of_nonneg]
        · rw [show (u1 * u2 * u3)⁻¹ * (1 / (Real.log u1 * Real.log u2 * Real.log u3 *
              Real.log (m / (u1 * u2 * u3))))
            = 1 / ((u1 * u2 * u3) * (Real.log u1 * Real.log u2 * Real.log u3 *
              Real.log (m / (u1 * u2 * u3)))) by
              field_simp [hcpos.ne']]
          have hdenpos : 0 < (u1 * u2 * u3) * (Real.log u1 * Real.log u2 * Real.log u3 *
              Real.log (m / (u1 * u2 * u3))) :=
            mul_pos hcpos (by linarith)
          rw [div_le_iff₀ hdenpos]
          nlinarith [hcge, hprodlog]
        · positivity
      · simp only [H, K, Q, if_pos hpos, if_neg hA, zero_div, mul_zero, abs_zero]
        norm_num
    · simp only [H, if_neg hpos, abs_zero]
      norm_num
  have hHzero : ∀ u1 u2 u3 m : ℝ,
      ¬ (u1 ∈ Set.Icc (2 : ℝ) t ∧ u2 ∈ Set.Icc (2 : ℝ) t ∧
          u3 ∈ Set.Icc (2 : ℝ) t ∧ m ∈ Set.Icc Y t) → H u1 u2 u3 m = 0 := by
    intro u1 u2 u3 m hnot
    by_cases hpos : 0 < u1 ∧ 0 < u2 ∧ 0 < u3
    · by_cases hA : Adm4 u1 u2 u3 (m / (u1 * u2 * u3))
      · exfalso
        obtain ⟨hu1, hu2, hu3, hv⟩ := hAdm_supp u1 u2 u3 (m / (u1 * u2 * u3)) hA
        have hcne : u1 * u2 * u3 ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (ne_of_gt hpos.1) (ne_of_gt hpos.2.1))
            (ne_of_gt hpos.2.2)
        have hmEq : u1 * u2 * u3 * (m / (u1 * u2 * u3)) = m := by
          exact mul_div_cancel₀ m hcne
        have hAdm := hA
        simp only [Adm4] at hAdm
        have hmY : Y < m := by
          rw [← hmEq]; exact hAdm.1
        have hmt : m ≤ t := by rw [← hmEq]; exact hAdm.2.1
        apply hnot
        refine ⟨⟨le_of_lt hu1.1, hu1.2⟩,
          ⟨le_of_lt hu2.1, hu2.2⟩,
          ⟨le_of_lt hu3.1, hu3.2⟩,
          ⟨le_of_lt hmY, hmt⟩⟩
      · simp only [H, K, Q, if_pos hpos, if_neg hA, zero_div, mul_zero]
    · simp only [H, if_neg hpos]
  have hInt : Integrable (fun z : (((ℝ × ℝ) × ℝ) × ℝ) =>
      H z.1.1.1 z.1.1.2 z.1.2 z.2) volume :=
    priv_integrable_of_box_bound4 (fun u1 u2 u3 m => H u1 u2 u3 m)
      hHmeas hHbound hHzero
  have hslice : ∀ m : ℝ, Integrable (fun x' : (ℝ × ℝ) × ℝ =>
      H x'.1.1 x'.1.2 x'.2 m) volume := by
    intro m
    refine priv_integrable_of_box_bound3 (a1 := 2) (b1 := t) (a2 := 2) (b2 := t)
      (a3 := 2) (b3 := t) (M := 2)
      (fun u1 u2 u3 => H u1 u2 u3 m) ?_
      (fun u1 u2 u3 => hHbound u1 u2 u3 m) ?_
    · have hcomp : Measurable (fun x' : (ℝ × ℝ) × ℝ =>
          (x', m)) := measurable_id.prodMk measurable_const
      exact hHmeas.comp (by fun_prop : Measurable fun x' : (ℝ × ℝ) × ℝ =>
        (((x'.1.1, x'.1.2), x'.2), m))
    · intro u1 u2 u3 hnot
      exact hHzero u1 u2 u3 m (fun h => hnot ⟨h.1, h.2.1, h.2.2.1⟩)
  rw [priv_integral_four_reorder H hInt hslice]
  -- evaluate the inner threefold integral
  have hInner : ∀ m : ℝ,
      (∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, H u1 u2 u3 m)
        = if Y < m ∧ m ≤ t then
            (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
              if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
                  ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
                1 / (a * b * c * (1 - a - b - c)) else 0) / Real.log m
          else 0 := by
    intro m
    by_cases hm : Y < m ∧ m ≤ t
    · have hmY : Y < m := hm.1
      have hmt : m ≤ t := hm.2
      have hm1 : (1 : ℝ) < m := lt_trans (by linarith [hY2]) hmY
      have hm0 : (0 : ℝ) < m := by linarith
      set L : ℝ := Real.log m with hLdef
      have hL : 0 < L := Real.log_pos hm1
      have hHslice0 : ∀ u1 u2 u3 : ℝ,
          (u1 ≤ 0 ∨ u2 ≤ 0 ∨ u3 ≤ 0) → H u1 u2 u3 m = 0 := by
        intro u1 u2 u3 hle
        simp only [H]
        have : ¬ (0 < u1 ∧ 0 < u2 ∧ 0 < u3) := by
          rcases hle with h | h | h <;> intro hc <;> linarith [hc.1, hc.2.1, hc.2.2]
        simp only [if_neg this]
      rw [priv_integral_three_exp hL (fun u1 u2 u3 => H u1 u2 u3 m) hHslice0]
      have hpt : ∀ a b c : ℝ,
          (L * Real.exp (L * a)) * ((L * Real.exp (L * b)) *
            ((L * Real.exp (L * c)) * H (Real.exp (L * a)) (Real.exp (L * b))
              (Real.exp (L * c)) m))
          = if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
                ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
              1 / (a * b * c * (1 - a - b - c) * L) else 0 := by
        intro a b c
        by_cases hP : upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c
        · have hsump : a + b + c + (1 - a - b - c) = 1 := by ring
          have hAdm_eq : Adm4 (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))
              (Real.exp (L * (1 - a - b - c))) ↔
              (x ^ (11 / 20 + ε) < m ∧ m ≤ t ∧ upperC1 ε ≤ c ∧ c < b ∧ b < a ∧
                a < upperC4 ε ∧ ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) := by
            have hpow : ∀ y : ℝ, Real.exp (L * y) = m ^ y := by
              intro y
              rw [Real.rpow_def_of_pos hm0 y, hLdef, mul_comm]
            have := s219f_adm_rpow (ε := ε) (x := x) (t := t) (m := m)
              (a := a) (b := b) (c := c) (d := 1 - a - b - c) hm1 hsump
            simpa only [← hpow] using this
          have hA : Adm4 (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))
              (m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c))) := by
            have hprod : Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c) =
                Real.exp (L * (a + b + c)) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            have hdiv : m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c)) =
                Real.exp (L * (1 - a - b - c)) := by
              rw [hprod, ← Real.exp_log hm0, hLdef, ← Real.exp_sub]
              congr 1
              ring
            rw [hdiv]
            exact hAdm_eq.mpr ⟨by linarith, hmt, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
              hP.2.2.2.2.1, hP.2.2.2.2.2⟩
          have hcpos : (0 : ℝ) < c := lt_of_lt_of_le hc1 hP.1
          have hbpos : (0 : ℝ) < b := lt_trans hcpos hP.2.1
          have hapos : (0 : ℝ) < a := lt_trans hbpos hP.2.2.1
          have hdpos : (0 : ℝ) < 1 - a - b - c := lt_trans hcpos hP.2.2.2.2.2
          have hpos_exp : 0 < Real.exp (L * a) ∧ 0 < Real.exp (L * b) ∧
              0 < Real.exp (L * c) := ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
          have hlogea : Real.log (Real.exp (L * a)) = L * a := Real.log_exp _
          have hlogeb : Real.log (Real.exp (L * b)) = L * b := Real.log_exp _
          have hlogec : Real.log (Real.exp (L * c)) = L * c := Real.log_exp _
          have hu4eq : Real.log (m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c)))
              = L * (1 - a - b - c) := by
            have hprod : Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c) =
                Real.exp (L * (a + b + c)) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            rw [hprod, ← Real.exp_log hm0, hLdef, ← Real.exp_sub]
            rw [Real.log_exp]
            ring
          have hAdmexpr : (m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c))) =
              Real.exp (L * (1 - a - b - c)) := by
            have hprod : Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c) =
                Real.exp (L * (a + b + c)) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            rw [hprod, ← Real.exp_log hm0, hLdef, ← Real.exp_sub]
            congr 1; ring
          have hHval : H (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c)) m =
              (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c))⁻¹ *
                (1 / (Real.log (Real.exp (L * a)) * Real.log (Real.exp (L * b)) *
                  Real.log (Real.exp (L * c)) *
                  Real.log (m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c))))) := by
            simp only [H, K, Q, if_pos hpos_exp, if_pos hA, div_one]
          rw [hHval, hlogea, hlogeb, hlogec, hu4eq, if_pos hP]
          have hprodpos : Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c) ≠ 0 := by positivity
          field_simp [hL.ne', hapos.ne', hbpos.ne', hcpos.ne', hdpos.ne']
        · have hAdm_false : ¬ Adm4 (Real.exp (L * a)) (Real.exp (L * b)) (Real.exp (L * c))
              (m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c))) := by
            intro hA
            have hpow : ∀ y : ℝ, Real.exp (L * y) = m ^ y := by
              intro y; rw [Real.rpow_def_of_pos hm0 y, hLdef, mul_comm]
            have hprod : Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c) =
                Real.exp (L * (a + b + c)) := by
              rw [← Real.exp_add, ← Real.exp_add]; ring_nf
            have hdiv : m / (Real.exp (L * a) * Real.exp (L * b) * Real.exp (L * c)) =
                Real.exp (L * (1 - a - b - c)) := by
              rw [hprod, ← Real.exp_log hm0, hLdef, ← Real.exp_sub]; congr 1; ring
            rw [hdiv, hpow (1 - a - b - c), hpow c, hpow b, hpow a] at hA
            have hsump : a + b + c + (1 - a - b - c) = 1 := by ring
            have hiff := s219f_adm_rpow (ε := ε) (x := x) (t := t) (m := m)
              (a := a) (b := b) (c := c) (d := 1 - a - b - c) hm1 hsump
            have hcond := hiff.mp hA
            exact hP ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2.1,
              hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2⟩
          simp only [H, K, Q, if_neg hAdm_false, zero_div, mul_zero]
          have hpos_exp : (0 : ℝ) < Real.exp (L * a) ∧ 0 < Real.exp (L * b) ∧
              0 < Real.exp (L * c) := ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
          simp only [hpos_exp, and_self, if_true, mul_zero]
          simp only [if_neg hP]
      simp_rw [hpt]
      have hpull : ∀ a b : ℝ,
          (∫ c : ℝ, if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
              1 / (a * b * c * (1 - a - b - c) * L) else 0)
            = (1 / L) * ∫ c : ℝ, if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
              1 / (a * b * c * (1 - a - b - c)) else 0 := by
        intro a b
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with c
        split_ifs with h
        · by_cases hx : a * b * c * (1 - a - b - c) = 0
          · simp [hx, hL.ne']
          · field_simp [hL.ne', hx]
        · ring
      simp_rw [hpull]
      have hpull2 : ∀ a : ℝ,
          (∫ b : ℝ, (1 / L) * ∫ c : ℝ,
              if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
                  ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
                1 / (a * b * c * (1 - a - b - c)) else 0)
            = (1 / L) * ∫ b : ℝ, ∫ c : ℝ,
              if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
                  ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
                1 / (a * b * c * (1 - a - b - c)) else 0 := by
        intro a
        exact MeasureTheory.integral_const_mul (μ := volume) (1 / L) _
      simp_rw [hpull2]
      rw [MeasureTheory.integral_const_mul (μ := volume) (1 / L)]
      rw [if_pos hm]
      rw [div_eq_mul_inv]
      ring
    · have hzero_m : ∀ u1 u2 u3 : ℝ, H u1 u2 u3 m = 0 := by
        intro u1 u2 u3
        by_cases hpos : 0 < u1 ∧ 0 < u2 ∧ 0 < u3
        · by_cases hA : Adm4 u1 u2 u3 (m / (u1 * u2 * u3))
          · exfalso
            have hAdm := hA
            simp only [Adm4] at hAdm
            have hcne : u1 * u2 * u3 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (ne_of_gt hpos.1) (ne_of_gt hpos.2.1))
                (ne_of_gt hpos.2.2)
            have hmEq : u1 * u2 * u3 * (m / (u1 * u2 * u3)) = m :=
              mul_div_cancel₀ m hcne
            have hmY : Y < m := by rw [← hmEq]; exact hAdm.1
            have hmt : m ≤ t := by rw [← hmEq]; exact hAdm.2.1
            exact hm ⟨hmY, hmt⟩
          · simp only [H, K, Q, if_pos hpos, if_neg hA, zero_div, mul_zero]
        · simp only [H, if_neg hpos]
      simp_rw [hzero_m]
      simp only [integral_zero]
      rw [if_neg hm]
  have hOuter : (∫ m : ℝ, ∫ u1 : ℝ, ∫ u2 : ℝ, ∫ u3 : ℝ, H u1 u2 u3 m)
      = ∫ m : ℝ, if Y < m ∧ m ≤ t then
          (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
            if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
                ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
              1 / (a * b * c * (1 - a - b - c)) else 0) / Real.log m
        else 0 := by
    apply integral_congr_ae
    filter_upwards with m
    exact hInner m
  rw [hOuter]
  have hIntEval : (∫ m : ℝ, if Y < m ∧ m ≤ t then
        (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
          if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
            1 / (a * b * c * (1 - a - b - c)) else 0) / Real.log m
      else 0)
      = (∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                else 0) * ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
    set G : ℝ := ∫ a in upperGridReal 0..upperGridReal 64,
            ∫ b in upperGridReal 0..upperGridReal 64,
              ∫ c in upperGridReal 0..upperGridReal 64,
                if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                    ¬ upperPrimeCovered ε a b c then
                  if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                else 0 with hGdef
    have hstrictG : (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ,
        if (upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
            ¬ upperPrimeCovered ε a b c ∧ c < 1 - a - b - c) then
          1 / (a * b * c * (1 - a - b - c)) else 0) = G := by
      rw [hGdef]
      exact (priv_d1_eq_strict hε hε8).symm
    rw [hstrictG]
    have h1 : (∫ m : ℝ, if Y < m ∧ m ≤ t then G / Real.log m else 0)
        = ∫ m in Set.Ioc Y t, G / Real.log m := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc Y t)
        (f := fun m : ℝ => if Y < m ∧ m ≤ t then G / Real.log m else 0)]
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro m hm
        rw [Set.mem_Ioc] at hm
        exact if_pos hm
      · intro m hm
        rw [Set.mem_Ioc] at hm
        exact if_neg hm
    rw [h1]
    have h2 : (∫ m in Set.Ioc Y t, G / Real.log m)
        = G * ∫ m in Y..t, 1 / Real.log m := by
      rw [← intervalIntegral.integral_of_le ht1]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro m hm
      ring
    rw [h2]
  exact hIntEval

end LeanLab.BHP1997.Upper312Route

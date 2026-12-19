import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_p2_corr

namespace LeanLab.KumchevLiu2007.F2981.S3RoughCorr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open LeanLab.KumchevLiu2007.Prep1121KLMajor LeanLab.KumchevLiu2007.Split1122KLA22Parts
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Algebraic identity for the overlap of two moving-square indicators. -/
private theorem short_window_indicator_pair_kl (m n : ℕ) (u a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b,
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
    max 0 (min b (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
      max a (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - u)) := by
  have h := Task674.short_pair_integral ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) u a b 1 hab
  rw [mul_one] at h
  convert h using 1
  congr 1
  funext t
  by_cases hm : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;>
    by_cases hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u <;> simp [hm, hn]

/-- Expand the integrated squared moving sum into its diagonal and distinct-index terms. -/
private theorem square_energy_diag_offdiag_kl (S : Finset ℕ) (c : ℕ → ℂ) (u a b : ℝ) :
    (∫ t in a..b, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
      (∫ t in a..b,
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  let w (m : ℕ) (t : ℝ) : ℝ :=
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then 1 else 0
  change _ = (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in a..b, w m t) +
    ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in a..b, w m t * w n t
  have forward (l r : ℝ) (hlr : l ≤ r) :
      (∫ t in l..r, ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
      (∑ m ∈ S, ‖c m‖ ^ 2 * ∫ t in l..r, w m t) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t := by
    let term (m n : ℕ) :=
      (c m * (starRingEnd ℂ) (c n)).re * ∫ t in l..r, w m t * w n t
    calc
      _ = ∑ m ∈ S, ∑ n ∈ S, term m n := by
        rw [Task674.short_sum_energy_eq_pairs S c u l r hlr]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [term, w]
        rw [short_window_indicator_pair_kl m n u l r hlr, mul_comm]
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Finset.add_sum_erase S (term m) hm, Finset.filter_ne']
        congr 1
        dsimp only [term]
        have hdiag : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hdiag]
        congr 1
        apply congrArg (fun f : ℝ → ℝ => ∫ t in l..r, f t)
        funext t
        dsimp [w]
        split_ifs <;> norm_num
  rcases le_total a b with hab | hba
  · exact forward a b hab
  · rw [intervalIntegral.integral_symm b a, forward b a hba, neg_add]
    simp only [← Finset.sum_neg_distrib, ← mul_neg, ← intervalIntegral.integral_symm b a]

/-- The integral of one moving-square indicator is at most the increment. -/
private theorem short_window_indicator_integral_le_kl (m : ℕ) (u a b : ℝ)
    (hu : 0 ≤ u) (hab : a ≤ b) :
    (∫ t in a..b, if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
  let f : ℝ → ℝ := fun t =>
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0
  change (∫ t in a..b, f t) ≤ u
  have hf_eq : f = (Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2)).indicator
      (fun _ => (1 : ℝ)) := by
    funext t
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u
    · have ht : t ∈ Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2) :=
        ⟨by linarith [h.2], h.1⟩
      simp [f, h, ht]
    · have ht : t ∉ Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2) := by
        intro ht
        exact h ⟨ht.2, by linarith [ht.1]⟩
      simp [f, h, ht]
  have hf_int : MeasureTheory.Integrable f := by
    rw [hf_eq]
    apply (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
    exact MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top)
  have hf0 (t : ℝ) : 0 ≤ f t := by
    simp only [f]
    split_ifs <;> norm_num
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ t : ℝ, f t := MeasureTheory.setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall hf0)
    _ = u := by
      rw [hf_eq, MeasureTheory.integral_indicator_const _ measurableSet_Ico,
        Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, mul_one]
      ring

/-- LEAF: Bound the diagonal contribution to the fixed-increment additive square energy
of the semiprime coefficient at the principal character, uniformly over increments between
delta times the window and three times that quantity. -/
theorem leaf_a22_p2_corr_principal_diagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ‖(if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                    windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                    p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0)‖ ^ 2 *
              (∫ t in windowY X ε / 4..windowY X ε,
                if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.BlockSplit628.blockSquareWidth_eventually B ε hB hε)
  refine ⟨6, X0, by norm_num, ?_⟩
  intro X H hX hHl hHu q hq hqP δ hδ hδu u hu1 hu2
  obtain ⟨hX3, hP4, hWidth⟩ := hX0 X hX
  obtain ⟨hWlo, hWhi⟩ := hWidth H hHl hHu q hq hqP
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  set W := (q : ℝ) * (H / P) with hWdef
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hP0 : 0 < P := by
    rw [hPdef]
    exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hY0.le (5 / 8 : ℝ)).trans hWlo
  have hu0 : 0 ≤ u := (mul_nonneg hδ.le hY0.le).trans hu1
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδu
  have huW : u ≤ 3 * W := hu2.trans (mul_le_mul_of_nonneg_left hδW (by norm_num))
  have hab : Y / 4 ≤ Y := by linarith
  have hcard : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by
    have hcard' := LeanLab.KumchevLiu2007.BlockSplit628.squareWindow_card_le Y
    have hs1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
    linarith
  have hterm (m : ℕ) (hm : m ∈ squareWindow Y) :
      ‖(if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
            Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
            p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0)‖ ^ 2 *
        (∫ t in Y / 4..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
    have hcoef : ‖(if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
          Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
          p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0)‖ ≤ 1 := by
      split_ifs
      · exact DirichletCharacter.norm_le_one _ _
      · simp
    have hcoefSq : ‖(if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
          Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
          p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0)‖ ^ 2 ≤ 1 := by
      have hnorm := norm_nonneg (if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
          Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
          p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0)
      nlinarith
    have hJ0 : 0 ≤ ∫ t in Y / 4..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0 := by
      apply intervalIntegral.integral_nonneg hab
      intro t ht
      by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
    calc
      _ ≤ 1 * (∫ t in Y / 4..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_right hcoefSq hJ0
      _ = ∫ t in Y / 4..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0 := one_mul _
      _ ≤ u := short_window_indicator_integral_le_kl m u (Y / 4) Y hu0 hab
  have hmain : Real.sqrt Y * P ^ (4 : ℕ) ≤ W := by
    calc
      _ ≤ Real.sqrt Y * Y ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left hP4 (Real.sqrt_nonneg _)
      _ = Y ^ (11 / 20 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        norm_num
      _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ ≤ W := hWlo
  have hLneg4 : P ^ (-4 : ℤ) = 1 / P ^ (4 : ℕ) := by
    rw [zpow_neg, one_div]
    norm_cast
  have hfinal : 6 * Real.sqrt Y * W ≤ 6 * W ^ 2 * P ^ (-4 : ℤ) := by
    rw [hLneg4, show 6 * W ^ 2 * (1 / P ^ (4 : ℕ)) =
      (6 * W ^ 2) / P ^ (4 : ℕ) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      6 * Real.sqrt Y * W * P ^ (4 : ℕ) =
          (6 * W) * (Real.sqrt Y * P ^ (4 : ℕ)) := by ring
      _ ≤ (6 * W) * W := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = 6 * W ^ 2 := by ring
  calc
    _ ≤ ∑ m ∈ squareWindow Y, u := Finset.sum_le_sum hterm
    _ = ((squareWindow Y).card : ℝ) * u := by simp [nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt Y) * u := mul_le_mul_of_nonneg_right hcard hu0
    _ ≤ (2 * Real.sqrt Y) * (3 * W) := mul_le_mul_of_nonneg_left huW (by positivity)
    _ = 6 * Real.sqrt Y * W := by ring
    _ ≤ 6 * W ^ 2 * P ^ (-4 : ℤ) := hfinal

/-- LEAF: Bound the strictly off-diagonal correlation contribution to the fixed-increment
additive square energy of the semiprime coefficient at the principal character, uniformly
over increments between delta times the window and three times that quantity. -/
theorem leaf_a22_p2_corr_principal_offdiagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
                ((if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                    windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                    p1 ≤ p2 ∧ m = p1 * p2 then (1 : DirichletCharacter ℂ q) m else 0) *
                 (starRingEnd ℂ)
                   (if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
                      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧
                      p1 ≤ p2 ∧ n = p1 * p2 then (1 : DirichletCharacter ℂ q) n else 0)).re *
                (∫ t in windowY X ε / 4..windowY X ε,
                  (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                  (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF: Bound the fixed-increment additive square energy of the principal-character
model subtraction term, uniformly over increments between delta times the window and three
times that quantity. -/
theorem leaf_a22_p2_corr_principal_model :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ, 0 < δ →
          δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy (windowY X ε) u
              (fun m : ℕ => -(((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
                    (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) -
                  1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
              C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- Assembly of the principal semiprime defect bound from the diagonal and off-diagonal
fixed-increment estimates and the model-subtraction estimate through the relative-window
transfer. -/
theorem leaf_a22_p2_corr_principal_split :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖p2SqDefect (1 : DirichletCharacter ℂ q) (windowY X ε)
              (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨Cd, Xd, hCd, hd⟩ :=
    leaf_a22_p2_corr_principal_diagonal B hB ε hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ :=
    leaf_a22_p2_corr_principal_offdiagonal B hB ε hε hε'
  obtain ⟨Cm, Xm, hCm, hm⟩ :=
    leaf_a22_p2_corr_principal_model B hB ε hε hε'
  refine ⟨16 * (Cd + Co + Cm), max (max (max Xd Xo) Xm) 1, by positivity, ?_⟩
  intro X H hX hHl hHu q hq hqP δ hδ hδu
  have hxd : Xd ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hxo : Xo ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hxm : Xm ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXone : 1 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  let Y := windowY X ε
  let P := Real.log X ^ B
  let a : ℕ → ℂ := fun m =>
    if ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧
        Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p1 : ℝ) ∧ p1 ≤ p2 ∧ m = p1 * p2
      then (1 : DirichletCharacter ℂ q) m else 0
  let b : ℕ → ℂ := fun m =>
    -(((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) -
        1 / Real.log (m : ℝ) : ℝ) : ℂ))
  let K := ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ)
  have hfixed_a : ∀ u ∈ Set.Icc (δ * Y) (3 * (δ * Y)),
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u a ≤ (Cd + Co) * K := by
    intro u hu
    have hdiag := hd X H hxd hHl hHu q hq hqP δ hδ hδu u hu.1 hu.2
    have hoff := ho X H hxo hHl hHu q hq hqP δ hδ hδu u hu.1 hu.2
    calc LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u a
        = (∑ m ∈ squareWindow Y, ‖a m‖ ^ 2 *
            (∫ t in Y / 4..Y,
              if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
          ∑ m ∈ squareWindow Y,
            ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
              (a m * (starRingEnd ℂ) (a n)).re *
              (∫ t in Y / 4..Y,
                (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
          unfold LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy
          exact square_energy_diag_offdiag_kl (squareWindow Y) a u (Y / 4) Y
      _ ≤ Cd * K + Co * K := by
          have hdK := hdiag
          have hoK := hoff
          simp only [K, Y, P, a, mul_assoc] at hdK hoK ⊢
          exact add_le_add hdK hoK
      _ = (Cd + Co) * K := by ring
  have hfixed_b : ∀ u ∈ Set.Icc (δ * Y) (3 * (δ * Y)),
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u b ≤ Cm * K := by
    intro u hu
    have hmb := hm X H hxm hHl hHu q hq hqP δ hδ hδu u hu.1 hu.2
    simp only [K, Y, P, b, mul_assoc] at hmb ⊢
    exact hmb
  have hrel_a := LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy_le_additive
    hY0 hδ a hfixed_a
  have hrel_b := LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy_le_additive
    hY0 hδ b hfixed_b
  have hint : (∫ t in windowY X ε / 4..windowY X ε,
      ‖p2SqDefect (1 : DirichletCharacter ℂ q) (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ (fun m => a m + b m) := by
    unfold LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    have hsum : p2SqDefect (1 : DirichletCharacter ℂ q) Y P δ t =
        ∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), (a m + b m) := by
      unfold p2SqDefect
      apply Finset.sum_congr rfl
      intro m hm
      dsimp only [a, b]
      simp only [if_true, sub_eq_add_neg]
    change ‖p2SqDefect (1 : DirichletCharacter ℂ q) Y P δ t‖ ^ 2 =
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), (a m + b m)‖ ^ 2
    rw [hsum]
  calc (∫ t in windowY X ε / 4..windowY X ε,
        ‖p2SqDefect (1 : DirichletCharacter ℂ q) (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ (fun m => a m + b m) := hint
    _ ≤ 2 * LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ a +
          2 * LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ b :=
        LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy_add_le hY0.le a b
    _ ≤ 2 * (8 * ((Cd + Co) * K)) + 2 * (8 * (Cm * K)) := by
        have h2a := mul_le_mul_of_nonneg_left hrel_a (by norm_num : (0 : ℝ) ≤ 2)
        have h2b := mul_le_mul_of_nonneg_left hrel_b (by norm_num : (0 : ℝ) ≤ 2)
        exact add_le_add h2a h2b
    _ = (16 * (Cd + Co + Cm)) *
          ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        simp only [K, P]
        ring

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_p2_corr_principal_split

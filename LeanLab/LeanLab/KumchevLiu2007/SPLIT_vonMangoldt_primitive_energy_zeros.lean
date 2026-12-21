import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, and
Liu and Zhan 1997 Lemma 5.1, pages 388 and 389.
Splits `leaf_block_square_vonMangoldt_primitive_energy` into four analytic
leaves: the wide-window regime, the short-window explicit formula and zero
energy transfer, Huxley's zero-density estimate, and the Vinogradov-Korobov
zero-free region with Siegel's theorem. The upper-cutoff edge tail and the
weighted zero-density summation are proved unconditionally here.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: P0088 page 15 and Liu and Zhan 1997 Lemma 5.1, wide-window regime.
Class EASY. For widths `u` at least `Y / (log X) ^ (4 * B + 1)` and at most
`3 * W`, the long-interval Siegel-Walfisz bound for centered prefixes gives
the required additive square energy saving. -/
theorem leaf_vonMangoldt_wide_window_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε / Real.log X ^ (4 * B + 1) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  sorry

/-- LEAF: Davenport, Multiplicative Number Theory, 2nd ed., ch. 17 p. 109 and
ch. 19 p. 117, combined with the unit-height zero count and mean-square
increment kernel transfer on the interior `[Y / 4, Y - u]`. Class HARD. -/
theorem leaf_vonMangoldt_short_explicit_and_zero_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y u : ℝ), 4 ≤ Y → 0 ≤ u → u ≤ Y / 4 →
      ∀ (q : ℕ), 1 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T : ℝ), 2 ≤ T → T ≤ Y →
        ∃ Z : Finset ℂ,
          (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
          (∫ t in Y / 4..Y - u,
            ‖∑ m ∈ (squareWindow Y).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
              squareCharacterCoefficient χ
                (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
            K * (Y * (Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T + Real.log ((q : ℝ) * Y)) ^ 2 +
              u ^ 2 * Real.log ((q : ℝ) * Y) ^ 2 *
                ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                  Y ^ (ρ.re - 1)) := by
  sorry

/-- LEAF: Huxley 1972 Invent. Math. 15 and 1975 Acta Arith. 26, zero-density
estimate for Dirichlet L-functions `L(s, χ)` with primitive `χ mod q`,
combined with the total zero count for `σ < 7 / 12`. Class HARD. -/
theorem leaf_LFunction_huxley_zero_density :
    ∃ D d : ℝ, 0 < D ∧ 0 ≤ d ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (T σ : ℝ), 2 ≤ T → σ ∈ Set.Icc (0 : ℝ) 1 → ∀ (Z : Finset ℂ),
        (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5 : ℝ) * (1 - σ)) := by
  sorry

/-- LEAF: Vinogradov-Korobov zero-free region and Siegel's theorem for primitive
Dirichlet characters with `q ≤ (log X) ^ B` and `|Im ρ| ≤ windowY X ε`. Class HARD. -/
theorem leaf_LFunction_vinogradov_korobov_zero_free (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ c γ X0 : ℝ, 0 < c ∧ γ < 1 ∧ 2 ≤ X0 ∧
      ∀ (X : ℝ), X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (ρ : ℂ), DirichletCharacter.LFunction χ ρ = 0 →
        0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ windowY X ε →
        ρ.re ≤ 1 - c / Real.log (windowY X ε) ^ γ := by
  sorry

private theorem weighted_zero_density_sum_local {ι : Type*} (S : Finset ι) (x w : ι → ℝ)
    {g L D η : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, g ≤ x i ∧ x i ≤ L)
    (hcount : ∀ t : ℝ, 0 ≤ t →
      (∑ i ∈ S.filter (fun i => x i ≤ t), w i) ≤ D * Real.exp ((1 - η) * t)) :
    ∑ i ∈ S, w i * Real.exp (-x i) ≤ (L + 1) * D * Real.exp (1 - η * g) := by
  let b := fun i => ⌊x i⌋₊
  let R := Finset.range (⌊L⌋₊ + 1)
  have hmap (i : ι) (hi : i ∈ S) : b i ∈ R :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hx i hi).2))
  have hstrip (k : ℕ) : ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) ≤
      D * Real.exp (1 - η * g) := by
    let F := S.filter (fun i => b i = k)
    have info (i : ι) (hi : i ∈ F) : i ∈ S ∧ (k : ℝ) ≤ x i ∧ x i < (k : ℝ) + 1 := by
      obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
      rw [← hik]
      exact ⟨his, Nat.floor_le (hg.trans (hx i his).1), Nat.lt_floor_add_one _⟩
    rcases F.eq_empty_or_nonempty with hempty | ⟨j, hj⟩
    · change ∑ i ∈ F, _ ≤ _
      rw [hempty, Finset.sum_empty]
      positivity
    have hsub : F ⊆ S.filter (fun i => x i ≤ (k : ℝ) + 1) := fun i hi =>
      Finset.mem_filter.mpr ⟨(info i hi).1, (info i hi).2.2.le⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
    have hkg := (hx j (info j hj).1).1.trans (info j hj).2.2.le
    calc
      _ ≤ ∑ i ∈ F, w i * Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (info i hi).2.1))
          (hw i (info i hi).1)
      _ = (∑ i ∈ F, w i) * Real.exp (-(k : ℝ)) := (Finset.sum_mul ..).symm
      _ ≤ (D * Real.exp ((1 - η) * ((k : ℝ) + 1))) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hsum.trans (hcount _ (by positivity))) (Real.exp_pos _).le
      _ = D * Real.exp ((1 - η) * ((k : ℝ) + 1) - (k : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; rfl
      _ ≤ D * Real.exp (1 - η * g) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD
        nlinarith [mul_le_mul_of_nonneg_left hkg hη]
  calc
    _ = ∑ k ∈ R, ∑ i ∈ S.filter (fun i => b i = k), w i * Real.exp (-x i) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ _k ∈ R, D * Real.exp (1 - η * g) := Finset.sum_le_sum fun k _ => hstrip k
    _ = ((⌊L⌋₊ : ℝ) + 1) * (D * Real.exp (1 - η * g)) := by simp [R]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact Nat.floor_le hL

private theorem weighted_zero_moment_le_of_huxley (Z : Finset ℂ) (m : ℂ → ℕ)
    {Y T D δ η : ℝ} (hY : 1 < Y) (hT : 0 < T) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hheight : T ^ (12 / 5 : ℝ) ≤ Y ^ (1 - η))
    (hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - δ)
    (hcount : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        D * T ^ ((12 / 5 : ℝ) * (1 - σ))) :
    ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) ≤
      (Real.log Y + 1) * D * Real.exp (1 - η * δ * Real.log Y) := by
  let L := Real.log Y
  let x := fun ρ : ℂ => (1 - ρ.re) * L
  have hY0 : 0 < Y := by linarith
  have hL : 0 < L := Real.log_pos hY
  have hx (ρ : ℂ) (hρ : ρ ∈ Z) : δ * L ≤ x ρ ∧ x ρ ≤ L := by
    obtain ⟨hl, hr⟩ := hstrip ρ hρ
    dsimp only [x]
    constructor <;> nlinarith
  have hd (t : ℝ) (ht : 0 ≤ t) :
      (∑ ρ ∈ Z.filter (fun ρ => x ρ ≤ t), (m ρ : ℝ)) ≤ D * Real.exp ((1 - η) * t) := by
    let σ := max (0 : ℝ) (1 - t / L)
    have hσ : σ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [div_nonneg ht hL.le])⟩
    have hsub : Z.filter (fun ρ => x ρ ≤ t) ⊆ Z.filter (fun ρ => σ ≤ ρ.re) := by
      intro ρ hρ
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hρ
      have ht' : 1 - ρ.re ≤ t / L := (le_div_iff₀ hL).mpr he
      exact Finset.mem_filter.mpr ⟨hz, max_le (hstrip ρ hz).1 (by linarith)⟩
    have hs : (1 - σ) * L ≤ t := by
      have hs' : 1 - σ ≤ t / L := by linarith [le_max_right (0 : ℝ) (1 - t / L)]
      exact (le_div_iff₀ hL).mp hs'
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    apply (hcount σ hσ).trans
    apply mul_le_mul_of_nonneg_left _ hD
    calc
      T ^ ((12 / 5 : ℝ) * (1 - σ)) = (T ^ (12 / 5 : ℝ)) ^ (1 - σ) := Real.rpow_mul hT.le _ _
      _ ≤ (Y ^ (1 - η)) ^ (1 - σ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hT.le _) hheight (sub_nonneg.mpr hσ.2)
      _ = Real.exp ((1 - η) * ((1 - σ) * L)) := by
        rw [← Real.rpow_mul hY0.le, Real.rpow_def_of_pos hY0]
        dsimp [L]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hη1))
  have hmass := weighted_zero_density_sum_local Z x (fun ρ => (m ρ : ℝ))
    (mul_nonneg hδ hL.le) hL.le hD hη (by intros; positivity) hx hd
  have hcongr : ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) =
      ∑ ρ ∈ Z, (m ρ : ℝ) * Real.exp (-x ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Real.rpow_def_of_pos hY0]
    congr 2
    dsimp [x, L]
    ring
  rw [hcongr]
  exact hmass.trans_eq (by dsimp [L]; ring)

private theorem card_window_squares_le {Y t u : ℝ} (hY : 0 < Y) (ht : Y / 4 ≤ t) (hu : 0 ≤ u) :
    (((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) ≤
      u / Real.sqrt Y + 1 := by
  set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
  rcases S.eq_empty_or_nonempty with he | ⟨m0, hm0⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
  have ht0 : 0 < t := by linarith
  have hlo : ∀ m ∈ S, Real.sqrt t ≤ m := fun m hm =>
    (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr (Finset.mem_filter.mp hm).2.1.le
  have hhi : ∀ m ∈ S, (m : ℝ) ≤ Real.sqrt (t + u) := fun m hm =>
    Real.le_sqrt_of_sq_le (Finset.mem_filter.mp hm).2.2
  have hsub : S ⊆ Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt (t + u)⌋₊ := fun m hm =>
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hlo m hm), Nat.le_floor (hhi m hm)⟩
  have hc' := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc'
  have hab : ⌈Real.sqrt t⌉₊ ≤ ⌊Real.sqrt (t + u)⌋₊ + 1 :=
    (Nat.ceil_le.mpr (hlo m0 hm0)).trans ((Nat.le_floor (hhi m0 hm0)).trans (Nat.le_succ _))
  have hc'' : (S.card : ℝ) ≤ (⌊Real.sqrt (t + u)⌋₊ : ℝ) + 1 - ⌈Real.sqrt t⌉₊ := by
    have : ((⌊Real.sqrt (t + u)⌋₊ + 1 - ⌈Real.sqrt t⌉₊ : ℕ) : ℝ) =
        (⌊Real.sqrt (t + u)⌋₊ : ℝ) + 1 - ⌈Real.sqrt t⌉₊ := by
      rw [Nat.cast_sub hab]; push_cast; ring
    rw [← this]; exact_mod_cast hc'
  have hfl : (⌊Real.sqrt (t + u)⌋₊ : ℝ) ≤ Real.sqrt (t + u) := Nat.floor_le (Real.sqrt_nonneg _)
  have hce : Real.sqrt t ≤ (⌈Real.sqrt t⌉₊ : ℝ) := Nat.le_ceil _
  have hdiff : Real.sqrt (t + u) - Real.sqrt t ≤ u / Real.sqrt Y := by
    have e1 := Real.sq_sqrt (show 0 ≤ t + u by linarith)
    have e2 := Real.sq_sqrt ht0.le
    have hge : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
    have key : (Real.sqrt (t + u) - Real.sqrt t) * (2 * Real.sqrt t) ≤ u := by nlinarith
    have hYt : Real.sqrt Y ≤ 2 * Real.sqrt t := by
      rw [show 2 * Real.sqrt t = Real.sqrt (4 * t) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    rw [le_div_iff₀ hsY]
    calc (Real.sqrt (t + u) - Real.sqrt t) * Real.sqrt Y
        ≤ (Real.sqrt (t + u) - Real.sqrt t) * (2 * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hYt (by linarith)
      _ ≤ u := key
  linarith

private theorem short_sum_integrable (Y u : ℝ) (c : ℕ → ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) volume a b := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- P0088 page 5 hypothesis A2.2 and page 15: assembly of
`leaf_block_square_vonMangoldt_primitive_energy` from the four analytic leaves
above, splitting into the wide-window regime and the short-window zero-density
regime plus the proved upper-cutoff edge tail. -/
theorem block_square_vonMangoldt_primitive_energy_of_four_leaves (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  obtain ⟨CW, XW, hCW, hWide⟩ := leaf_vonMangoldt_wide_window_energy B ε hB hε hε'
  obtain ⟨K_ez, hK_ez, hEZ⟩ := leaf_vonMangoldt_short_explicit_and_zero_energy
  obtain ⟨D_hux, d_hux, hD_hux, hd_hux, hHux⟩ := leaf_LFunction_huxley_zero_density
  obtain ⟨c_zf, γ_zf, X_zf, hc_zf, hγ_zf, hX_zf, hZF⟩ :=
    leaf_LFunction_vinogradov_korobov_zero_free B ε hB hε hε'
  have hgap : 0 < 1 - γ_zf := sub_pos.mpr hγ_zf
  -- Asymptotic thresholds for X
  have ha1 : ∀ᶠ X : ℝ in atTop, max (max XW X_zf) 4096 ≤ X := eventually_ge_atTop _
  have ha2 : ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have ha3 : ∀ᶠ X : ℝ in atTop, Real.log X ^ B ≤ X := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop B one_pos).bound one_pos,
      eventually_ge_atTop (2 : ℝ)] with X hb hX
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ X), Real.rpow_one] using hb
  have ha4 : ∀ᶠ X : ℝ in atTop, Real.log X ^ (3 * B + 2) ≤ windowY X ε ^ (1 / 120 : ℝ) := by
    have hexp : 0 < (7 / 12 + ε / 2) * (1 / 120) := by positivity
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (3 * B + 2) hexp).bound one_pos,
      eventually_ge_atTop (2 : ℝ)] with X hb hX
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hX0 : 0 ≤ X := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _), one_mul] at hb
    exact hb.trans_eq (by rw [windowY, ← Real.rpow_mul hX0])
  have ha5 : ∀ᶠ X : ℝ in atTop, 2 * Real.log X ^ (2 * B + 1) ≤ windowY X ε ^ (1 / 10 : ℝ) := by
    have hexp : 0 < (7 / 12 + ε / 2) * (1 / 10) := by positivity
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (2 * B + 1) hexp).bound
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 : ℝ)] with X hb hX
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hX0 : 0 ≤ X := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _)] at hb
    have heq : X ^ ((7 / 12 + ε / 2) * (1 / 10 : ℝ)) = windowY X ε ^ (1 / 10 : ℝ) := by
      rw [windowY, ← Real.rpow_mul hX0]
    linarith
  let E_pow : ℝ := 4 * B + d_hux + 1
  let c_eff : ℝ := (c_zf / 50) * (7 / 12 : ℝ) ^ (1 - γ_zf)
  have hc_eff : 0 < c_eff := by dsimp only [c_eff]; positivity
  have ha6 : ∀ᶠ X : ℝ in atTop,
      Real.exp (-c_eff * Real.log X ^ (1 - γ_zf)) ≤
        Real.log X ^ (-E_pow) / (Real.exp 1 * 2 ^ d_hux) := by
    have hsmall := (isLittleO_exp_neg_mul_rpow_atTop hc_eff (-E_pow / (1 - γ_zf))).bound
      (show (0 : ℝ) < 1 / (Real.exp 1 * 2 ^ d_hux) by positivity)
    have hlim := (tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop
    filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 2] with X hb hL
    have hL0 : 0 < Real.log X := by linarith
    have hpow : (Real.log X ^ (1 - γ_zf)) ^ (-E_pow / (1 - γ_zf)) = Real.log X ^ (-E_pow) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      field_simp [hgap.ne']
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _),
      hpow] at hb
    calc
      Real.exp (-c_eff * Real.log X ^ (1 - γ_zf))
          = Real.exp (-(c_eff * Real.log X ^ (1 - γ_zf))) := by ring_nf
      _ ≤ 1 / (Real.exp 1 * 2 ^ d_hux) * Real.log X ^ (-E_pow) := hb
      _ = _ := by ring
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (ha1.and (ha2.and (ha3.and (ha4.and (ha5.and ha6)))))
  let CS : ℝ := K_ez * (25 + 32 * D_hux) + 48
  refine ⟨max CW CS, X0, hCW.trans_le (le_max_left _ _), ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  obtain ⟨hXbase, hLB2, hLB_le_X, hT_log, hu_log, hexp_kill⟩ := hX0 X hX
  have hXW : XW ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hXbase)
  have hXzf : X_zf ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hXbase)
  have hX4096 : 4096 ≤ X := (le_max_right _ _).trans hXbase
  have hX_pos : 0 < X := by linarith
  set Y := windowY X ε with hYdef
  set L := Real.log X with hLdef
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  set c := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) with hcdef
  have hL_ge2 : 2 ≤ L := by
    have : Real.log 4096 ≤ L := Real.log_le_log (by norm_num) hX4096
    have h12 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
    nlinarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have hP_pos : 0 < P := zpow_pos (Real.rpow_pos_of_pos hL_pos _) _
  have hP_inv : P = (L ^ (4 * B))⁻¹ := by
    rw [hPdef, zpow_neg, zpow_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    congr 2; ring
  have hP16 : P ≤ 1 / 16 := by
    rw [hPdef, zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (L ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hLB2 4
  have hY16 : 16 ≤ Y := by
    have h1' : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2' : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4096 (by norm_num)
    have h3' : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hY_pos : 0 < Y := by linarith
  have hY_le_X : Y ≤ X := by
    calc Y ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one X
  have hlogY_lo : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    rw [hYdef, windowY, Real.log_rpow hX_pos]
    nlinarith [mul_nonneg hε.le hL_pos.le]
  have hlogY_hi : Real.log Y ≤ L := Real.log_le_log hY_pos hY_le_X
  have hlogY_pos : 0 < Real.log Y := by linarith
  -- Case split on wide vs short window
  by_cases hwide_case : Y / L ^ (4 * B + 1) ≤ u
  · refine (hWide X hXW W hW1 hW2 q hq1 hq2 χ hχ u hwide_case hu2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left CW CS) (sq_nonneg u)) hP_pos.le)
      (sq_nonneg L)
  -- Short window regime: Y ^ (3 / 5) ≤ u < Y / L ^ (4 * B + 1)
  have hu_lt : u < Y / L ^ (4 * B + 1) := lt_of_not_ge hwide_case
  have hs_le_u : Real.sqrt Y ≤ u := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)).trans hu1
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr hY_pos) hs_le_u
  have huP : u ≤ 3 * (Y * P) := hu2.trans (mul_le_mul_of_nonneg_left hW2 (by norm_num))
  have hu_le_Y4 : u ≤ Y / 4 := by
    have := mul_le_mul_of_nonneg_left hP16 hY_pos.le
    linarith only [huP, this, hY_pos]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  -- Split additiveSquareEnergy at Y - u
  have hsplit : additiveSquareEnergy Y u c =
      (∫ t in Y / 4..Y - u, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) +
      (∫ t in Y - u..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
    unfold additiveSquareEnergy
    exact (intervalIntegral.integral_add_adjacent_intervals
      (short_sum_integrable Y u c (Y / 4) (Y - u))
      (short_sum_integrable Y u c (Y - u) Y)).symm
  -- Edge tail bound on [Y - u, Y]
  have hEdge : (∫ t in Y - u..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) ≤
      48 * u ^ 2 * P * L ^ 2 := by
    have hc_bound : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 2 * L := by
      intro m hm
      have hmem := (Finset.mem_filter.mp hm).2
      have hm0 : 0 < (m : ℝ) := (by positivity : 0 < Real.sqrt Y / 2).trans_le hmem.1
      have hmX : (m : ℝ) ≤ X := by
        have hroot : Real.sqrt Y ≤ X :=
          (Real.sqrt_le_left hX_pos.le).2 (hY_le_X.trans (by nlinarith))
        exact hmem.2.le.trans hroot
      rw [hcdef]
      unfold squareCharacterCoefficient
      have hweight : ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ L := calc
        _ ≤ ArithmeticFunction.vonMangoldt m * 1 := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Real.log m := by simpa only [mul_one] using ArithmeticFunction.vonMangoldt_le_log
        _ ≤ L := Real.log_le_log hm0 hmX
      have hcenter : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      exact (norm_sub_le _ _).trans (by linarith)
    have hpt : ∀ t ∈ Set.Icc (Y - u) Y,
        ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 ≤
          (2 * L * (u / Real.sqrt Y + 1)) ^ 2 := by
      intro t ht
      set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
      have hcard := card_window_squares_le hY_pos (by linarith [ht.1]) hu_pos.le
      have hnorm : ‖∑ m ∈ S, c m‖ ≤ 2 * L * (u / Real.sqrt Y + 1) := calc
        _ ≤ ∑ m ∈ S, ‖c m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S, (2 * L) := Finset.sum_le_sum fun m hm => hc_bound m (Finset.mem_filter.mp hm).1
        _ = 2 * L * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hint := intervalIntegral.integral_mono_on (by linarith)
      (short_sum_integrable Y u c (Y - u) Y) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show Y - (Y - u) = u by ring] at hint
    have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    have hunit : 1 ≤ u / Real.sqrt Y := (le_div_iff₀ hroot).2 (by simpa using hs_le_u)
    have hsq : (2 * L * (u / Real.sqrt Y + 1)) ^ 2 ≤ (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 2
    refine hint.trans ?_
    calc
      u * (2 * L * (u / Real.sqrt Y + 1)) ^ 2
          ≤ u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 := mul_le_mul_of_nonneg_left hsq hu_pos.le
      _ = 16 * u ^ 2 * L ^ 2 * (u / Y) := by
        rw [show u * (2 * L * (2 * (u / Real.sqrt Y))) ^ 2 =
          16 * u * L ^ 2 * (u / Real.sqrt Y) ^ 2 by ring, div_pow, Real.sq_sqrt hY_pos.le]
        ring
      _ ≤ 16 * u ^ 2 * L ^ 2 * (3 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hY_pos]
        linarith only [huP]
      _ = 48 * u ^ 2 * P * L ^ 2 := by ring
  -- Choose truncation height T = Y / u * L ^ (2 * B + 2)
  let T : ℝ := Y / u * L ^ (2 * B + 2)
  have hT_ge2 : 2 ≤ T := by
    have h1' : L ^ (4 * B + 1) ≤ Y / u := by
      rw [le_div_iff₀ hu_pos]
      have := (lt_div_iff₀ (Real.rpow_pos_of_pos hL_pos (4 * B + 1))).mp hu_lt
      linarith
    have ha : 2 ≤ L ^ (4 * B + 1) :=
      hL_ge2.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ L) (by linarith : (1 : ℝ) ≤ 4 * B + 1))
    have hb : 1 ≤ L ^ (2 * B + 2) := Real.one_le_rpow (by linarith) (by positivity)
    have hprod : L ^ (4 * B + 1) * L ^ (2 * B + 2) ≤ T :=
      mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hL_pos.le _)
    nlinarith
  have hT_pos : 0 < T := by linarith
  have hqT_bound : (q : ℝ) * T ≤ Y ^ (49 / 120 : ℝ) := by
    have hyu : Y / u ≤ Y ^ (2 / 5 : ℝ) := by
      rw [div_le_iff₀ hu_pos]
      have hmul : Y ^ (2 / 5 : ℝ) * Y ^ (3 / 5 : ℝ) = Y := by
        rw [← Real.rpow_add hY_pos]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hu1 (Real.rpow_nonneg hY_pos.le (2 / 5 : ℝ))]
    calc
      (q : ℝ) * T = (q : ℝ) * (Y / u * L ^ (2 * B + 2)) := rfl
      _ ≤ L ^ B * (Y ^ (2 / 5 : ℝ) * L ^ (2 * B + 2)) := by gcongr
      _ = Y ^ (2 / 5 : ℝ) * (L ^ B * L ^ (2 * B + 2)) := by ring
      _ = Y ^ (2 / 5 : ℝ) * L ^ (3 * B + 2) := by
        rw [← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ Y ^ (2 / 5 : ℝ) * Y ^ (1 / 120 : ℝ) := by gcongr
      _ = Y ^ (49 / 120 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
  have hqT_le_Y : (q : ℝ) * T ≤ Y := by
    refine hqT_bound.trans ?_
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by norm_num : (49 / 120 : ℝ) ≤ 1)
  have hT_le_Y : T ≤ Y := by
    calc T = 1 * T := (one_mul T).symm
      _ ≤ (q : ℝ) * T := mul_le_mul_of_nonneg_right hq1_r hT_pos.le
      _ ≤ Y := hqT_le_Y
  have hheight : ((q : ℝ) * T) ^ (12 / 5 : ℝ) ≤ Y ^ (1 - (1 / 50 : ℝ)) := by
    calc
      ((q : ℝ) * T) ^ (12 / 5 : ℝ)
          ≤ (Y ^ (49 / 120 : ℝ)) ^ (12 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hqT_bound (by norm_num)
      _ = Y ^ (1 - (1 / 50 : ℝ)) := by rw [← Real.rpow_mul hY_pos.le]; norm_num
  -- Apply explicit formula + zero energy leaf
  obtain ⟨Z, hZ_mem, hInt⟩ := hEZ Y u (by linarith) hu_pos.le hu_le_Y4 q hq1 χ hχ T hT_ge2 hT_le_Y
  let m := fun ρ : ℂ => analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
  have hlog_qY : Real.log ((q : ℝ) * Y) ≤ 2 * L := by
    rw [Real.log_mul hq_pos.ne' hY_pos.ne']
    have hlogq : Real.log (q : ℝ) ≤ L := Real.log_le_log hq_pos (hq2.trans hLB_le_X)
    linarith
  have hlog_qY0 : 0 ≤ Real.log ((q : ℝ) * Y) := Real.log_nonneg (by nlinarith)
  -- Explicit formula remainder bound
  have hRem : Y * (Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T + Real.log ((q : ℝ) * Y)) ^ 2 ≤
      25 * u ^ 2 * P * L ^ 2 := by
    have hsq_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
    have hterm1 : Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T ≤
        4 * u / (Real.sqrt Y * L ^ (2 * B)) := by
      have hsq_log : Real.log ((q : ℝ) * Y) ^ 2 ≤ 4 * L ^ 2 := by
        have := pow_le_pow_left₀ hlog_qY0 hlog_qY 2; linarith
      calc
        Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T
            ≤ Real.sqrt Y * (4 * L ^ 2) / T := by gcongr
        _ = 4 * u / (Real.sqrt Y * L ^ (2 * B)) := by
          dsimp only [T]
          have hpow : L ^ (2 * B + 2) = L ^ (2 * B) * L ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_add hL_pos]
          rw [hpow]
          have hsy : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_pos.le
          field_simp [hu_pos.ne', hsq_pos.ne', hL_pos.ne', hY_pos.ne',
            (Real.rpow_pos_of_pos hL_pos (2 * B)).ne']
          rw [← hsy]
          ring
    have hterm2 : Real.log ((q : ℝ) * Y) ≤ u / (Real.sqrt Y * L ^ (2 * B)) := by
      have h1' : 2 * L ≤ u / (Real.sqrt Y * L ^ (2 * B)) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul : 2 * L * (Real.sqrt Y * L ^ (2 * B)) =
            Real.sqrt Y * (2 * L ^ (2 * B + 1)) := by
          have : L ^ (2 * B + 1) = L ^ (2 * B) * L := by
            rw [Real.rpow_add hL_pos, Real.rpow_one]
          rw [this]; ring
        rw [hmul]
        calc
          Real.sqrt Y * (2 * L ^ (2 * B + 1))
              ≤ Real.sqrt Y * Y ^ (1 / 10 : ℝ) := by gcongr
          _ = Y ^ (3 / 5 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]; norm_num
          _ ≤ u := hu1
      exact hlog_qY.trans h1'
    have hsum : Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T + Real.log ((q : ℝ) * Y) ≤
        5 * u / (Real.sqrt Y * L ^ (2 * B)) := by
      have : 4 * u / (Real.sqrt Y * L ^ (2 * B)) + u / (Real.sqrt Y * L ^ (2 * B)) =
          5 * u / (Real.sqrt Y * L ^ (2 * B)) := by ring
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    calc
      Y * (Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T + Real.log ((q : ℝ) * Y)) ^ 2
          ≤ Y * (5 * u / (Real.sqrt Y * L ^ (2 * B))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hY_pos.le
      _ = 25 * u ^ 2 * P := by
        have hp : (L ^ (2 * B)) ^ 2 = L ^ (4 * B) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hL_pos.le]; congr 1; ring
        rw [hP_inv, div_pow, mul_pow, mul_pow, Real.sq_sqrt hY_pos.le, hp]
        field_simp [hY_pos.ne', (Real.rpow_pos_of_pos hL_pos (4 * B)).ne']
      _ ≤ 25 * u ^ 2 * P * L ^ 2 := by
        nth_rw 1 [← mul_one (25 * u ^ 2 * P)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  -- Zero moment bound via Huxley density + Vinogradov-Korobov zero-free region
  have hlog_qT : Real.log ((q : ℝ) * T) ≤ 2 * L :=
    (Real.log_le_log (by positivity) hqT_le_Y).trans (hlogY_hi.trans (by linarith))
  have hqT_log_le : Real.log ((q : ℝ) * T) ^ d_hux ≤ (2 * L) ^ d_hux := by
    have hlog_qT0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    exact Real.rpow_le_rpow hlog_qT0 hlog_qT hd_hux
  have hcount_hux : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        (D_hux * (2 * L) ^ d_hux) * ((q : ℝ) * T) ^ ((12 / 5 : ℝ) * (1 - σ)) := by
    intro σ hσ
    exact (hHux q hq1 χ hχ T σ hT_ge2 hσ Z hZ_mem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqT_log_le hD_hux.le) (by positivity))
  have hstrip : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c_zf / Real.log Y ^ γ_zf := by
    intro ρ hρ
    obtain ⟨hLzero, hre0, hre1, him⟩ := hZ_mem ρ hρ
    exact ⟨hre0.le, hZF X hXzf q hq1 hq2 χ hχ ρ hLzero hre0 hre1 (him.trans hT_le_Y)⟩
  have hZM := weighted_zero_moment_le_of_huxley Z m (Y := Y) (T := (q : ℝ) * T)
    (D := D_hux * (2 * L) ^ d_hux) (δ := c_zf / Real.log Y ^ γ_zf) (η := 1 / 50)
    (by linarith) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num)
    hheight hstrip hcount_hux
  have hexp_le : Real.exp (1 - 1 / 50 * (c_zf / Real.log Y ^ γ_zf) * Real.log Y) ≤
      Real.exp 1 * Real.exp (-c_eff * L ^ (1 - γ_zf)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1' : c_eff * L ^ (1 - γ_zf) ≤ 1 / 50 * (c_zf / Real.log Y ^ γ_zf) * Real.log Y := by
      have hpow : Real.log Y ^ (1 - γ_zf) = Real.log Y / Real.log Y ^ γ_zf := by
        rw [Real.rpow_sub hlogY_pos, Real.rpow_one]
      have hcomp : ((7 / 12 : ℝ) * L) ^ (1 - γ_zf) ≤ Real.log Y ^ (1 - γ_zf) :=
        Real.rpow_le_rpow (by positivity) hlogY_lo hgap.le
      rw [Real.mul_rpow (by norm_num) hL_pos.le, hpow] at hcomp
      have hmul := mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ c_zf / 50)
      dsimp only [c_eff]
      linarith
    linarith
  have hZM_le : ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) ≤ 8 * D_hux * P := by
    have hLY1 : Real.log Y + 1 ≤ 2 * L := by linarith
    have h2L : (2 * L) ^ d_hux = 2 ^ d_hux * L ^ d_hux :=
      Real.mul_rpow (by norm_num) hL_pos.le
    calc
      ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1)
          ≤ (Real.log Y + 1) * (D_hux * (2 * L) ^ d_hux) *
              Real.exp (1 - 1 / 50 * (c_zf / Real.log Y ^ γ_zf) * Real.log Y) := hZM
      _ ≤ (2 * L) * (D_hux * (2 ^ d_hux * L ^ d_hux)) *
            (Real.exp 1 * Real.exp (-c_eff * L ^ (1 - γ_zf))) := by
        rw [← h2L]; gcongr
      _ ≤ (2 * L) * (D_hux * (2 ^ d_hux * L ^ d_hux)) *
            (Real.exp 1 * (L ^ (-E_pow) / (Real.exp 1 * 2 ^ d_hux))) := by
        gcongr
      _ = 2 * D_hux * P := by
        have hcomb : L * L ^ d_hux * L ^ (-E_pow) = P := by
          rw [hP_inv]
          calc L * L ^ d_hux * L ^ (-E_pow)
              = L ^ (1 : ℝ) * L ^ d_hux * L ^ (-E_pow) := by rw [Real.rpow_one]
            _ = L ^ (1 + d_hux + -E_pow) := by rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
            _ = L ^ (-(4 * B)) := by congr 1; dsimp only [E_pow]; ring
            _ = (L ^ (4 * B))⁻¹ := Real.rpow_neg hL_pos.le _
        have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h2d : (2 : ℝ) ^ d_hux ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        calc
          (2 * L) * (D_hux * (2 ^ d_hux * L ^ d_hux)) *
              (Real.exp 1 * (L ^ (-E_pow) / (Real.exp 1 * 2 ^ d_hux)))
              = 2 * D_hux * (L * L ^ d_hux * L ^ (-E_pow)) := by field_simp [he1, h2d]
          _ = 2 * D_hux * P := by rw [hcomb]
      _ ≤ 8 * D_hux * P := by nlinarith [mul_pos hD_hux hP_pos]
  have hZM_term : u ^ 2 * Real.log ((q : ℝ) * Y) ^ 2 *
      (∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1)) ≤ 32 * D_hux * u ^ 2 * P * L ^ 2 := by
    have hsq_log : Real.log ((q : ℝ) * Y) ^ 2 ≤ 4 * L ^ 2 := by
      have := pow_le_pow_left₀ hlog_qY0 hlog_qY 2; linarith
    have hZM0 : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      u ^ 2 * Real.log ((q : ℝ) * Y) ^ 2 * (∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1))
          ≤ u ^ 2 * (4 * L ^ 2) * (8 * D_hux * P) := by gcongr
      _ = 32 * D_hux * u ^ 2 * P * L ^ 2 := by ring
  -- Combine interior + edge tail
  rw [hsplit]
  have hInt_bound : (∫ t in Y / 4..Y - u, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) ≤
      K_ez * (25 + 32 * D_hux) * u ^ 2 * P * L ^ 2 := by
    refine hInt.trans ?_
    calc
      K_ez * (Y * (Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 / T + Real.log ((q : ℝ) * Y)) ^ 2 +
          u ^ 2 * Real.log ((q : ℝ) * Y) ^ 2 * (∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1)))
          ≤ K_ez * (25 * u ^ 2 * P * L ^ 2 + 32 * D_hux * u ^ 2 * P * L ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hRem hZM_term) hK_ez.le
      _ = K_ez * (25 + 32 * D_hux) * u ^ 2 * P * L ^ 2 := by ring
  calc
    (∫ t in Y / 4..Y - u, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) +
      (∫ t in Y - u..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
        ≤ K_ez * (25 + 32 * D_hux) * u ^ 2 * P * L ^ 2 + 48 * u ^ 2 * P * L ^ 2 :=
          add_le_add hInt_bound hEdge
    _ = CS * u ^ 2 * P * L ^ 2 := by dsimp only [CS]; ring
    _ ≤ max CW CS * u ^ 2 * P * L ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right CW CS) (sq_nonneg u)) hP_pos.le)
          (sq_nonneg L)

end LeanLab.KumchevLiu2007.BlockSplit628

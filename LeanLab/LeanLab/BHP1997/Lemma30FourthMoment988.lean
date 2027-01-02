/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.MeanValue132

namespace LeanLab.BHP1997.MeanValue132

open Classical Complex Filter Finset MeasureTheory

/-- CONDITIONAL on Lemma 9. Pages 22 and 45. Average the discrete
fourth-moment bound over translates of the unit-spaced height grid. -/
theorem lemma9_nonprincipal_integral (h9 : Lemma9) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧
      ∀ (x R : ℝ) (M q : ℕ), 2 ≤ x → 2 ≤ R → R ≤ x →
        2 ≤ M → (M : ℝ) ≤ x → 1 ≤ q → (q : ℝ) ≤ x →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in (-(M : ℝ))..(M : ℝ), ‖partialSum R χ t‖ ^ 4) ≤
          C * ((q : ℝ) * M * Real.log x ^ B +
            Real.log x ^ 4 * (2 * M * q) *
              ((q : ℝ) ^ 2 / (M : ℝ) ^ 2 + R ^ 2 / (M : ℝ) ^ 4)) := by
  classical
  obtain ⟨B, C, hB, hC, hmoment⟩ := h9
  refine ⟨B, C, hB, hC, ?_⟩
  intro x R M q hx hR hRx hM hMx hq hqx
  let _ : NeZero q := ⟨by omega⟩
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let I := Finset.range (2 * M)
  let t (u : ℝ) (i : ℕ) : ℝ := (i : ℝ) - M + u
  let f (χ : DirichletCharacter ℂ q) (v : ℝ) := ‖partialSum R χ v‖ ^ 4
  have hf (χ : DirichletCharacter ℂ q) : Continuous (f χ) := by
    apply Continuous.pow (Continuous.norm ?_)
    unfold partialSum
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt ((Finset.mem_Icc.mp hn).1))
    have he : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    refine continuous_const.div (he.const_cpow (Or.inl hn0)) (fun v => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have htcont (i : ℕ) : Continuous (fun u => t u i) := continuous_const.add continuous_id
  have htranslate (χ : DirichletCharacter ℂ q) :
      (∫ v in (-(M : ℝ))..(M : ℝ), f χ v) =
        ∑ i ∈ I, ∫ u in (0 : ℝ)..1, f χ (t u i) := by
    let endpoints (i : ℕ) : ℝ := (i : ℝ) - M
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := endpoints) (n := 2 * M) (f := f χ) (fun k _ => (hf χ).intervalIntegrable _ _)
    have hstart : endpoints 0 = -(M : ℝ) := by simp [endpoints]
    have hend : endpoints (2 * M) = (M : ℝ) := by simp [endpoints]; ring
    rw [hstart, hend] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ v in endpoints i..endpoints (i + 1), f χ v) =
      ∫ u in (0 : ℝ)..1, f χ (endpoints i + u)
    rw [intervalIntegral.integral_comp_add_left]
    simp [endpoints]
    ring_nf
  let g (u : ℝ) (p : ℕ × DirichletCharacter ℂ q) : ℝ × DirichletCharacter ℂ q :=
    (t u p.1, p.2)
  let S (u : ℝ) := (I ×ˢ X).image (g u)
  have hginj (u : ℝ) : Set.InjOn (g u) (↑(I ×ˢ X) : Set (ℕ × DirichletCharacter ℂ q)) := by
    intro p _ p' _ he
    apply Prod.ext
    · have he' : t u p.1 = t u p'.1 := congrArg Prod.fst he
      have hcast : (p.1 : ℝ) = p'.1 := by dsimp [t] at he'; linarith
      exact_mod_cast hcast
    · have he' := congrArg Prod.snd he
      exact he'
  have hspace (u : ℝ) : Thm4.WellSpaced (S u) := by
    intro p hp p' hp' hne hχ
    obtain ⟨⟨i, χ⟩, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨j, ψ⟩, hj, rfl⟩ := Finset.mem_image.mp hp'
    change χ = ψ at hχ
    subst ψ
    have hij : i ≠ j := fun e => hne (by subst j; rfl)
    show 1 ≤ |t u i - t u j|
    have he : t u i - t u j = (i : ℝ) - j := by dsimp [t]; ring
    rw [he]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi : (i : ℝ) ≤ j := by exact_mod_cast hlt.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi)]
      have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have hj : (j : ℝ) ≤ i := by exact_mod_cast hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hj)]
      have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hcount (u : ℝ) : ((S u).card : ℝ) ≤ 2 * M * q := by
    have hchars : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have hX : X.card ≤ q := by
      have h := Finset.card_filter_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
        (p := fun χ => χ ≠ 1)
      rw [Finset.card_univ, hchars] at h
      exact h.trans (Nat.totient_le q)
    have hS : (S u).card ≤ 2 * M * q := by
      dsimp [S]
      rw [Finset.card_image_of_injOn (hginj u), Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_left _ hX
    exact_mod_cast hS
  have hrem (u : ℝ) : remainder x R M (S u) =
      Real.log x ^ 4 * ((S u).card : ℝ) *
        ((q : ℝ) ^ 2 / (M : ℝ) ^ 2 + R ^ 2 / (M : ℝ) ^ 4) := by
    unfold remainder
    apply add_eq_left.mpr
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨⟨i, χ⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
    simp [g, hχ]
  let K : ℝ := C * ((q : ℝ) * M * Real.log x ^ B +
    Real.log x ^ 4 * (2 * M * q) * ((q : ℝ) ^ 2 / (M : ℝ) ^ 2 + R ^ 2 / (M : ℝ) ^ 4))
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      (∑ i ∈ I, ∑ χ ∈ X, f χ (t u i)) ≤ K := by
    have htime : ∀ p ∈ S u, |p.1| ≤ (M : ℝ) := by
      intro p hp
      obtain ⟨⟨i, χ⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      have hi : i < 2 * M := Finset.mem_range.mp (Finset.mem_product.mp hmem).1
      have hc : (i : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      change |t u i| ≤ (M : ℝ)
      rw [abs_le]
      dsimp [t]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, hu.1, hu.2]
    have h := hmoment x R (M : ℝ) q (S u) hx hR hRx (by exact_mod_cast hM) hMx hq hqx
      (hspace u) htime
    rw [hrem u] at h
    calc (∑ i ∈ I, ∑ χ ∈ X, f χ (t u i)) =
          ∑ p ∈ S u, ‖partialSum R p.2 p.1‖ ^ 4 := by
            rw [show S u = (I ×ˢ X).image (g u) from rfl, Finset.sum_image (hginj u),
              Finset.sum_product]
      _ ≤ _ := h
      _ ≤ K := by
        unfold K
        gcongr
        exact hcount u
  have hcont : Continuous (fun u => ∑ i ∈ I, ∑ χ ∈ X, f χ (t u i)) := by
    exact continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun χ _ => (hf χ).comp (htcont i)
  have hfinal : (∑ χ ∈ X, ∫ v in (-(M : ℝ))..(M : ℝ), f χ v) ≤ K := by
    calc (∑ χ ∈ X, ∫ v in (-(M : ℝ))..(M : ℝ), f χ v) =
          ∫ u in (0 : ℝ)..1, ∑ i ∈ I, ∑ χ ∈ X, f χ (t u i) := by
            simp_rw [htranslate]
            rw [Finset.sum_comm, intervalIntegral.integral_finsetSum]
            · apply Finset.sum_congr rfl
              intro i hi
              rw [intervalIntegral.integral_finsetSum]
              exact fun χ _ => ((hf χ).comp (htcont i)).intervalIntegrable _ _
            · intro i hi
              exact (continuous_finsetSum _ fun χ _ => (hf χ).comp (htcont i)).intervalIntegrable _ _
      _ ≤ ∫ _ in (0 : ℝ)..1, K := intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpoint
      _ = K := by simp
  convert hfinal using 1
  apply Finset.sum_congr
  · ext χ; simp [X]
  · intro χ hχ; rfl

/-- CONDITIONAL on Lemma 9. Pages 22 and 45. In the height range where the
two explicit remainders are bounded, the unweighted nonprincipal fourth
moment grows at most linearly with the height. -/
theorem lemma9_window_fourth_moment (h9 : Lemma9) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧
      ∀ (x L T : ℝ) (q : ℕ), Real.exp 1 ≤ x → 2 ≤ L → L ≤ x →
        2 ≤ T → T + 1 ≤ x → 1 ≤ q → (q : ℝ) ≤ T → L ≤ 2 * T ^ 2 →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in (-T)..T, ‖partialSum L χ t‖ ^ 4) ≤
          C * (q : ℝ) * T * Real.log x ^ B := by
  obtain ⟨B, C, hB, hC, h⟩ := lemma9_nonprincipal_integral h9
  refine ⟨max B 4, 22 * C, by positivity, by positivity, ?_⟩
  intro x L T q hx hL hLx hT hTx hq hqT hLT
  let M : ℕ := ⌈T⌉₊
  have hTM : T ≤ (M : ℝ) := Nat.le_ceil _
  have hMx : (M : ℝ) ≤ x := (Nat.ceil_lt_add_one (by positivity : 0 ≤ T)).le.trans hTx
  have hM2 : (M : ℝ) ≤ 2 * T := by
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ T)).le]
  have hM : 2 ≤ M := by exact_mod_cast hT.trans hTM
  have hMpos : 0 < (M : ℝ) := by linarith
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have ha : (q : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 1 := by
    exact (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hqT.trans hTM) 2)
  have hb : L ^ 2 / (M : ℝ) ^ 4 ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hLM : L ≤ 2 * (M : ℝ) ^ 2 := hLT.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTM 2) (by norm_num))
    nlinarith [pow_le_pow_left₀ (show 0 ≤ L by linarith) hLM 2]
  have hlogB : Real.log x ^ B ≤ Real.log x ^ max B 4 :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hlog4 : Real.log x ^ 4 ≤ Real.log x ^ max B 4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  refine le_trans (Finset.sum_le_sum (fun χ _ => ?_))
    ((h x L M q hx2 hL hLx hM hMx hq (hqT.trans (hTM.trans hMx))).trans ?_)
  · have hct : Continuous (fun t => ‖partialSum L χ t‖ ^ 4) := by
      apply Continuous.pow (Continuous.norm ?_)
      unfold partialSum
      apply continuous_finsetSum
      intro n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt ((Finset.mem_Icc.mp hn).1))
      have he : Continuous Thm4.half := by unfold Thm4.half; fun_prop
      refine continuous_const.div (he.const_cpow (Or.inl hn0)) (fun v => ?_)
      rw [Ne, Complex.cpow_eq_zero_iff]
      tauto
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      hTM (Filter.Eventually.of_forall fun _ => by positivity) (hct.intervalIntegrable _ _)
  · have hBmain : (q : ℝ) * M * Real.log x ^ B ≤ (q : ℝ) * (2 * T) * Real.log x ^ max B 4 := by
      gcongr
    have hRmain :
        Real.log x ^ 4 * (2 * (M : ℝ) * q) * ((q : ℝ) ^ 2 / M ^ 2 + L ^ 2 / M ^ 4) ≤
          Real.log x ^ max B 4 * (2 * (2 * T) * q) * (1 + 4) := by
      gcongr
    calc C * ((q : ℝ) * M * Real.log x ^ B +
        Real.log x ^ 4 * (2 * (M : ℝ) * q) * ((q : ℝ) ^ 2 / M ^ 2 + L ^ 2 / M ^ 4)) ≤
          C * ((q : ℝ) * (2 * T) * Real.log x ^ max B 4 +
            Real.log x ^ max B 4 * (2 * (2 * T) * q) * (1 + 4)) := by gcongr
      _ = _ := by ring

end LeanLab.BHP1997.MeanValue132

import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_prime_corr_nonprincipal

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

/-- LEAF: Bound the diagonal contribution to the fixed-increment additive square energy
of the prime indicator coefficient at the principal character, uniformly over increments
between delta times the window and three times that quantity. -/
theorem leaf_a22_prime_corr_principal_diagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ‖(if m.Prime then (1 : DirichletCharacter ℂ q) m else 0)‖ ^ 2 *
              (∫ t in windowY X ε / 4..windowY X ε,
                if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := a22_prime_diagonal_bound B hB ε hε hε'
  refine ⟨C, X0, hC, ?_⟩
  intro X H hX hlo hhi q hq hqP δ hδ hδu u hu1 hu2
  exact hbound X H hX hlo hhi q hq hqP (1 : DirichletCharacter ℂ q) δ hδ hδu u hu1 hu2

/-- LEAF: Bound the strictly off-diagonal correlation contribution to the fixed-increment
additive square energy of the prime indicator coefficient at the principal character,
uniformly over increments between delta times the window and three times that quantity. -/
theorem leaf_a22_prime_corr_principal_offdiagonal :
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
                ((if m.Prime then (1 : DirichletCharacter ℂ q) m else 0) *
                 (starRingEnd ℂ)
                   (if n.Prime then (1 : DirichletCharacter ℂ q) n else 0)).re *
                (∫ t in windowY X ε / 4..windowY X ε,
                  (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                  (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF: Bound the fixed-increment additive square energy of the principal-character
reciprocal-logarithm subtraction term, uniformly over increments between delta times the
window and three times that quantity. -/
theorem leaf_a22_prime_corr_principal_model :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ, 0 < δ →
          δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy (windowY X ε) u
              (fun m : ℕ => -(((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
              C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

open LeanLab.KumchevLiu2007.BlockSplit628 in
/-- A positive lower bound on all coefficients gives a lower bound on the
fixed-increment square energy through the number of squares in each window. -/
theorem a22_real_model_energy_lower_bound {Y W a : ℝ} (hY0 : 0 < Y)
    (hW4 : 4 * Real.sqrt Y ≤ W) (hWY : W ≤ Y / 8) (ha : 0 < a)
    (v : ℕ → ℝ) (hweight : ∀ m ∈ squareWindow Y, a ≤ v m) :
    W ^ 2 * a ^ 2 / 64 ≤ additiveSquareEnergy Y W (fun m => -((v m : ℝ) : ℂ)) := by
  classical
  let R := Real.sqrt Y
  let c (m : ℕ) : ℂ := -((v m : ℝ) : ℂ)
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR2 : R ^ 2 = Y := Real.sq_sqrt hY0.le
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW4
  let f (t : ℝ) := ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + W), c m‖ ^ 2
  have hfInt (a b : ℝ) : IntervalIntegrable f volume a b :=
    Eq33RouteD.short_sum_sq_intervalIntegrable (squareWindow Y) c W a b
  have hlocal (t : ℝ) (ht : t ∈ Set.Icc (Y / 2) (3 * Y / 4)) :
      (W / (4 * R) * a) ^ 2 ≤ f t := by
    let r := Real.sqrt t
    let s := Real.sqrt (t + W)
    let N := (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + W)
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have htW : 0 ≤ t + W := by positivity
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hrs : r ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hsR : s < R := Real.sqrt_lt_sqrt htW (by linarith [ht.2])
    have hrR : R / 2 ≤ r := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [ht.1]
    have hsub : Finset.Ioc ⌊r⌋₊ ⌊s⌋₊ ⊆ N := by
      intro m hm
      obtain ⟨hmr, hms⟩ := Finset.mem_Ioc.mp hm
      have hlo : r < (m : ℝ) := (Nat.floor_lt hr0).mp hmr
      have hhi : (m : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp hms
      have hRlt : (m : ℝ) < R := hhi.trans_lt hsR
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hrR.trans hlo.le, hRlt⟩, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hRlt.le))
      · have hl := pow_lt_pow_left₀ hlo hr0 (by norm_num : (2 : ℕ) ≠ 0)
        have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hhi 2
        dsimp only [r] at hl
        dsimp only [s] at hh
        rw [Real.sq_sqrt ht0] at hl
        exact ⟨hl, by rwa [Real.sq_sqrt htW] at hh⟩
    have hsqgap : (s - r) * (s + r) = W := by
      nlinarith [Real.sq_sqrt ht0, Real.sq_sqrt htW]
    have hgap : W / (2 * R) ≤ s - r := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
      calc
        W = (s - r) * (s + r) := hsqgap.symm
        _ ≤ (s - r) * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hrs)
    have hcard : W / (4 * R) ≤ (N.card : ℝ) := by
      have hsFloor := Nat.lt_floor_add_one s
      have hrFloor := Nat.floor_le hr0
      have hOne : 1 ≤ W / (4 * R) := (one_le_div (by positivity)).mpr hW4
      have hcardNat := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at hcardNat
      have hcardReal : (⌊s⌋₊ : ℝ) - (⌊r⌋₊ : ℝ) ≤ (N.card : ℝ) := by
        rw [← Nat.cast_sub (Nat.floor_mono hrs)]
        exact_mod_cast hcardNat
      have he : W / (2 * R) = 2 * (W / (4 * R)) := by ring
      rw [he] at hgap
      linarith
    have hsum : (N.card : ℝ) * a ≤ ∑ m ∈ N, v m := by
      calc
        _ = ∑ _m ∈ N, a := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun m hm => hweight m (Finset.mem_filter.mp hm).1
    have hsum0 : 0 ≤ ∑ m ∈ N, v m :=
      (mul_nonneg (Nat.cast_nonneg _) ha.le).trans hsum
    have hcast : (∑ m ∈ N, c m) = -((∑ m ∈ N, v m : ℝ) : ℂ) := by
      dsimp only [c]
      rw [Finset.sum_neg_distrib, Complex.ofReal_sum]
    change (W / (4 * R) * a) ^ 2 ≤ ‖∑ m ∈ N, c m‖ ^ 2
    rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum0]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right hcard ha.le).trans hsum
  change _ ≤ ∫ t in Y / 4..Y, f t
  calc
    _ = ∫ _t in Y / 2..3 * Y / 4, (W / (4 * R) * a) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      nlinarith [congrArg (fun b : ℝ => b * W ^ 2 * a ^ 2) hR2]
    _ ≤ ∫ t in Y / 2..3 * Y / 4, f t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hfInt _ _) hlocal
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hfInt _ _)

open LeanLab.KumchevLiu2007.BlockSplit628 in
set_option maxHeartbeats 600000 in
/-- The reciprocal-logarithm contribution alone has too much energy for
the error bound. The principal correction needs cancellation with the primes. -/
theorem a22_prime_principal_model_fails :
    ¬ (type_of% leaf_a22_prime_corr_principal_model) := by
  classical
  intro h
  obtain ⟨C, X0, hC, hbound⟩ := h 1 one_pos (1 / 6) (by norm_num) (by norm_num)
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop (C + 65)
  have eY : Filter.Tendsto (fun X : ℝ => windowY X (1 / 6)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12 + (1 / 6 : ℝ) / 2)
  have eR := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp eY).eventually_ge_atTop 4
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (eL.and (eR.and (blockSquareWidth_eventually 1 (1 / 6) one_pos (by norm_num))))
  let X := max X0 T
  let Y := windowY X (1 / 6)
  let P := Real.log X ^ (1 : ℝ)
  let R := Real.sqrt Y
  let H := Y * P ^ (-4 : ℤ)
  let W := ((1 : ℕ) : ℝ) * (H / P)
  let c (m : ℕ) : ℂ := -((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  obtain ⟨hLC, hRlarge, hX3, _, hw⟩ := hT X (le_max_right _ _)
  change 4 ≤ Y ^ (1 / 8 : ℝ) at hRlarge
  have hPC : C + 65 ≤ P := by simpa [P, Real.rpow_one] using hLC
  have hP65 : 65 ≤ P := (le_add_of_nonneg_left hC.le).trans hPC
  have hP2 : 2 ≤ P := (by norm_num : (2 : ℝ) ≤ 65).trans hP65
  have hP0 : 0 < P := (by norm_num : (0 : ℝ) < 2).trans_le hP2
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + (1 / 6 : ℝ) / 2) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (7 / 12 + (1 / 6) / 2 : ℝ) ≤ 1)
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hRge : 4 ≤ R := by
    dsimp only [R]
    rw [Real.sqrt_eq_rpow]
    exact hRlarge.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hHlo : X ^ (7 / 18 + (1 / 6) : ℝ) * P ^ (-4 : ℤ) ≤ H :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      (zpow_nonneg hP0.le _)
  have hqP : ((1 : ℕ) : ℝ) ≤ P := (by norm_num : ((1 : ℕ) : ℝ) ≤ 2).trans hP2
  obtain ⟨hWlo, hWhi⟩ := hw H hHlo le_rfl 1 le_rfl hqP
  have hW4 : 4 * R ≤ W := by
    calc
      4 * R ≤ Y ^ (1 / 8 : ℝ) * R := mul_le_mul_of_nonneg_right hRlarge hR0.le
      _ = Y ^ (5 / 8 : ℝ) := by
        dsimp only [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        norm_num
      _ ≤ W := hWlo
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW4
  have hWY : W ≤ Y / 8 := by
    have hP4 : 8 ≤ P ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 4
      norm_num at this
      linarith
    refine hWhi.trans ?_
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hY0.le (by norm_num) hP4
  have hweight (m : ℕ) (hm : m ∈ squareWindow Y) : 1 / P ≤ 1 / Real.log (m : ℝ) := by
    have hsWin := (Finset.mem_filter.mp hm).2
    have hm2 : (1 : ℝ) < m := by linarith [hsWin.1]
    have hRY : R ≤ Y := by
      rw [show R = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow Y]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hlog := Real.log_le_log (by linarith : 0 < (m : ℝ)) (hsWin.2.le.trans (hRY.trans hYX))
    apply one_div_le_one_div_of_le (Real.log_pos hm2)
    simpa [P, Real.rpow_one] using hlog
  have hlower : W ^ 2 / (64 * P ^ 2) ≤ additiveSquareEnergy Y W c := by
    have h := a22_real_model_energy_lower_bound hY0 hW4 hWY
      (by positivity : 0 < 1 / P) (fun m => 1 / Real.log (m : ℝ)) hweight
    convert h using 1
    field_simp
  have hd : 0 < W / Y := div_pos hW0 hY0
  have hwid : W / Y * Y = W := div_mul_cancel₀ _ hY0.ne'
  have hupper := hbound X H (le_max_left _ _) hHlo le_rfl 1 le_rfl hqP
    (W / Y) hd le_rfl W hwid.le (by rw [hwid]; linarith)
  change additiveSquareEnergy Y W c ≤ C * W ^ 2 * P ^ (-4 : ℤ) at hupper
  have hcontr := hlower.trans hupper
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hcontr
  have hmul := (div_le_div_iff₀ (by positivity : 0 < 64 * P ^ 2)
    (by positivity : 0 < P ^ 4)).mp hcontr
  have hpoly : (W ^ 2 * P ^ 2) * P ^ 2 ≤ (W ^ 2 * P ^ 2) * (64 * C) := by
    convert hmul using 1 <;> ring
  have hPupper := le_of_mul_le_mul_left hpoly (by positivity : 0 < W ^ 2 * P ^ 2)
  have hCLe : C ≤ P := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 65)).trans hPC
  have hPlower : 65 * C ≤ P ^ 2 := by
    simpa only [pow_two] using mul_le_mul hP65 hCLe hC.le hP0.le
  linarith only [hPupper, hPlower, hC]

/-- Assembly of the principal prime correction from the diagonal and off-diagonal
fixed-increment estimates and the reciprocal-logarithm subtraction estimate through the
relative-window transfer. -/
theorem leaf_a22_prime_corr_principal_split :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖primeSqDefect (1 : DirichletCharacter ℂ q) (windowY X ε)
              (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨Cd, Xd, hCd, hd⟩ :=
    leaf_a22_prime_corr_principal_diagonal B hB ε hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ :=
    leaf_a22_prime_corr_principal_offdiagonal B hB ε hε hε'
  obtain ⟨Cm, Xm, hCm, hm⟩ :=
    leaf_a22_prime_corr_principal_model B hB ε hε hε'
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
    if m.Prime then (1 : DirichletCharacter ℂ q) m else 0
  let b : ℕ → ℂ := fun m => -(((1 / Real.log (m : ℝ) : ℝ) : ℂ))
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
      ‖primeSqDefect (1 : DirichletCharacter ℂ q) (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ (fun m => a m + b m) := by
    unfold LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    have hsum : primeSqDefect (1 : DirichletCharacter ℂ q) Y P δ t =
        ∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), (a m + b m) := by
      unfold primeSqDefect
      apply Finset.sum_congr rfl
      intro m hm
      dsimp only [a, b]
      simp only [if_true, sub_eq_add_neg]
    change ‖primeSqDefect (1 : DirichletCharacter ℂ q) Y P δ t‖ ^ 2 =
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), (a m + b m)‖ ^ 2
    rw [hsum]
  calc (∫ t in windowY X ε / 4..windowY X ε,
        ‖primeSqDefect (1 : DirichletCharacter ℂ q) (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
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

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_principal_diagonal
#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.a22_prime_principal_model_fails

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.a22_real_model_energy_lower_bound

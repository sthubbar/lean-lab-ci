import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_prime_corr_nonprincipal
import LeanLab.AlmostPrimeSums.S146PiBounds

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

/-- Copy of the overlap identity for a pair of moving-square indicators. -/
private theorem pair_kl (m n : ℕ) (u a b : ℝ) (hab : a ≤ b) :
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

/-- Copy of the diagonal/offdiagonal expansion of the fixed-increment energy. -/
private theorem sq_energy_kl (S : Finset ℕ) (c : ℕ → ℂ) (u a b : ℝ) :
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
        rw [pair_kl m n u l r hlr, mul_comm]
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
private theorem indicator_integral_le_kl (m : ℕ) (u a b : ℝ)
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

/-- The trivial character modulo one is identically one. -/
private lemma one_char_one_eq_one (m : ℕ) :
    (1 : DirichletCharacter ℂ 1) m = 1 := by
  rw [MulChar.one_apply (Subsingleton.elim (m : ZMod 1) 1 ▸ isUnit_one)]

/-- At modulus one the prime coefficient is the real prime indicator. -/
private lemma coeff_one_real (m : ℕ) :
    (if m.Prime then (1 : DirichletCharacter ℂ 1) m else 0) =
      (if m.Prime then (1 : ℂ) else 0) := by
  by_cases h : m.Prime <;> simp [h, one_char_one_eq_one]

set_option maxHeartbeats 800000 in
/-- Eventual lower bound for the number of primes in the top slice
`(3x/4, 7x/8]`. -/
private theorem primes_top_slice_lower :
    ∃ X1 : ℝ, 1 ≤ X1 ∧ ∀ x : ℝ, X1 ≤ x →
      x / (16 * Real.log x) ≤
        (((Nat.primesLE ⌊7 * x / 8⌋₊) \ (Nat.primesLE ⌊3 * x / 4⌋₊)).card : ℝ) := by
  obtain ⟨N0u, hu⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat
  obtain ⟨N0l, hl⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_lower_nat
  let N0 : ℕ := max N0u N0l
  refine ⟨max (max (2 * ((N0 : ℝ) + 100)) 1000) (Real.exp 100), ?_, ?_⟩
  · have h1 : (1000 : ℝ) ≤ max (max (2 * ((N0 : ℝ) + 100)) 1000) (Real.exp 100) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  intro x hx
  have hx1000 : (1000 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxN0 : (N0 : ℝ) + 100 ≤ x := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    linarith
  have hxN : 2 * ((N0 : ℝ) + 100) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxexp : Real.exp 100 ≤ x := le_trans (le_max_right _ _) hx
  have hlog100 : 100 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 100) hxexp
    simpa using h
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  set A : ℕ := ⌊7 * x / 8⌋₊
  set B : ℕ := ⌊3 * x / 4⌋₊
  have hBA : B ≤ A := Nat.floor_mono (by linarith)
  have hN0 : (N0 : ℝ) ≤ x := by linarith
  have hA_ge : (N0 : ℝ) ≤ (A : ℝ) := by
    have h1 : 7 * x / 8 < (A : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN0nn : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    nlinarith
  have hB_ge : (N0 : ℝ) ≤ (B : ℝ) := by
    have h1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN0nn : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    nlinarith
  have hAle : (A : ℝ) ≤ x := by
    have h1 : (A : ℝ) ≤ 7 * x / 8 := Nat.floor_le (by positivity)
    linarith
  have hBle : (B : ℝ) ≤ 3 * x / 4 := Nat.floor_le (by positivity)
  have hA1 : (1 : ℝ) < (A : ℝ) := by
    have h1 : 7 * x / 8 < (A : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hApos : 0 < (A : ℝ) := by linarith
  have hlogA0 : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hlogAle : Real.log (A : ℝ) ≤ Real.log x := Real.log_le_log hApos hAle
  have hAcount : (N0l : ℝ) ≤ (A : ℝ) := by
    have : (N0l : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right N0u N0l
    linarith
  have hBcount : (N0u : ℝ) ≤ (B : ℝ) := by
    have : (N0u : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_left N0u N0l
    linarith
  have hpiA : ((A : ℝ) / Real.log (A : ℝ)) ≤ (Nat.primeCounting A : ℝ) :=
    hl A (by exact_mod_cast hAcount)
  have hpiB : (Nat.primeCounting B : ℝ) ≤
      (B : ℝ) / Real.log (B : ℝ) + 2 * (B : ℝ) / Real.log (B : ℝ) ^ 2 :=
    hu B (by exact_mod_cast hBcount)
  -- lower bound on log B
  have hBge : ((3 : ℝ) / 4 - 1 / 1000) * x ≤ (B : ℝ) := by
    have h1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hlog749 : (-1 : ℝ) ≤ Real.log (749 / 1000) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    calc Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ = 1 / Real.exp 1 := by rw [one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
      _ ≤ 749 / 1000 := by norm_num
  have hBpos : 0 < (B : ℝ) := by
    have h1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    have h1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hlogB_ge : (99 / 100 : ℝ) * Real.log x ≤ Real.log (B : ℝ) := by
    have hmul : (749 / 1000 : ℝ) * x ≤ (B : ℝ) := by
      have h1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith
    have hstep : Real.log ((749 / 1000 : ℝ) * x) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by positivity) hmul
    have hposx : 0 < x := hx0
    have hlogmul : Real.log ((749 / 1000 : ℝ) * x) =
        Real.log (749 / 1000) + Real.log x := Real.log_mul (by norm_num) hx0.ne'
    have hlogx100 : 100 ≤ Real.log x := hlog100
    linarith
  have hlogB0 : 0 < Real.log (B : ℝ) := by
    have : (0 : ℝ) < (99 / 100 : ℝ) * Real.log x := by positivity
    linarith
  -- numerical bounds
  have hBquot1 : (B : ℝ) / Real.log (B : ℝ) ≤ (25 / 33 : ℝ) * x / Real.log x := by
    rw [div_le_div_iff₀ hlogB0 hlogx0]
    have h1 : (B : ℝ) * Real.log x ≤ (3 * x / 4) * Real.log x :=
      mul_le_mul_of_nonneg_right hBle hlogx0.le
    have h2 : (25 / 33 : ℝ) * x * Real.log (B : ℝ) ≥
        (25 / 33 : ℝ) * x * ((99 / 100 : ℝ) * Real.log x) := by
      apply mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
    calc (B : ℝ) * Real.log x ≤ (3 * x / 4) * Real.log x := h1
      _ = (25 / 33 : ℝ) * x * ((99 / 100 : ℝ) * Real.log x) := by ring
      _ ≤ (25 / 33 : ℝ) * x * Real.log (B : ℝ) := h2
  have hBquot2 : 2 * (B : ℝ) / Real.log (B : ℝ) ^ 2 ≤ (1 / 50 : ℝ) * x / Real.log x := by
    have hlogB2 : 0 < Real.log (B : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hlogB2 hlogx0]
    have hBx : 2 * (B : ℝ) * Real.log x ≤ 2 * (3 * x / 4) * Real.log x := by
      have := mul_le_mul_of_nonneg_right hBle hlogx0.le
      nlinarith
    have hsq : ((99 / 100 : ℝ) * Real.log x) ^ 2 ≤ Real.log (B : ℝ) ^ 2 := by
      apply sq_le_sq' ?_ ?_
      · have : (0 : ℝ) ≤ (99 / 100 : ℝ) * Real.log x := by positivity
        linarith
      · exact hlogB_ge
    have hmul : (1 / 50 : ℝ) * x * Real.log (B : ℝ) ^ 2 ≥
        (1 / 50 : ℝ) * x * (((99 / 100 : ℝ) * Real.log x) ^ 2) := by
      apply mul_le_mul_of_nonneg_left hsq (by positivity)
    have hlogx100 : 100 ≤ Real.log x := hlog100
    have hxpos : 0 < x := hx0
    calc 2 * (B : ℝ) * Real.log x ≤ 2 * (3 * x / 4) * Real.log x := hBx
      _ = (3 / 2 : ℝ) * x * Real.log x := by ring
      _ ≤ (1 / 50 : ℝ) * x * (((99 / 100 : ℝ) * Real.log x) ^ 2) := by
        have : (0 : ℝ) ≤ x := le_of_lt hx0
        nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ Real.log x)]
      _ ≤ (1 / 50 : ℝ) * x * Real.log (B : ℝ) ^ 2 := hmul
  -- card difference
  have hsub : Nat.primesLE B ⊆ Nat.primesLE A := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨le_trans hp.1 hBA, hp.2⟩
  have hcard : ((Nat.primesLE A \ Nat.primesLE B).card : ℝ) =
      (Nat.primeCounting A : ℝ) - (Nat.primeCounting B : ℝ) := by
    rw [Finset.card_sdiff]
    have hinter : Nat.primesLE B ∩ Nat.primesLE A = Nat.primesLE B :=
      Finset.inter_eq_left.mpr hsub
    rw [hinter]
    rw [Nat.cast_sub (Finset.card_le_card hsub)]
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [hcard]
  -- combine
  have hπA_ge : (874 / 1000 : ℝ) * x / Real.log x ≤ (Nat.primeCounting A : ℝ) := by
    have hAle' : (874 / 1000 : ℝ) * x ≤ (A : ℝ) := by
      have h1 : 7 * x / 8 < (A : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith
    have h1 : (A : ℝ) / Real.log x ≤ (Nat.primeCounting A : ℝ) := by
      calc (A : ℝ) / Real.log x ≤ (A : ℝ) / Real.log (A : ℝ) := by
            apply div_le_div_of_nonneg_left hApos.le hlogA0 hlogAle
        _ ≤ _ := hpiA
    have h2 : (874 / 1000 : ℝ) * x / Real.log x ≤ (A : ℝ) / Real.log x :=
      div_le_div_of_nonneg_right hAle' hlogx0.le
    linarith
  have hπB_le : (Nat.primeCounting B : ℝ) ≤ (1283 / 1650 : ℝ) * x / Real.log x := by
    have hsum : (B : ℝ) / Real.log (B : ℝ) + 2 * (B : ℝ) / Real.log (B : ℝ) ^ 2 ≤
        ((25 / 33 : ℝ) + 1 / 50) * x / Real.log x := by
      have := add_le_add hBquot1 hBquot2
      have heq : ((25 / 33 : ℝ) * x / Real.log x + (1 / 50 : ℝ) * x / Real.log x) =
          ((25 / 33 : ℝ) + 1 / 50) * x / Real.log x := by ring
      linarith
    have hc : ((25 / 33 : ℝ) + 1 / 50) = 1283 / 1650 := by norm_num
    rw [hc] at hsum
    linarith
  have hdiff : (1591 / 16500 : ℝ) * x / Real.log x ≤
      (Nat.primeCounting A : ℝ) - (Nat.primeCounting B : ℝ) := by
    have hnum : (874 / 1000 : ℝ) - 1283 / 1650 = 1591 / 16500 := by norm_num
    have hcoef : (874 / 1000 : ℝ) * x - 1283 / 1650 * x = (1591 / 16500 : ℝ) * x := by
      rw [← sub_mul, hnum]
    have : (874 / 1000 : ℝ) * x / Real.log x - (1283 / 1650 : ℝ) * x / Real.log x =
        (1591 / 16500 : ℝ) * x / Real.log x := by
      rw [← sub_div, hcoef]
    linarith
  have h16 : (1 / 16 : ℝ) ≤ 1591 / 16500 := by norm_num
  calc x / (16 * Real.log x) = (1 / 16 : ℝ) * x / Real.log x := by ring
    _ ≤ (1591 / 16500 : ℝ) * x / Real.log x := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hx0.le) hlogx0.le
    _ ≤ _ := hdiff

/-- The overlap integral equals the increment once the moving interval sits inside
the integration window. -/
private theorem overlap_eq_u_kl {Y u : ℝ} {m : ℕ}
    (hY0 : 0 ≤ Y) (hu0 : 0 ≤ u)
    (hm1 : Y / 4 + u ≤ (m : ℝ) ^ 2) (hm2 : (m : ℝ) ^ 2 ≤ Y) :
    (∫ t in Y / 4..Y,
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) = u := by
  have hab : Y / 4 ≤ Y := by linarith
  have h := pair_kl m m u (Y / 4) Y hab
  have hfun : (fun t : ℝ =>
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
      (fun t : ℝ => if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    funext t
    split_ifs <;> norm_num
  rw [← hfun, h]
  rw [min_self, max_self]
  have hmin : min Y ((m : ℝ) ^ 2) = (m : ℝ) ^ 2 := min_eq_right hm2
  have hmax : max (Y / 4) ((m : ℝ) ^ 2 - u) = (m : ℝ) ^ 2 - u :=
    max_eq_right (by linarith [hm1])
  rw [hmin, hmax]
  have hsub : (m : ℝ) ^ 2 - ((m : ℝ) ^ 2 - u) = u := by ring
  rw [hsub, max_eq_right hu0]

/-- Each moving-square indicator is interval integrable. -/
private theorem indicator_intervalIntegrable_kl (m : ℕ) (u a b : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) volume a b := by
  have hmeas : Measurable (fun t : ℝ =>
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    apply Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const u))
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => by dsimp; split_ifs <;> simp))

/-- Cauchy-Schwarz for a real function on an interval. -/
private theorem sq_integral_le_integral_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, f t ^ 2 := by
  have hb : 0 < b - a := sub_pos.mpr hab
  set m := (∫ t in a..b, f t) / (b - a) with hm
  have hnonneg : 0 ≤ ∫ t in a..b, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg _)
  have hint_sq : IntervalIntegrable (fun t : ℝ => (f t - m) ^ 2) volume a b := by
    have heq : (fun t : ℝ => (f t - m) ^ 2) =
        fun t => f t ^ 2 - (2 * m) * f t + m ^ 2 := by
      funext t; ring
    rw [heq]
    exact (hf2.sub (hf.const_mul (2 * m))).add intervalIntegrable_const
  have hcalc : ∫ t in a..b, (f t - m) ^ 2 =
      (∫ t in a..b, f t ^ 2) - 2 * m * (∫ t in a..b, f t) + m ^ 2 * (b - a) := by
    have heq : (fun t : ℝ => (f t - m) ^ 2) =
        fun t => f t ^ 2 - (2 * m) * f t + m ^ 2 := by
      funext t; ring
    rw [heq]
    rw [intervalIntegral.integral_add (hf2.sub (hf.const_mul (2 * m))) intervalIntegrable_const]
    rw [intervalIntegral.integral_sub hf2 (hf.const_mul (2 * m))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  have hsquare : 2 * m * (∫ t in a..b, f t) = 2 * ((∫ t in a..b, f t) ^ 2 / (b - a)) := by
    rw [hm]
    field_simp
  have hsquare2 : m ^ 2 * (b - a) = (∫ t in a..b, f t) ^ 2 / (b - a) := by
    rw [hm]
    field_simp
  linarith

set_option maxHeartbeats 1200000 in
/-- Lower bound for the off-diagonal sum at modulus one from a prime slice. -/
private theorem offdiag_principal_one_lower_bound
    {Y u : ℝ} (hY1 : 1 ≤ Y) (hu0 : 0 ≤ u)
    (T : Finset ℕ)
    (hTS : ∀ m ∈ T, m ∈ squareWindow Y)
    (hTprime : ∀ m ∈ T, m.Prime)
    (hTint : ∀ m ∈ T, Y / 4 + u ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ Y) :
    ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4) - ((squareWindow Y).card : ℝ) * u ≤
      (∑ m ∈ squareWindow Y,
        ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
          ((if m.Prime then (1 : DirichletCharacter ℂ 1) m else 0) *
           (starRingEnd ℂ) (if n.Prime then (1 : DirichletCharacter ℂ 1) n else 0)).re *
          (∫ t in Y / 4..Y,
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) := by
  classical
  let S : Finset ℕ := squareWindow Y
  let c : ℕ → ℂ := fun m => if m.Prime then (1 : DirichletCharacter ℂ 1) m else 0
  let w (m : ℕ) (t : ℝ) : ℝ :=
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0
  let Nfun (t : ℝ) : ℝ := ∑ m ∈ S.filter Nat.Prime, w m t
  have hY0 : 0 ≤ Y := by linarith
  have hab : Y / 4 ≤ Y := by linarith
  have hab' : Y / 4 < Y := by linarith
  -- pointwise identification of the complex sum
  have hsum_eq : ∀ t : ℝ,
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m) =
        (Nfun t : ℂ) := by
    intro t
    have hR : (Nfun t : ℂ) =
        ∑ m ∈ S, if (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u ∧ m.Prime)
          then (1 : ℂ) else 0 := by
      dsimp [Nfun, w]
      rw [Finset.sum_filter]
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hp : m.Prime <;>
        by_cases hw : (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) <;>
        simp [hp, hw]
    rw [hR, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hp : m.Prime <;>
      by_cases hw : (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) <;>
      simp [c, hp, hw, coeff_one_real]
  have hnorm : ∀ t : ℝ,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 =
        (Nfun t) ^ 2 := by
    intro t
    rw [hsum_eq t, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- expansion identity
  have hexp := sq_energy_kl S c u (Y / 4) Y
  have hint_eq : (∫ t in Y / 4..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
      ∫ t in Y / 4..Y, (Nfun t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hnorm t
  -- diagonal bound
  have hdiag_le : (∑ m ∈ S, ‖c m‖ ^ 2 *
      (∫ t in Y / 4..Y, w m t)) ≤ (S.card : ℝ) * u := by
    calc (∑ m ∈ S, ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t))
        ≤ ∑ m ∈ S, u := by
          apply Finset.sum_le_sum
          intro m hm
          have hc2 : ‖c m‖ ^ 2 ≤ 1 := by
            dsimp [c]
            rw [coeff_one_real m]
            split_ifs <;> simp
          have hw0 : 0 ≤ ∫ t in Y / 4..Y, w m t := by
            apply intervalIntegral.integral_nonneg hab
            intro t ht
            dsimp [w]
            split_ifs <;> norm_num
          have hwu : (∫ t in Y / 4..Y, w m t) ≤ u := by
            dsimp [w]
            exact indicator_integral_le_kl m u (Y / 4) Y hu0 hab
          calc ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t)
              ≤ 1 * (∫ t in Y / 4..Y, w m t) :=
                mul_le_mul_of_nonneg_right hc2 hw0
            _ = (∫ t in Y / 4..Y, w m t) := one_mul _
            _ ≤ u := hwu
      _ = (S.card : ℝ) * u := by simp [Finset.sum_const, nsmul_eq_mul]
  -- integral lower bound from T
  have hIntW : ∀ m : ℕ, IntervalIntegrable (w m) volume (Y / 4) Y := by
    intro m
    dsimp [w]
    exact indicator_intervalIntegrable_kl m u (Y / 4) Y
  have hIntN : (T.card : ℝ) * u ≤ ∫ t in Y / 4..Y, Nfun t := by
    have hTsub : T ⊆ S.filter Nat.Prime := by
      intro m hm
      exact Finset.mem_filter.mpr ⟨hTS m hm, hTprime m hm⟩
    have hsumint : (∫ t in Y / 4..Y, Nfun t) =
        ∑ m ∈ S.filter Nat.Prime, ∫ t in Y / 4..Y, w m t := by
      dsimp [Nfun]
      rw [intervalIntegral.integral_finsetSum (fun m _ => hIntW m)]
    rw [hsumint]
    calc (T.card : ℝ) * u = ∑ m ∈ T, u := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ m ∈ T, ∫ t in Y / 4..Y, w m t := by
          apply Finset.sum_congr rfl
          intro m hm
          dsimp [w]
          exact (overlap_eq_u_kl hY0 hu0 (hTint m hm).1 (hTint m hm).2).symm
      _ ≤ ∑ m ∈ S.filter Nat.Prime, ∫ t in Y / 4..Y, w m t := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hTsub
          intro m hm hnot
          apply intervalIntegral.integral_nonneg hab
          intro t ht
          dsimp [w]
          split_ifs <;> norm_num
  have hIntNfun : IntervalIntegrable Nfun volume (Y / 4) Y := by
    have h := IntervalIntegrable.sum (S.filter Nat.Prime) (fun m _ => hIntW m)
    have hfun : (∑ m ∈ S.filter Nat.Prime, w m) = Nfun := by
      funext t
      simp [Nfun, Finset.sum_apply]
    rwa [hfun] at h
  have hIntNfun2 : IntervalIntegrable (fun t : ℝ => (Nfun t) ^ 2) volume (Y / 4) Y := by
    have h := Eq33RouteD.short_sum_sq_intervalIntegrable S c u (Y / 4) Y
    have hfun : (fun t : ℝ => ‖∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
        fun t : ℝ => (Nfun t) ^ 2 := by
      funext t
      rw [hnorm t]
    rwa [hfun] at h
  have hTnonneg : 0 ≤ (T.card : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu0
  have hCS := sq_integral_le_integral_sq hab' hIntNfun hIntNfun2
  have hCS' : ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4) ≤
      ∫ t in Y / 4..Y, (Nfun t) ^ 2 := by
    have hsq : ((T.card : ℝ) * u) ^ 2 ≤ (∫ t in Y / 4..Y, Nfun t) ^ 2 :=
      pow_le_pow_left₀ hTnonneg hIntN 2
    have hden : Y - Y / 4 = 3 * Y / 4 := by ring
    calc ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4)
        = ((T.card : ℝ) * u) ^ 2 / (Y - Y / 4) := by rw [hden]
      _ ≤ (∫ t in Y / 4..Y, Nfun t) ^ 2 / (Y - Y / 4) :=
          div_le_div_of_nonneg_right hsq (by linarith)
      _ ≤ ∫ t in Y / 4..Y, (Nfun t) ^ 2 := hCS
  -- finish
  have hoff_eq : (∑ m ∈ S,
        ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
          (∫ t in Y / 4..Y, w m t * w n t)) =
      (∫ t in Y / 4..Y, (Nfun t) ^ 2) -
        (∑ m ∈ S, ‖c m‖ ^ 2 * (∫ t in Y / 4..Y, w m t)) := by
    linarith [hexp, hint_eq]
  have hgoal := hoff_eq
  rw [hgoal]
  linarith [hCS', hdiag_le]

set_option maxHeartbeats 6000000 in
/-- The off-diagonal leaf at the principal character is false as stated: at `B = 1`,
`ε = 1/6`, modulus one already violates the `P^{-4}` bound. -/
theorem a22_offdiagonal_fails :
    ¬ (type_of% leaf_a22_prime_corr_principal_offdiagonal) := by
  intro h
  obtain ⟨C, X0, hC, hbound⟩ := h 1 one_pos (1 / 6 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨X1, hX1one, hX1⟩ := primes_top_slice_lower
  have htend : Filter.Tendsto (fun X : ℝ => X ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hEv : ∀ᶠ X : ℝ in Filter.atTop,
      max X0 1 ≤ X ∧ 100 ≤ Real.log X ∧ 4 * C + 1 < Real.log X ∧
      X1 ≤ X ^ (1 / 3 : ℝ) ∧
      (3 ≤ X ∧ ((Real.log X ^ (1 : ℝ)) ^ 4 ≤ windowY X (1 / 6) ^ (1 / 20 : ℝ)) ∧
        ∀ H : ℝ, X ^ (7 / 18 + (1 / 6 : ℝ)) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) ≤ H →
          H ≤ windowY X (1 / 6) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1 : ℝ) →
            windowY X (1 / 6) ^ (5 / 8 : ℝ) ≤ (q : ℝ) * (H / Real.log X ^ (1 : ℝ)) ∧
              (q : ℝ) * (H / Real.log X ^ (1 : ℝ)) ≤
                windowY X (1 / 6) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max X0 1),
      tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (max 100 (4 * C + 1))),
      htend.eventually_ge_atTop X1,
      LeanLab.KumchevLiu2007.BlockSplit628.blockSquareWidth_eventually 1 (1 / 6) one_pos
        (by norm_num : (0 : ℝ) < 1 / 6)] with X hX hL hx1 hW
    refine ⟨hX, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hL),
      lt_of_le_of_lt (le_max_right _ _) hL, hx1, hW⟩
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hEv
  let X : ℝ := max T0 1
  have hXall := hT0 X (le_max_left _ _)
  obtain ⟨hXle, hlog100, hlogC, hxX1, hW⟩ := hXall
  have hXge1 : 1 ≤ X := le_max_right _ _
  have hXpos : 0 < X := by linarith
  have hX0le : X0 ≤ X := le_trans (le_max_left _ _) hXle
  have hX3 : 3 ≤ X := hW.1
  have hP4w : (Real.log X ^ (1 : ℝ)) ^ 4 ≤ windowY X (1 / 6) ^ (1 / 20 : ℝ) := hW.2.1
  have hwidth := hW.2.2
  set P : ℝ := Real.log X with hPdef
  have hP100 : 100 ≤ P := by simpa [P] using hlog100
  have hPC : 4 * C + 1 < P := by simpa [P] using hlogC
  have hP0 : 0 < P := by linarith
  set Y : ℝ := windowY X (1 / 6) with hYdef
  have hYeq : Y = X ^ (2 / 3 : ℝ) := by
    rw [hYdef]; unfold windowY; norm_num
  have hY1 : 1 ≤ Y := by
    rw [hYeq]; exact Real.one_le_rpow hXge1 (by norm_num)
  have hY0 : 0 < Y := by linarith
  set x : ℝ := X ^ (1 / 3 : ℝ) with hxdef
  have hxpos : 0 < x := Real.rpow_pos_of_pos hXpos _
  have hx_sq : x ^ 2 = Y := by
    rw [hxdef, hYeq]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hsqrt_x : Real.sqrt Y = x := by
    rw [← hx_sq]; exact Real.sqrt_sq hxpos.le
  have hlogx : Real.log x = P / 3 := by
    rw [hxdef, Real.log_rpow hXpos, hPdef]; ring
  have hx_ge7 : 7 ≤ x := by
    have hlog3 : (3 : ℝ) ≤ Real.log x := by rw [hlogx]; linarith
    have hexp3 : (7 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h3]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      have h8 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h8 ⊢
      linarith
    calc (7 : ℝ) ≤ Real.exp 3 := hexp3
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlog3
      _ = x := Real.exp_log hxpos
  have hP4w' : P ^ 4 ≤ Y ^ (1 / 20 : ℝ) := by
    simpa [P, Y, Real.rpow_one] using hP4w
  have hPinv4 : P ^ (-4 : ℤ) = 1 / P ^ 4 := by
    rw [show (-4 : ℤ) = -(4 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have hPinv5 : P ^ (-5 : ℤ) = 1 / P ^ 5 := by
    rw [show (-5 : ℤ) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  -- chosen parameters
  set H : ℝ := Y * P ^ (-4 : ℤ) with hHdef
  set δ : ℝ := P ^ (-5 : ℤ) with hδdef
  set u : ℝ := 3 * (δ * Y) with hudef
  have hHlo : X ^ (7 / 18 + (1 / 6 : ℝ)) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) ≤ H := by
    have hz : (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) = P ^ (-4 : ℤ) := by
      rw [Real.rpow_one, hPdef]
    rw [hz, hHdef]
    apply mul_le_mul_of_nonneg_right _ (zpow_nonneg hP0.le _)
    rw [hYeq]
    apply Real.rpow_le_rpow_of_exponent_le hXge1
    norm_num
  have hHhi : H ≤ windowY X (1 / 6) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) := by
    have hz : (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) = P ^ (-4 : ℤ) := by
      rw [Real.rpow_one, hPdef]
    rw [hHdef, hYdef, hz]
  have hqP_leaf : ((1 : ℕ) : ℝ) ≤ Real.log X ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← hPdef]
    norm_num
    linarith
  have hW := hwidth H hHlo hHhi 1 le_rfl hqP_leaf
  set W : ℝ := H / P with hWdef
  have hWlower : Y ^ (5 / 8 : ℝ) ≤ W := by
    rw [hWdef]
    simpa using hW.1
  have hWupper : W ≤ Y * P ^ (-4 : ℤ) := by
    rw [hWdef]
    simpa using hW.2
  have hδval : δ = 1 / P ^ 5 := by
    rw [hδdef, show (-5 : ℤ) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast, one_div]
  have hδpos : 0 < δ := by rw [hδval]; positivity
  have hHval : H = Y / P ^ 4 := by
    rw [hHdef, hPinv4, div_eq_mul_inv]
    ring
  have hδY : δ * Y = W := by
    rw [hδval, hWdef, hHval]
    field_simp [hP0.ne']
  have hWpos : 0 < W := by
    rw [← hδY]; positivity
  have hu_eq : u = 3 * W := by rw [hudef, hδY]
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  have hδle_leaf : δ ≤ ((1 : ℕ) : ℝ) * (H / Real.log X ^ (1 : ℝ)) / windowY X (1 / 6) := by
    rw [Real.rpow_one, ← hPdef, ← hYdef, Nat.cast_one, one_mul]
    have hEq : (H / P) / Y = δ := by
      rw [show H / P = W from hWdef.symm, ← hδY]
      field_simp [hY0.ne']
    rw [hEq]
  have hu1 : δ * windowY X (1 / 6) ≤ u := by
    rw [← hYdef, hu_eq, ← hδY]
    nlinarith [mul_pos hδpos hY0]
  have hu2 : u ≤ 3 * (δ * windowY X (1 / 6)) := by
    rw [← hYdef, hu_eq, ← hδY]
  have hup := hbound X H hX0le hHlo hHhi 1 le_rfl hqP_leaf δ hδpos hδle_leaf u hu1 hu2
  have hup' := hup
  rw [← hYdef, Real.rpow_one, ← hPdef, Nat.cast_one, one_mul, ← hWdef] at hup'
  -- prime slice and lower bound
  let A : ℕ := ⌊7 * x / 8⌋₊
  let B : ℕ := ⌊3 * x / 4⌋₊
  let T : Finset ℕ := Nat.primesLE A \ Nat.primesLE B
  have hTcard : 3 * x / (16 * P) ≤ (T.card : ℝ) := by
    have h1 := hX1 x hxX1
    rw [hlogx] at h1
    have heq : x / (16 * (P / 3)) = 3 * x / (16 * P) := by
      field_simp [hP0.ne']
    change 3 * x / (16 * P) ≤ ((Nat.primesLE A \ Nat.primesLE B).card : ℝ)
    rwa [heq] at h1
  have hTS : ∀ m ∈ T, m ∈ squareWindow Y := by
    intro m hm
    rw [Finset.mem_sdiff, Nat.mem_primesLE] at hm
    obtain ⟨⟨hmA, hmp⟩, hmB'⟩ := hm
    have hBlt : B < m := by
      by_contra hle
      exact hmB' (Nat.mem_primesLE.mpr ⟨le_of_not_gt hle, hmp⟩)
    have hB1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hBlt' : (B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hBlt
    have hm_gt : 3 * x / 4 < (m : ℝ) := by linarith
    have hm_le_A : (m : ℝ) ≤ (A : ℝ) := by exact_mod_cast hmA
    have hA_le : (A : ℝ) ≤ 7 * x / 8 := Nat.floor_le (by positivity)
    have hm_lt_x : (m : ℝ) < x := by linarith
    rw [squareWindow, hsqrt_x]
    refine Finset.mem_filter.mpr ⟨?_, ?_, hm_lt_x⟩
    · apply Finset.mem_range.mpr
      have hle : m ≤ ⌊x⌋₊ := Nat.le_floor hm_lt_x.le
      omega
    · linarith
  have hTprime : ∀ m ∈ T, m.Prime := by
    intro m hm
    rw [Finset.mem_sdiff, Nat.mem_primesLE] at hm
    exact hm.1.2
  have hTint : ∀ m ∈ T, Y / 4 + u ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ Y := by
    intro m hm
    rw [Finset.mem_sdiff, Nat.mem_primesLE] at hm
    obtain ⟨⟨hmA, hmp⟩, hmB'⟩ := hm
    have hBlt : B < m := by
      by_contra hle
      exact hmB' (Nat.mem_primesLE.mpr ⟨le_of_not_gt hle, hmp⟩)
    have hB1 : 3 * x / 4 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hBlt' : (B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hBlt
    have hm_gt : 3 * x / 4 < (m : ℝ) := by linarith
    have hm_le_A : (m : ℝ) ≤ (A : ℝ) := by exact_mod_cast hmA
    have hA_le : (A : ℝ) ≤ 7 * x / 8 := Nat.floor_le (by positivity)
    have hm_lt_x : (m : ℝ) < x := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    constructor
    · have hsq : (3 * x / 4) ^ 2 < (m : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hm_gt (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
      have hm2_gt : (9 : ℝ) / 16 * Y < (m : ℝ) ^ 2 := by
        nlinarith [hsq, hx_sq]
      have hu_le : u ≤ Y / 16 := by
        rw [hu_eq, hWdef, hHval]
        have hform : 3 * (Y / P ^ 4 / P) = 3 * Y / P ^ 5 := by
          field_simp [hP0.ne']
        rw [hform]
        have hP5 : (48 : ℝ) ≤ P ^ 5 := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hP100 5
          norm_num at h ⊢
          linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hP5, hY0]
      nlinarith [hm2_gt, hu_le, hY0]
    · have h2 : (m : ℝ) ^ 2 < x ^ 2 :=
        pow_lt_pow_left₀ hm_lt_x hm_nn (by norm_num : (2 : ℕ) ≠ 0)
      nlinarith [hx_sq, h2]
  have hlow := offdiag_principal_one_lower_bound hY1 hu0 T hTS hTprime hTint
  -- upper bound on |squareWindow|
  have hcardS : ((squareWindow Y).card : ℝ) ≤ 2 * x := by
    have h := LeanLab.KumchevLiu2007.BlockSplit628.squareWindow_card_le Y
    rw [hsqrt_x] at h
    linarith
  -- x bound
  have hx_le : x ≤ W / P ^ 4 := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < P ^ 4)).mpr ?_
    have hxpow : x = Y ^ (1 / 2 : ℝ) := by
      rw [← hsqrt_x]; exact Real.sqrt_eq_rpow Y
    rw [hxpow]
    calc Y ^ (1 / 2 : ℝ) * P ^ 4 ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hP4w' (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (1 / 2 + 1 / 20 : ℝ) := (Real.rpow_add hY0 _ _).symm
      _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ ≤ W := hWlower
  -- lower bound on the off-diagonal sum
  have hTlower : 3 * x / (16 * P) ≤ (T.card : ℝ) := hTcard
  have hprod_ge : (9 * x * W) / (16 * P) ≤ (T.card : ℝ) * u := by
    have h1 : (3 * x / (16 * P)) * u ≤ (T.card : ℝ) * u :=
      mul_le_mul_of_nonneg_right hTlower hu0
    have h2 : (3 * x / (16 * P)) * u = (9 * x * W) / (16 * P) := by
      rw [hu_eq]; field_simp [hP0.ne']; ring
    linarith
  have hprod_nn : 0 ≤ (9 * x * W) / (16 * P) := by positivity
  have hsq_ge : ((9 * x * W) / (16 * P)) ^ 2 ≤ ((T.card : ℝ) * u) ^ 2 :=
    pow_le_pow_left₀ hprod_nn hprod_ge 2
  have hCS_ge : (27 / 64 : ℝ) * (W ^ 2 / P ^ 2) ≤
      ((T.card : ℝ) * u) ^ 2 / (3 * Y / 4) := by
    have hpos : (0 : ℝ) < 3 * Y / 4 := by positivity
    have hcalc : ((9 * x * W) / (16 * P)) ^ 2 / (3 * Y / 4) =
        (27 / 64 : ℝ) * (W ^ 2 / P ^ 2) := by
      field_simp [hP0.ne', hY0.ne']
      rw [hx_sq]
      ring
    rw [← hcalc]
    exact div_le_div_of_nonneg_right hsq_ge hpos.le
  have hdiag_le : ((squareWindow Y).card : ℝ) * u ≤ 6 * (W ^ 2 / P ^ 4) := by
    have hxW : x * u ≤ 3 * (W ^ 2 / P ^ 4) := by
      rw [hu_eq]
      calc x * (3 * W) ≤ (W / P ^ 4) * (3 * W) :=
            mul_le_mul_of_nonneg_right hx_le (by positivity)
        _ = 3 * (W ^ 2 / P ^ 4) := by field_simp [hP0.ne']
    calc ((squareWindow Y).card : ℝ) * u ≤ (2 * x) * u :=
          mul_le_mul_of_nonneg_right hcardS hu0
      _ = 2 * (x * u) := by ring
      _ ≤ 2 * (3 * (W ^ 2 / P ^ 4)) := by nlinarith [hxW]
      _ = 6 * (W ^ 2 / P ^ 4) := by ring
  have hfinal_lower : W ^ 2 / (4 * P ^ 2) ≤
      (∑ m ∈ squareWindow Y,
        ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
          ((if m.Prime then (1 : DirichletCharacter ℂ 1) m else 0) *
           (starRingEnd ℂ) (if n.Prime then (1 : DirichletCharacter ℂ 1) n else 0)).re *
          (∫ t in Y / 4..Y,
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) := by
    have hP2ge : (10000 : ℝ) ≤ P ^ 2 := by nlinarith
    have hrem : 6 * (W ^ 2 / P ^ 4) ≤ (1 / 64 : ℝ) * (W ^ 2 / P ^ 2) := by
      have h1 : (6 : ℝ) / P ^ 4 ≤ (1 / 64 : ℝ) / P ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hP4eq : P ^ 4 = (P ^ 2) ^ 2 := by ring
        nlinarith [hP2ge]
      calc 6 * (W ^ 2 / P ^ 4) = W ^ 2 * (6 / P ^ 4) := by ring
        _ ≤ W ^ 2 * ((1 / 64 : ℝ) / P ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg W)
        _ = (1 / 64 : ℝ) * (W ^ 2 / P ^ 2) := by ring
    have hratio : 0 ≤ W ^ 2 / P ^ 2 := by positivity
    have hcomb : (27 / 64 : ℝ) * (W ^ 2 / P ^ 2) - 6 * (W ^ 2 / P ^ 4) ≥
        W ^ 2 / (4 * P ^ 2) := by
      have heq : W ^ 2 / (4 * P ^ 2) = (1 / 4 : ℝ) * (W ^ 2 / P ^ 2) := by ring
      rw [heq]
      nlinarith [hrem, hratio]
    linarith [hCS_ge, hdiag_le, hlow]
  -- compare lower and upper
  have hstrict : C * W ^ 2 * P ^ (-4 : ℤ) < W ^ 2 / (4 * P ^ 2) := by
    rw [hPinv4]
    have hW2 : 0 < W ^ 2 := by positivity
    have hP2 : 4 * C < P ^ 2 := by
      have hPge1 : (1 : ℝ) ≤ P := by linarith
      nlinarith [hPC, hP0]
    have hW2P2 : 0 < W ^ 2 * P ^ 2 := by positivity
    have hC' : C < P ^ 2 / 4 := by linarith [hP2]
    rw [show C * W ^ 2 * (1 / P ^ 4) = (C * W ^ 2) / P ^ 4 by ring,
      show W ^ 2 / (4 * P ^ 2) = (W ^ 2 / 4) / P ^ 2 by ring]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < P ^ 4) (by positivity : (0 : ℝ) < P ^ 2)]
    calc (C * W ^ 2) * P ^ 2 = (W ^ 2 * P ^ 2) * C := by ring
      _ < (W ^ 2 * P ^ 2) * (P ^ 2 / 4) := mul_lt_mul_of_pos_left hC' hW2P2
      _ = W ^ 2 / 4 * P ^ 4 := by ring
  have hcontra : C * W ^ 2 * P ^ (-4 : ℤ) < C * W ^ 2 * P ^ (-4 : ℤ) :=
    lt_of_lt_of_le hstrict (le_trans hfinal_lower hup')
  exact lt_irrefl _ hcontra


end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_principal_diagonal
#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.a22_prime_principal_model_fails

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.a22_real_model_energy_lower_bound

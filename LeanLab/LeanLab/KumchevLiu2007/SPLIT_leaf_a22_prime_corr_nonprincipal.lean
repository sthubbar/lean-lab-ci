import LeanLab.KumchevLiu2007.SPLIT_leaf_a22_prime_corr
import LeanLab.KumchevLiu2007.SPLIT_prime_primitive_energy_closed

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
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then 1 else 0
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

/-- The diagonal part of the fixed-window prime character energy uses only the
norm bound on a character. This applies also to the principal character. -/
theorem a22_prime_diagonal_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ‖(if m.Prime then χ m else 0)‖ ^ 2 *
              (∫ t in windowY X ε / 4..windowY X ε,
                if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.BlockSplit628.blockSquareWidth_eventually B ε hB hε)
  refine ⟨6, X0, by norm_num, ?_⟩
  intro X H hX hHl hHu q hq hqP χ δ hδ hδu u hu1 hu2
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
      ‖(if m.Prime then χ m else 0)‖ ^ 2 *
        (∫ t in Y / 4..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
    have hcoef : ‖(if m.Prime then χ m else 0)‖ ≤ 1 := by
      split_ifs
      · exact DirichletCharacter.norm_le_one χ (m : ZMod q)
      · simp
    have hcoefSq : ‖(if m.Prime then χ m else 0)‖ ^ 2 ≤ 1 := by
      have hnorm := norm_nonneg (if m.Prime then χ m else 0)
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

/-- LEAF: Bound the diagonal contribution to the fixed-increment additive square energy
of the prime character sum for a nonprincipal character, uniformly over increments between
delta times the window and three times that quantity. -/
theorem leaf_a22_prime_corr_nonprincipal_diagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ‖(if m.Prime then χ m else 0)‖ ^ 2 *
              (∫ t in windowY X ε / 4..windowY X ε,
                if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := a22_prime_diagonal_bound B hB ε hε hε'
  refine ⟨C, X0, hC, ?_⟩
  intro X H hX hlo hhi q hq hqP χ _hχ δ hδ hδu u hu1 hu2
  exact hbound X H hX hlo hhi q hq hqP χ δ hδ hδu u hu1 hu2

/-- The off-diagonal correlation sum is bounded above by the full additive square energy
because the diagonal contribution is nonnegative. -/
private theorem offdiag_le_additiveSquareEnergy_t402 (Y u : ℝ) (hY : 0 ≤ Y) (c : ℕ → ℂ) :
    (∑ m ∈ squareWindow Y,
      ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 4..Y,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
    LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c := by
  have hab : Y / 4 ≤ Y := by linarith
  have hsplit := square_energy_diag_offdiag_kl (squareWindow Y) c u (Y / 4) Y
  have hdiag : 0 ≤ ∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 4..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro m _
    apply mul_nonneg (sq_nonneg _)
    apply intervalIntegral.integral_nonneg hab
    intro t _
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
  unfold LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy
  linarith

/-- A fixed-length window of length u contains at most u / sqrt Y + 1 squares from squareWindow Y. -/
private theorem card_additiveSquares_le_t402 {Y u t : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) :
    (((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) ≤
      u / Real.sqrt Y + 1 := by
  let S := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
  change (S.card : ℝ) ≤ _
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha := S.min'_mem hS
    have hb := S.max'_mem hS
    have hab : a ≤ b := S.min'_le _ hb
    have hsub : S ⊆ Finset.Icc a b := fun m hm =>
      Finset.mem_Icc.mpr ⟨S.min'_le _ hm, S.le_max' _ hm⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast : (S.card : ℝ) ≤ (↑(b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one] at hcast
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haY : Real.sqrt Y / 2 ≤ (a : ℝ) := (Finset.mem_filter.mp ha'.1).2.1
    have hbY : Real.sqrt Y / 2 ≤ (b : ℝ) := (Finset.mem_filter.mp hb'.1).2.1
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hgap : (b : ℝ) - a ≤ u / Real.sqrt Y := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hY)]
      calc
        ((b : ℝ) - a) * Real.sqrt Y ≤ ((b : ℝ) - a) * ((b : ℝ) + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab')
        _ = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by ring
        _ ≤ u := by linarith [ha'.2.1, hb'.2.2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Short fixed-length increments u at most Y^(3/5) are bounded by elementary square counting. -/
private theorem additiveSquareEnergy_short_le_t402 {Y u W P : ℝ} {c : ℕ → ℂ}
    (hY : 1 ≤ Y) (hu0 : 0 ≤ u) (hshort : u ≤ Y ^ (3 / 5 : ℝ))
    (hW : Y ^ (5 / 8 : ℝ) ≤ W) (hP : 0 < P)
    (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ)) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 1) :
    LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c ≤
      4 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hY0 : 0 < Y := by linarith
  let A := Y ^ (1 / 10 : ℝ)
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hwidth : u / Real.sqrt Y ≤ A := by
    refine (div_le_div_of_nonneg_right hshort (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hY0]
    norm_num [A]
  have hint : IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
      volume (Y / 4) Y := by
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
  have hpoint (t : ℝ) (_ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 ≤
          (2 * A) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le_of_le _ fun m hm => hc m (Finset.mem_filter.mp hm).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := card_additiveSquares_le_t402 (t := t) hY0 hu0
    linarith
  have hIntegral := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    hint intervalIntegrable_const hpoint
  change LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c ≤ _ at hIntegral
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  calc
    _ ≤ (Y - Y / 4) * (2 * A) ^ 2 := hIntegral
    _ ≤ Y * (2 * A) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 4 * Y ^ (6 / 5 : ℝ) := by
      have hpow : A ^ 2 = Y ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        norm_num [A]
      calc
        _ = 4 * (Y * A ^ 2) := by ring
        _ = 4 * (Y ^ (1 : ℝ) * Y ^ (1 / 5 : ℝ)) := by rw [hpow, Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hY0]
          norm_num
    _ ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
      have hsq : (Y ^ (5 / 8 : ℝ)) ^ 2 ≤ W ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hW 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le] at hsq
      norm_num at hsq
      calc
        _ = 4 * (Y ^ (6 / 5 : ℝ) * P ^ 4) := by ring
        _ ≤ 4 * (Y ^ (6 / 5 : ℝ) * Y ^ (1 / 20 : ℝ)) := by gcongr
        _ = 4 * Y ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hY0]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)

/-- Only coefficients inside squareWindow Y affect additiveSquareEnergy. -/
private theorem additiveSquareEnergy_congr_t402 {Y u : ℝ} {a b : ℕ → ℂ}
    (h : ∀ m ∈ squareWindow Y, a m = b m) :
    LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u a =
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u b := by
  unfold LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy
  congr 1
  ext t
  rw [Finset.sum_congr rfl (fun m hm => h m (Finset.mem_filter.mp hm).1)]

/-- CONDITIONAL on leaf_block_square_vonMangoldt_primitive_energy (cited Liu and Zhan Lemma 5.1).
Bound the strictly off-diagonal correlation contribution to the fixed-increment
additive square energy of the prime character sum for a nonprincipal character, uniformly
over increments between delta times the window and three times that quantity. -/
theorem leaf_a22_prime_corr_nonprincipal_offdiagonal :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          ∀ u : ℝ, δ * windowY X ε ≤ u → u ≤ 3 * (δ * windowY X ε) →
            (∑ m ∈ squareWindow (windowY X ε),
              ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
                ((if m.Prime then χ m else 0) *
                 (starRingEnd ℂ) (if n.Prime then χ n else 0)).re *
                (∫ t in windowY X ε / 4..windowY X ε,
                  (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                  (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)))
            ≤ C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, hprime⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.S6Closed.prime_primitive_energy_closed B ε hB hε hε'
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.BlockSplit628.blockSquareWidth_eventually B ε hB hε)
  refine ⟨max 4 C1, max (max X1 X2) 256, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro X H hX hHl hHu q hq hqP χ hχ δ hδ hδu u hu1 hu2
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2' : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX256 : (256 : ℝ) ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hP4, hWidth⟩ := hX2 X hX2'
  obtain ⟨hWlo, hWhi⟩ := hWidth H hHl hHu q hq hqP
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  set W := (q : ℝ) * (H / P) with hWdef
  let c : ℕ → ℂ := fun m => if m.Prime then χ m else 0
  have hX1' : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1' (by positivity)
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 ≤ u := (mul_nonneg hδ.le hY0.le).trans hu1
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδu
  have huW : u ≤ 3 * W := hu2.trans (mul_le_mul_of_nonneg_left hδW (by norm_num))
  have hoff : (∑ m ∈ squareWindow Y,
      ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 4..Y,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c :=
    offdiag_le_additiveSquareEnergy_t402 Y u hY0.le c
  have hK : 0 ≤ W ^ 2 * P ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (zpow_nonneg hP0.le _)
  by_cases hshort : u ≤ Y ^ (3 / 5 : ℝ)
  · have hc1 : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 1 := by
      intro m _
      dsimp only [c]
      split_ifs
      · exact DirichletCharacter.norm_le_one χ (m : ZMod q)
      · simp
    have hE := additiveSquareEnergy_short_le_t402 hY1 hu0 hshort hWlo hP0 hP4 hc1
    calc
      _ ≤ LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c := hoff
      _ ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := hE
      _ = 4 * (W ^ 2 * P ^ (-4 : ℤ)) := by ring
      _ ≤ max 4 C1 * (W ^ 2 * P ^ (-4 : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hK
      _ = max 4 C1 * W ^ 2 * P ^ (-4 : ℤ) := by ring
  · have hulo : Y ^ (3 / 5 : ℝ) ≤ u := (lt_of_not_ge hshort).le
    have hY16 : (16 : ℝ) ≤ Y := by
      have h1 : X ^ (1 / 2 : ℝ) ≤ Y :=
        Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
      have h2 : (16 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hYgt1 : (1 : ℝ) < Y := by linarith
    have hP1 : (1 : ℝ) ≤ P := by
      have hlog1 : (1 : ℝ) ≤ Real.log X :=
        (Real.le_log_iff_exp_le hX0).mpr
          ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX256)
      exact Real.one_le_rpow hlog1 hB.le
    have hP_le_P4 : P ≤ P ^ (4 : ℕ) := by
      have : P ^ (1 : ℕ) ≤ P ^ (4 : ℕ) := pow_le_pow_right₀ hP1 (by norm_num)
      simpa using this
    have h2_le_Y14 : (2 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      have hr4 : (Y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        norm_num
      by_contra h
      push Not at h
      have hlt : (Y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h (Real.rpow_nonneg hY0.le _) (by norm_num)
      rw [hr4] at hlt
      norm_num at hlt
      linarith
    have hP_lt_half_sqrt : P < Real.sqrt Y / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc
        P * 2 ≤ P ^ (4 : ℕ) * 2 := by linarith
        _ ≤ Y ^ (1 / 20 : ℝ) * 2 := by linarith
        _ ≤ Y ^ (1 / 20 : ℝ) * Y ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h2_le_Y14 (Real.rpow_nonneg hY0.le _)
        _ = Y ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_add hY0]
          norm_num
        _ < Y ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hYgt1 (by norm_num)
        _ = Real.sqrt Y := (Real.sqrt_eq_rpow Y).symm
    have : NeZero q := ⟨by omega⟩
    let w := LeanLab.KumchevLiu2007.BlockSplit628.blockSquarePrimeWeight X B ε
    let f : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
    have hcoeff : ∀ m ∈ squareWindow Y,
        c m = LeanLab.KumchevLiu2007.BlockSplit628.squareCharacterCoefficient
          χ.primitiveCharacter w f m := by
      intro m hm
      have hz0 : Task506b.z0 X B ε ≤ (m : ℝ) :=
        LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval.sp_z0_le B ε hB hε X hX256 m hm
      have hm_lo : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
      have hsupp : w m ≠ 0 → m.Coprime q := by
        intro hw
        have hmp : m.Prime := by
          unfold w LeanLab.KumchevLiu2007.BlockSplit628.blockSquarePrimeWeight at hw
          by_contra hnp
          simp [hnp] at hw
        have hqm : q < m := by
          exact_mod_cast hqP.trans_lt (hP_lt_half_sqrt.trans_le hm_lo)
        exact (Nat.Prime.coprime_iff_not_dvd hmp).mpr fun hdvd =>
          not_le_of_gt hqm (Nat.le_of_dvd (by omega) hdvd)
      rw [← LeanLab.KumchevLiu2007.BlockSplit628.squareCharacterCoefficient_primitive
        χ w f m hsupp]
      unfold LeanLab.KumchevLiu2007.BlockSplit628.squareCharacterCoefficient
        w LeanLab.KumchevLiu2007.BlockSplit628.blockSquarePrimeWeight
      simp only [c, ite_eq_right hχ, sub_zero, hz0, and_true]
      split_ifs <;> simp
    have hd : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
    have hdP : (χ.conductor : ℝ) ≤ P :=
      (by exact_mod_cast Nat.le_of_dvd (show 0 < q by omega) χ.conductor_dvd_level :
        (χ.conductor : ℝ) ≤ q).trans hqP
    have hE := hprime X hX1 W hWlo hWhi χ.conductor hd hdP χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive u hulo huW
    calc
      _ ≤ LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c := hoff
      _ = LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u
            (LeanLab.KumchevLiu2007.BlockSplit628.squareCharacterCoefficient
              χ.primitiveCharacter w f) := additiveSquareEnergy_congr_t402 hcoeff
      _ ≤ C1 * W ^ 2 * P ^ (-4 : ℤ) := hE
      _ = C1 * (W ^ 2 * P ^ (-4 : ℤ)) := by ring
      _ ≤ max 4 C1 * (W ^ 2 * P ^ (-4 : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hK
      _ = max 4 C1 * W ^ 2 * P ^ (-4 : ℤ) := by ring

/-- Assembly of the nonprincipal prime correction from its diagonal and off-diagonal
fixed-increment estimates through the relative-window transfer. -/
theorem leaf_a22_prime_corr_nonprincipal_split :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ δ : ℝ,
          0 < δ → δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖primeSqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_a22_prime_corr_nonprincipal_diagonal B hB ε hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_a22_prime_corr_nonprincipal_offdiagonal B hB ε hε hε'
  refine ⟨8 * (Cd + Co), max (max Xd Xo) 1, by positivity, ?_⟩
  intro X H hX hHl hHu q hq hqP χ hχ δ hδ hδu
  have hxd : Xd ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hxo : Xo ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXone : 1 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  let Y := windowY X ε
  let P := Real.log X ^ B
  let c : ℕ → ℂ := fun m =>
    if m.Prime then χ m else 0
  let K := ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ)
  have hfixed : ∀ u ∈ Set.Icc (δ * Y) (3 * (δ * Y)),
      LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c ≤ (Cd + Co) * K := by
    intro u hu
    have hdiag := hd X H hxd hHl hHu q hq hqP χ hχ δ hδ hδu u hu.1 hu.2
    have hoff := ho X H hxo hHl hHu q hq hqP χ hχ δ hδ hδu u hu.1 hu.2
    calc LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy Y u c
        = (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
            (∫ t in Y / 4..Y,
              if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
          ∑ m ∈ squareWindow Y,
            ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
              (c m * (starRingEnd ℂ) (c n)).re *
              (∫ t in Y / 4..Y,
                (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
                (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
          unfold LeanLab.KumchevLiu2007.BlockSplit628.additiveSquareEnergy
          exact square_energy_diag_offdiag_kl (squareWindow Y) c u (Y / 4) Y
      _ ≤ Cd * K + Co * K := by
          have hdK := hdiag
          have hoK := hoff
          simp only [K, Y, P, c, mul_assoc] at hdK hoK ⊢
          exact add_le_add hdK hoK
      _ = (Cd + Co) * K := by ring
  have hrel := LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy_le_additive
    hY0 hδ c hfixed
  have hint : (∫ t in windowY X ε / 4..windowY X ε,
      ‖primeSqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ c := by
    unfold LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    have hsum : primeSqDefect χ Y P δ t =
        ∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m := by
      unfold primeSqDefect
      simp only [if_neg hχ, sub_zero]
      dsimp only [c]
    change ‖primeSqDefect χ Y P δ t‖ ^ 2 =
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2
    rw [hsum]
  calc (∫ t in windowY X ε / 4..windowY X ε,
        ‖primeSqDefect χ (windowY X ε) (Real.log X ^ B) δ t‖ ^ 2)
      = LeanLab.KumchevLiu2007.BlockSplit628.relativeSquareEnergy Y δ c := hint
    _ ≤ 8 * ((Cd + Co) * K) := hrel
    _ = (8 * (Cd + Co)) *
          ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        simp only [K, P]
        ring

end LeanLab.KumchevLiu2007.F2981.S3RoughCorr

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_nonprincipal_split

#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.a22_prime_diagonal_bound
#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_nonprincipal_diagonal
#print axioms LeanLab.KumchevLiu2007.F2981.S3RoughCorr.leaf_a22_prime_corr_nonprincipal_offdiagonal

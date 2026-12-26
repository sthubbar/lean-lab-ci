/-
Wu 1993, Lemma 2.5, page 113.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

open Filter Finset Real

namespace LeanLab.Cai2002

open Classical in
/-- CONDITIONAL on short interval Siegel-Walfisz, Perelli and Pintz 1993 page 45 display 6.
Subtract the two intervals with common right endpoint z plus twice y. -/
theorem wu25_large_conductor_single_of_shortSW908
    (hSW : ∀ D P : ℝ, 0 < D → 0 < P →
    ∃ K N0 : ℝ, 0 < K ∧ ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + (1 / 120 : ℝ)) ≤ Y → Y ≤ N →
      ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ log N ^ D →
        ∀ (χ : DirichletCharacter ℂ f), χ ≠ 1 →
          ‖∑ n ∈ Ioc ⌊N - Y⌋₊ ⌊N⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
            K * Y * log N ^ (-P)) :
    ∀ ε r A : ℝ, 0 < ε → 0 < r → 0 < A →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z w : ℝ,
        X ^ (3 / 5 + ε) ≤ y → y ≤ X → X / 2 < z → z ≤ X → 0 ≤ w → w ≤ y →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          f ∈ Icc (⌊log X ^ (r / 2)⌋₊ + 1) ⌊log X ^ r⌋₊ →
          ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  intro ε r A hε hr hA
  let P : ℝ := A + 4 * r + 4
  let s : ℝ := 7 / 12 + 1 / 120
  have hP : 0 < P := by dsimp [P]; positivity
  have hs : 0 ≤ s := by norm_num [s]
  obtain ⟨K, N0, hK, hN0⟩ := hSW (r + 1) P (by positivity) hP
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)).eventually_ge_atTop
      ((3 : ℝ) ^ s))
  refine ⟨4 * K * (2 : ℝ) ^ P, by positivity,
    max (max (2 * N0) X1) (2 * exp ((2 : ℝ) ^ r)), ?_⟩
  intro X hX y z w hy hyX hz hzX hw hwy f χ hf hfprim hfr
  have hXge := (le_max_left _ _).trans hX
  have hXexp := (le_max_right _ _).trans hX
  have h2r : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr.le
  have hXpos : 0 < X := (by positivity : 0 < 2 * exp ((2 : ℝ) ^ r)).trans_le hXexp
  have hXone : 1 < X := by
    linarith [Real.one_le_exp (zero_le_one.trans h2r)]
  have hxlog : 0 < log X := Real.log_pos hXone
  have hypos : 0 < y := (Real.rpow_pos_of_pos hXpos _).trans_le hy
  have hzpos : 0 < z := by linarith
  let N := z + 2 * y
  have hNlo : X / 2 < N := by dsimp [N]; linarith
  have hNhi : N ≤ 3 * X := by dsimp [N]; linarith
  have hNpos : 0 < N := by linarith
  have hNt : N0 ≤ N := by
    have := (le_max_left (2 * N0) X1).trans hXge
    linarith
  have hySize : N ^ s ≤ y := by
    calc
      _ ≤ (3 * X) ^ s := Real.rpow_le_rpow hNpos.le hNhi hs
      _ = (3 : ℝ) ^ s * X ^ s := Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ X ^ (1 / 120 : ℝ) * X ^ s :=
        mul_le_mul_of_nonneg_right (hX1 X ((le_max_right (2 * N0) X1).trans hXge))
          (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num [s]
      _ ≤ X ^ (3 / 5 + ε) := Real.rpow_le_rpow_of_exponent_le hXone.le (by linarith)
      _ ≤ _ := hy
  have hlogN : (2 : ℝ) ^ r ≤ log N :=
    (Real.le_log_iff_exp_le hNpos).2 (by linarith)
  have hlogNpos : 0 < log N := zero_lt_one.trans_le (h2r.trans hlogN)
  have hlogcomp : log X ≤ 2 * log N := by
    have hh := Real.log_le_log hXpos (show X ≤ 2 * N by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), h2r.trans hlogN]
  have hfQ : (f : ℝ) ≤ log N ^ (r + 1) := by
    calc
      _ ≤ log X ^ r := (Nat.cast_le.mpr (mem_Icc.mp hfr).2).trans
        (Nat.floor_le (Real.rpow_nonneg hxlog.le _))
      _ ≤ (2 * log N) ^ r := Real.rpow_le_rpow hxlog.le hlogcomp hr.le
      _ = (2 : ℝ) ^ r * log N ^ r := Real.mul_rpow (by norm_num) hlogNpos.le
      _ ≤ log N * log N ^ r := mul_le_mul_of_nonneg_right hlogN (by positivity)
      _ = log N ^ (r + 1) := by rw [Real.rpow_add hlogNpos, Real.rpow_one]; ring
  let _ : NeZero f := ⟨by omega⟩
  have hχ : χ ≠ 1 := by
    intro h
    have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h)
    change χ.conductor = f at hfprim
    omega
  have h1 := hN0 N (2 * y) hNt (hySize.trans (by linarith))
    (by dsimp [N]; linarith) f (by omega) hfQ χ hχ
  have h2 := hN0 N (2 * y - w) hNt (hySize.trans (by linarith))
    (by dsimp [N]; linarith) f (by omega) hfQ χ hχ
  rw [show N - 2 * y = z by dsimp [N]; ring] at h1
  rw [show N - (2 * y - w) = z + w by dsimp [N]; ring] at h2
  let F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  have h₁ : ⌊z⌋₊ ≤ ⌊z + w⌋₊ := Nat.floor_mono (by linarith)
  have h₂ : ⌊z + w⌋₊ ≤ ⌊N⌋₊ := Nat.floor_mono (by dsimp [N]; linarith)
  have hsub : Ioc ⌊z + w⌋₊ ⌊N⌋₊ ⊆ Ioc ⌊z⌋₊ ⌊N⌋₊ :=
    Finset.Ioc_subset_Ioc_left h₁
  have hdiff : (Ioc ⌊z⌋₊ ⌊N⌋₊) \ (Ioc ⌊z + w⌋₊ ⌊N⌋₊) = Ioc ⌊z⌋₊ ⌊z + w⌋₊ := by
    apply Finset.ext
    intro n
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have hsum : ∑ n ∈ Ioc ⌊z⌋₊ ⌊z + w⌋₊, F n =
      (∑ n ∈ Ioc ⌊z⌋₊ ⌊N⌋₊, F n) - ∑ n ∈ Ioc ⌊z + w⌋₊ ⌊N⌋₊, F n := by
    have hs := Finset.sum_sdiff (f := F) hsub
    rw [hdiff] at hs
    exact eq_sub_of_add_eq hs
  have herror : ‖∑ n ∈ Ioc ⌊z⌋₊ ⌊z + w⌋₊, F n‖ ≤ 4 * K * y * log N ^ (-P) := by
    rw [hsum]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hh := mul_le_mul_of_nonneg_left (show 2 * y - w ≤ 2 * y by linarith) hK.le
    have hk := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hlogNpos.le (-P))
    calc
      _ ≤ K * (2 * y) * log N ^ (-P) + K * (2 * y) * log N ^ (-P) :=
        add_le_add le_rfl hk
      _ = _ := by ring
  have hSet : (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
      z < (n : ℝ) ∧ (n : ℝ) ≤ z + w) = Ioc ⌊z⌋₊ ⌊z + w⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨_, hl, hu⟩
      exact ⟨by exact_mod_cast (Nat.floor_le hzpos.le).trans_lt hl, Nat.le_floor hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by omega, by
        exact (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast Nat.succ_le_of_lt hl),
        (by exact_mod_cast hu : (n : ℝ) ≤ (⌊z + w⌋₊ : ℕ)).trans
          (Nat.floor_le (by positivity))⟩
  have hpow : log N ^ (-P) ≤ (2 : ℝ) ^ P / log X ^ P := by
    have hbase : log X / 2 ≤ log N := by linarith
    calc
      _ ≤ (log X / 2) ^ (-P) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
      _ = _ := by
        rw [Real.div_rpow hxlog.le (by norm_num), Real.rpow_neg hxlog.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        simp [div_eq_mul_inv, mul_comm]
  have hf2 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ f by omega))
  rw [hSet]
  calc
    _ ≤ 4 * K * y * log N ^ (-P) := herror
    _ ≤ 4 * K * y * ((2 : ℝ) ^ P / log X ^ P) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (4 * K * (2 : ℝ) ^ P) * 1 * y / log X ^ P := by ring
    _ ≤ _ := by gcongr

end LeanLab.Cai2002

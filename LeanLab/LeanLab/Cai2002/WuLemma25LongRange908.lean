/-
An unconditional long range of Wu 1993, Lemma 2.5, page 113.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.PNTPort.PsiChi.Final

open Filter Finset Real

namespace LeanLab.Cai2002

/-- The single-character estimate of Wu Lemma 2.5 on windows at the scale of
X divided by a fixed power of its logarithm. Both endpoint errors use the
ordinary Siegel-Walfisz theorem. -/
theorem wu25_large_conductor_single_long_range908 :
    ∀ r A M : ℝ, 0 < r → 0 < A → 0 < M →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ y z w : ℝ,
        X / log X ^ M ≤ y → y ≤ X → X / 2 < z → z ≤ X → 0 ≤ w → w ≤ y →
        ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 2 ≤ f → χ.IsPrimitive →
          (f : ℝ) ≤ log X ^ r →
          ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
              z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) := by
  intro r A M hr hA hM
  let P := A + 4 * r + 4
  let D := P + M
  have hD : 0 < D := by dsimp [D, P]; positivity
  obtain ⟨c, K, hc, hK⟩ :=
    LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound (r + 1) (by positivity)
  let K' := |K| + 1
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hKt : K ≤ K' := (le_abs_self K).trans (by dsimp [K']; linarith)
  have hsqrt : Tendsto (fun t => sqrt (log t)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_log_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hsqrt.eventually ((isLittleO_rpow_exp_pos_mul_atTop (2 * D) hc).bound one_pos))
  refine ⟨4 * K' * (2 : ℝ) ^ D, by positivity,
    max (max 4 (2 * T)) (2 * exp ((2 : ℝ) ^ r)), ?_⟩
  intro X hX y z w hy hyX hz hzX hw hwy f χ hf hprim hfQ
  let _ : NeZero f := ⟨by omega⟩
  have hχ : χ ≠ 1 := by
    intro h
    have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h
    change χ.conductor = f at hprim
    omega
  have hX4 : 4 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2T : 2 * T ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXexp : 2 * exp ((2 : ℝ) ^ r) ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXlog : 0 < log X := Real.log_pos (by linarith)
  have h2r : 1 ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) hr.le
  have hpoint (t : ℝ) (htlo : X / 2 < t) (hthi : t ≤ 2 * X) :
      ‖LeanLab.PNTPort.BV.psiChi t χ‖ ≤ (2 * K' * (2 : ℝ) ^ D) * X / log X ^ D := by
    have ht2 : 2 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hlogt : (2 : ℝ) ^ r ≤ log t :=
      (Real.le_log_iff_exp_le ht0).2 (by linarith)
    have hlogt0 : 0 < log t := zero_lt_one.trans_le (h2r.trans hlogt)
    have hlogs : log X ≤ 2 * log t := by
      have hle := Real.log_le_log hX0 (show X ≤ 2 * t by linarith)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht0.ne'] at hle
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), h2r.trans hlogt]
    have hfbound : (f : ℝ) ≤ log t ^ (r + 1) := by
      calc
        _ ≤ log X ^ r := hfQ
        _ ≤ (2 * log t) ^ r := Real.rpow_le_rpow hXlog.le hlogs hr.le
        _ = (2 : ℝ) ^ r * log t ^ r := Real.mul_rpow (by norm_num) hlogt0.le
        _ ≤ log t * log t ^ r := mul_le_mul_of_nonneg_right hlogt (by positivity)
        _ = _ := by rw [Real.rpow_add hlogt0, Real.rpow_one]; ring
    have hraw := hK t ht2 f χ hχ hfbound
    have hp := hT t (by linarith)
    have hsqrtpow : sqrt (log t) ^ (2 * D) = log t ^ D := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogt0.le]
      congr 1
      ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, hsqrtpow] at hp
    have herror : exp (-c * sqrt (log t)) ≤ 1 / log t ^ D := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hlogt0 _)).2 hp
    have hratio : 1 / log t ^ D ≤ (2 : ℝ) ^ D / log X ^ D := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogt0 _) (Real.rpow_pos_of_pos hXlog _),
        one_mul, ← Real.mul_rpow (by norm_num) hlogt0.le]
      exact Real.rpow_le_rpow hXlog.le hlogs hD.le
    calc
      _ ≤ K * t * exp (-c * sqrt (log t)) := hraw
      _ ≤ K' * (2 * X) * ((2 : ℝ) ^ D / log X ^ D) := by
        exact mul_le_mul (mul_le_mul hKt hthi ht0.le hK'.le) (herror.trans hratio)
          (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hz0 : 0 ≤ z := by linarith
  let F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  have hwindow :
      (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) => z < (n : ℝ) ∧ (n : ℝ) ≤ z + w) =
        Ioc ⌊z⌋₊ ⌊z + w⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨_, hl, hu⟩
      exact ⟨by exact_mod_cast (Nat.floor_le hz0).trans_lt hl, Nat.le_floor hu⟩
    · rintro ⟨hl, hu⟩
      exact ⟨by omega, (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast Nat.succ_le_of_lt hl),
        (by exact_mod_cast hu : (n : ℝ) ≤ (⌊z + w⌋₊ : ℕ)).trans
          (Nat.floor_le (by positivity))⟩
  have hmono : ⌊z⌋₊ ≤ ⌊z + w⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Icc 1 ⌊z + w⌋₊ := Icc_subset_Icc_right hmono
  have hdiff : (Icc 1 ⌊z + w⌋₊) \ (Icc 1 ⌊z⌋₊) = Ioc ⌊z⌋₊ ⌊z + w⌋₊ := by
    apply Finset.ext
    intro n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hs : ∑ n ∈ Ioc ⌊z⌋₊ ⌊z + w⌋₊, F n =
      LeanLab.PNTPort.BV.psiChi (z + w) χ - LeanLab.PNTPort.BV.psiChi z χ := by
    have h := Finset.sum_sdiff (f := F) hsub
    rw [hdiff] at h
    exact eq_sub_of_add_eq h
  have hfn : (1 : ℝ) ≤ (f : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ f by omega))
  change ‖∑ n ∈ _, F n‖ ≤ (4 * K' * (2 : ℝ) ^ D) * (f : ℝ) ^ 2 * y / log X ^ P
  rw [hwindow, hs]
  calc
    _ ≤ ‖LeanLab.PNTPort.BV.psiChi (z + w) χ‖ + ‖LeanLab.PNTPort.BV.psiChi z χ‖ :=
      norm_sub_le _ _
    _ ≤ (2 * K' * (2 : ℝ) ^ D) * X / log X ^ D +
        (2 * K' * (2 : ℝ) ^ D) * X / log X ^ D :=
      add_le_add (hpoint (z + w) (by linarith) (by linarith)) (hpoint z hz (by linarith))
    _ = (4 * K' * (2 : ℝ) ^ D) * (X / log X ^ M) / log X ^ P := by
      rw [show D = P + M from rfl, Real.rpow_add hXlog]
      ring
    _ ≤ (4 * K' * (2 : ℝ) ^ D) * y / log X ^ P := by gcongr
    _ ≤ _ := by
      have hy0 : 0 ≤ y := (div_nonneg hX0.le (Real.rpow_nonneg hXlog.le _)).trans hy
      conv_lhs => rw [show (4 * K' * (2 : ℝ) ^ D) * y =
        (4 * K' * (2 : ℝ) ^ D) * 1 * y by ring]
      gcongr

end LeanLab.Cai2002

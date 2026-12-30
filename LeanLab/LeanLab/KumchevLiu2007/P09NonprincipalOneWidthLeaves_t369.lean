import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.PNTPort.PsiChi.SiegelWalfisz
import LeanLab.KumchevLiu2007.SemiprimeMellinLow913
import LeanLab.KumchevLiu2007.P09NonprincipalFactorFourthLeaves_t372

/-!
Split leaves for `leaf_P09_nonprincipal_one_width` in `SPLIT_P09_nonprincipal_one_width.lean`.
Decomposes the central frequency band of the nonprincipal distinct semiprime polynomial
up to the enlarged cutoff `highCutoff Y P * P ^ 2` into the low band, the prime factor
fourth moment, and the passage from the fourth moment to the middle band.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable



/-! Private helper lemmas for `leaf_P09_nonprincipal_low_band_t369` (tag p8v3). -/

private theorem t131_psiChi_split_p8v3 (y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    LeanLab.PNTPort.BV.psiChi y χ =
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) +
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
  unfold LeanLab.PNTPort.BV.psiChi
  have hI : Finset.Icc 1 ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) (fun n => n.Prime)
    (f := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
  congr 1
  exact Finset.sum_congr rfl (fun n hn => by
    rw [Finset.mem_filter] at hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hn.2])


private theorem t131_not_prime_part_le_p8v3 (y : ℝ) (hy : 1 ≤ y) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      2 * Real.sqrt y * Real.log y := by
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
  refine hstep.trans ?_
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime y]
  exact Chebyshev.psi_sub_theta_le hy


/-- Nonprincipal character-twisted theta bound from `psiChi_nonprincipal_bound`. -/
private theorem thetaChi_nonprincipal_bound_p8v3 (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ y : ℝ, 2 ≤ y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
        ‖(∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
            (Real.log n : ℂ) * χ (n : ZMod q))‖ ≤
          K * y * Real.exp (-c * Real.sqrt (Real.log y)) + 2 * Real.sqrt y * Real.log y := by
  obtain ⟨c, K₁, hc, h₁⟩ := LeanLab.PNTPort.PsiChi.psiChi_nonprincipal_bound A hA
  have hK : (0 : ℝ) < max K₁ 0 + 1 := by
    have := le_max_right K₁ 0
    linarith
  refine ⟨c, max K₁ 0 + 1, hc, hK, ?_⟩
  intro y hy q hqN χ hχ hq
  set N := ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => ¬ n.Prime),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hN
  have hsplit : LeanLab.PNTPort.BV.psiChi y χ =
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) + N := t131_psiChi_split_p8v3 y q χ
  have hNle : ‖N‖ ≤ 2 * Real.sqrt y * Real.log y :=
    t131_not_prime_part_le_p8v3 y (by linarith) q χ
  have hkey : (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n => n.Prime),
        (Real.log n : ℂ) * χ (n : ZMod q)) =
      LeanLab.PNTPort.BV.psiChi y χ - N := by
    rw [hsplit]; ring
  rw [hkey]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hNle)
  have hKle : K₁ ≤ max K₁ 0 + 1 := by
    have := le_max_left K₁ 0
    linarith
  refine (h₁ y hy q χ hχ hq).trans ?_
  have hy0 : 0 ≤ y := by linarith
  have hexp : 0 ≤ Real.exp (-c * Real.sqrt (Real.log y)) := (Real.exp_pos _).le
  calc K₁ * y * Real.exp (-c * Real.sqrt (Real.log y))
      ≤ (max K₁ 0 + 1) * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
        gcongr
    _ = (max K₁ 0 + 1) * y * Real.exp (-c * Real.sqrt (Real.log y)) := rfl

/-- `Ioc m n` is `Ioo m n` together with `n`, for `m < n`. -/
private theorem t131_Ioc_eq_insert_Ioo_p8v3 {m n : ℕ} (h : m < n) :
    Finset.Ioc m n = insert n (Finset.Ioo m n) := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h2 with h3 | h3
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl h3
  · rintro (rfl | ⟨h1, h2⟩) <;> omega

/-- Summation by parts on `Ioc`, differencing the weight. -/
private theorem t131_abel_identity_p8v3 (b : ℕ → ℂ) (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ n →
      ∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ) =
        (∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ioc_succ_top hmn, ih m hmn, Finset.sum_Ioc_succ_top hmn,
        show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n]
      rcases Nat.lt_or_eq_of_le hmn with h2 | h2
      · have hnin : n ∉ Finset.Ioo m n := by simp
        rw [t131_Ioc_eq_insert_Ioo_p8v3 h2]
        simp only [Finset.sum_insert hnin]
        push_cast
        have hS : (∑ j ∈ Finset.Ioc m n, b j) = b n + ∑ j ∈ Finset.Ioo m n, b j := by
          rw [t131_Ioc_eq_insert_Ioo_p8v3 h2, Finset.sum_insert hnin]
        rw [hS]
        ring
      · subst h2
        simp
    · obtain rfl : m = n + 1 := le_antisymm hm hge
      simp

/-- The telescoping sum of the weight increments over `Ioo`. -/
private theorem t131_sum_Ioo_sub_eq_p8v3 (w : ℕ → ℝ) :
    ∀ n : ℕ, ∀ m : ℕ, m < n → ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) = w (m + 1) - w n := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | heq
    · rw [show Finset.Ioo m (n + 1) = Finset.Ioc m n from Finset.Ioo_succ_right_eq_Ioc m n,
        t131_Ioc_eq_insert_Ioo_p8v3 hlt, Finset.sum_insert (by simp), ih m hlt]
      ring
    · subst heq
      rw [show Finset.Ioo m (m + 1) = Finset.Ioc m m from Finset.Ioo_succ_right_eq_Ioc m m]
      simp

/-- The summation-by-parts bound: if every partial sum of `b` over `Ioc m ·` is at most
`M`, and the positive decreasing weight `w` is bounded below by `0`, then the weighted sum
is at most `M * w (m+1)`. -/
private theorem t131_abel_bound_p8v3 {b : ℕ → ℂ} {w : ℕ → ℝ} {m n : ℕ} {M : ℝ}
    (hmn : m ≤ n) (hM0 : 0 ≤ M)
    (hM : ∀ k, m ≤ k → k ≤ n → ‖∑ j ∈ Finset.Ioc m k, b j‖ ≤ M)
    (hwpos : ∀ k, m < k → k ≤ n + 1 → 0 < w k)
    (hwdec : ∀ k, m < k → k ≤ n → w (k + 1) ≤ w k) :
    ‖∑ k ∈ Finset.Ioc m n, b k * (w k : ℂ)‖ ≤ M * w (m + 1) := by
  have hwm1 : 0 < w (m + 1) := hwpos (m + 1) (by omega) (by omega)
  rcases Nat.lt_or_eq_of_le hmn with hlt | heq
  · rw [t131_abel_identity_p8v3 b w n m hmn]
    have hwn : 0 < w n := hwpos n hlt (by omega)
    have hSn : ‖∑ j ∈ Finset.Ioc m n, b j‖ ≤ M := hM n hmn le_rfl
    have hp1 : ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ)‖ ≤ M * w n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwn]
      exact mul_le_mul_of_nonneg_right hSn hwn.le
    have hp2 : ‖∑ k ∈ Finset.Ioo m n,
        (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        M * (w (m + 1) - w n) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ioo m n,
          ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
            M * (w k - w (k + 1)) := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        have hSk := hM k (le_of_lt hk.1) (le_of_lt hk.2)
        have hwk : 0 < w (k + 1) := hwpos (k + 1) (by omega) (by omega)
        have hmono := hwdec k hk.1 (le_of_lt hk.2)
        have hnn : 0 ≤ w k - w (k + 1) := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right hSk hnn
      calc ∑ k ∈ Finset.Ioo m n, ‖(∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ioo m n, M * (w k - w (k + 1)) := Finset.sum_le_sum hterm
        _ = M * ∑ k ∈ Finset.Ioo m n, (w k - w (k + 1)) := by rw [Finset.mul_sum]
        _ = M * (w (m + 1) - w n) := by rw [t131_sum_Ioo_sub_eq_p8v3 w n m hlt]
    calc ‖(∑ j ∈ Finset.Ioc m n, b j) * (w n : ℂ) +
          ∑ k ∈ Finset.Ioo m n,
            (∑ j ∈ Finset.Ioc m k, b j) * ((w k - w (k + 1) : ℝ) : ℂ)‖
        ≤ _ + _ := norm_add_le _ _
      _ ≤ M * w n + M * (w (m + 1) - w n) := add_le_add hp1 hp2
      _ = M * w (m + 1) := by ring
  · subst heq
    have h0 : ‖∑ k ∈ Finset.Ioc m m, b k * (w k : ℂ)‖ = 0 := by simp
    rw [h0]
    exact mul_nonneg hM0 hwm1.le


/-- P0069 pages 33 and 42. Siegel Walfisz for a prime interval, with the
prime power error and Abel denominator retained. -/
theorem nonprincipal_prime_window_siegel_walfisz_p8v3 (A : ℝ) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        (q : ℝ) ≤ Real.log m ^ A →
        ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          (2 * K * n * Real.exp (-c * Real.sqrt (Real.log m)) +
            4 * Real.sqrt n * Real.log n) / Real.log (m + 1) := by
  obtain ⟨c, K, hc, hK, htheta⟩ := thetaChi_nonprincipal_bound_p8v3 A hA
  refine ⟨c, K, hc, hK, ?_⟩
  intro m n hm hmn q hq0 χ hχ hq
  let b (p : ℕ) : ℂ := if p.Prime then (Real.log p : ℂ) * χ (p : ZMod q) else 0
  let E : ℝ := K * n * Real.exp (-c * Real.sqrt (Real.log m)) + 2 * Real.sqrt n * Real.log n
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hpre (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc 0 k, b p‖ ≤ E := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < m) hmkR
    have hqk := hq.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)) hlog hA.le)
    have h := htheta (k : ℝ) hkR q χ hχ hqk
    rw [Nat.floor_natCast, Finset.sum_filter] at h
    refine h.trans (add_le_add ?_ ?_)
    · have he : Real.exp (-c * Real.sqrt (Real.log k)) ≤
          Real.exp (-c * Real.sqrt (Real.log m)) := by
        apply Real.exp_le_exp.mpr
        have hs := Real.sqrt_le_sqrt hlog
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hs)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hknR hK.le) he (Real.exp_pos _).le (by positivity)
    · gcongr
  have hbound (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
      ‖∑ p ∈ Finset.Ioc m k, b p‖ ≤ 2 * E := by
    rw [show (∑ p ∈ Finset.Ioc m k, b p) =
        (∑ p ∈ Finset.Ioc 0 k, b p) - ∑ p ∈ Finset.Ioc 0 m, b p by
      rw [eq_sub_iff_add_eq, add_comm]
      exact Finset.sum_Ioc_consecutive b (Nat.zero_le m) hmk]
    calc _ ≤ ‖∑ p ∈ Finset.Ioc 0 k, b p‖ + ‖∑ p ∈ Finset.Ioc 0 m, b p‖ := norm_sub_le _ _
         _ ≤ E + E := add_le_add (hpre k hmk hkn) (hpre m le_rfl hmn)
         _ = 2 * E := by ring
  have hlogpos (k : ℕ) (hk : m < k) : 0 < Real.log k := by
    apply Real.log_pos
    exact_mod_cast show 1 < k by omega
  have habel := t131_abel_bound_p8v3 (b := b) (w := fun k => (Real.log k)⁻¹) hmn
    (by positivity : 0 ≤ 2 * E) hbound
    (fun k hk _ => inv_pos.mpr (hlogpos k hk)) (fun k hk _ => by
      apply inv_anti₀ (hlogpos k hk)
      exact Real.log_le_log (by exact_mod_cast show 0 < k by omega)
        (by exact_mod_cast Nat.le_succ k))
  have hsum : (∑ p ∈ Finset.Ioc m n, b p * ((Real.log p)⁻¹ : ℝ)) =
      ∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpr : p.Prime
    · simp only [b, ite_eq_left hpr, Complex.ofReal_inv]
      have hlog : (Real.log p : ℂ) ≠ 0 := by
        exact_mod_cast (hlogpos p (Finset.mem_Ioc.mp hp).1).ne'
      rw [mul_comm (Real.log p : ℂ), mul_assoc, mul_inv_cancel₀ hlog, mul_one]
    · simp [b, hpr]
  rw [hsum] at habel
  push_cast at habel
  refine habel.trans_eq ?_
  simp only [E, div_eq_mul_inv]
  ring

/-- P0069 pages 33 and 42. The same error on windows with a power-size
lower endpoint saves any logarithmic power relative to the reference width. -/
theorem nonprincipal_prime_window_log_saving_p8v3 {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (M : ℝ) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ m n : ℕ,
      x ^ a ≤ (m : ℝ) → m ≤ n → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C * n * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ (-M) := by
  obtain ⟨c, K, hc, hK, hsw⟩ :=
    nonprincipal_prime_window_siegel_walfisz_p8v3 (2 * A) (by positivity)
  let d := c * Real.sqrt a
  have hd : 0 < d := mul_pos hc (Real.sqrt_pos.mpr ha)
  let C := 2 * K + 4 * Real.exp (c ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hsixth : Tendsto (fun x : ℝ => Real.log x ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hexp : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (M + 1) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (M + 1)) 3
      (by norm_num)).comp hroot
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (M + 1)) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (M + 1)) = M + 1 by ring] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hexp.and
    ((hsixth.eventually_ge_atTop (6 / d)).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (max (1 / a) (1 / a ^ 2)))).and
      (((tendsto_rpow_atTop ha).eventually_ge_atTop 2).and (eventually_gt_atTop (1 : ℝ))))))
  refine ⟨C, X, hC, fun x hx q hq hqA χ hχ m n hm hmn hn => ?_⟩
  obtain ⟨hex, hsix, hlog, hlarge, hx1⟩ := hX x hx
  let L := Real.log x
  let R := L ^ (1 / 3 : ℝ)
  let E := Real.exp (-d * Real.sqrt L)
  let η := Real.exp (-3 * R)
  have hL : 0 < L := Real.log_pos hx1
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hlog
  have hm2 : 2 ≤ m := by exact_mod_cast hlarge.trans hm
  have hn2 := hm2.trans hmn
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hlm : a * L ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _) hm
    rw [Real.log_rpow (zero_lt_one.trans hx1)] at h
    exact h
  have hlm1 : 1 ≤ Real.log (m : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
    have hm' := (div_le_iff₀ ha).mp h
    exact (by simpa only [mul_comm] using hm' : 1 ≤ a * L).trans hlm
  have hqa : (q : ℝ) ≤ Real.log (m : ℝ) ^ (2 * A) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
    have hsq : L ≤ (a * L) ^ (2 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ha)).mp h) hL.le
      nlinarith
    have hcomp : L ≤ Real.log (m : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact hsq.trans (pow_le_pow_left₀ (mul_nonneg ha.le hL.le) hlm 2)
    rw [Real.rpow_mul (by linarith : 0 ≤ Real.log (m : ℝ))]
    exact hqA.trans (Real.rpow_le_rpow hL.le hcomp hA.le)
  have hEm : Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) ≤ E := by
    have hs := Real.sqrt_le_sqrt hlm
    rw [Real.sqrt_mul ha.le] at hs
    apply Real.exp_le_exp.mpr
    dsimp [E, d]
    nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
  have hEn : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ E := by
    refine (Real.exp_le_exp.mpr ?_).trans hEm
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h := Real.sqrt_le_sqrt (Real.log_le_log hm0 hmnR)
    nlinarith [mul_le_mul_of_nonneg_left h hc.le]
  have hSn : Real.sqrt (n : ℝ) ≤ Real.exp (c ^ 2 / 2) * ((n : ℝ) * E) := by
    refine (LeanLab.PNTPort.PsiChi.sqrt_le_exp_sqrt_log (c := c) ?_).trans ?_
    · exact_mod_cast (by omega : 1 ≤ n)
    · gcongr
  have hlN : Real.log (n : ℝ) ≤ L := Real.log_le_log hn0 hn
  have hden : 1 ≤ Real.log ((m : ℝ) + 1) :=
    hlm1.trans (Real.log_le_log hm0 (by linarith))
  haveI : NeZero q := ⟨by omega⟩
  have hprime := hsw m n hm2 hmn q χ hχ hqa
  have hnum : 2 * K * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (m : ℝ))) +
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ C * n * (L * E) := by
    calc
      _ ≤ 2 * K * (n : ℝ) * E + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by gcongr
      _ ≤ 2 * K * (n : ℝ) * E * L + 4 * (Real.exp (c ^ 2 / 2) * ((n : ℝ) * E)) * L := by
        refine add_le_add ?_ le_rfl
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1
          (by positivity : 0 ≤ 2 * K * (n : ℝ) * E)
      _ = _ := by dsimp [C]; ring
  have hη2 : E ≤ η * η := by
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hsix) (by positivity : 0 ≤ R)
    have heq : L ^ (1 / 6 : ℝ) * R = Real.sqrt L := by
      rw [show R = L ^ (1 / 3 : ℝ) by rfl, ← Real.rpow_add hL, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hthreshold : 6 * R ≤ d * Real.sqrt L := by
      calc
        6 * R = R * 6 := by ring
        _ ≤ R * (L ^ (1 / 6 : ℝ) * d) := hmul
        _ = d * (L ^ (1 / 6 : ℝ) * R) := by ring
        _ = _ := by rw [heq]
    dsimp [E, η]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change -d * Real.sqrt L ≤ -3 * R + -3 * R; linarith only [hthreshold])
  have hsmall : L * η ≤ L ^ (-M) := by
    calc
      _ = L ^ (-M) * (L ^ (M + 1) * η) := by
        rw [← mul_assoc, ← Real.rpow_add hL, show -M + (M + 1) = 1 by ring, Real.rpow_one]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ L ^ (-M))
  have hscale : L * E ≤ η * L ^ (-M) := by
    calc
      _ ≤ L * (η * η) := mul_le_mul_of_nonneg_left hη2 hL.le
      _ = η * (L * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  refine (hprime.trans ((div_le_self (by positivity) hden).trans hnum)).trans ?_
  change C * (n : ℝ) * (L * E) ≤ C * (n : ℝ) * η * L ^ (-M)
  calc
    _ ≤ (C * (n : ℝ)) * (η * L ^ (-M)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by ring


/-- P0088 page 15, the semiprime term in the model. The prefix sum over
distinct products is an ordered sum over the smaller prime and a single
prime interval for the larger prime. -/
private theorem distinctSemiprimePrefix_eq_primeWindows_p8v3 (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 0 < k)
    (hY : 0 < windowY X ε) :
    let M := Real.sqrt (windowY X ε)
    let L := ⌈M / 2⌉₊
    let U := min (⌈M⌉₊ - 1) (k - 1)
    (∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
      (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
      =
    ∑ p ∈ Task506b.primeWindow X B ε, χ p *
      (∑ r ∈ (Finset.Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime, χ r) := by
  classical
  intro M L U
  let S := (squareWindow (windowY X ε)).filter (fun m => m < k)
  let P := Task506b.primeWindow X B ε
  let R (p : ℕ) := (Finset.Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime
  have hM0 : 0 < M := Real.sqrt_pos.mpr hY
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hU0 : 0 < ⌈M⌉₊ := Nat.ceil_pos.mpr hM0
  have hYeq : Task506b.Y X ε = windowY X ε := rfl
  have hS (m : ℕ) : m ∈ S ↔ L ≤ m ∧ m ≤ U := by
    change m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k) ↔ _
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hlo, hhi⟩, hk'⟩
      have hlo' := Nat.ceil_le.mpr hlo
      have hhi' : m < ⌈M⌉₊ := Nat.lt_ceil.mpr hhi
      exact ⟨hlo', le_min (by omega) (by omega)⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨ha, hb⟩ := le_min_iff.mp hhi
      have hhi' : (m : ℝ) < M := Nat.lt_ceil.mp (by omega)
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hhi'.le), Nat.ceil_le.mp hlo, hhi'⟩,
        by omega⟩
  have hR (p r : ℕ) (hp : 0 < p) :
      r ∈ R p ↔ p < r ∧ p * r ∈ S ∧ r.Prime := by
    have hlo : (L - 1) / p < r ↔ L ≤ p * r := by
      rw [Nat.div_lt_iff_lt_mul hp, mul_comm r p, ← Nat.add_one_le_iff]
      have hL' : L - 1 + 1 = L := by omega
      rw [hL']
    have hhi : r ≤ U / p ↔ p * r ≤ U := by
      rw [Nat.le_div_iff_mul_le hp, mul_comm r p]
    change r ∈ (Finset.Ioc (max p ((L - 1) / p)) (U / p)).filter Nat.Prime ↔ _
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, hlo, hhi]
    tauto
  change (∑ m ∈ S,
    (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
    = ∑ p ∈ P, χ p * ∑ r ∈ R p, χ r
  have hcoeff (m : ℕ) : (if IsSquare m then 0 else
      blockSquareSemiprimeWeight X B ε m) * χ m =
      if m ∈ Task506b.semiprimes X B ε ∧ ¬ IsSquare m then χ m else 0 := by
    by_cases hm : m ∈ Task506b.semiprimes X B ε <;>
      by_cases hs : IsSquare m <;> simp [hm, hs, blockSquareSemiprimeWeight]
  simp_rw [hcoeff, ← Finset.sum_filter, Finset.mul_sum]
  symm
  rw [Finset.sum_sigma' P R (fun p r => χ (p : ZMod q) * χ (r : ZMod q))]
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · rintro ⟨p, r⟩ hx
    obtain ⟨hpw, hrw⟩ := Finset.mem_sigma.mp hx
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    obtain ⟨hpr, hs, hr⟩ := (hR p r hp.pos).mp hrw
    have hns : ¬ IsSquare (p * r) := fun hs' =>
      hpr.ne ((prime_mul_isSquare_iff_x4f9 hp hr).mp hs')
    have hsem : p * r ∈ Task506b.semiprimes X B ε := by
      obtain ⟨hsw, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hfin, hlo, hhi⟩ := Finset.mem_filter.mp hsw
      unfold Task506b.semiprimes
      rw [hYeq]
      exact Finset.mem_filter.mpr ⟨hfin, hlo, hhi, p, hpw, r, hr, hpr.le, rfl⟩
    exact Finset.mem_filter.mpr ⟨hs, hsem, hns⟩
  · rintro ⟨p, r⟩ hx ⟨p', r'⟩ hy he
    obtain ⟨hpw, hrw⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hpw', hrw'⟩ := Finset.mem_sigma.mp hy
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    have hp' : p'.Prime := (Finset.mem_filter.mp hpw').2.1
    obtain ⟨hpr, _, hr⟩ := (hR p r hp.pos).mp hrw
    obtain ⟨hpr', _, hr'⟩ := (hR p' r' hp'.pos).mp hrw'
    change p * r = p' * r' at he
    have hpd : p ∣ p' * r' := he ▸ dvd_mul_right p r
    rcases hp.dvd_mul.mp hpd with hpdl | hpdr
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hp').mp hpdl
      subst p'
      have her := Nat.eq_of_mul_eq_mul_left hp.pos he
      subst r'
      rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hr').mp hpdr
      subst r'
      rw [mul_comm p' p] at he
      have her := Nat.eq_of_mul_eq_mul_left hp.pos he
      omega
  · intro m hm
    obtain ⟨hs, hsem, hns⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, _, _, p, hpw, r, hr, hpr, hprod⟩ := Finset.mem_filter.mp hsem
    have hp : p.Prime := (Finset.mem_filter.mp hpw).2.1
    have hstrict : p < r := hpr.lt_of_ne fun heq =>
      hns (hprod ▸ (prime_mul_isSquare_iff_x4f9 hp hr).mpr heq)
    refine ⟨⟨p, r⟩, Finset.mem_sigma.mpr ⟨hpw, (hR p r hp.pos).mpr ?_⟩, hprod.symm⟩
    exact ⟨hstrict, hprod ▸ hs, hr⟩
  · rintro ⟨p, r⟩ _
    simp only [Nat.cast_mul, map_mul]


/-- P0088 page 15. Ordinary Siegel Walfisz on the interval of larger
prime factors gives arbitrary logarithmic saving for the distinct
semiprime prefixes against a nonprincipal character. -/
private theorem distinctSemiprimePrefix_nonprincipal_p8v3 (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ k : ℕ,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
            (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m‖ ≤
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) := by
  let θ := (7 / 24 + ε / 4 : ℝ)
  let K := A + 2 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, X₀, hC, href⟩ :=
    nonprincipal_prime_window_log_saving_p8v3
      (a := 1 / 4) (A := 2 * B) (by norm_num) (by positivity) (2 * K)
  have hzGrowth := (isLittleO_log_rpow_rpow_atTop (2 * B)
    (show 0 < θ / 4 by positivity)).bound one_pos
  filter_upwards [hzGrowth, eventually_gt_atTop (Real.exp 1),
    (Real.tendsto_log_atTop.eventually_ge_atTop (max (θ⁻¹ ^ 2) (2 * C))),
    (tendsto_rpow_atTop hθ).eventually_ge_atTop X₀] with X hgrowth hX hlarge hX₀
  intro q hq hqP χ hχ k
  let Y := windowY X ε
  let M := Real.sqrt Y
  let L := Real.log X
  let P := L ^ B
  let z := Task506b.z0 X B ε
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hM : 0 < M := Real.sqrt_pos.mpr hY
  have hMPow : M = X ^ θ := by
    dsimp [M, Y, windowY, θ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hM1 : 1 ≤ M := by rw [hMPow]; exact Real.one_le_rpow hX1 hθ.le
  have hlogM : Real.log M = θ * L := by rw [hMPow, Real.log_rpow hX0]
  have hlogL : L ^ (1 / 2 : ℝ) ≤ Real.log M := by
    have h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlarge) (sq_nonneg θ)
    rw [show θ ^ 2 * θ⁻¹ ^ 2 = 1 by field_simp] at h
    change (1 : ℝ) ≤ θ ^ 2 * L at h
    rw [← Real.sqrt_eq_rpow, hlogM, Real.sqrt_le_left (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h hL.le]
  have hqM : (q : ℝ) ≤ Real.log M ^ (2 * B : ℝ) := calc
    _ ≤ P := hqP
    _ = (L ^ (1 / 2 : ℝ)) ^ (2 * B : ℝ) := by
      rw [← Real.rpow_mul hL.le, show (1 / 2 : ℝ) * (2 * B) = B by ring]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hlogL (by positivity)
  have hdecay : Real.log M ^ (-(2 * K)) ≤ L ^ (-K) := calc
    _ ≤ (L ^ (1 / 2 : ℝ)) ^ (-(2 * K)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogL (by linarith)
    _ = _ := by rw [← Real.rpow_mul hL.le]; congr 1; ring
  have hlogM0 : 0 < Real.log M := (Real.rpow_pos_of_pos hL _).trans_le hlogL
  have hE : Real.exp (-3 * Real.log M ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h : -3 * Real.log M ^ (1 / 3 : ℝ) ≤ 0 := by
      linarith [Real.rpow_nonneg hlogM0.le (1 / 3 : ℝ)]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_zero)
  have hroot : Real.sqrt M = Y ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt Y) = _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    norm_num
  have hz : z = Real.sqrt M / P ^ 2 := by
    unfold z Task506b.z0
    rw [show Task506b.Y X ε = Y from rfl, ← hroot, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hz0 : 0 < z := hz ▸ (div_pos (Real.sqrt_pos.mpr hM) (sq_pos_of_pos hP))
  have hlen : M / z = Real.sqrt M * P ^ 2 := by
    rw [hz, div_div_eq_mul_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hM)]
    have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    nlinarith [hs]
  have hzLower : M ^ (1 / 4 : ℝ) ≤ z := by
    have hg : P ^ (2 : ℕ) ≤ M ^ (1 / 4 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hgrowth
      rw [hMPow, ← Real.rpow_mul hX0.le]
      change (L ^ B) ^ (2 : ℕ) ≤ X ^ (θ * (1 / 4 : ℝ))
      rw [← Real.rpow_mul_natCast hL.le, show B * (2 : ℕ) = 2 * B by push_cast; ring]
      simpa [L, div_eq_mul_inv] using hgrowth
    rw [hz, le_div_iff₀ (sq_pos_of_pos hP)]
    calc
      _ ≤ M ^ (1 / 4 : ℝ) * M ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = Real.sqrt M := by rw [← Real.rpow_add hM, Real.sqrt_eq_rpow]; norm_num
  by_cases hk : k = 0
  · simp [hk]
    positivity
  rw [distinctSemiprimePrefix_eq_primeWindows_p8v3
    X B ε χ (Nat.pos_of_ne_zero hk) hY]
  let U := min (⌈M⌉₊ - 1) (k - 1)
  let lo (p : ℕ) := max p ((⌈M / 2⌉₊ - 1) / p)
  let hi (p : ℕ) := U / p
  let S := Task506b.primeWindow X B ε
  change ‖∑ p ∈ S, χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤ M * L ^ (-A)
  have hU : (U : ℝ) ≤ M := by
    have huc : U < ⌈M⌉₊ := by
      have := Nat.ceil_pos.mpr hM
      exact (min_le_left _ _).trans_lt (by omega)
    exact (Nat.lt_ceil.mp huc).le
  have hpz (p : ℕ) (hp : p ∈ S) : z ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
  have hhi (p : ℕ) : (hi p : ℝ) * (p : ℝ) ≤ M :=
    (show (hi p : ℝ) * (p : ℝ) ≤ U by exact_mod_cast Nat.div_mul_le_self U p).trans hU
  have hmass : ∑ p ∈ S, (hi p : ℝ) ≤ 2 * M * P ^ 2 := by
    have hpoint (p : ℕ) (hp : p ∈ S) : (hi p : ℝ) ≤ M / z := by
      exact (le_div_iff₀ hz0).mpr
        ((mul_le_mul_of_nonneg_left (hpz p hp) (Nat.cast_nonneg _)).trans (hhi p))
    have hcardNat : S.card ≤ ⌊Real.sqrt M⌋₊ + 1 := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧
          (p : ℝ) < Task506b.Y X ε ^ (1 / 4 : ℝ))
        (Finset.range (⌊Task506b.Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)))
      simpa only [S, Task506b.primeWindow, Finset.card_range,
        show Task506b.Y X ε = Y from rfl, ← hroot] using this
    have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt M := by
      have hMsq : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
      have hcard' : (S.card : ℝ) ≤ (⌊Real.sqrt M⌋₊ : ℝ) + 1 := by exact_mod_cast hcardNat
      linarith [Nat.floor_le (Real.sqrt_nonneg M)]
    calc
      _ ≤ ∑ _ ∈ S, M / z := Finset.sum_le_sum hpoint
      _ = (S.card : ℝ) * (M / z) := by simp
      _ ≤ (2 * Real.sqrt M) * (M / z) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [hlen, ← mul_assoc, mul_assoc (2 : ℝ), ← pow_two, Real.sq_sqrt hM.le]
  have hupper (p : ℕ) (hp : p ∈ S) : (hi p : ℝ) ≤ M := calc
    _ ≤ (U : ℝ) := by exact_mod_cast Nat.div_le_self U p
    _ ≤ M := hU
  have hterm (p : ℕ) (hp : p ∈ S) :
      ‖χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤
        (C * L ^ (-K)) * (hi p : ℝ) := by
    by_cases h : lo p ≤ hi p
    · have hlow : M ^ (1 / 4 : ℝ) ≤ (lo p : ℝ) :=
        hzLower.trans ((hpz p hp).trans (by exact_mod_cast le_max_left p ((⌈M / 2⌉₊ - 1) / p)))
      have hsum := href M (hMPow ▸ hX₀) q hq hqM χ hχ (lo p) (hi p) hlow h (hupper p hp)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
      calc
        _ ≤ C * hi p * Real.exp (-3 * Real.log M ^ (1 / 3 : ℝ)) * Real.log M ^ (-(2 * K)) := hsum
        _ ≤ C * hi p * 1 * L ^ (-K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hdecay
            (by positivity) (by positivity)
        _ = _ := by ring
    · rw [Finset.Ioc_eq_empty (by omega : ¬ lo p < hi p), Finset.filter_empty,
        Finset.sum_empty, mul_zero, norm_zero]
      positivity
  calc
    _ ≤ ∑ p ∈ S, ‖χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ :=
        norm_sum_le S _
    _ ≤ ∑ p ∈ S, (C * L ^ (-K)) * (hi p : ℝ) := Finset.sum_le_sum hterm
    _ = (C * L ^ (-K)) * ∑ p ∈ S, (hi p : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (C * L ^ (-K)) * (2 * M * P ^ 2) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = M * L ^ (-A) * (2 * C * L ^ (-2 : ℝ)) := by
      rw [show P ^ (2 : ℕ) = L ^ (2 * B : ℝ) by
        dsimp [P]; rw [← Real.rpow_mul_natCast hL.le]; congr 1; push_cast; ring]
      calc
        _ = (M * (2 * C)) * (L ^ (-K) * L ^ (2 * B : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hL, show -K + 2 * B = -A + -2 by dsimp [K]; ring,
            Real.rpow_add hL]
          ring
    _ ≤ _ := by
      have hC_le : 2 * C ≤ L ^ 2 :=
        ((le_max_right _ _).trans hlarge).trans (by nlinarith [sq_nonneg (L - 1)])
      apply mul_le_of_le_one_right (by positivity)
      rw [Real.rpow_neg hL.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hL)]
      exact hC_le


/-- P0088 page 5 hypothesis A2.2 and page 15. The nonprincipal part of
Recut893's low band: at a primitive nonprincipal character the centered
distinct semiprime prefix saves arbitrary logarithmic powers, and the
low-band spectral estimate follows by the prefix-to-spectrum transfer. -/
private theorem lowNonprincipal_p8v3 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ t in Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖∑ m ∈ squareWindow (windowY X ε),
              ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) *
                LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  let A := 98 * B + 2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [distinctSemiprimePrefix_nonprincipal_p8v3 A B ε hA hB hε,
    eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (1 + 2 * Real.pi * (7 / 24 + ε / 4)))]
    with X hprefix hX hlarge
  intro P q hq hqP χ hχ
  have hS : squareWindow (windowY X ε) ⊆ Finset.range
      (⌊Real.sqrt (windowY X ε)⌋₊ + 1) := Finset.filter_subset _ _
  have hraw := LeanLab.KumchevLiu2007.Task913.logSpectrum_low_of_logSaving_prefix
    hX hB hε hlarge
    (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
    hS (hprefix q hq hqP χ hχ)
  exact hraw


/-- LEAF. Class MEDIUM. Step 1 of `leaf_P09_nonprincipal_one_width`.
Low frequency band bound for the nonprincipal distinct semiprime polynomial:
for a primitive character of conductor from 2 to P, the mean square of the
Dirichlet polynomial over frequencies of absolute value at most P to the 64
is at most Y times P to the minus 4 for all sufficiently large X. -/
theorem leaf_P09_nonprincipal_low_band_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖logPolynomial (squareWindow Y)
              (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2) ≤
            Y * P ^ (-4 : ℤ) := by
  filter_upwards [lowNonprincipal_p8v3 B ε hB hε] with X hX
  intro Y P q hq hqP χ hχ
  have hχne : χ ≠ 1 := by
    intro h1
    haveI : NeZero q := ⟨by omega⟩
    have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hprim := (DirichletCharacter.isPrimitive_def χ).mp hχ
    have hq1 : q = 1 := by linarith
    omega
  have h := hX q (by omega) hqP χ hχne
  simpa only [logPolynomial, Y, P] using h

/-- LEAF. Class MEDIUM. Step 2 of `leaf_P09_nonprincipal_one_width`.
Fourth moment of the twisted prime factor polynomial on the enlarged middle band:
for a primitive character of conductor from 2 to P, the fourth power integral of
the prime factor polynomial over frequencies between half of P to the 64 and
twice the enlarged cutoff `highCutoff Y P * P ^ 2` is at most Y times P to the
minus 12 for all sufficiently large X.
CONDITIONAL ON leaf_P09_factor_fourth_decompose_t372,
leaf_P09_factor_fourth_diagonal_t372, leaf_P09_factor_fourth_small_B_t372 and
leaf_P09_factor_fourth_offdiag_t372. -/
theorem leaf_P09_nonprincipal_factor_fourth_moment_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · exact leaf_P09_factor_fourth_small_B_t372 B ε hB hsmall hε
  · have hB10 : (1 / 10 : ℝ) ≤ B := le_of_not_gt hsmall
    filter_upwards [leaf_P09_factor_fourth_diagonal_t372 B ε hB hε,
      leaf_P09_factor_fourth_offdiag_t372 B ε hB10 hε hε'] with X hdiag hoff
    intro Y P T' q hq hqP χ hχ
    have hS : ∀ p ∈ factorSupport (Real.sqrt Y) (Task506b.z0 X B ε), p.Prime := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2.1
    have hc : ∀ p ∈ factorSupport (Real.sqrt Y) (Task506b.z0 X B ε), ‖(χ p : ℂ)‖ ≤ 1 := by
      intro p _
      exact DirichletCharacter.norm_le_one χ _
    have hdec := leaf_P09_factor_fourth_decompose_t372
      (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)) hS (fun p => χ p) hc
      (P ^ (64 : ℕ) / 2) (2 * T')
    have hoff' := hoff q hq hqP χ hχ
    dsimp only at hdiag hoff'
    have hhalf : Y * P ^ (-12 : ℤ) / 2 + Y * P ^ (-12 : ℤ) / 2 = Y * P ^ (-12 : ℤ) := by ring
    exact hdec.trans ((add_le_add hdiag hoff').trans hhalf.le)

/-! Private helper lemmas for `leaf_P09_nonprincipal_middle_from_fourth_t369` (tag p8v3). -/

private theorem logPoly_sq_expand_x4f9_p8v3 (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (logPolynomial S c t) ^ 2 =
      ∑ p ∈ S, ∑ r ∈ S, c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * t) * LeanLab.PNTPort.LargeSieve.e (Real.log r * t) := by
  unfold logPolynomial
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro r hr
  ring

private theorem logPoly_energy_Icc_le_x4f9_p8v3 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + N) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  let A := ∑ n ∈ S, ‖c n‖ ^ 2
  let freq : ℕ → ℝ := fun n => 2 * Real.pi * Real.log n
  let d := 2 * Real.pi / (N : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) (hne : m ≠ n) :
      d ≤ |freq m - freq n| := by
    have hspacing := LeanLab.Linnik.HilbertCosecant.log_nat_spacing hN m
      (Finset.mem_Icc.mpr (hS m hm)) n (Finset.mem_Icc.mpr (hS n hn)) hne
    calc
      d = (2 * Real.pi) * (1 / (N : ℝ)) := by dsimp [d]; ring
      _ ≤ (2 * Real.pi) * |Real.log m - Real.log n| :=
        mul_le_mul_of_nonneg_left hspacing (by positivity)
      _ = |freq m - freq n| := by
        dsimp [freq]
        rw [show 2 * Real.pi * Real.log m - 2 * Real.pi * Real.log n =
            (2 * Real.pi) * (Real.log m - Real.log n) by ring,
          abs_mul, abs_of_pos Real.two_pi_pos]
  have hphase (n : ℕ) (t : ℝ) :
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) = LeanLab.PNTPort.LargeSieve.e (Real.log n * t) := by
    simp only [freq, LeanLab.PNTPort.LargeSieve.e]
    congr 1
    push_cast
    ring
  have hcoef : 2 * Real.pi / d = (N : ℝ) := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]
  have hpos := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c R
  have hneg := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c (-R)
  simp_rw [hphase, hcoef] at hpos hneg
  change |(∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
    (N : ℝ) * A at hpos
  change |(∫ t in (0 : ℝ)..(-R), ‖logPolynomial S c t‖ ^ 2) - (-R) * A| ≤
    (N : ℝ) * A at hneg
  rw [intervalIntegral.integral_symm (a := -R) (b := (0 : ℝ))] at hneg
  have hneg' : |(∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
      (N : ℝ) * A := by
    rw [show -(∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - (-R) * A =
        -((∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) - R * A) by ring,
      abs_neg] at hneg
    exact hneg
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    have hlogc : Continuous (fun t : ℝ => logPolynomial S c t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact (hlogc.norm).pow 2
  have hIneg : IntervalIntegrable (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      volume (-R) 0 := hcont.intervalIntegrable _ _
  have hIpos : IntervalIntegrable (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2)
      volume 0 R := hcont.intervalIntegrable _ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals hIneg hIpos]
  have h1 := (abs_le.mp hpos).2
  have h2 := (abs_le.mp hneg').2
  have hsum : (∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) +
      (∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) ≤ 2 * (R + N) * A := by
    have heq : 2 * (R + (N : ℝ)) * A = 2 * (R * A) + 2 * ((N : ℝ) * A) := by ring
    rw [heq]
    linarith
  calc
    (∫ t in (-R)..(0 : ℝ), ‖logPolynomial S c t‖ ^ 2) +
        (∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2)
        ≤ 2 * (R + N) * A := by linarith
    _ = _ := by rfl

private theorem smooth_square_expand_x4f9_p8v3 (U a b t : ℝ) (hU : 0 < U) (hab : a ≤ b)
    (F : Finset ℕ) (c : ℕ → ℂ) (hpos : ∀ p ∈ F, 0 < p) :
    (∫ s in (-U)..U,
      (((1 - |s| / U : ℝ) : ℂ) *
        (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
        (logPolynomial F c (t + s)) ^ 2))
      =
    ∑ p ∈ F, ∑ r ∈ F,
      c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log (p * r : ℕ) * t) *
        Complex.ofReal (∫ x in a..b, U * LeanLab.Linnik.U1394Fejer.fej (U * (Real.log (p * r : ℕ) - x))) := by
  let H : ℝ → ℂ := fun s => ∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))
  have hHcont : Continuous H := by
    dsimp [H]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  let triU : ℝ → ℂ := fun s => ((1 - |s| / U : ℝ) : ℂ)
  have htri : Continuous triU := by
    dsimp [triU]
    exact Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_abs.div_const U))
  have hterm_cont (p r : ℕ) : Continuous (fun s : ℝ =>
      triU s * H s *
        (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) := by
    have h1 : Continuous (fun s : ℝ => LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have h2 : Continuous (fun s : ℝ => LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact ((htri.mul hHcont).mul
      ((continuous_const.mul h1).mul h2))
  have hpair (p r : ℕ) (hp : p ∈ F) (hr : r ∈ F) :
      (∫ s in (-U)..U,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) =
        c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log (p * r : ℕ) * t) *
          Complex.ofReal (∫ x in a..b, U * LeanLab.Linnik.U1394Fejer.fej (U * (Real.log (p * r : ℕ) - x))) := by
    have hp0 : 0 < p := hpos p hp
    have hr0 : 0 < r := hpos r hr
    let y : ℝ := Real.log (p * r : ℕ)
    have hy : y = Real.log p + Real.log r := by
      dsimp [y]
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hpt : ∀ s : ℝ,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) =
        (c p * c r) * (triU s * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) * H s) := by
      intro s
      dsimp [triU, H, y]
      have hlog : Real.log (p * r : ℕ) = Real.log p + Real.log r := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rw [hlog]
      have hexp : LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)) =
          LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) * LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s) := by
        rw [← LeanLab.PNTPort.LargeSieve.e_add, ← LeanLab.PNTPort.LargeSieve.e_add]
        congr 1
        ring
      calc
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
            (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))
            = ((1 - |s| / U : ℝ) : ℂ) *
                ((∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
                  (c p * c r * (LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))))) := by ring
        _ = ((1 - |s| / U : ℝ) : ℂ) *
                ((∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
                  (c p * c r *
                    (LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) *
                      LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s)))) := by rw [hexp]
        _ = (c p * c r) *
              (((1 - |s| / U : ℝ) : ℂ) *
                LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * t) *
                LeanLab.PNTPort.LargeSieve.e ((Real.log p + Real.log r) * s) *
                (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by ring
    calc
      (∫ s in (-U)..U,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))))
          = ∫ s in (-U)..U,
              (c p * c r) * (triU s * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) * H s) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact hpt s
      _ = (c p * c r) *
            ∫ s in (-U)..U,
              (((1 - |s| / U : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (y * t) * LeanLab.PNTPort.LargeSieve.e (y * s) *
                (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by
            rw [intervalIntegral.integral_const_mul]
      _ = (c p * c r) *
            (LeanLab.PNTPort.LargeSieve.e (y * t) * Complex.ofReal
              (∫ x in a..b, U * LeanLab.Linnik.U1394Fejer.fej (U * (y - x)))) := by
            rw [smooth_pair_x4f9 U a b y t hU hab]
      _ = _ := by
            dsimp [y]
            ring
  have hsum1 :
      (∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) *
          (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) *
          (logPolynomial F c (t + s)) ^ 2)) =
      ∫ s in (-U)..U, ∑ p ∈ F, ∑ r ∈ F,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp [triU, H]
    rw [logPoly_sq_expand_x4f9_p8v3]
    simp only [Finset.mul_sum]
  rw [hsum1]
  rw [intervalIntegral.integral_finsetSum (fun p hp => by
    have hcs : Continuous (fun s : ℝ => ∑ r ∈ F,
        triU s * H s *
          (c p * c r * LeanLab.PNTPort.LargeSieve.e (Real.log p * (t + s)) * LeanLab.PNTPort.LargeSieve.e (Real.log r * (t + s)))) := by
      exact continuous_finsetSum _ fun r hr => hterm_cont p r
    exact hcs.intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [intervalIntegral.integral_finsetSum (fun r hr => (hterm_cont p r).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro r hr
  exact hpair p r hp hr

private theorem logPoly_energy_inj_x4f9_p8v3 {ι : Type*} [DecidableEq ι]
    (Q : Finset ι) (f : ι → ℕ) (hinj : Set.InjOn f Q) (a : ι → ℂ)
    (N : ℕ) (hN : 0 < N) (hf : ∀ x ∈ Q, 1 ≤ f x ∧ f x ≤ N)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R,
      ‖∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)‖ ^ 2) ≤
      2 * (R + N) * (∑ x ∈ Q, ‖a x‖ ^ 2) := by
  classical
  let Mset : Finset ℕ := Q.image f
  let b : ℕ → ℂ := fun m => ∑ x ∈ Q.filter (fun x => f x = m), a x
  have hmaps : ∀ x ∈ Q, f x ∈ Mset := fun x hx => Finset.mem_image_of_mem f hx
  have hpoly (t : ℝ) :
      (∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)) =
        ∑ m ∈ Mset, b m * LeanLab.PNTPort.LargeSieve.e (Real.log m * t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Q) (t := Mset) (g := f) hmaps
      (fun x => a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t))]
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [b]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  have hfib (m : ℕ) : ((Q.filter (fun x => f x = m)).card : ℝ) ≤ 1 := by
    have hcard : (Q.filter (fun x => f x = m)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hxQ := (Finset.mem_filter.mp hx).1
      have hyQ := (Finset.mem_filter.mp hy).1
      have hxeq := (Finset.mem_filter.mp hx).2
      have hyeq := (Finset.mem_filter.mp hy).2
      exact hinj hxQ hyQ (by rw [hxeq, hyeq])
    exact_mod_cast hcard
  have hterm (m : ℕ) : ‖b m‖ ^ 2 ≤
      ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := by
    dsimp [b]
    have h1 : ‖∑ x ∈ Q.filter (fun x => f x = m), a x‖ ≤
        ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ := norm_sum_le _ _
    have h2 : (∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖) ^ 2 ≤
        ((Q.filter (fun x => f x = m)).card : ℝ) *
          ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
        (s := Q.filter (fun x => f x = m)) (f := fun x => ‖a x‖)
    have hsum0 : 0 ≤ ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    calc
      ‖∑ x ∈ Q.filter (fun x => f x = m), a x‖ ^ 2
          ≤ (∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((Q.filter (fun x => f x = m)).card : ℝ) *
          ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := h2
      _ ≤ 1 * ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hfib m) hsum0
      _ = ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2 := one_mul _
  have hsum_le : ∑ m ∈ Mset, ‖b m‖ ^ 2 ≤ ∑ x ∈ Q, ‖a x‖ ^ 2 := by
    have hfiber : (∑ m ∈ Mset, ∑ x ∈ Q.filter (fun x => f x = m), ‖a x‖ ^ 2) =
        ∑ x ∈ Q, ‖a x‖ ^ 2 :=
      Finset.sum_fiberwise_of_maps_to (s := Q) (t := Mset) (g := f) hmaps
        (fun x => ‖a x‖ ^ 2)
    rw [← hfiber]
    exact Finset.sum_le_sum fun m hm => hterm m
  have hbound : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ N := by
    intro m hm
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hm
    exact hf x hxQ
  have hpolyI :
      (∫ t in Set.Icc (-R) R,
        ‖∑ x ∈ Q, a x * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t)‖ ^ 2) =
      ∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [logPolynomial]
    rw [hpoly t]
  rw [hpolyI]
  calc
    (∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2)
        ≤ 2 * (R + N) * (∑ m ∈ Mset, ‖b m‖ ^ 2) :=
          logPoly_energy_Icc_le_x4f9_p8v3 Mset b N hN hbound R hR
    _ ≤ 2 * (R + N) * (∑ x ∈ Q, ‖a x‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsum_le
          positivity

private theorem semiprime_double_sum_eq_x4f9_p8v3 (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) :
    (∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε),
        χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
  classical
  let M : ℝ := Real.sqrt (windowY X ε)
  let z : ℝ := Task506b.z0 X B ε
  let F : Finset ℕ := factorSupport M z
  let Yw : ℝ := windowY X ε
  let S : Finset ℕ := squareWindow Yw
  let Q : Finset (ℕ × ℕ) :=
    (F.product F).filter (fun x => x.1 < x.2 ∧ x.1 * x.2 ∈ S)
  let T : Finset ℕ :=
    S.filter (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε)
  change (∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)) =
    ∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
      χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  have hYw0 : 0 < Yw := lt_of_lt_of_le zero_lt_one hY
  have hPpos : 0 < Real.log X ^ B := lt_of_lt_of_le zero_lt_one hP
  have hP2 : 1 ≤ (Real.log X ^ B) ^ 2 := by nlinarith [hP]
  have hYeq : Task506b.Y X ε = Yw := by simp [Yw, Task506b.Y, windowY]
  have hMpos : 0 < M := by dsimp [M, Yw]; exact Real.sqrt_pos.mpr hYw0
  have hY4pos : 0 < Yw ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYw0 _
  have hY4pos' : 0 < Yw ^ (1 / 4 : ℝ) := hY4pos
  have hsqrtM : Real.sqrt M = Yw ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt (windowY X ε)) = windowY X ε ^ (1 / 4 : ℝ)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hYw0.le]
    norm_num
    simp [Yw]
  have hFprime : ∀ p ∈ F, p.Prime := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.1
  have hFz : ∀ p ∈ F, z ≤ (p : ℝ) := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.2.1
  have hFup : ∀ p ∈ F, (p : ℝ) ≤ M / z := by
    intro p hp
    dsimp [F, factorSupport] at hp
    exact (Finset.mem_filter.mp hp).2.2.2
  have hRHS : (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t))
      = ∑ x ∈ Q, χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    let G : ℕ × ℕ → ℂ := fun x =>
      if x.1 < x.2 ∧ x.1 * x.2 ∈ S then
        χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) else 0
    have hstep1 : (∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t))
        = ∑ p ∈ F, ∑ r ∈ F, G (p, r) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_filter]
    rw [hstep1, ← Finset.sum_product]
    have hfilter : (∑ x ∈ Q,
        χ x.1 * χ x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t))
        = ∑ x ∈ F.product F, G x := by
      rw [show Q = (F.product F).filter (fun x => x.1 < x.2 ∧ x.1 * x.2 ∈ S) from rfl]
      rw [Finset.sum_filter]
    exact hfilter.symm
  rw [hRHS]
  symm
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · intro x hx
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, hlt, hmemS⟩ := hx
    have hp := hFprime x.1 hx1
    have hr := hFprime x.2 hx2
    have hpz := hFz x.1 hx1
    have hpr_z := hFz x.2 hx2
    have hmemS' := hmemS
    simp only [S, squareWindow] at hmemS'
    obtain ⟨hm_range, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmemS'
    have hm_lt_M : (x.1 * x.2 : ℕ) < M := by
      dsimp [M, Yw]; exact hm_hi
    have hpne : x.1 ≠ x.2 := ne_of_lt hlt
    have hnotsq : ¬ IsSquare (x.1 * x.2) := by
      intro hs
      exact hpne ((prime_mul_isSquare_iff_x4f9 hp hr).mp hs)
    have hsqlt : (x.1 : ℝ) ^ 2 < M := by
      have hxpos : (0 : ℝ) < x.1 := by exact_mod_cast hp.pos
      have hxr : (x.1 : ℝ) < x.2 := by exact_mod_cast hlt
      have hprod : (x.1 : ℝ) * (x.2 : ℝ) < M := by
        exact_mod_cast hm_lt_M
      nlinarith [mul_pos hxpos (sub_pos.mpr hxr)]
    have hlt_sqrtM : (x.1 : ℝ) < Real.sqrt M := Real.lt_sqrt_of_sq_lt hsqlt
    have hpY4 : (x.1 : ℝ) < Yw ^ (1 / 4 : ℝ) := by
      rw [← hsqrtM]
      exact hlt_sqrtM
    have hp_pw : x.1 ∈ Task506b.primeWindow X B ε := by
      unfold Task506b.primeWindow
      rw [hYeq]
      refine Finset.mem_filter.mpr ⟨?_, hp, hpz, hpY4⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hpY4)))
    have hp_mem_semi : x.1 * x.2 ∈ Task506b.semiprimes X B ε := by
      unfold Task506b.semiprimes
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hYeq]
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_lt hm_hi)))
      · rwa [hYeq]
      · rwa [hYeq]
      · exact ⟨x.1, hp_pw, x.2, hr, le_of_lt hlt, rfl⟩
    exact Finset.mem_filter.mpr ⟨hmemS, hnotsq, hp_mem_semi⟩
  · intro x hx y hy hxy
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx hy
    obtain ⟨⟨hx1, hx2⟩, hxlt, _⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, hylt, _⟩ := hy
    have hpr := prime_mul_eq_prime_mul_x4f9 (hFprime x.1 hx1) (hFprime x.2 hx2)
      (hFprime y.1 hy1) (hFprime y.2 hy2) hxy
    rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hxlt' := hxlt
      rw [h1, h2] at hxlt'
      omega
  · intro m hm
    simp only [T, Finset.mem_filter] at hm
    obtain ⟨hmS, hnotsq, hmsem⟩ := hm
    have hmSinfo := hmS
    simp only [S, squareWindow] at hmSinfo
    obtain ⟨hm_range, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmSinfo
    unfold Task506b.semiprimes at hmsem
    obtain ⟨_, _, _, p, hpw, r, hr_prime, hpr, hprod⟩ := Finset.mem_filter.mp hmsem
    unfold Task506b.primeWindow at hpw
    rw [hYeq] at hpw
    obtain ⟨_, hp, hpz, hpY4⟩ := Finset.mem_filter.mp hpw
    have hnotsq_pr : ¬ IsSquare (p * r) := by
      rwa [← hprod]
    have hpne : p ≠ r := by
      intro heq
      exact hnotsq_pr ((prime_mul_isSquare_iff_x4f9 hp hr_prime).mpr heq)
    have hprlt : p < r := lt_of_le_of_ne hpr hpne
    have hple : (p : ℝ) ≤ M / z := by
      dsimp [M, z]
      rw [hMdiv]
      dsimp [Yw] at hpY4 ⊢
      calc (p : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) := le_of_lt hpY4
        _ ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 :=
          le_mul_of_one_le_right hY4pos.le hP2
    have hpF : p ∈ F := by
      dsimp [F, factorSupport]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hple), hp, hpz, hple⟩
    have hm_lt_M : (m : ℝ) < M := by
      dsimp [M, Yw]; exact hm_hi
    have hprodR : (m : ℝ) = (p : ℝ) * (r : ℝ) := by
      rw [hprod]
      push_cast
      ring
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr_prime.pos
    have hrz : (z : ℝ) ≤ (r : ℝ) := le_trans hpz (by exact_mod_cast hpr)
    have hr_le : (r : ℝ) ≤ M / z := by
      rw [le_div_iff₀ hzpos]
      have hmul : (r : ℝ) * z ≤ (r : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hpz hrpos.le
      have hcomm : (r : ℝ) * (p : ℝ) = (m : ℝ) := by
        rw [hprodR]; ring
      nlinarith [hmul, hcomm, hm_lt_M]
    have hrF : r ∈ F := by
      dsimp [F, factorSupport]
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hr_le), hr_prime, hrz, hr_le⟩
    refine ⟨(p, r), ?_, ?_⟩
    · simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
      refine ⟨⟨hpF, hrF⟩, hprlt, ?_⟩
      have hmS' : m ∈ S := hmS
      rw [hprod] at hmS'
      exact hmS'
    · exact hprod.symm
  · intro x hx
    simp only [Q, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, _, _⟩ := hx
    have hp := hFprime x.1 hx1
    have hr := hFprime x.2 hx2
    have hchi : χ (x.1 * x.2) = χ x.1 * χ x.2 := dirichlet_nat_mul_x4f9 χ x.1 x.2
    have hcast : ((x.1 * x.2 : ℕ) : ZMod q) = (x.1 : ZMod q) * (x.2 : ZMod q) := by
      push_cast
      ring
    rw [hcast, hchi]

private theorem semiprime_logPolynomial_eq_x4f9_p8v3 (X B ε : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2) :
    logPolynomial (squareWindow (windowY X ε))
      (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)) t
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
  classical
  let S : Finset ℕ := squareWindow (windowY X ε)
  let T : Finset ℕ :=
    S.filter (fun m => ¬ IsSquare m ∧ m ∈ Task506b.semiprimes X B ε)
  have hcoeff : ∀ m ∈ S,
      ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
        = (if m ∈ T then χ m else 0) := by
    intro m hm
    by_cases hsq : IsSquare m
    · have hnotT : m ∉ T := by
        intro hmT
        exact (Finset.mem_filter.mp hmT).2.1 hsq
      simp [hsq, hnotT]
    · by_cases hsem : m ∈ Task506b.semiprimes X B ε
      · have hT : m ∈ T := Finset.mem_filter.mpr ⟨hm, hsq, hsem⟩
        have hw : blockSquareSemiprimeWeight X B ε m = 1 := by
          unfold blockSquareSemiprimeWeight
          simp [hsem]
        simp [hsq, hT, hw]
      · have hnotT : m ∉ T := by
          intro hmT
          exact hsem (Finset.mem_filter.mp hmT).2.2
        have hw : blockSquareSemiprimeWeight X B ε m = 0 := by
          unfold blockSquareSemiprimeWeight
          simp [hsem]
        simp [hsq, hnotT, hw]
  have hsum : logPolynomial S
      (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)) t
      = ∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := by
    unfold logPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    dsimp only
    rw [hcoeff m hm]
  have hfilter : (∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := by
    have hcongr : (∑ m ∈ S, (if m ∈ T then χ m else 0) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
        = ∑ m ∈ S, if m ∈ T then χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      split_ifs <;> ring
    rw [hcongr, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hmT⟩; exact hmT
    · intro hmT
      exact ⟨(Finset.mem_filter.mp hmT).1, hmT⟩
  have hdouble := semiprime_double_sum_eq_x4f9_p8v3 X B ε χ t hP hY hzpos hMdiv
  have hgoal : (∑ m ∈ T, χ m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
      = ∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
    simpa [T, S] using hdouble
  exact hsum.trans (hfilter.trans hgoal)

private lemma continuous_logPolynomial_norm_sq_k7q2_p8v3 (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => logPolynomial S c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact (hc.norm).pow 2

private lemma continuous_smooth_projection_k7q2_p8v3
    {F : Finset ℕ} {c : ℕ → ℂ} {a b U : ℝ}
    (hU : 0 < U) (hab : a ≤ b) :
    Continuous (fun t : ℝ =>
      ∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2) := by
  have hH : Continuous (fun s : ℝ => ∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hcc : Continuous (fun p : ℝ × ℝ => LeanLab.PNTPort.LargeSieve.e (-(p.1 * p.2))) := by
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact hcc
  have hK : Continuous (fun s : ℝ =>
      ((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) := by
    exact (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_abs.div_const U))).mul hH
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hlog : Continuous (fun t : ℝ => logPolynomial F c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hcomp : Continuous (fun p : ℝ × ℝ => logPolynomial F c (p.1 + p.2)) :=
    hlog.comp (continuous_fst.add continuous_snd)
  exact (hK.comp continuous_snd).mul (hcomp.pow 2)

private theorem logPoly_centered_decomp_k7q2_p8v3
    (X B ε : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hP : 1 ≤ Real.log X ^ B) (hY : 1 ≤ windowY X ε)
    (hzpos : 0 < Task506b.z0 X B ε)
    (hMdiv : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2)
    (hχm : χ = 1 → ∀ m : ℕ, χ m = 1) :
    logPolynomial (squareWindow (windowY X ε)) (centeredCoefficient X B ε χ) t =
      (∑ p ∈ factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε),
          ∑ r ∈ (factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)).filter
            (fun r => p < r ∧ p * r ∈ squareWindow (windowY X ε)),
            χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ squareWindow (windowY X ε),
            (((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t))
        else 0) := by
  classical
  let S := squareWindow (windowY X ε)
  let F := factorSupport (Real.sqrt (windowY X ε)) (Task506b.z0 X B ε)
  let A : ℕ → ℂ := fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m
  let Bc : ℕ → ℂ := fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hsem : logPolynomial S (fun m => A m * χ m) t =
      ∑ p ∈ F, ∑ r ∈ F.filter (fun r => p < r ∧ p * r ∈ S),
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) := by
    simpa [S, F, A] using
      (semiprime_logPolynomial_eq_x4f9_p8v3 X B ε χ t hP hY hzpos hMdiv)
  have hsplit : logPolynomial S (centeredCoefficient X B ε χ) t =
      logPolynomial S (fun m => A m * χ m) t -
        (if χ = 1 then logPolynomial S Bc t else 0) := by
    unfold logPolynomial centeredCoefficient
    by_cases h1 : χ = 1
    · have h1m : ∀ m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
        intro m
        rw [← h1]
        exact hχm h1 m
      simp only [h1, if_true, h1m, mul_one]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [A, Bc]
      ring
    · simp only [h1, if_false, sub_zero]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [A]
  have hBc : logPolynomial S Bc t =
      ∑ m ∈ S, Bc m * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t) := rfl
  rw [hsplit, hsem, hBc]

private theorem smooth_projection_interval_le_k7q2_p8v3
    {A B T P64 U a b Cfourth : ℝ} {F : Finset ℕ} {c : ℕ → ℂ}
    (hUpos : 0 < U) (hU1 : 1 ≤ U) (hAB : A ≤ B) (hab : a ≤ b)
    (hwidth : b - a ≤ 1)
    (hTnonneg : 0 ≤ T)
    (hband : Set.Icc (A - U) (B + U) ⊆
      {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T})
    (hfourth : (∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial F c t‖ ^ 4) ≤ Cfourth) :
    (∫ t in A..B,
      ‖∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2‖ ^ 2)
      ≤ (2 + 2 * Real.log U) ^ 2 * Cfourth := by
  classical
  let K : ℝ → ℂ := fun s =>
    ((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))
  let Q : ℝ → ℂ := fun t => (logPolynomial F c t) ^ 2
  have hKcont : Continuous K := by
    dsimp [K]
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const U))
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hcc : Continuous (fun p : ℝ × ℝ => LeanLab.PNTPort.LargeSieve.e (-(p.1 * p.2))) := by
        unfold LeanLab.PNTPort.LargeSieve.e
        fun_prop
      exact hcc
  have hQcont : Continuous Q := by
    dsimp [Q]
    have hlog : Continuous (fun t : ℝ => logPolynomial F c t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact hlog.pow 2
  have hconv := convolution_l2_interval_le_x4f9 (A := A) (B := B) hUpos hAB
    (K := K) (Q := Q) hKcont hQcont
  have hL1 := kernel_l1_le_x4f9 (U := U) (a := a) (b := b) hU1 hab hwidth
  have hL1sq : (∫ s in (-U)..U, ‖K s‖) ^ 2 ≤ (2 + 2 * Real.log U) ^ 2 := by
    have hKnorm : (∫ s in (-U)..U, ‖K s‖) =
        ∫ s in (-U)..U,
          ‖((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))‖ := rfl
    rw [hKnorm]
    have hb : 0 ≤ 2 + 2 * Real.log U := by
      have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
      linarith
    exact pow_le_pow_left₀
      (intervalIntegral.integral_nonneg (by linarith : -U ≤ U) (fun s _ => norm_nonneg _))
      hL1 2
  have hle : A - U ≤ B + U := by linarith
  have hQint : (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2) ≤
      ∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
        ‖logPolynomial F c t‖ ^ 4 := by
    have hQeq : ∀ t : ℝ, ‖Q t‖ ^ 2 = ‖logPolynomial F c t‖ ^ 4 := by
      intro t
      dsimp [Q]
      rw [norm_pow]
      ring
    have hcont4 : Continuous (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4) := by
      have hc : Continuous (fun t : ℝ => logPolynomial F c t) := by
        unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
        fun_prop
      exact (hc.norm).pow 4
    have hband_int : IntegrableOn (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4)
        {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
      have hbig : IntegrableOn (fun t : ℝ => ‖logPolynomial F c t‖ ^ 4)
          (Set.Icc (-(2 * T)) (2 * T)) := hcont4.integrableOn_Icc
      refine hbig.mono_set ?_
      intro t ht
      have habs := abs_le.mp ht.2
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    calc
      (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2)
          = ∫ t in Set.Ioc (A - U) (B + U), ‖logPolynomial F c t‖ ^ 4 := by
            rw [show (fun t : ℝ => ‖Q t‖ ^ 2) = fun t => ‖logPolynomial F c t‖ ^ 4 by
              funext t; exact hQeq t]
            exact intervalIntegral.integral_of_le hle
      _ ≤ ∫ t in {t : ℝ | P64 / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial F c t‖ ^ 4 := by
            apply setIntegral_mono_set hband_int
              (Filter.Eventually.of_forall fun t => by positivity)
            refine Filter.Eventually.of_forall ?_
            intro t ht
            exact hband (Set.Ioc_subset_Icc_self ht)
  have hQnonneg : 0 ≤ ∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun t _ => by positivity)
  have hRHSnonneg : 0 ≤ (2 + 2 * Real.log U) ^ 2 := by positivity
  have hQintC : (∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2) ≤ Cfourth :=
    hQint.trans hfourth
  calc
    (∫ t in A..B,
      ‖∫ s in (-U)..U,
        (((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x)))) *
          (logPolynomial F c (t + s)) ^ 2‖ ^ 2)
        = ∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2 := rfl
    _ ≤ (∫ s in (-U)..U, ‖K s‖) ^ 2 *
          ∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2 := hconv
    _ ≤ (2 + 2 * Real.log U) ^ 2 * Cfourth := by
          exact mul_le_mul hL1sq hQintC hQnonneg hRHSnonneg

private theorem model_weighted_poly_energy_k7q2_p8v3
    (Y T P64 : ℝ) (w : ℕ → ℝ)
    (hY4 : 4 ≤ Real.sqrt Y)
    (hTpos : 0 < T) (hP64pos : 0 < P64) (hP64leT : P64 ≤ T)
    (hTleR : T ≤ Real.sqrt Y)
    (hsmallT : T ≤ (2 / 3) * (((squareWindow Y).min' (squareWindow_nonempty_k7q2 hY4) : ℝ) - 1))
    (hw0 : ∀ m ∈ squareWindow Y, 0 ≤ w m)
    (hw2 : ∀ m ∈ squareWindow Y, w m ≤ 2)
    (hwmono : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → w m ≤ w l) :
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
      ≤ 2 * (66 * Real.sqrt Y) ^ 2 / P64 := by
  classical
  let S := squareWindow Y
  let R := Real.sqrt Y
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hne : S.Nonempty := squareWindow_nonempty_k7q2 hY4
  let a : ℕ := S.min' hne
  let b : ℕ := S.max' hne
  have hS_eq : S = Finset.Icc a b := squareWindow_eq_Icc_k7q2 hY4
  have hS_eq' : squareWindow Y = Finset.Icc a b := by simpa [S] using hS_eq
  have ha_mem : a ∈ S := Finset.min'_mem S hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have hmem_info : ∀ m ∈ S, R / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    intro m hm
    have hm' := hm
    simp only [S, squareWindow, Finset.mem_filter, Finset.mem_range] at hm'
    exact ⟨hm'.2.1, hm'.2.2⟩
  have haR : R / 2 ≤ (a : ℝ) := (hmem_info a ha_mem).1
  have hbR : (b : ℝ) < R := (hmem_info b hb_mem).2
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
    exact_mod_cast h2
  have hab : a ≤ b := Finset.min'_le S b hb_mem
  have hb_lt_2a : b < 2 * a := by
    have hreal : (b : ℝ) < 2 * (a : ℝ) := by linarith
    exact_mod_cast hreal
  have hb_le : b ≤ 2 * a - 1 := by omega
  have hw0I : ∀ m ∈ Finset.Icc a b, 0 ≤ w m := by
    intro m hm
    apply hw0 m
    rw [hS_eq']
    exact hm
  have hw2I : ∀ m ∈ Finset.Icc a b, w m ≤ 2 := by
    intro m hm
    apply hw2 m
    rw [hS_eq']
    exact hm
  have hwmonoI : ∀ m ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, m ≤ l → w m ≤ w l := by
    intro m hm l hl hml
    apply hwmono m _ l _ hml
    · rw [hS_eq']; exact hm
    · rw [hS_eq']; exact hl
  have hbound_pos : ∀ u : ℝ, 0 < u → u ≤ T → 
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)‖ ≤ 66 * R / u := by
    intro u hu huT
    have hsmallu : u ≤ (2 / 3) * ((a : ℝ) - 1) := le_trans huT hsmallT
    have hphase : (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) =
        ∑ m ∈ Finset.Icc a b, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ)) := by
      dsimp [S]
      rw [hS_eq']
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      ring
    rw [hphase]
    by_cases hwhole : b + 2 ≤ 2 * a
    · have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b) (t := u) (w := w)
        ha2 hab hwhole hsmallu hu hw0I hwmonoI hw2I
      refine habel.trans ?_
      have hbRle : (b : ℝ) ≤ R := le_of_lt hbR
      calc
        64 * (b : ℝ) / u ≤ 64 * R / u := by gcongr
        _ ≤ 66 * R / u := by
              have hRu : 0 ≤ R / u := by positivity
              have : (64 : ℝ) * (R / u) ≤ 66 * (R / u) := by nlinarith
              simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
    · have hb_eq : b = 2 * a - 1 := by omega
      have hbpos : 1 ≤ b := by omega
      have hablo : a ≤ b - 1 := by omega
      have hcondlo : (b - 1) + 2 ≤ 2 * a := by omega
      have hw0lo : ∀ m ∈ Finset.Icc a (b - 1), 0 ≤ w m := by
        intro m hm
        apply hw0I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hw2lo : ∀ m ∈ Finset.Icc a (b - 1), w m ≤ 2 := by
        intro m hm
        apply hw2I m
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
          have := (Finset.mem_Icc.mp hm).2; omega⟩
      have hwmonolo : ∀ m ∈ Finset.Icc a (b - 1), ∀ l ∈ Finset.Icc a (b - 1),
          m ≤ l → w m ≤ w l := by
        intro m hm l hl hml
        have hmI := Finset.mem_Icc.mp hm
        have hlI := Finset.mem_Icc.mp hl
        apply hwmonoI m (Finset.mem_Icc.mpr ⟨hmI.1, by omega⟩)
          l (Finset.mem_Icc.mpr ⟨hlI.1, by omega⟩) hml
      have habel := abel_weighted_sum_le_x4f9 (a := a) (b := b - 1) (t := u) (w := w)
        ha2 hablo hcondlo hsmallu hu hw0lo hwmonolo hw2lo
      let term : ℕ → ℂ := fun m => ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (u * Real.log (m : ℝ))
      have hsplit : ∑ m ∈ Finset.Icc a b, term m =
          (∑ m ∈ Finset.Icc a (b - 1), term m) + term b := by
        have hb1 : b - 1 + 1 = b := by omega
        have h := Finset.sum_Icc_succ_top (a := a) (b := b - 1)
          (by omega : a ≤ b - 1 + 1) term
        simpa [hb1] using h
      have hlower : ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ ≤ 64 * ((b - 1 : ℕ) : ℝ) / u := habel
      have htop : ‖term b‖ ≤ 2 := by
        have hwb0 : 0 ≤ w b := hw0 b hb_mem
        have hwb2 : w b ≤ 2 := hw2 b hb_mem
        dsimp [term]
        rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hwb0]
        exact hwb2
      have hsum_norm : ‖∑ m ∈ Finset.Icc a b, term m‖ ≤
          ‖∑ m ∈ Finset.Icc a (b - 1), term m‖ + ‖term b‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      have htop_le : (2 : ℝ) ≤ 2 * R / u := by
        have huR : u ≤ R := le_trans huT hTleR
        rw [le_div_iff₀ hu]
        linarith
      have hlole : 64 * ((b - 1 : ℕ) : ℝ) / u ≤ 64 * R / u := by
        have hb1R : ((b - 1 : ℕ) : ℝ) ≤ R := by
          have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
            rw [Nat.cast_sub hbpos]; norm_num
          linarith
        gcongr
      calc
        ‖∑ m ∈ Finset.Icc a b, term m‖
            ≤ 64 * ((b - 1 : ℕ) : ℝ) / u + 2 := by linarith
        _ ≤ 64 * R / u + 2 * R / u := by linarith
        _ = 66 * R / u := by ring
  have hconj_neg : ∀ u : ℝ,
      (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-u))) =
        starRingEnd ℂ (∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * u)) := by
    intro u
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul, Complex.conj_ofReal]
    congr 2
    rw [show Real.log (m : ℝ) * (-u) = -(Real.log (m : ℝ) * u) by ring,
      LeanLab.PNTPort.LargeSieve.e_neg]
  have hpoint : ∀ t : ℝ, t ≠ 0 → |t| ≤ T →
      ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ≤ 66 * R / |t| := by
    intro t ht0 htT
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have hupos : 0 < -t := by linarith
      have huT : -t ≤ T := by
        have h := htT
        rwa [abs_of_neg htneg] at h
      have hb := hbound_pos (-t) hupos huT
      have heq : ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ =
          ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * (-t))‖ := by
        have hh := congrArg norm (hconj_neg t)
        rw [Complex.norm_conj] at hh
        exact hh.symm
      rw [heq]
      simpa [abs_of_neg htneg] using hb
    · have htT' : t ≤ T := by
        have h := htT
        rwa [abs_of_pos htpos] at h
      have hb := hbound_pos t htpos htT'
      simpa [abs_of_pos htpos] using hb
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2
  have hfcont : Continuous f := by
    have : f = fun t : ℝ => ‖logPolynomial S (fun m => ((w m : ℝ) : ℂ)) t‖ ^ 2 := by
      funext t
      rfl
    rw [this]
    exact continuous_logPolynomial_norm_sq_k7q2_p8v3 S _
  have hfnonneg : ∀ t : ℝ, 0 ≤ f t := fun t => sq_nonneg _
  have hfeven : ∀ t : ℝ, f (-t) = f t := by
    intro t
    dsimp [f]
    rw [hconj_neg t, Complex.norm_conj]
  have hIle := setIntegral_abs_band_le_two_k7q2 hP64pos hP64leT hfcont hfnonneg
  have hIcc_pos_eq : (∫ t in Set.Icc P64 T, f t) = ∫ t in P64..T, f t := by
    rw [intervalIntegral.integral_of_le hP64leT, integral_Icc_eq_integral_Ioc]
  have hpos_int : (∫ t in Set.Icc P64 T, f t) ≤ (66 * R) ^ 2 / P64 := by
    rw [hIcc_pos_eq]
    let g : ℝ → ℝ := fun t => (66 * R) ^ 2 / t ^ 2
    have hgcont : ContinuousOn g (Set.Icc P64 T) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
      exact pow_ne_zero 2 htpos.ne'
    have hfint : IntervalIntegrable f MeasureTheory.volume P64 T :=
      hfcont.intervalIntegrable _ _
    have hgcont' : ContinuousOn g (Set.uIcc P64 T) := by
      rwa [Set.uIcc_of_le hP64leT]
    have hgint : IntervalIntegrable g MeasureTheory.volume P64 T :=
      hgcont'.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hP64leT hfint hgint
      (fun t ht => by
        have htpos : 0 < t := lt_of_lt_of_le hP64pos ht.1
        have htT : t ≤ T := ht.2
        have hpt := hpoint t htpos.ne' (by rw [abs_of_pos htpos]; exact htT)
        dsimp [f, g]
        rw [abs_of_pos htpos] at hpt
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hpt 2
        have hrewrite : (66 * R / t) ^ 2 = (66 * R) ^ 2 / t ^ 2 := by ring
        exact hrewrite ▸ hpow)
    refine hmono.trans ?_
    have hg_eval : (∫ t in P64..T, g t) = (66 * R) ^ 2 * (1 / P64 - 1 / T) := by
      have hg_eq : g = fun t : ℝ => (66 * R) ^ 2 * (1 / t ^ 2) := by
        funext t; dsimp [g]; ring
      rw [hg_eq, intervalIntegral.integral_const_mul,
        interval_integral_inv_sq_x4f9 hP64pos hP64leT]
    rw [hg_eval]
    have hcoef : 0 ≤ (66 * R) ^ 2 := by positivity
    have hsub : (1 / P64 - 1 / T) ≤ 1 / P64 := by
      have : 0 ≤ 1 / T := by positivity
      linarith
    calc
      (66 * R) ^ 2 * (1 / P64 - 1 / T) ≤ (66 * R) ^ 2 * (1 / P64) :=
        mul_le_mul_of_nonneg_left hsub hcoef
      _ = (66 * R) ^ 2 / P64 := by ring
  have hneg_int : (∫ t in Set.Icc (-T) (-P64), f t) ≤ (66 * R) ^ 2 / P64 := by
    have hIcc_eq : (∫ t in Set.Icc (-T) (-P64), f t) = ∫ t in (-T)..(-P64), f t := by
      have hle : -T ≤ -P64 := by linarith
      rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq]
    have hcomp := intervalIntegral.integral_comp_neg (a := P64) (b := T) (f := f)
    have hfun : (fun u : ℝ => f (-u)) = f := funext hfeven
    rw [← hcomp, hfun, ← hIcc_pos_eq]
    exact hpos_int
  calc
    (∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64),
      ‖∑ m ∈ squareWindow Y, ((w m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)‖ ^ 2)
        = ∫ t in (Set.Icc (-T) T \ Set.Icc (-P64) P64), f t := by
          rfl
    _ ≤ (∫ t in Set.Icc P64 T, f t) + (∫ t in Set.Icc (-T) (-P64), f t) := hIle
    _ ≤ (66 * R) ^ 2 / P64 + (66 * R) ^ 2 / P64 := add_le_add hpos_int hneg_int
    _ = 2 * (66 * R) ^ 2 / P64 := by ring

set_option maxHeartbeats 2000000

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_one_width`.
Middle band mean square of the nonprincipal distinct semiprime polynomial from
the prime factor fourth moment: remove the equal-factor diagonal and apply
Fejer product-window smoothing to bound the integral over frequencies between
P to the 64 and the enlarged cutoff `highCutoff Y P * P ^ 2` by Y times P to
the minus 4 for all sufficiently large X. -/
theorem leaf_P09_nonprincipal_middle_from_fourth_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) →
          (∫ t in Icc (-T') T' \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖logPolynomial (squareWindow Y)
              (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2) ≤
            Y * P ^ (-4 : ℤ) := by
  classical
  have hPe : ∀ᶠ X : ℝ in atTop, (1000 : ℝ) ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (1000 : ℝ))
  have hXbig : ∀ᶠ X : ℝ in atTop, (10000 : ℝ) ≤ X :=
    Filter.eventually_ge_atTop (10000 : ℝ)
  have hlog8 : ∀ᶠ X : ℝ in atTop, (8 : ℝ) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (8 : ℝ))
  have hP64Y : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤ (windowY X ε) ^ (1 / 8 : ℝ) := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (64 * B)
      (by norm_num : (0 : ℝ) < 7 / 96)).bound one_pos
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hval : (Real.log X) ^ (64 * B : ℝ) ≤ X ^ (7 / 96 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
      exact h
    have hP64eq : (Real.log X ^ B) ^ (64 : ℕ) = (Real.log X) ^ (64 * B : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, Nat.cast_ofNat, mul_comm B]
    have hpow_le : X ^ (7 / 96 : ℝ) ≤ (windowY X ε) ^ (1 / 8 : ℝ) := by
      rw [windowY, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [hε]
    rw [hP64eq]
    exact hval.trans hpow_le
  have hP64R : ∀ᶠ X : ℝ in atTop,
      (Real.log X ^ B) ^ (64 : ℕ) ≤ Real.sqrt (windowY X ε) / 100000 := by
    have hlittle := (isLittleO_log_rpow_rpow_atTop (64 * B)
      (by norm_num : (0 : ℝ) < 7 / 48)).bound
      (by norm_num : (0 : ℝ) < 1 / 100000)
    filter_upwards [hlittle, hXbig] with X hX hXbigX
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hval : (Real.log X) ^ (64 * B : ℝ) ≤ (1 / 100000) * X ^ (7 / 48 : ℝ) := by
      have h := hX
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
      exact h
    have hP64eq : (Real.log X ^ B) ^ (64 : ℕ) = (Real.log X) ^ (64 * B : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0, Nat.cast_ofNat, mul_comm B]
    have hpow_le : X ^ (7 / 48 : ℝ) ≤ Real.sqrt (windowY X ε) := by
      rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hXpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      nlinarith only [hε]
    rw [hP64eq]
    calc
      (Real.log X) ^ (64 * B : ℝ) ≤ (1 / 100000) * X ^ (7 / 48 : ℝ) := hval
      _ ≤ (1 / 100000) * Real.sqrt (windowY X ε) := by gcongr
      _ = Real.sqrt (windowY X ε) / 100000 := by ring
  filter_upwards [blockSquareWidth_eventually B ε hB hε, hPe, hXbig, hlog8,
    hP64Y, hP64R] with X hbsw hPeX hXbigX hlog8X hP64YX hP64RX
  obtain ⟨hX3, hP4bound, _⟩ := hbsw
  dsimp only
  intro q hq hqP χ hχPrim hfourth
  have hχne : χ ≠ 1 := by
    intro h1
    haveI : NeZero q := ⟨by omega⟩
    have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hprim := (DirichletCharacter.isPrimitive_def χ).mp hχPrim
    have hq1 : q = 1 := by linarith
    omega
  set Y : ℝ := windowY X ε with hYdef
  set P : ℝ := Real.log X ^ B with hPdef
  set T : ℝ := highCutoff Y P * P ^ 2 with hTdef
  set R : ℝ := Real.sqrt Y with hRdef
  set zval : ℝ := Task506b.z0 X B ε with hzdef
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1000 : 1000 ≤ P := by simpa [P] using hPeX
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP2 : 2 ≤ P := by linarith
  have hP4ge2 : (2 : ℝ) ≤ P ^ 4 := by
    have h1 : P ^ 1 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num : (1 : ℕ) ≤ 4)
    rw [pow_one] at h1
    linarith
  have hYeq : Y = X ^ (7 / 12 + ε / 2 : ℝ) := by
    rw [hYdef]
    rfl
  have hYpos : 0 < Y := by
    rw [hYeq]
    exact Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith [hε])
  have hY16 : 16 ≤ Y := by
    have h1 : X ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hYeq]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have hεpos := hε
      nlinarith only [hεpos]
    have h2 : X ^ (1 / 2 : ℝ) = Real.sqrt X := by rw [Real.sqrt_eq_rpow]
    have hsqrt100 : (100 : ℝ) ≤ Real.sqrt X := by
      have h := Real.sqrt_le_sqrt hXbigX
      have h100 : Real.sqrt (10000 : ℝ) = 100 := by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith [h, h100]
    linarith
  have hRpos : 0 < R := by rw [hRdef]; exact Real.sqrt_pos.mpr hYpos
  have hR1 : 1 ≤ R := by rw [hRdef]; exact Real.one_le_sqrt.mpr hY1
  have hR4 : 4 ≤ R := by
    rw [hRdef]
    have h := Real.sqrt_le_sqrt hY16
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h, h16]
  have hRbase : R = Y ^ (1 / 2 : ℝ) := by rw [hRdef, Real.sqrt_eq_rpow]
  have hYquarter_sq : Y ^ (1 / 2 : ℝ) = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    norm_num
  have hR_P4 : R * P ^ 4 = (Y ^ (1 / 4 : ℝ) * P ^ 2) ^ 2 := by
    rw [hRbase, hYquarter_sq]
    ring
  have hTeq : T = Y ^ (3 / 8 : ℝ) * P ^ 4 := by
    rw [hTdef]
    have hbase : highCutoff Y P = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
      unfold highCutoff
      rw [Real.sqrt_eq_rpow]
      have hden : Y ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
      field_simp [hden]
      rw [← Real.rpow_add hYpos]
      norm_num
    rw [hbase]
    ring
  have hTpos : 0 < T := by
    rw [hTeq]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (pow_pos hP0 4)
  have hP64YX : P ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    simpa [P] using hP64YX
  have hP64RX' : P ^ (64 : ℕ) ≤ R / 100000 := by
    simpa [P, R, Y] using hP64RX
  have hP64pos : 0 < P ^ (64 : ℕ) := pow_pos hP0 64
  have hP64leT : P ^ (64 : ℕ) ≤ T := by
    refine le_trans hP64YX ?_
    rw [hTeq]
    have hYpow : Y ^ (1 / 8 : ℝ) ≤ Y ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hP4ge : 1 ≤ P ^ 4 := one_le_pow₀ hP1
    calc
      Y ^ (1 / 8 : ℝ) ≤ Y ^ (3 / 8 : ℝ) := hYpow
      _ = Y ^ (3 / 8 : ℝ) * 1 := by ring
      _ ≤ Y ^ (3 / 8 : ℝ) * P ^ 4 :=
        mul_le_mul_of_nonneg_left hP4ge (Real.rpow_nonneg hYpos.le _)
  have hTleR : T ≤ R := by
    have hP4_le_P64 : P ^ 4 ≤ P ^ (64 : ℕ) :=
      pow_le_pow_right₀ hP1 (by norm_num : 4 ≤ 64)
    have hP4_le_Y8 : P ^ 4 ≤ Y ^ (1 / 8 : ℝ) := le_trans hP4_le_P64 hP64YX
    calc
      T = Y ^ (3 / 8 : ℝ) * P ^ 4 := hTeq
      _ ≤ Y ^ (3 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hP4_le_Y8 (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
      _ = R := by rw [hRdef, Real.sqrt_eq_rpow]
  have hT_le_R1000 : T ≤ R / 1000 := by
    have hP60 : (1000 : ℝ) ≤ P ^ 60 := by
      have h1 : P ^ 1 ≤ P ^ 60 := pow_le_pow_right₀ hP1 (by norm_num : (1 : ℕ) ≤ 60)
      rw [pow_one] at h1
      linarith
    have h1000P4 : 1000 * P ^ 4 ≤ P ^ (64 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right hP60 (pow_pos hP0 4).le
      have heq : P ^ 60 * P ^ 4 = P ^ (64 : ℕ) := by
        rw [← pow_add]
      nlinarith only [h, heq]
    have hP4_le_Y8_div : P ^ 4 ≤ Y ^ (1 / 8 : ℝ) / 1000 := by
      have h1000pos : (0 : ℝ) < 1000 := by norm_num
      rw [le_div_iff₀ h1000pos]
      have hmul : P ^ 4 * 1000 = 1000 * P ^ 4 := by ring
      rw [hmul]
      exact le_trans h1000P4 hP64YX
    calc
      T = Y ^ (3 / 8 : ℝ) * P ^ 4 := hTeq
      _ ≤ Y ^ (3 / 8 : ℝ) * (Y ^ (1 / 8 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hP4_le_Y8_div (Real.rpow_nonneg hYpos.le _)
      _ = (Y ^ (3 / 8 : ℝ) * Y ^ (1 / 8 : ℝ)) / 1000 := by ring
      _ = Y ^ (1 / 2 : ℝ) / 1000 := by rw [← Real.rpow_add hYpos]; norm_num
      _ = R / 1000 := by rw [hRdef, Real.sqrt_eq_rpow]
  have hP8_le_R100000 : P ^ 8 ≤ R / 100000 := by
    have hP8_le_P64 : P ^ 8 ≤ P ^ (64 : ℕ) :=
      pow_le_pow_right₀ hP1 (by norm_num : 8 ≤ 64)
    exact le_trans hP8_le_P64 hP64RX'
  set U : ℝ := P ^ (32 : ℕ) with hUdef
  have hUpos : 0 < U := pow_pos hP0 32
  have hU1 : 1 ≤ U := one_le_pow₀ hP1
  have hU2 : 2 ≤ U := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 32
    norm_num at h
    rw [hUdef]
    linarith
  have hP64eq_UU : P ^ (64 : ℕ) = U * U := by rw [hUdef]; ring
  have hU_le_half : U ≤ P ^ (64 : ℕ) / 2 := by
    rw [hP64eq_UU]
    nlinarith only [hU2]
  have hU_le_T : U ≤ T := by linarith [hU_le_half, hP64leT, hTpos]
  set N : ℕ := ⌊R * P ^ 4⌋₊ with hNdef
  have hRP4ge : R + 2 ≤ R * P ^ 4 := by
    have h1 : R * 2 ≤ R * P ^ 4 := mul_le_mul_of_nonneg_left hP4ge2 hRpos.le
    linarith
  have hRN : R + 1 ≤ (N : ℝ) := by
    have hlt : R * P ^ 4 < (N : ℝ) + 1 := Nat.lt_floor_add_one (R * P ^ 4)
    linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith [hRN, hR4]
    exact_mod_cast this
  have hN_le_RP4 : (N : ℝ) ≤ R * P ^ 4 :=
    Nat.floor_le (by positivity)
  have hcardIccN : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]; omega
  have hP4Y : P ^ 4 ≤ Y ^ (1 / 20 : ℝ) := by simpa [P, Y] using hP4bound
  have hlogP4le : 4 * Real.log P ≤ (1 / 20 : ℝ) * Real.log Y := by
    have h := Real.log_le_log (pow_pos hP0 4) hP4Y
    rw [Real.log_pow, Real.log_rpow hYpos] at h
    simpa [mul_comm] using h
  have hlogY_eq : Real.log Y = (7 / 12 + ε / 2) * Real.log X := by
    rw [hYeq, Real.log_rpow hXpos]
  have hlogY_ge : (14 / 3 : ℝ) ≤ Real.log Y := by
    rw [hlogY_eq]
    have hεpos := hε
    nlinarith only [hlog8X, hεpos]
  have hlogz_eq : Real.log zval = (1 / 4 : ℝ) * Real.log Y - 2 * Real.log P := by
    have hz_eq : zval = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      rw [hzdef, hYdef, hPdef]
      unfold Task506b.z0 Task506b.Y windowY
      rfl
    rw [hz_eq]
    have hYqne : Y ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    have hPzne : P ^ (-2 : ℤ) ≠ 0 := (zpow_pos hP0 (-2)).ne'
    rw [Real.log_mul hYqne hPzne, Real.log_rpow hYpos, Real.log_zpow]
    norm_num
    ring
  have hlogz_ge1 : 1 ≤ Real.log zval := by
    have h2LP : 2 * Real.log P ≤ (1 / 40 : ℝ) * Real.log Y := by linarith [hlogP4le]
    have h9 : (1 : ℝ) ≤ (9 / 40 : ℝ) * Real.log Y := by nlinarith only [hlogY_ge]
    have hval : (9 / 40 : ℝ) * Real.log Y ≤ Real.log zval := by
      rw [hlogz_eq]; linarith
    linarith
  have hz_eq : zval = Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [hzdef, hYdef, hPdef]
    unfold Task506b.z0 Task506b.Y windowY
    rfl
  have hzpos : 0 < zval := by
    rw [hz_eq]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hP0 (-2))
  have hzexp : Real.exp 1 ≤ zval := by
    have h := Real.exp_le_exp.mpr hlogz_ge1
    rwa [Real.exp_log hzpos] at h
  have hRz : R / zval = Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    rw [hRbase, hYquarter_sq, hz_eq]
    have hYqpos : Y ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    have hP2ne : P ^ 2 ≠ 0 := pow_ne_zero 2 hP0.ne'
    have hPzval : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [hPzval]
    field_simp [hYqpos, hP2ne]
  have hMdiv' : Real.sqrt (windowY X ε) / Task506b.z0 X B ε =
      windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ 2 := by
    have hRw : Real.sqrt (windowY X ε) = R := by rw [hRdef]
    rw [hRw]
    have hzz : Task506b.z0 X B ε = zval := by rw [hzdef]
    rw [hzz, hRz]
  have hz_sq : zval ^ 2 = R / P ^ 4 := by
    have hYsq : (Y ^ (1 / 4 : ℝ)) ^ 2 = R := by
      rw [hRbase, ← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    have hPneg : (P ^ (-2 : ℤ)) ^ 2 = (P ^ 4)⁻¹ := by
      have hval : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
      rw [hval, ← inv_pow]
      congr 1
      ring
    rw [hz_eq, mul_pow, hYsq, hPneg]
    rw [div_eq_mul_inv]
  have hχm : χ = 1 → ∀ m : ℕ, χ m = 1 := by
    intro h1 m
    haveI : NeZero q := ⟨by omega⟩
    have hq1 : q = 1 := by
      have hcond := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
      have hprim := (DirichletCharacter.isPrimitive_def χ).mp hχPrim
      linarith
    subst q
    have hχone : χ = 1 := DirichletCharacter.level_one χ
    rw [hχone]
    exact MulChar.one_apply (isUnit_of_subsingleton ((m : ℕ) : ZMod 1))
  let Sset : Finset ℕ := squareWindow Y
  let Fset : Finset ℕ := factorSupport R zval
  have hFp : ∀ p ∈ Fset, p.Prime := by
    intro p hp
    have hp' := hp
    simp only [Fset, factorSupport, Finset.mem_filter] at hp'
    exact hp'.2.1
  have hF_data : ∀ p ∈ Fset, p.Prime ∧ zval ≤ (p : ℝ) ∧ (p : ℝ) ≤ R / zval := by
    intro p hp
    have hp' := hp
    simp only [Fset, factorSupport, Finset.mem_filter] at hp'
    exact ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
  have hFprod_bound : ∀ p ∈ Fset, (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    intro p hp
    have h := (hF_data p hp).2.2
    rwa [hRz] at h
  have hFpos : ∀ p ∈ Fset, 0 < p := fun p hp => (hFp p hp).pos
  have hF_goods : ∀ p ∈ Fset, ∀ r ∈ Fset, 1 ≤ p * r ∧ p * r ≤ N := by
    intro p hp r hr
    have hppos : 0 < p := hFpos p hp
    have hrpos : 0 < r := hFpos r hr
    have hlow : 1 ≤ p * r := by
      have : 0 < p * r := Nat.mul_pos hppos hrpos
      omega
    have hple := hFprod_bound p hp
    have hrle := hFprod_bound r hr
    have hprod_real : ((p * r : ℕ) : ℝ) ≤ R * P ^ 4 := by
      rw [Nat.cast_mul]
      calc
        (p : ℝ) * (r : ℝ) ≤ (Y ^ (1 / 4 : ℝ) * P ^ 2) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
          mul_le_mul hple hrle (by positivity) (by positivity)
        _ = R * P ^ 4 := by rw [hR_P4]; ring
    have hup : p * r ≤ N := Nat.le_floor hprod_real
    exact ⟨hlow, hup⟩
  have hFcard : (Fset.card : ℝ) ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    have hsub : Fset ⊆ Finset.range (⌊R / zval⌋₊ + 1) := by
      intro p hp
      have hp' := hp
      simp only [Fset, factorSupport, Finset.mem_filter] at hp'
      exact hp'.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hfloor : (⌊R / zval⌋₊ : ℝ) ≤ R / zval :=
      Nat.floor_le (div_nonneg hRpos.le hzpos.le)
    have hcast : (Fset.card : ℝ) ≤ (⌊R / zval⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    rw [hRz] at hfloor
    have hgeom : 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
      have hYq1 : 1 ≤ Y ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
      have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 :=
          mul_le_mul hYq1 hP21 (by norm_num) (le_trans zero_le_one hYq1)
    rw [hRz] at hcast
    linarith only [hcast, hfloor, hgeom]
  have hne : (squareWindow Y).Nonempty := squareWindow_nonempty_k7q2 hR4
  set a : ℕ := (squareWindow Y).min' hne with hadef
  set b : ℕ := (squareWindow Y).max' hne with hbdef
  have hS_eq' : squareWindow Y = Finset.Icc a b := by
    have h := squareWindow_eq_Icc_k7q2 hR4
    simpa [a, b] using h
  have ha_mem : a ∈ squareWindow Y := by
    have h : a = (squareWindow Y).min' hne := by rw [hadef]
    -- actually hadef : a = min'
    rw [hadef]
    exact Finset.min'_mem (squareWindow Y) hne
  have hb_mem : b ∈ squareWindow Y := by
    rw [hbdef]
    exact Finset.max'_mem (squareWindow Y) hne
  have ha_ge_half : R / 2 ≤ (a : ℝ) := by
    have h := ha_mem
    simp only [squareWindow, Finset.mem_filter] at h
    simpa [← hRdef] using h.2.1
  have ha2 : 2 ≤ a := by
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by linarith [ha_ge_half, hR4]
    exact_mod_cast h2
  have hba : a ≤ b := by
    rw [hadef, hbdef]
    exact Finset.min'_le (squareWindow Y) b (Finset.max'_mem _ _)
  have hsmallT : T ≤ (2 / 3) * ((a : ℝ) - 1) := by
    have hmin_ge : R / 2 ≤ (a : ℝ) := ha_ge_half
    have h1 : R / 4 ≤ (a : ℝ) - 1 := by nlinarith only [hR4, hmin_ge]
    have h2 : (2 / 3) * (R / 4) ≤ (2 / 3) * ((a : ℝ) - 1) := by nlinarith only [h1]
    nlinarith only [hT_le_R1000, hR4, h2]
  have hza : zval ^ 2 ≤ (a : ℝ) := by
    rw [hz_sq]
    have hdiv : R / P ^ 4 ≤ R / 2 := by
      rw [div_le_div_iff₀ (pow_pos hP0 4) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hP4ge2, hRpos]
    linarith [hdiv, ha_ge_half]
  have hlb : Real.log (b : ℝ) ≤ (5 / 2) * Real.log zval := by
    have hb_lt_Rreal : (b : ℝ) < R := by
      have h := hb_mem
      simp only [squareWindow, Finset.mem_filter] at h
      simpa [← hRdef] using h.2.2
    have hbpos : 0 < (b : ℝ) := by
      have : 2 ≤ b := le_trans ha2 hba
      exact_mod_cast (by omega : 0 < b)
    have hlogb_le : Real.log (b : ℝ) ≤ Real.log R := Real.log_le_log hbpos (le_of_lt hb_lt_Rreal)
    have hlogR_eq : Real.log R = (1 / 2 : ℝ) * Real.log Y := by
      rw [hRbase, Real.log_rpow hYpos]
    have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg hY1
    have hkey : Real.log R ≤ (5 / 2) * Real.log zval := by
      rw [hlogR_eq, hlogz_eq]
      linarith [hlogP4le, hlogY_nonneg]
    exact le_trans hlogb_le hkey
  let wfun : ℕ → ℝ := fun m => f2Weight zval (m : ℝ) - 1 / Real.log (m : ℝ)
  have hwprops := model_weight_props_k7q2 (z0 := zval) (a := a) (b := b) hzexp ha2 hza hlb
  have hw0S : ∀ m ∈ squareWindow Y, 0 ≤ wfun m := by
    intro m hm
    apply hwprops.1 m
    simpa [hS_eq'] using hm
  have hw2S : ∀ m ∈ squareWindow Y, wfun m ≤ 2 := by
    intro m hm
    apply hwprops.2.1 m
    simpa [hS_eq'] using hm
  have hwmonoS : ∀ m ∈ squareWindow Y, ∀ l ∈ squareWindow Y, m ≤ l → wfun m ≤ wfun l := by
    intro m hm l hl hml
    apply hwprops.2.2 m _ l _ hml
    · simpa [hS_eq'] using hm
    · simpa [hS_eq'] using hl
  have hModel_bound := model_weighted_poly_energy_k7q2_p8v3 Y T (P ^ (64 : ℕ)) wfun
    hR4 hTpos hP64pos hP64leT hTleR hsmallT hw0S hw2S hwmonoS
  have hhab_ab : Real.log (R / 2) < Real.log R := by
    have hR2pos : 0 < R / 2 := by linarith
    exact Real.log_lt_log hR2pos (by linarith)
  have hwidth_ab : Real.log R - Real.log (R / 2) ≤ 1 := by
    have hR2pos : 0 < R / 2 := by linarith
    have hdiv : Real.log R - Real.log (R / 2) = Real.log 2 := by
      rw [← Real.log_div hRpos.ne' hR2pos.ne']
      congr 1
      field_simp [hRpos.ne']
    rw [hdiv]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hdecomp_t : ∀ t : ℝ, centeredSpectrum X B ε χ t =
      ‖(∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
        else 0)‖ ^ 2 := by
    intro t
    have hP1' : 1 ≤ Real.log X ^ B := by simpa [P] using hP1
    have hY1' : 1 ≤ windowY X ε := by simpa [Y] using hY1
    have hzpos' : 0 < Task506b.z0 X B ε := by simpa [zval] using hzpos
    have hL := logPoly_centered_decomp_k7q2_p8v3 X B ε χ t hP1' hY1' hzpos' hMdiv' hχm
    have hL' : logPolynomial (squareWindow (windowY X ε)) (centeredCoefficient X B ε χ) t =
        (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
          χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) -
        (if χ = 1 then
          ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
        else 0) := by
      simpa [Fset, Sset, wfun, zval, R, Y, P] using hL
    unfold centeredSpectrum
    rw [hL']
  let Wfun : ℝ → ℝ := fun y =>
    ∫ x in Real.log (R / 2)..Real.log R, U * LeanLab.Linnik.U1394Fejer.fej (U * (y - x))
  let Kfun : ℝ → ℂ := fun s =>
    ((1 - |s| / U : ℝ) : ℂ) *
      (∫ x in Real.log (R / 2)..Real.log R, LeanLab.PNTPort.LargeSieve.e (-(s * x)))
  let Fsm : ℝ → ℂ := fun t =>
    ∫ s in (-U)..U, Kfun s * (logPolynomial Fset (fun p => χ p) (t + s)) ^ 2
  let Rfun : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
      (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  let Usm : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
      (χ p * χ r * ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ)) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  let Dsm : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, (χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)) *
      LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)
  let Mfun : ℝ → ℂ := fun t =>
    ∑ m ∈ Sset, ((wfun m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log (m : ℝ) * t)
  let Efun : ℝ → ℂ := fun t =>
    ∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
      (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
        (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
        LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)
  have hWprop : ∀ y : ℝ, 0 ≤ Wfun y ∧ Wfun y ≤ 1 := by
    intro y
    have h := W_approx_x4f9 U (Real.log (R / 2)) (Real.log R) y hU1 hhab_ab hwidth_ab
    exact ⟨by simpa [Wfun] using h.1, by simpa [Wfun] using h.2.1⟩
  have hFsm_smooth : ∀ t : ℝ, Fsm t =
      ∑ p ∈ Fset, ∑ r ∈ Fset,
        χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) *
          ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro t
    have h := smooth_square_expand_x4f9_p8v3 (U := U) (a := Real.log (R / 2)) (b := Real.log R)
      (t := t) hUpos (le_of_lt hhab_ab) Fset (fun p => χ p) hFpos
    simpa [Fsm, Kfun, Wfun] using h
  have hFsm_split : ∀ t : ℝ, Fsm t = Dsm t + 2 * Usm t := by
    intro t
    let g : ℕ → ℕ → ℂ := fun p r =>
      χ p * χ r * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) *
        ((Wfun (Real.log ((p * r : ℕ) : ℝ)) : ℝ) : ℂ)
    have hsym : ∀ p ∈ Fset, ∀ r ∈ Fset, g p r = g r p := by
      intro p hp r hr
      dsimp [g]
      have hpr : ((p * r : ℕ) : ℝ) = ((r * p : ℕ) : ℝ) := by rw [Nat.mul_comm]
      rw [hpr]
      ring
    have h := double_sum_split_k7q2 Fset g hsym
    have hL : Fsm t = ∑ p ∈ Fset, ∑ r ∈ Fset, g p r := by
      simpa [g] using hFsm_smooth t
    rw [hL]
    have hg : (∑ p ∈ Fset, g p p) = Dsm t := by
      dsimp [Dsm, g]; apply Finset.sum_congr rfl; intro p hp; ring
    have hu : (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r), g p r) = Usm t := by
      dsimp [Usm, g]; apply Finset.sum_congr rfl; intro p hp
      apply Finset.sum_congr rfl; intro r hr; ring
    rw [h, hg, hu]
  have hUR : ∀ t : ℝ, Usm t - Rfun t = Efun t := by
    intro t
    have hinnerR : ∀ p : ℕ,
        (∑ r ∈ Fset.filter (fun r => p < r ∧ p * r ∈ Sset),
            (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) =
        ∑ r ∈ Fset.filter (fun r => p < r),
            (if p * r ∈ Sset then
              (χ p * χ r) * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) else 0) := by
      intro p
      have hfilt : Fset.filter (fun r => p < r ∧ p * r ∈ Sset) =
          (Fset.filter (fun r => p < r)).filter (fun r => p * r ∈ Sset) := by
        ext r; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
    dsimp [Usm, Rfun, Efun]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hinnerR p, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hmem : p * r ∈ Sset
    · simp only [if_pos hmem]
      push_cast
      ring
    · simp only [if_neg hmem]
      push_cast
      ring
  have h2R : ∀ t : ℝ, 2 * Rfun t = Fsm t - Dsm t - 2 * Efun t := by
    intro t
    have hs := hFsm_split t
    have hu := hUR t
    calc
      2 * Rfun t = 2 * (Usm t - Efun t) := by
        rw [show Rfun t = Usm t - Efun t by rw [← hu]; ring]
      _ = 2 * Usm t - 2 * Efun t := by ring
      _ = (Fsm t - Dsm t) - 2 * Efun t := by rw [hs]; ring
  have hfourth' : (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
      ‖logPolynomial Fset (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
    simpa [Fset, zval, R] using hfourth
  have hFsm_cont : Continuous Fsm := by
    have h := continuous_smooth_projection_k7q2_p8v3 (F := Fset) (c := fun p => χ p)
      (a := Real.log (R / 2)) (b := Real.log R) (U := U) hUpos (le_of_lt hhab_ab)
    simpa [Fsm, Kfun] using h
  have hDsm_cont : Continuous Dsm := by
    dsimp [Dsm]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hEfun_cont : Continuous Efun := by
    dsimp [Efun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hRfun_cont : Continuous Rfun := by
    dsimp [Rfun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hMfun_cont : Continuous Mfun := by
    have h := continuous_logPolynomial_norm_sq_k7q2_p8v3 Sset (fun m => ((wfun m : ℝ) : ℂ))
    have heq : Mfun = fun t => logPolynomial Sset (fun m => ((wfun m : ℝ) : ℂ)) t := by
      funext t; rfl
    -- only need continuity of Mfun itself, easier:
    dsimp [Mfun]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hcent_cont : Continuous (fun t : ℝ => centeredSpectrum X B ε χ t) := by
    have h := continuous_logPolynomial_norm_sq_k7q2_p8v3 (squareWindow (windowY X ε))
      (centeredCoefficient X B ε χ)
    simpa [centeredSpectrum] using h
  let Iset : Set ℝ := Set.Icc (-T) T \ Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hI_meas : MeasurableSet Iset := measurableSet_Icc.diff measurableSet_Icc
  have hI_sub : Iset ⊆ Set.Icc (-T) T := Set.diff_subset
  have hband_pos : Set.Icc (P ^ (64 : ℕ) - U) (T + U) ⊆
      {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have htpos : 0 < t := by linarith [ht1, hU_le_half, hP64pos]
    have htabs : |t| = t := abs_of_pos htpos
    refine ⟨?_, ?_⟩
    · rw [htabs]; linarith [ht1, hU_le_half]
    · rw [htabs]; linarith [ht2, hU_le_T]
  have hband_neg : Set.Icc (-T - U) (-(P ^ (64 : ℕ)) + U) ⊆
      {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
    have htneg : t < 0 := by linarith [ht2, hU_le_half, hP64pos]
    have htabs : |t| = -t := abs_of_neg htneg
    refine ⟨?_, ?_⟩
    · rw [htabs]; linarith [ht2, hU_le_half]
    · rw [htabs]; linarith [ht1, hU_le_T]
  have hFpos_int := smooth_projection_interval_le_k7q2_p8v3
    (A := P ^ (64 : ℕ)) (B := T) (T := T) (P64 := P ^ (64 : ℕ)) (U := U)
    (a := Real.log (R / 2)) (b := Real.log R)
    (Cfourth := Y * P ^ (-12 : ℤ)) (F := Fset) (c := fun p => χ p)
    hUpos hU1 hP64leT (le_of_lt hhab_ab) hwidth_ab hTpos.le hband_pos hfourth'
  have hFneg_int := smooth_projection_interval_le_k7q2_p8v3
    (A := -T) (B := -(P ^ (64 : ℕ))) (T := T) (P64 := P ^ (64 : ℕ)) (U := U)
    (a := Real.log (R / 2)) (b := Real.log R)
    (Cfourth := Y * P ^ (-12 : ℤ)) (F := Fset) (c := fun p => χ p)
    hUpos hU1 (by linarith) (le_of_lt hhab_ab) hwidth_ab hTpos.le hband_neg hfourth'
  have hIcc_pos_F : (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) =
      ∫ t in (P ^ (64 : ℕ))..T, ‖Fsm t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hP64leT, integral_Icc_eq_integral_Ioc]
  have hIcc_neg_F : (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) =
      ∫ t in (-T)..(-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2 := by
    have hle : -T ≤ -(P ^ (64 : ℕ)) := by linarith only [hP64leT]
    rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
  have hFposSet : (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) ≤
      (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) := by
    rw [hIcc_pos_F]
    simpa only [Fsm, Kfun] using hFpos_int
  have hFnegSet : (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) ≤
      (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) := by
    rw [hIcc_neg_F]
    simpa only [Fsm, Kfun] using hFneg_int
  have hFf_cont : Continuous (fun t : ℝ => ‖Fsm t‖ ^ 2) := (hFsm_cont.norm).pow 2
  have hFsm_I_le := setIntegral_abs_band_le_two_k7q2 hP64pos hP64leT hFf_cont
    (fun t => sq_nonneg _)
  let AF : ℝ := 2 * ((2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)))
  have hFsm_I : (∫ t in Iset, ‖Fsm t‖ ^ 2) ≤ AF := by
    calc
      (∫ t in Iset, ‖Fsm t‖ ^ 2)
          ≤ (∫ t in Set.Icc (P ^ (64 : ℕ)) T, ‖Fsm t‖ ^ 2) +
            (∫ t in Set.Icc (-T) (-(P ^ (64 : ℕ))), ‖Fsm t‖ ^ 2) := hFsm_I_le
      _ ≤ (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) +
            (2 + 2 * Real.log U) ^ 2 * (Y * P ^ (-12 : ℤ)) :=
          add_le_add hFposSet hFnegSet
      _ = AF := by dsimp [AF]; ring
  have hD_coeff_norm : ∀ p ∈ Fset,
      ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2 ≤ 1 := by
    intro p hp
    have hχp : ‖χ p‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hWp : |Wfun (Real.log ((p * p : ℕ) : ℝ))| ≤ 1 := by
      have hw := hWprop (Real.log ((p * p : ℕ) : ℝ))
      rw [abs_of_nonneg hw.1]
      exact hw.2
    have hnorm : ‖χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)‖ =
        ‖χ p‖ * ‖χ p‖ * |Wfun (Real.log ((p * p : ℕ) : ℝ))| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hprod : ‖χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hnorm]
      have hχ2 : ‖χ p‖ * ‖χ p‖ ≤ 1 := by
        have h := mul_le_mul hχp hχp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using h
      calc
        ‖χ p‖ * ‖χ p‖ * |Wfun (Real.log ((p * p : ℕ) : ℝ))|
            ≤ 1 * 1 := mul_le_mul hχ2 hWp (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    nlinarith only [hprod, norm_nonneg (χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))]
  have hD_A : (∑ p ∈ Fset,
      ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2)
      ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := by
    calc
      (∑ p ∈ Fset,
        ‖(χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ))‖ ^ 2)
          ≤ ∑ p ∈ Fset, (1 : ℝ) := Finset.sum_le_sum hD_coeff_norm
      _ = (Fset.card : ℝ) := by simp
      _ ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hFcard
  have hD_int_Icc : (∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2) ≤
      8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
    let aD : ℕ → ℂ := fun p =>
      χ p * χ p * ((Wfun (Real.log ((p * p : ℕ) : ℝ)) : ℝ) : ℂ)
    have hinjD : Set.InjOn (fun p : ℕ => p * p) (Fset : Set ℕ) := by
      intro x hx y hy hxy
      have hxy2 : x ^ 2 = y ^ 2 := by simpa [pow_two] using hxy
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hxy2
    have hfD : ∀ p ∈ Fset, 1 ≤ p * p ∧ p * p ≤ N := by
      intro p hp
      exact hF_goods p hp p hp
    have henergy := logPoly_energy_inj_x4f9_p8v3 Fset (fun p => p * p) hinjD aD N hNpos hfD T hTpos.le
    have hDsm_eq : ∀ t : ℝ, Dsm t =
        ∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t) := by
      intro t
      dsimp [Dsm, aD]
    have hIntEq :
        (∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2) =
        ∫ t in Set.Icc (-T) T,
          ‖∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
    rw [hIntEq]
    have hTleN : T ≤ (N : ℝ) := by linarith [hP64leT, hRN, hTleR]
    have hfac : 2 * (T + (N : ℝ)) ≤ 4 * (N : ℝ) := by linarith
    have hfac_nonneg : 0 ≤ 2 * (T + (N : ℝ)) := by linarith [hTpos, hRN, hR4]
    have hsumA : (∑ p ∈ Fset, ‖aD p‖ ^ 2) ≤ 2 * (Y ^ (1 / 4 : ℝ) * P ^ 2) := hD_A
    calc
      (∫ t in Set.Icc (-T) T,
          ‖∑ p ∈ Fset, aD p * LeanLab.PNTPort.LargeSieve.e (Real.log ((p * p : ℕ) : ℝ) * t)‖ ^ 2)
          ≤ 2 * (T + (N : ℝ)) * (∑ p ∈ Fset, ‖aD p‖ ^ 2) := henergy
      _ ≤ 4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := by
          apply mul_le_mul hfac hsumA (by positivity) (by positivity)
      _ = 4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := rfl
      _ ≤ 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
          have hNle := hN_le_RP4
          have hR4pos : 0 ≤ R := hRpos.le
          have hYqpos : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hYpos.le _
          have hP6pos : 0 ≤ P ^ 6 := pow_nonneg hP0.le 6
          calc
            4 * (N : ℝ) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2))
                ≤ 4 * (R * P ^ 4) * (2 * (Y ^ (1 / 4 : ℝ) * P ^ 2)) := by gcongr
            _ = 8 * (R * Y ^ (1 / 4 : ℝ)) * P ^ 6 := by ring
            _ = 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
                congr 2
                rw [hRbase, ← Real.rpow_add hYpos]
                norm_num
  have hDsm_I : (∫ t in Iset, ‖Dsm t‖ ^ 2) ≤ 8 * Y ^ (3 / 4 : ℝ) * P ^ 6 := by
    have hcont : Continuous (fun t : ℝ => ‖Dsm t‖ ^ 2) := (hDsm_cont.norm).pow 2
    have hIntIcc : IntegrableOn (fun t : ℝ => ‖Dsm t‖ ^ 2) (Set.Icc (-T) T) :=
      hcont.integrableOn_Icc
    have hle : (∫ t in Iset, ‖Dsm t‖ ^ 2) ≤ ∫ t in Set.Icc (-T) T, ‖Dsm t‖ ^ 2 :=
      setIntegral_mono_set hIntIcc
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall fun t ht => hI_sub ht)
    exact hle.trans hD_int_Icc
  let Qlt : Finset (ℕ × ℕ) := (Fset.product Fset).filter (fun x => x.1 < x.2)
  let aE : ℕ × ℕ → ℂ := fun x =>
    χ x.1 * χ x.2 * (((Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
      (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)
  have hinjE : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (Qlt : Set (ℕ × ℕ)) := by
    simpa [Qlt] using pair_prod_injOn_x4f9 hFp
  have hfE : ∀ x ∈ Qlt, 1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ N := by
    intro x hx
    have hx' := hx
    simp only [Qlt, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx'
    exact hF_goods x.1 hx'.1.1 x.2 hx'.1.2
  have hEpoly : ∀ t : ℝ, Efun t =
      ∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) := by
    intro t
    dsimp [Efun, Qlt, aE]
    have h1 : (∑ p ∈ Fset, ∑ r ∈ Fset.filter (fun r => p < r),
        (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
          (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t)) =
        ∑ p ∈ Fset, ∑ r ∈ Fset, if p < r then
          (χ p * χ r * (((Wfun (Real.log ((p * r : ℕ) : ℝ)) -
            (if p * r ∈ Sset then (1 : ℝ) else 0)) : ℝ) : ℂ)) *
            LeanLab.PNTPort.LargeSieve.e (Real.log ((p * r : ℕ) : ℝ) * t) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_filter]
    rw [h1]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
  have hdelta_Icc : (∑ m ∈ Finset.Icc 1 N,
      (if ((m : ℝ) = R) then (1 : ℝ) else 0) ^ 2) ≤ 1 := by
    have hsq : ∀ m : ℕ, (if ((m : ℝ) = R) then (1 : ℝ) else 0) ^ 2 =
        if ((m : ℝ) = R) then (1 : ℝ) else 0 := by
      intro m; split_ifs <;> norm_num
    simp_rw [hsq]
    have hrewrite : (∑ m ∈ Finset.Icc 1 N, if ((m : ℝ) = R) then (1 : ℝ) else 0) =
        (((Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℝ) = R))).card : ℝ) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrewrite]
    have hcard1 : ((Finset.Icc 1 N).filter (fun m : ℕ => ((m : ℝ) = R))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' : ((x : ℝ) = R) := (Finset.mem_filter.mp hx).2
      have hy' : ((y : ℝ) = R) := (Finset.mem_filter.mp hy).2
      have : (x : ℝ) = (y : ℝ) := by rw [hx', hy']
      exact_mod_cast this
    exact_mod_cast hcard1
  have hAE : (∑ x ∈ Qlt, ‖aE x‖ ^ 2) ≤
      128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2 := by
    let closedErr : ℕ → ℝ := fun m =>
      Wfun (Real.log (m : ℝ)) -
        (if Real.log (R / 2) ≤ Real.log (m : ℝ) ∧
            Real.log (m : ℝ) ≤ Real.log R then (1 : ℝ) else 0)
    let delta : ℕ → ℝ := fun m => if ((m : ℝ) = R) then (1 : ℝ) else 0
    have hcoeff_le : ∀ x ∈ Qlt, ‖aE x‖ ^ 2 ≤
        2 * (closedErr (x.1 * x.2)) ^ 2 + 2 * (delta (x.1 * x.2)) ^ 2 := by
      intro x hx
      have hxgood := hfE x hx
      have hm1 : 1 ≤ x.1 * x.2 := hxgood.1
      have hχp : ‖χ x.1‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hχr : ‖χ x.2‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hind := squareWindow_indicator_closed_k7q2 hR1 (m := x.1 * x.2) hm1
      have hreal : Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
          (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0) =
          closedErr (x.1 * x.2) + delta (x.1 * x.2) := by
        dsimp [closedErr, delta, Sset]
        rw [hind]
        ring
      have hnormχ : ‖χ x.1 * χ x.2‖ ≤ 1 := by
        rw [norm_mul]
        have hχ2 : ‖χ x.1‖ * ‖χ x.2‖ ≤ 1 := by
          nlinarith only [hχp, hχr, norm_nonneg (χ x.1), norm_nonneg (χ x.2)]
        exact hχ2
      have hnorm : ‖aE x‖ ^ 2 =
          ‖χ x.1 * χ x.2‖ ^ 2 *
            (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
              (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := by
        dsimp [aE]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hstep1 : ‖aE x‖ ^ 2 ≤
          (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := by
        rw [hnorm]
        have hsqchi : ‖χ x.1 * χ x.2‖ ^ 2 ≤ 1 := by nlinarith only [hnormχ, norm_nonneg (χ x.1 * χ x.2)]
        have hsq0 : 0 ≤ (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 := sq_nonneg _
        nlinarith only [hsqchi, hsq0]
      have hstep2 : (Wfun (Real.log ((x.1 * x.2 : ℕ) : ℝ)) -
            (if x.1 * x.2 ∈ Sset then (1 : ℝ) else 0)) ^ 2 ≤
          2 * (closedErr (x.1 * x.2)) ^ 2 + 2 * (delta (x.1 * x.2)) ^ 2 := by
        rw [hreal]
        nlinarith only [sq_nonneg (closedErr (x.1 * x.2) - delta (x.1 * x.2))]
      exact hstep1.trans hstep2
    have hsum_closed : (∑ x ∈ Qlt, (closedErr (x.1 * x.2)) ^ 2) ≤
        ∑ m ∈ Finset.Icc 1 N, (closedErr m) ^ 2 := by
      apply sum_image_Icc_le_k7q2 Qlt (fun x : ℕ × ℕ => x.1 * x.2) hinjE N hfE
        (fun m => (closedErr m) ^ 2) (fun m => sq_nonneg _)
    have hwin := window_error_sum_le_k7q2 R U N hR4 hU1 hRN
    have hclosed_bound : (∑ m ∈ Finset.Icc 1 N, (closedErr m) ^ 2) ≤
        64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) := by
      dsimp [closedErr]
      exact hwin
    have hsum_delta : (∑ x ∈ Qlt, (delta (x.1 * x.2)) ^ 2) ≤ 1 := by
      have hle := sum_image_Icc_le_k7q2 Qlt (fun x : ℕ × ℕ => x.1 * x.2) hinjE N hfE
        (fun m => (delta m) ^ 2) (fun m => sq_nonneg _)
      exact hle.trans hdelta_Icc
    calc
      (∑ x ∈ Qlt, ‖aE x‖ ^ 2)
          ≤ ∑ x ∈ Qlt, (2 * (closedErr (x.1 * x.2)) ^ 2 +
              2 * (delta (x.1 * x.2)) ^ 2) := Finset.sum_le_sum hcoeff_le
      _ = 2 * (∑ x ∈ Qlt, (closedErr (x.1 * x.2)) ^ 2) +
            2 * (∑ x ∈ Qlt, (delta (x.1 * x.2)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (64 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U)) + 2 * 1 := by
          have hc := mul_le_mul_of_nonneg_left (hsum_closed.trans hclosed_bound) (by norm_num : (0 : ℝ) ≤ 2)
          have hd := mul_le_mul_of_nonneg_left hsum_delta (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ = 128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2 := by ring
  have hE_int_Icc : (∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2) ≤
      4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
    have henergy := logPoly_energy_inj_x4f9_p8v3 Qlt (fun x : ℕ × ℕ => x.1 * x.2)
      hinjE aE N hNpos hfE T hTpos.le
    have hIntEq :
        (∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2) =
        ∫ t in Set.Icc (-T) T,
          ‖∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [hEpoly t]
    rw [hIntEq]
    have hTleN : T ≤ (N : ℝ) := by linarith [hP64leT, hRN, hTleR]
    have hfac : 2 * (T + (N : ℝ)) ≤ 4 * (N : ℝ) := by linarith
    calc
      (∫ t in Set.Icc (-T) T,
          ‖∑ x ∈ Qlt, aE x * LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)‖ ^ 2)
          ≤ 2 * (T + (N : ℝ)) * (∑ x ∈ Qlt, ‖aE x‖ ^ 2) := henergy
      _ ≤ 4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
          apply mul_le_mul hfac hAE (by positivity) (by positivity)
  have hE_I : (∫ t in Iset, ‖Efun t‖ ^ 2) ≤
      4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2) := by
    have hcont : Continuous (fun t : ℝ => ‖Efun t‖ ^ 2) := (hEfun_cont.norm).pow 2
    have hIntIcc : IntegrableOn (fun t : ℝ => ‖Efun t‖ ^ 2) (Set.Icc (-T) T) :=
      hcont.integrableOn_Icc
    have hle : (∫ t in Iset, ‖Efun t‖ ^ 2) ≤ ∫ t in Set.Icc (-T) T, ‖Efun t‖ ^ 2 :=
      setIntegral_mono_set hIntIcc
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall fun t ht => hI_sub ht)
    exact hle.trans hE_int_Icc
  have hM_I : (∫ t in Iset, ‖Mfun t‖ ^ 2) ≤ 2 * (66 * R) ^ 2 / P ^ (64 : ℕ) := by
    have hModel' : (∫ t in Iset, ‖Mfun t‖ ^ 2) ≤
        2 * (66 * Real.sqrt Y) ^ 2 / P ^ (64 : ℕ) := by
      simpa [Iset, Mfun, Sset, wfun, P] using hModel_bound
    simpa [R] using hModel'
  let AD : ℝ := 8 * Y ^ (3 / 4 : ℝ) * P ^ 6
  let AE : ℝ := 4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2)
  let AM : ℝ := 2 * (66 * R) ^ 2 / P ^ (64 : ℕ)
  have hFsm_Int : IntegrableOn (fun t : ℝ => ‖Fsm t‖ ^ 2) Iset :=
    (hFf_cont.integrableOn_Icc).mono_set hI_sub
  have hDsm_Int : IntegrableOn (fun t : ℝ => ‖Dsm t‖ ^ 2) Iset :=
    (((hDsm_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hEfun_Int : IntegrableOn (fun t : ℝ => ‖Efun t‖ ^ 2) Iset :=
    (((hEfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hRfun_Int : IntegrableOn (fun t : ℝ => ‖Rfun t‖ ^ 2) Iset :=
    (((hRfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hMfun_Int : IntegrableOn (fun t : ℝ => ‖Mfun t‖ ^ 2) Iset :=
    (((hMfun_cont.norm).pow 2).integrableOn_Icc).mono_set hI_sub
  have hR_pointwise : ∀ t : ℝ, ‖Rfun t‖ ^ 2 ≤
      (3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2 := by
    intro t
    have h2 := h2R t
    have hReq : Rfun t = (1 / 2 : ℂ) * Fsm t - (1 / 2 : ℂ) * Dsm t - Efun t := by
      have h := congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) h2
      ring_nf at h ⊢
      exact h
    have htri : ‖Rfun t‖ ≤ (1 / 2) * ‖Fsm t‖ + (1 / 2) * ‖Dsm t‖ + ‖Efun t‖ := by
      rw [hReq]
      have h2' := norm_sub_le ((1 / 2 : ℂ) * Fsm t) ((1 / 2 : ℂ) * Dsm t)
      have hn1 : ‖(1 / 2 : ℂ) * Fsm t‖ = (1 / 2) * ‖Fsm t‖ := by rw [norm_mul]; norm_num
      have hn2 : ‖(1 / 2 : ℂ) * Dsm t‖ = (1 / 2) * ‖Dsm t‖ := by rw [norm_mul]; norm_num
      have h1 := norm_sub_le ((1 / 2 : ℂ) * Fsm t - (1 / 2 : ℂ) * Dsm t) (Efun t)
      linarith [h1, h2', hn1, hn2]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hkey : ((1 / 2) * ‖Fsm t‖ + (1 / 2) * ‖Dsm t‖ + ‖Efun t‖) ^ 2 ≤
        (3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2 := by
      nlinarith only [sq_nonneg ((1 / 2) * ‖Fsm t‖ - (1 / 2) * ‖Dsm t‖),
        sq_nonneg ((1 / 2) * ‖Fsm t‖ - ‖Efun t‖),
        sq_nonneg ((1 / 2) * ‖Dsm t‖ - ‖Efun t‖)]
    exact hsq.trans hkey
  have hR_Integral : (∫ t in Iset, ‖Rfun t‖ ^ 2) ≤
      (3 / 4) * AF + (3 / 4) * AD + 3 * AE := by
    have hmono := setIntegral_mono_on hRfun_Int
      (((hFsm_Int.const_mul (3 / 4)).add (hDsm_Int.const_mul (3 / 4))).add (hEfun_Int.const_mul 3))
      hI_meas (fun t ht => hR_pointwise t)
    have hlin : (∫ t in Iset,
          ((3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2)) =
        (3 / 4) * (∫ t in Iset, ‖Fsm t‖ ^ 2) +
        (3 / 4) * (∫ t in Iset, ‖Dsm t‖ ^ 2) + 3 * (∫ t in Iset, ‖Efun t‖ ^ 2) := by
      rw [integral_add]
      · rw [integral_add]
        · rw [integral_const_mul, integral_const_mul, integral_const_mul]
        · exact hFsm_Int.const_mul _
        · exact hDsm_Int.const_mul _
      · exact (hFsm_Int.const_mul _).add (hDsm_Int.const_mul _)
      · exact hEfun_Int.const_mul _
    calc
      (∫ t in Iset, ‖Rfun t‖ ^ 2)
          ≤ ∫ t in Iset,
              ((3 / 4) * ‖Fsm t‖ ^ 2 + (3 / 4) * ‖Dsm t‖ ^ 2 + 3 * ‖Efun t‖ ^ 2) := hmono
      _ = (3 / 4) * (∫ t in Iset, ‖Fsm t‖ ^ 2) +
          (3 / 4) * (∫ t in Iset, ‖Dsm t‖ ^ 2) + 3 * (∫ t in Iset, ‖Efun t‖ ^ 2) := hlin
      _ ≤ (3 / 4) * AF + (3 / 4) * AD + 3 * AE := by
          have h1 := mul_le_mul_of_nonneg_left hFsm_I (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h2 := mul_le_mul_of_nonneg_left hDsm_I (by norm_num : (0 : ℝ) ≤ 3 / 4)
          have h3 := mul_le_mul_of_nonneg_left hE_I (by norm_num : (0 : ℝ) ≤ 3)
          linarith
  have hspec_int : (∫ t in Iset, centeredSpectrum X B ε χ t) ≤
      (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM := by
    have hcent_Int : IntegrableOn (fun t : ℝ => centeredSpectrum X B ε χ t) Iset :=
      (hcent_cont.integrableOn_Icc).mono_set hI_sub
    have hpt : ∀ t ∈ Iset, centeredSpectrum X B ε χ t ≤
        2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2 := by
      intro t ht
      rw [hdecomp_t t]
      have hif : ‖(if χ = 1 then Mfun t else 0)‖ ≤ ‖Mfun t‖ := by
        split_ifs <;> simp
      have htri : ‖Rfun t - (if χ = 1 then Mfun t else 0)‖ ≤
          ‖Rfun t‖ + ‖Mfun t‖ := by
        have hnsub := norm_sub_le (Rfun t) (if χ = 1 then Mfun t else 0)
        linarith [hnsub, hif]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖Rfun t‖ - ‖Mfun t‖)]
    have hR2Int : IntegrableOn (fun t : ℝ => 2 * ‖Rfun t‖ ^ 2) Iset := hRfun_Int.const_mul 2
    have hM2Int : IntegrableOn (fun t : ℝ => 2 * ‖Mfun t‖ ^ 2) Iset := hMfun_Int.const_mul 2
    have hmono := setIntegral_mono_on hcent_Int (hR2Int.add hM2Int) hI_meas hpt
    have hlin : (∫ t in Iset, (2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2)) =
        2 * (∫ t in Iset, ‖Rfun t‖ ^ 2) + 2 * (∫ t in Iset, ‖Mfun t‖ ^ 2) := by
      rw [integral_add hR2Int hM2Int, integral_const_mul, integral_const_mul]
    calc
      (∫ t in Iset, centeredSpectrum X B ε χ t)
          ≤ ∫ t in Iset, (2 * ‖Rfun t‖ ^ 2 + 2 * ‖Mfun t‖ ^ 2) := hmono
      _ = 2 * (∫ t in Iset, ‖Rfun t‖ ^ 2) + 2 * (∫ t in Iset, ‖Mfun t‖ ^ 2) := hlin
      _ ≤ 2 * ((3 / 4) * AF + (3 / 4) * AD + 3 * AE) + 2 * AM := by
          have h1 := mul_le_mul_of_nonneg_left hR_Integral (by norm_num : (0 : ℝ) ≤ 2)
          have h2 := mul_le_mul_of_nonneg_left hM_I (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ = (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM := by ring
  -- final power slack
  have hR2 : R ^ 2 = Y := by
    rw [hRbase, ← Real.rpow_natCast (Y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
    norm_num
  have hY4_ge_P128 : P ^ 128 ≤ Y ^ (1 / 4 : ℝ) := by
    have hsq : (P ^ (64 : ℕ)) ^ 2 ≤ (Y ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hP64YX 2
    have hL : (P ^ (64 : ℕ)) ^ 2 = P ^ 128 := by ring
    have hR : (Y ^ (1 / 8 : ℝ)) ^ 2 = Y ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (Y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
      norm_num
    rwa [hL, hR] at hsq
  have hL_le : 2 + 2 * Real.log U ≤ 66 * P := by
    have hlogUeq : Real.log U = 32 * Real.log P := by
      rw [hUdef, Real.log_pow]
      norm_num
    have hlogPle : Real.log P ≤ P := by
      have h := Real.log_le_sub_one_of_pos hP0
      linarith
    rw [hlogUeq]
    nlinarith only [hP1, hlogPle]
  have hLsq : (2 + 2 * Real.log U) ^ 2 ≤ 4356 * P ^ 2 := by
    have h0 : 0 ≤ 2 + 2 * Real.log U := by
      have : 0 ≤ Real.log U := Real.log_nonneg hU1
      linarith
    have hsq := pow_le_pow_left₀ h0 hL_le 2
    nlinarith only [hsq]
  have hP6big : (1000000 : ℝ) ≤ P ^ 6 := by
    have hP10 : (10 : ℝ) ≤ P := by linarith
    have h1 : (100 : ℝ) ≤ P ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hP10 2
      norm_num at h
      exact h
    have h2 : ((100 : ℝ) ^ 3) ≤ (P ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h1 3
    have h2' : (P ^ 2) ^ 3 = P ^ 6 := by ring
    rw [h2'] at h2
    norm_num at h2 ⊢
    linarith
  have hzpow12 : P ^ (-12 : ℤ) = (P ^ 12)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hzpow4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hTermF : (3 / 2) * AF ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AF]
    rw [hzpow12, hzpow4]
    have hcoef : 3 * (2 + 2 * Real.log U) ^ 2 ≤ (1 / 5) * P ^ 8 := by
      have h15 : 15 * (2 + 2 * Real.log U) ^ 2 ≤ P ^ 8 := by
        have hP6ge : (65340 : ℝ) ≤ P ^ 6 := by linarith [hP6big]
        have hP8eq : P ^ 8 = P ^ 6 * P ^ 2 := by ring
        nlinarith only [hLsq, hP6ge, pow_pos hP0 2, hP8eq]
      nlinarith only [h15]
    have hdiv : 3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹ ≤ (1 / 5) * (P ^ 4)⁻¹ := by
      have hP12pos : 0 < P ^ 12 := pow_pos hP0 12
      have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
      rw [show 3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹ =
            (3 * (2 + 2 * Real.log U) ^ 2) / (P ^ 12) by ring_nf,
          show (1 / 5) * (P ^ 4)⁻¹ = (1 / 5) / (P ^ 4) by ring_nf]
      rw [div_le_div_iff₀ hP12pos hP4pos]
      have hmul := mul_le_mul_of_nonneg_right hcoef (pow_pos hP0 4).le
      have hP12eq : P ^ 12 = P ^ 8 * P ^ 4 := by ring
      nlinarith only [hmul, hP12eq, pow_pos hP0 12]
    calc
      (3 / 2) * (2 * ((2 + 2 * Real.log U) ^ 2 * (Y * (P ^ 12)⁻¹)))
          = Y * (3 * (2 + 2 * Real.log U) ^ 2 * (P ^ 12)⁻¹) := by ring
      _ ≤ Y * ((1 / 5) * (P ^ 4)⁻¹) := mul_le_mul_of_nonneg_left hdiv hYpos.le
      _ = (1 / 5) * (Y * (P ^ 4)⁻¹) := by ring
  have hTermD : (3 / 2) * AD ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AD]
    rw [hzpow4]
    have hP118big : (60 : ℝ) ≤ P ^ 118 := by
      have hEq : P ^ 118 = P ^ 6 * P ^ 112 := by rw [← pow_add]
      have h112 : (1 : ℝ) ≤ P ^ 112 := one_le_pow₀ hP1
      have hprod : P ^ 6 * 1 ≤ P ^ 6 * P ^ 112 :=
        mul_le_mul_of_nonneg_left h112 (pow_pos hP0 6).le
      nlinarith only [hP6big, pow_pos hP0 112, hEq, hprod]
    have h60 : (60 : ℝ) * P ^ 10 ≤ Y ^ (1 / 4 : ℝ) := by
      have hP10pos : 0 < P ^ 10 := pow_pos hP0 10
      have hle : (60 : ℝ) * P ^ 10 ≤ P ^ 118 * P ^ 10 :=
        mul_le_mul_of_nonneg_right hP118big hP10pos.le
      have hEq2 : P ^ 118 * P ^ 10 = P ^ 128 := by rw [← pow_add]
      linarith [hle, hEq2, hY4_ge_P128]
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [show (3 / 2) * (8 * Y ^ (3 / 4 : ℝ) * P ^ 6) =
          12 * Y ^ (3 / 4 : ℝ) * P ^ 6 by ring,
        show (1 / 5) * (Y * (P ^ 4)⁻¹) = (1 / 5) * Y / (P ^ 4) by ring_nf]
    rw [le_div_iff₀ hP4pos]
    have hY34nn : 0 ≤ Y ^ (3 / 4 : ℝ) := Real.rpow_nonneg hYpos.le _
    have hYsplit : Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) = Y := by
      rw [← Real.rpow_add hYpos]
      norm_num
    have h12 : 12 * P ^ 10 ≤ (1 / 5) * Y ^ (1 / 4 : ℝ) := by linarith [h60]
    calc
      12 * Y ^ (3 / 4 : ℝ) * P ^ 6 * P ^ 4
          = 12 * P ^ 10 * Y ^ (3 / 4 : ℝ) := by ring
      _ ≤ ((1 / 5) * Y ^ (1 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h12 hY34nn
      _ = (1 / 5) * Y := by
          calc
            ((1 / 5) * Y ^ (1 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ)
                = (1 / 5) * (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) := by ring
            _ = (1 / 5) * Y := by rw [hYsplit]
  have hN2le : (N : ℝ) ^ 2 ≤ Y * P ^ 8 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_RP4 2
    rw [mul_pow] at hpow
    have hP8eqp : (P ^ 4) ^ 2 = P ^ 8 := by ring
    rw [hR2, hP8eqp] at hpow
    exact hpow
  have hE1 : 3072 * (N : ℝ) ^ 2 / U ^ 2 ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4]
    have hU2eq : U ^ 2 = P ^ 64 := by rw [hUdef]; ring
    rw [hU2eq]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hP64pos : 0 < P ^ 64 := pow_pos hP0 64
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [div_le_div_iff₀ hP64pos hP4pos]
    have hP52big : (46080 : ℝ) ≤ P ^ 52 := by
      have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 52)
      linarith [hP6big, h]
    have hP60eq : P ^ 64 = P ^ 52 * P ^ 12 := by rw [← pow_add]
    have hYnn : 0 ≤ Y := hYpos.le
    have hstep : 3072 * (N : ℝ) ^ 2 * P ^ 4 ≤ 3072 * (Y * P ^ 8) * P ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN2le (by norm_num)) (pow_pos hP0 4).le
    have hstep2 : 3072 * (Y * P ^ 8) * P ^ 4 ≤ (1 / 15) * Y * P ^ 64 := by
      have hcoef : (3072 : ℝ) ≤ (1 / 15) * P ^ 52 := by nlinarith only [hP52big]
      have hmult : (3072 : ℝ) * P ^ 12 ≤ (1 / 15) * P ^ 64 := by
        have := mul_le_mul_of_nonneg_right hcoef (pow_pos hP0 12).le
        rw [hP60eq]
        nlinarith only [this, pow_pos hP0 12]
      have hmul := mul_le_mul_of_nonneg_left hmult hYnn
      calc
        3072 * (Y * P ^ 8) * P ^ 4 = Y * (3072 * P ^ 12) := by ring
        _ ≤ Y * ((1 / 15) * P ^ 64) := hmul
        _ = (1 / 15) * Y * P ^ 64 := by ring
    linarith [hstep, hstep2]
  have hE2 : 3120 * (N : ℝ) ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    have hstep : 3120 * (N : ℝ) ≤ 3120 * R * P ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hN_le_RP4 (by norm_num : (0 : ℝ) ≤ 3120)
      nlinarith only [hmul]
    have hstep2 : 3120 * R * P ^ 4 ≤ (1 / 15) * Y / P ^ 4 := by
      rw [le_div_iff₀ hP4pos]
      have hP8 := hP8_le_R100000
      have hmul : 3120 * R * P ^ 8 ≤ 3120 * R * (R / 100000) :=
        mul_le_mul_of_nonneg_left hP8 (by positivity)
      have hmul' : 3120 * R * (R / 100000) = (3120 / 100000 : ℝ) * R ^ 2 := by ring
      rw [show 3120 * R * P ^ 4 * P ^ 4 = 3120 * R * P ^ 8 by ring, ← hR2]
      nlinarith only [hmul, hmul', sq_nonneg R, hRpos]
    linarith [hstep, hstep2]
  have hE3 : 12288 * (N : ℝ) * R / U ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) := by
    rw [hzpow4, show U = P ^ 32 by rw [hUdef]]
    rw [show (1 / 15) * (Y * (P ^ 4)⁻¹) = (1 / 15) * Y / (P ^ 4) by ring_nf]
    have hstep : 12288 * (N : ℝ) * R / P ^ 32 ≤ 12288 * (R * P ^ 4) * R / P ^ 32 := by
      apply div_le_div_of_nonneg_right _ (pow_pos hP0 32).le
      have hmul := mul_le_mul_of_nonneg_left hN_le_RP4 (by norm_num : (0 : ℝ) ≤ 12288)
      nlinarith only [hmul, hRpos]
    have hstep2 : 12288 * (R * P ^ 4) * R / P ^ 32 ≤ (1 / 15) * Y / P ^ 4 := by
      have hRR : 12288 * (R * P ^ 4) * R = 12288 * Y * P ^ 4 := by
        calc
          12288 * (R * P ^ 4) * R = 12288 * R ^ 2 * P ^ 4 := by ring
          _ = 12288 * Y * P ^ 4 := by rw [hR2]
      rw [hRR]
      have hP24big : (184320 : ℝ) ≤ P ^ 24 := by
        have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 24)
        linarith [hP6big, h]
      have hP32eq : P ^ 32 = P ^ 24 * P ^ 8 := by rw [← pow_add]
      rw [div_le_div_iff₀ (pow_pos hP0 32) (pow_pos hP0 4)]
      have hYnn : 0 ≤ Y := hYpos.le
      have hcoef : (12288 : ℝ) * P ^ 8 ≤ (1 / 15) * P ^ 32 := by
        have h60 : (12288 : ℝ) * 15 ≤ P ^ 24 := by nlinarith only [hP24big]
        have hmul := mul_le_mul_of_nonneg_right h60 (pow_pos hP0 8).le
        rw [hP32eq]
        nlinarith only [hmul, pow_pos hP0 8]
      have hmul := mul_le_mul_of_nonneg_left hcoef hYnn
      calc
        12288 * Y * P ^ 4 * P ^ 4 = Y * (12288 * P ^ 8) := by ring
        _ ≤ Y * ((1 / 15) * P ^ 32) := hmul
        _ = (1 / 15) * Y * P ^ 32 := by ring
    linarith [hstep, hstep2]
  have hTermE : 6 * AE ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AE]
    have hexp : 6 * (4 * (N : ℝ) * (128 * ((N : ℝ) / U ^ 2 + 1 + 4 * R / U) + 2)) =
        3072 * (N : ℝ) ^ 2 / U ^ 2 + 3120 * (N : ℝ) + 12288 * (N : ℝ) * R / U := by
      ring
    rw [hexp]
    have hsum := add_le_add (add_le_add hE1 hE2) hE3
    calc
      3072 * (N : ℝ) ^ 2 / U ^ 2 + 3120 * (N : ℝ) + 12288 * (N : ℝ) * R / U
          ≤ (1 / 15) * (Y * P ^ (-4 : ℤ)) +
            (1 / 15) * (Y * P ^ (-4 : ℤ)) +
            (1 / 15) * (Y * P ^ (-4 : ℤ)) := hsum
      _ = (1 / 5) * (Y * P ^ (-4 : ℤ)) := by ring
  have hTermM : 2 * AM ≤ (1 / 5) * (Y * P ^ (-4 : ℤ)) := by
    dsimp [AM]
    rw [hzpow4]
    have hP64pos : 0 < P ^ 64 := pow_pos hP0 64
    have hP4pos : 0 < P ^ 4 := pow_pos hP0 4
    rw [show 2 * (2 * (66 * R) ^ 2 / P ^ (64 : ℕ)) =
        4 * (66 * R) ^ 2 / P ^ 64 by ring,
      show (1 / 5) * (Y * (P ^ 4)⁻¹) = (1 / 5) * Y / (P ^ 4) by ring_nf]
    rw [div_le_div_iff₀ hP64pos hP4pos]
    have hRhs : 4 * (66 * R) ^ 2 = 17424 * Y := by
      have h66 : (66 * R) ^ 2 = 4356 * R ^ 2 := by ring
      rw [h66, hR2]
      ring
    rw [hRhs]
    have hP60big : (174240 : ℝ) ≤ P ^ 60 := by
      have h := pow_le_pow_right₀ hP1 (by norm_num : (6 : ℕ) ≤ 60)
      linarith [hP6big, h]
    have hP64eq2 : P ^ 64 = P ^ 60 * P ^ 4 := by rw [← pow_add]
    have hYnn : 0 ≤ Y := hYpos.le
    have hcoef : (17424 : ℝ) * P ^ 4 ≤ (1 / 5) * P ^ 64 := by
      have h60 : (17424 : ℝ) * 5 ≤ P ^ 60 := by nlinarith only [hP60big]
      have hmul := mul_le_mul_of_nonneg_right h60 (pow_pos hP0 4).le
      rw [hP64eq2]
      nlinarith only [hmul, pow_pos hP0 4]
    have hmul := mul_le_mul_of_nonneg_left hcoef hYnn
    calc
      17424 * Y * P ^ 4 ≤ Y * ((1 / 5) * P ^ 64) := by
        have : 17424 * Y * P ^ 4 = Y * (17424 * P ^ 4) := by ring
        rw [this]
        exact hmul
      _ = (1 / 5) * Y * P ^ 64 := by ring
  have hfinal_le : (3 / 2) * AF + (3 / 2) * AD + 6 * AE + 2 * AM ≤ Y * P ^ (-4 : ℤ) := by
    have hsum := add_le_add (add_le_add hTermF hTermD) (add_le_add hTermE hTermM)
    have hDnn : 0 ≤ Y * P ^ (-4 : ℤ) := by
      rw [hzpow4]; positivity
    linarith [hsum, hDnn]
  have hcent_eq : ∀ t : ℝ, centeredSpectrum X B ε χ t =
      ‖logPolynomial (squareWindow Y)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2 := by
    intro t
    unfold centeredSpectrum
    have hc : centeredCoefficient X B ε χ =
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) := by
      funext m
      unfold centeredCoefficient
      simp [hχne]
    rw [← hYdef, hc]
  have hcent_int_eq : (∫ t in Iset, centeredSpectrum X B ε χ t) ≤ Y * P ^ (-4 : ℤ) :=
    hspec_int.trans hfinal_le
  have hgoal_eq : (∫ t in Iset, centeredSpectrum X B ε χ t) =
      ∫ t in Iset, ‖logPolynomial (squareWindow Y)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2 := by
    apply setIntegral_congr_fun hI_meas
    intro t ht
    exact hcent_eq t
  change (∫ t in Iset, ‖logPolynomial (squareWindow Y)
    (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2) ≤
    Y * P ^ (-4 : ℤ)
  rw [← hgoal_eq]
  exact hcent_int_eq

end LeanLab.KumchevLiu2007.BlockSplit628

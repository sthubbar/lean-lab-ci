/-
P0069 pages 11 and 43 to 45. The upper half of the positive height
range in display 5.1 follows from the continuous square estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34Glue51
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.CriticalLine605

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex Filter MeasureTheory DecompC165b Decomp513a
open LeanLab.BHP1997.Gallagher605

/-- Pages 11 and 43 to 45, displays 3.3 and 5.1. The top height range
has the logarithmic saving for any selected characters when the
coefficients on J are bounded by a constant times Y to one thirty-second. -/
theorem l30_upper_half_display51 {ε : ℝ} (hε : 0 < ε) (c : ℝ → ℕ → ℝ)
    {D : ℝ}
    (hc : ∀ x : ℝ, 1 ≤ x → ∀ m ∈ rightInterval ε x,
      |c x m| ≤ D * (x ^ (11 / 20 + ε)) ^ (1 / 32 : ℝ))
    (A : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ S : Finset (DirichletCharacter ℂ q),
        ∑ χ ∈ S,
          ∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..
              (x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
              (c x m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A) := by
  let θ : ℝ := 11 / 20 + ε
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (show 0 < θ / 64 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num))
  let K : ℝ := 16 * (2 * Real.pi ^ 3) * D ^ 2
  let C : ℝ := max (max X (Real.exp 1)) (16 * K)
  refine ⟨C, fun x hx q hq hqQ S => ?_⟩
  let Y : ℝ := x ^ θ
  let Q : ℝ := sieveQ ε x
  let T₀ : ℝ := Y / ((q : ℝ) * Q)
  let U : ℝ := (T₀ + Y) / 2
  let P : ℝ := Y ^ (1 / 32 : ℝ)
  have hxX : X ≤ x := (le_max_left X (Real.exp 1)).trans ((le_max_left _ _).trans hx)
  have hxe : Real.exp 1 ≤ x := (le_max_right X (Real.exp 1)).trans ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (Real.one_le_exp_iff.mpr zero_le_one).trans hxe
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlog : 0 < Real.log x := lt_of_lt_of_le zero_lt_one
    ((Real.le_log_iff_exp_le hx0).mpr hxe)
  have hY : 1 ≤ Y := Real.one_le_rpow hx1 hθ.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  have hQ : 1 ≤ Q := by
    change (1 : ℝ) ≤ (sieveQ ε x : ℝ)
    exact_mod_cast hq.trans hqQ
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hqQ₁ : 1 ≤ (q : ℝ) * Q := by
    exact one_le_mul_of_one_le_of_one_le hqR hQ
  have hT₀ : 0 < T₀ := div_pos hY0 (mul_pos hq0 hQ0)
  have hUY : U ≤ Y := by
    have hT₀Y : T₀ ≤ Y := div_le_self hY0.le hqQ₁
    dsimp [U]
    linarith
  have hY2U : Y / 2 ≤ U := by dsimp [U]; linarith
  have hlogPower : Real.log x ^ A ≤ Y ^ (1 / 64 : ℝ) := by
    have ht := hX x hxX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hlog _),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at ht
    dsimp [Y]
    rwa [← Real.rpow_mul hx0.le, mul_one_div]
  have hQpower : Y ^ (1 / 24 : ℝ) ≤ 4 * Q := by
    let δ : ℝ := 1 / 16 - 1 / 10 ^ 5
    have hQeq : Q = (⌊Y ^ δ / 2⌋₊ : ℝ) := by
      change (⌊((Y ^ (2 * δ)) ^ (1 / 2 : ℝ)) / 2⌋₊ : ℝ) = _
      rw [← Real.rpow_mul hY0.le, show 2 * δ * (1 / 2 : ℝ) = δ by ring]
    have hf : Y ^ δ / 2 < Q + 1 := by rw [hQeq]; exact Nat.lt_floor_add_one _
    have hle : Y ^ (1 / 24 : ℝ) ≤ Y ^ δ := by
      exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num [δ])
    linarith
  have hPLog : P ^ 2 ≤ 16 * Q ^ 2 * Real.log x ^ (-A) := by
    have hres : P ^ 2 * Real.log x ^ A ≤ 16 * Q ^ 2 := calc
      _ ≤ P ^ 2 * Y ^ (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hlogPower (sq_nonneg _)
      _ = Y ^ (5 / 64 : ℝ) := by
        dsimp [P]
        rw [pow_two, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        norm_num
      _ ≤ Y ^ (1 / 12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
      _ = (Y ^ (1 / 24 : ℝ)) ^ 2 := by
        rw [pow_two, ← Real.rpow_add hY0]
        norm_num
      _ ≤ (4 * Q) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hQpower _
      _ = _ := by ring
    rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr hres
  let J := rightInterval ε x
  let N : ℕ := ⌊2 * Y⌋₊
  let a (m : ℕ) : ℂ := if m ∈ J then (c x m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) else 0
  let F (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    ∑ m ∈ J, (c x m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t
  have hJn (m : ℕ) (hm : m ∈ J) : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hY0.le).mp hlo, (Nat.le_floor_iff (by positivity)).mp hhi⟩
  have hJsub : J ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hJcard : (J.card : ℝ) ≤ 2 * Y := by
    have hle : J.card ≤ N := (Finset.card_le_card hJsub).trans (by simp)
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  have hF (χ : DirichletCharacter ℂ q) (t : ℝ) : characterPolynomial χ a N t = F χ t := by
    unfold characterPolynomial F
    rw [← Finset.sum_subset hJsub (by intro m _ hm; simp [a, hm])]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [show a m = (c x m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) from by simp [a, hm]]
    exact critical_line_term m (hY0.trans (hJn m hm).1) _ _ _
  have hFc (χ : DirichletCharacter ℂ q) : Continuous (fun t => ‖F χ t‖ ^ 2) := by
    have heq : F χ = characterPolynomial χ a N := funext fun t => (hF χ t).symm
    rw [heq]
    unfold characterPolynomial
    fun_prop
  have henergy :
      (∑ m ∈ Finset.Icc 1 N, ((q : ℝ) * Y + m) * ‖a m‖ ^ 2) ≤
        4 * (q : ℝ) * Y * (D * P) ^ 2 := by
    rw [← Finset.sum_subset hJsub (by intro m _ hm; simp [a, hm])]
    have hterm (m : ℕ) (hm : m ∈ J) :
        ((q : ℝ) * Y + m) * ‖a m‖ ^ 2 ≤ 2 * (q : ℝ) * (D * P) ^ 2 := by
      have hm0 := hY0.trans (hJn m hm).1
      have hcut : ((q : ℝ) * Y + m) / (m : ℝ) ≤ 2 * (q : ℝ) := by
        apply (div_le_iff₀ hm0).mpr
        have hqm := mul_le_mul_of_nonneg_left (hJn m hm).1.le hq0.le
        have hmQ := le_mul_of_one_le_left hm0.le hqR
        linarith
      rw [show a m = (c x m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) from by simp [a, hm],
        critical_line_coefficient_norm_sq m hm0, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = (((q : ℝ) * Y + m) / (m : ℝ)) * |c x m| ^ 2 := by ring
        _ ≤ _ := mul_le_mul hcut (pow_le_pow_left₀ (abs_nonneg _) (hc x hx1 m hm) _)
          (sq_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _ ∈ J, 2 * (q : ℝ) * (D * P) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ (2 * Y) * (2 * (q : ℝ) * (D * P) ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hJcard (by positivity)
      _ = _ := by ring
  have hterm (χ : DirichletCharacter ℂ q) :
      (∫ t in U..Y, ‖F χ t‖ ^ 2 / (T₀ ^ 2 + t ^ 2)) ≤
        (4 / Y ^ 2) * ∫ t in (-Y)..Y, ‖F χ t‖ ^ 2 := by
    have hcont : Continuous (fun t => ‖F χ t‖ ^ 2 / (T₀ ^ 2 + t ^ 2)) := by
      apply (hFc χ).div ((continuous_const).add (continuous_id.pow 2))
      intro t
      exact (add_pos_of_pos_of_nonneg (pow_pos hT₀ 2) (sq_nonneg t)).ne'
    calc
      _ ≤ ∫ t in U..Y, (4 / Y ^ 2) * ‖F χ t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on hUY (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (hFc χ)).intervalIntegrable _ _)
        intro t ht
        have htY : Y / 2 ≤ t := hY2U.trans ht.1
        have ht0 : 0 ≤ t := by linarith
        have hsq : Y ^ 2 / 4 ≤ T₀ ^ 2 + t ^ 2 := by
          have hr := pow_le_pow_left₀ (by positivity : 0 ≤ Y / 2) htY 2
          nlinarith [sq_nonneg T₀]
        change ‖F χ t‖ ^ 2 / (T₀ ^ 2 + t ^ 2) ≤ (4 / Y ^ 2) * ‖F χ t‖ ^ 2
        rw [show (4 / Y ^ 2) * ‖F χ t‖ ^ 2 = ‖F χ t‖ ^ 2 / (Y ^ 2 / 4) by
          field_simp]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
      _ = (4 / Y ^ 2) * ∫ t in U..Y, ‖F χ t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply intervalIntegral.integral_mono_interval (by linarith : -Y ≤ U) hUY le_rfl
          (Filter.Eventually.of_forall fun t => sq_nonneg _) ((hFc χ).intervalIntegrable _ _)
  let _ : NeZero q := ⟨by omega⟩
  have hmean := fixed_modulus_hybrid_mean_value q N a (T := Y) hY
  simp_rw [hF] at hmean
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hq0.le hqR
  have hscale : Y / T₀ ^ 2 = (q : ℝ) ^ 2 * Q ^ 2 / Y := by
    dsimp [T₀]
    field_simp
  change (∑ χ ∈ S, ∫ t in U..Y, ‖F χ t‖ ^ 2 / (T₀ ^ 2 + t ^ 2)) ≤
    C * (Y / T₀ ^ 2) * Real.log x ^ (-A)
  rw [hscale]
  calc
    _ ≤ (4 / Y ^ 2) * ∑ χ ∈ S, ∫ t in (-Y)..Y, ‖F χ t‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun χ _ => hterm χ
    _ ≤ (4 / Y ^ 2) * ∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, ‖F χ t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun χ _ _ =>
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _))
    _ ≤ (4 / Y ^ 2) * ((2 * Real.pi ^ 3) * (4 * (q : ℝ) * Y * (D * P) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (hmean.trans (mul_le_mul_of_nonneg_left henergy (by positivity))) (by positivity)
    _ = K * ((q : ℝ) * P ^ 2 / Y) := by
      dsimp [K]
      field_simp
      ring
    _ ≤ K * ((q : ℝ) ^ 2 * (16 * Q ^ 2 * Real.log x ^ (-A)) / Y) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact div_le_div_of_nonneg_right (mul_le_mul hqSq hPLog (sq_nonneg _) (sq_nonneg _)) hY0.le
    _ = (16 * K) * ((q : ℝ) ^ 2 * Q ^ 2 / Y) * Real.log x ^ (-A) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlog.le _)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end LeanLab.BHP1997.DecompC165d

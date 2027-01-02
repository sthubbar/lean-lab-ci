/-
P0069 pages 44 and 45. The G1 moment when the outer coefficient is supported at one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04MultiplePrefix
import LeanLab.BHP1997.P04WeightedPartialSum

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Finset MeasureTheory

/-- Auxiliary to P0069 page 45. For an outer coefficient supported at one,
the truncated divisor sum has weighted moment at most a constant times
the squared number of divisors, the modulus divided by the weight scale
and a fixed logarithmic power. CONDITIONAL on Lemma 9. -/
theorem p04_weighted_truncated_divisors (h9 : MeanValue132.Lemma9) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {q : ℕ} [NeZero q] {x Y T : ℝ},
      1 ≤ Real.log x → 2 ≤ T → T ≤ Y → 2 * Y ≤ x → 2 * Y ≤ T ^ 2 → (q : ℝ) ≤ T →
      ∀ (D : Finset ℕ) (c : ℕ → ℝ),
        (∀ d ∈ D, 1 ≤ d ∧ 2 * (d : ℝ) ≤ Y ∧ |c d| ≤ 1) →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in (-Y)..Y,
            ‖∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
              ((∑ d ∈ D.filter (· ∣ n), c d : ℝ) : ℂ) * χ (n : ZMod q) /
                (n : ℂ) ^ Thm4.half t‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
          C * (D.card : ℝ) ^ 2 * ((q : ℝ) / T) * Real.log x ^ B := by
  obtain ⟨B, C, hB, hC, hpre⟩ := p04_weighted_partial_sum h9
  refine ⟨B, 4 * C, hB, by positivity, ?_⟩
  intro q _ x Y T hlog hT hTY hYx hYT hqT D c hD
  let X := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)
  let J := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let F (b : ℝ) (χ : DirichletCharacter ℂ q) (t : ℝ) := MeanValue132.partialSum b χ t
  let N₁ (d : ℕ) := Y / (d : ℝ)
  let N₂ (d : ℕ) := 2 * Y / (d : ℝ)
  let H (χ : DirichletCharacter ℂ q) (t : ℝ) (d : ℕ) :=
    ‖F (N₂ d) χ t‖ ^ 2 + ‖F (N₁ d) χ t‖ ^ 2
  let G (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ J, ((∑ d ∈ D.filter (· ∣ n), c d : ℝ) : ℂ) * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  let W (t : ℝ) := T ^ 2 + t ^ 2
  let K := C * ((q : ℝ) / T) * Real.log x ^ B
  have hY : 0 ≤ Y := by linarith
  have hW (t : ℝ) : 0 < W t := by dsimp [W]; positivity
  have hfactor (χ : DirichletCharacter ℂ q) (t : ℝ) :
      G χ t = ∑ d ∈ D, (c d : ℂ) * (χ (d : ZMod q) / (d : ℂ) ^ Thm4.half t) *
        (F (N₂ d) χ t - F (N₁ d) χ t) := by
    unfold G
    simp_rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    simp_rw [ite_mul, zero_mul, ite_div, zero_div, mul_div_assoc]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [p04_twisted_multiple_sum (hD d hd).1 hY, mul_assoc]
  have hpoint (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖G χ t‖ ^ 2 ≤ (2 * (D.card : ℝ)) * ∑ d ∈ D, H χ t d := by
    let U (d : ℕ) := (c d : ℂ) * (χ (d : ZMod q) / (d : ℂ) ^ Thm4.half t) *
      (F (N₂ d) χ t - F (N₁ d) χ t)
    rw [hfactor]
    change ‖∑ d ∈ D, U d‖ ^ 2 ≤ _
    have hterm (d : ℕ) (hd : d ∈ D) : ‖U d‖ ^ 2 ≤ 2 * H χ t d := by
      have hd₁ : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hD d hd).1
      have hre : (Thm4.half t).re = 1 / 2 := by simp [Thm4.half]
      have hden : 1 ≤ ‖(d : ℂ) ^ Thm4.half t‖ := by
        rw [Complex.norm_natCast_cpow_of_re_ne_zero d (by rw [hre]; norm_num), hre]
        exact Real.one_le_rpow hd₁ (by norm_num)
      have hchar : ‖χ (d : ZMod q) / (d : ℂ) ^ Thm4.half t‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (by linarith : 0 < ‖(d : ℂ) ^ Thm4.half t‖)).mpr
          ((DirichletCharacter.norm_le_one (F := ℂ) χ (d : ZMod q)).trans hden)
      have hc : ‖(c d : ℂ)‖ ≤ 1 := by simpa using (hD d hd).2.2
      have hnorm : ‖U d‖ ≤ ‖F (N₂ d) χ t‖ + ‖F (N₁ d) χ t‖ := by
        simp only [U, norm_mul]
        have hmul : ‖(c d : ℂ)‖ * ‖χ (d : ZMod q) / (d : ℂ) ^ Thm4.half t‖ ≤ 1 := by
          simpa only [one_mul] using mul_le_mul hc hchar (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        calc
          _ ≤ 1 * ‖F (N₂ d) χ t - F (N₁ d) χ t‖ :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
          _ ≤ _ := by simpa only [one_mul] using norm_sub_le (F (N₂ d) χ t) (F (N₁ d) χ t)
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
        dsimp [H]
        nlinarith [sq_nonneg (‖F (N₂ d) χ t‖ - ‖F (N₁ d) χ t‖)])
    calc
      _ ≤ (∑ d ∈ D, ‖U d‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (D.card : ℝ) * ∑ d ∈ D, ‖U d‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (D.card : ℝ) * ∑ d ∈ D, 2 * H χ t d :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hterm_cont (v : ℂ) {n : ℕ} (hn : 0 < n) :
      Continuous (fun t : ℝ => v / (n : ℂ) ^ Thm4.half t) := by
    have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hh : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    exact continuous_const.div (hh.const_cpow (Or.inl hn₀)) fun t =>
      Complex.cpow_ne_zero_iff.mpr (Or.inl hn₀)
  have hGc (χ : DirichletCharacter ℂ q) : Continuous (G χ) := by
    apply continuous_finsetSum
    intro n hn
    exact hterm_cont _ (by have := (Finset.mem_Ioc.mp hn).1; omega)
  have hFint (b : ℝ) (χ : DirichletCharacter ℂ q) :
      IntervalIntegrable (fun t => ‖F b χ t‖ ^ 2 / W t) volume (-Y) Y := by
    apply Continuous.intervalIntegrable
    apply Continuous.div _ (by unfold W; fun_prop) fun t => (hW t).ne'
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n hn
    exact hterm_cont _ (Finset.mem_Icc.mp hn).1
  have hInt (χ : DirichletCharacter ℂ q) :
      (∫ t in (-Y)..Y, ‖G χ t‖ ^ 2 / W t) ≤
        (2 * (D.card : ℝ)) * ∑ d ∈ D,
          ((∫ t in (-Y)..Y, ‖F (N₂ d) χ t‖ ^ 2 / W t) +
            (∫ t in (-Y)..Y, ‖F (N₁ d) χ t‖ ^ 2 / W t)) := by
    have hH (d : ℕ) : IntervalIntegrable (fun t => H χ t d / W t) volume (-Y) Y := by
      simpa only [H, add_div] using (hFint (N₂ d) χ).add (hFint (N₁ d) χ)
    have hGint : IntervalIntegrable (fun t => ‖G χ t‖ ^ 2 / W t) volume (-Y) Y :=
      (((hGc χ).norm.pow 2).div (by unfold W; fun_prop)
        (fun t => (hW t).ne')).intervalIntegrable _ _
    have hsum : IntervalIntegrable (fun t => (2 * (D.card : ℝ)) *
        ∑ d ∈ D, H χ t d / W t) volume (-Y) Y := by
      convert (IntervalIntegrable.sum D (fun d _ => hH d)).const_mul (2 * (D.card : ℝ)) using 1
      funext t
      simp only [Finset.sum_apply]
    calc
      _ ≤ ∫ t in (-Y)..Y, (2 * (D.card : ℝ)) * ∑ d ∈ D, H χ t d / W t :=
        intervalIntegral.integral_mono_on (by linarith) hGint hsum fun t _ => by
          rw [← Finset.sum_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hpoint χ t) (hW t).le
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun d _ => hH d)]
        apply congrArg (fun w => (2 * (D.card : ℝ)) * w)
        apply Finset.sum_congr rfl
        intro d hd
        simp only [H, add_div]
        exact intervalIntegral.integral_add (hFint (N₂ d) χ) (hFint (N₁ d) χ)
  have hBnd (b : ℝ) (hb : 2 ≤ b) (hbY : b ≤ 2 * Y) :
      (∑ χ ∈ X, ∫ t in (-Y)..Y, ‖F b χ t‖ ^ 2 / W t) ≤ K :=
    hpre hlog (by linarith) hT hTY (by linarith) hb (hbY.trans hYx) (hbY.trans hYT) hqT
  change (∑ χ ∈ X, ∫ t in (-Y)..Y, ‖G χ t‖ ^ 2 / W t) ≤
    4 * C * (D.card : ℝ) ^ 2 * ((q : ℝ) / T) * Real.log x ^ B
  calc
    _ ≤ ∑ χ ∈ X, (2 * (D.card : ℝ)) * ∑ d ∈ D,
          ((∫ t in (-Y)..Y, ‖F (N₂ d) χ t‖ ^ 2 / W t) +
            (∫ t in (-Y)..Y, ‖F (N₁ d) χ t‖ ^ 2 / W t)) :=
      Finset.sum_le_sum (fun χ _ => hInt χ)
    _ = (2 * (D.card : ℝ)) * ∑ d ∈ D,
          ((∑ χ ∈ X, ∫ t in (-Y)..Y, ‖F (N₂ d) χ t‖ ^ 2 / W t) +
            (∑ χ ∈ X, ∫ t in (-Y)..Y, ‖F (N₁ d) χ t‖ ^ 2 / W t)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_add_distrib]
    _ ≤ (2 * (D.card : ℝ)) * ∑ d ∈ D, (K + K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro d hd
      have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (hD d hd).1
      have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd₁
      have hlow : 2 ≤ N₁ d := (le_div_iff₀ hd0).mpr (hD d hd).2.1
      have h12 : N₁ d ≤ N₂ d := div_le_div_of_nonneg_right (by linarith) hd0.le
      have hhigh : N₂ d ≤ 2 * Y := div_le_self (by positivity) hd₁
      exact add_le_add (hBnd _ (hlow.trans h12) hhigh) (hBnd _ hlow (h12.trans hhigh))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, K]; ring

end LeanLab.BHP1997.DecompC165d

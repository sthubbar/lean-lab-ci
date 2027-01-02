/-
Baker, Harman and Pintz 1997, page 43, display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma30Window988
import LeanLab.BHP1997.EnergyLogC165

namespace LeanLab.BHP1997.Lemma30

open MeasureTheory Decomp513a Gallagher605

/-- The fixed-modulus hybrid mean square bounds the large-height part of the
display 5.1 integral. Raising the cutoff from H to H times L gains a factor of L. -/
theorem lemma34_large_height_tail {q N : ℕ} [NeZero q]
    (chars : Finset (DirichletCharacter ℂ q)) (a : ℕ → ℂ)
    {T H Y L : ℝ} (hT : 0 ≤ T) (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hY : 0 ≤ Y) (hqH : (q : ℝ) * H ≤ Y) (hN : (N : ℝ) ≤ 2 * Y) :
    (∑ χ ∈ chars, ∫ t in (-T)..T,
      Set.indicator {t : ℝ | H * L ≤ |t|}
        (fun t => ‖characterPolynomial χ a N t‖ ^ 2 / (H ^ 2 + t ^ 2)) t) ≤
      48 * Real.pi ^ 3 * (Y / H ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) / L := by
  classical
  let U := H * L
  let energy (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := ‖characterPolynomial χ a N t‖ ^ 2
  let sqSum := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hU1 : 1 ≤ U := by
    dsimp [U]
    exact one_le_mul_of_one_le_of_one_le hH hL
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hweights :
      (∑ n ∈ Finset.Icc 1 N, ((q : ℝ) * U + n) * ‖a n‖ ^ 2) ≤ 3 * Y * L * sqSum := by
    dsimp only [sqSum]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hYn : (n : ℝ) ≤ 2 * Y := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ N).trans hN
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc (q : ℝ) * U + n = ((q : ℝ) * H) * L + n := by dsimp [U]; ring
      _ ≤ Y * L + 2 * Y * L := add_le_add (mul_le_mul_of_nonneg_right hqH hL0.le)
        (hYn.trans (le_mul_of_one_le_right (by positivity) hL))
      _ = 3 * Y * L := by ring
  have henergy (χ : DirichletCharacter ℂ q) : Continuous (energy χ) := by
    unfold energy characterPolynomial
    exact (continuous_finsetSum _ (fun n _ => by fun_prop)).norm.pow 2
  have hden {K : ℝ} (hK : 0 < K) (t : ℝ) : 0 < K ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hK 2) (sq_nonneg t)
  have hcont (χ : DirichletCharacter ℂ q) {K : ℝ} (hK : 0 < K) :
      Continuous (fun t : ℝ => energy χ t / (K ^ 2 + t ^ 2)) :=
    (henergy χ).div (continuous_const.add (continuous_id.pow 2)) (fun t => (hden hK t).ne')
  have hpoint (χ : DirichletCharacter ℂ q) :
      (∫ t in (-T)..T, Set.indicator {t : ℝ | U ≤ |t|}
        (fun t => energy χ t / (H ^ 2 + t ^ 2)) t) ≤
      2 * ∫ t in (-T)..T, energy χ t / (U ^ 2 + t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    have hmeas : MeasurableSet {t : ℝ | U ≤ |t|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    refine intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_iff.mpr
        ((intervalIntegrable_iff.mp ((hcont χ hH0).intervalIntegrable _ _)).indicator hmeas))
      ((continuous_const.mul (hcont χ hU0)).intervalIntegrable _ _) (fun t _ => ?_)
    by_cases ht : t ∈ {t : ℝ | U ≤ |t|}
    · rw [Set.indicator_of_mem ht, ← mul_div_assoc, div_le_div_iff₀ (hden hH0 t) (hden hU0 t)]
      have hU2 : U ^ 2 ≤ t ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hU0.le (show U ≤ |t| from ht) 2
      calc
        _ ≤ energy χ t * (2 * (H ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg H]) (sq_nonneg _)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (hden hU0 t).le)
  have hall :
      (∑ χ ∈ chars, ∫ t in (-T)..T, Set.indicator {t : ℝ | U ≤ |t|}
        (fun t => energy χ t / (H ^ 2 + t ^ 2)) t) ≤
      2 * ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, energy χ t / (U ^ 2 + t ^ 2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun χ _ => hpoint χ)).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro χ _ _
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg
      (by linarith) (fun t _ => div_nonneg (sq_nonneg _) (hden hU0 t).le))
  change _ ≤ 48 * Real.pi ^ 3 * (Y / H ^ 2) * sqSum / L
  refine hall.trans ((mul_le_mul_of_nonneg_left (hybrid_mean_square_window q N a hT hU1)
    (by norm_num)).trans ?_)
  calc
    _ ≤ 2 * ((8 * Real.pi ^ 3) / U ^ 2 * (3 * Y * L * sqSum)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweights (by positivity)) (by norm_num)
    _ = _ := by
      dsimp only [U]
      field_simp [hH0.ne', hL0.ne']
      ring

/-- For divisor-bounded coefficients the part of the display 5.1 integral
beyond H times a suitable logarithmic power has an arbitrary logarithmic
saving, uniformly over every subset of the characters. -/
theorem lemma34_large_height_tail_logarithmic (B A : ℝ) :
    ∃ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (q N : ℕ) [NeZero q]
      (chars : Finset (DirichletCharacter ℂ q)) (c : ℕ → ℂ),
      Thm4.CoeffBound c B → ∀ ⦃x Y H T : ℝ⦄,
      Real.exp 1 ≤ x → 0 ≤ Y → Y ≤ x → 1 ≤ H → 0 ≤ T →
      (q : ℝ) * H ≤ Y → (N : ℝ) ≤ 2 * Y →
      (∑ χ ∈ chars, ∫ t in (-T)..T,
        Set.indicator {t : ℝ | H * Real.log x ^ M ≤ |t|}
          (fun t => ‖∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) /
            (n : ℂ) ^ Thm4.half t‖ ^ 2 / (H ^ 2 + t ^ 2)) t) ≤
        C * (Y / H ^ 2) * Real.log x ^ (-A) := by
  let k : ℕ := ⌈2 * B⌉₊
  let D : ℕ := 2 ^ k
  let m : ℕ := ⌈A⌉₊
  let C : ℝ := 48 * Real.pi ^ 3 * (3 : ℝ) ^ D
  refine ⟨D + m, C, by dsimp [C]; positivity, ?_⟩
  intro q N _ chars c hc x Y H T hx hY hYx hH hT hqH hN
  let L := Real.log x
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let a (n : ℕ) : ℂ := c n / (n : ℂ) ^ (1 / 2 : ℂ)
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) :
      characterPolynomial χ a N t =
        ∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
    unfold characterPolynomial
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact critical_line_term n hn0 (c n) (χ n) t
  have hlog : 1 + Real.log (N : ℝ) ≤ 3 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | hp
    · simp only [h0, Nat.cast_zero, Real.log_zero, add_zero]
      linarith
    · have hp' : (0 : ℝ) < N := by exact_mod_cast hp
      have h := Real.log_le_log hp' (hN.trans (by linarith : 2 * Y ≤ 2 * x))
      rw [Real.log_mul (by norm_num) hx0.ne'] at h
      have hl2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      dsimp [L] at hL ⊢
      linarith
  have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hp
    · norm_num [h0]
    · linarith [Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ N)]
  have hmoment : (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) ≤ (3 * L) ^ D := by
    refine (Finset.sum_le_sum (g := fun n : ℕ => ((n.divisors.card : ℕ) : ℝ) ^ k / n)
      (fun n hn => ?_)).trans ((EnergyLogC165.harmonicDivisorMoment_le k N).trans ?_)
    · have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      simp only [a]
      rw [critical_line_coefficient_norm_sq n (by exact_mod_cast hn0) (c n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        _ ≤ ((((n.divisors.card : ℕ) : ℝ) ^ B) ^ 2) :=
          pow_le_pow_left₀ (norm_nonneg _) (hc n) 2
        _ = ((n.divisors.card : ℕ) : ℝ) ^ (B * (2 : ℕ)) :=
          (Real.rpow_mul_natCast (by positivity) B 2).symm
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le
          · exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩
          · simpa only [k, Nat.cast_ofNat, mul_comm] using (Nat.le_ceil (2 * B))
    · exact pow_le_pow_left₀ hlog0 hlog D
  have htail := lemma34_large_height_tail chars a hT hH (one_le_pow₀ hL : 1 ≤ L ^ (D + m))
    hY hqH hN
  simp_rw [hpoly] at htail
  refine htail.trans ?_
  calc
    _ ≤ 48 * Real.pi ^ 3 * (Y / H ^ 2) * (3 * L) ^ D / L ^ (D + m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmoment (by positivity)) (by positivity)
    _ = C * (Y / H ^ 2) * L ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg hL0.le, Real.rpow_natCast, mul_pow, pow_add]
      dsimp [C]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (Nat.le_ceil A))) (by positivity)

end LeanLab.BHP1997.Lemma30

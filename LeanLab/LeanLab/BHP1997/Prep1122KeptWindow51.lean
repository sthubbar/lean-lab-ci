import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
open scoped ComplexConjugate

/-- A Dirichlet polynomial window integrand of 5.1 on page 43 is continuous in t when the
frequencies are positive integers and T0 is positive. PROVED. -/
theorem upK_window_continuous (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (d : ℕ → ℂ) {T0 : ℝ}
    (hT : 0 < T0) :
    Continuous (fun t : ℝ => ‖∑ m ∈ s, d m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T0 ^ 2 + t ^ 2)) := by
  refine Continuous.div ?_ (by fun_prop) (fun t => by positivity)
  refine (continuous_norm.comp (continuous_finsetSum _ fun m hm => ?_)).pow 2
  refine continuous_const.div ?_ (fun t => ?_)
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hs m hm))
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hs m hm))

/-- Cauchy Schwarz over a finite family of pieces inside the 5.1 integral of page 43: the
integral for a sum of |S| coefficient sequences is at most |S| times the sum of the integrals.
This is the step that lets a log power number of dyadic boxes be absorbed, since A in 5.1 is
arbitrary. PROVED. -/
theorem upK_window_cs {ι : Type*} (S : Finset ι) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0)
    (c : ι → ℕ → ℂ) {T0 a b : ℝ} (hT : 0 < T0) (hab : a ≤ b) :
    ∫ t in a..b, ‖∑ m ∈ s, (∑ i ∈ S, c i m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T0 ^ 2 + t ^ 2) ≤
      (S.card : ℝ) * ∑ i ∈ S, ∫ t in a..b,
        ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T0 ^ 2 + t ^ 2) := by
  have hpt : ∀ t : ℝ,
      ‖∑ m ∈ s, (∑ i ∈ S, c i m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T0 ^ 2 + t ^ 2) ≤
        (S.card : ℝ) * ∑ i ∈ S,
          ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T0 ^ 2 + t ^ 2) := by
    intro t
    have hD : 0 < T0 ^ 2 + t ^ 2 := by positivity
    have hsw : ∑ m ∈ s, (∑ i ∈ S, c i m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ∑ i ∈ S, ∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_div _ _ _
    rw [hsw, ← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hD.le
    calc ‖∑ i ∈ S, ∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ (∑ i ∈ S, ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hint : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T0 ^ 2 + t ^ 2))
        volume a b := fun i _ =>
    (upK_window_continuous s hs (c i) hT).intervalIntegrable a b
  have hL : IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ s, (∑ i ∈ S, c i m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        (T0 ^ 2 + t ^ 2)) volume a b :=
    (upK_window_continuous s hs (fun m => ∑ i ∈ S, c i m) hT).intervalIntegrable a b
  calc _ ≤ ∫ t in a..b, (S.card : ℝ) * ∑ i ∈ S,
          ‖∑ m ∈ s, c i m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T0 ^ 2 + t ^ 2) :=
        intervalIntegral.integral_mono_on hab hL
          ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
            upK_window_continuous s hs (c i) hT)).intervalIntegrable a b) (fun t _ => hpt t)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]

/-- Pages 43 and 44, display 5.1. The negative-height moment for real
coefficients equals the positive-height moment after inverting the excluded
characters. -/
theorem nonprincipal_window_reflection51 {q : ℕ}
    (E : Finset (DirichletCharacter ℂ q)) (J : Finset ℕ) (c : ℕ → ℝ) (T Y : ℝ) :
    let f (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      ‖∑ m ∈ J, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
    (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E.image Inv.inv).filter (· ≠ 1),
      ∫ t in (-Y)..0, f χ t) =
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (· ≠ 1),
      ∫ t in 0..Y, f χ t := by
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖∑ m ∈ J, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  change (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E.image Inv.inv).filter (· ≠ 1),
      ∫ t in (-Y)..0, f χ t) =
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (· ≠ 1),
      ∫ t in 0..Y, f χ t
  symm
  apply Finset.sum_equiv (Equiv.inv (DirichletCharacter ℂ q))
  · intro χ
    have himage : χ⁻¹ ∈ E.image Inv.inv ↔ χ ∈ E := by
      constructor
      · intro h
        obtain ⟨ψ, hψ, hEq⟩ := Finset.mem_image.mp h
        exact inv_injective hEq ▸ hψ
      · intro h
        exact Finset.mem_image.mpr ⟨χ, h, rfl⟩
    change χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (· ≠ 1) ↔
      χ⁻¹ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E.image Inv.inv).filter (· ≠ 1)
    simp [himage]
  · intro χ _
    change (∫ t in 0..Y, f χ t) = ∫ t in (-Y)..0, f χ⁻¹ t
    have hchange := intervalIntegral.integral_comp_neg (a := 0) (b := Y) (f χ⁻¹)
    rw [neg_zero] at hchange
    rw [← hchange]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    dsimp [f]
    let s : ℂ := 1 / 2 + (t : ℂ) * I
    have hs : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by
      norm_num [s, map_ofNat, map_mul, map_add, ofReal_neg, mul_neg, neg_mul]
    have hterm (m : ℕ) :
        (c m : ℂ) * χ⁻¹ (m : ZMod q) / (m : ℂ) ^ conj s =
        conj ((c m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) := by
      have hpow : (m : ℂ) ^ conj s = conj ((m : ℂ) ^ s) := by
        simpa only [map_natCast, starRingEnd_apply, star_star] using Complex.cpow_conj
          (m : ℂ) s (by simpa only [Complex.natCast_arg] using Real.pi_ne_zero.symm)
      have hχ := MulChar.star_apply' χ (m : ZMod q)
      change conj (χ (m : ZMod q)) = χ⁻¹ (m : ZMod q) at hχ
      rw [map_div₀, map_mul, Complex.conj_ofReal, hχ, hpow]
    rw [hs, neg_sq]
    simp_rw [hterm]
    rw [← map_sum, Complex.norm_conj]

end LeanLab.BHP1997.DecompC165d

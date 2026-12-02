import LeanLab.HelfgottMajor.SPLIT_residue_bound_of_combined_value_budget

/-!
The conductor five residue estimate from the character sums of period five.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real Finset Complex SplitGaussian123

private theorem mod_five_char_values (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (0 : ZMod 5) = 0 ∧
    χ (3 : ZMod 5) = χ (2 : ZMod 5) ^ 3 ∧
    χ (4 : ZMod 5) = χ (2 : ZMod 5) ^ 2 ∧
    (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I ∨ χ (2 : ZMod 5) = -I) := by
  set a := χ (2 : ZMod 5) with ha
  have h0 : χ (0 : ZMod 5) = 0 := by
    apply χ.map_nonunit
    change ¬ IsUnit ((0 : ℕ) : ZMod 5)
    rw [ZMod.isUnit_iff_coprime 0 5]
    decide
  have h2 : χ (4 : ZMod 5) = a ^ 2 := by
    rw [← map_pow]
    rfl
  have h3 : χ (3 : ZMod 5) = a ^ 3 := by
    rw [← map_pow]
    rfl
  have h4 : a ^ 4 = 1 := by
    rw [← map_pow]
    exact map_one χ
  have hab : a ≠ 1 := by
    intro h
    have hc := Residue123.psum_add_period χ hχ 0
    have h12 : (1 : ZMod 5) + 1 = 2 := by norm_num
    have h13 : (1 : ZMod 5) + 2 = 3 := by norm_num
    have h14 : (1 : ZMod 5) + 3 = 4 := by norm_num
    have h15 : (1 : ZMod 5) + 4 = 0 := by decide
    have h4 : (1 : ℂ) + 1 + 1 + 1 = 0 := by
      simpa [Finset.sum_range_succ, h12, h13, h14, h15, h0, h2, h3, ← ha, h] using hc
    norm_num at h4
  refine ⟨h0, h3, h2, ?_⟩
  have hp : (a - 1) * (a + 1) * ((a - I) * (a + I)) = 0 := by
    calc
      _ = a ^ 4 - 1 := by ring_nf; simp [Complex.I_sq, add_comm]
      _ = 0 := sub_eq_zero.mpr h4
  rcases mul_eq_zero.mp hp with hh | hh
  · rcases mul_eq_zero.mp hh with h | h
    · exact (hab (sub_eq_zero.mp h)).elim
    · exact Or.inl (eq_neg_of_add_eq_zero_left h)
  · rcases mul_eq_zero.mp hh with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))

private theorem mod_five_partials (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (n : ℕ) :
    let a := χ (2 : ZMod 5)
    let A := ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 5)
    A = if n % 5 = 1 then 1
      else if n % 5 = 2 then 1 + a
      else if n % 5 = 3 then 1 + a + a ^ 3
      else 0 := by
  obtain ⟨h0, h3, h2, ha⟩ := mod_five_char_values χ hχ
  dsimp only
  rw [Residue123.sum_Icc_eq_psum, Residue123.psum_mod χ hχ]
  have h12 : (1 : ZMod 5) + 1 = 2 := by norm_num
  have h13 : (1 : ZMod 5) + 2 = 3 := by norm_num
  have h14 : (1 : ZMod 5) + 3 = 4 := by norm_num
  set k := n % 5
  have hk : k < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases k <;> simp [Finset.sum_range_succ, h12, h13, h14, h2, h3]
  rcases ha with h | h | h <;> simp [h, pow_succ]


private theorem mod_five_partial_norm (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Icc 1 n, χ (m : ZMod 5)‖ ≤
      if χ (2 : ZMod 5) = -1 then (1 : ℝ) else 3 / 2 := by
  have hpowI : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hpowNegI : (-I) ^ 3 = I := by rw [show (-I) ^ 3 = -(I ^ 3) by ring, hpowI, neg_neg]
  have hI : I ≠ -1 := by intro h; have e := congrArg Complex.re h; norm_num at e
  have hnI : -I ≠ -1 := by intro h; have e := congrArg Complex.re h; norm_num at e
  have hn {z : ℂ} (hre : z.re = 1) (him : z.im = 1 ∨ z.im = -1) : ‖z‖ ≤ 3 / 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
    rcases him with him | him <;> rw [him] <;> norm_num
  have hp := mod_five_partials χ hχ n
  dsimp only at hp
  rw [hp]
  obtain ⟨_, _, _, ha⟩ := mod_five_char_values χ hχ
  rcases ha with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · rw [h, ite_eq_right hI, hpowI]
    have hplus := hn (z := 1 + I) (by norm_num [Complex.add_re]) (Or.inl (by norm_num [Complex.add_im]))
    split_ifs <;> first | exact hplus | norm_num
  · rw [h, ite_eq_right hnI, hpowNegI]
    have hplus := hn (z := 1 + -I) (by norm_num [Complex.add_re]) (Or.inr (by norm_num [Complex.add_im]))
    split_ifs <;> first | exact hplus | norm_num

set_option maxHeartbeats 450000 in
private theorem mod_five_re_L_lower (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    (if χ (2 : ZMod 5) = -1 then (5 : ℝ) / 12 else 1 / 2) ≤
      (DirichletCharacter.LFunction χ 1).re := by
  let d (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
  have hd (n : ℕ) : d n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    dsimp only [d]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    <;> ring
  have hd0 (n : ℕ) : 0 ≤ d n := by rw [hd]; positivity
  have hdle (a b : ℕ) (h : a ≤ b) : d b ≤ d a := by
    rw [hd, hd]
    apply one_div_le_one_div_of_le (by positivity)
    have hx : (a : ℝ) ≤ b := by exact_mod_cast h
    gcongr
  let A (n : ℕ) := ∑ m ∈ Icc 1 n, χ (m : ZMod 5)
  let f (n : ℕ) : ℂ := A (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) -
    ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hf (n : ℕ) : (f n).re = (A (n + 1)).re * d n := by
    have h : (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) -
        ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))) = (d n : ℂ) := by
      rw [Complex.cpow_neg_one, Complex.cpow_neg_one]
      simp only [d, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        Complex.ofReal_one, Complex.ofReal_ofNat]
    dsimp only [f]
    rw [h]
    simp [Complex.mul_re]
  have hA (n : ℕ) : ‖A n‖ ≤ 3 / 2 := by
    apply (mod_five_partial_norm χ hχ n).trans
    split_ifs <;> norm_num
  have hs : Summable f := Summable.of_norm (by
    simpa [f] using StripBound123.tail_summable hA
      (s := (1 : ℂ)) (by norm_num) 0)
  have hL : DirichletCharacter.LFunction χ 1 = ∑' n, f n :=
    StripBound123.LFunction_eq_tsum χ hχ (s := 1) (by norm_num)
  have hre : Summable (fun n => (f n).re) := Complex.reCLM.summable hs
  let g (p : ℕ × Fin 5) := (f (p.1 * 5 + p.2.val)).re
  have hg : Summable g := (Nat.divModEquiv 5).symm.summable_iff.mpr hre
  let G (k : ℕ) : ℝ := ∑ j : Fin 5, g (k, j)
  have hsum : (∑' n, (f n).re) = ∑' k, G k := by
    rw [← (Nat.divModEquiv 5).symm.tsum_eq (fun n => (f n).re)]
    change (∑' p, g p) = _
    rw [hg.tsum_prod]
    congr 1
    ext k
    exact tsum_fintype _
  have hGsum : Summable G := by
    simpa only [G, tsum_fintype] using hg.prod
  have hblock (k : ℕ) :
      G k = d (k * 5) + (1 + χ (2 : ZMod 5)).re * d (k * 5 + 1) +
        (1 + χ (2 : ZMod 5) + χ (2 : ZMod 5) ^ 3).re * d (k * 5 + 2) := by
    have hcalc (j : Fin 5) : (f (k * 5 + j.val)).re =
        (if j = 0 then 1 else if j = 1 then (1 + χ (2 : ZMod 5)).re
          else if j = 2 then (1 + χ (2 : ZMod 5) + χ (2 : ZMod 5) ^ 3).re else 0) *
            d (k * 5 + j.val) := by
      rw [hf]
      have hp := mod_five_partials χ hχ (k * 5 + j.val + 1)
      change A _ = _ at hp
      rw [hp, add_assoc, Nat.mul_add_mod_self_right]
      fin_cases j <;> norm_num [Complex.add_re]
    dsimp only [G, g]
    simp_rw [hcalc]
    norm_num [Fin.sum_univ_succ, add_assoc]
  have hpowI : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hpowNegI : (-I) ^ 3 = I := by rw [show (-I) ^ 3 = -(I ^ 3) by ring, hpowI, neg_neg]
  have hI : I ≠ -1 := by intro h; have e := congrArg Complex.re h; norm_num at e
  have hnI : -I ≠ -1 := by intro h; have e := congrArg Complex.re h; norm_num at e
  rw [hL, Complex.re_tsum hs, hsum]
  calc
    _ ≤ G 0 := by
      rw [hblock]
      obtain ⟨_, _, _, ha⟩ := mod_five_char_values χ hχ
      rcases ha with h | h | h
      · norm_num [h, d, Complex.add_re]
      · rw [h, ite_eq_right hI, hpowI]
        norm_num [d, Complex.add_re, Complex.neg_re]
      · rw [h, ite_eq_right hnI, hpowNegI]
        norm_num [d, Complex.add_re, Complex.neg_re]
    _ ≤ _ := by
      apply hGsum.le_tsum 0
      intro k hk
      rw [hblock]
      obtain ⟨_, _, _, ha⟩ := mod_five_char_values χ hχ
      rcases ha with h | h | h
      · norm_num [h, Complex.add_re]
        linarith only [hdle (k * 5) (k * 5 + 2) (by omega)]
      · rw [h, hpowI]
        simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.neg_re, add_zero, neg_zero, one_mul]
        exact add_nonneg (add_nonneg (hd0 _) (hd0 _)) (hd0 _)
      · rw [h, hpowNegI]
        simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.neg_re, add_zero, neg_zero, one_mul]
        exact add_nonneg (add_nonneg (hd0 _) (hd0 _)) (hd0 _)

/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.18,
4.19 and 4.23. Grouping the Abel series by its period and estimating
the derivative by Cauchy's inequality gives the residue bound modulo five. -/
theorem residue_log_derivative_bound_mod_five (χ : DirichletCharacter ℂ 5)
    (hχ : χ.IsPrimitive) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ (by decide)) := by
  have hq : (5 : ℕ) ≠ 1 := by decide
  have hχ' := Residue123.ne_one_of_isPrimitive χ hχ hq
  let M : ℝ := if χ (2 : ZMod 5) = -1 then 1 else 3 / 2
  have hM : (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod 5)‖) ≤ M := by
    apply ciSup_le
    exact mod_five_partial_norm χ hχ'
  have hL := mod_five_re_L_lower χ hχ'
  have hLpos : 0 < (DirichletCharacter.LFunction χ 1).re := by
    split_ifs at hL <;> linarith
  have ha : √(3 : ℝ) ≤ 1.733 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hb : √((3 : ℝ) / 2) ≤ 1.225 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hratio : 4 * √3 * √M ≤ 17 * (DirichletCharacter.LFunction χ 1).re := by
    dsimp only [M]
    split_ifs at hL ⊢ with h
    · rw [Real.sqrt_one]
      linarith only [hL, ha]
    · have hB : √(3 : ℝ) * √((3 : ℝ) / 2) ≤ 1.733 * 1.225 := by gcongr
      linarith only [hL, hB]
  exact residue_bound_of_combined_value_budget χ hχ hq M hM hLpos hratio

end LeanLab.HelfgottMajor

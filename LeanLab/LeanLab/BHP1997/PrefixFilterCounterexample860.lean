/-
P0069 page 3, display 1.8. A finite counterexample to the
lab comparison of the prefix norm with the full norm.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF9781
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower
namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

private theorem mod_three_nonprincipal_character :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ χ (19 : ZMod 3) = 1 ∧ χ (29 : ZMod 3) = -1 := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3]
    decide
  have : Nontrivial (DirichletCharacter ℂ 3) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
  have h2 : χ (2 : ZMod 3) ≠ 1 := by
    intro h
    apply hχ
    apply DFunLike.ext
    intro z
    have hz : z = 0 ∨ z = 1 ∨ z = 2 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hz with rfl | rfl | rfl
    · exact (χ.map_nonunit not_isUnit_zero).trans
        ((1 : DirichletCharacter ℂ 3).map_nonunit not_isUnit_zero).symm
    · simp
    · rw [h, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (2 : ZMod 3) ≠ 0))]
  have hm : χ (2 : ZMod 3) * χ 2 = 1 := by
    rw [← map_mul, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  have hsplit : (χ (2 : ZMod 3) - 1) * (χ 2 + 1) = 0 := by
    calc
      _ = χ (2 : ZMod 3) * χ 2 - 1 := by ring
      _ = 0 := by rw [hm, sub_self]
  have hsign : χ (2 : ZMod 3) = -1 := by
    rcases mul_eq_zero.mp hsplit with he | he
    · exact (h2 (sub_eq_zero.mp he)).elim
    · linear_combination he
  rw [show (19 : ZMod 3) = 1 by decide, show (29 : ZMod 3) = 2 by decide]
  exact ⟨χ, hχ, map_one _, hsign⟩

/-- The arbitrary normalization allowed by the lab prefix comparison
can keep two primes whose twisted coefficients cancel in the full
interval. P0069 page 3, display 1.8, concerns the prefixes of its
specified coefficient. This witness addresses the lab comparison. -/
theorem upper_prefix_filter_counterexample {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (x : ℝ) (lam : ℝ → ℕ → ℝ) (χ : DirichletCharacter ℂ 3),
      x ^ (11 / 20 + ε) = 16 ∧ (3 : ℝ) ≤ Real.log x ^ (2 : ℝ) ∧ χ ≠ 1 ∧
      (∀ x' k, |lam x' k| ≤ 1) ∧
      (∃ X : ℝ, ∀ x', X ≤ x' → ∀ k, 1 ≤ lam x' k) ∧
      ‖∑ k ∈ (rightInterval ε x).filter (fun k : ℕ => (k : ℝ) ≤ 24),
        (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)‖ = 1 ∧
      ‖∑ k ∈ rightInterval ε x, (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)‖ = 0 := by
  classical
  let θ := 11 / 20 + ε
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  let x := (16 : ℝ) ^ θ⁻¹
  have hY : x ^ θ = 16 := by
    dsimp only [x]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hx16 : (16 : ℝ) ≤ x := by
    have hθinv : (1 : ℝ) ≤ θ⁻¹ := (one_le_inv₀ hθ).mpr hθ1
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hθinv
  have hlog16 : (2 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have hlog : (2 : ℝ) ≤ Real.log x := hlog16.trans (Real.log_le_log (by norm_num) hx16)
  have hq : (3 : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (Real.log x - 2)]
  have hJ : rightInterval ε x = Finset.Ioc 16 32 := by
    change Finset.Ioc ⌊x ^ θ⌋₊ ⌊2 * x ^ θ⌋₊ = _
    rw [hY]
    norm_num
  let R (k : ℕ) := upperRawWeight ε 16 k
  have hraw (k : ℕ) (hk : k = 19 ∨ k = 29) : 1 ≤ R k := by
    have hkJ : k ∈ rightInterval ε x := by rw [hJ]; rcases hk with rfl | rfl <;> decide
    have hp : k.Prime := by rcases hk with rfl | rfl <;> decide
    have hmaj := upper_prime_le_norm_coeff hε (show (4 : ℝ) ≤ x by linarith)
      (lam := fun _ _ => (1 : ℝ)) hkJ le_rfl
    change primeWeight k ≤ (if 2 ≤ x ^ θ ∧ k ∈ rightInterval ε x then
      1 * upperRawWeight ε (x ^ θ) k else 0) at hmaj
    rw [hY, ite_eq_left (show 2 ≤ (16 : ℝ) ∧ k ∈ rightInterval ε x from ⟨by norm_num, hkJ⟩)] at hmaj
    simpa only [primeWeight, hp, ite_true, one_mul, R] using hmaj
  let lam (x' : ℝ) (k : ℕ) :=
    if x' = x then if k = 19 ∨ k = 29 then (R k)⁻¹ else 0 else 1
  obtain ⟨χ, hχ, h19, h29⟩ := mod_three_nonprincipal_character
  have hterm (k : ℕ) (hk : k ∈ rightInterval ε x) :
      (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3) =
        if k = 19 ∨ k = 29 then χ (k : ZMod 3) else 0 := by
    change (↑(if 2 ≤ x ^ θ ∧ k ∈ rightInterval ε x then
      lam x k * upperRawWeight ε (x ^ θ) k else 0) : ℂ) * χ (k : ZMod 3) = _
    rw [hY, ite_eq_left ⟨by norm_num, hk⟩]
    by_cases hs : k = 19 ∨ k = 29
    · have hpos : 0 < R k := zero_lt_one.trans_le (hraw k hs)
      simp only [lam, ite_eq_left rfl, ite_eq_left hs, ← show R k = upperRawWeight ε 16 k from rfl,
        inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]
    · simp [lam, hs]
  refine ⟨x, lam, χ, hY, hq, hχ, ?_, ?_, ?_, ?_⟩
  · intro x' k
    by_cases hx' : x' = x
    · by_cases hk : k = 19 ∨ k = 29
      · have hpos : 0 < R k := zero_lt_one.trans_le (hraw k hk)
        simp only [lam, ite_eq_left hx', ite_eq_left hk, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        exact (inv_le_inv₀ hpos zero_lt_one).mpr (hraw k hk) |>.trans_eq inv_one
      · simp [lam, hx', hk]
    · simp [lam, hx']
  · refine ⟨x + 1, fun x' hx' k => ?_⟩
    rw [show lam x' k = 1 from ite_eq_right (by linarith : x' ≠ x)]
  · have hI : ({19} : Finset ℕ) ⊆ (rightInterval ε x).filter (fun k : ℕ => (k : ℝ) ≤ 24) := by
      intro k hk
      have hk19 : k = 19 := Finset.mem_singleton.mp hk
      subst k
      rw [Finset.mem_filter, hJ]
      norm_num
    have heq : (∑ k ∈ (rightInterval ε x).filter (fun k : ℕ => (k : ℝ) ≤ 24),
        (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)) =
          (∑ k ∈ ({19} : Finset ℕ), (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)) := by
      symm
      apply Finset.sum_subset hI
      intro k hk h19'
      obtain ⟨hkJ, hcut⟩ := Finset.mem_filter.mp hk
      have hk29 : k ≠ 29 := by intro e; subst k; norm_num at hcut
      rw [hterm k hkJ, ite_eq_right (fun h => h.elim (fun e => h19' (Finset.mem_singleton.mpr e)) hk29)]
    rw [heq, Finset.sum_singleton, hterm 19 (by rw [hJ]; decide)]
    simpa using congrArg norm h19
  · have hI : ({19, 29} : Finset ℕ) ⊆ rightInterval ε x := by
      intro k hk
      rw [hJ]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> decide
    have heq : (∑ k ∈ rightInterval ε x, (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)) =
        (∑ k ∈ ({19, 29} : Finset ℕ), (upperNormCoeff ε lam x k : ℂ) * χ (k : ZMod 3)) := by
      symm
      apply Finset.sum_subset hI
      intro k hk hn
      rw [hterm k hk, ite_eq_right]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hn
    rw [heq, Finset.sum_pair (by decide : (19 : ℕ) ≠ 29),
      hterm 19 (by rw [hJ]; decide), hterm 29 (by rw [hJ]; decide)]
    norm_num [h19, h29]

/-- With the cited Theorem 4 and Lemma 9 available, the exact lab
prefix comparison is false. P0069 page 3, display 1.8, allows a
separate error bound for every prefix of the chosen coefficient. -/
theorem upper_prefix_filter_bound_refuted (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_prefix_filter_bound) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 9
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := by norm_num [ε]
  obtain ⟨x, lam, χ, hY, hq, hχ, hlam, hlarge, hpre, hfull⟩ :=
    upper_prefix_filter_counterexample hε hε8
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  have hlarge' : ∃ X : ℝ, ∀ y : ℝ, X ≤ y → ∀ k ∈ rightInterval ε y, 1 ≤ lam y k := by
    obtain ⟨X, hX⟩ := hlarge
    exact ⟨X, fun y hy k _ => hX y hy k⟩
  have hcut : (24 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by rw [hY]; norm_num
  have hc := h h4 h9 hω hz hε hε8 (δ := 1) (by norm_num)
    (lam := lam) (Λ := 1) hlam hlarge' (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ 24 hcut
  rw [hpre, hfull] at hc
  norm_num at hc

/-- The same cancellation witness violates the exact nonnegative
cross-term leaf under the cited Theorem 4 and Lemma 9.
P0069 page 3, display 1.8, uses separate prefix sums. -/
theorem upper_prefix_cross_term_refuted (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_prefix_filter_mid_lower_cross_term) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 9
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := by norm_num [ε]
  obtain ⟨x, lam, χ, hY, hq, hχ, hlam, hlarge, hpre, hfull⟩ :=
    upper_prefix_filter_counterexample hε hε8
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  have hlarge' : ∃ X : ℝ, ∀ y : ℝ, X ≤ y → ∀ k ∈ rightInterval ε y, 1 ≤ lam y k := by
    obtain ⟨X, hX⟩ := hlarge
    exact ⟨X, fun y hy k _ => hX y hy k⟩
  have hcut : x ^ (11 / 20 + ε) ≤ (24 : ℝ) ∧ 24 ≤ 3 / 2 * x ^ (11 / 20 + ε) := by
    rw [hY]
    norm_num
  have hscale : 2 ≤ x ^ (11 / 20 + ε) := by rw [hY]; norm_num
  have hc := h h4 h9 hω hz hε hε8 (δ := 1) (by norm_num)
    (lam := lam) (Λ := 1) hlam hlarge' (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ 24 hcut hscale
  let P : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ 24),
    (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  let R : ℂ := ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => ¬(m : ℝ) ≤ 24),
    (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  have hsplit := LEAF_prefix_filter_mid_lower_sum_split (ε := ε) (x := x) (t := 24) lam 3 χ
  rw [hsplit] at hfull
  change ‖P + R‖ = 0 at hfull
  change ‖P‖ = 1 at hpre
  change 0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 at hc
  have hsquare := Complex.normSq_add P R
  simp only [Complex.normSq_eq_norm_sq, hfull, hpre] at hsquare
  nlinarith


end LeanLab.BHP1997.DecompC165d

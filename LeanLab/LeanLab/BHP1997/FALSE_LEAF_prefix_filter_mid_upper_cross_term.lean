/-
Refutation in Lean of the LEAF `LEAF_prefix_filter_mid_upper_cross_term` of
BHP1997/SPLIT_LEAF_prefix_filter_mid_upper, conditional on its cited inputs
`Thm4.Theorem4Paper` and `MeanValue132.Lemma9` (which are parameters of the leaf).

At the common middle endpoint `t = 3/2 * x^(11/20+eps)` with `x^(11/20+eps) = 16`, the
kept-prefix sum has norm one while the full twisted sum vanishes at modulus 3; hence the
discarded suffix equals minus the prefix, and the displayed cross-variation expression is
negative.  The counterexample uses only the finite weight construction and no prime input.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

private theorem prefix_counterexample_scale_r8w5 (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    let x : ℝ := (16 : ℝ) ^ θ⁻¹
    16 ≤ x ∧ x ^ θ = 16 ∧ (3 : ℝ) ≤ Real.log x ^ (2 : ℝ) := by
  intro x
  have he : (1 : ℝ) ≤ θ⁻¹ := by simpa only [one_div] using (one_le_div hθ).mpr hθ1
  have hx16 : 16 ≤ x := by
    change (16 : ℝ) ≤ (16 : ℝ) ^ θ⁻¹
    calc
      _ = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) he
  have hY : x ^ θ = 16 := by
    change ((16 : ℝ) ^ θ⁻¹) ^ θ = 16
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : 2 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    rw [hlog16] at h
    linarith
  refine ⟨hx16, hY, ?_⟩
  rw [Real.rpow_ofNat]
  exact (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hlog 2)

private theorem prefix_counterexample_char_r8w5 :
    ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ χ (19 : ZMod 3) = 1 ∧ χ (29 : ZMod 3) = -1 := by
  let χ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  have hχ19 : χ (19 : ZMod 3) = 1 := by
    have h : (19 : ZMod 3) = 1 := by decide
    rw [h, map_one]
  have hχ29 : χ (29 : ZMod 3) = -1 := by
    have h : (29 : ZMod 3) = 2 := by decide
    have hs : ¬ IsSquare (2 : ZMod 3) := by
      rintro ⟨a, ha⟩
      have hv := ZMod.val_lt a
      have hd : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases hd with hd | hd | hd
      · have he : a = (0 : ZMod 3) := by
          apply (ZMod.val_injective 3)
          convert hd using 1 <;> decide
        rw [he] at ha
        exact (by decide : (2 : ZMod 3) ≠ 0 * 0) ha
      · have he : a = (1 : ZMod 3) := by
          apply (ZMod.val_injective 3)
          convert hd using 1 <;> decide
        rw [he] at ha
        exact (by decide : (2 : ZMod 3) ≠ 1 * 1) ha
      · have he : a = (2 : ZMod 3) := by
          apply (ZMod.val_injective 3)
          convert hd using 1 <;> decide
        rw [he] at ha
        exact (by decide : (2 : ZMod 3) ≠ 2 * 2) ha
    have hq : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hs
    change ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) _ = _
    rw [h, MulChar.ringHomComp_apply, hq]
    norm_num
  have hχ : χ ≠ 1 := by
    intro h
    have hu : IsUnit (29 : ZMod 3) := (by decide : (29 : ZMod 3) ≠ 0).isUnit
    rw [h, MulChar.one_apply hu] at hχ29
    norm_num at hχ29
  exact ⟨χ, hχ, hχ19, hχ29⟩

private theorem upper_normalized_middle_prefix_at_scale_r8w5
    {ε x : ℝ} (hε : 0 < ε) (hx1 : 1 ≤ x) (hY : x ^ (11 / 20 + ε) = 16) :
    ∃ (lam : ℝ → ℕ → ℝ) (χ : DirichletCharacter ℂ 3), χ ≠ 1 ∧
      (∀ y m, |lam y m| ≤ 1) ∧
      (∃ X : ℝ, ∀ y : ℝ, X ≤ y → ∀ m ∈ rightInterval ε y, 1 ≤ lam y m) ∧
      let t := 3 / 2 * x ^ (11 / 20 + ε)
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)‖ = 1 ∧
      ‖∑ m ∈ rightInterval ε x,
        (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)‖ = 0 := by
  classical
  let J := rightInterval ε x
  have hJ : J = Finset.Ioc 16 32 := by
    change rightInterval ε x = _
    rw [rightInterval, hY, show (2 : ℝ) * 16 = 32 by norm_num]
    simp only [Nat.floor_ofNat]
  have h19 : 19 ∈ J := by rw [hJ]; decide
  have h29 : 29 ∈ J := by rw [hJ]; decide
  have hp19 : Nat.Prime 19 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hraw (m : ℕ) (hm : m ∈ J) (hp : m.Prime) : 1 ≤ upperRawWeight ε 16 m := by
    have h := upper_prime_le_rough hε hx1 hm
    rw [hY, upper_rough_four_term ε (by norm_num : (1 : ℝ) ≤ 16), primeWeight, ite_eq_left hp] at h
    exact h.trans (upper_four_term_le_raw ε 16 m)
  let F : Finset ℕ := {19, 29}
  have hrawF (m : ℕ) (hm : m ∈ F) : 1 ≤ upperRawWeight ε 16 m := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hraw _ h19 hp19
    · exact hraw _ h29 hp29
  let lam (y : ℝ) (m : ℕ) : ℝ :=
    if y = x then if m ∈ F then (upperRawWeight ε 16 m)⁻¹ else 0 else 1
  have hlam (y : ℝ) (m : ℕ) : |lam y m| ≤ 1 := by
    unfold lam
    split
    · split
      · rename_i hm
        have h := hrawF m hm
        rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
        simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) h
      · norm_num
    · norm_num
  have hev : ∃ X : ℝ, ∀ y : ℝ, X ≤ y → ∀ m ∈ rightInterval ε y, 1 ≤ lam y m := by
    refine ⟨x + 1, fun y hy m hm => ?_⟩
    have hne : y ≠ x := by intro h; linarith
    simp [lam, hne]
  obtain ⟨χ, hχ, hχ19, hχ29⟩ := prefix_counterexample_char_r8w5
  have hcoeff (m : ℕ) (hm : m ∈ J) : upperNormCoeff ε lam x m = if m ∈ F then 1 else 0 := by
    have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by rw [hY]; norm_num
    rw [upperNormCoeff, ite_eq_left ⟨hY2, hm⟩, hY]
    by_cases hmem : m ∈ F
    · simp only [lam, ite_eq_left rfl, ite_eq_left hmem]
      exact inv_mul_cancel₀ (by linarith [hrawF m hmem])
    · simp [lam, hmem]
  let t : ℝ := 3 / 2 * x ^ (11 / 20 + ε)
  have ht : t = 24 := by change 3 / 2 * x ^ (11 / 20 + ε) = _; rw [hY]; norm_num
  have hfin : F ⊆ J := by
    intro m hm
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact h19
    · exact h29
  have hF19 : 19 ∈ F := by simp [F]
  have hF29 : 29 ∈ F := by simp [F]
  let G := J.filter (fun m : ℕ => (m : ℝ) ≤ t)
  have hG19 : 19 ∈ G := Finset.mem_filter.mpr ⟨h19, by rw [ht]; norm_num⟩
  let Z (m : ℕ) : ℂ := (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  have htotal : (∑ m ∈ J, Z m) = 0 := by
    rw [← Finset.sum_subset hfin (fun m hm hn => by dsimp only [Z]; rw [hcoeff m hm, ite_eq_right hn]; simp)]
    rw [show F = insert 19 {29} by rfl, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Z, hcoeff 19 h19, hcoeff 29 h29, hF19, hF29, hχ19, hχ29]
  have hsmall : (∑ m ∈ G, Z m) = 1 := by
    have hsub : ({19} : Finset ℕ) ⊆ G := Finset.singleton_subset_iff.mpr hG19
    have hzero (m : ℕ) (hm : m ∈ G) (hm19 : m ∉ ({19} : Finset ℕ)) : Z m = 0 := by
      have hm' := Finset.mem_filter.mp hm
      have hn : m ∉ F := by
        intro h
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hm19 (Finset.mem_singleton_self 19)
        · rw [ht] at hm'
          norm_num at hm'
      dsimp only [Z]
      rw [hcoeff m hm'.1, ite_eq_right hn]
      simp
    rw [← Finset.sum_subset hsub hzero, Finset.sum_singleton]
    simp [Z, hcoeff 19 h19, hF19, hχ19]
  refine ⟨lam, χ, hχ, hlam, hev, ?_⟩
  change ‖∑ m ∈ G, Z m‖ = 1 ∧ ‖∑ m ∈ J, Z m‖ = 0
  simp [hsmall, htotal]

private theorem upper_normalized_middle_prefix_counterexample_r8w5 {ε : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (x : ℝ) (lam : ℝ → ℕ → ℝ) (χ : DirichletCharacter ℂ 3),
      2 ≤ x ^ (11 / 20 + ε) ∧ (3 : ℝ) ≤ Real.log x ^ (2 : ℝ) ∧ χ ≠ 1 ∧
      (∀ y m, |lam y m| ≤ 1) ∧
      (∃ X : ℝ, ∀ y : ℝ, X ≤ y → ∀ m ∈ rightInterval ε y, 1 ≤ lam y m) ∧
      let t := 3 / 2 * x ^ (11 / 20 + ε)
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)‖ = 1 ∧
      ‖∑ m ∈ rightInterval ε x,
        (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)‖ = 0 := by
  let θ : ℝ := 11 / 20 + ε
  let x : ℝ := (16 : ℝ) ^ θ⁻¹
  have hθ : 0 < θ := by dsimp [θ]; linarith only [hε]
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith only [hε8]
  obtain ⟨hx16, hY, hlog⟩ := prefix_counterexample_scale_r8w5 θ hθ hθ1
  change 16 ≤ x at hx16
  change x ^ (11 / 20 + ε) = 16 at hY
  change (3 : ℝ) ≤ Real.log x ^ (2 : ℝ) at hlog
  obtain ⟨lam, χ, hχ, hlam, hev, hsum⟩ :=
    upper_normalized_middle_prefix_at_scale_r8w5 hε ((by norm_num : (1 : ℝ) ≤ 16).trans hx16) hY
  refine ⟨x, lam, χ, ?_, hlog, hχ, hlam, hev, hsum⟩
  rw [hY]
  norm_num

/-- FALSE, conditional on the cited inputs Theorem 4 and Lemma 9: the LEAF
`LEAF_prefix_filter_mid_upper_cross_term` fails at the common middle endpoint. -/
theorem not_LEAF_prefix_filter_mid_upper_cross_term
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_prefix_filter_mid_upper_cross_term) := by
  intro h
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let ε : ℝ := 1 / 10 ^ 8
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := le_rfl
  obtain ⟨x, lam, χ, hY, hq, hχ, hb, hlo, hprefix, hfull⟩ :=
    upper_normalized_middle_prefix_counterexample_r8w5 hε hε8
  let Y := x ^ (11 / 20 + ε)
  let t := 3 / 2 * Y
  let S := rightInterval ε x
  let a (m : ℕ) := (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod 3)
  let p := ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ t), a m
  let s := ∑ m ∈ S.filter (fun m : ℕ => ¬(m : ℝ) ≤ t), a m
  have ht₂ : 3 / 2 * Y ≤ t ∧ t ≤ 2 * Y :=
    ⟨le_rfl, by dsimp [t]; linarith [show 2 ≤ Y from hY]⟩
  have hp : ‖p‖ = 1 := hprefix
  have hzero : p + s = 0 := by
    refine (Finset.sum_filter_add_sum_filter_not S (fun m : ℕ => (m : ℝ) ≤ t) a).trans ?_
    exact norm_eq_zero.mp hfull
  have hs : s = -p := by
    calc
      s = (p + s) - p := by abel
      _ = -p := by rw [hzero, zero_sub]
  have hdiag : (p * (starRingEnd ℂ) p).re = ‖p‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re (Complex.mul_conj p)
  have hcross : ¬ 0 ≤ 2 * (p * (starRingEnd ℂ) s).re + ‖s‖ ^ 2 := by
    rw [hs, map_neg, mul_neg, Complex.neg_re, norm_neg, hdiag, hp]
    norm_num
  exact hcross (h h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo (A := 2)
    (by norm_num) x 3 (by norm_num) hq χ hχ t ht₂ hY)

end LeanLab.BHP1997.DecompC165d

/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Lemma3SingularIntegral786
import LeanLab.Song2020.Consequences773

namespace LeanLab.Song2020.Lemma3RationalAssembly786

open LeanLab.Song2020.State1562 LeanLab.Zhan1991

noncomputable section

/-- Song page 3, Lemma 3. CONDITIONAL ON Zhan 1991 Theorems 2 and 3 and the
uniform rational major arc comparison with the finite model of page 271. -/
theorem lemma3_of_rational_arc_model786
    (h2 : Theorem2) (h3 : Theorem3)
    (hmajor : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ≥ d₀, ∃ A : ℝ, ∃ N : ℕ,
      ∀ n ≥ N, Odd n → ∀ y : ℝ,
        (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
        |(∫ α in majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d ∩ Set.Ioc (0 : ℝ) 1,
          gS n y α ^ 3 * eC (-(n * α))).re -
            singTrunc n (Real.log (n : ℝ) ^ d) *
              singInt n y (Real.log (n : ℝ) ^ 8 / y)| ≤
          A * (y ^ 2 / Real.log (n : ℝ) ^ 4)) :
    Lemma3 (7 / 8) := by
  obtain ⟨d₁, _, hm⟩ := hmajor
  obtain ⟨d₂, _, hr⟩ := Lemma3SingularIntegral786.rational_arc_model_error786
  obtain ⟨d₃, B, _, hB, N₃, hminor⟩ :=
    Lemma3MinorArcs786.gS_off_rational_arcs_of_zhan786 h2 h3
  obtain ⟨N₄, hN₄⟩ := Lemma3MinorArcs786.seven_eighths_log_budget786 0 0
  obtain ⟨X, hX⟩ := sitail_eventually 8 (7 / 8) (1 / 2) (by norm_num) (by norm_num)
  let d := max d₁ (max d₂ d₃)
  obtain ⟨A, N₁, hA⟩ := hm d (le_max_left _ _)
  obtain ⟨C, N₂, hC⟩ := hr d ((le_max_left d₂ d₃).trans (le_max_right _ _))
  let N := max (max N₁ N₂) (max (max N₃ N₄) ⌈X⌉₊)
  let arcs (n : ℕ) (y : ℝ) := majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN₂' : N₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN₃' : N₃ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hN₄' : N₄ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hNX : ⌈X⌉₊ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A + C + 4 * B, N, ?_⟩
  intro n hnodd hn y hy hy3
  obtain ⟨hn₂, hL₁, _, _, _⟩ := hN₄ n (hN₄'.trans hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hL₁
  have hy0 : 0 < y := (Real.rpow_pos_of_pos (by linarith : 0 < (n : ℝ)) _).trans_le hy
  have hy1 : 1 ≤ y := (Real.one_le_rpow hn1 (by norm_num)).trans hy
  have hsmall : Real.log (n : ℝ) ^ (8 : ℕ) ≤ 1 / 2 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
    have hnX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hNX.trans hn)
    have := hX (n : ℝ) hnX hn1
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using this
  have hw : Real.log (n : ℝ) ^ 2 / y ≤ Real.log (n : ℝ) ^ 8 / y :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hL₁ (by norm_num)) hy0.le
  have hw₂ : Real.log (n : ℝ) ^ 8 / y ≤ 1 / 2 := (div_le_iff₀ hy0).mpr
    (hsmall.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  let M := arcs n y
  let s := Mᶜ ∩ Set.Ioc (0 : ℝ) 1
  let F (α : ℝ) := gS n y α ^ 3 * eC (-(n * α))
  let I := ∫ α in M ∩ Set.Ioc (0 : ℝ) 1, F α
  let T := singTrunc n (Real.log (n : ℝ) ^ d) * singInt n y (Real.log (n : ℝ) ^ 8 / y)
  have herror : |I.re - T| ≤ A * (y ^ 2 / Real.log (n : ℝ) ^ 4) :=
    hA n (hN₁'.trans hn) hnodd y hy hy3
  have hmodel := hC n (hN₂'.trans hn) hnodd y hy hy3 _ hw hw₂
  have hM : MeasurableSet M := majorArcs_measurable110 n _ d
  have hsub : majorArcs110 n (y / Real.log (n : ℝ) ^ 4) d₃ ⊆ M := by
    rintro β ⟨q, hq, hqL, a, hg, hb⟩
    exact ⟨q, hq, hqL.trans (Real.rpow_le_rpow_of_exponent_le hL₁
      ((le_max_right d₂ d₃).trans (le_max_right _ _))), a, hg, hb⟩
  have htail : |(∫ α in s, F α).re| ≤ 4 * B * (y ^ 2 / Real.log (n : ℝ) ^ 4) :=
    (Complex.abs_re_le_norm _).trans
      (minor_arc_log_bound648 n y B hy1 hB s (hM.compl.inter measurableSet_Ioc)
        Set.inter_subset_right fun α hα => hminor n (hN₃'.trans hn) y hy hy3 α
          (fun ha => hα.1 (hsub ha)))
  have hsum : (gCube n y).re = I.re + (∫ α in s, F α).re := by
    rw [gCube_split648 n y M hM, Complex.add_re]
  have hreal : gCube n y = ((gCube n y).re : ℂ) := by
    rw [Consequences773.gCube_eq_count773]
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, Complex.im_sum]
      simp only [apply_ite, Complex.one_im, Complex.zero_im, ite_self, Finset.sum_const_zero]
  rw [hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsum]
  rw [show I.re + (∫ α in s, F α).re - mainTerm n y =
    (I.re - T) + (T - mainTerm n y) + (∫ α in s, F α).re by ring]
  calc
    _ ≤ |I.re - T| + |T - mainTerm n y| + |(∫ α in s, F α).re| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A * (y ^ 2 / Real.log (n : ℝ) ^ 4) + C * (y ^ 2 / Real.log (n : ℝ) ^ 4) +
        4 * B * (y ^ 2 / Real.log (n : ℝ) ^ 4) := add_le_add (add_le_add herror hmodel) htail
    _ = _ := by ring

end

end LeanLab.Song2020.Lemma3RationalAssembly786

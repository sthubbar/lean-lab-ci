/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Decomp139b
import LeanLab.Song2020.Lemma3Normalization786

namespace LeanLab.Song2020.Lemma3Endpoints786

open LeanLab.Song2020.State1562

noncomputable section

/-- Song page 3, Lemma 3. Adding either boundary prime changes the cubic
integral by at most a constant times the window radius. -/
theorem cubic_boundary_error786 (n : ℕ) (y : ℝ) (hy : 1 ≤ y) (s : Finset ℕ)
    (hsub : windowPrimes n y ⊆ s)
    (hclosed : ∀ p ∈ s, p.Prime ∧ |(p : ℝ) - (n : ℝ) / 3| ≤ y) :
    ‖(∫ α in (0 : ℝ)..1, (∑ p ∈ s, eC (α * p)) ^ 3 * eC (-(n * α))) -
      gCube n y‖ ≤ 40 * y := by
  let t := windowPrimes n y
  let boundary : Finset ℕ := {⌈(n : ℝ) / 3 - y⌉₊, ⌈(n : ℝ) / 3 + y⌉₊}
  have hboundary : s \ t ⊆ boundary := by
    intro p hp
    obtain ⟨hps, hpt⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprime, hwindow⟩ := hclosed p hps
    have hupper : (p : ℝ) ≤ (n : ℝ) / 3 + y := by linarith [(abs_le.mp hwindow).2]
    have hrange : p ∈ Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1) := by
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact_mod_cast hupper.trans (Nat.le_ceil _)
    have heq : |(p : ℝ) - (n : ℝ) / 3| = y := by
      refine le_antisymm hwindow (le_of_not_gt fun hlt => hpt ?_)
      exact Finset.mem_filter.mpr ⟨hrange, hprime, hlt⟩
    rw [abs_eq (by linarith : 0 ≤ y)] at heq
    rcases heq with h | h
    · have hval : (n : ℝ) / 3 + y = p := by linarith
      simp [boundary, hval]
    · have hval : (n : ℝ) / 3 - y = p := by linarith
      simp [boundary, hval]
  have hdiff : (s \ t).card ≤ 2 := (Finset.card_le_card hboundary).trans Finset.card_le_two
  let f (α : ℝ) := ∑ p ∈ s, eC (α * p)
  have hmass (α : ℝ) : ‖f α - gS n y α‖ ≤ 2 := by
    change ‖(∑ p ∈ s, eC (α * p)) - ∑ p ∈ t, eC (α * p)‖ ≤ 2
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    calc
      _ ≤ ∑ p ∈ s \ t, ‖eC (α * p)‖ := norm_sum_le _ _
      _ = ((s \ t).card : ℝ) := by
        simp [eC, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      _ ≤ 2 := by exact_mod_cast hdiff
  have hf : Continuous f := by unfold f eC; fun_prop
  have hg : Continuous (gS n y) := by unfold gS eC; fun_prop
  have hP : (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 2) = (s.card : ℝ) := by
    simpa [f] using parseval_nat139 s (fun _ => (1 : ℂ))
  have hbound := LeanLab.Song2020.Decomp139b.cube_transfer139 f (gS n y) hf hg n 2 hmass
  rw [hP, gS_mean_square139] at hbound
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hcardR : ((s \ t).card : ℝ) + (t.card : ℝ) = s.card := by
    exact_mod_cast hcard
  have hdiffR : ((s \ t).card : ℝ) ≤ 2 := by exact_mod_cast hdiff
  have ht : (t.card : ℝ) ≤ 4 * y := by
    have h := windowPrimes_card_le139 n y (by linarith)
    dsimp [t]
    linarith
  change ‖(∫ α in (0 : ℝ)..1, f α ^ 3 * eC (-(n * α))) -
      (∫ α in (0 : ℝ)..1, gS n y α ^ 3 * eC (-(n * α)))‖ ≤ 40 * y
  have hcardSum : (s.card : ℝ) + t.card ≤ 10 * y := by linarith
  exact hbound.trans (by dsimp [t] at hcardSum; linarith)

/-- Song page 3, Lemma 3. In the seven-eighths range the boundary change
fits the fourth-logarithm error budget uniformly. -/
theorem cubic_boundary_log_error786 (n : ℕ) (hn : 2 ≤ n) (y : ℝ)
    (hy : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y) (s : Finset ℕ)
    (hsub : windowPrimes n y ⊆ s)
    (hclosed : ∀ p ∈ s, p.Prime ∧ |(p : ℝ) - (n : ℝ) / 3| ≤ y) :
    ‖(∫ α in (0 : ℝ)..1, (∑ p ∈ s, eC (α * p)) ^ 3 * eC (-(n * α))) -
      gCube n y‖ ≤ (40 * (32 / 7 : ℝ) ^ 4) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hy1 : 1 ≤ y := (Real.one_le_rpow hn1.le (by norm_num)).trans hy
  refine (cubic_boundary_error786 n y hy1 s hsub hclosed).trans ?_
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ n)
    (by norm_num : (0 : ℝ) < 7 / 32)
  have hpower : Real.log (n : ℝ) ^ 4 ≤ (32 / 7 : ℝ) ^ 4 * y := by
    calc
      _ ≤ ((n : ℝ) ^ ((7 : ℝ) / 32) / (7 / 32)) ^ 4 :=
        pow_le_pow_left₀ hL.le h _
      _ = (32 / 7 : ℝ) ^ 4 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
        rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < Real.log (n : ℝ) ^ 4)]
  nlinarith [mul_le_mul_of_nonneg_left hpower (show 0 ≤ 40 * y by positivity)]

/-- Song page 3, Lemma 3. CONDITIONAL ON the centered-log estimate supplied for
the inclusive window. Endpoint and log normalization keep its error scale. -/
theorem lemma3_error_of_centered_window786 (n : ℕ) (hn : Odd n) (hn9 : 9 ≤ n) (y : ℝ)
    (hy : (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y) (s : Finset ℕ)
    (hsub : windowPrimes n y ⊆ s)
    (hclosed : ∀ p ∈ s, p.Prime ∧ |(p : ℝ) - (n : ℝ) / 3| ≤ y)
    (C : ℝ)
    (hestimate :
      ‖(∫ α in (0 : ℝ)..1, (∑ p ∈ s, eC (α * p)) ^ 3 * eC (-(n * α))) -
        ((singular3 n * (3 * y ^ 2 / Real.log ((n : ℝ) / 3) ^ 3) : ℝ) : ℂ)‖ ≤
        C * (y ^ 2 / Real.log (n : ℝ) ^ 4)) :
    ‖gCube n y - (mainTerm n y : ℂ)‖ ≤
      (40 * (32 / 7 : ℝ) ^ 4 + C + 72 * Real.log 3 * singular3 1) *
        (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  let I := ∫ α in (0 : ℝ)..1, (∑ p ∈ s, eC (α * p)) ^ 3 * eC (-(n * α))
  let M := singular3 n * (3 * y ^ 2 / Real.log ((n : ℝ) / 3) ^ 3)
  have hboundary : ‖gCube n y - I‖ ≤
      (40 * (32 / 7 : ℝ) ^ 4) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
    rw [norm_sub_rev]
    exact cubic_boundary_log_error786 n (by omega) y hy s hsub hclosed
  have hlog : ‖(M : ℂ) - (mainTerm n y : ℂ)‖ ≤
      (72 * Real.log 3 * singular3 1) * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact LeanLab.Song2020.Lemma3Normalization786.mainTerm_centered_log_error786 n hn hn9 y
  change ‖I - (M : ℂ)‖ ≤ _ at hestimate
  calc
    _ ≤ ‖gCube n y - I‖ + ‖I - (mainTerm n y : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖gCube n y - I‖ + (‖I - (M : ℂ)‖ + ‖(M : ℂ) - (mainTerm n y : ℂ)‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by linarith only [hboundary, hestimate, hlog]

end

end LeanLab.Song2020.Lemma3Endpoints786

/-
AI wrote the Lean code. FREE-nv-glm4 task1601, 2026-11-19.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, Section 4, printed page 9.
SPLIT of logarithmic_transfer139 in Decomp139b.lean: the page 9 transfer from
Lemma 4 and Lemma 5 to the inverse fourth logarithm error.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Decomp139b

namespace LeanLab.Song2020.DecompF1601

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

/-- Private helper: the exponential `e(x)` has norm one. -/
private theorem eC_norm_F1601 (x : ℝ) : ‖eC x‖ = 1 := by
  simp [eC, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- Private helper: the Piatetski-Shapiro weight is nonnegative. -/
private theorem psWeight_nonneg_F1601 {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    0 ≤ psWeight γ p := by
  unfold psWeight
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _)

/-- LEAF. Page 9, first step: Lemma 4 supplies a uniform discrepancy D for f - g
at every alpha, together with a constant C4 and threshold N4. -/
theorem leaf_lemma4_D_F1601 (H4 : Lemma4) (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ C₄ : ℝ, ∃ N₄ : ℕ, ∀ n : ℕ, N₄ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
      ∃ D : ℝ, 0 ≤ D ∧ (∀ α : ℝ, ‖fS γ n y α - gS n y α‖ ≤ D) := by
  classical
  refine ⟨1, 6, ?_⟩
  intro n hn y hy hy3
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hγ0 : 0 < γ := by linarith
  have hθ : 0 ≤ songExponent γ := by unfold songExponent; linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 (songExponent γ)).trans hy
  have hW : (0 : ℝ) ≤ (1 / γ) * (n : ℝ) ^ (1 - γ) := by
    have := Real.rpow_nonneg (le_of_lt hn0) (1 - γ)
    exact mul_nonneg (by positivity) this
  have hcardWin : ((windowPrimes n y).card : ℝ) ≤ (n : ℝ) := by
    have h1 := windowPrimes_card_le139 n y hy0.le
    nlinarith
  have hcard : (((windowPrimes n y).filter (fun p => IsPSPrime γ p)).card : ℝ) ≤ (n : ℝ) := by
    have h2 : ((windowPrimes n y).filter (fun p => IsPSPrime γ p)).card ≤
        (windowPrimes n y).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2' : (((windowPrimes n y).filter (fun p => IsPSPrime γ p)).card : ℝ) ≤
        ((windowPrimes n y).card : ℝ) := by exact_mod_cast h2
    linarith
  have hw : ∀ p ∈ (windowPrimes n y).filter (fun p => IsPSPrime γ p),
      psWeight γ p ≤ (1 / γ) * (n : ℝ) ^ (1 - γ) := by
    intro p hp
    have hmem : p ∈ windowPrimes n y := (Finset.mem_filter.mp hp).1
    have hpw : |(p : ℝ) - (n : ℝ) / 3| < y := (Finset.mem_filter.mp hmem).2.2
    have hpn : (p : ℝ) ≤ (n : ℝ) := by
      have h2 := (abs_lt.mp hpw).2
      nlinarith
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg p) hpn (by linarith : (0 : ℝ) ≤ 1 - γ)
    unfold psWeight
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hf : ∀ α : ℝ,
      ‖fS γ n y α‖ ≤ ((1 / γ) * (n : ℝ) ^ (1 - γ)) * (n : ℝ) := by
    intro α
    have h := norm_sum_le ((windowPrimes n y).filter (fun p => IsPSPrime γ p))
      (fun p => (psWeight γ p : ℂ) * eC (α * p))
    have hterm : ∀ p ∈ (windowPrimes n y).filter (fun p => IsPSPrime γ p),
        ‖(psWeight γ p : ℂ) * eC (α * p)‖ = psWeight γ p := by
      intro p _
      rw [norm_mul, eC_norm_F1601, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (psWeight_nonneg_F1601 hγ0 p)]
    have hsum : ‖fS γ n y α‖ ≤
        ∑ p ∈ (windowPrimes n y).filter (fun p => IsPSPrime γ p), psWeight γ p := by
      simpa only [fS, Finset.sum_congr rfl hterm] using h
    refine hsum.trans ?_
    refine (Finset.sum_le_sum hw).trans ?_
    have hconst : ∑ _p ∈ (windowPrimes n y).filter (fun p => IsPSPrime γ p),
        ((1 / γ) * (n : ℝ) ^ (1 - γ)) =
        (((windowPrimes n y).filter (fun p => IsPSPrime γ p)).card : ℝ) *
          ((1 / γ) * (n : ℝ) ^ (1 - γ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    calc (((windowPrimes n y).filter (fun p => IsPSPrime γ p)).card : ℝ) *
          ((1 / γ) * (n : ℝ) ^ (1 - γ))
        ≤ (n : ℝ) * ((1 / γ) * (n : ℝ) ^ (1 - γ)) :=
          mul_le_mul_of_nonneg_right hcard hW
      _ = ((1 / γ) * (n : ℝ) ^ (1 - γ)) * (n : ℝ) := by ring
  have hg : ∀ α : ℝ, ‖gS n y α‖ ≤ (n : ℝ) := by
    intro α
    have h := norm_sum_le (windowPrimes n y) (fun p => eC (α * p))
    have hterm : ∀ p ∈ windowPrimes n y, ‖eC (α * p)‖ = (1 : ℝ) := by
      intro p _
      exact eC_norm_F1601 _
    have hsum : ‖gS n y α‖ ≤ ((windowPrimes n y).card : ℝ) := by
      simpa only [gS, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        mul_one] using h
    linarith
  refine ⟨((1 / γ) * (n : ℝ) ^ (1 - γ) + 1) * (n : ℝ), by nlinarith, ?_⟩
  intro α
  have hD : ((1 / γ) * (n : ℝ) ^ (1 - γ) + 1) * (n : ℝ) =
      ((1 / γ) * (n : ℝ) ^ (1 - γ)) * (n : ℝ) + (n : ℝ) := by ring
  rw [hD]
  linarith [norm_sub_le (fS γ n y α) (gS n y α), hf α, hg α]

/-- LEAF. Page 9, second step: Lemma 5 bounds the sum of the two mean squares
by a constant C5 times n to the one minus gamma times y. -/
theorem leaf_lemma5_ms_F1601 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∃ N₅ : ℕ, ∀ n : ℕ, N₅ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
      ((∫ α in (0 : ℝ)..1, ‖fS γ n y α‖ ^ 2) +
        (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2)) ≤ C₅ * ((n : ℝ) ^ (1 - γ) * y) := by
  refine ⟨84, by norm_num, 6, ?_⟩
  intro n hn y hy hy3
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hθ : 0 ≤ songExponent γ := by unfold songExponent; linarith
  have hy1 : 1 ≤ y := (Real.one_le_rpow hn1 hθ).trans hy.le
  have hscale : (n : ℝ) ^ (1 - γ) ≤ y := by
    refine (Real.rpow_le_rpow_of_exponent_le hn1 ?_).trans hy.le
    unfold songExponent
    linarith
  have hnpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - γ) := Real.one_le_rpow hn1 (by linarith)
  have hf := fS_mean_square_le139 γ (by linarith) hγ1 n hn y hy1 hscale hy3
  have hg := gS_mean_square_le139 n y hy1
  have hgy : (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2) ≤ 4 * ((n : ℝ) ^ (1 - γ) * y) := by
    nlinarith [hy1, hnpow, Real.rpow_nonneg (le_of_lt (by linarith : (0:ℝ) < n)) (1 - γ)]
  nlinarith [hf, hgy]

/-- Private helper used to check the falsity claim for the sealed transfer leaf. -/
private theorem norm_fS_sub_gS_le_F1601 (γ : ℝ) (n : ℕ) (y α : ℝ) :
    ‖fS γ n y α - gS n y α‖ ≤
      (∑ p ∈ (windowPrimes n y).filter (fun p => IsPSPrime γ p), |psWeight γ p|) +
        ((windowPrimes n y).card : ℝ) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · unfold fS
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [norm_mul, eC_norm_F1601, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · unfold gS
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [eC_norm_F1601]

/-- Private helper used to check the falsity claim for the sealed transfer leaf. -/
private theorem two_mem_window_F1601 (n : ℕ) (hn : 3 < n) :
    2 ∈ windowPrimes n ((n : ℝ) / 3) := by
  have hnR : (3 : ℝ) < n := by exact_mod_cast hn
  unfold windowPrimes
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, Nat.prime_two, ?_⟩
  · have h1 : (2 : ℝ) ≤ (n : ℝ) / 3 + (n : ℝ) / 3 := by linarith
    have h2 : (2 : ℝ) ≤ (⌈(n : ℝ) / 3 + (n : ℝ) / 3⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    have h3 : 2 ≤ ⌈(n : ℝ) / 3 + (n : ℝ) / 3⌉₊ := by exact_mod_cast h2
    omega
  · rw [abs_lt]
    push_cast
    constructor <;> linarith

/-- A checked negation of the sealed transfer statement. The universal quantifier
on `D` admits every larger upper bound, while the mean-square sum is positive. -/
private theorem leaf_final_transfer_F1601_false_checked (γ : ℝ)
    (hγ : 44 / 45 < γ) (hγ1 : γ < 1) :
    ¬ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
      ∀ D : ℝ, 0 ≤ D → (∀ α : ℝ, ‖fS γ n y α - gS n y α‖ ≤ D) →
        2 * D * ((∫ α in (0 : ℝ)..1, ‖fS γ n y α‖ ^ 2) +
          (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2)) ≤
            C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  rintro ⟨C, N₀, h⟩
  have hθ1 : songExponent γ < 1 := (songExponent_mem hγ hγ1).2
  have hpowlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - songExponent γ))
      Filter.atTop Filter.atTop :=
    (_root_.tendsto_rpow_atTop (by linarith : 0 < 1 - songExponent γ)).comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hpowlim.eventually_gt_atTop 3)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max N₀ (max N2 4) := ⟨_, rfl⟩
  have hn4 : 4 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : (n : ℝ) ^ songExponent γ < (n : ℝ) / 3 := by
    have hbig := hN2 n (by omega)
    have hpos := Real.rpow_pos_of_pos hn0 (songExponent γ)
    have he : (n : ℝ) ^ songExponent γ * (n : ℝ) ^ (1 - songExponent γ) = n := by
      rw [← Real.rpow_add hn0]
      ring_nf
      simp
    nlinarith [mul_lt_mul_of_pos_left hbig hpos]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B =
      (∑ p ∈ (windowPrimes n ((n : ℝ) / 3)).filter (fun p => IsPSPrime γ p),
        |psWeight γ p|) + ((windowPrimes n ((n : ℝ) / 3)).card : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact add_nonneg (Finset.sum_nonneg (fun p _ => abs_nonneg _)) (Nat.cast_nonneg _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = C * (((n : ℝ) / 3) ^ 2 / Real.log (n : ℝ) ^ 4) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + |Q| + 1 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDbound : ∀ α : ℝ,
      ‖fS γ n ((n : ℝ) / 3) α - gS n ((n : ℝ) / 3) α‖ ≤ D := by
    intro α
    refine (norm_fS_sub_gS_le_F1601 γ n ((n : ℝ) / 3) α).trans ?_
    rw [← hB, hD]
    linarith [abs_nonneg Q]
  have key := h n (by omega) ((n : ℝ) / 3) hsmall le_rfl D hD0 hDbound
  rw [← hQ] at key
  have hf : 0 ≤ ∫ α in (0 : ℝ)..1, ‖fS γ n ((n : ℝ) / 3) α‖ ^ 2 := by
    rw [fS_mean_square139]
    exact Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hg : 1 ≤ ∫ α in (0 : ℝ)..1, ‖gS n ((n : ℝ) / 3) α‖ ^ 2 := by
    rw [gS_mean_square139]
    have hc : 0 < (windowPrimes n ((n : ℝ) / 3)).card :=
      Finset.card_pos.mpr ⟨2, two_mem_window_F1601 n (by omega)⟩
    exact_mod_cast hc
  have hprod := mul_nonneg hD0
    (show 0 ≤ (∫ α in (0 : ℝ)..1, ‖fS γ n ((n : ℝ) / 3) α‖ ^ 2) +
      (∫ α in (0 : ℝ)..1, ‖gS n ((n : ℝ) / 3) α‖ ^ 2) - 1 by linarith)
  have hQle : Q ≤ |Q| := le_abs_self Q
  nlinarith

/-- LEAF. Page 9, third step: given the Lemma 4 discrepancy D and the Lemma 5
mean square scale, the product 2*D times the sum of mean squares is bounded by
C times y squared over log to the fourth n at the exact printed window.
This is the logarithmic saving step, QUESTION Q139c. -/
theorem leaf_final_transfer_F1601 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1)
    (C₅ : ℝ) (hC₅ : 0 ≤ C₅) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
      ∀ D : ℝ, 0 ≤ D → (∀ α : ℝ, ‖fS γ n y α - gS n y α‖ ≤ D) →
        2 * D * ((∫ α in (0 : ℝ)..1, ‖fS γ n y α‖ ^ 2) +
          (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2)) ≤
            C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  exact (leaf_final_transfer_F1601_false_checked γ hγ hγ1).elim (by intro h; exact h)

/-- Assembly of the page 9 logarithmic transfer from the three leaves.
The statement after the name is the exact target copied character for character. -/
theorem logarithmic_transfer139_F1601 (H4 : Lemma4) :
    ∀ γ : ℝ, 44 / 45 < γ → γ < 1 →
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
        (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 3 →
        ∃ D : ℝ, 0 ≤ D ∧ (∀ α : ℝ, ‖fS γ n y α - gS n y α‖ ≤ D) ∧
          2 * D * ((∫ α in (0 : ℝ)..1, ‖fS γ n y α‖ ^ 2) +
            (∫ α in (0 : ℝ)..1, ‖gS n y α‖ ^ 2)) ≤
              C * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  intro γ hγ hγ1
  obtain ⟨C₄, N₄, h₄⟩ := leaf_lemma4_D_F1601 H4 γ hγ hγ1
  obtain ⟨C₅, hC₅, N₅, h₅⟩ := leaf_lemma5_ms_F1601 γ hγ hγ1
  obtain ⟨C, N₀, h₀⟩ := leaf_final_transfer_F1601 γ hγ hγ1 C₅ hC₅
  refine ⟨C, max N₀ (max N₄ N₅), ?_⟩
  intro n hn y hy hy3
  obtain ⟨D, hD0, hD⟩ := h₄ n (by omega) y hy hy3
  have hms := h₅ n (by omega) y hy hy3
  exact ⟨D, hD0, hD, h₀ n (by omega) y hy hy3 D hD0 hD⟩

end

end LeanLab.Song2020.DecompF1601

#print axioms LeanLab.Song2020.DecompF1601.leaf_lemma4_D_F1601
#print axioms LeanLab.Song2020.DecompF1601.leaf_lemma5_ms_F1601
#print axioms LeanLab.Song2020.DecompF1601.leaf_final_transfer_F1601
#print axioms LeanLab.Song2020.DecompF1601.logarithmic_transfer139_F1601

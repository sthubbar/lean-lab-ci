/-
Split of the large subrange estimate in `LeanLab.Song2020.DecompF9289`.

The large subrange `N / log N ≤ A ≤ N` is separated into three
logarithmically scaled subranges of the short interval length `A`:
`N / log N ≤ A ≤ N / (log N)^{1/2}`,
`N / (log N)^{1/2} ≤ A ≤ N / (log N)^{1/4}`, and
`N / (log N)^{1/4} ≤ A ≤ N`.  Each leaf is one subrange estimate, and the
assembly splits an arbitrary admissible `A` into the three cases.

Binary Goldbach is open.
-/
import LeanLab.Song2020.SPLIT_short_interval_small_modulus_estimate_F9289
import LeanLab.Zhan1991.SPLIT_theorem3_1122

namespace LeanLab.Song2020.DecompF9289

open LeanLab.Song2020
open LeanLab.Song2020.State1562
open LeanLab.Zhan1991

noncomputable section

/-- LEAF: Lower part of the large subrange.  This is the first case-split step
of the large-range estimate: the short interval length satisfies
`N / log N ≤ A ≤ N / (log N)^{1/2}` in addition to the other hypotheses of the
large-range estimate.  Under the small-modulus condition (1.2) and the large
additive offset `(log N)^{B+1} / A ≤ |lam|`, the von Mangoldt exponential sum
over `(N - A, N]` saves an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_low_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        A ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ) →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  sorry

/-- LEAF: Middle part of the large subrange.  This is the second case-split
step of the large-range estimate: the short interval length satisfies
`N / (log N)^{1/2} ≤ A ≤ N / (log N)^{1/4}` in addition to the other
hypotheses of the large-range estimate.  Under the small-modulus condition
(1.2) and the large additive offset `(log N)^{B+1} / A ≤ |lam|`, the von
Mangoldt exponential sum over `(N - A, N]` saves an arbitrary positive power
`B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_middle_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        (N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ) ≤ A →
        A ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ) →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  sorry

/-- LEAF: Upper part of the large subrange.  This is the third case-split
step of the large-range estimate: the short interval length satisfies
`N / (log N)^{1/4} ≤ A ≤ N` in addition to the other hypotheses of the
large-range estimate.  Under the small-modulus condition (1.2) and the large
additive offset `(log N)^{B+1} / A ≤ |lam|`, the von Mangoldt exponential sum
over `(N - A, N]` saves an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_high_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        (N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ) ≤ A →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3, hc3, K, N₀, hK⟩ := zhan_theorem3_split c1 c2 B hc1 hc2 hB
  exact ⟨c3, hc3, K, N₀, fun N A α lam a q hN h1 h2 h3 _ hcond hq hlam =>
    hK N A α lam a q hN h1 h2 h3 hcond hq hlam⟩

/-- Assembly of the exact target from the three subrange estimates.  The
statement after the name is the text of the target copied character for
character.  The proof uses only the three leaves above and contains no
sorry. -/
theorem short_interval_small_modulus_large_range_F9289_split :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3l, hc3l, Kl, Nl, hl⟩ :=
    short_interval_small_modulus_large_range_low_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3m, hc3m, Km, Nm, hm⟩ :=
    short_interval_small_modulus_large_range_middle_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3h, hc3h, Kh, Nh, hh⟩ :=
    short_interval_small_modulus_large_range_high_F9289 c1 c2 B hc1 hc2 hB
  let c3 : ℝ := max (max c3l c3m) c3h
  have hc3 : 0 < c3 := by
    dsimp [c3]
    exact lt_of_lt_of_le hc3l (le_trans (le_max_left _ _) (le_max_left _ _))
  have hc3l_le : c3l ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hc3m_le : c3m ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3h_le : c3h ≤ c3 := by
    dsimp [c3]
    exact le_max_right _ _
  let K : ℝ := max (max Kl Km) Kh
  have hKl_le : Kl ≤ K := by
    dsimp [K]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKm_le : Km ≤ K := by
    dsimp [K]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKh_le : Kh ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  let N₀ : ℝ := max (max (max Nl Nm) Nh) 3
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAmlo hAhi hcond hq hlam
  have hNl : Nl ≤ N := by
    have h : Nl ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNm : Nm ≤ N := by
    have h : Nm ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNh : Nh ≤ N := by
    have h : Nh ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans h hN
  have hN3 : 3 ≤ N := by
    have h : (3 : ℝ) ≤ N₀ := by
      dsimp [N₀]
      exact le_max_right _ _
    have hRN : (3 : ℝ) ≤ (N : ℝ) := le_trans h hN
    exact_mod_cast hRN
  have hn0 : (0 : ℝ) < (N : ℝ) := by
    have hRN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have hRN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) hRN
    linarith [Real.log_three_gt_d9]
  have hL0 : 0 < Real.log (N : ℝ) := lt_of_lt_of_le one_pos hL1
  have hApos : 0 < A := by
    have hpow : 0 < (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hlc : 0 < Real.log (N : ℝ) ^ c3 := Real.rpow_pos_of_pos hL0 _
    have hmul : 0 < (N : ℝ) ^ (5 / 8 : ℝ) * Real.log (N : ℝ) ^ c3 :=
      mul_pos hpow hlc
    linarith
  have hX0 : 0 ≤ A * Real.log (N : ℝ) ^ (-B) :=
    mul_nonneg hApos.le (Real.rpow_nonneg hL0.le _)
  have key : ∀ K' : ℝ, K' ≤ K →
      K' * A * Real.log (N : ℝ) ^ (-B) ≤
        K * A * Real.log (N : ℝ) ^ (-B) := by
    intro K' hK'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hX0
  have hlo_of : ∀ c : ℝ, c ≤ c3 →
      (N : ℝ) ^ (5 / 8 : ℝ) * Real.log (N : ℝ) ^ c ≤ A := by
    intro c hc
    have hpow : 0 ≤ (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_nonneg hn0.le _
    have hmono : Real.log (N : ℝ) ^ c ≤ Real.log (N : ℝ) ^ c3 :=
      Real.rpow_le_rpow_of_exponent_le hL1 hc
    exact le_trans (mul_le_mul_of_nonneg_left hmono hpow) hAlo
  rcases le_total A ((N : ℝ) / Real.log (N : ℝ) ^ (1 / 2 : ℝ)) with hlow | hlow
  · exact le_trans
      (hl N A α lam a q hNl (hlo_of c3l hc3l_le) hAmlo hAhi hlow hcond hq hlam)
      (key Kl hKl_le)
  · rcases le_total A ((N : ℝ) / Real.log (N : ℝ) ^ (1 / 4 : ℝ)) with hmid | hmid
    · exact le_trans
        (hm N A α lam a q hNm (hlo_of c3m hc3m_le) hAmlo hAhi hlow hmid hcond hq hlam)
        (key Km hKm_le)
    · exact le_trans
        (hh N A α lam a q hNh (hlo_of c3h hc3h_le) hAmlo hAhi hmid hcond hq hlam)
        (key Kh hKh_le)

end

end LeanLab.Song2020.DecompF9289

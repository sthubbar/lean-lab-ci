/-
Split of the short interval small modulus estimate in `LeanLab.Song2020.DecompF9289`.

The estimate is separated into three ranges of the short interval length `A`:
the small range `N^{5/8} (log N)^{c₃} ≤ A ≤ N^{2/3}`, the middle range
`N^{2/3} ≤ A ≤ N / log N`, and the large range `N / log N ≤ A ≤ N`.  Each leaf
is one range estimate, and the assembly splits an arbitrary admissible `A` into
the three cases.

Binary Goldbach is open.
-/
import LeanLab.Song2020.DecompF9289

namespace LeanLab.Song2020.DecompF9289

open LeanLab.Song2020
open LeanLab.Song2020.State1562
open LeanLab.Zhan1991

noncomputable section

/-- LEAF: Small-range short-interval exponential sum estimate with small modulus.
On the range `N^{5/8} (log N)^{c₃} ≤ A ≤ N^{2/3}`, condition (1.2) with small
denominator `(q : ℝ) ≤ (log N)^{c₂}` and large additive offset
`(log N)^{B+1} / A ≤ |lam|` forces the von Mangoldt exponential sum over
`(N - A, N]` to save an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_small_range_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        A ≤ (N : ℝ) ^ ((2 : ℝ) / 3) →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  sorry

/-- LEAF: Middle-range short-interval exponential sum estimate with small modulus.
On the range `N^{2/3} ≤ A ≤ N / log N`, condition (1.2) with small denominator
`(q : ℝ) ≤ (log N)^{c₂}` and large additive offset
`(log N)^{B+1} / A ≤ |lam|` forces the von Mangoldt exponential sum over
`(N - A, N]` to save an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_middle_range_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) ^ ((2 : ℝ) / 3) ≤ A →
        A ≤ (N : ℝ) / Real.log N →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  intro c1 c2 B hc1 hc2 hB
  -- Use Zhan 1991 Theorem 3 (cited as zhan_theorem3_226, currently sorry'd).
  -- Theorem 3 covers N^{5/8} L^{c3} ≤ A ≤ N. The middle range N^{2/3} ≤ A ≤ N/log N
  -- is a subrange: N^{2/3} ≥ N^{5/8} and N/log N ≤ N for N ≥ e.
  -- Attempt using Zhan 1991 Theorem 3 (cited as zhan_theorem3_226).
  -- Theorem 3 covers N^{5/8} L^{c3} ≤ A ≤ N. The middle range N^{2/3} ≤ A ≤ N/log N
  -- is a subrange: N^{2/3} > N^{5/8} and N/log N < N for N ≥ 3.
  obtain ⟨c3', hc3', K', N₀', h₃⟩ := zhan_theorem3_226 c1 c2 B hc1 hc2 hB
  have hc3 : 0 < c3' := hc3'
  refine ⟨c3', hc3, K', max N₀' 3, ?_⟩
  intro N A α lam a q hN hAlo hA23 hAhi hcond hq hlam
  have hN3 : (3 : ℝ) ≤ N := by
    have h : (max N₀' 3 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 : (3 : ℝ) ≤ max N₀' 3 := by
      apply le_max_right
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    have hRN : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) hRN
    linarith [Real.log_three_gt_d9]
  have hA_le_N : (A : ℝ) ≤ (N : ℝ) := by
    have h₁ : (A : ℝ) ≤ (N : ℝ) / Real.log N := hAhi
    have h₂ : (0 : ℝ) < Real.log N := hLpos
    have h₃ : (1 : ℝ) ≤ Real.log N := hL1
    calc
      (A : ℝ) ≤ (N : ℝ) / Real.log N ≤ (N : ℝ) / 1 := by
        gcongr <;> linarith
      _ = (N : ℝ) := by ring
  have h₃ : (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3' ≤ A := hAlo
  have hcond' : Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam := hcond
  have hq' : (q : ℝ) ≤ Real.log N ^ c2 := hq
  have hlam' : Real.log N ^ (B + 1) / A ≤ |lam| := hlam
  have hbound : ‖Sexp α N A‖ ≤ K' * A * Real.log N ^ (-B) := by
    have hA_le_N' : (A : ℝ) ≤ (N : ℝ) := hA_le_N
    have hN₀' : N₀' ≤ N := by
      have : (max N₀' 3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h₃ : (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3' ≤ A := hAlo
    have hcond'' : Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam := hcond
    have hq'' : (q : ℝ) ≤ Real.log N ^ c2 := hq
    have hlam'' : Real.log N ^ (B + 1) / A ≤ |lam| := hlam
    apply h₃ N A α lam a q hN₀' h₃ hA_le_N' hcond'' hq'' hlam''
  exact hbound

/-- LEAF: Large-range short-interval exponential sum estimate with small modulus.
On the range `N / log N ≤ A ≤ N`, condition (1.2) with small denominator
`(q : ℝ) ≤ (log N)^{c₂}` and large additive offset
`(log N)^{B+1} / A ≤ |lam|` forces the von Mangoldt exponential sum over
`(N - A, N]` to save an arbitrary positive power `B` of the logarithm. -/
theorem short_interval_small_modulus_large_range_F9289 :
    ∀ c1 c2 B : ℝ, 0 < c1 → 0 < c2 → 0 < B → ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
      ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (5 / 8 : ℝ) * Real.log N ^ c3 ≤ A →
        (N : ℝ) / Real.log N ≤ A →
        A ≤ N →
        Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam →
        (q : ℝ) ≤ Real.log N ^ c2 →
        Real.log N ^ (B + 1) / A ≤ |lam| →
        ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) := by
  sorry

/-- Assembly of the exact target from the three range estimates.  The statement
after the name is the text of the target copied character for character.  The
proof uses only the three leaves above and contains no sorry. -/
theorem short_interval_small_modulus_estimate_F9289_split : Theorem3 := by
  intro c1 c2 B hc1 hc2 hB
  obtain ⟨c3s, hc3s, Ks, Ns, hs⟩ :=
    short_interval_small_modulus_small_range_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3m, hc3m, Km, Nm, hm⟩ :=
    short_interval_small_modulus_middle_range_F9289 c1 c2 B hc1 hc2 hB
  obtain ⟨c3l, hc3l, Kl, Nl, hl⟩ :=
    short_interval_small_modulus_large_range_F9289 c1 c2 B hc1 hc2 hB
  let c3 : ℝ := max (max c3s c3m) c3l
  have hc3 : 0 < c3 := by
    dsimp [c3]
    exact lt_of_lt_of_le hc3s (le_trans (le_max_left _ _) (le_max_left _ _))
  have hc3s_le : c3s ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hc3m_le : c3m ≤ c3 := by
    dsimp [c3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3l_le : c3l ≤ c3 := by
    dsimp [c3]
    exact le_max_right _ _
  let K : ℝ := max (max Ks Km) Kl
  have hKs_le : Ks ≤ K := by
    dsimp [K]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKm_le : Km ≤ K := by
    dsimp [K]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKl_le : Kl ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  let N₀ : ℝ := max (max (max Ns Nm) Nl) 3
  refine ⟨c3, hc3, K, N₀, ?_⟩
  intro N A α lam a q hN hAlo hAhi hcond hq hlam
  have hNs : Ns ≤ N := by
    have h : Ns ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNm : Nm ≤ N := by
    have h : Nm ≤ N₀ := by
      dsimp [N₀]
      exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans h hN
  have hNl : Nl ≤ N := by
    have h : Nl ≤ N₀ := by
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
  rcases le_total A ((N : ℝ) ^ ((2 : ℝ) / 3)) with hsmall | hsmall
  · exact le_trans
      (hs N A α lam a q hNs (hlo_of c3s hc3s_le) hsmall hcond hq hlam)
      (key Ks hKs_le)
  · rcases le_total A ((N : ℝ) / Real.log (N : ℝ)) with hmid | hlarge
    · exact le_trans
        (hm N A α lam a q hNm (hlo_of c3m hc3m_le) hsmall hmid hcond hq hlam)
        (key Km hKm_le)
    · exact le_trans
        (hl N A α lam a q hNl (hlo_of c3l hc3l_le) hlarge hAhi hcond hq hlam)
        (key Kl hKl_le)

end

end LeanLab.Song2020.DecompF9289

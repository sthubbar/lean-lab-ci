/- AI wrote this Lean code for CODEX task327. Goldbach is open.
Supply the exact sealed upper model from finite expansion, scalar delay sums
and the signed stopping error. BJS v6 Section 2.4, pp. 10 to 16.
The selected table constants are from BJS v2 p. 5 and journal p. 1218.
https://arxiv.org/abs/2207.09452v6 -/
import LeanLab.BS2022GRH.Decomp327a

namespace LeanLab.BS2022GRH.Decomp327b
open Real Finset Classical ChenThresholdGRH Decomp148f DecompC169d Decomp327a
noncomputable section

/-- The odd analogue of the proved even summation bookkeeping
`lower_stopping_even_sum_of_step` of SPLIT_lower_stopping_even. Per odd n at least 3, the signed
Lemma 11 bound with coefficients tau, and a bound of 109 on the tau sum, give the summed odd tail
of Proposition 13. PROVED, no LEAF. -/
theorem odd_stopping_sum_of_step (S : Finset ℕ) (D : ℝ) (g : ℕ → ℝ) (s V : ℝ)
    (τ : ℕ → ℝ) (N : ℕ) (hV : 0 ≤ V)
    (hstep : ∀ n, 3 ≤ n → n % 2 = 1 →
      stoppingTerm S D g n - V * delayTerm n s ≤ V * ((1 / 8349 : ℝ) * τ n * exp 2 * hS s))
    (hsum : (∑ n ∈ range N, if 3 ≤ n ∧ n % 2 = 1 then τ n else 0) ≤ 109) :
    (∑ n ∈ range N, if 3 ≤ n ∧ n % 2 = 1 then stoppingTerm S D g n - V * delayTerm n s
      else 0) ≤ V * ((1 / 8349 : ℝ) * 109 * exp 2 * hS s) := by
  have hh : 0 ≤ hS s := by
    unfold hS
    split_ifs with h1 h2
    · positivity
    · positivity
    · have hpos : 0 < s := by linarith
      positivity
  have hk : 0 ≤ V * ((1 / 8349 : ℝ) * exp 2 * hS s) :=
    mul_nonneg hV (mul_nonneg (by positivity) hh)
  calc (∑ n ∈ range N, if 3 ≤ n ∧ n % 2 = 1 then stoppingTerm S D g n - V * delayTerm n s
          else 0)
      ≤ ∑ n ∈ range N, (V * ((1 / 8349 : ℝ) * exp 2 * hS s)) *
          (if 3 ≤ n ∧ n % 2 = 1 then τ n else 0) := by
        apply sum_le_sum
        intro n _
        split_ifs with h
        · have hs' := hstep n h.1 h.2
          linarith [show V * ((1 / 8349 : ℝ) * τ n * exp 2 * hS s) =
            V * ((1 / 8349 : ℝ) * exp 2 * hS s) * τ n by ring]
        · simp
    _ = (V * ((1 / 8349 : ℝ) * exp 2 * hS s)) *
          ∑ n ∈ range N, (if 3 ≤ n ∧ n % 2 = 1 then τ n else 0) := by
        rw [mul_sum]
    _ ≤ (V * ((1 / 8349 : ℝ) * exp 2 * hS s)) * 109 := mul_le_mul_of_nonneg_left hsum hk
    _ = V * ((1 / 8349 : ℝ) * 109 * exp 2 * hS s) := by ring

/-- LEAF. The upper parity stopping error after subtracting each main term.
BJS p. 11 display 33, p. 14 Proposition 13, p. 15 Lemma 14.
Journal p. 1218 Table 1 row 6100 supplies constant 112 at epsilon one over 8349.
This contains neither the leading scalar normalization nor the model expansion,
sequence aggregation or exceptional Euler factors. It bounds only the error. -/
theorem upper_stopping_error (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hz : 2 ≤ z)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ≤ D) (hs : log D / log z ≤ 3) :
    (∑ n ∈ range ((siftingPrimes P z \ Q).card + 3),
      if n % 2 = 1 then
        stoppingTerm (siftingPrimes P z \ Q) D g n -
          (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) * delayTerm n (log D / log z)
      else 0) ≤
      (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) *
        ((1 / 8349 : ℝ) * 112 * exp 2 * hS (log D / log z)) := by
  set S := siftingPrimes P z \ Q
  set V := ∏ p ∈ S, (1 - g p)
  set s := log D / log z with hsdef
  have hlz : 0 < log z := log_pos (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hlz, one_mul]
    exact log_le_log (by linarith) hzD
  have hV : 0 ≤ V := by
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (hg p (mem_filter.mp (mem_sdiff.mp hp).1).2.1).2.le
  rw [odd_sum_split _ (by omega)]
  have h1 : stoppingTerm S D g 1 ≤ V * (3 / s - 1 + (1 / 8349 : ℝ) * 3 * exp 2 * hS s) :=
    first_stopping_bound P Q g z D hP hg hz hprod hzD hs
  have hd1 : delayTerm 1 s = 3 / s - 1 := by
    simp only [delayTerm]
    rw [max_eq_left (by linarith)]
    field_simp
  obtain ⟨τ, hstep, htau⟩ :
      ∃ τ : ℕ → ℝ,
        (∀ n, 3 ≤ n → n % 2 = 1 →
          stoppingTerm S D g n - V * delayTerm n s ≤
            V * ((1 / 8349 : ℝ) * τ n * exp 2 * hS s)) ∧
        (∑ n ∈ range (S.card + 3), if 3 ≤ n ∧ n % 2 = 1 then τ n else 0) ≤ 109 := by
    sorry
  have htail : (∑ n ∈ range (S.card + 3),
      if 3 ≤ n ∧ n % 2 = 1 then stoppingTerm S D g n - V * delayTerm n s else 0) ≤
      V * ((1 / 8349 : ℝ) * 109 * exp 2 * hS s) :=
    odd_stopping_sum_of_step S D g s V τ (S.card + 3) hV hstep htau
  rw [hd1]
  have e1 : V * (3 / s - 1 + (1 / 8349 : ℝ) * 3 * exp 2 * hS s) =
      V * (3 / s - 1) + V * ((1 / 8349 : ℝ) * 3 * exp 2 * hS s) := by ring
  have e2 : V * ((1 / 8349 : ℝ) * 112 * exp 2 * hS s) =
      V * ((1 / 8349 : ℝ) * 3 * exp 2 * hS s) + V * ((1 / 8349 : ℝ) * 109 * exp 2 * hS s) := by
    ring
  linarith [h1, htail, e1, e2]

/-- The exact sealed upper model statement follows from the smaller source leaves.
CONDITIONAL ON stopping_expansion, delay_partial_sums and upper_stopping_error.
No use of either original model sorry. Journal pp. 1218 and 1219. -/
theorem rosser_upper_model (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ)
    (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hsupp : ∀ n, n ∉ supp → a n = 0)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ≤ D) (hs : log D / log z ≤ 3) :
    weightedModel supp a P Q g z D (rosserSubsetWeight P Q z D true) ≤
        (2 * exp eulerMascheroniConstant / (log D / log z) +
          (1 / 8349 : ℝ) * 112 * exp 2 * hS (log D / log z)) * mainMass supp a P g z  := by
  apply rosser_model_upper_of_prime supp a P Q g z D _
    ha hP hQ hz hzD
  intro m hm
  apply upper_transfer _ _ _ _ _
    (fun p hp => (hg m p (mem_filter.mp hp).2.1).2.le)
  let S := siftingPrimes P z \ Q
  have hp : ∀ p ∈ S, p.Prime := fun p hp =>
    hP p (mem_filter.mp (mem_sdiff.mp hp).1).2.1
  have hzpos : 0 < z := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hD : 1 < D := by linarith
  have hslo : (1 : ℝ) ≤ log D / log z := by
    apply (le_div_iff₀ hlz).2
    have hh := log_le_log (hzpos) hzD
    simpa using hh
  have hv : 0 ≤ ∏ p ∈ S, (1 - g m p) := by
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (hg m p (mem_filter.mp (mem_sdiff.mp hp).1).2.1).2.le
  have he := (stopping_expansion S D (g m) hp hD).1
  have herr := upper_stopping_error P Q (g m) z D hP (hg m) hz
    (hprod m) hzD hs
  have hf := (delay_partial_sums (log D / log z) (S.card + 3)).1 hslo hs
  have hmain := mul_le_mul_of_nonneg_left hf hv
  have hsplit :
      (∑ n ∈ range (S.card + 3), if n % 2 = 1 then
        stoppingTerm S D (g m) n - (∏ p ∈ S, (1 - g m p)) * delayTerm n (log D / log z)
        else 0) =
      (∑ n ∈ range (S.card + 3), if n % 2 = 1 then stoppingTerm S D (g m) n else 0) -
        (∏ p ∈ S, (1 - g m p)) *
          ∑ n ∈ range (S.card + 3), if n % 2 = 1 then delayTerm n (log D / log z) else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> ring
  change (∑ n ∈ range (S.card + 3), if n % 2 = 1 then
    stoppingTerm S D (g m) n - (∏ p ∈ S, (1 - g m p)) * delayTerm n (log D / log z)
    else 0) ≤ _ at herr
  rw [hsplit] at herr
  change rosserPrimeModel S ∅ D true (g m) ≤ _ 
  rw [he]
  linear_combination herr + hmain

#print axioms upper_stopping_error
#print axioms rosser_upper_model

end
end LeanLab.BS2022GRH.Decomp327b

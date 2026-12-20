/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The first stop gives the model bound for at most two ordinary sifting primes.
Journal pp. 1218 and 1219, and BJS v6 p. 11. -/
import LeanLab.BS2022GRH.Decomp327a
import LeanLab.BS2022GRH.Envelope327

namespace LeanLab.BS2022GRH.RosserFirstBound883

open Real Finset Classical ChenThresholdGRH Decomp148f DecompC169d Decomp327a
noncomputable section

/-- The upper model bound holds when only the first odd stopping term can contribute. -/
theorem rosser_upper_model_of_card_le_two (supp : Finset ℕ) (a : ℕ → ℝ)
    (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hD : z ≤ D) (hs3 : log D / log z ≤ 3)
    (hcard : (siftingPrimes P z \ Q).card ≤ 2) :
    weightedModel supp a P Q g z D (rosserSubsetWeight P Q z D true) ≤
        (2 * exp eulerMascheroniConstant / (log D / log z) +
          (1 / 8349 : ℝ) * 112 * exp 2 * hS (log D / log z)) * mainMass supp a P g z := by
  apply rosser_model_upper_of_prime supp a P Q g z D _ ha hP hQ hz hD
  intro m _
  apply upper_transfer _ _ _ _ _ (fun p hp => (hg m p (mem_filter.mp hp).2.1).2.le)
  let S := siftingPrimes P z \ Q
  have hScard : S.card ≤ 2 := hcard
  let s := log D / log z
  let V := ∏ p ∈ S, (1 - g m p)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    hP p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr
    (hg m p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1).2.le)
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 1 ≤ s := (le_div_iff₀ hlogz).mpr (by
    simpa using log_le_log (by linarith : 0 < z) hD)
  have hscalar := (delay_partial_sums s 2).1 hs1 hs3
  norm_num [Finset.sum_range_succ] at hscalar
  have hd1 : delayTerm 1 s = 3 / s - 1 := by
    simp only [delayTerm]
    rw [max_eq_left (by linarith)]
    field_simp
  rw [hd1] at hscalar
  have hsum :
      (∑ n ∈ range (S.card + 3), if n % 2 = 1 then stoppingTerm S D (g m) n else 0) =
        stoppingTerm S D (g m) 1 := by
    rw [odd_sum_split _ (by omega), add_eq_left]
    apply sum_eq_zero
    intro n _
    split_ifs with hn
    · exact stoppingTerm_eq_zero_of_card_lt _ _ _ n (by omega)
    · rfl
  change rosserPrimeModel S ∅ D true (g m) ≤ _ * V
  rw [(stopping_expansion S D (g m) hprime (by linarith)).1, hsum]
  have hstop := first_stopping_bound P Q (g m) z D hP (hg m) hz (hprod m) hD hs3
  change stoppingTerm S D (g m) 1 ≤ V *
    (3 / s - 1 + (1 / 8349 : ℝ) * 3 * exp 2 * hS s) at hstop
  have hh := mul_le_mul_of_nonneg_right hscalar hV
  have he : (1 / 8349 : ℝ) * 3 * exp 2 * hS s ≤ (1 / 8349 : ℝ) * 112 * exp 2 * hS s := by
    have hhs := (Envelope327.hS_pos hs1).le
    gcongr <;> norm_num
  have herror := mul_le_mul_of_nonneg_right he hV
  change V + stoppingTerm S D (g m) 1 ≤
    (2 * exp eulerMascheroniConstant / s + (1 / 8349 : ℝ) * 112 * exp 2 * hS s) * V
  nlinarith only [hstop, hh, herror]

#print axioms rosser_upper_model_of_card_le_two

/-- The upper sifted count bound with at most two ordinary sifting primes. -/
theorem upper_sieve_of_card_le_two (supp : Finset ℕ) (a : ℕ → ℝ)
    (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hD : z ≤ D) (hs3 : log D / log z ≤ 3)
    (hcard : (siftingPrimes P z \ Q).card ≤ 2) :
    sifted supp a P z ≤
      (2 * exp eulerMascheroniConstant / (log D / log z) +
        (1 / 8349 : ℝ) * 112 * exp 2 * hS (log D / log z)) * mainMass supp a P g z +
      errorSum supp a P Q g z D := by
  let w := rosserSubsetWeight P Q z D true
  have hmodel := rosser_upper_model_of_card_le_two supp a P Q g z D ha hP hQ hg hz hprod hD hs3 hcard
  have hactual := upper_of_weights supp a P Q z D w ha
    (fun m _ => (rosser_pointwise P Q z D hP hQ hz hD m).2)
  have herr := weighted_error_le supp a P Q g z D w (fun T _ => abs_rosserSubsetWeight P Q z D true T)
  have hsign := le_abs_self (weightedActual supp a P Q z D w - weightedModel supp a P Q g z D w)
  change weightedModel supp a P Q g z D w ≤ _ at hmodel
  linarith

#print axioms upper_sieve_of_card_le_two

end
end LeanLab.BS2022GRH.RosserFirstBound883

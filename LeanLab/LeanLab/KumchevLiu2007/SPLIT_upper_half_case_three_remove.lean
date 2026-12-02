/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_coordinates
import LeanLab.KumchevLiu2007.SPLIT_upper_half_order_cuts_energy
import LeanLab.KumchevLiu2007.SPLIT_upper_half_divisor_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 12, Case 3 of Lemma 3.4.
Remove the order, divisor block and crossing conditions from the factorized
sum in L2. Group the complementary divisor with the free cofactor. The new
coefficients in the first variable have norm at most one. Those in the second
variable have norm at most the divisor count. -/
theorem upper_half_case_three_remove {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N J : ℕ) (hJ : N + 1 < 2 ^ J) (P z D V : ℝ)
    (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V)
    (G : ℕ → Ω → ℂ) (hG : ∀ n, MemLp (G n) 2 μ)
    (hGzero : ∀ n ∉ Finset.Icc 1 N, ∀ t, G n t = 0) :
    ∃ a b : ℕ → ℂ, (∀ e, ‖a e‖ ≤ 1) ∧
      (∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) ∧
      (∀ u : ℕ, ‖b u‖ ≤ (u.divisors.card : ℝ)) ∧
      (∫ t, ‖∑ n ∈ Finset.Icc 1 N,
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
          then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
          else 0) * G n t‖ ^ 2 ∂μ) ≤
      (J : ℝ) ^ 8 * (∫ t, ‖∑ n ∈ Finset.Icc 1 N,
        (∑ e ∈ n.divisors, a e * b (n / e)) * G n t‖ ^ 2 ∂μ) := by
  classical
  let S := Finset.Icc 1 N
  let mu (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  let small (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z
  let a₀ (e : ℕ) := if Squarefree e ∧ small e ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V then mu e else 0
  let b₀ (f : ℕ) := if Squarefree f ∧ small f ∧ 1 < f then mu f else 0
  let F e f (t : Ω) := ∑ k ∈ S, G (e * f * k) t
  let cond (e f : ℕ) := Squarefree e ∧ Squarefree f ∧ small (e * f) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
    D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
    (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q
  let c (e f : ℕ) := if cond e f then mu e * mu f else 0
  obtain ⟨cuts, hlength, hl, hr, hcuts⟩ := upper_half_case_three_coordinates N D V
  have hF (e f : ℕ) : MemLp (F e f) 2 μ :=
    memLp_finsetSum S (fun k _ => hG (e * f * k))
  obtain ⟨a, b', ha, hb', hE⟩ := upper_half_order_cuts_energy μ S S F hF J cuts
    (fun p hp e he => (hl p hp e he).trans_lt hJ)
    (fun p hp f hf => (hr p hp f hf).trans_lt hJ) a₀ b₀
  let b (u : ℕ) := ∑ f ∈ u.divisors, b' f
  have hmu (d : ℕ) : ‖mu d‖ ≤ 1 := by
    simpa [mu] using (show (↑|ArithmeticFunction.moebius d| : ℝ) ≤ 1 by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
  have haunit (e : ℕ) : ‖a e‖ ≤ 1 := (ha e).trans (by
    dsimp only [a₀]
    split
    · exact hmu e
    · simp)
  have hbunit (f : ℕ) : ‖b' f‖ ≤ 1 := (hb' f).trans (by
    dsimp only [b₀]
    split
    · exact hmu f
    · simp)
  have hsupport (e : ℕ) (h : ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V)) : a e = 0 := by
    have hh := ha e
    have hz0 : a₀ e = 0 := by
      dsimp only [a₀]
      exact ite_eq_right (fun hcond => h hcond.2.2)
    rw [hz0, norm_zero, norm_le_zero_iff] at hh
    exact hh
  have hb (u : ℕ) : ‖b u‖ ≤ (u.divisors.card : ℝ) := by
    calc
      _ ≤ ∑ f ∈ u.divisors, ‖b' f‖ := norm_sum_le _ _
      _ ≤ ∑ _f ∈ u.divisors, (1 : ℝ) := Finset.sum_le_sum fun f _ => hbunit f
      _ = _ := by simp
  refine ⟨a, b, haunit, hsupport, hb, ?_⟩
  have hc (e f : ℕ) (he : e ∈ S) (hf : f ∈ S) :
      c e f = if ∀ p ∈ cuts, p.1 e < p.2 f then a₀ e * b₀ f else 0 := by
    by_cases h : cond e f
    · have hOriginal := h
      obtain ⟨heS, hfS, hsmall, horder, hD, hD', heV, q, hq, hqf, hcq⟩ := h
      have heSmall : small e := fun p hp hd => hsmall p hp (dvd_mul_of_dvd_left hd f)
      have hfSmall : small f := fun p hp hd => hsmall p hp (dvd_mul_of_dvd_right hd e)
      have hepos : (0 : ℝ) < e := by
        exact_mod_cast (show 0 < e from (Finset.mem_Icc.mp he).1)
      have heP : P ≤ (e : ℝ) := by
        have hqz := hfSmall q hq hqf
        have hlt := mul_lt_mul_of_pos_left hqz hepos
        exact le_of_not_gt fun heP =>
          (not_lt_of_ge (hcq.trans hlt.le)) ((mul_lt_mul_of_pos_right heP hz).trans_le hPV)
      have he1 : 1 < e := by exact_mod_cast hP.trans_le heP
      have hf1 : 1 < f := hq.one_lt.trans_le (Nat.le_of_dvd (Finset.mem_Icc.mp hf).1 hqf)
      have hp := (hcuts e f he hf he1 hf1).mpr ⟨horder, hD, hD', q, hq, hqf, hcq⟩
      rw [ite_eq_left hp]
      simp [c, a₀, b₀, hOriginal, heS, hfS, heSmall, hfSmall, heP, heV, hf1]
    · dsimp only [c]
      rw [ite_eq_right h]
      by_cases hcut : ∀ p ∈ cuts, p.1 e < p.2 f
      · rw [ite_eq_left hcut]
        by_cases heC : Squarefree e ∧ small e ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V
        · by_cases hfC : Squarefree f ∧ small f ∧ 1 < f
          · have he1 : 1 < e := by exact_mod_cast hP.trans_le heC.2.2.1
            have ⟨hord, hD, hD', hcross⟩ := (hcuts e f he hf he1 hfC.2.2).mp hcut
            exfalso
            apply h
            refine ⟨heC.1, hfC.1, ?_, hord, hD, hD', heC.2.2.2, hcross⟩
            intro p hp hpd
            rcases hp.dvd_mul.mp hpd with hpe | hpf
            · exact heC.2.1 p hp hpe
            · exact hfC.2.1 p hp hpf
          · simp [b₀, hfC]
        · simp [a₀, heC]
      · rw [ite_eq_right hcut]
  have htriple (w : ℕ → ℕ → ℂ) (t : Ω) :
      (∑ e ∈ S, ∑ f ∈ S, w e f * F e f t) =
        ∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f) * G n t := by
    have hh := upper_half_triple_divisor_reindex N w (fun n => G n t) (fun n hn => hGzero n hn t)
    simpa only [S, F, smul_eq_mul, Finset.sum_mul] using hh
  have hLeft (t : Ω) :
      (∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, c e f) * G n t) =
        ∑ e ∈ S, ∑ f ∈ S,
          if ∀ p ∈ cuts, p.1 e < p.2 f then a₀ e * b₀ f * F e f t else 0 := by
    rw [← htriple]
    exact Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => by
      rw [hc e f he hf, ite_mul, zero_mul]
  have hRight (t : Ω) :
      (∑ e ∈ S, ∑ f ∈ S, a e * b' f * F e f t) =
        ∑ n ∈ S, (∑ e ∈ n.divisors, a e * b (n / e)) * G n t := by
    simp only [htriple, b, Finset.mul_sum]
  simp_rw [hRight, hlength] at hE
  change (∫ t, ‖∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, c e f) * G n t‖ ^ 2 ∂μ) ≤ _
  simp_rw [hLeft]
  exact hE

end LeanLab.KumchevLiu2007.BlockSplit628

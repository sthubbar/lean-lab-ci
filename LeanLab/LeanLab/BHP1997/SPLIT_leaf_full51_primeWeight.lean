/-
Split of the raw prime piece of `SPLIT_leaf_full51_rawLower`: display 5.1 in the full-sum
form for the prime indicator coefficient `Decomp132.primeWeight`.

The proof of the prime piece treats the t variable according to where it sits relative
to the scale `k = x ^ (11 / 20 + eps) / (q * sieveQ eps x)` of the Poisson-type weight.
The integration range is cut into four adjacent pieces: the two high frequency tails
`[-Y, -k]` and `[k, Y]` where `t ^ 2` dominates the kernel denominator, and the two low
frequency core pieces `[-k, 0]` and `[0, k]` where the denominator is bounded by the
flat regime. Every piece keeps the full m sum over `rightInterval` and the full sum over
the nonprincipal characters off `excSet`.

The assembly is interval additivity of the t integral plus monotonicity of the character
sum in the constant. No new definition. AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_rawLower

namespace LeanLab.BHP1997.Fable1129EM0Cut
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count
open scoped BigOperators FourierTransform
open MeasureTheory

/-- LEAF: the negative tail step of the prime piece. This bounds the display 5.1
left-hand side for the prime indicator coefficient with the t integral taken only over
`t in [-x ^ (11 / 20 + eps), -k]`, where `k = x ^ (11 / 20 + eps) / (q * sieveQ eps x)`.
In this range `t ^ 2` dominates the `t ^ 2` term of the kernel denominator, so the
weight decays like `t ^ (-2)`. Strictly easier than the full statement: one closed
adjacent quarter of the symmetric integration range. Non-vacuous: at `q = 1` the
character sum is empty; for `q >= 1` the range has positive length eventually. -/
theorem leaf_full51_primeWeight_negTail (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(-(x ^ (11 / 20 + ε) / (q * sieveQ ε x))),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the negative core step of the prime piece. This bounds the display 5.1
left-hand side for the prime indicator coefficient with the t integral taken only over
`t in [-k, 0]`, where `k = x ^ (11 / 20 + eps) / (q * sieveQ eps x)`. In this range the
kernel denominator sits in its flat regime, comparable to its value at `t = 0`.
Strictly easier than the full statement: one closed adjacent quarter of the symmetric
integration range. Non-vacuous: at `q = 1` the character sum is empty; for `q >= 1`
the range has positive length eventually. -/
theorem leaf_full51_primeWeight_negCore (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-(x ^ (11 / 20 + ε) / (q * sieveQ ε x)))..0,
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the positive core step of the prime piece. This bounds the display 5.1
left-hand side for the prime indicator coefficient with the t integral taken only over
`t in [0, k]`, where `k = x ^ (11 / 20 + eps) / (q * sieveQ eps x)`. In this range the
kernel denominator sits in its flat regime, comparable to its value at `t = 0`.
Strictly easier than the full statement: one closed adjacent quarter of the symmetric
integration range. Non-vacuous: at `q = 1` the character sum is empty; for `q >= 1`
the range has positive length eventually. -/
theorem leaf_full51_primeWeight_posCore (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the positive tail step of the prime piece. This bounds the display 5.1
left-hand side for the prime indicator coefficient with the t integral taken only over
`t in [k, x ^ (11 / 20 + eps)]`, where `k = x ^ (11 / 20 + eps) / (q * sieveQ eps x)`.
In this range `t ^ 2` dominates the `t ^ 2` term of the kernel denominator, so the
weight decays like `t ^ (-2)`. Strictly easier than the full statement: one closed
adjacent quarter of the symmetric integration range. Non-vacuous: at `q = 1` the
character sum is empty; for `q >= 1` the range has positive length eventually. -/
theorem leaf_full51_primeWeight_posTail (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- The four adjacent pieces of the t range add up to the full symmetric display 5.1
inequality for the prime indicator coefficient. The integrand is continuous because every
m in the right interval is nonzero and the kernel denominator is positive, so the interval
integral splits at both cut points `-k` and `k` and at zero. The character sum splits
under addition, so the four piecewise bounds combine into one constant. -/
theorem leaf_full51_primeWeight_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨C1, h1⟩ := leaf_full51_primeWeight_negTail h4 h9 hε hε8 A' hA'
  obtain ⟨C2, h2⟩ := leaf_full51_primeWeight_negCore h4 h9 hε hε8 A' hA'
  obtain ⟨C3, h3⟩ := leaf_full51_primeWeight_posCore h4 h9 hε hε8 A' hA'
  obtain ⟨C4, h4'⟩ := leaf_full51_primeWeight_posTail h4 h9 hε hε8 A' hA'
  refine ⟨max (max (max (max C1 C2) C3) C4) (max 1 (C1 + C2 + C3 + C4)),
    fun x hx q hq1 hq2 => ?_⟩
  have hC : (max (max (max (max C1 C2) C3) C4) (max 1 (C1 + C2 + C3 + C4))) ≤ x := hx
  have hX1 : max (max (max C1 C2) C3) C4 ≤ x := (le_max_left _ _).trans hC
  have hX2 : max (max C1 C2) C3 ≤ x := (le_max_left _ _).trans hX1
  have hX3 : max C1 C2 ≤ x := (le_max_left _ _).trans hX2
  have hxC1 : C1 ≤ x := (le_max_left _ _).trans hX3
  have hxC2 : C2 ≤ x := (le_max_right _ _).trans hX3
  have hxC3 : C3 ≤ x := (le_max_right _ _).trans hX2
  have hxC4 : C4 ≤ x := (le_max_right _ _).trans hX1
  have hY1 : max 1 (C1 + C2 + C3 + C4) ≤ x := (le_max_right _ _).trans hC
  have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hY1
  have hSigma : C1 + C2 + C3 + C4 ≤ max (max (max (max C1 C2) C3) C4) (max 1 (C1 + C2 + C3 + C4)) :=
    (le_max_right 1 (C1 + C2 + C3 + C4)).trans (le_max_right _ _)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hqs : 1 ≤ q * sieveQ ε x :=
    calc (1 : ℕ) = 1 * 1 := (Nat.mul_one 1).symm
      _ ≤ q * sieveQ ε x := Nat.mul_le_mul hq1 (hq1.trans hq2)
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by exact_mod_cast hqs)
  have hB : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hs : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    have h := (Finset.mem_Ioc.mp hm).1
    exact (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  have hcont : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun t : ℝ => ‖∑ m ∈ rightInterval ε x,
          (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) :=
    fun χ => prefix_cont (rightInterval ε x) hs q χ
      (fun m => LeanLab.BHP1997.Decomp132.primeWeight m) hk
  have e1 : ∀ χ : DirichletCharacter ℂ q,
      ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) =
      (∫ t in (-x ^ (11 / 20 + ε))..0,
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        ∫ t in 0..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) :=
    fun χ => (intervalIntegral.integral_add_adjacent_intervals
      ((hcont χ).intervalIntegrable _ _) ((hcont χ).intervalIntegrable _ _)).symm
  have e2 : ∀ χ : DirichletCharacter ℂ q,
      ∫ t in (-x ^ (11 / 20 + ε))..0,
        ‖∑ m ∈ rightInterval ε x,
            (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) =
      (∫ t in (-x ^ (11 / 20 + ε))..(-(x ^ (11 / 20 + ε) / (q * sieveQ ε x))),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        ∫ t in (-(x ^ (11 / 20 + ε) / (q * sieveQ ε x)))..0,
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) :=
    fun χ => (intervalIntegral.integral_add_adjacent_intervals
      ((hcont χ).intervalIntegrable _ _) ((hcont χ).intervalIntegrable _ _)).symm
  have e3 : ∀ χ : DirichletCharacter ℂ q,
      ∫ t in 0..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x,
            (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) =
      (∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) :=
    fun χ => (intervalIntegral.integral_add_adjacent_intervals
      ((hcont χ).intervalIntegrable _ _) ((hcont χ).intervalIntegrable _ _)).symm
  have hsplit : ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
      ((∫ t in (-x ^ (11 / 20 + ε))..(-(x ^ (11 / 20 + ε) / (q * sieveQ ε x))),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (-(x ^ (11 / 20 + ε) / (q * sieveQ ε x)))..0,
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
        ((∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) := by
    intro χ
    have a := e1 χ
    have b := e2 χ
    have c := e3 χ
    linarith
  have hsum : (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter
        (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
      (((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..(-(x ^ (11 / 20 + ε) / (q * sieveQ ε x))),
              ‖∑ m ∈ rightInterval ε x,
                  (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
            ∫ t in (-(x ^ (11 / 20 + ε) / (q * sieveQ ε x)))..0,
              ‖∑ m ∈ rightInterval ε x,
                  (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) +
        ((∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
            ∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)),
              ‖∑ m ∈ rightInterval ε x,
                  (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
            ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x,
                  (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => hsplit χ
  calc
    (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (LeanLab.BHP1997.Decomp132.primeWeight m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
        = _ := hsum
    _ ≤ ((C1 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') +
            C2 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A')) +
          (C3 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') +
            C4 * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A'))) :=
        add_le_add (add_le_add (h1 x hxC1 q hq1 hq2) (h2 x hxC2 q hq1 hq2))
          (add_le_add (h3 x hxC3 q hq1 hq2) (h4' x hxC4 q hq1 hq2))
    _ = (C1 + C2 + C3 + C4) * ((x ^ (11 / 20 + ε) /
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
    _ ≤ max (max (max (max C1 C2) C3) C4) (max 1 (C1 + C2 + C3 + C4)) *
        ((x ^ (11 / 20 + ε) /
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) :=
        mul_le_mul_of_nonneg_right hSigma hB
    _ = max (max (max (max C1 C2) C3) C4) (max 1 (C1 + C2 + C3 + C4)) *
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.Fable1129EM0Cut

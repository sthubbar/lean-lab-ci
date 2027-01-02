/-
Split of the positive height estimate leaf_l34s_lemma30_pos into the low height
range estimate up to Y / (q * sieveQ ε x) and the high height range estimate from
there to Y, each conditional on an exceptional character family satisfying the page 3
cardinality bound. The assembly takes the exceptional family of the existing
cardinality leaf, adds the two interval estimates, and uses additivity of the interval
integral at the split point.
No new definition and no existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_leaf_l34s_lemma30_pos_high

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1 of the positive height estimate of Lemma 30, the low height range from 0 to
Y / (q * sieveQ ε x), for an exceptional character family satisfying the cardinality bound. -/
theorem leaf_l34s_lemma30_pos_low
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (A : ℝ) (hA : 0 < A) (A' : ℝ) (hA' : 0 < A') :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in 0..((x ^ (11 / 20 + ε) / (q * sieveQ ε x))),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
  sorry

/-- Pages 43 to 45, the high half of the positive height interval.
CONDITIONAL on Theorem 4, Lemma 9 and the first high height estimate. -/
theorem leaf_l34s_lemma30_pos_high
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (A : ℝ) (hA : 0 < A) (A' : ℝ) (hA' : 0 < A') :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
  exact leaf_l34s_lemma30_pos_high_split h4 h9 hε hε8 b hb hsupp E hcard A hA A' hA'

/-- Assembly of the positive height estimate of Lemma 30 from the low and high height
range estimates, with the exceptional family supplied by the existing cardinality leaf. -/
theorem leaf_l34s_lemma30_pos_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hcard⟩ := leaf_l34s_lemma30_card h4 h9 hε hε8 b hb hsupp
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨Clow, hlow⟩ :=
    leaf_l34s_lemma30_pos_low h4 h9 hε hε8 b hb hsupp E hcard A hA A' hA'
  obtain ⟨Chigh, hhigh⟩ :=
    leaf_l34s_lemma30_pos_high h4 h9 hε hε8 b hb hsupp E hcard A hA A' hA'
  obtain ⟨Ccard, hcardb⟩ := hcard A hA
  refine ⟨|Ccard| + |Clow| + |Chigh| + 2, fun x hx q hq1 hq2 => ?_⟩
  have hAbsC := abs_nonneg Ccard
  have hAbsL := abs_nonneg Clow
  have hAbsH := abs_nonneg Chigh
  have hxCard : Ccard ≤ x := by
    have h5 := le_abs_self Ccard
    linarith
  have hxLow : Clow ≤ x := by
    have h5 := le_abs_self Clow
    linarith
  have hxHigh : Chigh ≤ x := by
    have h5 := le_abs_self Chigh
    linarith
  have hx2 : 2 ≤ x := by
    linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hQpos : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    exact_mod_cast (le_trans hq1 hq2)
  have hqQ : (1 : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by
    nlinarith [hqpos, hQpos]
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hHpos : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hYpos (lt_of_lt_of_le zero_lt_one hqQ)
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hlog0 _)
  have hCcardTop : Ccard ≤ |Ccard| + |Clow| + |Chigh| + 2 := by
    have h4 := le_abs_self Ccard
    linarith
  have hconst : Clow + Chigh ≤ |Ccard| + |Clow| + |Chigh| + 2 := by
    have h3 := le_abs_self Clow
    have h4 := le_abs_self Chigh
    linarith
  constructor
  · have hcardq := hcardb x hxCard q hq1 hq2
    have hcardq' : ((E A x q).card : ℝ) ≤
        Ccard * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      simpa [mul_assoc] using hcardq
    have h1 := mul_le_mul_of_nonneg_right hCcardTop hK
    have h2 := hcardq'.trans h1
    simpa [mul_assoc] using h2
  · let F : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
        ‖∑ m ∈ rightInterval ε x,
            ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
          χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)
    have hcont : ∀ χ : DirichletCharacter ℂ q, Continuous (F χ) := by
      intro χ
      have hc := l34s_cont ε x q χ
        (fun m => ∑ n ∈ m.divisors, b x n *
          upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) hHpos
      simpa [F] using hc
    have hsplit : ∀ χ : DirichletCharacter ℂ q,
        (∫ t in 0..(x ^ (11 / 20 + ε)), F χ t) =
          (∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)), F χ t) +
          (∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) := by
      intro χ
      have hc := hcont χ
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    have hsum_split :
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε)), F χ t) =
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)), F χ t) +
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun χ _ => hsplit χ)
    let M : ℝ := (x ^ (11 / 20 + ε) /
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
    have hM0 : 0 ≤ M := by
      refine mul_nonneg (div_nonneg hYpos.le (sq_nonneg _)) (Real.rpow_nonneg hlog0 _)
    have hlowq := hlow x hxLow q hq1 hq2
    have hhighq := hhigh x hxHigh q hq1 hq2
    have hlowM :
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)), F χ t) ≤ Clow * M := by
      have h := hlowq
      simp only [F, M, mul_assoc] at h ⊢
      exact h
    have hhighM :
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) ≤
          Chigh * M := by
      have h := hhighq
      simp only [F, M, mul_assoc] at h ⊢
      exact h
    change (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
      ∫ t in 0..(x ^ (11 / 20 + ε)), F χ t) ≤
      (|Ccard| + |Clow| + |Chigh| + 2) *
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A')
    calc
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in 0..(x ^ (11 / 20 + ε)), F χ t)
          = (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
              ∫ t in 0..(x ^ (11 / 20 + ε) / (q * sieveQ ε x)), F χ t) +
            (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
              ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) :=
            hsum_split
      _ ≤ Clow * M + Chigh * M := add_le_add hlowM hhighM
      _ = (Clow + Chigh) * M := by ring
      _ ≤ (|Ccard| + |Clow| + |Chigh| + 2) * M :=
            mul_le_mul_of_nonneg_right hconst hM0
      _ = (|Ccard| + |Clow| + |Chigh| + 2) *
            (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by simp only [M]; ring

end LeanLab.BHP1997.DecompC165d

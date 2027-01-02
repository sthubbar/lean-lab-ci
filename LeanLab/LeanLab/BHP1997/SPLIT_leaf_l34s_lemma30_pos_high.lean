/-
Split of the high height range estimate leaf_l34s_lemma30_pos_high into the two
adjacent subintervals of the high range, from Y / (q * sieveQ ε x) to the midpoint
and from the midpoint to Y. The assembly joins the two interval estimates by
additivity of the interval integral at the midpoint.
No new definition and no existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_leaf_l34s_lemma30_pos

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1 of the high height range estimate of Lemma 30, the lower half of the
high range from Y / (q * sieveQ ε x) to the midpoint of that lower endpoint and Y. -/
theorem leaf_l34s_lemma30_pos_high_first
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
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
  sorry

/-- LEAF: Step 2 of the high height range estimate of Lemma 30, the upper half of the
high range from the midpoint of the lower endpoint and Y to Y. -/
theorem leaf_l34s_lemma30_pos_high_second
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
        ∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
  sorry

/-- Assembly of the high height range estimate of Lemma 30 from the two adjacent
subinterval estimates and additivity of the interval integral. -/
theorem leaf_l34s_lemma30_pos_high_split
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
  obtain ⟨C1, h1⟩ :=
    leaf_l34s_lemma30_pos_high_first h4 h9 hε hε8 b hb hsupp E hcard A hA A' hA'
  obtain ⟨C2, h2⟩ :=
    leaf_l34s_lemma30_pos_high_second h4 h9 hε hε8 b hb hsupp E hcard A hA A' hA'
  refine ⟨|C1| + |C2| + 2, fun x hx q hq1 hq2 => ?_⟩
  have hxC1 : C1 ≤ x := by
    have h := le_abs_self C1
    have h2 := abs_nonneg C2
    linarith
  have hxC2 : C2 ≤ x := by
    have h := le_abs_self C2
    have h2 := abs_nonneg C1
    linarith
  have hx1 : 1 ≤ x := by
    have h1' := abs_nonneg C1
    have h2' := abs_nonneg C2
    linarith
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hQpos : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    exact_mod_cast (le_trans hq1 hq2)
  have hqQ : (1 : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by
    nlinarith [hqpos, hQpos]
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hHpos : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hYpos (lt_of_lt_of_le zero_lt_one hqQ)
  let F : DirichletCharacter ℂ q → ℝ → ℝ := fun χ t =>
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
      (∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) =
        (∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2), F χ t) +
        (∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)), F χ t) := by
    intro χ
    have hc := hcont χ
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hsum_split :
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) =
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2), F χ t) +
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)), F χ t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun χ _ => hsplit χ)
  let Kf : ℝ := (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')
  have hK0 : 0 ≤ Kf := by
    refine mul_nonneg (div_nonneg hYpos.le (sq_nonneg _)) (Real.rpow_nonneg hlog0 _)
  have hfirstx := h1 x hxC1 q hq1 hq2
  have hsecondx := h2 x hxC2 q hq1 hq2
  have hfirstK :
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2), F χ t) ≤ C1 * Kf := by
    have h := hfirstx
    simp only [F, Kf, mul_assoc] at h ⊢
    exact h
  have hsecondK :
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)), F χ t) ≤ C2 * Kf := by
    have h := hsecondx
    simp only [F, Kf, mul_assoc] at h ⊢
    exact h
  have hconst : C1 + C2 ≤ |C1| + |C2| + 2 := by
    have h3 := le_abs_self C1
    have h4 := le_abs_self C2
    linarith
  change (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
    ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t) ≤
    (|C1| + |C2| + 2) *
      (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A')
  calc
    (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
      ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..(x ^ (11 / 20 + ε)), F χ t)
        = (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (x ^ (11 / 20 + ε) / (q * sieveQ ε x))..((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2), F χ t) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in ((x ^ (11 / 20 + ε) / (q * sieveQ ε x) + x ^ (11 / 20 + ε)) / 2)..(x ^ (11 / 20 + ε)), F χ t) :=
          hsum_split
    _ ≤ C1 * Kf + C2 * Kf := add_le_add hfirstK hsecondK
    _ = (C1 + C2) * Kf := by ring
    _ ≤ (|C1| + |C2| + 2) * Kf :=
          mul_le_mul_of_nonneg_right hconst hK0
    _ = (|C1| + |C2| + 2) *
          (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by simp only [Kf]; ring

end LeanLab.BHP1997.DecompC165d

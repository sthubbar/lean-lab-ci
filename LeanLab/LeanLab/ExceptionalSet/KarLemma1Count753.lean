import LeanLab.ExceptionalSet.SPLIT_leaf_karLemma1_mvt
import LeanLab.ExceptionalSet.KarLemma1Next
import LeanLab.ExceptionalSet.KarLemma1SmallDegrees753

/-! The counting form of Karacuba's mean value bound. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Karacuba 1971, page 243, Lemma 1 in counting form, for every admissible moment order. -/
theorem intervalPowerMoment_vinogradov_of_le (n l b P : ℕ) (hn : 12 ≤ n) (hl : 0 < l)
    (hb : n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ≤ b) (hP : 0 < P) :
    intervalPowerMoment n P b <
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  rw [← integral_eq_intervalPowerMoment]
  exact leaf_karLemma1_mvt_split n hn l hl b hb P hP

/-- The exact successor implication of KarLemma1Next follows from the threshold bound.
The source is Karacuba 1971, page 243, Lemma 1. -/
theorem solution_count_succ753 : type_of% @leaf_solution_count_succ := by
  intro n hn m _ _ P hP
  have hl : 0 < m + 1 := Nat.succ_pos m
  rw [← leaf_integral_eq_solution_count n hn (m + 1) hl P hP]
  have hexp := leaf_excess_exponent_identity n hn (m + 1) hl P hP
  simp only [Nat.cast_add, Nat.cast_one] at hexp ⊢
  rw [hexp]
  simpa only [Nat.cast_add, Nat.cast_one] using leaf_mvt_threshold n hn (m + 1) hl P hP

/-- Karacuba 1971, page 243, Lemma 1 in counting form.
The estimate holds in every admissible moment for degrees at least two. -/
theorem intervalPowerMoment_vinogradov_from_two_of_le (n l b P : ℕ) (hn : 2 ≤ n) (hl : 0 < l)
    (hb : n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ≤ b) (hP : 0 < P) :
    intervalPowerMoment n P b <
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  let D : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2
  let E : ℝ := D * (1 - 1 / (n : ℝ)) ^ l
  let C : ℝ := (20 * n : ℝ) ^ (D * l)
  let b₀ : ℕ := n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊
  let a : ℕ := b - b₀
  have hab : a + b₀ = b := Nat.sub_add_cancel hb
  have hab' : (a : ℝ) + b₀ = b := by exact_mod_cast hab
  have hbound : intervalPowerMoment n P b₀ < C * (P : ℝ) ^ (2 * (b₀ : ℝ) - D + E) :=
    intervalPowerMoment_vinogradov_from_two n l P hn hl hP
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  change intervalPowerMoment n P b < C * (P : ℝ) ^ (2 * (b : ℝ) - D + E)
  calc
    intervalPowerMoment n P b ≤ (P : ℝ) ^ (2 * a) * intervalPowerMoment n P b₀ := by
      simpa only [hab] using intervalPowerMoment_add_le n P a b₀
    _ < (P : ℝ) ^ (2 * a) * (C * (P : ℝ) ^ (2 * (b₀ : ℝ) - D + E)) :=
      mul_lt_mul_of_pos_left hbound (by positivity)
    _ = C * (P : ℝ) ^ (2 * (b : ℝ) - D + E) := by
      rw [show (P : ℝ) ^ (2 * a) = (P : ℝ) ^ (2 * (a : ℝ)) by
        rw [← Real.rpow_natCast]
        push_cast; rfl]
      rw [mul_left_comm, ← Real.rpow_add hP']
      congr 2
      linarith only [hab']

/-- The cube integral of Karacuba 1971, page 243, Lemma 1,
at every admissible moment for degrees at least two. -/
theorem karLemma1_from_two753 :
    ∀ n : ℕ, 2 ≤ n → ∀ l : ℕ, 0 < l → ∀ b : ℕ,
      n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ≤ b → ∀ P : ℕ, 0 < P →
      ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
          (2 * b : ℕ) <
        (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
          (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2 +
            ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  intro n hn l hl b hb P hP
  rw [integral_eq_intervalPowerMoment]
  exact intervalPowerMoment_vinogradov_from_two_of_le n l b P hn hl hb hP

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

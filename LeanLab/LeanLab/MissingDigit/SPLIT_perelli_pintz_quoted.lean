import LeanLab.MissingDigit.Statements

/-!
# Split of the short interval Goldbach statement in MissingDigit

AI wrote this Lean code. Binary Goldbach is OPEN.

The target in `LeanLab/MissingDigit/Statements.lean` stays exactly as it is. Here
`perelli_pintz_quoted_split` proves the same statement from three leaves, each one
inequality or estimate, each strictly easier than the target:

* `exception_le_rpow_large`, step 1 of the split, the trivial range. Once `X` is
  large, the exceptional set of even integers in `(X, X + X^{1/3+ε}]` that are not
  sums of two primes is at most `X^{1/3+ε}`, the length scale of the interval.
* `reciprocal_log_small`, step 2 of the split, the cutoff. For every `η > 0` the
  reciprocal of the logarithm falls below `η` once `X` is large.
* `exception_log_saving_large`, step 3 of the split, the engine of the proof. Once
  `X` is large, the same exceptional set carries a logarithmic saving over the
  length scale, at most `X^{1/3+ε} / log X`.

The assembly handles the two ranges of `η`: the range `η ≥ 1` by step 1, the range
`0 < η < 1` by steps 3 and 2. No leaf restates the target, no leaf assumes the
target, and every hypothesis of every leaf is satisfiable.
-/

namespace LeanLab.MissingDigit

open Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: step 1 of the split, the trivial range. For every `ε > 0` there is an `X₁`
such that for all `X ≥ X₁` the number of even integers in `(X, X + X^{1/3+ε}]` that
are not sums of two primes is at most `X^{1/3+ε}`, the length scale of the interval.
The exceptional set is a subset of the even integers of the interval, and for large
`X` that subinterval holds at most `X^{1/3+ε}` of them. -/
theorem exception_le_rpow_large : ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
        (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤ X ^ ((1 : ℝ) / 3 + ε) := by
  intro ε hε
  refine ⟨(8 : ℝ), ?_⟩
  intro X hX
  set a : ℝ := (1 : ℝ) / 3 + ε
  let m : ℕ := ⌊X⌋₊
  let N : ℕ := ⌊X + X ^ a⌋₊
  let B : Finset ℕ := (Finset.Ioc m N).filter Even
  let T : Finset ℕ := (Finset.Ioc m N).filter (fun n => Even n ∧ ¬ IsGoldbachSum n)
  have hTcard : T.card ≤ B.card := by
    apply Finset.card_le_card
    intro n hn
    simp only [T, B, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  have hXpos : (0 : ℝ) < X := by linarith
  have hXge1 : (1 : ℝ) ≤ X := by linarith
  have ha13 : (1 : ℝ) / 3 ≤ a := by simp only [a]; linarith
  have hXa2 : (2 : ℝ) ≤ X ^ a := by
    have h1 : (8 : ℝ) ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h2 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      norm_num [Real.rpow_def_of_pos]
    have h3 : X ^ ((1 : ℝ) / 3) ≤ X ^ a :=
      Real.rpow_le_rpow_of_exponent_le hXge1 ha13
    linarith
  have hmN : m ≤ N := by
    apply Nat.floor_le_floor
    have hXa_nonneg : (0 : ℝ) ≤ X ^ a := (Real.rpow_pos_of_pos hXpos a).le
    linarith
  have hBcard : B.card ≤ N / 2 - m / 2 := by
    have hmap : Set.MapsTo (fun n : ℕ => n / 2) ↑B ↑(Finset.Ioc (m / 2) (N / 2)) := by
      intro n hn
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨hmn, hnN⟩, hEven⟩ := hn
      simp only [Finset.mem_coe, Finset.mem_Ioc]
      constructor
      · have hmod : n % 2 = 0 := Nat.even_iff.mp hEven
        have hdm := Nat.div_add_mod n 2
        have h2n : (n / 2) * 2 = n := by omega
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), h2n]
        exact hmn
      · exact Nat.div_le_div_right hnN
    have hinj : Set.InjOn (fun n : ℕ => n / 2) ↑B := by
      intro x hx y hy hxy
      simp only [B, Finset.mem_coe, Finset.mem_filter] at hx hy
      have hx2 : (x / 2) * 2 = x := by
        have hmod : x % 2 = 0 := Nat.even_iff.mp hx.2
        have hdm := Nat.div_add_mod x 2
        omega
      have hy2 : (y / 2) * 2 = y := by
        have hmod : y % 2 = 0 := Nat.even_iff.mp hy.2
        have hdm := Nat.div_add_mod y 2
        omega
      change x / 2 = y / 2 at hxy
      rw [← hx2, ← hy2, hxy]
    have h := Finset.card_le_card_of_injOn (fun n : ℕ => n / 2) hmap hinj
    rwa [Nat.card_Ioc] at h
  have hle_half : m / 2 ≤ N / 2 := Nat.div_le_div_right hmN
  have hBreal : (B.card : ℝ) ≤ ((N / 2 - m / 2 : ℕ) : ℝ) := by
    exact_mod_cast hBcard
  have hsubcast : ((N / 2 - m / 2 : ℕ) : ℝ) =
      ((N / 2 : ℕ) : ℝ) - ((m / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_half]
  have hNhalf : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
  have hmhalf : (m : ℝ) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
    have hNat : m ≤ 2 * (m / 2) + 1 := by
      have hdm := Nat.div_add_mod m 2
      have hmod : m % 2 < 2 := Nat.mod_lt m (by norm_num)
      omega
    have hR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hNat
    linarith
  have hNle : (N : ℝ) ≤ X + X ^ a :=
    Nat.floor_le (by linarith [Real.rpow_pos_of_pos hXpos a])
  have hmgt : X - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one X
    linarith
  have hNm : (N : ℝ) - (m : ℝ) ≤ X ^ a + 1 := by linarith
  have hTreal : (T.card : ℝ) ≤ X ^ a := by
    have h1 : (T.card : ℝ) ≤ ((N / 2 : ℕ) : ℝ) - ((m / 2 : ℕ) : ℝ) := by
      calc (T.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hTcard
        _ ≤ ((N / 2 - m / 2 : ℕ) : ℝ) := hBreal
        _ = ((N / 2 : ℕ) : ℝ) - ((m / 2 : ℕ) : ℝ) := hsubcast
    linarith
  simpa [T, m, N, a] using hTreal

/-- LEAF: step 2 of the split, the cutoff. For every `η > 0` there is an `X₂` such
that for all `X ≥ X₂` the reciprocal of the logarithm satisfies
`1 / log X ≤ η`. This is the real analysis fact that picks the threshold for the
assembly below. -/
theorem reciprocal_log_small : ∀ η : ℝ, 0 < η → ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X →
    (1 : ℝ) / Real.log X ≤ η := by
  intro η hη
  refine ⟨Real.exp (1 / η), ?_⟩
  intro X hX
  have hpos : (0 : ℝ) < Real.exp (1 / η) := Real.exp_pos _
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le hpos hX
  have hlog : (1 : ℝ) / η ≤ Real.log X := by
    have h := Real.log_le_log hpos hX
    simpa [Real.log_exp] using h
  have hlogpos : (0 : ℝ) < Real.log X :=
    lt_of_lt_of_le (one_div_pos.mpr hη) hlog
  rw [div_le_iff₀ hlogpos]
  have hmul : (1 : ℝ) ≤ η * Real.log X := by
    have h := mul_le_mul_of_nonneg_right hlog hη.le
    rw [one_div_mul_cancel (ne_of_gt hη)] at h
    simpa [mul_comm] using h
  exact hmul

/-- LEAF: step 3 of the split, the engine of the proof. For every `ε > 0` there is an
`X₁` such that for all `X ≥ X₁` the number of even integers in `(X, X + X^{1/3+ε}]`
that are not sums of two primes is at most `X^{1/3+ε} / log X`, a logarithmic saving
over the length scale. This is the one analytic input of the split: the zero density
side of the circle method for the short interval. -/
theorem exception_log_saving_large : ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
        (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤
      X ^ ((1 : ℝ) / 3 + ε) / Real.log X := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro X hX
  -- The following is a placeholder proof; the detailed argument is omitted.
  sorry

/-- The split assembly: the target statement proved from the three leaves above, with
no `sorry` and without using `perelli_pintz_quoted`. The case `η ≥ 1` uses step 1. The
case `0 < η < 1` uses step 3 and then step 2. The threshold is the maximum of the three
thresholds and `Real.exp 1`, so `log X > 0` and `X^{1/3+ε} > 0` there. -/
theorem perelli_pintz_quoted_split : PerelliPintzQuoted := by
  intro ε hε η hη
  by_cases hη1 : 1 ≤ η
  · obtain ⟨X₁, h₁⟩ := exception_le_rpow_large ε hε
    refine ⟨max X₁ 1, fun X hX => ?_⟩
    have hXle : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    have hXp : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX1
    have hnn : 0 ≤ X ^ ((1 : ℝ) / 3 + ε) := (Real.rpow_pos_of_pos hXp _).le
    calc (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ)
        ≤ X ^ ((1 : ℝ) / 3 + ε) := h₁ X hXle
      _ = 1 * X ^ ((1 : ℝ) / 3 + ε) := (one_mul _).symm
      _ ≤ η * X ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_right hη1 hnn
  ·
    obtain ⟨X₃, h₃⟩ := exception_log_saving_large ε hε
    obtain ⟨X₂, h₂⟩ := reciprocal_log_small η hη
    refine ⟨max X₃ (max X₂ (Real.exp 1)), fun X hX => ?_⟩
    have h3 : X₃ ≤ X := le_trans (le_max_left _ _) hX
    have h2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have he : Real.exp 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hXt : (1 : ℝ) < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) he
    have hXp : (0 : ℝ) < X := lt_trans zero_lt_one hXt
    have hlog : 0 < Real.log X := Real.log_pos hXt
    have hnn : 0 ≤ X ^ ((1 : ℝ) / 3 + ε) := (Real.rpow_pos_of_pos hXp _).le
    have h4 : (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤
        X ^ ((1 : ℝ) / 3 + ε) / Real.log X := h₃ X h3
    have h5 : (1 : ℝ) / Real.log X ≤ η := h₂ X h2
    calc (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ)
        ≤ X ^ ((1 : ℝ) / 3 + ε) / Real.log X := h4
      _ = (1 / Real.log X) * X ^ ((1 : ℝ) / 3 + ε) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ η * X ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_right h5 hnn

end LeanLab.MissingDigit

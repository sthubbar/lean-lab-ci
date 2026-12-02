/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- Liu and Zhan 1997 page 382 after display 13, used in P0088 page 10
Lemma 3.2. Two products with a shared first variable and positive
overlap have an inner index at most twice the square root divided
by the dyadic scale. The gap is at most the short length divided
by the dyadic scale and the square root. -/
theorem type_two_gap_bounds (x y M : ℝ) (hx : 0 < x) (hM : 0 < M)
    (m n r : ℕ) (hm : M ≤ (m : ℝ))
    (hlo : Real.sqrt x < (m : ℝ) * n)
    (hhi : (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x))
    (hgap : (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r) ≤ y) :
    ((n + r : ℕ) : ℝ) ≤ 2 * Real.sqrt x / M ∧
      (r : ℝ) ≤ y / (M * Real.sqrt x) := by
  have hs := Real.sqrt_pos.mpr hx
  have hs₃ : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx.le]
    linarith
  constructor
  · apply (le_div_iff₀ hM).2
    calc
      _ ≤ ((n + r : ℕ) : ℝ) * m := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ Real.sqrt (3 * x) := by simpa only [mul_comm] using hhi
      _ ≤ _ := hs₃
  · apply (le_div_iff₀ (mul_pos hM hs)).2
    have h : M * Real.sqrt x ≤ (m : ℝ) ^ 2 * (2 * (n : ℝ) + r) := calc
      _ ≤ (m : ℝ) * ((m : ℝ) * n) :=
        mul_le_mul hm hlo.le hs.le (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (show 0 ≤ (n : ℝ) + r by positivity)]
    calc
      _ ≤ (r : ℝ) * ((m : ℝ) ^ 2 * (2 * (n : ℝ) + r)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
      _ ≤ _ := hgap

/-- Liu and Zhan 1997 page 383 before display 12, used in P0088 page 10
Lemma 3.2. For two ordered first variables, the intersection of their
shifted root windows in the second variable is a single finite interval.
Its length is bounded by twice the square root divided by the minimum
first variable. -/
theorem type_two_common_interval (x M : ℝ) (hx : 0 < x) (hM : 0 < M)
    (m k r : ℕ) (hm : M ≤ (m : ℝ)) :
    ∃ L J : ℕ, (J : ℝ) ≤ 2 * Real.sqrt x / M ∧
      ∀ n : ℕ,
        (Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) ∧
          Real.sqrt x < ((m + k : ℕ) : ℝ) * n ∧
            ((m + k : ℕ) : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x)) ↔
        L ≤ n ∧ n < L + J := by
  have hm0 : 0 < (m : ℝ) := hM.trans_le hm
  have hmk : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + k by omega)
  have hmk0 : 0 < ((m + k : ℕ) : ℝ) := hm0.trans_le hmk
  let L := ⌊Real.sqrt x / m⌋₊ + 1
  let U := ⌊Real.sqrt (3 * x) / ((m + k : ℕ) : ℝ)⌋₊
  let J := U + 1 - r - L
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hJ : J ≤ U := by dsimp [J]; omega
  have hU : (U : ℝ) ≤ Real.sqrt (3 * x) / ((m + k : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have hs₃ : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx.le]
    linarith
  refine ⟨L, J, ?_, ?_⟩
  · calc
      (J : ℝ) ≤ (U : ℝ) := by exact_mod_cast hJ
      _ ≤ _ := hU
      _ ≤ 2 * Real.sqrt x / M :=
        (div_le_div_of_nonneg_right hs₃ hmk0.le).trans
          (div_le_div_of_nonneg_left (by positivity) hM (hm.trans hmk))
  · intro n
    have hleft : Real.sqrt x < (m : ℝ) * n ↔ L ≤ n := by
      rw [mul_comm _ (n : ℝ), ← div_lt_iff₀ hm0]
      dsimp only [L]
      rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity : 0 ≤ Real.sqrt x / m)]
    have hright : ((m + k : ℕ) : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) ↔ n + r ≤ U := by
      rw [mul_comm _ ((n + r : ℕ) : ℝ), ← le_div_iff₀ hmk0, Nat.le_floor_iff (by positivity)]
    constructor
    · rintro ⟨hl, _, _, hh⟩
      have hn := hleft.mp hl
      have hnr := hright.mp hh
      exact ⟨hn, by dsimp [J]; omega⟩
    · rintro ⟨hl, hh⟩
      have hl' := hleft.mpr hl
      have hh' := hright.mpr (by dsimp [J] at hh; omega)
      refine ⟨hl', ?_, ?_, hh'⟩
      · exact (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _)).trans hh'
      · exact hl'.trans_le (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _))

end LeanLab.KumchevLiu2007.BlockSplit628

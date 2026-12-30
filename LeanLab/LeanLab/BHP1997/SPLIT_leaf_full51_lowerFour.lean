/-
Split of `Fable1129EM0Cut.leaf_full51_lowerFour` on the lab checkout of BHP1997.
The four-prime coefficient is cut into three pieces according to the size of `m` inside
J: the lower third, the middle third and the upper third of the interval J. Private
additivity and pointwise-congruence helpers assemble the three LEAFs into the exact
parent type. No new definition.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_rawLower

namespace LeanLab.BHP1997.Fable1129EM0Cut
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count
open scoped BigOperators FourierTransform
open MeasureTheory

/-- LEAF: display 5.1 bound for the part of `-lowerFourTerms` supported on the lower third of J, where `m ≤ (4/3) Y` with `Y = x ^ (11/20 + ε)`. -/
theorem leaf_full51_lowerFour_low (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (((if (m : ℝ) ≤ (4 / 3 : ℝ) * x ^ (11 / 20 + ε) then (-lowerFourTerms ε x m : ℝ) else (0 : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: display 5.1 bound for the part of `-lowerFourTerms` supported on the middle third of J, where `(4/3) Y < m ≤ (5/3) Y`. -/
theorem leaf_full51_lowerFour_mid (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (((if (4 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ (5 / 3 : ℝ) * x ^ (11 / 20 + ε) then (-lowerFourTerms ε x m : ℝ) else (0 : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: display 5.1 bound for the part of `-lowerFourTerms` supported on the upper third of J, where `(5/3) Y < m`. -/
theorem leaf_full51_lowerFour_high (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (((if (5 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ) then (-lowerFourTerms ε x m : ℝ) else (0 : ℝ)) : ℝ) : ℂ) *
                χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- Display 5.1 in the full-sum form is closed under sums of coefficient families. -/
private theorem split_lowerFour51_add {ε : ℝ} {b1 b2 : ℝ → ℕ → ℝ}
    (h1 : ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (b1 x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'))
    (h2 : ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (b2 x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((b1 x m + b2 x m : ℝ) : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨Cu, hCu⟩ := h1 A' hA'
  obtain ⟨Cv, hCv⟩ := h2 A' hA'
  refine ⟨max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))), fun x hx q hq1 hq2 => ?_⟩
  have hxu : Cu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxv : Cv ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCC : 2 * (|Cu| + |Cv|) ≤ max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hIu := hCu x hxu q hq1 hq2
  have hIv := hCv x hxv q hq1 hq2
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have habs : Cu + Cv ≤ |Cu| + |Cv| := add_le_add (le_abs_self _) (le_abs_self _)
  have hs : ∀ m ∈ rightInterval ε x, m ≠ 0 := by
    intro m hm
    have h := (Finset.mem_Ioc.mp hm).1
    exact (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  have hpt := fun χ : DirichletCharacter ℂ q =>
    prefix_int_add (rightInterval ε x) hs q χ (b1 x) (b2 x) (fun m => b1 x m + b2 x m)
      (fun m _ => rfl) hk hY.le
  have hS1 := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
    excSet ε x q).filter (· ≠ 1)) => hpt χ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS1
  refine hS1.trans ?_
  calc _ ≤ 2 * (Cu * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) +
        2 * (Cv * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by linarith
    _ = (2 * (Cu + Cv)) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
    _ ≤ max (max Cu Cv) (max 1 (2 * (|Cu| + |Cv|))) *
        ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by ring

/-- Display 5.1 in the full-sum form only sees the coefficients on J for large x. -/
private theorem split_lowerFour51_congr {ε : ℝ} {b b' : ℝ → ℕ → ℝ}
    (h : ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'))
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (b' x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨C, hC⟩ := h A' hA'
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq1 hq2 => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have e : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun χ t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq1 hq2).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A') := by
    have := Real.rpow_nonneg (Real.log_nonneg hx0) (-A')
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hK0

/-- Pointwise partition of the coefficient into the three thirds of J. -/
private theorem split_lowerFour51_partition (ε x : ℝ) (m : ℕ) :
    (if (m : ℝ) ≤ (4 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0) +
    (if (4 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ) ∧
          (m : ℝ) ≤ (5 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0) +
    (if (5 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ)
        then (-lowerFourTerms ε x m : ℝ) else 0) =
    -lowerFourTerms ε x m := by
  let Y : ℝ := x ^ (11 / 20 + ε)
  by_cases h1 : (m : ℝ) ≤ (4 / 3 : ℝ) * Y
  · have h2 : ¬ ((4 / 3 : ℝ) * Y < (m : ℝ) ∧ (m : ℝ) ≤ (5 / 3 : ℝ) * Y) := by
      intro h; linarith [h.1]
    have h3 : ¬ ((5 / 3 : ℝ) * Y < (m : ℝ)) := by intro h; linarith
    simp [Y, h1, h2, h3]
  · have hgt : (4 / 3 : ℝ) * Y < (m : ℝ) := lt_of_not_ge h1
    by_cases h2 : (m : ℝ) ≤ (5 / 3 : ℝ) * Y
    · have h3 : ¬ ((5 / 3 : ℝ) * Y < (m : ℝ)) := by intro h; linarith
      have h1' : ¬ ((m : ℝ) ≤ (4 / 3 : ℝ) * Y) := h1
      have h2' : (4 / 3 : ℝ) * Y < (m : ℝ) ∧ (m : ℝ) ≤ (5 / 3 : ℝ) * Y := ⟨hgt, h2⟩
      simp [Y, h1', h2', h3]
    · have h3 : (5 / 3 : ℝ) * Y < (m : ℝ) := lt_of_not_ge h2
      have h1' : ¬ ((m : ℝ) ≤ (4 / 3 : ℝ) * Y) := h1
      have h2' : ¬ ((4 / 3 : ℝ) * Y < (m : ℝ) ∧ (m : ℝ) ≤ (5 / 3 : ℝ) * Y) := by
        intro h; exact h2 h.2
      simp [Y, h1', h2', h3]

theorem leaf_full51_lowerFour_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((-lowerFourTerms ε x m : ℝ) : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have h1 := leaf_full51_lowerFour_low h4 h9 hε hε8
  have h2 := leaf_full51_lowerFour_mid h4 h9 hε hε8
  have h3 := leaf_full51_lowerFour_high h4 h9 hε hε8
  have h12 := split_lowerFour51_add (ε := ε)
    (b1 := fun x m => if (m : ℝ) ≤ (4 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0)
    (b2 := fun x m => if (4 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ) ∧
          (m : ℝ) ≤ (5 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0) h1 h2
  have h123 := split_lowerFour51_add (ε := ε)
    (b1 := fun x m =>
      (if (m : ℝ) ≤ (4 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0) +
      (if (4 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ) ∧
            (m : ℝ) ≤ (5 / 3 : ℝ) * x ^ (11 / 20 + ε)
        then (-lowerFourTerms ε x m : ℝ) else 0))
    (b2 := fun x m => if (5 / 3 : ℝ) * x ^ (11 / 20 + ε) < (m : ℝ)
        then (-lowerFourTerms ε x m : ℝ) else 0) h12 h3
  refine split_lowerFour51_congr h123 ⟨1, fun x hx m _ => ?_⟩
  exact split_lowerFour51_partition ε x m

end LeanLab.BHP1997.Fable1129EM0Cut

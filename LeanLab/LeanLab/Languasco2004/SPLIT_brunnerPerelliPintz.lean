/-
Split of the Hardy-Littlewood exceptional count power saving at k = 2 into a dyadic
block estimate for the exceptional count and an elementary aggregation from block
bounds to the cumulative bound. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: dyadic block estimate. On every dyadic block from 2 to the j power up to
2 to the j plus one power minus one, the number of natural numbers that are neither
a prime plus a positive square nor a perfect square is at most a constant times the
block lower endpoint to the power one minus delta, for some fixed exponent delta
strictly between zero and one. -/
theorem leaf_brunnerPerelliPintz_dyadic_block :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ j : ℕ,
          (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
              (fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n)).card : ℝ) ≤
            C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
  sorry

private lemma geom_sum_le_div_bpp4x7q (r : ℝ) (hr : 1 < r) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ r ^ n / (r - 1) := by
  have hden : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hden, geom_sum_mul r n]
  have hpowpos : 0 < r ^ n := pow_pos (by linarith) n
  linarith

private lemma dyadic_block_rpow_bpp4x7q (δ : ℝ) (j : ℕ) :
    (((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) = ((2 : ℝ) ^ (1 - δ)) ^ j := by
  have h2 : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_num
  rw [h2, ← Real.rpow_natCast (2 : ℝ) j,
    ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num) (j : ℝ) (1 - δ),
    mul_comm (j : ℝ) (1 - δ),
    Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  exact Real.rpow_natCast ((2 : ℝ) ^ (1 - δ)) j

private lemma subset_biUnion_dyadic_bpp4x7q (X J : ℕ)
    (hXJ : X < 2 ^ (J + 1)) :
    Finset.Icc 1 X ⊆
      (Finset.range (J + 1)).biUnion
        (fun j : ℕ => Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)) := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hn1 : 1 ≤ n := hn.1
  have hnX : n ≤ X := hn.2
  let j := Nat.log 2 n
  have hjle : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hjlt : n < 2 ^ (j + 1) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    simpa [j, Nat.succ_eq_add_one] using h
  have hjJ : j < J + 1 := by
    have hlt : 2 ^ j < 2 ^ (J + 1) := lt_of_le_of_lt hjle (lt_of_le_of_lt hnX hXJ)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  rw [Finset.mem_biUnion]
  refine ⟨j, Finset.mem_range.mpr hjJ, ?_⟩
  rw [Finset.mem_Icc]
  exact ⟨hjle, by omega⟩

/-- LEAF: dyadic aggregation. If the exceptional count obeys a power saving bound on
every dyadic block with exponent delta between zero and one and constant C, then the
cumulative count up to X obeys a bound with the same exponent delta and a constant
depending on C and delta. -/
theorem leaf_brunnerPerelliPintz_dyadic_aggregation
    (δ C : ℝ) (hδpos : 0 < δ) (hδlt : δ < 1) (hC : 0 ≤ C)
    (hblock : ∀ j : ℕ,
      (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter
          (fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n)).card : ℝ) ≤
        C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) :
    ∃ C' : ℝ, ∀ X : ℕ, 1 ≤ X →
      (Ek 2 X : ℝ) ≤ C' * (X : ℝ) ^ (1 - δ) := by
  classical
  set r : ℝ := (2 : ℝ) ^ (1 - δ) with hrdef
  have hδlt1 : 0 < 1 - δ := by linarith
  have hexpnonneg : 0 ≤ 1 - δ := le_of_lt hδlt1
  have hrgt1 : 1 < r := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (y := 0) (z := 1 - δ) hδlt1
    rw [Real.rpow_zero] at hlt
    rwa [hrdef]
  have hrpos : 0 < r := by linarith
  have hden : 0 < r - 1 := by linarith
  refine ⟨C * r / (r - 1), ?_⟩
  intro X hX
  let P : ℕ → Prop := fun n : ℕ => ¬ IsHL 2 n ∧ ¬ IsPow 2 n
  let J : ℕ := Nat.log 2 X
  have hXne : X ≠ 0 := by omega
  have h2Jle : 2 ^ J ≤ X := Nat.pow_log_le_self 2 hXne
  have hXlt : X < 2 ^ (J + 1) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    simpa [J, Nat.succ_eq_add_one] using h
  have hsubset := subset_biUnion_dyadic_bpp4x7q X J hXlt
  have hNat : ((Finset.Icc 1 X).filter P).card ≤
      ∑ j ∈ Finset.range (J + 1),
        ((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter P).card := by
    calc
      ((Finset.Icc 1 X).filter P).card
          ≤ (((Finset.range (J + 1)).biUnion
              (fun j : ℕ => Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1))).filter P).card := by
            apply Finset.card_le_card
            intro n hn
            rw [Finset.mem_filter] at hn ⊢
            exact ⟨hsubset hn.1, hn.2⟩
      _ = ((Finset.range (J + 1)).biUnion
              (fun j : ℕ =>
                (Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter P)).card := by
            congr 1
            ext n
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            constructor
            · rintro ⟨⟨j, hj, hjn⟩, hP⟩
              exact ⟨j, hj, hjn, hP⟩
            · rintro ⟨j, hj, hjn, hP⟩
              exact ⟨⟨j, hj, hjn⟩, hP⟩
      _ ≤ ∑ j ∈ Finset.range (J + 1),
            ((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter P).card :=
            Finset.card_biUnion_le
  have hcardReal : (Ek 2 X : ℝ) ≤
      ∑ j ∈ Finset.range (J + 1), C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
    unfold Ek
    change (((Finset.Icc 1 X).filter P).card : ℝ) ≤ _
    calc
      (((Finset.Icc 1 X).filter P).card : ℝ)
          ≤ ((∑ j ∈ Finset.range (J + 1),
              ((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter P).card : ℕ) : ℝ) := by
            exact_mod_cast hNat
      _ = ∑ j ∈ Finset.range (J + 1),
            (((Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1)).filter P).card : ℝ) := by
            rw [Nat.cast_sum]
      _ ≤ ∑ j ∈ Finset.range (J + 1),
            C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) := by
            apply Finset.sum_le_sum
            intro j hj
            exact hblock j
  have h2J1le : ((2 ^ (J + 1) : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    have heq : 2 ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ']
    rw [heq]
    exact_mod_cast Nat.mul_le_mul_left 2 h2Jle
  have hpowbound : (((2 ^ (J + 1) : ℕ) : ℝ) ^ (1 - δ)) ≤ r * (X : ℝ) ^ (1 - δ) := by
    have hbase : (0 : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by positivity
    have hle := Real.rpow_le_rpow hbase h2J1le hexpnonneg
    have hmul : (2 * (X : ℝ)) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * (X : ℝ) ^ (1 - δ) :=
      Real.mul_rpow (by norm_num) (by positivity)
    rw [hmul, ← hrdef] at hle
    exact hle
  have hsumEq : (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) ^ (1 - δ))
      = ∑ j ∈ Finset.range (J + 1), r ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [dyadic_block_rpow_bpp4x7q δ j, hrdef]
  have hrpow : r ^ (J + 1) = (((2 ^ (J + 1) : ℕ) : ℝ) ^ (1 - δ)) := by
    rw [hrdef, ← dyadic_block_rpow_bpp4x7q δ (J + 1)]
  have hsumBound : (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) ^ (1 - δ))
      ≤ r * (X : ℝ) ^ (1 - δ) / (r - 1) := by
    rw [hsumEq]
    calc
      (∑ j ∈ Finset.range (J + 1), r ^ j) ≤ r ^ (J + 1) / (r - 1) :=
        geom_sum_le_div_bpp4x7q r hrgt1 (J + 1)
      _ = (((2 ^ (J + 1) : ℕ) : ℝ) ^ (1 - δ)) / (r - 1) := by rw [hrpow]
      _ ≤ r * (X : ℝ) ^ (1 - δ) / (r - 1) :=
        div_le_div_of_nonneg_right hpowbound (le_of_lt hden)
  calc
    (Ek 2 X : ℝ) ≤ ∑ j ∈ Finset.range (J + 1), C * ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) :=
      hcardReal
    _ = C * (∑ j ∈ Finset.range (J + 1), ((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) := by
      rw [Finset.mul_sum]
    _ ≤ C * (r * (X : ℝ) ^ (1 - δ) / (r - 1)) := by
      exact mul_le_mul_of_nonneg_left hsumBound hC
    _ = (C * r / (r - 1)) * (X : ℝ) ^ (1 - δ) := by
      field_simp

/-- Assembly of the Hardy-Littlewood exceptional count power saving at k = 2 from
the dyadic block estimate and the dyadic aggregation step. -/
theorem brunnerPerelliPintz_split : HLPowerSaving 2 := by
  unfold HLPowerSaving
  obtain ⟨δ, hδpos, hδlt, C, hCpos, hblock⟩ := leaf_brunnerPerelliPintz_dyadic_block
  obtain ⟨C', hC'⟩ :=
    leaf_brunnerPerelliPintz_dyadic_aggregation δ C hδpos hδlt (le_of_lt hCpos) hblock
  exact ⟨δ, hδpos, C', hC'⟩

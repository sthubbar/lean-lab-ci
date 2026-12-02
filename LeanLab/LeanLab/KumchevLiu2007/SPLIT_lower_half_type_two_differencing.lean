/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_overlap_sum
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_shift_cauchy
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_budget

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD LeanLab.PNTPort.Vinogradov
open scoped BigOperators Topology Classical

set_option maxHeartbeats 2500000 in
/-- P0088 page 10 Lemma 3.2 and Liu and Zhan 1997
pages 382 and 383 from display 13 to the count before display 12.
Bound the square of the finite triangular overlap sum after the first
Cauchy step. Split off both diagonals and use partial summation on the
remaining terms. This estimate leaves the weighted geometric count
without a rational approximation or logarithmic range. Use the shifted
divisor correlation, the common support interval and Abel on that
interval. Group the resulting frequencies by their product. -/
theorem lower_half_type_two_differencing :
    ∃ C : ℝ, 0 < C ∧ ∀ x y M α : ℝ, 3 ≤ x →
      Real.sqrt x ≤ y → y ≤ x → 1 ≤ M → M ≤ y / Real.sqrt x →
      ∀ bk : ℕ → ℂ, (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ)) →
      let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
      let D := (Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
      let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
      let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then bk (n / m) * phase n else 0
      let N := ⌊100 * y * M / Real.sqrt x⌋₊
      let K := 10 * Real.sqrt x / M
      ((D.card : ℝ) * ∑ m ∈ D, ∑ n ∈ S, ∑ k ∈ S,
        max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) *
          (f m n * (starRingEnd ℂ) (f m k)).re) ^ 2 ≤
        C * Real.log x ^ (32 : ℕ) *
          (M ^ 2 * y ^ 2 * x + y ^ 4 / M +
            y ^ 3 * ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G K (α * n)) := by
  refine ⟨(2 : ℝ) ^ (100 : ℕ), by positivity, ?_⟩
  intro x y M α hx hxy hyx hM hMU b hb
  dsimp only
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let d := ⌊2 * M⌋₊
  let D := (Finset.range (d + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let U := Finset.Icc 1 d
  let s := Real.sqrt x
  let L := Real.log x
  let K := ⌊2 * s / M⌋₊
  let R := ⌊y / (M * s)⌋₊
  let Y := Finset.Icc 1 R
  let V := Finset.Icc 1 K
  let N := ⌊100 * y * M / s⌋₊
  let T := 10 * s / M
  let W := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G T (α * n)
  let A := typeTwoShiftWeight x y M α
  let Q (m n : ℕ) := s < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then b (n / m) * phase n else 0
  let δ := y * (∑ m ∈ D, ∑ n ∈ V, if Q m n then ‖b n‖ ^ 2 else 0)
  let z := ∑ r ∈ Y, ∑ n ∈ V, b (n + r) * (starRingEnd ℂ) (b n) *
    ∑ m ∈ U, A m r n
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hs₂ : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hy : 0 ≤ y := hs0.le.trans hxy
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL0 : 0 ≤ L := by linarith
  have hsx : s ≤ x := by
    change Real.sqrt x ≤ x
    rw [Real.sqrt_le_left hx0.le]
    nlinarith
  have hMs : M ≤ s := hMU.trans ((div_le_iff₀ hs0).mpr (by nlinarith))
  have hdk : (d : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
  have hk : (K : ℝ) ≤ 2 * s / M := Nat.floor_le (by positivity)
  have hr : (R : ℝ) ≤ y / (M * s) := Nat.floor_le (by positivity)
  have hK2 : 2 ≤ K := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    apply (le_div_iff₀ hM0).mpr
    linarith
  have hRsmall : y / (M * s) ≤ s / M := by
    apply (div_le_div_iff₀ (mul_pos hM0 hs0) hM0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hyx hM0.le]
  have hRK : R ≤ K :=
    Nat.floor_mono (hRsmall.trans (div_le_div_of_nonneg_right (by linarith) hM0.le))
  have hlog : Real.log (2 * (K : ℝ)) ≤ 4 * L := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hKx : (K : ℝ) ≤ 2 * x := hk.trans ((div_le_self (by positivity) hM).trans (by gcongr))
    have h := Real.log_le_log (by positivity : 0 < 2 * (K : ℝ)) (show 2 * (K : ℝ) ≤ 4 * x by linarith)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog0 : 0 ≤ Real.log (2 * (K : ℝ)) := by
    apply Real.log_nonneg
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hlogpow : Real.log (2 * (K : ℝ)) ^ (15 : ℕ) ≤ (4 * L) ^ (15 : ℕ) :=
    pow_le_pow_left₀ hlog0 hlog 15
  have hFourth :
      (∑ n ∈ V, (n.divisors.card : ℝ) ^ 2 * ((n + 0).divisors.card : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (46 : ℕ) * K * L ^ (15 : ℕ) := calc
    _ ≤ (2 : ℝ) ^ (16 : ℕ) * K * Real.log (2 * (K : ℝ)) ^ (15 : ℕ) :=
      shifted_divisor_square_correlation K 0 hK2 (Nat.zero_le _)
    _ ≤ (2 : ℝ) ^ (16 : ℕ) * K * (4 * L) ^ (15 : ℕ) := by gcongr
    _ = _ := by ring
  have hDsub : D ⊆ U := by
    intro m hm
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (hM.trans h₂.1 : (1 : ℝ) ≤ m),
      Nat.le_of_lt_succ (Finset.mem_range.mp h₁)⟩
  have hDcard : (D.card : ℝ) ≤ d := by
    have h := Finset.card_le_card hDsub
    simp only [U, Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hTerm (m : ℕ) :
      (∑ n ∈ V, if Q m n then ‖b n‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ (46 : ℕ) * K * L ^ (15 : ℕ) := by
    refine (Finset.sum_le_sum ?_).trans hFourth
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    by_cases h : Q m n
    · rw [ite_eq_left h, Nat.add_zero]
      have hτ : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩⟩
      calc
        _ ≤ (n.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb n hn0) 2
        _ = (n.divisors.card : ℝ) ^ 2 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hτ) (sq_nonneg _)
    · rw [ite_eq_right h]
      positivity
  have hδ0 : 0 ≤ δ := by
    apply mul_nonneg hy
    exact Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun n _ => by split_ifs <;> positivity))
  have hδ : δ ≤ y * d * ((2 : ℝ) ^ (46 : ℕ) * K * L ^ (15 : ℕ)) := calc
    _ ≤ y * ∑ m ∈ D, ((2 : ℝ) ^ (46 : ℕ) * K * L ^ (15 : ℕ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hTerm m)) hy
    _ = y * (D.card : ℝ) * ((2 : ℝ) ^ (46 : ℕ) * K * L ^ (15 : ℕ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr
  have hW0 : 0 ≤ W := by
    apply Finset.sum_nonneg
    intro n _
    exact mul_nonneg (sq_nonneg _) (G_nonneg (by dsimp [T]; positivity) _)
  have hz :
      ‖z‖ ^ 2 ≤ ((2 : ℝ) ^ (46 : ℕ) * K * R * L ^ (15 : ℕ)) *
        ((d : ℝ) * R * K * y ^ 2 + 2 * y ^ 2 * W) := by
    have hC := type_two_shift_cauchy K R hK2 hRK b hb (fun r n => ∑ m ∈ U, A m r n)
    have hSq := type_two_second_bound x y M α hx0 hy hM0
    have hFac :
        (2 : ℝ) ^ (16 : ℕ) * K * R * Real.log (2 * (K : ℝ)) ^ (15 : ℕ) ≤
          (2 : ℝ) ^ (46 : ℕ) * K * R * L ^ (15 : ℕ) := calc
      _ ≤ (2 : ℝ) ^ (16 : ℕ) * K * R * (4 * L) ^ (15 : ℕ) := by gcongr
      _ = _ := by ring
    refine hC.trans (mul_le_mul hFac hSq ?_ (by positivity))
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  change ((D.card : ℝ) * ∑ m ∈ D, ∑ n ∈ S, ∑ k ∈ S,
    max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) * (f m n * (starRingEnd ℂ) (f m k)).re) ^ 2 ≤ _
  have ho := type_two_overlap_sum_eq x y M α hx0 hy hyx hM b
  dsimp only at ho
  rw [ho]
  change ((D.card : ℝ) * (δ + 2 * z.re)) ^ 2 ≤ _
  calc
    _ ≤ ((d : ℝ) * (δ + 2 * z.re)) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hDcard 2) (sq_nonneg _)
    _ ≤ _ := type_two_budget x y M hx hy hM0 d K R hdk hk hr δ W hδ0 hW0 hδ z hz

end LeanLab.KumchevLiu2007.BlockSplit628

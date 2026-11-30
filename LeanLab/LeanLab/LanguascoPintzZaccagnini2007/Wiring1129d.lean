import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma8_blocks1129
import LeanLab.LanguascoPintzZaccagnini2007.Wiring1129b

/-!
P0045 page 6, Iwaniec 1974 pages 101 to 103. Fourth WIRING step of the split Iwaniec chain, S14,
FABLE RESET BURST fable-20261129, on top of Wiring1129b.

`iwaniec_lemma8_circle16_1122_split` and `iwaniec_lemma8_circle17_1122_split` call the block LEAFs
`iwaniec_lemma8_blocks16_1122` and `iwaniec_lemma8_blocks17_1122`, which
SPLIT_iwaniec_lemma8_blocks1129 proves under the names `..._split` from the per block LEAFs.
This file repeats the Lemma 8, Lemma 9 and display assemblies with those proved splits, copying
the private helpers of SPLIT_iwaniec_lemma8_1122 they use. No statement changes; the theorems
below carry the statements of the originals under new names.

Leaves of `repaired_mainJ131_wired4_1129`: the hypotheses `ElazTheorem10Statement1762` and
`JutilaStatement481`, both CITED, and the per block LEAFs `iwaniec_lemma8_block16_1129` and
`iwaniec_lemma8_block17_1129`, given the branches of this burst before it.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Metric Filter
open scoped Topology

noncomputable section

private lemma lpz8_part_add {N : ℕ} (ψ : DirichletCharacter ℂ N) (s : ℂ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    iwPart1122 ψ s a c = iwPart1122 ψ s a b + iwPart1122 ψ s b c := by
  unfold iwPart1122
  rw [Finset.sum_Ico_consecutive _ hab hbc]


/-- The assembly of the proof of Lemma 8, pages 101 and 102, for any value `Lval` of the series:
from the tail bound `T` beyond `Zn`, the dyadic block bound `K` on `[a, Zn)` for `a ≥ Y`,
`a > D`, and the two trivial pieces. -/
private lemma lpz8_assemble {N : ℕ} (ψ : DirichletCharacter ℂ N) (η Yr T K : ℝ) (hη0 : 0 < η)
    (hη1 : η < 1) (hY : 1 ≤ Yr) (hY2 : 2 ≤ ⌈Yr⌉₊) (s : ℂ) (hs : 1 - η < s.re) (D Zn : ℕ)
    (hD : 1 ≤ D) (hK : 0 ≤ K) (Lval : ℂ)
    (htail : ‖Lval - iwPart1122 ψ s 1 Zn‖ ≤ T)
    (hblk : ∀ a : ℕ, ⌈Yr⌉₊ ≤ a → D < a → a ≤ Zn → ‖iwPart1122 ψ s a Zn‖ ≤ K) :
    ‖Lval‖ ≤ T + (η⁻¹ * (Yr ^ η - 1) + 1) + (((D : ℝ) ^ η - 1) * η⁻¹ + K) := by
  set Yn := ⌈Yr⌉₊ with hYn
  have hDη : 1 ≤ (D : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hD) hη0.le
  have hlow0 : 0 ≤ ((D : ℝ) ^ η - 1) * η⁻¹ := by
    have : 0 ≤ (D : ℝ) ^ η - 1 := by linarith
    positivity
  have hP : ‖iwPart1122 ψ s 1 Zn‖ ≤ (η⁻¹ * (Yr ^ η - 1) + 1) + (((D : ℝ) ^ η - 1) * η⁻¹ + K) := by
    rcases Nat.lt_or_ge Yn Zn with hYZ | hYZ
    · rw [lpz8_part_add ψ s (show 1 ≤ Yn by omega) hYZ.le]
      have hh := iwaniec_lemma8_head1122 ψ η Yr hη0 hη1 hY s hs Yn le_rfl
      have hmid : ‖iwPart1122 ψ s Yn Zn‖ ≤ ((D : ℝ) ^ η - 1) * η⁻¹ + K := by
        by_cases hDY : D + 1 ≤ Yn
        · have := hblk Yn le_rfl (by omega) hYZ.le
          linarith
        · by_cases hDZ : D + 1 ≤ Zn
          · rw [lpz8_part_add ψ s (show Yn ≤ D + 1 by omega) hDZ]
            have h1 := iwaniec_lemma8_low1122 ψ η hη0 hη1 s hs D Yn (D + 1) hD hY2 le_rfl
            have h2 := hblk (D + 1) (by omega) (by omega) hDZ
            exact (norm_add_le _ _).trans (by linarith)
          · have h1 := iwaniec_lemma8_low1122 ψ η hη0 hη1 s hs D Yn Zn hD hY2 (by omega)
            linarith
      exact (norm_add_le _ _).trans (by linarith)
    · have hh := iwaniec_lemma8_head1122 ψ η Yr hη0 hη1 hY s hs Zn hYZ
      linarith
  calc ‖Lval‖ = ‖(Lval - iwPart1122 ψ s 1 Zn) + iwPart1122 ψ s 1 Zn‖ := by ring_nf
    _ ≤ ‖Lval - iwPart1122 ψ s 1 Zn‖ + ‖iwPart1122 ψ s 1 Zn‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- Size facts for the parameters: `2 ≤ l`, `0 < η ≤ 2/3`, and `Y^η = exp (60 l^(1/4))`. -/
private lemma lpz8_params (q : ℕ) (hq : 3 ≤ q) (γ l η : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹) :
    2 ≤ l ∧ 0 < η ∧ η ≤ 2 / 3 ∧ 1 ≤ iwY1122 l ∧ 2 ≤ ⌈iwY1122 l⌉₊ ∧
      iwY1122 l ^ η = Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  have hq' : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hl2 : 2 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hl0 : 0 < l := by linarith
  have hlog4 : Real.log 4 ≤ Real.log (2 * l) := Real.log_le_log (by norm_num) (by linarith)
  have hlog4' : (1.38 : ℝ) ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hL : (1.38 : ℝ) ≤ Real.log (2 * l) := le_trans hlog4' hlog4
  have hLpos : 0 < Real.log (2 * l) := by linarith
  have hsq : (1.4 : ℝ) ≤ Real.sqrt l := (Real.le_sqrt (by norm_num) hl0.le).mpr (by nlinarith)
  have hp34 : Real.log (2 * l) ^ (1 / 2 : ℝ) ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hp12 : (1.1 : ℝ) ≤ Real.log (2 * l) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hLpos.le).mpr (by nlinarith)
  have hA : (3 / 2 : ℝ) ≤ Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    have h1 : (1.1 : ℝ) ≤ Real.log (2 * l) ^ (3 / 4 : ℝ) := le_trans hp12 hp34
    nlinarith
  have hApos : 0 < Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ) := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη23 : η ≤ 2 / 3 := by
    rw [hη]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hA
    have h32 : ((3 : ℝ) / 2)⁻¹ = 2 / 3 := by norm_num
    linarith
  have hX : 0 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hY1 : 1 ≤ iwY1122 l := by
    unfold iwY1122; exact Real.one_le_exp (by positivity)
  have hY2r : (2 : ℝ) ≤ iwY1122 l := by
    have hX1 : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by nlinarith) (by norm_num)
    unfold iwY1122
    have := Real.add_one_le_exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))
    linarith
  have hY2 : 2 ≤ ⌈iwY1122 l⌉₊ := by
    have := Nat.le_ceil (iwY1122 l)
    have h : (2 : ℝ) ≤ (⌈iwY1122 l⌉₊ : ℝ) := le_trans hY2r this
    exact_mod_cast h
  refine ⟨hl2, hη0, hη23, hY1, hY2, ?_⟩
  unfold iwY1122
  rw [← Real.exp_mul]
  congr 1
  have h1 : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) =
      l ^ (1 / 4 : ℝ) * l ^ (1 / 2 : ℝ) * Real.log (2 * l) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow hl0.le hLpos.le, ← Real.rpow_add hl0]; norm_num
  have hl12 : 0 < l ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl0 _
  have hL34 : 0 < Real.log (2 * l) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  rw [h1, hη, Real.sqrt_eq_rpow]
  field_simp

/-- `((d^100 : ℕ) : ℝ)^η = d^(100η)`. -/
private lemma lpz8_d100 (d : ℕ) (η : ℝ) :
    (((d ^ 100 : ℕ) : ℝ)) ^ η = ((d : ℕ) : ℝ) ^ (100 * η) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num


private lemma lpz8_prod_ge_one (q : ℕ) : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) ^ 100 := by
  have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.one_le_pow _ _ hpos

private lemma lpz8_prod_ge_one' (q : ℕ) : 1 ≤ (∏ p ∈ q.primeFactors, p : ℕ) :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- The leaf `iwaniec_lemma8_circle16_1122` of `SPLIT_iwaniec_lemma9_circles1122`, exact
statement, from the tail and block LEAFs and the two proved trivial pieces. -/
theorem iwaniec_lemma8_circle16_wired1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    η * ‖Lfun481 χ.primitiveCharacter s‖ ≤
      ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ)) := by
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, hη0, hη23, hY1, hY2, hYη⟩ := lpz8_params q hq γ l η hl hη
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hA := lpz8_assemble χ.primitiveCharacter η (iwY1122 l) 1 1 hη0 (by linarith) hY1 hY2 s hre
    ((∏ p ∈ q.primeFactors, p : ℕ) ^ 100) (⌊iwZ1122 l⌋₊ + 1) (lpz8_prod_ge_one q) zero_le_one
    (Lfun481 χ.primitiveCharacter s)
    (iwaniec_lemma8_tail16_1122 q hq χ hχ γ l η θ hl hη hθ s hs)
    (fun a haY had haZ => iwaniec_lemma8_blocks16_1122_split q hq χ hχ γ l η θ hl hη hθ s hs a haY had haZ)
  rw [lpz8_d100, hYη] at hA
  set Dη := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η)
  set E := Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hηL := mul_le_mul_of_nonneg_left hA hη0.le
  have hexp : η * (1 + (η⁻¹ * (E - 1) + 1) + ((Dη - 1) * η⁻¹ + 1)) = 3 * η + E + Dη - 2 := by
    field_simp; ring
  rw [hexp] at hηL
  linarith

/-- The leaf `iwaniec_lemma8_circle17_1122` of `SPLIT_iwaniec_lemma9_circles1122`, exact
statement, from the tail and block LEAFs and the two proved trivial pieces. -/
theorem iwaniec_lemma8_circle17_wired1129 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    η * ‖Lfun481 ψ.primitiveCharacter s‖ ≤
      2 * (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) +
        Real.exp (60 * l ^ (1 / 4 : ℝ))) := by
  obtain ⟨hθpos, _, _, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  obtain ⟨_, hη0, hη23, hY1, hY2, hYη⟩ := lpz8_params q hq γ l η hl hη
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s).re =
        1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hA := lpz8_assemble ψ.primitiveCharacter η (iwY1122 l) 2 2 hη0 (by linarith) hY1 hY2 s hre
    ((∏ p ∈ q.primeFactors, p : ℕ) ^ 100) (⌊iwZ1122 l⌋₊ + 1) (lpz8_prod_ge_one q) zero_le_two
    (Lfun481 ψ.primitiveCharacter s)
    (iwaniec_lemma8_tail17_1122 q hq ψ hψ γ l η θ hl hη hθ s hs)
    (fun a haY had haZ => iwaniec_lemma8_blocks17_1122_split q hq ψ hψ γ l η θ hl hη hθ s hs a haY had haZ)
  rw [lpz8_d100, hYη] at hA
  set Dη := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η)
  set E := Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hηL := mul_le_mul_of_nonneg_left hA hη0.le
  have hexp : η * (2 + (η⁻¹ * (E - 1) + 1) + ((Dη - 1) * η⁻¹ + 2)) = 5 * η + E + Dη - 2 := by
    field_simp; ring
  rw [hexp] at hηL
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Dη := Real.one_le_rpow (by exact_mod_cast lpz8_prod_ge_one' q) (by positivity)
  linarith


/-- The leaf `iwaniec_lemma9_circle16_1122` of `SPLIT_iwaniec_display16_17_1122`, exact
statement, from Lemma 8 in the circle, the Euler factors and the numerical inequality. -/
theorem iwaniec_lemma9_circle16_wired3_1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η) :
    ‖Lfun481 χ s‖ ≤ M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 χ hχ η s hre
  have h8 := iwaniec_lemma8_circle16_wired1129 q hq χ hχ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 χ.primitiveCharacter s‖ ≤ η⁻¹ * A := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 χ s‖ ≤ ‖Lfun481 χ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * A * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = η⁻¹ * P * A := by ring
    _ ≤ M := hN

/-- The leaf `iwaniec_lemma9_circle17_1122` of `SPLIT_iwaniec_display16_17_1122`, exact
statement, from Lemma 8 in the circle, the Euler factors and the numerical inequality. -/
theorem iwaniec_lemma9_circle17_wired3_1129 (q : ℕ) (hq : 3 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) (η / 2)) :
    ‖Lfun481 ψ s‖ ≤ 2 * M := by
  obtain ⟨hθpos, _, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hre : 1 - η < s.re := by
    have h1 := Complex.re_le_norm ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s)
    have h0 : ((((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I) - s).re = 1 + 5 * θ - s.re := by
      simp
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hs
    linarith
  have hE := iwaniec_euler_factors1122 hq0 ψ hψ η s hre
  have h8 := iwaniec_lemma8_circle17_wired1129 q hq ψ hψ γ l η θ hl hη hθ s hs
  have hN := iwaniec_lemma9_numeric1122 q hq γ l η M hl hη hM
  set P := ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (η - 1)) with hP
  set A := ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ (100 * η) + Real.exp (60 * l ^ (1 / 4 : ℝ))
  have hPnn : 0 ≤ P := Finset.prod_nonneg (fun p _ => by positivity)
  have hLs : ‖Lfun481 ψ.primitiveCharacter s‖ ≤ η⁻¹ * (2 * A) := by
    rw [le_inv_mul_iff₀ hηpos]; exact h8
  calc ‖Lfun481 ψ s‖ ≤ ‖Lfun481 ψ.primitiveCharacter s‖ * P := hE
    _ ≤ η⁻¹ * (2 * A) * P := mul_le_mul_of_nonneg_right hLs hPnn
    _ = 2 * (η⁻¹ * P * A) := by ring
    _ ≤ 2 * M := by linarith



theorem iwaniec_display16_wired3_1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (s : ℂ) (l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|s.im| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (hzero : Lfun481 χ s = 0) (hreg : 1 - θ < s.re) (hlt : s.re < 1) :
    -(4 / η) * Real.log (M / (5 * θ)) + 1 / (1 + 5 * θ - s.re) ≤
      (logDeriv (Lfun481 χ) (((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, h12⟩ := iwaniec_params1122 q hq s.im l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hχ := iwaniec_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 χ hχ
  set s₀ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I with hs₀
  have hc := iwaniec_centre_lower1122 q (by omega) χ (1 + 5 * θ) s.im (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 χ s₀‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 χ s₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₀ η, ‖Lfun481 χ z‖ ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle16_wired3_1129 q hq χ hχ s.im l η M θ hl hη hM hθ z hz
    have h2 : M ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' hMnn
    linarith
  have hdiffS : s₀ - s = (((1 + 5 * θ - s.re : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp [hs₀]
  have hsball : s ∈ Metric.ball s₀ (η / 2) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hdiffS, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₀ (η / 2), Lfun481 χ z = 0 → z.re ≤ s₀.re := by
    intro z _ hz
    have := hre z hz
    have : s₀.re = 1 + 5 * θ := by simp [hs₀]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 χ) s₀ η (M / (5 * θ)) hηpos
    hdiff.differentiableOn hF0 hB hzeros {s} (by
      intro ρ hρ
      rw [Finset.mem_singleton] at hρ
      subst hρ
      exact ⟨hsball, hzero⟩)
  rw [Finset.sum_singleton, hdiffS] at key
  have hre1 : (1 / (((1 + 5 * θ - s.re : ℝ)) : ℂ)).re = 1 / (1 + 5 * θ - s.re) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at key
  exact key

/-- Display (17) of page 103, the exact statement of `iwaniec_display17_1122`, from Lemma 9 in
the circle about `s₁` for `χ²`, the bound at the centre, and Lemma 10 with no zero. -/
theorem iwaniec_display17_wired3_1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    -(8 / η) * Real.log (2 * M / (5 * θ)) ≤
      (logDeriv (Lfun481 (χ ^ 2)) (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hψ := iwaniec_sq_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 (χ ^ 2) hψ
  set s₁ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I with hs₁
  have hc := iwaniec_centre_lower1122 q (by omega) (χ ^ 2) (1 + 5 * θ) (2 * γ) (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 (χ ^ 2) s₁‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 (χ ^ 2) s₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₁ (η / 2),
      ‖Lfun481 (χ ^ 2) z‖ ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle17_wired3_1129 q hq (χ ^ 2) hψ γ l η M θ hl hη hM hθ z hz
    have h2 : 2 * M ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' (by linarith)
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₁ (η / 2 / 2), Lfun481 (χ ^ 2) z = 0 → z.re ≤ s₁.re := by
    intro z _ hz
    have := hre z hz
    have : s₁.re = 1 + 5 * θ := by simp [hs₁]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 (χ ^ 2)) s₁ (η / 2) (2 * M / (5 * θ))
    (by linarith) hdiff.differentiableOn hF0 hB hzeros ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at key
  have h48 : 4 / (η / 2) = 8 / η := by field_simp; ring
  rw [h48] at key
  exact key



/-- The printed Theorem 2 of page 97 for characters with a nonreal value, assembled from the
four steps of Lemma 11 step (i): displays (16), (17), (14) with (15), and the closing
numerical inequality. -/
theorem iwaniec_printed_nonreal_wired3_1129 (r : ℕ) (hr : 3 ≤ r) (χ : DirichletCharacter ℂ r)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (s : ℂ)
    (hs : 1 - 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) *
          Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^ (3 / 4 : ℝ))) < s.re) :
    Lfun481 χ s ≠ 0 := by
  have hr0 : r ≠ 0 := by omega
  rcases le_or_gt 1 s.re with hge | hlt
  · haveI : NeZero r := ⟨hr0⟩
    have hne : χ ≠ 1 := by
      rintro rfl
      obtain ⟨a, ha⟩ := hnonreal
      apply ha
      by_cases hu : IsUnit a
      · simp [MulChar.one_apply hu]
      · simp [MulChar.map_nonunit _ hu]
    have hL : Lfun481 χ s = DirichletCharacter.LFunction χ s := by
      simp only [Lfun481, dif_neg hr0]
    rw [hL]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) hge
  · intro hzero
    have hθpos := iwaniec_printed_theta_pos1122 r hr s.im
    obtain ⟨l, hl⟩ : ∃ l, l = Real.log ((r : ℝ) * (|s.im| + 3)) := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) ^ η *
        Real.exp (l ^ (1 / 4 : ℝ))) ^ 100 := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) := ⟨_, rfl⟩
    have hθ' : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) *
          Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^ (3 / 4 : ℝ))) := by
      rw [hθ, hl]
    rw [← hθ'] at hs hθpos
    have hA := iwaniec_display16_wired3_1129 r hr χ hnonreal s l η M θ hl hη hM hθ hzero hs hlt
    have hB := iwaniec_display17_wired3_1129 r hr χ hnonreal s.im l η M θ hl hη hM hθ
    have hC := iwaniec_display14_15_1122 r hr χ s.im l (1 + 5 * θ) hl (by linarith)
    have hD := iwaniec_closing_numeric1122 r hr s.im l η M θ hl hη hM hθ
    have hC' : 4 * (logDeriv (Lfun481 χ) (((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I)).re +
        (logDeriv (Lfun481 (χ ^ 2))
          (((1 + 5 * θ : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I)).re ≤
        3 / (5 * θ) + 6 * Real.log (5 * l) := by
      have h5 : (1 + 5 * θ) - 1 = 5 * θ := by ring
      rw [h5] at hC
      exact hC
    set x := 1 + 5 * θ - s.re with hx
    have hxpos : 0 < x := by rw [hx]; linarith
    have hkey : 4 / x ≤ 3 / (5 * θ) + 1 / (15 * θ) := by
      have h4 : 4 * (1 / x) = 4 / x := by ring
      have hm : 4 * ((4 / η) * Real.log (M / (5 * θ))) =
          (16 / η) * Real.log (M / (5 * θ)) := by ring
      linarith [hA, hB, hC', hD, hm, h4]
    have hsum : 3 / (5 * θ) + 1 / (15 * θ) = 2 / (3 * θ) := by
      field_simp
      ring
    rw [hsum, div_le_div_iff₀ hxpos (by positivity)] at hkey
    have : 6 * θ ≤ x := by linarith
    rw [hx] at this
    linarith

/-- `IwaniecStatement481` from the split chain through the Lemma 8 block split. -/
theorem iwaniecStatement481_wired3_1129 : IwaniecStatement481 :=
  iwaniecStatement481_of_printed1122 (fun r hr χ hnonreal s hs =>
    iwaniec_printed_nonreal_wired3_1129 r hr χ hnonreal s hs)

/-- The repaired main statement of P0045 on J of X, `RepairedMainJ131`, CONDITIONAL ON the printed
Pintz ELAZ Theorem 10 and the Jutila density bound, both CITED. -/
theorem repaired_mainJ131_wired4_1129 (hE : ElazTheorem10Statement1762)
    (hjut : JutilaStatement481) : RepairedMainJ131 :=
  repaired_mainJ131_of_elaz1762 hE hjut real_zero_bound481 iwaniecStatement481_wired3_1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_lemma8_circle16_wired1129
#print axioms LeanLab.LPZ2007.iwaniec_lemma8_circle17_wired1129
#print axioms LeanLab.LPZ2007.iwaniecStatement481_wired3_1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired4_1129

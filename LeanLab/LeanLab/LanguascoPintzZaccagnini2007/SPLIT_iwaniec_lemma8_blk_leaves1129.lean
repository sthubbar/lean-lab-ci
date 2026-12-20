/-
Repair of branch free-nv-14/task8723 for LanguascoPintzZaccagnini2007.

The branch added two private helper lemmas to the existing file
SPLIT_iwaniec_lemma8_blocks1129.lean, both with `sorry`. This new file
holds them with their statements unchanged, so that the existing file
keeps main's version and gains no sorry. Neither lemma is used by the
existing proofs of SPLIT_iwaniec_lemma8_blocks1129.lean; the two existing
block leaves iwaniec_lemma8_block16_1129 and iwaniec_lemma8_block17_1129
keep their main statements and stay OPEN.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_lemma8_blocks1129

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the per block partial summation bound
`|∑_N^{N'} χ(n) n^(-s)| ≤ q N^(-Re s) (1 + |s|/Re s)` for the primitive character inducing `χ`
in the circle of display (16). Class: HARD. Rests on the trivial character sum bound `q` and
Abel summation. -/
theorem blk_partial_summation {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
    (N M : ℕ) (hNM : N < M) :
    ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤
      (q : ℝ) * (N : ℝ) ^ (-(s.re)) * (1 + ‖s‖ / s.re) := by
  sorry

private lemma blkN_l_ge_two (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) : 2 ≤ l := by
  have hq' : (9 : ℝ) ≤ (q : ℝ) * (|γ| + 3) := by
    have := abs_nonneg γ
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [hl, Real.le_log_iff_exp_le (by linarith)]
  linarith

private lemma blkN_l_large (q : ℕ) (hq : 3 ≤ q) (γ l : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3))) (hYZ : iwY1122 l ≤ iwZ1122 l) : 30 ≤ l := by
  have hl2 := blkN_l_ge_two q hq γ l hl
  have hL : 1 ≤ Real.log (2 * l) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h1 : 1 ≤ l * Real.log (2 * l) := by nlinarith
  have hX : 1 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  unfold iwY1122 iwZ1122 at hYZ
  rw [Real.exp_le_exp] at hYZ
  linarith

/-- LEAF: Iwaniec 1974 page 102, proof of Lemma 8, the parameter bound `l ≥ 30` on the block
range `⌈Y⌉₊ ≤ N < M ≤ ⌊Z⌋₊ + 1`, since then `Y ≤ Z` and `60 (l log 2l)^(3/4) ≤ 2l`.
Class: EASY. -/
theorem blk_N_ge_Y {q : ℕ} (hq : 3 ≤ q) (γ l η θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (N M : ℕ) (hNY : ⌈iwY1122 l⌉₊ ≤ N) (hNM : N < M) (hMZ : M ≤ ⌊iwZ1122 l⌋₊ + 1) :
    30 ≤ l := by
  have hNZ : N ≤ ⌊iwZ1122 l⌋₊ := by omega
  have hYZ : iwY1122 l ≤ iwZ1122 l := by
    have h1 := Nat.le_ceil (iwY1122 l)
    have h2 : (⌈iwY1122 l⌉₊ : ℝ) ≤ (⌊iwZ1122 l⌋₊ : ℝ) := by exact_mod_cast hNY.trans hNZ
    have h3 : (⌊iwZ1122 l⌋₊ : ℝ) ≤ iwZ1122 l :=
      Nat.floor_le (by unfold iwZ1122; exact (Real.exp_pos _).le)
    linarith
  exact blkN_l_large q hq γ l hl hYZ

theorem blk_partial_summation_false :
    ∃ (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (γ l η θ : ℝ)
      (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
      (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
      (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
        (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
      (s : ℂ) (hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + (γ : ℂ) * Complex.I) η)
      (N M : ℕ) (hNM : N < M),
      ¬ ‖iwPart1122 χ.primitiveCharacter s N M‖ ≤
        (q : ℝ) * (N : ℝ) ^ (-(s.re)) * (1 + ‖s‖ / s.re) := by
  let c4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let l : ℝ := Real.log 12
  let η : ℝ := (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
  let θ : ℝ := 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (4 : ℕ).primeFactors, p : ℕ) : ℝ) +
    (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))
  let s : ℂ := (((1 + 5 * θ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
  have hc4 : c4 ≠ 1 := by
    intro h
    have u3 : IsUnit ((3 : ℕ) : ZMod 4) := by decide
    have e3 : c4 (3 : ℕ) = -1 := by
      show (ZMod.χ₄ ((3 : ℕ) : ZMod 4) : ℂ) = -1
      rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num
    rw [h, MulChar.one_apply u3] at e3
    norm_num at e3
  have hl : l = Real.log (((4 : ℕ) : ℝ) * (|(0 : ℝ)| + 3)) := by
    simp [l]; norm_num
  have hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ := rfl
  have hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (4 : ℕ).primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) := rfl
  have hl0 : 0 < l := by
    rw [show l = Real.log 12 by rfl]
    exact Real.log_pos (by norm_num)
  have hl2 : 2 ≤ l := by
    have hexp : Real.exp 2 < 12 := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h1]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    rw [show l = Real.log 12 by rfl, Real.le_log_iff_exp_le (by norm_num)]
    linarith
  have hlog2l : 0 < Real.log (2 * l) := Real.log_pos (by linarith)
  have hp4 : (∏ p ∈ (4 : ℕ).primeFactors, p : ℕ) = 2 := by
    norm_num [Nat.primeFactors, Nat.primeFactorsList]
  have hlogprod : 0 < Real.log ((∏ p ∈ (4 : ℕ).primeFactors, p : ℕ) : ℝ) := by
    rw [hp4]; exact Real.log_pos (by norm_num)
  have hpowpos : 0 < (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hθpos : 0 < θ := by
    show 0 < 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ (4 : ℕ).primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))
    exact one_div_pos.mpr (by positivity)
  have hηpos : 0 < η := by
    show 0 < (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹
    exact inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hl0) (Real.rpow_pos_of_pos hlog2l _))
  have hsre : s.re = 1 + 5 * θ := by simp [s]
  have hsre0 : s.re ≠ 0 := by rw [hsre]; linarith
  have hsne : s ≠ 0 := by
    intro h
    apply hsre0
    rw [h]
    simp
  have hs : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) η := by
    have h := Metric.mem_ball_self (x := (((1 + 5 * θ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (ε := η) hηpos
    simpa [s] using h
  refine ⟨4, by norm_num, c4, hc4, 0, l, η, θ, hl, hη, hθ, s, hs, 0, 2, by norm_num, ?_⟩
  have hsum : iwPart1122 c4.primitiveCharacter s 0 2 = 1 := by
    unfold iwPart1122
    rw [show Finset.Ico 0 2 = ({0, 1} : Finset ℕ) by decide]
    simp [Complex.zero_cpow, neg_ne_zero.mpr hsne]
  rw [hsum, norm_one]
  have hzero : ((0 : ℕ) : ℝ) ^ (-(s.re)) = 0 := by
    simpa using Real.zero_rpow (x := -(s.re)) (neg_ne_zero.mpr hsre0)
  rw [hzero]
  norm_num

end

end LeanLab.LPZ2007

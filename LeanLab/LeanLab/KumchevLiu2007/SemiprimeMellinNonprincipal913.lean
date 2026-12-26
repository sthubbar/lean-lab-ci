import LeanLab.KumchevLiu2007.SemiprimeMellinPrefix913
import LeanLab.KumchevLiu2007.SemiprimeMellinLow913
import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.SemiprimeMellinSW913
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The nonprincipal low band for the semiprime contribution of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Filter Task556a BlockSplit628 Finset
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15. Ordinary Siegel Walfisz on the interval of larger
prime factors gives arbitrary logarithmic saving for the distinct
semiprime prefixes against a nonprincipal character. -/
theorem distinctSemiprimePrefix_nonprincipal (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ k : ℕ,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
            (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m‖ ≤
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) := by
  let θ := (7 / 24 + ε / 4 : ℝ)
  let K := A + 2 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, X₀, hC, href⟩ :=
    nonprincipal_prime_window_log_saving
      (a := 1 / 4) (A := 2 * B) (by norm_num) (by positivity) (2 * K)
  have hzGrowth := (isLittleO_log_rpow_rpow_atTop (2 * B)
    (show 0 < θ / 4 by positivity)).bound one_pos
  filter_upwards [hzGrowth, eventually_gt_atTop (Real.exp 1),
    (Real.tendsto_log_atTop.eventually_ge_atTop (max (θ⁻¹ ^ 2) (2 * C))),
    (tendsto_rpow_atTop hθ).eventually_ge_atTop X₀] with X hgrowth hX hlarge hX₀
  intro q hq hqP χ hχ k
  let Y := windowY X ε
  let M := Real.sqrt Y
  let L := Real.log X
  let P := L ^ B
  let z := Task506b.z0 X B ε
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hM : 0 < M := Real.sqrt_pos.mpr hY
  have hMPow : M = X ^ θ := by
    dsimp [M, Y, windowY, θ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hM1 : 1 ≤ M := by rw [hMPow]; exact Real.one_le_rpow hX1 hθ.le
  have hlogM : Real.log M = θ * L := by rw [hMPow, Real.log_rpow hX0, mul_comm]
  have hlogL : L ^ (1 / 2 : ℝ) ≤ Real.log M := by
    have h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlarge) (sq_nonneg θ)
    rw [show θ ^ 2 * θ⁻¹ ^ 2 = 1 by field_simp] at h
    change (1 : ℝ) ≤ θ ^ 2 * L at h
    rw [← Real.sqrt_eq_rpow, hlogM, Real.sqrt_le_left (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h hL.le]
  have hqM : (q : ℝ) ≤ Real.log M ^ (2 * B : ℝ) := calc
    _ ≤ P := hqP
    _ = (L ^ (1 / 2 : ℝ)) ^ (2 * B : ℝ) := by
      rw [← Real.rpow_mul hL.le]; simp [P]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hlogL (by positivity)
  have hdecay : Real.log M ^ (-(2 * K)) ≤ L ^ (-K) := calc
    _ ≤ (L ^ (1 / 2 : ℝ)) ^ (-(2 * K)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlogL (by linarith)
    _ = _ := by rw [← Real.rpow_mul hL.le]; congr 1; ring
  have hlogM0 : 0 < Real.log M := (Real.rpow_pos_of_pos hL _).trans_le hlogL
  have hE : Real.exp (-3 * Real.log M ^ (1 / 3 : ℝ)) ≤ 1 := by
    have h : -3 * Real.log M ^ (1 / 3 : ℝ) ≤ 0 := by
      linarith [Real.rpow_nonneg hlogM0.le (1 / 3 : ℝ)]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_zero)
  have hroot : Real.sqrt M = Y ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt Y) = _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    norm_num
  have hz : z = Real.sqrt M / P ^ 2 := by
    unfold z Task506b.z0
    rw [show Task506b.Y X ε = Y from rfl, ← hroot, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hz0 : 0 < z := hz ▸ (div_pos (Real.sqrt_pos.mpr hM) (sq_pos_of_pos hP))
  have hlen : M / z = Real.sqrt M * P ^ 2 := by
    rw [hz]
    have hs := Real.sq_sqrt hM.le
    field_simp
    nlinarith
  have hzLower : M ^ (1 / 4 : ℝ) ≤ z := by
    have hg : P ^ (2 : ℕ) ≤ M ^ (1 / 4 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hgrowth
      rw [hMPow, ← Real.rpow_mul hX0.le]
      rw [← Real.rpow_mul_natCast hL.le, show B * (2 : ℕ) = 2 * B by push_cast; ring]
      simpa [L, div_eq_mul_inv] using hgrowth
    rw [hz, le_div_iff₀ (sq_pos_of_pos hP)]
    calc
      _ ≤ M ^ (1 / 4 : ℝ) * M ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = Real.sqrt M := by rw [← Real.rpow_add hM, Real.sqrt_eq_rpow]; norm_num
  by_cases hk : k = 0
  · simp [hk]
    positivity
  rw [distinctSemiprimePrefix_eq_primeWindows X B ε χ (Nat.pos_of_ne_zero hk) hY]
  let U := min (⌈M⌉₊ - 1) (k - 1)
  let lo (p : ℕ) := max p ((⌈M / 2⌉₊ - 1) / p)
  let hi (p : ℕ) := U / p
  let S := Task506b.primeWindow X B ε
  change ‖∑ p ∈ S, χ p * (∑ r ∈ (Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤ M * L ^ (-A)
  have hU : (U : ℝ) ≤ M := by
    have huc : U < ⌈M⌉₊ := by
      have := Nat.ceil_pos.mpr hM
      exact (min_le_left _ _).trans_lt (by omega)
    exact (Nat.lt_ceil.mp huc).le
  have hpz (p : ℕ) (hp : p ∈ S) : z ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
  have hhi (p : ℕ) : (hi p : ℝ) * (p : ℝ) ≤ M :=
    (show (hi p : ℝ) * (p : ℝ) ≤ U by exact_mod_cast Nat.div_mul_le_self U p).trans hU
  have hmass : ∑ p ∈ S, (hi p : ℝ) ≤ 2 * M * P ^ 2 := by
    have hpoint (p : ℕ) (hp : p ∈ S) : (hi p : ℝ) ≤ M / z := by
      exact (le_div_iff₀ hz0).mpr
        ((mul_le_mul_of_nonneg_left (hpz p hp) (Nat.cast_nonneg _)).trans (hhi p))
    have hcardNat : S.card ≤ ⌊Real.sqrt M⌋₊ + 1 := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧
          (p : ℝ) < Task506b.Y X ε ^ (1 / 4 : ℝ))
        (range (⌊Task506b.Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)))
      simpa only [S, Task506b.primeWindow, Finset.card_range,
        show Task506b.Y X ε = Y from rfl, ← hroot] using this
    have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt M := by
      have hMsq : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
      have hcard' : (S.card : ℝ) ≤ (⌊Real.sqrt M⌋₊ : ℝ) + 1 := by exact_mod_cast hcardNat
      linarith [Nat.floor_le (Real.sqrt_nonneg M)]
    calc
      _ ≤ ∑ _ ∈ S, M / z := Finset.sum_le_sum hpoint
      _ = (S.card : ℝ) * (M / z) := by simp
      _ ≤ (2 * Real.sqrt M) * (M / z) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [hlen, ← mul_assoc, mul_assoc (2 : ℝ), ← pow_two, Real.sq_sqrt hM.le]
  have hupper (p : ℕ) (hp : p ∈ S) : (hi p : ℝ) ≤ M := calc
    _ ≤ (U : ℝ) := by exact_mod_cast Nat.div_le_self U p
    _ ≤ M := hU
  have hterm (p : ℕ) (hp : p ∈ S) :
      ‖χ p * (∑ r ∈ (Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤
        (C * L ^ (-K)) * (hi p : ℝ) := by
    by_cases h : lo p ≤ hi p
    · have hlow : M ^ (1 / 4 : ℝ) ≤ (lo p : ℝ) :=
        hzLower.trans ((hpz p hp).trans (by exact_mod_cast le_max_left p ((⌈M / 2⌉₊ - 1) / p)))
      have hsum := href M (hMPow ▸ hX₀) q hq hqM χ hχ (lo p) (hi p) hlow h (hupper p hp)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans ?_
      calc
        _ ≤ C * hi p * Real.exp (-3 * Real.log M ^ (1 / 3 : ℝ)) * Real.log M ^ (-(2 * K)) := hsum
        _ ≤ C * hi p * 1 * L ^ (-K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hdecay
            (by positivity) (by positivity)
        _ = _ := by ring
    · rw [Finset.Ioc_eq_empty (by omega : ¬ lo p < hi p), Finset.filter_empty,
        Finset.sum_empty, mul_zero, norm_zero]
      positivity
  calc
    _ ≤ ∑ p ∈ S, (C * L ^ (-K)) * (hi p : ℝ) := norm_sum_le_of_le _ hterm
    _ = (C * L ^ (-K)) * ∑ p ∈ S, (hi p : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (C * L ^ (-K)) * (2 * M * P ^ 2) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = M * L ^ (-A) * (2 * C * L ^ (-2 : ℝ)) := by
      rw [show P ^ (2 : ℕ) = L ^ (2 * B : ℝ) by
        dsimp [P]; rw [← Real.rpow_mul_natCast hL.le]; congr 1; push_cast; ring]
      calc
        _ = (M * (2 * C)) * (L ^ (-K) * L ^ (2 * B : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hL, show -K + 2 * B = -A + -2 by dsimp [K]; ring,
            Real.rpow_add hL]
          ring
    _ ≤ _ := by
      have hC_le : 2 * C ≤ L ^ 2 :=
        ((le_max_right _ _).trans hlarge).trans (by nlinarith [sq_nonneg (L - 1)])
      apply mul_le_of_le_one_right (by positivity)
      rw [Real.rpow_neg hL.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hL)]
      exact hC_le

open MeasureTheory Set
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893

/-- P0088 page 5 hypothesis A2.2 and page 15. The nonprincipal part of
Recut893's low band follows from the distinct semiprime prefix estimate. -/
theorem distinctSemiprimeLow_nonprincipal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            centeredSpectrum X B ε χ t) ≤ windowY X ε * P ^ (-4 : ℤ) := by
  let θ := (7 / 24 + ε / 4 : ℝ)
  let A := 98 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [distinctSemiprimePrefix_nonprincipal A B ε hA hB hε, eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (1 + 2 * Real.pi * θ))]
    with X hprefix hX hlarge
  intro P q hq hqP χ hχ
  have hS : squareWindow (windowY X ε) ⊆ Finset.range
      (⌊Real.sqrt (windowY X ε)⌋₊ + 1) := Finset.filter_subset _ _
  have hraw := logSpectrum_low_of_logSaving_prefix hX hB hε hlarge
    (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
    hS (hprefix q hq hqP χ hχ)
  simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, hχ, ite_false, sub_zero,
    P, windowY] using hraw

end LeanLab.KumchevLiu2007.Task913

/- Helper module for KumchevLiu2007/Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
(leaf_centered_low). Proves the low band bound via the prefix-sum estimates of the
distinct semiprime contribution, P0088 page 5 hypothesis A2.2 and page 15.
The prefix estimates are `distinctSemiprimePrefix_principal`
(`SemiprimeMellinPrincipal913`, itself from the logarithmic-saving prime density and
the integral model) and the conductor-one prime number theorem through
`logSpectrum_low_of_logSaving_prefix` (`SemiprimeMellinLow913`); the nonprincipal
branch mirrors `SemiprimeMellinNonprincipal913`, restated here to avoid importing
the target file. No axioms and no sorry. New declarations carry the `_r7v3` tag. -/
import LeanLab.KumchevLiu2007.SemiprimeMellinLow913
import LeanLab.KumchevLiu2007.SemiprimeMellinPrefix913
import LeanLab.KumchevLiu2007.SemiprimeMellinSW913
import LeanLab.KumchevLiu2007.SemiprimeMellinGrid913
import LeanLab.KumchevLiu2007.SemiprimeMellinPNT913
import LeanLab.BHP1997.PrimeWeighted517
import LeanLab.KumchevLiu2007.SPLIT_semiprime_density_proofs
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.Linnik.HilbertCosecant

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- P0088 page 15. Ordinary Siegel Walfisz on the interval of larger
prime factors gives arbitrary logarithmic saving for the distinct
semiprime prefixes against a nonprincipal character. -/
theorem distinctSemiprimePrefix_nonprincipal_r7v3 (A B ε : ℝ)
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
    LeanLab.KumchevLiu2007.Task913.nonprincipal_prime_window_log_saving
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
  have hlogM : Real.log M = θ * L := by rw [hMPow, Real.log_rpow hX0]
  have hlogL : L ^ (1 / 2 : ℝ) ≤ Real.log M := by
    have h := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hlarge) (sq_nonneg θ)
    rw [show θ ^ 2 * θ⁻¹ ^ 2 = 1 by field_simp] at h
    change (1 : ℝ) ≤ θ ^ 2 * L at h
    rw [← Real.sqrt_eq_rpow, hlogM, Real.sqrt_le_left (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h hL.le]
  have hqM : (q : ℝ) ≤ Real.log M ^ (2 * B : ℝ) := calc
    _ ≤ P := hqP
    _ = (L ^ (1 / 2 : ℝ)) ^ (2 * B : ℝ) := by
      rw [← Real.rpow_mul hL.le, show (1 / 2 : ℝ) * (2 * B) = B by ring]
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
    rw [hz, div_div_eq_mul_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hM)]
    have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    nlinarith [hs]
  have hzLower : M ^ (1 / 4 : ℝ) ≤ z := by
    have hg : P ^ (2 : ℕ) ≤ M ^ (1 / 4 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hgrowth
      rw [hMPow, ← Real.rpow_mul hX0.le]
      change (L ^ B) ^ (2 : ℕ) ≤ X ^ (θ * (1 / 4 : ℝ))
      rw [← Real.rpow_mul_natCast hL.le, show B * (2 : ℕ) = 2 * B by push_cast; ring]
      simpa [L, div_eq_mul_inv] using hgrowth
    rw [hz, le_div_iff₀ (sq_pos_of_pos hP)]
    calc
      _ ≤ M ^ (1 / 4 : ℝ) * M ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = Real.sqrt M := by rw [← Real.rpow_add hM, Real.sqrt_eq_rpow]; norm_num
  by_cases hk : k = 0
  · simp [hk]
    positivity
  rw [LeanLab.KumchevLiu2007.Task913.distinctSemiprimePrefix_eq_primeWindows
    X B ε χ (Nat.pos_of_ne_zero hk) hY]
  let U := min (⌈M⌉₊ - 1) (k - 1)
  let lo (p : ℕ) := max p ((⌈M / 2⌉₊ - 1) / p)
  let hi (p : ℕ) := U / p
  let S := Task506b.primeWindow X B ε
  change ‖∑ p ∈ S, χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤ M * L ^ (-A)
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
        (Finset.range (⌊Task506b.Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)))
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
      ‖χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ ≤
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
    _ ≤ ∑ p ∈ S, ‖χ p * (∑ r ∈ (Finset.Ioc (lo p) (hi p)).filter Nat.Prime, χ r)‖ :=
        norm_sum_le S _
    _ ≤ ∑ p ∈ S, (C * L ^ (-K)) * (hi p : ℝ) := Finset.sum_le_sum hterm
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

/-- P0088 page 15, logarithmic rate upgraded from `S7DensityProof`: the weighted prime
number theorem in the form needed for arbitrary logarithmic saving. The proof is the one in
`density_pnt_weighted_proved` with the saving exponent of `pnt_weighted` taken large enough. -/
theorem density_pnt_weighted_log_saving_r7v3 (K B ε : ℝ) (hK : 0 < K)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) *
              (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))| ≤
          C * Real.log X ^ (-(K : ℝ)) := by
  obtain ⟨Cp, hCp⟩ := LeanLab.BHP1997.LowerShortC165.pnt_weighted (2 * (K + 2 * B + 1))
    (by positivity)
  set K₀ : ℝ := max Cp 5 with hKdef
  have hK5 : 5 ≤ K₀ := le_max_right _ _
  have hKC : Cp ≤ K₀ := le_max_left _ _
  set D : ℝ := max Cp 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hDC : Cp ≤ D := le_max_left _ _
  refine ⟨2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))),
    max (max 2 (Real.exp 1)) (K₀ ^ ((48 : ℝ) / 7)), by positivity, ?_⟩
  intro X hX m hm
  have hX2 : 2 ≤ X :=
    (le_max_left (2 : ℝ) (Real.exp 1)).trans
      ((le_max_left (max 2 (Real.exp 1)) (K₀ ^ ((48 : ℝ) / 7))).trans hX)
  have hX0 : 0 < X := by linarith
  have hLx : 0 < Real.log X := Real.log_pos (by linarith)
  set e : ℝ := 7 / 12 + ε / 2 with he
  have he0 : 7 / 12 ≤ e := by rw [he]; linarith
  set Y : ℝ := windowY X ε with hYdef
  have hYe : Y = X ^ e := rfl
  have hY0 : 0 < Y := by rw [hYe]; positivity
  set W : ℝ := Y ^ (1 / 4 : ℝ) with hWdef
  have hW0 : 0 < W := by positivity
  -- W ≥ X ^ (7/48) ≥ K₀
  have hWX : X ^ ((7 : ℝ) / 48) ≤ W := by
    rw [hWdef, hYe, ← Real.rpow_mul hX0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith
  have hKX : K₀ ≤ X ^ ((7 : ℝ) / 48) := by
    have h1 : K₀ ^ ((48 : ℝ) / 7) ≤ X := (le_max_right _ _).trans hX
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 7 / 48)
    rwa [← Real.rpow_mul (by linarith), show (48 : ℝ) / 7 * (7 / 48) = 1 by norm_num,
      Real.rpow_one] at h2
  have hKW : K₀ ≤ W := hKX.trans hWX
  have hW5 : 5 ≤ W := hK5.trans hKW
  have hCW : Cp ≤ W := hKC.trans hKW
  -- sqrt Y = W ^ 2
  have hsq : Real.sqrt Y = W ^ 2 := by
    rw [Real.sqrt_eq_rpow, hWdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  -- log W
  have hlogW : (7 / 48 : ℝ) * Real.log X ≤ Real.log W := by
    rw [hWdef, hYe, ← Real.rpow_mul hX0.le, Real.log_rpow hX0]
    nlinarith
  -- m data
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨-, hm1, hm2⟩ := hm
  rw [hsq] at hm1 hm2
  have hm9 : (9 : ℝ) ≤ m := by nlinarith
  set U : ℕ := Nat.sqrt m with hUdef
  have hUm : (U : ℝ) * U ≤ m := by exact_mod_cast Nat.sqrt_le' m |>.trans_eq' (by ring)
  have hUW : (U : ℝ) ≤ W := by nlinarith
  -- z0
  set P : ℝ := Real.log X ^ B with hPdef
  have hP0 : 0 < P := by positivity
  set z0 : ℝ := Task506b.z0 X B ε with hz0def
  have hz0 : z0 = W * P ^ (-2 : ℤ) := rfl
  have hz0pos : 0 < z0 := by rw [hz0]; positivity
  set L : ℕ := ⌈z0⌉₊ - 1 with hLdef
  have hceil : 1 ≤ ⌈z0⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz0pos).ne'
  set F : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log ((m : ℝ) / n)) with hFdef
  -- facts on the interval
  have hmem : ∀ n ∈ Finset.Ioc L U, z0 ≤ (n : ℝ) ∧ (n : ℝ) * n ≤ m := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨Nat.ceil_le.mp (by omega), ?_⟩
    have : n * n ≤ m := Nat.le_sqrt.mp hn.2
    exact_mod_cast this
  have hRHS0 : 0 ≤ 2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(K : ℝ)) := by
    positivity
  by_cases hLU : L ≤ U
  swap
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact hRHS0
  have hFb : ∀ n ∈ Finset.Ioc L U, |F n| ≤ 1 / z0 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hmem n hn
    have hn0 : (0 : ℝ) < n := hz0pos.trans_le h1
    obtain ⟨h3, h4⟩ := LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.pntw_F_le
      hn0 h2 hm9
    rw [abs_of_nonneg h3]
    exact h4.trans (one_div_le_one_div_of_le hz0pos h1)
  have hV : ∑ i ∈ Finset.Ico (L + 1) U, |F (i + 1) - F i| ≤ 1 / z0 := by
    by_cases h1 : L + 1 ≤ U
    · rw [LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.pntw_tele F (L + 1) U h1]
      · have hU := hmem U (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
        have hUp : (0 : ℝ) < U := hz0pos.trans_le hU.1
        have hFU := (LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.pntw_F_le
          hUp hU.2 hm9).1
        have hL1 := hFb (L + 1) (Finset.mem_Ioc.mpr ⟨by omega, h1⟩)
        have := le_abs_self (F (L + 1))
        simp only [hFdef] at hFU ⊢
        simp only [hFdef] at this hL1
        linarith
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have ha := hmem i (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hb := hmem (i + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hi0 : (0 : ℝ) < i := hz0pos.trans_le ha.1
        have := LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.pntw_F_anti
          hi0 (by exact_mod_cast hb.2) hm9
        simp only [hFdef]
        push_cast
        exact this
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
  have hmain := hCp W hCW L U hLU hUW F (1 / z0) (1 / z0) (by positivity) hFb hV
  have hlw0 : 0 < (7 / 48 : ℝ) * Real.log X := by positivity
  have hpow : Real.log W ^ (-(2 * (K + 2 * B + 1))) ≤
      ((7 / 48 : ℝ) * Real.log X) ^ (-(2 * (K + 2 * B + 1))) :=
    Real.rpow_le_rpow_of_nonpos hlw0 hlogW (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 7 / 48) hLx.le] at hpow
  have h1 : Cp * (1 / z0 + 1 / z0) * W ≤ D * (1 / z0 + 1 / z0) * W :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDC (by positivity)) (by positivity)
  have hstep : Cp * (1 / z0 + 1 / z0) * W * Real.log W ^ (-(2 * (K + 2 * B + 1))) ≤
      D * (1 / z0 + 1 / z0) * W * ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) *
        Real.log X ^ (-(2 * (K + 2 * B + 1)))) := by
    calc Cp * (1 / z0 + 1 / z0) * W * Real.log W ^ (-(2 * (K + 2 * B + 1)))
        ≤ D * (1 / z0 + 1 / z0) * W * Real.log W ^ (-(2 * (K + 2 * B + 1))) :=
          mul_le_mul_of_nonneg_right h1
            (Real.rpow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ W by linarith)) _)
      _ ≤ D * (1 / z0 + 1 / z0) * W * (((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1)))) *
            Real.log X ^ (-(2 * (K + 2 * B + 1)))) := by
          apply mul_le_mul_of_nonneg_left hpow
          exact mul_nonneg (mul_nonneg (le_trans zero_le_one hD1)
            (by positivity)) hW0.le
  have hWz : (1 / z0 + 1 / z0) * W = 2 * P ^ (2 : ℕ) := by
    rw [hz0, zpow_neg, zpow_two]
    field_simp
    ring
  have hstep2 : D * (1 / z0 + 1 / z0) * W *
        ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(2 * (K + 2 * B + 1)))) =
      D * (2 * P ^ (2 : ℕ)) *
        ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(2 * (K + 2 * B + 1)))) := by
    rw [mul_assoc D, hWz]
  have hfrontier : Real.exp 1 ≤ X :=
    le_trans (le_max_right (2 : ℝ) (Real.exp 1))
      ((le_max_left (max 2 (Real.exp 1)) (K₀ ^ ((48 : ℝ) / 7))).trans hX)
  have hlogX1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hfrontier
  have hfin : D * (2 * P ^ (2 : ℕ)) * ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) *
        Real.log X ^ (-(2 * (K + 2 * B + 1)))) ≤
      2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(K : ℝ)) := by
    have h1 : P ^ 2 * Real.log X ^ (-(2 * (K + 2 * B + 1)) : ℝ) ≤
        Real.log X ^ (-(K : ℝ)) := by
      have hP2eq : P ^ 2 = Real.log X ^ (2 * B : ℝ) := by
        rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hLx.le]
        congr 1
        push_cast
        ring
      rw [hP2eq]
      have hcombine : Real.log X ^ (2 * B : ℝ) * Real.log X ^ (-(2 * (K + 2 * B + 1)) : ℝ) =
          Real.log X ^ (2 * B + -(2 * (K + 2 * B + 1)) : ℝ) := by
        rw [← Real.rpow_add hLx]
      rw [hcombine]
      apply Real.rpow_le_rpow_of_exponent_le hlogX1
      linarith [hK, hB]
    calc D * (2 * P ^ (2 : ℕ)) * ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) *
          Real.log X ^ (-(2 * (K + 2 * B + 1))))
        = (2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1)))) *
            (P ^ 2 * Real.log X ^ (-(2 * (K + 2 * B + 1)))) := by ac_rfl
      _ ≤ (2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1)))) * Real.log X ^ (-(K : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfin2 : D * (1 / z0 + 1 / z0) * W *
        ((7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(2 * (K + 2 * B + 1)))) ≤
      2 * D * (7 / 48 : ℝ) ^ (-(2 * (K + 2 * B + 1))) * Real.log X ^ (-(K : ℝ)) := by
    rw [hstep2]
    exact hfin
  exact hmain.trans (hstep.trans hfin2)


/-- The companion Riemann sum estimate with an arbitrary prescribed logarithmic rate, built from
the same monotonicity comparison as `density_riemann_sum_proved`. -/
theorem density_riemann_sum_log_saving_r7v3 (K B ε : ℝ) (hK : 0 < K)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ n ∈ Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m),
            1 / Real.log (n : ℝ) * (1 / ((n : ℝ) * Real.log ((m : ℝ) / n)))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
        C * Real.log X ^ (-(K : ℝ)) := by
  obtain ⟨X1, hX1⟩ := LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.eventually_big
    B ε hB hε
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B + K)
      (by norm_num : (0 : ℝ) < 7 / 96)).bound (c := (1 / 2 : ℝ)) (by norm_num))
  refine ⟨1, max (max X1 X2) (Real.exp 1), one_pos, ?_⟩
  intro X hX m hm
  obtain ⟨hX1', hL3, hL4⟩ := hX1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hL2 := hX2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX))
  have hX1le : 1 ≤ X := hX1'.le
  have hX10 : 0 ≤ X := zero_le_one.trans hX1le
  have hLx : 0 < Real.log X := Real.log_pos hX1'
  have hsmall : 2 * Real.log X ^ (2 * B + K : ℝ) ≤ X ^ (7 / 96 : ℝ) := by
    have h := hL2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1le) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX10 _)] at h
    linarith [Real.rpow_nonneg (Real.log_nonneg hX1le) (2 * B + K : ℝ)]

  set L := Real.log X ^ B with hLdef
  set Y := windowY X ε with hYdef
  set P := Y ^ (1 / 4 : ℝ) with hPdef
  have hY0 : 0 ≤ Y := by
    rw [hYdef]; unfold windowY; exact Real.rpow_nonneg (by linarith) _
  have hz0 : Task506b.z0 X B ε = P * (L ^ 2)⁻¹ := by
    unfold Task506b.z0 Task506b.Y
    rw [zpow_neg, zpow_ofNat]
    rfl
  have hfw : f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) =
      ∫ t in Task506b.z0 X B ε..Real.sqrt (m : ℝ),
        1 / (t * Real.log t * Real.log ((m : ℝ) / t)) := by
    unfold f2Weight; ring
  rw [hfw]
  have hL2_9 : 9 ≤ L ^ 2 := by nlinarith
  have hP : L ^ 2 * L ^ 2 ≤ P := by nlinarith
  have hLpos : 0 < L ^ 2 := by positivity
  have hPpos : 0 < P := by nlinarith
  have hsqY : Real.sqrt Y = P ^ 2 := by
    rw [Real.sqrt_eq_rpow, hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0]; norm_num
  simp only [squareWindow, Finset.mem_filter] at hm
  obtain ⟨_, hm1, _⟩ := hm
  rw [hsqY] at hm1
  have hzP : P * (L ^ 2)⁻¹ ≤ P / 9 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hL2_9) hPpos.le
  have hz3 : 3 ≤ P * (L ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ hLpos]; nlinarith
  have hsqm : P / 2 ≤ Real.sqrt (m : ℝ) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_); nlinarith
  have hcore := LeanLab.KumchevLiu2007.BlockSplit628.S7DensityProof.core_riemann
    (P * (L ^ 2)⁻¹) m hz3 (by nlinarith)
  rw [hz0]
  refine hcore.trans ?_
  have hL2eq : (Real.log X ^ B : ℝ) ^ 2 = Real.log X ^ (2 * B : ℝ) := by
    rw [← Real.rpow_natCast (Real.log X ^ B) 2, ← Real.rpow_mul (Real.log_nonneg hX1le)]
    congr 1
    push_cast
    ring
  have hPge : X ^ (7 / 96 : ℝ) ≤ P := by
    rw [hPdef, hYdef]
    unfold windowY
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X),
      show (7 / 12 + ε / 2 : ℝ) * (1 / 4 : ℝ) = 7 / 48 + ε / 8 by ring]
    apply Real.rpow_le_rpow_of_exponent_le hX1le
    linarith
  have hkey : 2 * L ^ 2 * Real.log X ^ (K : ℝ) ≤ P := by
    rw [hLdef, hL2eq]
    have hcomb : Real.log X ^ (2 * B : ℝ) * Real.log X ^ (K : ℝ) =
        Real.log X ^ (2 * B + K : ℝ) := by
      rw [← Real.rpow_add hLx]
    rw [show (2 : ℝ) * Real.log X ^ (2 * B : ℝ) * Real.log X ^ (K : ℝ) =
        2 * (Real.log X ^ (2 * B : ℝ) * Real.log X ^ (K : ℝ)) by ring, hcomb]
    calc 2 * Real.log X ^ (2 * B + K : ℝ) ≤ X ^ (7 / 96 : ℝ) := hsmall
      _ ≤ P := hPge
  rw [div_le_iff₀ (mul_pos hPpos (inv_pos.mpr hLpos)), Real.rpow_neg hLx.le]
  have hfin : (2 : ℝ) ≤ (Real.log X ^ (K : ℝ))⁻¹ * (P * (L ^ 2)⁻¹) := by
    have hpos : (0 : ℝ) < Real.log X ^ (K : ℝ) * L ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hLx K) hLpos
    have h1 : (Real.log X ^ (K : ℝ))⁻¹ * (P * (L ^ 2)⁻¹) =
        P / (Real.log X ^ (K : ℝ) * L ^ 2) := by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [h1, le_div_iff₀ hpos,
      show (2 : ℝ) * (Real.log X ^ (K : ℝ) * L ^ 2) =
        2 * L ^ 2 * Real.log X ^ (K : ℝ) by ring]
    exact hkey
  simpa using hfin

/-- The semiprime density integral with an arbitrary prescribed logarithmic rate,
assembly of the weighted prime number theorem and the Riemann sum comparison. -/
theorem semiprime_density_integral_log_saving_r7v3 (K B ε : ℝ) (hK : 0 < K)
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ Cd Xd : ℝ, 0 < Cd ∧ ∀ X : ℝ, Xd ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
        Cd * Real.log X ^ (-(K : ℝ)) := by
  obtain ⟨C1, X1, hC1, h1⟩ := density_pnt_weighted_log_saving_r7v3 K B ε hK hB hε
  obtain ⟨C2, X2, hC2, h2⟩ := density_riemann_sum_log_saving_r7v3 K B ε hK hB hε
  refine ⟨C1 + C2, max X1 X2, by positivity, ?_⟩
  intro X hX m hm
  have ha := h1 X ((le_max_left _ _).trans hX) m hm
  have hb := h2 X ((le_max_right _ _).trans hX) m hm
  rw [LeanLab.KumchevLiu2007.BlockSplit628.S7Density.density_eq_interval_sum]
  set S := Finset.Ioc (⌈Task506b.z0 X B ε⌉₊ - 1) (Nat.sqrt m)
  set F : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log ((m : ℝ) / n))
  have hsplit : (∑ n ∈ S, LeanLab.BHP1997.Decomp132.primeWeight n * F n) =
      (∑ n ∈ S, (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) * F n) +
        ∑ n ∈ S, 1 / Real.log (n : ℝ) * F n := by
    rw [Finset.sum_congr rfl (fun n _ => by ring : ∀ n ∈ S,
        LeanLab.BHP1997.Decomp132.primeWeight n * F n =
          (LeanLab.BHP1997.Decomp132.primeWeight n - 1 / Real.log (n : ℝ)) * F n +
            1 / Real.log (n : ℝ) * F n),
      Finset.sum_add_distrib]
  rw [hsplit, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  have h3 : (C1 + C2) * Real.log X ^ (-(K : ℝ)) =
      C1 * Real.log X ^ (-(K : ℝ)) + C2 * Real.log X ^ (-(K : ℝ)) := by ring
  rw [h3]
  exact add_le_add ha hb

/-- P0088 page 15. At conductor one the centered distinct semiprime
prefix has arbitrary logarithmic saving. The two prime counts are
replaced by their logarithmic densities and the diagonal is removed.
Transplanted from `SemiprimeMellinPrincipal913` with the missing imports
and density theorems supplied by `Recut893Aux3_r7v3`. -/
theorem distinctSemiprimePrefix_principal_r7v3 (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ,
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m => m < k),
        ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ))‖ ≤
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) := by
  let θ : ℝ := 7 / 48 + ε / 8
  let K := A + 2 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C, hC, hPNT⟩ :=
    LeanLab.KumchevLiu2007.Task913.primeDensity_interval_log_saving K hK
  obtain ⟨Cd, Xd, hCd, hDensity⟩ :=
    semiprime_density_integral_log_saving_r7v3 K B ε hK hB hε
  let D := C * θ ^ (-K)
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le hC) (Real.rpow_pos_of_pos hθ _)
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (A + 2 * B) hθ).bound
    (c := (1 / 12 : ℝ)) (by norm_num)
  filter_upwards [hgrowth, eventually_gt_atTop (Real.exp 1), eventually_ge_atTop Xd,
    (tendsto_rpow_atTop hθ).eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (2 * D + Cd))] with X hg hX hXd hCw hlarge
  intro k
  let L := Real.log X
  let Y := windowY X ε
  let M := Real.sqrt Y
  let W := Real.sqrt M
  let P := L ^ B
  let z := Task506b.z0 X B ε
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hM : 0 < M := Real.sqrt_pos.mpr hY
  have hW : 0 < W := Real.sqrt_pos.mpr hM
  have hWroot : W = Y ^ (1 / 4 : ℝ) := by
    dsimp [W, M]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le]
    norm_num
  have hWpow : W = X ^ θ := by
    rw [hWroot]
    dsimp [Y, windowY, θ]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hW1 : 1 ≤ W := by rw [hWpow]; exact Real.one_le_rpow hX1 hθ.le
  have hWsq : W ^ 2 = M := Real.sq_sqrt hM.le
  have hlogW : Real.log W = θ * L := by rw [hWpow, Real.log_rpow hX0]
  have hz : z = W / P ^ 2 := by
    unfold z Task506b.z0
    rw [show Task506b.Y X ε = Y from rfl, ← hWroot, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hz0 : 0 < z := hz ▸ (div_pos hW (sq_pos_of_pos hP))
  have hP2 : P ^ (2 : ℕ) = L ^ (2 * B : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hgrowth' : L ^ A * P ^ (2 : ℕ) ≤ W / 12 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hg
    rw [hP2, ← Real.rpow_add hL, hWpow]
    simpa [L, div_eq_mul_inv, mul_comm] using hg
  have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
  have hz3 : 3 ≤ z := by
    rw [hz, le_div_iff₀ (sq_pos_of_pos hP)]
    have h := mul_le_mul_of_nonneg_right hLA1 (sq_nonneg P)
    nlinarith
  have hsmall : 6 * W ≤ M * L ^ (-A) / 2 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hP1 : 1 ≤ P ^ (2 : ℕ))
      (Real.rpow_nonneg hL.le A)
    rw [mul_one] at h
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity), ← hWsq]
    nlinarith only [mul_le_mul_of_nonneg_left (h.trans hgrowth') hW.le]
  by_cases hk : k = 0
  · simp [hk]
    positivity
  let S := (squareWindow Y).filter (fun m => m < k)
  let Q := Task506b.primeWindow X B ε
  let l := ⌈M / 2⌉₊ - 1
  let u := min (⌈M⌉₊ - 1) (k - 1)
  let a := LeanLab.BHP1997.Decomp132.primeWeight
  let N (p : ℕ) := ∑ r ∈ Finset.Ioc (max p (l / p)) (u / p), a r
  let F (p j : ℕ) := 1 / ((p : ℝ) * Real.log ((j : ℝ) / p))
  let G (p : ℕ) := ∑ j ∈ Finset.Ioc (max l (p * p - 1)) u, F p j
  let d (m : ℕ) := ∑ p ∈ (Finset.range (m + 1)).filter
    (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), F p m
  let b (m : ℕ) := f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ)
  have hcount := LeanLab.KumchevLiu2007.Task913.distinctSemiprimePrefix_eq_primeWindows X B ε (1 : DirichletCharacter ℂ 1)
    (Nat.pos_of_ne_zero hk) hY
  have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
  simp_rw [hone, mul_one, one_mul] at hcount
  have hpr (p : ℕ) : (∑ r ∈ (Finset.Ioc (max p (l / p)) (u / p)).filter Nat.Prime, (1 : ℂ)) =
      (N p : ℂ) := by
    rw [Finset.sum_filter, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hp : r.Prime <;> simp [a, LeanLab.BHP1997.Decomp132.primeWeight, hp]
  change (∑ m ∈ S, if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) =
    (∑ p ∈ Q, ∑ r ∈ (Finset.Ioc (max p (l / p)) (u / p)).filter Nat.Prime, (1 : ℂ)) at hcount
  simp_rw [hpr] at hcount
  have hgrid : ∑ m ∈ S, d m = ∑ p ∈ Q, G p :=
    LeanLab.KumchevLiu2007.Task913.discreteSemiprimeDensityPrefix_eq_grid X B ε (Nat.pos_of_ne_zero hk) hY
  have hu : (u : ℝ) ≤ M := by
    have huc : u < ⌈M⌉₊ := by
      have := Nat.ceil_pos.mpr hM
      exact (min_le_left _ _).trans_lt (by omega)
    exact (Nat.lt_ceil.mp huc).le
  have hQ (p : ℕ) (hp : p ∈ Q) : z ≤ (p : ℝ) ∧ (p : ℝ) ≤ W := by
    have q := (Finset.mem_filter.mp hp).2.2
    exact ⟨q.1, hWroot ▸ q.2.le⟩
  have hQcard : (Q.card : ℝ) ≤ 2 * W := by
    have hcard := Finset.card_le_card (Finset.filter_subset
      (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧
        (p : ℝ) < Task506b.Y X ε ^ (1 / 4 : ℝ))
      (Finset.range (⌊Task506b.Y X ε ^ (1 / 4 : ℝ)⌋₊ + 1)))
    have hcard' : Q.card ≤ ⌊W⌋₊ + 1 := by
      simpa only [Q, Task506b.primeWindow, Finset.card_range,
        show Task506b.Y X ε = Y from rfl, ← hWroot] using hcard
    have hh : (Q.card : ℝ) ≤ (⌊W⌋₊ : ℝ) + 1 := by exact_mod_cast hcard'
    linarith [Nat.floor_le hW.le]
  have hScard : (S.card : ℝ) ≤ M := by
    have hsub : S ⊆ Finset.Ico (1 : ℕ) (⌈M⌉₊) := by
      intro m hm
      obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hm0 : 0 < (m : ℝ) := (half_pos hM).trans_le hmlo
      have hm1' : 1 ≤ m := by
        rw [Nat.one_le_iff_ne_zero]
        exact_mod_cast hm0.ne'
      exact Finset.mem_Ico.mpr ⟨hm1', by
        have hcm : (m : ℝ) < M := hmhi
        exact Nat.lt_ceil.mpr hcm⟩
    have hcard : S.card ≤ ⌈M⌉₊ - 1 := by simpa using Finset.card_le_card hsub
    have hmceil : 0 < ⌈M⌉₊ := Nat.ceil_pos.mpr hM
    have hcardR : (S.card : ℝ) ≤ (⌈M⌉₊ : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (Nat.succ_le_of_lt hmceil)]
      exact_mod_cast hcard
    linarith [Nat.ceil_lt_add_one hM.le]
  have hpnt (p : ℕ) (hp : p ∈ Q) : |N p - G p| ≤ D * (M / p) * L ^ (-K) + 3 := by
    obtain ⟨hpz, hpW⟩ := hQ p hp
    have hp0 : 0 < (p : ℝ) := hz0.trans_le hpz
    have hp3 : 3 ≤ p := by exact_mod_cast hz3.trans hpz
    have hR : 0 ≤ D * (M / (p : ℝ)) * L ^ (-K) := by
      have hMp : 0 ≤ M / (p : ℝ) := div_nonneg hM.le (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg hD.le hMp) (Real.rpow_nonneg hL.le _)
    refine LeanLab.KumchevLiu2007.Task913.primeWindow_count_density_error hp3 hR a (fun hwin => ?_)
    have hWp : W ≤ M / p := by
      rw [le_div_iff₀ hp0, ← hWsq]
      nlinarith only [mul_le_mul_of_nonneg_left hpW hW.le]
    have hup : ((u / p : ℕ) : ℝ) ≤ M / p := by
      exact (le_div_iff₀ hp0).mpr
        ((show ((u / p : ℕ) : ℝ) * (p : ℝ) ≤ u by
          exact_mod_cast Nat.div_mul_le_self u p).trans hu)
    refine (hPNT (M / p) ((hWpow ▸ hCw).trans hWp) (max p (l / p)) (u / p)
      hwin hup).trans ?_
    have hlogs : θ * L ≤ Real.log (M / p) := hlogW ▸ Real.log_le_log hW hWp
    have hcomp := Real.rpow_le_rpow_of_nonpos (mul_pos hθ hL) hlogs (show -K ≤ 0 by linarith)
    rw [Real.mul_rpow hθ.le hL.le] at hcomp
    have hMp : 0 ≤ M / (p : ℝ) := div_nonneg hM.le (Nat.cast_nonneg _)
    have hC0 : 0 ≤ C := le_trans zero_le_one hC
    have hCN : 0 ≤ C * (M / p) := mul_nonneg hC0 hMp
    calc
      _ ≤ C * (M / p) * (θ ^ (-K) * L ^ (-K)) :=
        mul_le_mul_of_nonneg_left hcomp hCN
      _ = _ := by dsimp [D]; ring
  have hquot : M / z = W * P ^ (2 : ℕ) := by
    rw [hz, div_div_eq_mul_div, div_eq_iff hW.ne', ← hWsq]
    ring
  have hbudget : ∑ p ∈ Q, M / (p : ℝ) ≤ 2 * M * P ^ (2 : ℕ) := calc
    _ ≤ ∑ _ ∈ Q, M / z := Finset.sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left hM.le hz0 (hQ p hp).1)
    _ = (Q.card : ℝ) * (M / z) := by simp
    _ ≤ (2 * W) * (M / z) := mul_le_mul_of_nonneg_right hQcard (by positivity)
    _ = _ := by rw [hquot, ← mul_assoc, mul_assoc (2 : ℝ), ← pow_two, hWsq]
  have hmodel :
      |(∑ p ∈ Q, N p) - ∑ p ∈ Q, G p| ≤
        2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) + 6 * W := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpnt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      show (∑ p ∈ Q, D * (M / (p : ℝ)) * L ^ (-K)) =
        D * L ^ (-K) * (∑ p ∈ Q, M / (p : ℝ)) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp; ring]
    calc
      _ ≤ D * L ^ (-K) * (2 * M * P ^ (2 : ℕ)) + (2 * W) * 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hbudget (by positivity))
          (mul_le_mul_of_nonneg_right hQcard (by norm_num))
      _ = _ := by ring
  have hden :
      |(∑ m ∈ S, d m) - ∑ m ∈ S, b m| ≤ Cd * (M * L ^ (-K)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, Cd * L ^ (-K) := Finset.sum_le_sum (fun m hm =>
        hDensity X hXd m (Finset.mem_filter.mp hm).1)
      _ = (S.card : ℝ) * (Cd * L ^ (-K)) := by simp
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hScard (by positivity)) hCd.le
  have hdec : 2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) + Cd * (M * L ^ (-K)) ≤
      M * L ^ (-A) / 2 := by
    have hP2K : P ^ (2 : ℕ) * L ^ (-K) = L ^ (-A) * L ^ (-2 : ℝ) := by
      rw [hP2, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      dsimp [K]
      ring
    have hKb : L ^ (-K) ≤ P ^ (2 : ℕ) * L ^ (-K) := le_mul_of_one_le_left
      (Real.rpow_nonneg hL.le _) (one_le_pow₀ hP1)
    have hc : (2 * D + Cd) * L ^ (-2 : ℝ) ≤ 1 / 2 := by
      have hh : 2 * (2 * D + Cd) ≤ L ^ 2 := hlarge.trans (by nlinarith [sq_nonneg (L - 1)])
      rw [Real.rpow_neg hL.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hL)]
      linarith
    calc
      _ ≤ 2 * D * (M * (P ^ (2 : ℕ) * L ^ (-K))) +
          Cd * (M * (P ^ (2 : ℕ) * L ^ (-K))) := by
        have hle : Cd * (M * L ^ (-K)) ≤ Cd * (M * (P ^ (2 : ℕ) * L ^ (-K))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKb hM.le) hCd.le
        linarith
      _ = (M * L ^ (-A)) * ((2 * D + Cd) * L ^ (-2 : ℝ)) := by rw [hP2K]; ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hc (mul_nonneg hM.le (Real.rpow_nonneg hL.le _))
  change ‖∑ m ∈ S, ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
    (b m : ℂ))‖ ≤ M * L ^ (-A)
  rw [Finset.sum_sub_distrib, hcount, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he : (∑ p ∈ Q, N p) - (∑ m ∈ S, b m) =
      ((∑ p ∈ Q, N p) - ∑ p ∈ Q, G p) + ((∑ m ∈ S, d m) - ∑ m ∈ S, b m) := by
    rw [hgrid]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hmodel hden).trans (by linarith))

/-- P0088 page 5 hypothesis A2.2 and page 15. The nonprincipal part of
Recut893's low band: at a primitive nonprincipal character the centered
distinct semiprime prefix saves arbitrary logarithmic powers, and the
low-band spectral estimate follows by the prefix-to-spectrum transfer. -/
theorem lowNonprincipal_r7v3 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ t in Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖∑ m ∈ squareWindow (windowY X ε),
              ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) *
                LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  let A := 98 * B + 2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [distinctSemiprimePrefix_nonprincipal_r7v3 A B ε hA hB hε,
    eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (1 + 2 * Real.pi * (7 / 24 + ε / 4)))]
    with X hprefix hX hlarge
  intro P q hq hqP χ hχ
  have hS : squareWindow (windowY X ε) ⊆ Finset.range
      (⌊Real.sqrt (windowY X ε)⌋₊ + 1) := Finset.filter_subset _ _
  have hraw := LeanLab.KumchevLiu2007.Task913.logSpectrum_low_of_logSaving_prefix
    hX hB hε hlarge
    (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m)
    hS (hprefix q hq hqP χ hχ)
  exact hraw

/-- The principal case, conductor one: the centered combination of the
distinct semiprime weight with the smooth model saves arbitrary logarithmic
powers, and the low-band spectral estimate follows by the prefix-to-spectrum
transfer. -/
theorem lowPrincipal_r7v3 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ χ : DirichletCharacter ℂ 1,
        (∫ t in Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
          ‖∑ m ∈ squareWindow (windowY X ε),
            ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
              ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ)) *
                LeanLab.PNTPort.LargeSieve.e (Real.log m * t)‖ ^ 2) ≤
          windowY X ε * P ^ (-4 : ℤ) := by
  let A : ℝ := 98 * B + 2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [distinctSemiprimePrefix_principal_r7v3 A B ε hA hB hε,
    eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (2 * (1 + 2 * Real.pi * (7 / 24 + ε / 4)))]
    with X hprincipal hX hlarge
  intro P χ
  have hS : squareWindow (windowY X ε) ⊆ Finset.range
      (⌊Real.sqrt (windowY X ε)⌋₊ + 1) := Finset.filter_subset _ _
  have hraw := LeanLab.KumchevLiu2007.Task913.logSpectrum_low_of_logSaving_prefix
    hX hB hε hlarge
    (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
      ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ))
    hS hprincipal
  exact hraw

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893

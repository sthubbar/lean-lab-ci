import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Single-window reduction for the nonprincipal distinct semiprime term.
The logarithmic window and tail estimates also serve the principal case.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. A lab reduction for hypothesis A2.2 on page 5.
On the original integration interval, the change of variable
u equal to half the logarithm of t costs at least Y over two in the Jacobian.
Use the almost everywhere equality of the strict and closed windows from
Gallagher634. -/
theorem leaf_P09_log_window_interior {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ)
    (c : ℕ → ℂ) :
    (∫ u in (Real.log (Y / 4) / 2)..(Real.log Y / 2),
      ‖frequencyWindow (squareWindow Y) c (fun m => Real.log m)
        (Real.log (1 + δ) / 2) u‖ ^ 2) ≤ (2 / Y) * relativeSquareEnergy Y δ c := by
  sorry

/-- LEAF. Class MEDIUM. A lab reduction for hypothesis A2.2 on page 5.
The initial interval in the logarithmic coordinate has length h. Every root
in any of its windows lies between half the square root of Y and that
endpoint times exp h. The number of roots is at most h times the square
root of Y plus one. -/
theorem leaf_P09_log_window_edge {Y h : ℝ} (hY : 1 ≤ Y) (hh : 0 < h) (hh1 : h ≤ 1)
    (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4) :
    (∫ u in (Real.log (Y / 4) / 2 - h)..(Real.log (Y / 4) / 2),
      ‖frequencyWindow (squareWindow Y) c (fun m => Real.log m) h u‖ ^ 2) ≤
      16 * h * (h * Real.sqrt Y + 1) ^ 2 := by
  sorry

/-- LEAF. Class EASY. A lab comparison for the parameters of display 14.
The logarithmic power fits below the high frequency cutoff, and the
cutoff fits below the root of Y. -/
theorem leaf_P09_high_cutoff_range {Y P : ℝ} (hY : 1 ≤ Y) (hP : 1 ≤ P)
    (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ)) :
    P ^ 4 ≤ highCutoff Y P ∧ highCutoff Y P ≤ Real.sqrt Y := by
  sorry

/-- P0088 pages 4 and 5. Assemble the scalar conditions used by the window
transfer. CONDITIONAL ON the cutoff range leaf. -/
theorem p09_scalar_conditions (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      1 ≤ Y ∧ 0 < P ∧ 1 ≤ T ∧ P ^ 4 ≤ T ∧ T ≤ Real.sqrt Y ∧
        ∀ W : ℝ, Y ^ (5 / 8 : ℝ) ≤ W →
          Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [leaf_tail_budget B ε hB hε, blockSquareWidth_eventually B ε hB hε, hP]
    with X hbudget hlog hP
  obtain ⟨hY, hPpos, hT, hbudget⟩ := hbudget
  obtain ⟨hlo, hhi⟩ := leaf_P09_high_cutoff_range hY hP hlog.2.1
  exact ⟨hY, hPpos, hT, hlo, hhi, hbudget⟩

/-- P0088 page 5 hypothesis A2.2 and Gallagher 1970 page 330.
A bound at one relative width controls the finite central frequency band.
CONDITIONAL ON the supplied one-width input and both logarithmic window leaves. -/
theorem p09_band_from_one_width {Y P T K : ℝ} (hY : 1 ≤ Y) (hP : 0 < P) (hT : 1 ≤ T)
    (hPT : P ^ 4 ≤ T) (hTN : T ≤ Real.sqrt Y) (c : ℕ → ℂ)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4)
    (hfixed : relativeSquareEnergy Y (Real.exp (1 / T) - 1) c ≤ K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) :
    (∫ v in Icc (-T) T, ‖logPolynomial (squareWindow Y) c v‖ ^ 2) ≤
      (2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2) * Y * P ^ (-4 : ℤ) := by
  let S := squareWindow Y
  let N := Real.sqrt Y
  let a := Real.log (Y / 4) / 2
  let b := Real.log Y / 2
  let h := 1 / (2 * T)
  let d := Real.exp (1 / T) - 1
  let V (u : ℝ) := ‖frequencyWindow S c (fun m => Real.log m) h u‖ ^ 2
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hN : 0 < N := Real.sqrt_pos.mpr hY0
  have hN2 : N ^ 2 = Y := Real.sq_sqrt hY0.le
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := (div_le_one (by positivity : 0 < 2 * T)).mpr (by linarith)
  have hd : 0 < d := by
    dsimp [d]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hdh : Real.log (1 + d) / 2 = h := by
    rw [show 1 + d = Real.exp (1 / T) by dsimp [d]; ring, Real.log_exp]
    dsimp [h]
    ring
  have halog : a = Real.log (N / 2) := by
    have heq : (N / 2) ^ 2 = Y / 4 := by rw [div_pow, hN2]; norm_num
    dsimp [a]
    rw [← heq, Real.log_pow]
    push_cast
    ring
  have hblog : b = Real.log N := by
    dsimp [b]
    rw [← hN2, Real.log_pow]
    push_cast
    ring
  have hab : a ≤ b := by
    rw [halog, hblog]
    exact Real.log_le_log (by positivity) (by linarith)
  have hfreq (m : ℕ) (hm : m ∈ S) : a ≤ Real.log m ∧ Real.log m ≤ b := by
    obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
    have hlo : 0 < N / 2 := by positivity
    rw [halog, hblog]
    exact ⟨Real.log_le_log hlo hmlo, Real.log_le_log (hlo.trans_le hmlo) hmhi.le⟩
  have hvZero (u : ℝ) (hu : u ∉ Icc (a - h) b) : V u = 0 := by
    have hz : frequencyWindow S c (fun m => Real.log m) h u = 0 := by
      unfold frequencyWindow
      apply Finset.sum_eq_zero
      intro m hm
      apply Set.indicator_of_notMem
      intro hum
      obtain ⟨hmlo, hmhi⟩ := hfreq m hm
      exact hu ⟨by linarith [hum.1], hum.2.trans hmhi⟩
    simp [V, hz]
  have hV : Integrable V := integrable_frequencyWindow_energy S c (fun m => Real.log m) h
  have hi := leaf_P09_log_window_interior hY0 hd c
  rw [hdh] at hi
  have hedge := leaf_P09_log_window_edge hY hh hh1 c hc
  have he : (∫ u : ℝ, V u) ≤
      (2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (h * N + 1) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (a - h) b) hvZero,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a - h ≤ b),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a - h) (b := a) (c := b)
        hV.intervalIntegrable hV.intervalIntegrable]
    exact (add_le_add hedge (hi.trans (mul_le_mul_of_nonneg_left hfixed (by positivity)))).trans_eq
      (add_comm _ _)
  have hhT : h * T = 1 / 2 := by dsimp [h]; field_simp
  have hg := gallagher_window_smoothing S c (fun m => Real.log m) hh hT0.le hhT.le
  have hfactor : Real.pi ^ 2 / (4 * h ^ 2) = Real.pi ^ 2 * T ^ 2 := by
    dsimp [h]
    field_simp
    <;> ring
  have hsq (u : ℝ) : (u + 1) ^ 2 ≤ 2 * (u ^ 2 + 1) := by
    nlinarith only [sq_nonneg (u - 1)]
  have hx : Y / T ≤ Y * P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hY0.le (pow_pos hP 4) hPT
  have hNt : N ≤ Y / T := (le_div_iff₀ hT0).mpr (by
    rw [← hN2, pow_two]
    exact mul_le_mul_of_nonneg_left hTN hN.le)
  have hxt : T ≤ Y * P ^ (-4 : ℤ) := hTN.trans (hNt.trans hx)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  change (∫ v in (-T)..T, ‖logPolynomial S c v‖ ^ 2) ≤ _
  calc
    _ ≤ (Real.pi ^ 2 * T ^ 2) * ∫ u : ℝ, V u := by
      rw [← hfactor]
      exact hg
    _ ≤ (Real.pi ^ 2 * T ^ 2) *
        ((2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (h * N + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (Real.pi ^ 2 * T ^ 2) *
        ((2 / Y) * (K * (Y / T) ^ 2 * P ^ (-4 : ℤ)) + 16 * h * (2 * ((h * N) ^ 2 + 1))) := by
      have hterm := mul_le_mul_of_nonneg_left (hsq (h * N)) (show 0 ≤ 16 * h by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) (by positivity)
    _ = 2 * Real.pi ^ 2 * K * Y * P ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * (Y / T) +
        16 * Real.pi ^ 2 * T := by
      dsimp [h]
      field_simp
      ring_nf
      rw [hN2]
      ring
    _ ≤ (2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2) * Y * P ^ (-4 : ℤ) := by
      calc
        _ ≤ 2 * Real.pi ^ 2 * K * Y * P ^ (-4 : ℤ) +
            4 * Real.pi ^ 2 * (Y * P ^ (-4 : ℤ)) +
            16 * Real.pi ^ 2 * (Y * P ^ (-4 : ℤ)) := by gcongr
        _ ≤ _ := by
          have hterm : 0 ≤ Real.pi ^ 2 * Y * P ^ (-4 : ℤ) := by positivity
          linarith only [hterm]

/-- P0088 page 5 hypothesis A2.2. Combine the one-width central band with the
proved Mellin tail to bound every admitted window. CONDITIONAL ON the
one-width estimate and the logarithmic window leaves. -/
theorem p09_energy_from_one_width (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y P T W δ : ℝ},
      1 ≤ Y → 0 < P → 1 ≤ T → P ^ 4 ≤ T → T ≤ Real.sqrt Y →
      0 < δ → δ ≤ W / Y →
      Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) →
      ∀ c : ℕ → ℂ, (∀ m ∈ squareWindow Y, ‖c m‖ ≤ 4) →
      relativeSquareEnergy Y (Real.exp (1 / T) - 1) c ≤ K * (Y / T) ^ 2 * P ^ (-4 : ℤ) →
      relativeSquareEnergy Y δ c ≤ C * W ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  let A := 2 * Real.pi ^ 2 * K + 32 * Real.pi ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨4 * (A + 2 * D), by positivity, ?_⟩
  intro Y P T W δ hY hP hT hPT hTN hδ hδW hbudget c hc hfixed
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hband := p09_band_from_one_width hY hP hT hPT hTN c hc hfixed
  have hwidth := (le_div_iff₀ hY0).mp hδW
  have hmain : Y * (δ ^ 2 * (∫ v in Icc (-T) T, ‖logPolynomial (squareWindow Y) c v‖ ^ 2)) ≤
      A * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (δ ^ 2 * (A * Y * P ^ (-4 : ℤ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hband (sq_nonneg _)) hY0.le
    _ = A * (δ * Y) ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := by gcongr
  have htail' : Y * (∫ v in {v : ℝ | T < |v|}, ‖logPolynomial (squareWindow Y) c v‖ ^ 2 / v ^ 2) ≤
      2 * D * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (D * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) :=
      mul_le_mul_of_nonneg_left (htail Y T hY hT c hc) hY0.le
    _ = D * (Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) := by ring
    _ ≤ D * (2 * W ^ 2 * P ^ (-4 : ℤ)) := mul_le_mul_of_nonneg_left hbudget hD.le
    _ = _ := by ring
  exact (leaf_mellin_window hY0 hT0 hδ c).trans (by linarith only [hmain, htail'])

/-- LEAF. CITED. P0088 page 5 hypothesis A2.2 and page 15.
Use one relative width equal to exp of one over the cutoff minus one.
For large X its length times Y is comparable to Y to the five eighths
divided by P squared. It thus has a fixed exponent margin above seven
twelfths. Subtract the prime contribution to A2.2. At the cutoff and on
the equal-factor diagonal the number of terms in this window is bounded.
https://arxiv.org/abs/0801.0130 -/
theorem leaf_P09_nonprincipal_one_width (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  sorry

/-- P0088 page 5 hypothesis A2.2 and page 15. The sealed estimate follows
from the nonprincipal one-width input and the logarithmic window leaves.
CONDITIONAL ON those inputs. -/
theorem p09_nonprincipal_energy_of_one_width (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨K, XK, hK, hfixed⟩ := leaf_P09_nonprincipal_one_width B ε hB hε hε'
  obtain ⟨C, hC, henergy⟩ := p09_energy_from_one_width K hK
  obtain ⟨XS, hscalar⟩ := Filter.eventually_atTop.mp (p09_scalar_conditions B ε hB hε)
  refine ⟨C, max XK XS, hC, ?_⟩
  intro X hX W hW _ q hq hqP χ hχ δ hδ _ hδhi
  obtain ⟨hY, hP, hT, hPT, hTN, hbudget⟩ := hscalar X ((le_max_right _ _).trans hX)
  let c : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m
  have hc (m : ℕ) (_hm : m ∈ squareWindow (windowY X ε)) : ‖c m‖ ≤ 4 := by
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    dsimp [c]
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul hw (DirichletCharacter.norm_le_one χ _)
        (norm_nonneg _) (by norm_num)
      _ ≤ 4 := by norm_num
  exact henergy hY hP hT hPT hTN hδ hδhi (hbudget W hW) c hc
    (hfixed X ((le_max_left _ _).trans hX) q hq hqP χ hχ)

end LeanLab.KumchevLiu2007.BlockSplit628

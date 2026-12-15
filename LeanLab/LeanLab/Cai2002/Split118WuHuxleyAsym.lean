/-
Split of the MEDIUM LEAF `leaf_wuHuxS_asymptotic`, Split118WuHuxleySum.lean: the asymptotic step
of Huxley 1972, Invent. Math. 15, page 164, the three terms left by Ingham's partial summation.
ROUTE BURST burst-20261211, session S3, KEEP GOING on target Cai2002, part p3 of
claude/Cai2002-S3-b1211.

Each term is bounded by (1/3) / log^C X for X large, uniformly in 2 <= T <= X^(5/12 - eta):

* LEAF `leaf_wuHuxA_count_term`, class EASY: X^(-1/2) K0 T log T, the zeros with beta below 1/2,
  is O(X^(-1/12 - eta) log X) since T <= X^(5/12 - eta) and log T <= log X.
* LEAF `leaf_wuHuxA_half_term`, class EASY: X^(-1/2) K2 T^(6/5) log^B T, the density at
  sigma = 1/2, is O(X^(-6 eta / 5) log^|B| X) since T^(6/5) <= X^(1/2 - 6 eta / 5).
* LEAF `leaf_wuHuxA_region_term`, class MEDIUM: log X K2 log^B T X^(-12 eta delta(T)/5), with
  delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)): since T + 3 <= 2 X the exponent
  12 eta delta(T) log X / 5 is at least c' (log X)^(1/3) (log log 2X)^(-1/3), and
  exp(-c' (log X)^(1/3) (log log 2X)^(-1/3)) is smaller than any power of log X.
* PROVED `wuHuxS_asymptotic_of_terms`: the exact statement of `leaf_wuHuxS_asymptotic` from
  the three LEAFs, adding the three thirds.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanLab.Cai2002.Split118WuHuxleySum

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Huxley 1972 page 164, the zeros with beta < 1/2 in Ingham's argument: for X large,
uniformly in 2 <= T <= X^(5/12 - eta), X^(-1/2) K0 T log T <= (1/3) / log^C X, since
T <= X^(5/12 - eta) makes it at most K0 X^(-1/12 - eta) log X. Class EASY. -/
theorem leaf_wuHuxA_count_term :
    ∀ η C K0 : ℝ, 0 < η → 0 < C → 0 < K0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤ 1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K0 hη hC hK0
  have hs : (0 : ℝ) < 1 / 12 + η / 2 := by linarith
  have hlit : (fun x : ℝ => Real.log x ^ (C + 1)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (1 / 12 + η / 2)) :=
    isLittleO_log_rpow_rpow_atTop (C + 1) hs
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      3 * K0 * Real.log x ^ (C + 1) ≤ x ^ (1 / 12 + η / 2) := by
    have h1 := (hlit.const_mul_left (3 * K0)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K0 * Real.log x ^ (C + 1) :=
      le_of_lt (mul_pos (by linarith) (Real.rpow_pos_of_pos hlx (C + 1)))
    have h3 : (0 : ℝ) ≤ x ^ (1 / 12 + η / 2) :=
      le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max X1 2, ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 2) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right X1 2) hX
  have hX1pos : (1 : ℝ) ≤ X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hTpos : 0 < T := by linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos
      (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hprod : T * Real.log T ≤ X ^ (5 / 12 - η) * Real.log X :=
    mul_le_mul hTX hlogTle hlogT0 (le_of_lt (Real.rpow_pos_of_pos hXpos _))
  have hA : X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤
      K0 * X ^ (-(1 / 12) - η) * Real.log X := by
    have hsplit : X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 - η) = X ^ (-(1 / 12) - η) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    have h2 : X ^ (-(1 / 2 : ℝ)) * (T * Real.log T) ≤
        X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X) :=
      mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    calc X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T)
        = K0 * (X ^ (-(1 / 2 : ℝ)) * (T * Real.log T)) := by ring
      _ ≤ K0 * (X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hK0)
      _ = K0 * X ^ (-(1 / 12) - η) * Real.log X := by
          rw [show X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X)
              = (X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 - η)) * Real.log X by ring, hsplit]
          ring
  have hkey : 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1) ≤ 1 := by
    have hstep : 3 * K0 * Real.log X ^ (C + 1) ≤ X ^ (1 / 12 + η / 2) := hX1 X hX1le
    have hstep2 : 3 * K0 * Real.log X ^ (C + 1) ≤ X ^ (1 / 12 + η) :=
      le_trans hstep (Real.rpow_le_rpow_of_exponent_le hX1pos (by linarith))
    have hmul : X ^ (-(1 / 12) - η) * (3 * K0 * Real.log X ^ (C + 1)) ≤
        X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) :=
      mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    have hone : X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) = 1 := by
      rw [← Real.rpow_add hXpos, show -(1 / 12) - η + (1 / 12 + η) = (0 : ℝ) by ring,
        Real.rpow_zero]
    calc 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1)
        = X ^ (-(1 / 12) - η) * (3 * K0 * Real.log X ^ (C + 1)) := by ring
      _ ≤ X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) := hmul
      _ = 1 := hone
  have hB : K0 * X ^ (-(1 / 12) - η) * Real.log X ≤ 1 / 3 * (1 / Real.log X ^ C) := by
    have hLC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hlogX C
    have hLC1 : Real.log X ^ C * Real.log X = Real.log X ^ (C + 1) := by
      have h := Real.rpow_add hlogX C (1 : ℝ)
      rw [Real.rpow_one] at h
      exact h.symm
    have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by linarith
    have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
      rw [div_mul_div_comm, one_mul]
    rw [hrewrite, le_div_iff₀ h3pos]
    calc K0 * X ^ (-(1 / 12) - η) * Real.log X * (3 * Real.log X ^ C)
        = 3 * K0 * X ^ (-(1 / 12) - η) * (Real.log X ^ C * Real.log X) := by ring
      _ = 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1) := by rw [hLC1]
      _ ≤ 1 := hkey
  linarith [hA, hB]

/-- LEAF: Huxley 1972 page 164, the density term at sigma = 1/2 in Ingham's argument: for X large,
uniformly in 2 <= T <= X^(5/12 - eta), X^(-1/2) K2 T^(6/5) log^B T <= (1/3) / log^C X, since
T^(6/5) <= X^(1/2 - 6 eta/5) and log T lies between log 2 and log X. Class EASY. -/
theorem leaf_wuHuxA_half_term :
    ∀ η C K2 B : ℝ, 0 < η → 0 < C → 0 < K2 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B hη hC hK2
  set M : ℝ := max (Real.log 2 ^ B) 1 with hMdef
  have hMpos : (0 : ℝ) < M := by
    rw [hMdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hMlog : Real.log 2 ^ B ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hs : (0 : ℝ) < 3 * η / 5 := by linarith
  have hlit1 : (fun x : ℝ => Real.log x ^ (B + C)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (3 * η / 5)) := isLittleO_log_rpow_rpow_atTop (B + C) hs
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 3 * K2 * M * Real.log x ^ (B + C) ≤ x ^ (3 * η / 5) := by
    have h1 := (hlit1.const_mul_left (3 * K2 * M)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K2 * M * Real.log x ^ (B + C) :=
      le_of_lt (mul_pos (mul_pos (by linarith) hMpos) (Real.rpow_pos_of_pos hlx (B + C)))
    have h3 : (0 : ℝ) ≤ x ^ (3 * η / 5) := le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev1
  have hlit2 : (fun x : ℝ => Real.log x ^ C) =o[Filter.atTop]
      (fun x : ℝ => x ^ (3 * η / 5)) := isLittleO_log_rpow_rpow_atTop C hs
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 3 * K2 * M * Real.log x ^ C ≤ x ^ (3 * η / 5) := by
    have h1 := (hlit2.const_mul_left (3 * K2 * M)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K2 * M * Real.log x ^ C :=
      le_of_lt (mul_pos (mul_pos (by linarith) hMpos) (Real.rpow_pos_of_pos hlx C))
    have h3 : (0 : ℝ) ≤ x ^ (3 * η / 5) := le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  refine ⟨max X1 (max X2 2), ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 (max X2 2)) hX
  have hX2le : X2 ≤ X := le_trans (le_max_left X2 2) (le_trans (le_max_right X1 (max X2 2)) hX)
  have hX2pos : (2 : ℝ) ≤ X :=
    le_trans (le_max_right X2 2) (le_trans (le_max_right X1 (max X2 2)) hX)
  have hX1pos : (1 : ℝ) ≤ X := by linarith
  have hX1gt : (1 : ℝ) < X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX1gt
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hlogTpos : 0 < Real.log T := Real.log_pos hT1
  have hlogT0 : 0 ≤ Real.log T := le_of_lt hlogTpos
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos
      (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hTpow : T ^ ((6 : ℝ) / 5) ≤ X ^ (1 / 2 - 6 * η / 5) := by
    have h1 : T ^ ((6 : ℝ) / 5) ≤ (X ^ (5 / 12 - η)) ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow (by linarith) hTX (by norm_num)
    have h2 : (X ^ (5 / 12 - η)) ^ ((6 : ℝ) / 5) = X ^ (1 / 2 - 6 * η / 5) := by
      rw [← Real.rpow_mul (le_of_lt hXpos)]
      congr 1
      ring
    exact h1.trans_eq h2
  have hlogTBpos : (0 : ℝ) < Real.log T ^ B := Real.rpow_pos_of_pos hlogTpos B
  have hA : X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
      K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B := by
    have hexp : (12 / 5 * (1 - 1 / 2 : ℝ)) = ((6 : ℝ) / 5) := by norm_num
    have hsplit : X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 * η / 5) = X ^ (-(6 * η / 5)) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    calc X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B)
        = K2 * (X ^ (-(1 / 2 : ℝ)) * (T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B)) := by
          ring
      _ = K2 * (X ^ (-(1 / 2 : ℝ)) * (T ^ ((6 : ℝ) / 5) * Real.log T ^ B)) := by rw [hexp]
      _ ≤ K2 * (X ^ (-(1 / 2 : ℝ)) * (X ^ (1 / 2 - 6 * η / 5) * Real.log T ^ B)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hK2)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTpow (le_of_lt hlogTBpos))
            (le_of_lt (Real.rpow_pos_of_pos hXpos (-(1 / 2 : ℝ))))
      _ = K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B := by
          rw [show X ^ (-(1 / 2 : ℝ)) * (X ^ (1 / 2 - 6 * η / 5) * Real.log T ^ B)
              = (X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 * η / 5)) * Real.log T ^ B by ring,
            hsplit]
          ring
  rcases le_total 0 B with hB | hB
  · have hlogTB : Real.log T ^ B ≤ Real.log X ^ B :=
      Real.rpow_le_rpow hlogT0 hlogTle hB
    have h3K : (0 : ℝ) < 3 * K2 := by linarith
    have hkey : 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C) ≤ 1 := by
      have hlogpos : (0 : ℝ) < Real.log X ^ (B + C) := Real.rpow_pos_of_pos hlogX (B + C)
      have hMstep : 3 * K2 * 1 ≤ 3 * K2 * M :=
        mul_le_mul_of_nonneg_left hM1 (le_of_lt h3K)
      have hle1 : 3 * K2 * Real.log X ^ (B + C) ≤ 3 * K2 * M * Real.log X ^ (B + C) := by
        calc 3 * K2 * Real.log X ^ (B + C) = (3 * K2 * 1) * Real.log X ^ (B + C) := by ring
          _ ≤ (3 * K2 * M) * Real.log X ^ (B + C) :=
              mul_le_mul_of_nonneg_right hMstep (le_of_lt hlogpos)
          _ = 3 * K2 * M * Real.log X ^ (B + C) := by ring
      have hstep2 : 3 * K2 * Real.log X ^ (B + C) ≤ X ^ (6 * η / 5) := by
        refine le_trans hle1 ?_
        exact le_trans (hX1 X hX1le)
          (Real.rpow_le_rpow_of_exponent_le hX1pos (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5))))
      have hone : X ^ (-(6 * η / 5)) * X ^ (6 * η / 5) = 1 := by
        rw [← Real.rpow_add hXpos]
        norm_num
      calc 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C)
          = X ^ (-(6 * η / 5)) * (3 * K2 * Real.log X ^ (B + C)) := by ring
        _ ≤ X ^ (-(6 * η / 5)) * X ^ (6 * η / 5) := hmul
        _ = 1 := hone
    have hLC1 : Real.log X ^ B * Real.log X ^ C = Real.log X ^ (B + C) :=
      (Real.rpow_add hlogX B C).symm
    have hrest : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
        1 / 3 * (1 / Real.log X ^ C) := by
      refine le_trans (mul_le_mul_of_nonneg_left hlogTB (mul_nonneg (le_of_lt hK2)
        (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))) ?_
      have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by
        have h := Real.rpow_pos_of_pos hlogX C
        linarith
      have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrewrite, le_div_iff₀ h3pos]
      calc K2 * X ^ (-(6 * η / 5)) * Real.log X ^ B * (3 * Real.log X ^ C)
          = 3 * K2 * X ^ (-(6 * η / 5)) * (Real.log X ^ B * Real.log X ^ C) := by ring
        _ = 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C) := by rw [hLC1]
        _ ≤ 1 := hkey
    exact le_trans hA hrest
  · have hlog2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hlogTB : Real.log T ^ B ≤ Real.log 2 ^ B :=
      Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num)) hlog2T hB
    have hkey : 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C ≤ 1 := by
      have hstep2 : 3 * K2 * M * Real.log X ^ C ≤ X ^ (3 * η / 5) := hX2 X hX2le
      have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5))))
      have hX3 : X ^ (-(6 * η / 5)) * X ^ (3 * η / 5) = X ^ (-(3 * η / 5)) := by
        rw [← Real.rpow_add hXpos]
        congr 1
        ring
      have hle1 : X ^ (-(3 * η / 5)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le hX1pos
          (show -(3 * η / 5) ≤ (0 : ℝ) by linarith)
        simpa using h
      calc 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C
          = X ^ (-(6 * η / 5)) * (3 * K2 * M * Real.log X ^ C) := by ring
        _ ≤ X ^ (-(6 * η / 5)) * X ^ (3 * η / 5) := hmul
        _ = X ^ (-(3 * η / 5)) := hX3
        _ ≤ 1 := hle1
    have hrest : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
        1 / 3 * (1 / Real.log X ^ C) := by
      have hstep1 : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
          K2 * X ^ (-(6 * η / 5)) * Real.log 2 ^ B :=
        mul_le_mul_of_nonneg_left hlogTB
          (mul_nonneg (le_of_lt hK2) (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))
      refine le_trans hstep1 ?_
      have hstep2 : K2 * X ^ (-(6 * η / 5)) * Real.log 2 ^ B ≤ K2 * X ^ (-(6 * η / 5)) * M :=
        mul_le_mul_of_nonneg_left hMlog
          (mul_nonneg (le_of_lt hK2) (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))
      refine le_trans hstep2 ?_
      have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by
        have h := Real.rpow_pos_of_pos hlogX C
        linarith
      have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrewrite, le_div_iff₀ h3pos]
      calc K2 * X ^ (-(6 * η / 5)) * M * (3 * Real.log X ^ C)
          = 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C := by ring
        _ ≤ 1 := hkey
    exact le_trans hA hrest

/-- log beats any constant against any positive power. -/
private lemma ev_log_le_const_mul_rpow (c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ s := by
  have h1 := ((isLittleO_log_rpow_atTop hs).const_mul_left (1 / c)).eventuallyLE
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)] with x hx hx1 hx0
  have hc' : 0 < 1 / c := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hx0 s)),
    abs_mul, abs_of_nonneg (le_of_lt hc'), abs_of_pos (Real.log_pos hx1)] at hx
  calc Real.log x = (1 / c * Real.log x) / (1 / c) := by field_simp
    _ ≤ x ^ s / (1 / c) := by gcongr
    _ = c * x ^ s := by field_simp

/-- a constant is eventually below any positive power. -/
private lemma ev_const_le_rpow (a s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, a ≤ x ^ s :=
  (tendsto_rpow_atTop hs).eventually_ge_atTop a

/-- The Vinogradov-Korobov denominator grows like (log X)^(5/6) up to a constant. -/
private lemma ev_denom_growth :
    ∀ᶠ X : ℝ in atTop,
      Real.log (4 * X) ^ ((2 : ℝ) / 3) * Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
        ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := by
  obtain ⟨A1, hA1⟩ := Filter.eventually_atTop.1
    (ev_log_le_const_mul_rpow 1 ((1 : ℝ) / 2) one_pos (by norm_num))
  have h4 : Tendsto (fun X : ℝ => 4 * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4)).2 tendsto_id
  have hlogbig : ∀ᶠ X : ℝ in atTop, (1 : ℝ) < Real.log (4 * X) :=
    (Real.tendsto_log_atTop.comp h4).eventually (eventually_gt_atTop 1)
  filter_upwards [eventually_ge_atTop (max (Real.exp A1) 16), eventually_gt_atTop (0 : ℝ), hlogbig]
    with X hX hX0 hlog4X1
  have hX16 : (16 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hXe : Real.exp A1 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hu4 : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hu16 : (0 : ℝ) < Real.log X := Real.log_pos hX1
  have hlog4X : Real.log (4 * X) = Real.log 4 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h2u : Real.log (4 * X) ≤ 2 * Real.log X := by rw [hlog4X]; linarith
  have hA1le : A1 ≤ 2 * Real.log X := by
    have : A1 ≤ Real.log X := by
      calc A1 = Real.log (Real.exp A1) := (Real.log_exp A1).symm
        _ ≤ Real.log X := Real.log_le_log (Real.exp_pos A1) hXe
    linarith
  have hlog2u : Real.log (2 * Real.log X) ≤ (2 * Real.log X) ^ ((1 : ℝ) / 2) := by
    have := hA1 (2 * Real.log X) hA1le
    simpa using this
  have hstep1 : Real.log (4 * X) ^ ((2 : ℝ) / 3) ≤ (2 * Real.log X) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt (Real.log_pos (by linarith))) h2u (by norm_num)
  have hstep2 : Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
      ≤ ((2 * Real.log X) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := by
    refine Real.rpow_le_rpow ?_ ?_ (by norm_num)
    · exact le_of_lt (Real.log_pos (x := Real.log (4 * X)) hlog4X1)
    · have h1 : Real.log (Real.log (4 * X)) ≤ Real.log (2 * Real.log X) :=
        Real.log_le_log (by linarith : (0 : ℝ) < Real.log (4 * X)) h2u
      linarith [h1, hlog2u]
  have hpos1 : (0 : ℝ) < Real.log (4 * X) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hpos2 : (0 : ℝ) < Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (x := Real.log (4 * X)) hlog4X1) _
  have hmul := mul_le_mul hstep1 hstep2 (le_of_lt hpos2) (by positivity)
  have hpow : Real.log X ^ ((2 : ℝ) / 3) * Real.log X ^ ((1 : ℝ) / 6)
      = Real.log X ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hu16]
    norm_num
  have hpow2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) = 2 ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsimp1 : (2 * Real.log X) ^ ((2 : ℝ) / 3)
      = 2 ^ ((2 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3) :=
    Real.mul_rpow (by norm_num) (le_of_lt hu16)
  have hsimp2 : ((2 * Real.log X) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3)
      = 2 ^ ((1 : ℝ) / 6) * Real.log X ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.log X),
      Real.mul_rpow (by norm_num) (le_of_lt hu16)]
    norm_num
  rw [hsimp1, hsimp2] at hmul
  have hconst : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 8 := by
    rw [hpow2]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 : ℝ) / 6 ≤ 3)
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num [Real.rpow_natCast]
    calc (2 : ℝ) ^ ((5 : ℝ) / 6) ≤ 2 ^ (3 : ℝ) := h
      _ = 8 := h8
  calc Real.log (4 * X) ^ ((2 : ℝ) / 3) * Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
      ≤ (2 ^ ((2 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3)) * (2 ^ ((1 : ℝ) / 6) * Real.log X ^ ((1 : ℝ) / 6)) := hmul
    _ = (2 ^ ((2 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 6)) * (Real.log X ^ ((2 : ℝ) / 3) * Real.log X ^ ((1 : ℝ) / 6)) := by ring
    _ = 2 ^ ((5 : ℝ) / 6) * Real.log X ^ ((5 : ℝ) / 6) := by rw [hpow2, hpow]
    _ ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := by
        rw [← hpow2]
        exact mul_le_mul_of_nonneg_right hconst
          (le_of_lt (Real.rpow_pos_of_pos hu16 ((5 : ℝ) / 6)))

/-- An exponential of a sixth root beats any fixed power of the variable. -/
private lemma ev_const_mul_rpow_le_exp (cst N K1 : ℝ) (hcst : 0 < cst) (hK1 : 0 < K1) :
    ∀ᶠ u : ℝ in atTop, cst * u ^ N ≤ Real.exp (K1 * u ^ ((1 : ℝ) / 6)) := by
  set c1 : ℝ := K1 / (4 * (|N| + 1)) with hc1def
  have hc1 : 0 < c1 := by rw [hc1def]; positivity
  obtain ⟨A1, hA1⟩ := Filter.eventually_atTop.1
    (ev_log_le_const_mul_rpow c1 ((1 : ℝ) / 6) hc1 (by norm_num))
  obtain ⟨A2, hA2⟩ := Filter.eventually_atTop.1
    (ev_const_le_rpow ((K1 / 2)⁻¹ * |Real.log cst|) ((1 : ℝ) / 6) (by norm_num))
  filter_upwards [eventually_ge_atTop (max A1 (max A2 1)), eventually_gt_atTop (0 : ℝ)]
    with u hu hu0
  have hu1 : (1 : ℝ) ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu)
  have h1 : A1 ≤ u := le_trans (le_max_left _ _) hu
  have h2 : A2 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu)
  have hlogu : Real.log u ≤ c1 * u ^ ((1 : ℝ) / 6) := hA1 u h1
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hK2 : (0 : ℝ) < K1 / 2 := by linarith
  have hconst : Real.log cst ≤ (K1 / 2) * u ^ ((1 : ℝ) / 6) := by
    refine le_trans (le_abs_self _) ?_
    calc |Real.log cst| = (K1 / 2) * ((K1 / 2)⁻¹ * |Real.log cst|) := by field_simp
      _ ≤ (K1 / 2) * u ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (hA2 u h2) (le_of_lt hK2)
  have hN : N * Real.log u ≤ |N| * (c1 * u ^ ((1 : ℝ) / 6)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlogu (abs_nonneg N))
    exact mul_le_mul_of_nonneg_right (le_abs_self N) hlogu0
  have hc1le : |N| * c1 ≤ K1 / 4 := by
    have hb : (0 : ℝ) < 4 * (|N| + 1) := by positivity
    have h : |N| * c1 = |N| * K1 / (4 * (|N| + 1)) := by
      rw [hc1def]; field_simp
    rw [h, div_le_iff₀ hb]
    nlinarith [abs_nonneg N, hK1.le]
  have hN2 : N * Real.log u ≤ (K1 / 4) * u ^ ((1 : ℝ) / 6) := by
    refine le_trans hN ?_
    calc |N| * (c1 * u ^ ((1 : ℝ) / 6)) = (|N| * c1) * u ^ ((1 : ℝ) / 6) := by ring
      _ ≤ (K1 / 4) * u ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right hc1le (le_of_lt (Real.rpow_pos_of_pos hu0 _))
  have hlogineq : Real.log (cst * u ^ N) ≤ K1 * u ^ ((1 : ℝ) / 6) := by
    rw [Real.log_mul (ne_of_gt hcst) (ne_of_gt (Real.rpow_pos_of_pos hu0 N)), Real.log_rpow hu0 N]
    nlinarith [hconst, hN2]
  exact (Real.log_le_iff_le_exp (mul_pos hcst (Real.rpow_pos_of_pos hu0 N))).1 hlogineq

/-- LEAF: Huxley 1972 page 164, the integral term in Ingham's argument, where the Vinogradov
Korobov region is used: for X large, uniformly in 2 <= T <= X^(5/12 - eta),
log X K2 log^B T X^(-12 eta delta(T)/5) <= (1/3) / log^C X with
delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)); T + 3 <= 2 X bounds delta(T) below by
delta at 2 X, and X^(-12 eta delta(2X)/5) = exp(-12 eta c log X / (5 log^(2/3) (2X) (log log 2X)^(1/3)))
decays faster than any power of log X. Class MEDIUM. -/
theorem leaf_wuHuxA_region_term :
    ∀ η C K2 B c : ℝ, 0 < η → 0 < C → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
          (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B c hη hC hK2 hc
  set K0 : ℝ := 12 / 5 * η * c with hK0def
  have hK0pos : (0 : ℝ) < K0 := by rw [hK0def]; positivity
  have hK1pos : (0 : ℝ) < K0 / 8 := by positivity
  set M : ℝ := max (Real.log 2 ^ B) 1 with hMdef
  have hMpos : (0 : ℝ) < M := by rw [hMdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hMlog : Real.log 2 ^ B ≤ M := by rw [hMdef]; exact le_max_left _ _
  set N : ℝ := max (B + C + 1) (C + 1) with hNdef
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 ev_denom_growth
  have hev2 : ∀ᶠ X : ℝ in atTop,
      3 * K2 * M * Real.log X ^ N ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) :=
    Real.tendsto_log_atTop.eventually
      (ev_const_mul_rpow_le_exp (3 * K2 * M) N (K0 / 8) (by positivity) hK1pos)
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  refine ⟨max (max X1 X2) (Real.exp (Real.exp 1)), ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 X2) (le_trans (le_max_left _ _) hX)
  have hX2le : X2 ≤ X := le_trans (le_max_right X1 X2) (le_trans (le_max_left _ _) hX)
  have hXe : Real.exp (Real.exp 1) ≤ X := le_trans (le_max_right _ _) hX
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hX1pos : (1 : ℝ) ≤ X := by
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
    linarith
  have hX1gt : (1 : ℝ) < X := by
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
    linarith
  have hu : (0 : ℝ) < Real.log X := Real.log_pos hX1gt
  have hulog : Real.exp 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hXe
    rwa [Real.log_exp] at h
  have hu1 : (1 : ℝ) ≤ Real.log X := le_trans (le_of_lt hexp1) hulog
  have hTpos : (0 : ℝ) < T := by linarith
  have hlogTpos : (0 : ℝ) < Real.log T := Real.log_pos (by linarith)
  have hlogT0 : (0 : ℝ) ≤ Real.log T := le_of_lt hlogTpos
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hT3 : T + 3 ≤ 4 * X := by nlinarith
  have hlogT3pos : (0 : ℝ) < Real.log (T + 3) := Real.log_pos (by linarith)
  have hlogT3ge1 : (1 : ℝ) < Real.log (T + 3) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5)]
      linarith [Real.exp_one_lt_three]
    have h : Real.log 5 ≤ Real.log (T + 3) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog4Xpos : (0 : ℝ) < Real.log (4 * X) := Real.log_pos (by nlinarith)
  have hlog4Xge1 : (1 : ℝ) < Real.log (4 * X) := by
    have h : Real.log (T + 3) ≤ Real.log (4 * X) := Real.log_le_log (by linarith) hT3
    linarith
  set A : ℝ := Real.log (T + 3) ^ ((2 : ℝ) / 3) with hAdef
  set Bv : ℝ := Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) with hBdef
  set A' : ℝ := Real.log (4 * X) ^ ((2 : ℝ) / 3) with hA'def
  set Bv' : ℝ := Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3) with hB'def
  have hApos : 0 < A := Real.rpow_pos_of_pos hlogT3pos _
  have hBvpos : 0 < Bv := Real.rpow_pos_of_pos (Real.log_pos hlogT3ge1) _
  have hA'pos : 0 < A' := Real.rpow_pos_of_pos hlog4Xpos _
  have hBv'pos : 0 < Bv' := Real.rpow_pos_of_pos (Real.log_pos hlog4Xge1) _
  have hAle : A ≤ A' := by
    rw [hAdef, hA'def]
    exact Real.rpow_le_rpow (le_of_lt hlogT3pos)
      (Real.log_le_log (by linarith) hT3) (by norm_num)
  have hBle : Bv ≤ Bv' := by
    rw [hBdef, hB'def]
    refine Real.rpow_le_rpow (le_of_lt (Real.log_pos hlogT3ge1)) ?_ (by norm_num)
    exact Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hT3)
  have hABle : A * Bv ≤ A' * Bv' := mul_le_mul hAle hBle (le_of_lt hBvpos) (le_of_lt hA'pos)
  have hABpos : 0 < A * Bv := mul_pos hApos hBvpos
  have hA'B'pos : 0 < A' * Bv' := mul_pos hA'pos hBv'pos
  have hden : c / (A' * Bv') ≤ c / (A * Bv) :=
    div_le_div_of_nonneg_left hc.le hABpos hABle
  have hexp_le : -(12 / 5 * η * (c / (A * Bv))) ≤ -(K0 / (A' * Bv')) := by
    have h1 : (12 / 5) * η * (c / (A' * Bv')) ≤ (12 / 5) * η * (c / (A * Bv)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have h2 : K0 / (A' * Bv') = (12 / 5) * η * (c / (A' * Bv')) := by
      rw [hK0def]; field_simp
    rw [h2]; linarith
  have hXpow : X ^ (-(12 / 5 * η * (c / (A * Bv)))) ≤ X ^ (-(K0 / (A' * Bv'))) :=
    Real.rpow_le_rpow_of_exponent_le hX1pos hexp_le
  have hdenbound : A' * Bv' ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := hX1 X hX1le
  have hquot : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) ≤ K0 / (A' * Bv') :=
    div_le_div_of_nonneg_left hK0pos.le hA'B'pos hdenbound
  have huSub : Real.log X / Real.log X ^ ((5 : ℝ) / 6) = Real.log X ^ ((1 : ℝ) / 6) := by
    have h := Real.rpow_sub hu (1 : ℝ) ((5 : ℝ) / 6)
    rw [Real.rpow_one] at h
    norm_num at h
    exact h.symm
  have hkey2 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
      = K0 / 8 * Real.log X ^ ((1 : ℝ) / 6) := by
    have h1 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
        = (K0 / 8) * (Real.log X / Real.log X ^ ((5 : ℝ) / 6)) := by
      rw [div_mul_div_comm]; ring
    rw [h1, huSub]
  have hexpbound : -(K0 / (A' * Bv')) * Real.log X ≤ -((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
    have h1 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
        ≤ K0 / (A' * Bv') * Real.log X :=
      mul_le_mul_of_nonneg_right hquot hu.le
    rw [hkey2] at h1
    linarith
  have hXbound : X ^ (-(12 / 5 * η * (c / (A * Bv))))
      ≤ Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
    refine le_trans hXpow ?_
    rw [Real.rpow_def_of_pos hXpos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm]
    exact hexpbound
  have hExpPos : (0 : ℝ) < Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := Real.exp_pos _
  rcases le_total 0 B with hB | hB
  · have hMbound : Real.log T ^ B ≤ M * Real.log X ^ B := by
      have h1 : Real.log T ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow hlogT0 hlogTle hB
      have h2 : Real.log X ^ B ≤ M * Real.log X ^ B := by
        nlinarith [Real.rpow_pos_of_pos hu B, hM1]
      linarith
    have hcore : Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ (M * Real.log X ^ B) * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) :=
      mul_le_mul hMbound hXbound (by positivity) (by positivity)
    have hstep1 : 3 * K2 * M * Real.log X ^ (B + C + 1)
        ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
      refine le_trans ?_ (hX2 X hX2le)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)) (by positivity)
    have hstep3 : 3 * K2 * M * Real.log X ^ (B + C + 1)
        * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      simpa using hstep1
    have h1 : K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ K2 * (M * Real.log X ^ B) * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
      calc K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
          = K2 * (Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))) := by ring
        _ ≤ K2 * ((M * Real.log X ^ B)
              * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
            mul_le_mul_of_nonneg_left hcore (le_of_lt hK2)
        _ = K2 * (M * Real.log X ^ B)
              * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by ring
    have hfin : Real.log X * (K2 * (M * Real.log X ^ B)
          * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))))
        ≤ 1 / 3 * (1 / Real.log X ^ C) := by
      have hrew : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log X ^ C)]
      have hid : Real.log X * (K2 * (M * Real.log X ^ B)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) * (3 * Real.log X ^ C)
          = 3 * K2 * M * Real.log X ^ (B + C + 1)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
        have hp : Real.log X ^ (B + C + 1)
            = Real.log X ^ B * Real.log X ^ C * Real.log X := by
          rw [show B + C + 1 = (B + C) + 1 by ring, Real.rpow_add hu, Real.rpow_one,
            Real.rpow_add hu]
        rw [hp]; ring
      rw [hid]
      exact hstep3
    calc Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv)))))
        ≤ Real.log X * (K2 * (M * Real.log X ^ B)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
          mul_le_mul_of_nonneg_left h1 hu.le
      _ ≤ 1 / 3 * (1 / Real.log X ^ C) := hfin
  · have hMbound : Real.log T ^ B ≤ M := by
      refine le_trans ?_ hMlog
      exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        (Real.log_le_log (by norm_num) hT) hB
    have hcore : Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) :=
      mul_le_mul hMbound hXbound (by positivity) (by positivity)
    have hstep1 : 3 * K2 * M * Real.log X ^ (C + 1)
        ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
      refine le_trans ?_ (hX2 X hX2le)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)) (by positivity)
    have hstep3 : 3 * K2 * M * Real.log X ^ (C + 1)
        * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      simpa using hstep1
    have h1 : K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ K2 * M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
      calc K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
          = K2 * (Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))) := by ring
        _ ≤ K2 * (M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
            mul_le_mul_of_nonneg_left hcore (le_of_lt hK2)
        _ = K2 * M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by ring
    have hfin : Real.log X * (K2 * M
          * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))))
        ≤ 1 / 3 * (1 / Real.log X ^ C) := by
      have hrew : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log X ^ C)]
      have hid : Real.log X * (K2 * M
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) * (3 * Real.log X ^ C)
          = 3 * K2 * M * Real.log X ^ (C + 1)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
        have hp : Real.log X ^ (C + 1) = Real.log X ^ C * Real.log X := by
          rw [Real.rpow_add hu, Real.rpow_one]
        rw [hp]; ring
      rw [hid]
      exact hstep3
    calc Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv)))))
        ≤ Real.log X * (K2 * M
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
          mul_le_mul_of_nonneg_left h1 hu.le
      _ ≤ 1 / 3 * (1 / Real.log X ^ C) := hfin


/-- The exact statement of `leaf_wuHuxS_asymptotic`, Huxley 1972 page 164, from the three term
LEAFs of this file, each at most a third of 1 / log^C X. CONDITIONAL ON those LEAFs. -/
theorem wuHuxS_asymptotic_of_terms : type_of% leaf_wuHuxS_asymptotic := by
  intro η C K0 K2 B c hη hC hK0 hK2 hc
  obtain ⟨X1, H1⟩ := leaf_wuHuxA_count_term η C K0 hη hC hK0
  obtain ⟨X2, H2⟩ := leaf_wuHuxA_half_term η C K2 B hη hC hK2
  obtain ⟨X3, H3⟩ := leaf_wuHuxA_region_term η C K2 B c hη hC hK2 hc
  refine ⟨max (max X1 X2) X3, fun X hX T hT hTX => ?_⟩
  have e1 := H1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e2 := H2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e3 := H3 X ((le_max_right _ _).trans hX) T hT hTX
  linarith

#print axioms wuHuxS_asymptotic_of_terms

end LeanLab.Cai2002

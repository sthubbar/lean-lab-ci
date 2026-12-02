/-
AI wrote the Lean code. CODEX task773.
Source: https://arxiv.org/pdf/2012.06322v1, printed pages 5 to 8.
The larger factor Type II estimate is applied to the two Vaughan pieces on the
short window. The Type I bound is the existing page 6 bound.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Decomp139
import LeanLab.Song2020.Route773TypeII

namespace LeanLab.Song2020.Route773Vaughan

open LeanLab.Song2020 LeanLab.Song2020.State1562 LeanLab.Song2020.Decomp139
open LeanLab.Akeno2026.Vaughan86
open LeanLab.Song2020.Route773TypeII
open scoped Classical

open private sub_short_apply abs_mu_le_one abs_LV_zeta_le LV_zeta_eq_zero
  abs_muU_mul_LV_le muU_mul_LV_eq_zero abs_zeta_le_one from LeanLab.Song2020.RouteVaughanTypeII

noncomputable section

/-- Pages 5 to 8. Use the larger factor in the two Type II pieces with `u * v ^ 2 = n`
and `v ≤ u`. Both dyadic factors of either piece are at most `n / v`. -/
theorem vaughan_large_factor773 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 12 →
      ∀ α : ℝ, ∀ h : ℤ, h ≠ 0 → ∀ (t u v : ℝ), 1 ≤ v → v ≤ u → u * v ^ 2 = n →
        ‖lambdaSum γ n y α h t‖ ≤ C * (n : ℝ) ^ ε *
          (u * (|(h : ℝ)| ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (γ / 2 - 1) * y) +
            (n : ℝ) ^ (1 - γ / 2) * |(h : ℝ)| ^ (-(1 : ℝ) / 2) +
            ((n : ℝ) * v ^ (-(1 : ℝ) / 2) +
              (n : ℝ) ^ (1 - γ / 4) * |(h : ℝ)| ^ (-(1 : ℝ) / 4) +
              (n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4) +
              (n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * |(h : ℝ)| ^ ((1 : ℝ) / 6) +
              (n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * |(h : ℝ)| ^ ((1 : ℝ) / 4))) := by
  obtain ⟨C₁, hC₁, N₁, htypeI⟩ := RouteVaughanSigma1.sigma1_route γ hγ hγ1 ε hε
  obtain ⟨C₂, hC₂, N₂, htypeII⟩ := typeII_convolution773 γ hγ hγ1 ε hε
  refine ⟨C₁ + 2 * C₂ + 1 / ε, by positivity, max 1 (max N₁ N₂), ?_⟩
  intro n hn y hy hy12 α h hh t u v hv hvu huv
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy3 : y ≤ (n : ℝ) / 3 := by linarith
  have hu : 1 ≤ u := hv.trans hvu
  have hv0 : 0 < v := by linarith
  have huv' : u * v ≤ n := by
    rw [← huv, pow_two, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hv
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hLogBound (k : ℕ) (hk : k ≤ n) : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hLog
    · exact Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hk)
  let W := (n : ℝ) / v
  have hW : u * v = W := (eq_div_iff hv0.ne').mpr (by rw [← huv]; ring)
  let μ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let Λ := ArithmeticFunction.vonMangoldt
  let ζ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let μu := shortPart μ u
  let Λv := shortPart Λ v
  have hprod (r s : ℕ) (hw : |((r * s : ℕ) : ℝ) - (n : ℝ) / 3| < y) :
      (r : ℝ) * s ≤ n := by
    have := (abs_lt.mp hw).2
    push_cast at this
    linarith
  have hfactor (a b : ℝ) (ha : 0 ≤ a) (hb : v ≤ b) (hab : a * b ≤ n) : a ≤ W :=
    (le_div_iff₀ hv0).mpr ((mul_le_mul_of_nonneg_left hb ha).trans hab)
  have b₁ := htypeI n (by omega) y hy hy3 α h hh t u v hu hv huv'
  have b₂ := htypeII n (by omega) y hy hy12 α t h hh W 1 (1 + Real.log (n : ℝ))
    (by dsimp [W]; positivity) one_pos (by linarith) (by simp) (μ - μu) ((Λ - Λv) * ζ)
    (by
      intro r _
      rw [sub_short_apply]
      split_ifs
      · simp
      · exact abs_mu_le_one r)
    (fun s hs => (abs_LV_zeta_le v s).trans (by linarith [hLogBound s hs]))
    (by
      intro r s har hbs hw
      have hr : u < (r : ℝ) := by
        by_contra hle
        exact har (by rw [sub_short_apply, ite_eq_left (not_lt.mp hle)])
      have hs : v < (s : ℝ) := by
        by_contra hle
        exact hbs (LV_zeta_eq_zero v s (not_lt.mp hle))
      exact ⟨hfactor r s (by positivity) hs.le (hprod r s hw),
        hfactor s r (by positivity) (hvu.trans hr.le) (by simpa [mul_comm] using hprod r s hw)⟩)
  have b₃ := htypeII n (by omega) y hy hy12 α t h hh W (1 + Real.log (n : ℝ)) 1
    (by dsimp [W]; positivity) (by linarith) one_pos (by simp)
    (μu * Λv - shortPart (μu * Λv) u) ζ
    (by
      intro r hr
      rw [sub_short_apply]
      split_ifs
      · simp; linarith
      · exact (abs_muU_mul_LV_le u v r).trans (by linarith [hLogBound r hr]))
    (fun s _ => abs_zeta_le_one s)
    (by
      intro r s har _ hw
      rw [sub_short_apply] at har
      have hr : u < (r : ℝ) := by
        by_contra hle
        exact har (ite_eq_left (not_lt.mp hle))
      have hrW : (r : ℝ) ≤ W := by
        rw [← hW]
        by_contra hle
        rw [muU_mul_LV_eq_zero u v (by linarith) r (not_le.mp hle), ite_self] at har
        exact har rfl
      exact ⟨hrW, hfactor s r (by positivity) (hvu.trans hr.le)
        (by simpa [mul_comm] using hprod r s hw)⟩)
  have b₄ := RouteVaughanUV.short_term_bound γ ε hε n hn1 y α h t u v hu hv huv'
  have hEnd : W ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) =
      (n : ℝ) * v ^ (-(1 : ℝ) / 2) := by
    dsimp [W]
    rw [Real.div_rpow hn0.le hv0.le,
      show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hv0.le, div_eq_mul_inv]
    rw [mul_right_comm, ← Real.rpow_add hn0]
    norm_num
  have hShort : (n : ℝ) ^ ((1 : ℝ) / 2) * (u * v) ^ ((1 : ℝ) / 2) =
      (n : ℝ) * v ^ (-(1 : ℝ) / 2) := by rw [hW, mul_comm, hEnd]
  rw [hEnd] at b₂ b₃
  rw [hShort] at b₄
  unfold lambdaSum subWindow
  rw [vaughan_weighted_identity u v, RouteVaughanUV.split_at_u u]
  rw [mul_assoc ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
    shortPart (ArithmeticFunction.moebius : ArithmeticFunction ℝ) u)]
  have tri (p q r s w : ℂ) : ‖p - (q + r) + s + w‖ ≤ ‖p - q‖ + ‖r‖ + ‖s‖ + ‖w‖ := by
    rw [show p - (q + r) + s + w = (p - q) - r + s + w by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  refine (tri _ _ _ _ _).trans ?_
  let I := u * (|(h : ℝ)| ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (γ / 2 - 1) * y) +
    (n : ℝ) ^ (1 - γ / 2) * |(h : ℝ)| ^ (-(1 : ℝ) / 2)
  let II := (n : ℝ) * v ^ (-(1 : ℝ) / 2) +
    (n : ℝ) ^ (1 - γ / 4) * |(h : ℝ)| ^ (-(1 : ℝ) / 4) +
    (n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4) +
    (n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * |(h : ℝ)| ^ ((1 : ℝ) / 6) +
    (n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * |(h : ℝ)| ^ ((1 : ℝ) / 4)
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hII : 0 ≤ II := by dsimp [II]; positivity
  have hEndII : (n : ℝ) * v ^ (-(1 : ℝ) / 2) ≤ II := by
    dsimp [II]
    exact (((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  change _ ≤ (C₁ + 2 * C₂ + 1 / ε) * (n : ℝ) ^ ε * (I + II)
  refine (add_le_add (add_le_add (add_le_add b₁ b₃) b₄) b₂).trans ?_
  change C₁ * (n : ℝ) ^ ε * I + C₂ * (n : ℝ) ^ ε * II +
    (1 / ε) * (n : ℝ) ^ ε * ((n : ℝ) * v ^ (-(1 : ℝ) / 2)) + C₂ * (n : ℝ) ^ ε * II ≤ _
  have ha := mul_le_mul_of_nonneg_left (show I ≤ I + II from le_add_of_nonneg_right hII)
    (show 0 ≤ C₁ * (n : ℝ) ^ ε by positivity)
  have hb := mul_le_mul_of_nonneg_left (show II ≤ I + II from le_add_of_nonneg_left hI)
    (show 0 ≤ C₂ * (n : ℝ) ^ ε by positivity)
  have hc := mul_le_mul_of_nonneg_left (hEndII.trans (le_add_of_nonneg_left hI))
    (show 0 ≤ (1 / ε) * (n : ℝ) ^ ε by positivity)
  linarith only [ha, hb, hc]

end

end LeanLab.Song2020.Route773Vaughan

#print axioms LeanLab.Song2020.Route773Vaughan.vaughan_large_factor773

/-
Split306SmallAbelGen: the Abel summation of Split306SmallMidAbel.lean for phi monotone only on
[s - 1, ∞), by clamping phi at s - 1. ROUTE BURST S6 burst-20261209, unit S6-01 KEEP GOING.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, display 34, page 11,
and Nathanson Theorem 9.5. Every argument that occurs, log (D / p) / log p for p below z, s - 1
and t - 1 for t above s, is at least s - 1, so replacing phi by x ↦ phi (max x (s - 1)) changes
nothing in the statement and gives a function monotone on [1, ∞) when s ≥ 2. The result covers
the display 34 of s ≥ 3 with phi on [2, ∞) and the case 2 ≤ s with phi on [s - 1, ∞).
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306SmallMidAbel

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- h is nonincreasing on [0, ∞): constant e ^ (-2) up to 2, e ^ (-s) on (2, 3], 3 e ^ (-s) / s
beyond. PROVED. -/
theorem hSieve_anti_mid_tp306 (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    LeanLab.ChenExplicit.hSieve y ≤ LeanLab.ChenExplicit.hSieve x := by
  unfold LeanLab.ChenExplicit.hSieve
  by_cases hy2 : y ≤ 2
  · rw [if_pos hy2, if_pos (hxy.trans hy2)]
  · by_cases hy3 : y ≤ 3
    · rw [if_neg hy2, if_pos hy3]
      by_cases hx2 : x ≤ 2
      · rw [if_pos hx2]; exact exp_le_exp.mpr (by linarith)
      · rw [if_neg hx2, if_pos (hxy.trans hy3)]; exact exp_le_exp.mpr (by linarith)
    · rw [if_neg hy2, if_neg hy3]
      push Not at hy3
      have hy0 : 0 < y := by linarith
      have key : 3 * y⁻¹ * exp (-y) ≤ exp (-3) := by
        have h1 : 3 * y⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hy0]; linarith
        have h2 : exp (-y) ≤ exp (-3) := exp_le_exp.mpr (by linarith)
        calc 3 * y⁻¹ * exp (-y) ≤ 1 * exp (-3) :=
              mul_le_mul h1 h2 (exp_pos _).le (by norm_num)
          _ = exp (-3) := one_mul _
      by_cases hx2 : x ≤ 2
      · rw [if_pos hx2]; exact key.trans (exp_le_exp.mpr (by norm_num))
      · rw [if_neg hx2]
        by_cases hx3 : x ≤ 3
        · rw [if_pos hx3]; exact key.trans (exp_le_exp.mpr (by linarith))
        · rw [if_neg hx3]
          push Not at hx3
          have hx0 : 0 < x := by linarith
          have h1 : 3 * y⁻¹ ≤ 3 * x⁻¹ := by
            have := inv_anti₀ hx0 hxy
            linarith
          exact mul_le_mul h1 (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

/-- Abel summation and the Stieltjes comparison of Nathanson Theorem 9.5, BJS display 34, for any
phi nonnegative and nonincreasing on [s - 1, ∞), s = log D / log z at least 2. PROVED from
leaf306_abel_stieltjes_mid_tp by clamping phi at s - 1. -/
theorem abel_stieltjes_clamp_tp306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (φ : ℝ → ℝ) (D : ℝ) (hD0 : 0 < D) (hs : 2 ≤ log D / log z)
    (hφa : ∀ x y : ℝ, log D / log z - 1 ≤ x → x ≤ y → φ y ≤ φ x)
    (hφ0 : ∀ x : ℝ, log D / log z - 1 ≤ x → 0 ≤ φ x)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * φ (log D / log z - 1) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  set s := log D / log z with hsdef
  have hlz : 0 < log z := Real.log_pos (by linarith)
  have hlD : 0 < log D := by
    have : 0 < s := by linarith
    rw [hsdef, div_pos_iff] at this
    rcases this with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.mpr hlz.le)
  set ψ : ℝ → ℝ := fun x => φ (max x (s - 1)) with hψ
  have hψa : ∀ x y : ℝ, 1 ≤ x → x ≤ y → ψ y ≤ ψ x := fun x y hx hxy =>
    hφa _ _ (le_max_right _ _) (max_le_max hxy le_rfl)
  have hψ0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ ψ x := fun x _ => hφ0 _ (le_max_right _ _)
  have hint' : MeasureTheory.IntegrableOn (fun t : ℝ => ψ (t - 1)) (Set.Ioi s) := by
    refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have : s < t := ht
    simp only [hψ]
    rw [max_eq_left (by linarith)]
  have key := leaf306_abel_stieltjes_mid_tp P hP z hz g hgp K hK1 h29 ψ hψa hψ0 D hD0 hs hint'
  have hsum : ∀ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      ψ (log (D / (p : ℝ)) / log (p : ℝ)) = φ (log (D / (p : ℝ)) / log (p : ℝ)) := by
    intro p hp
    obtain ⟨hpz, hpP⟩ := mem_S_tp306.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hpP).two_le
    have hlp : 0 < log (p : ℝ) := Real.log_pos (by linarith)
    have hlpz : log (p : ℝ) ≤ log z := Real.log_le_log (by linarith) hpz.le
    have hDp : log (D / (p : ℝ)) / log (p : ℝ) = log D / log (p : ℝ) - 1 := by
      rw [Real.log_div hD0.ne' (by positivity), sub_div, div_self hlp.ne']
    have : s ≤ log D / log (p : ℝ) := by
      rw [hsdef]; exact div_le_div_of_nonneg_left hlD.le hlp hlpz
    simp only [hψ]
    rw [max_eq_left (by rw [hDp]; linarith)]
  rw [Finset.sum_congr rfl (fun p hp => by rw [hsum p hp])] at key
  have hI : ∫ t in Set.Ioi s, ψ (t - 1) = ∫ t in Set.Ioi s, φ (t - 1) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
      have : s < t := ht
      simp only [hψ]
      rw [max_eq_left (by linarith)])
  rw [hI] at key
  have h0 : ψ (s - 1) = φ (s - 1) := by simp only [hψ]; rw [max_self]
  rw [h0] at key
  exact key

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.abel_stieltjes_clamp_tp306

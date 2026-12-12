import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Perelli1996.Prachar784
import LeanLab.Perelli1996.Decomp582a

/-!
Perelli and Pintz 1993 page 47 displays 16 through 18.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804MinorZeroInputs

open LeanLab.Halupczok2012.Split398aMinor

/-- PP1993 page 47 displays 16 and 17. The lower bound on the bad modulus
follows from the height region in Prachar chapter VIII page 295 Satz 6.2
and the proved Siegel estimate in the lab. CONDITIONAL ON the height region. -/
theorem pp1993_zero_free_of_prachar
    (hPrachar : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 → χ.LFunction s = 0 →
      s.re ≤ 1 - a / max (Real.log q)
        (Real.log (|s.im| + 3) ^ (3 / 4 : ℝ) *
          Real.log (Real.log (|s.im| + 3)) ^ (3 / 4 : ℝ)) ∨
        (s.im = 0 ∧ χ ≠ 1)) : ZeroFreeHyp := by
  intro ε k hε hk
  obtain ⟨c, hc, hzero⟩ := LeanLab.Perelli1996.Prachar784.zero_free_19_of_prachar hPrachar ε hε
  obtain ⟨N₀, _, hmod⟩ := LeanLab.Perelli1996.Decomp88.bad_rectangle_modulus_lower c k ε hc hk hε
  refine ⟨1, N₀, one_pos, ?_⟩
  intro N hN q inst χ ρ hρ hrect hu hheight
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at hu
  have hr := le_of_not_gt (fun h => hzero q χ ρ hρ1 h hρ)
  simpa only [one_mul] using hmod N q ρ.im ρ.re hN
    (show (0 : ℝ) < q by exact_mod_cast NeZero.pos q) hheight hrect hr

/-- PP1993 page 47 display 18. The Jensen count gives the left strip.
CONDITIONAL ON the printed density bound in the range from seven twelfths
to one. The input keeps the logarithmic power fourteen. -/
theorem pp1993_density_of_right_strip
    (hRight : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
          C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14) :
    DensityHyp := by
  intro δ hδ
  obtain ⟨C₁, hC₁, hLeft⟩ := LeanLab.Perelli1996.Decomp582a.zero_density_left_strip
  obtain ⟨C₂, hC₂, hD⟩ := hRight δ hδ
  let K := (Real.log 2)⁻¹ ^ 13
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max (C₁ * K) C₂, lt_of_lt_of_le hC₂ (le_max_right _ _), ?_⟩
  intro q inst T σ hT hlo hhi Z hZ
  let U : ℝ := (q : ℝ) * T
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hU : 2 ≤ U := by dsimp [U]; nlinarith
  have hlog : Real.log 2 ≤ Real.log U := Real.log_le_log (by norm_num) hU
  have hlogp : 0 < Real.log U := hlog2.trans_le hlog
  have hP : 0 ≤ U ^ ((12 / 5 + δ) * (1 - σ)) := Real.rpow_nonneg (by linarith) _
  rcases le_total σ (7 / 12) with hs | hs
  · have hv := hLeft q T σ hT hlo hs Z hZ
    have hx : U ^ (12 * (1 - σ) / 5) ≤ U ^ ((12 / 5 + δ) * (1 - σ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      nlinarith [mul_nonneg hδ.le (show 0 ≤ 1 - σ by linarith)]
    have hl : Real.log U ≤ K * Real.log U ^ 14 := by
      have hm := pow_le_pow_left₀ hlog2.le hlog 13
      have hmul := mul_le_mul_of_nonneg_left hm hK.le
      have he : K * Real.log 2 ^ 13 = 1 := by dsimp [K]; rw [← mul_pow, inv_mul_cancel₀ hlog2.ne', one_pow]
      rw [he] at hmul
      calc
        _ = Real.log U * 1 := (mul_one _).symm
        _ ≤ Real.log U * (K * Real.log U ^ 13) := mul_le_mul_of_nonneg_left hmul hlogp.le
        _ = _ := by ring
    change _ ≤ max (C₁ * K) C₂ * U ^ ((12 / 5 + δ) * (1 - σ)) * Real.log U ^ 14
    calc
      _ ≤ C₁ * U ^ (12 * (1 - σ) / 5) * Real.log U := hv
      _ ≤ C₁ * U ^ ((12 / 5 + δ) * (1 - σ)) * (K * Real.log U ^ 14) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hC₁.le) hl hlogp.le (by positivity)
      _ = (C₁ * K) * U ^ ((12 / 5 + δ) * (1 - σ)) * Real.log U ^ 14 := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · exact (hD q T σ hT hs hhi Z hZ).trans (by
      change C₂ * U ^ ((12 / 5 + δ) * (1 - σ)) * Real.log U ^ 14 ≤ _
      gcongr
      exact le_max_right _ _)

end LeanLab.Halupczok2012.Task804MinorZeroInputs

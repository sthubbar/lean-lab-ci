/-
P0069 Baker Harman Pintz 1997. The exact prefix estimate from three inputs.
The count uses page 19. The full polynomial input uses the lab coefficient
at scale four Y. Its paper counterpart is display 5.1 on page 43 for b0
as asserted on page 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0PrefixFrontier
import LeanLab.BHP1997.Fable1129EM0CutClosed
import LeanLab.BHP1997.Task891Page19Source
import LeanLab.BHP1997.Task891LowHeight

namespace LeanLab.BHP1997.Task891
open Classical
open scoped BigOperators

/-- The assigned prefix statement from Prachar Chapter VIII Satz 6.2,
Montgomery 1971 page 98 display 12.10, and the
full-polynomial bound for the lab raw lower coefficient in the format of
P0069 page 52. The cut estimate transfers display 5.1
to every prefix with the same exceptional character set. Zero density takes
over at exp of L to power two fifths, and the lab Landau Page estimate
handles the remaining real zeros. Conditional on all three inputs. -/
theorem leaf_518_E_M0_prefix_of_paper_inputs
    (hPrachar : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 → χ.LFunction ρ = 0 →
      ρ.re ≤ 1 - a / max (Real.log q)
        (Real.log (|ρ.im| + 3) ^ (3 / 4 : ℝ) *
          Real.log (Real.log (|ρ.im| + 3)) ^ (3 / 4 : ℝ)) ∨
      (ρ.im = 0 ∧ χ ≠ 1))
    (hMontgomery : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ),
      2 ≤ T → 4 / 5 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (2 * (1 - σ) / σ) * Real.log ((q : ℝ) * T) ^ 14)
    (hFull : type_of% @Fable1129EM0Cut.leaf_full51_rawLower) :
    type_of% @Fable1129EM0Split.leaf_518_E_M0_prefix := by
  have hSiegel : type_of% @Fable1129EM0Page19.leaf_siegel_no_zero := by
    intro ε hε _ B hB
    obtain ⟨L0, hL0⟩ := small_modulus_zero_exclusion_of_prachar hPrachar hε hB
    refine ⟨Real.exp L0, ?_⟩
    intro x hx q _ hq χ ρ hz hre hlt him
    have hx0 : 0 < x := (Real.exp_pos L0).trans_le hx
    have hlog := (Real.le_log_iff_exp_le hx0).mpr hx
    exact hL0 _ hlog q hq χ ρ hre hlt (by simpa only [Real.exp_log hx0] using him) hz
  have hMid {ε : ℝ} (hε : 0 < ε) :
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ Real.exp (Real.log x ^ (2 / 5 : ℝ)) →
        ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
          χ₁.LFunction ρ₁ = 0 →
          1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
          χ₂.LFunction ρ₂ = 0 →
          1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x → χ₁ = χ₂ := by
    obtain ⟨La, ha⟩ := prachar_near_one_zero_is_real hPrachar hε
    obtain ⟨Lb, hb⟩ := moderate_modulus_real_exception_unique hε
    refine ⟨Real.exp (max La Lb), ?_⟩
    intro x hx q _ hq χ₁ χ₂ ρ₁ ρ₂ hz₁ hre₁ hlt₁ hi₁ hz₂ hre₂ hlt₂ hi₂
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
    have hlog := (Real.le_log_iff_exp_le hx0).mpr hx
    have hLa := (le_max_left La Lb).trans hlog
    have hLb := (le_max_right La Lb).trans hlog
    obtain ⟨hr₁, hχ₁⟩ := ha _ hLa q hq χ₁ ρ₁ hz₁ hre₁ hlt₁
      (by simpa only [Real.exp_log hx0] using hi₁)
    obtain ⟨hr₂, hχ₂⟩ := ha _ hLa q hq χ₂ ρ₂ hz₂ hre₂ hlt₂
      (by simpa only [Real.exp_log hx0] using hi₂)
    exact hb _ hLb q hq χ₁ χ₂ ρ₁ ρ₂ hχ₁ hχ₂ hz₁ hz₂ hre₁ hre₂ hr₁ hr₂
  exact Fable1129EM0Frontier.prefix_of_card_and_prefix
    (Fable1129EM0Frontier.excSet_count_of_threshold (θ := 2 / 5) (by norm_num)
      (Fable1129EM0Frontier.page19_count_of_threshold (θ := 2 / 5) @hSiegel
        (fun hε _ => hMid hε) (montgomery_12_1_of_printed hMontgomery)))
    (Fable1129EM0CutClosed.leaf_prefix51_rawLower_of_full51 @hFull)

end LeanLab.BHP1997.Task891

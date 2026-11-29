/-
Burst 2026-11-22 S129 wave 13 pass two, BHP1997, a split of
`DQLeaf518SplitFeed1122.leaf_harman_mean`, P0069 Baker Harman Pintz 1997, Lemma 29, page 44,
the mean square of the truncated Perron integral, case `χ ≠ χ0`.

The paper bounds the mean square by a variant of [8] Harman 1982 Lemma 2, then inserts the kernel
bound `|((1+z)^s - 1)/s|^2 ≪ 1/(T2^2 + t^2)`. This file isolates the first step as the new LEAF
`leaf_harman_plancherel`, with the exact kernel `|e^(s log(1+z)) - 1|^2/|s|^2` still inside the
`t` integral, and PROVES `leaf_harman_mean_split`, with exactly the type of the parent leaf, from it
and the PROVED kernel bound `DQLeaf518Split.lemma29_ineq_six`.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.DQLeaf518SplitFeed1122Lemma29
import LeanLab.BHP1997.Harman712

namespace LeanLab.BHP1997.DQLeaf518HarmanMeanS129
open Classical Complex DecompC165b LowerShortC165
open scoped BigOperators
open MeasureTheory

/-- P0069 page 44, PROVED from `leaf_harman_plancherel` and the PROVED kernel bound
`DQLeaf518Split.lemma29_ineq_six`: exactly the statement of
`DQLeaf518SplitFeed1122.leaf_harman_mean`, with constant `324 K`. -/
theorem leaf_harman_mean_split (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                  (∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
            K * (x ^ (11 / 20 + ε)) ^ 2 *
              (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
                ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                  ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
  obtain ⟨K, hK, C, hC⟩ := leaf_harman_plancherel b hε hb
  refine ⟨324 * K, by positivity, max C 65536, ?_⟩
  intro x hx q hq1 hqQ z hz1 hz2 χ hχ
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx6 : (65536 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast le_trans hq1 hqQ
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hz : 0 ≤ z := le_trans (by positivity) hz1
  have h6 := six_qQ_le_Y hε hx6 hqQ
  have hzle1 : z ≤ 1 := by
    refine hz2.trans ?_
    rw [div_le_one hY]; linarith
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hT
  have hTpos : 0 < T := by positivity
  have hzT : z ≤ 6 / T := by
    refine hz2.trans (le_of_eq ?_)
    rw [hT]; field_simp
  refine (hC x hxC q hq1 hqQ z hz1 hz2 χ hχ).trans ?_
  set G : ℝ → ℂ := fun t => ∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hGdef
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hG : Continuous G := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : (m : ℂ) ≠ 0 := by
      simp only [rightInterval, Finset.mem_Ioc] at hm
      exact_mod_cast (by omega : m ≠ 0)
    refine continuous_const.div ((by fun_prop : Continuous fun t : ℝ =>
      (1 / 2 : ℂ) + (t : ℂ) * I).const_cpow (Or.inl hm0)) ?_
    intro t
    exact Complex.cpow_ne_zero_iff.2 (Or.inl hm0)
  have hn0 : ∀ t : ℝ, ‖(1 / 2 + t * I : ℂ)‖ ^ 2 ≠ 0 := fun t => by
    have := hs0 t
    positivity
  have hk : Continuous fun t : ℝ =>
      ‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) hn0
  have hden : ∀ t : ℝ, 0 < T ^ 2 + t ^ 2 := fun t => by positivity
  have hr : Continuous fun t : ℝ => ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => (hden t).ne')
  have hl : Continuous fun t : ℝ => ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2) := (by fun_prop : Continuous fun t => ‖G t‖ ^ 2).mul hk
  have hYab : -x ^ (11 / 20 + ε) ≤ x ^ (11 / 20 + ε) := by linarith
  have hmono : (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 *
      (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
        ‖(1 / 2 + t * I : ℂ)‖ ^ 2)) ≤
      324 * ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hYab (hl.intervalIntegrable _ _)
      ((hr.const_mul 324).intervalIntegrable _ _) (fun t _ => ?_)
    have hker := LeanLab.BHP1997.DQLeaf518Split.lemma29_ineq_six (t := t) hz hzle1 hTpos hzT
    have hGn : 0 ≤ ‖G t‖ ^ 2 := by positivity
    calc ‖G t‖ ^ 2 * (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2) ≤ ‖G t‖ ^ 2 * (324 / (T ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hker hGn
      _ = 324 * (‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) := by ring
  have hY2 : 0 ≤ K * (x ^ (11 / 20 + ε)) ^ 2 := by positivity
  calc K * (x ^ (11 / 20 + ε)) ^ 2 * (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
        ‖G t‖ ^ 2 * (‖Complex.exp ((1 / 2 + t * I) * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 /
          ‖(1 / 2 + t * I : ℂ)‖ ^ 2))
      ≤ K * (x ^ (11 / 20 + ε)) ^ 2 *
          (324 * ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono hY2
    _ = 324 * K * (x ^ (11 / 20 + ε)) ^ 2 *
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)), ‖G t‖ ^ 2 / (T ^ 2 + t ^ 2) := by ring

/-- The split has exactly the type of the parent leaf. -/
theorem leaf_harman_mean_split_twin :
    type_of% @LeanLab.BHP1997.DQLeaf518SplitFeed1122.leaf_harman_mean :=
  @leaf_harman_mean_split

end LeanLab.BHP1997.DQLeaf518HarmanMeanS129

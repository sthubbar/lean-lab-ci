/-
P0069 Baker Harman Pintz 1997, pages 3, 19 and 43.
The count and prefix implications used in the nonprincipal route.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Page19

namespace LeanLab.BHP1997.Fable1129EM0Frontier

section page19
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count Fable1129EM0Page19
open scoped BigOperators

/-- The three page 19 count estimates with an arbitrary modulus cutoff for
the uniqueness estimate. The zero rectangle is the same in all cases. -/
theorem page19_count_of_threshold {θ : ℝ}
    (hSiegel : type_of% @Fable1129EM0Page19.leaf_siegel_no_zero)
    (hLandau : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 10 ^ 8 → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.exp (Real.log x ^ θ) →
        ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
          χ₁.LFunction ρ₁ = 0 →
          1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
          χ₂.LFunction ρ₂ = 0 →
          1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x → χ₁ = χ₂)
    (hMont : type_of% @Fable1129EM0Page19.leaf_montgomery_12_1) :
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 10 ^ 8 → ∀ B : ℝ, 0 < B →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ((q : ℝ) ≤ Real.log x ^ B → excSet ε x q = ∅) ∧
        ((q : ℝ) ≤ Real.exp (Real.log x ^ θ) → (excSet ε x q).card ≤ 1) ∧
        ((excSet ε x q).card : ℝ) ≤ C * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by
  intro ε hε hε8 B hB
  obtain ⟨Ca, ha⟩ := hSiegel hε hε8 B hB
  obtain ⟨Cb, hb⟩ := hLandau hε hε8
  obtain ⟨Cm, hCm, hm⟩ := hMont
  set K : ℝ := 2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max Ca Cb) (max (Real.exp 1) (Cm * K)), fun x hx q hq1 hq2 => ?_⟩
  have hxa : Ca ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : Cb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCK : Cm * K ≤ max (max Ca Cb) (max (Real.exp 1) (Cm * K)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hx2 : (2 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun h1 => ?_, fun h2 => ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem (fun χ hχ => ?_)
    obtain ⟨ρ, h0, hr1, hr2, hi⟩ := (mem_excSet χ).mp hχ
    exact ha x hxa q h1 χ ρ h0 hr1 hr2 hi
  · refine Finset.card_le_one.mpr (fun χ₁ h₁ χ₂ h₂ => ?_)
    obtain ⟨ρ₁, a0, a1, a2, a3⟩ := (mem_excSet χ₁).mp h₁
    obtain ⟨ρ₂, b0, b1, b2, b3⟩ := (mem_excSet χ₂).mp h₂
    exact hb x hxb q h2 χ₁ χ₂ ρ₁ ρ₂ a0 a1 a2 a3 b0 b1 b2 b3
  · obtain ⟨Z, hZ, hcard⟩ := card_excSet_le_density (ε := ε) (x := x) (q := q)
    have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hqx : (q : ℝ) ≤ x := by
      have hq2' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq2
      exact hq2'.trans (sieveQ_le_x_for_page19 hε hε8 hx1)
    have hδ0 : 0 ≤ ε / Real.log x ^ (4 / 5 : ℝ) :=
      div_nonneg hε.le (Real.rpow_nonneg (by linarith) _)
    have hδ : ε / Real.log x ^ (4 / 5 : ℝ) ≤ 1 / 5 := by
      have h45 : (1 : ℝ) ≤ Real.log x ^ (4 / 5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      rw [div_le_iff₀ (by linarith)]
      have : ε ≤ 1 / 5 := le_trans hε8 (by norm_num)
      nlinarith
    have hmont := hm q x (1 - ε / Real.log x ^ (4 / 5 : ℝ)) hx2 (by linarith) (by linarith) Z hZ
    have har := density_arith hε hL1 hx1 hq1' hqx
    calc ((excSet ε x q).card : ℝ) ≤ ∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ) := hcard
      _ ≤ Cm * ((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14 := hmont
      _ = Cm * (((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14) := by ring
      _ ≤ Cm * (K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left har hCm.le
      _ = Cm * K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le

end page19

section count
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count
open scoped BigOperators
open MeasureTheory

/-- Page 3 display 1.9 follows once zero density takes over at a modulus
cutoff whose exponent of L is greater than one fifth. -/
theorem excSet_count_of_threshold {θ : ℝ} (hθ : 1 / 5 < θ)
    (hCount : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 10 ^ 8 → ∀ B : ℝ, 0 < B →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
        ((q : ℝ) ≤ Real.log x ^ B → excSet ε x q = ∅) ∧
        ((q : ℝ) ≤ Real.exp (Real.log x ^ θ) → (excSet ε x q).card ≤ 1) ∧
        ((excSet ε x q).card : ℝ) ≤ C * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ))) :
    type_of% @Fable1129EM0Count.excSet_count := by
  intro ε hε hε8 A hA
  obtain ⟨C0, h0⟩ := hCount hε hε8 (4 * A) (by positivity)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp
    (Task670ExceptionalCount.eventually_large_modulus_scale_of_gt hθ ε A)
  refine ⟨max (max C0 (Real.exp (max L0 1))) (|C0| + 1), fun x hx q hq1 hq2 => ?_⟩
  have hx0 : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (max L0 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLm : max L0 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hLL0 : L0 ≤ Real.log x := le_trans (le_max_left _ _) hLm
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right _ _) hLm
  have hLpos : 0 < Real.log x := by linarith
  have hCf : |C0| + 1 ≤ max (max C0 (Real.exp (max L0 1))) (|C0| + 1) := le_max_right _ _
  have habs : 0 ≤ |C0| := abs_nonneg _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hLpos.le _)
  obtain ⟨ha, hb, hc⟩ := h0 x hx0 q hq1 hq2
  rw [mul_assoc]
  by_cases h1 : (q : ℝ) ≤ Real.log x ^ (4 * A)
  · rw [ha h1, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) hK
  · by_cases h2 : (q : ℝ) ≤ Real.exp (Real.log x ^ θ)
    · have hm := Task670ExceptionalCount.middle_modulus_card hLpos (le_of_not_ge h1)
        (excSet ε x q) (hb h2)
      calc ((excSet ε x q).card : ℝ) ≤ 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
            rw [one_mul]; exact hm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK
    · have hs := hL0 (Real.log x) hLL0 (q : ℝ) (le_of_not_ge h2)
      calc ((excSet ε x q).card : ℝ) ≤ C0 * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := hc
        _ ≤ |C0| * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |C0| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
            mul_le_mul_of_nonneg_left hs habs
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

/-- Combine the page 3 cardinality bound and display 5.1 for every prefix.
The two implications use the same page 19 exceptional set. -/
theorem prefix_of_card_and_prefix (hCard : type_of% @Fable1129EM0Count.excSet_count)
    (hPrefix : type_of% @Fable1129EM0Count.leaf_prefix51_rawLower) :
    type_of% @Fable1129EM0Split.leaf_518_E_M0_prefix := by
  intro h4 h9 ε hε hε8
  refine ⟨fun _ x q => excSet ε x q, fun A hA A' hA' => ?_⟩
  obtain ⟨C1, hC1⟩ := hCard hε hε8 A hA
  obtain ⟨C2, hC2⟩ := hPrefix h4 h9 hε hε8 A' hA'
  refine ⟨max (max C1 C2) 1, fun x hx q hq1 hq2 => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  constructor
  · calc ((excSet ε x q).card : ℝ) ≤ C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          rw [← mul_assoc]; exact hC1 x hx1 q hq1 hq2
      _ ≤ max (max C1 C2) 1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hK
      _ = _ := by ring
  · intro i hi
    refine (hC2 x hx2 q hq1 hq2 i hi).trans ?_
    calc _ = C2 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) := by ring
      _ ≤ max (max C1 C2) 1 * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hX
      _ = _ := by ring

end count

end LeanLab.BHP1997.Fable1129EM0Frontier

import LeanLab.LanguascoPintzZaccagnini2007.HuxleyDensity901
import LeanLab.PNTPort.ZetaZeros.Count
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
Huxley 1972 page 168, the separated selection used before display 4.7.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- Huxley 1972 page 168, before display 4.7. When each interval of radius one
centered at a member has bounded weight, a separated subfamily controls the total weight. -/
theorem huxley_separated_selection901 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (t weight : ι → ℝ) (B : ℝ)
    (hweight : ∀ i ∈ S, 0 ≤ weight i)
    (hlocal : ∀ i ∈ S, (∑ j ∈ S.filter (fun j => |t i - t j| < 1), weight j) ≤ B) :
    ∃ R ⊆ S, (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i - t j|) ∧
      (∑ i ∈ S, weight i) ≤ B * (R.card : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    obtain ⟨i, hi⟩ := hS
    let U := S.filter (fun j => 1 ≤ |t i - t j|)
    have hU : U ⊆ S := Finset.filter_subset _ _
    have hiU : i ∉ U := by simp [U]
    have hUS : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hU, fun h => hiU (h.symm ▸ hi)⟩
    have hlocalU (j : ι) (hj : j ∈ U) :
        (∑ k ∈ U.filter (fun k => |t j - t k| < 1), weight k) ≤ B := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hU) ?_) (hlocal j (hU hj))
      intro k hk _
      exact hweight k (Finset.mem_filter.mp hk).1
    obtain ⟨V, hVS, hsep, hsum⟩ := ih U hUS (fun j hj => hweight j (hU hj)) hlocalU
    have hiV : i ∉ V := fun hj => hiU (hVS hj)
    refine ⟨insert i V, Finset.insert_subset_iff.mpr ⟨hi, hVS.trans hU⟩, ?_, ?_⟩
    · intro j hj k hk hjk
      by_cases hji : j = i
      · subst j
        have hkV := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        exact (Finset.mem_filter.mp (hVS hkV)).2
      · have hjV := (Finset.mem_insert.mp hj).resolve_left hji
        by_cases hki : k = i
        · subst k
          rw [abs_sub_comm]
          exact (Finset.mem_filter.mp (hVS hjV)).2
        · exact hsep j hjV k ((Finset.mem_insert.mp hk).resolve_left hki) hjk
    · rw [Finset.card_insert_of_notMem hiV, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hloc := hlocal i hi
      have he : (∑ j ∈ S, weight j) =
          (∑ j ∈ S.filter (fun j => |t i - t j| < 1), weight j) + ∑ j ∈ U, weight j := by
        simpa only [U, not_lt] using
          (Finset.sum_filter_add_sum_filter_not S (fun j => |t i - t j| < 1) weight).symm
      rw [he]
      linarith only [hloc, hsum]

#print axioms huxley_separated_selection901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset Real

/-- Huxley 1972 pages 167 and 168. The local multiplicity bound on
three windows of radius two fifths controls a full interval of radius one. -/
theorem huxley_unit_zero_mass_of_windows901
    (C : ℝ) (hC : 0 ≤ C)
    (hwindow : ∀ (u : ℝ), 3 ≤ |u| → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - u| ≤ 2 / 5) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C * log |u|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T t : ℝ), 2 ≤ T → |t| ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 5 / 6 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - t| ≤ 1) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K * log (T + 3) := by
  obtain ⟨A, hA, hbounded⟩ := huxley_display110_bounded_height901 5
  let D := A * (5 : ℝ) ^ (2 * (1 - 5 / 6 : ℝ)) * log 5 ^ 44
  have hD : 0 ≤ D := by dsimp [D]; positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let K := max (3 * C) (D / log 2)
  have hKC : 3 * C ≤ K := le_max_left _ _
  have hKD : D / log 2 ≤ K := le_max_right _ _
  have hK : 0 ≤ K := (by positivity : 0 ≤ 3 * C).trans hKC
  refine ⟨K, hK, fun T t hT ht S hS => ?_⟩
  have hlog : log 2 ≤ log (T + 3) := log_le_log (by norm_num) (by linarith)
  by_cases hsmall : |t| ≤ 4
  · have hb := hbounded (5 / 6) 5 (by norm_num) (by norm_num) (by norm_num) le_rfl S
      (fun ρ hρ => by
        have ⟨hζ, hβ, hβ', hγ⟩ := hS ρ hρ
        have he : ρ.im - t + t = ρ.im := sub_add_cancel _ _
        have h := abs_add_le (ρ.im - t) t
        rw [he] at h
        exact ⟨hζ, hβ, hβ', h.trans (by linarith)⟩)
    exact hb.trans ((div_le_iff₀ hlog2).mp hKD |>.trans
      (mul_le_mul_of_nonneg_left hlog hK))
  have hlarge : 4 ≤ |t| := (lt_of_not_ge hsmall).le
  let M (ρ : ℂ) : ℝ := analyticOrderNatAt riemannZeta ρ
  let W (u : ℝ) := S.filter (fun ρ => |ρ.im - u| ≤ 2 / 5)
  have hW (u : ℝ) (hu : |u - t| ≤ 2 / 3) : (∑ ρ ∈ W u, M ρ) ≤ C * log (T + 3) := by
    have hlow : 3 ≤ |u| := by
      have h := abs_sub_abs_le_abs_sub t u
      rw [abs_sub_comm t u] at h
      linarith
    have hhigh : |u| ≤ T + 3 := by
      have h := abs_sub_abs_le_abs_sub u t
      linarith
    refine (hwindow u hlow (W u) (fun ρ hρ => ?_)).trans
      (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hhigh) hC)
    obtain ⟨hρS, hdev⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζ, hβ, _, _⟩ := hS ρ hρS
    exact ⟨hζ, by linarith, hdev⟩
  let W₁ := W (t - 2 / 3)
  let W₂ := W t
  let W₃ := W (t + 2 / 3)
  have hcover (ρ : ℂ) (hρ : ρ ∈ S) : ρ ∈ W₁ ∨ ρ ∈ W₂ ∨ ρ ∈ W₃ := by
    have hγ := abs_le.mp (hS ρ hρ).2.2.2
    rcases le_or_gt (ρ.im - t) (-(1 / 3)) with hleft | hleft
    · exact Or.inl (Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith [hγ.1], by linarith⟩⟩)
    rcases le_or_gt (ρ.im - t) (1 / 3) with hright | hright
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith⟩⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨by linarith, by linarith [hγ.2]⟩⟩))
  let f (V : Finset ℂ) (ρ : ℂ) : ℝ := if ρ ∈ V then M ρ else 0
  have hm (ρ : ℂ) : 0 ≤ M ρ := Nat.cast_nonneg _
  have hf (V : Finset ℂ) (ρ : ℂ) : 0 ≤ f V ρ := by dsimp [f]; split_ifs <;> positivity
  have hsum (V : Finset ℂ) (hVS : V ⊆ S) : (∑ ρ ∈ S, f V ρ) = ∑ ρ ∈ V, M ρ := by
    change (∑ ρ ∈ S, if ρ ∈ V then M ρ else 0) = _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hVS]
  have hle : (∑ ρ ∈ S, M ρ) ≤ (∑ ρ ∈ W₁, M ρ) + (∑ ρ ∈ W₂, M ρ) + (∑ ρ ∈ W₃, M ρ) := by
    rw [← hsum W₁ (Finset.filter_subset _ _), ← hsum W₂ (Finset.filter_subset _ _),
      ← hsum W₃ (Finset.filter_subset _ _), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ρ hρ
    rcases hcover ρ hρ with h | h | h
    · have he : f W₁ ρ = M ρ := ite_eq_left h
      linarith only [he, hf W₂ ρ, hf W₃ ρ]
    · have he : f W₂ ρ = M ρ := ite_eq_left h
      linarith only [he, hf W₁ ρ, hf W₃ ρ]
    · have he : f W₃ ρ = M ρ := ite_eq_left h
      linarith only [he, hf W₁ ρ, hf W₂ ρ]
  have h₁ := hW (t - 2 / 3) (by rw [show t - 2 / 3 - t = -(2 / 3 : ℝ) by ring]; norm_num)
  have h₂ := hW t (by norm_num)
  have h₃ := hW (t + 2 / 3) (by rw [add_sub_cancel_left]; norm_num)
  have hfinal : (∑ ρ ∈ S, M ρ) ≤ 3 * C * log (T + 3) := by change _ ≤ _; linarith only [hle, h₁, h₂, h₃]
  exact hfinal.trans (mul_le_mul_of_nonneg_right hKC (hlog2.le.trans hlog))

#print axioms huxley_unit_zero_mass_of_windows901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset Real

/-- Huxley 1972 pages 167 and 168. The zeta multiplicity in an interval
of radius one is logarithmic in the height range. -/
theorem huxley_unit_zero_mass901 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T t : ℝ), 2 ≤ T → |t| ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 5 / 6 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - t| ≤ 1) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K * log (T + 3) := by
  obtain ⟨C, hC, hW⟩ := LeanLab.PNTPort.ZetaZeros.zero_window_count
  apply huxley_unit_zero_mass_of_windows901 C hC.le
  intro u hu S hS
  obtain ⟨hfin, hbound⟩ := hW u hu
  have hsub : S ⊆ hfin.toFinset := fun ρ hρ => hfin.mem_toFinset.mpr (hS ρ hρ)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun ρ _ _ => Nat.cast_nonneg (analyticOrderNatAt riemannZeta ρ))).trans hbound

/-- Huxley 1972 page 168, before display 4.7. The multiplicity in the full
family is bounded by a logarithmic factor times the size of a separated subfamily. -/
theorem huxley_zeros_separated901 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ), 2 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 5 / 6 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      ∃ R ⊆ S, (∀ ρ ∈ R, ∀ ρ' ∈ R, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) ∧
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K * log (T + 3) * (R.card : ℝ) := by
  obtain ⟨K, hK, hW⟩ := huxley_unit_zero_mass901
  refine ⟨K, hK, fun T hT S hS => ?_⟩
  apply huxley_separated_selection901 S (fun ρ => ρ.im)
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (K * log (T + 3))
    (fun ρ _ => Nat.cast_nonneg (analyticOrderNatAt riemannZeta ρ))
  intro ρ hρ
  apply hW T ρ.im hT (hS ρ hρ).2.2.2
  intro ρ' hρ'
  obtain ⟨hρ'S, hnear⟩ := Finset.mem_filter.mp hρ'
  obtain ⟨hζ, hβ, hβ', _⟩ := hS ρ' hρ'S
  rw [abs_sub_comm] at hnear
  exact ⟨hζ, hβ, hβ', hnear.le⟩

#print axioms huxley_unit_zero_mass901
#print axioms huxley_zeros_separated901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset Real

/-- Huxley 1972 page 167, after display 3.11. Zeros excluded by the logarithmic
height condition have total multiplicity bounded by a squared logarithm. -/
theorem huxley_short_height_mass901 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ), 2 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 5 / 6 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ 100 * log T) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K * log T ^ 2 := by
  obtain ⟨C, hC, hwindow⟩ := huxley_unit_zero_mass901
  refine ⟨1680 * C, by positivity, ?_⟩
  intro T hT S hS
  let N := ⌈100 * log T + 1⌉₊
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let b (ρ : ℂ) : ℤ := ⌊ρ.im⌋
  let M (ρ : ℂ) : ℝ := analyticOrderNatAt riemannZeta ρ
  have hlog : 1 / 2 ≤ log T := by
    linarith [Real.log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2) hT]
  have hN : 100 * log T + 1 ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) < 100 * log T + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 100 * log T + 1 by linarith)
    dsimp [N]
    linarith
  have hmap (ρ : ℂ) (hρ : ρ ∈ S) : b ρ ∈ J := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hS ρ hρ).2.2.2
    have hmin : -(N : ℝ) ≤ (b ρ : ℝ) := by
      have h := Int.lt_floor_add_one ρ.im
      dsimp only [b]
      linarith
    have hmax : (b ρ : ℝ) ≤ N :=
      (Int.floor_le ρ.im).trans (by linarith)
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast hmin
    · exact_mod_cast hmax
  have hbin (j : ℤ) (hj : j ∈ J) :
      (∑ ρ ∈ S.filter (fun ρ => b ρ = j), M ρ) ≤ C * log ((N : ℝ) + 5) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    have hja : |(j : ℝ)| ≤ N := by
      apply abs_le.mpr
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h := hwindow ((N : ℝ) + 2) j (by linarith) (by linarith [hja])
      (S.filter (fun ρ => b ρ = j)) (fun ρ hρ => by
        obtain ⟨hρS, hρj⟩ := Finset.mem_filter.mp hρ
        have ⟨hζ, hβ, hβ', _⟩ := hS ρ hρS
        have hfloor : ⌊ρ.im⌋ = j := hρj
        refine ⟨hζ, hβ, hβ', abs_le.mpr ⟨?_, ?_⟩⟩
        · have hlow := Int.floor_le ρ.im
          rw [hfloor] at hlow
          linarith
        · have hup := Int.lt_floor_add_one ρ.im
          rw [hfloor] at hup
          linarith)
    simpa only [show (N : ℝ) + 2 + 3 = (N : ℝ) + 5 by ring] using h
  have hcard : (J.card : ℝ) ≤ 210 * log T := by
    have hJ : (J.card : ℤ) = 2 * (N : ℤ) + 1 := by
      dsimp [J]
      rw [Int.card_Icc_of_le _ _ (by omega : -(N : ℤ) ≤ (N : ℤ) + 1)]
      ring
    have he : (J.card : ℝ) = 2 * N + 1 := by exact_mod_cast hJ
    rw [he]
    linarith
  have hlogN : log ((N : ℝ) + 5) ≤ 8 * log T := by
    have hT0 : 0 < T := by linarith
    have h₇ : (128 : ℝ) ≤ T ^ (7 : ℕ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 7
      norm_num at h ⊢
      exact h
    have hn : (N : ℝ) + 5 ≤ T ^ (8 : ℕ) := by
      calc
        _ ≤ 128 * T := by linarith [log_le_self hT0.le]
        _ ≤ T ^ (7 : ℕ) * T := mul_le_mul_of_nonneg_right h₇ hT0.le
        _ = _ := by rw [← pow_succ]
    simpa [Real.log_pow] using (log_le_log (by positivity : 0 < (N : ℝ) + 5) hn)
  change (∑ ρ ∈ S, M ρ) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap M]
  calc
    _ ≤ ∑ _j ∈ J, C * log ((N : ℝ) + 5) := Finset.sum_le_sum hbin
    _ = (J.card : ℝ) * (C * log ((N : ℝ) + 5)) := by simp [nsmul_eq_mul]
    _ ≤ (210 * log T) * (C * (8 * log T)) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hlogN hC)
        (mul_nonneg hC (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])))
        (by linarith)
    _ = _ := by ring

#print axioms huxley_short_height_mass901

end LeanLab.LPZ2007

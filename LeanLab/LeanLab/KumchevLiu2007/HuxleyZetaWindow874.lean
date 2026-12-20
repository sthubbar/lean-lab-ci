import LeanLab.KumchevLiu2007.HuxleyZeroWindow874
import LeanLab.Perelli1996.Decomp582a
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
P0088 page 15. Supply the total zeta zero count and use the explicit
formula, the density estimate and the zero-free region as hypotheses.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Filter Real
open scoped Classical
/-- Davenport chapter 15. Count nontrivial zeta zeros with multiplicity.
Use the modulus one Jensen count on the right half of the strip and
reflect the left half by the functional equation. -/
theorem psc_zeta_zero_count :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (S : Finset ℂ), 2 ≤ T →
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ K * T * Real.log T := by
  obtain ⟨C, hC, htotal⟩ := LeanLab.Perelli1996.Decomp582a.zero_order_total_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T S hT hS
  have hUpper (R : Finset ℂ)
      (hR : ∀ ρ ∈ R, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) :
      (∑ ρ ∈ R, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C * T * Real.log T := by
    have h := htotal 1 T hT (fun _ => R) (fun χ ρ hρ => by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hR ρ hρ)
    have hsingle :
        (∑ ρ ∈ R, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          ∑ χ : DirichletCharacter ℂ 1, ∑ ρ ∈ R, (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using
        (Finset.single_le_sum
          (f := fun χ : DirichletCharacter ℂ 1 =>
            ∑ ρ ∈ R, (analyticOrderNatAt χ.LFunction ρ : ℝ))
          (fun χ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ (1 : DirichletCharacter ℂ 1)))
    exact hsingle.trans (by simpa only [Nat.cast_one, mul_one, one_mul] using h)
  let p (ρ : ℂ) := (1 / 2 : ℝ) ≤ ρ.re
  let L := S.filter (fun ρ => ¬ p ρ)
  let f : ℂ ↪ ℂ := ⟨fun ρ => 1 - ρ, fun _ _ h => sub_right_inj.mp h⟩
  have hright := hUpper (S.filter p) (fun ρ hρ => by
    obtain ⟨hρS, hρp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hzero, _, h1, hT⟩ := hS ρ hρS
    exact ⟨hzero, hρp, h1, hT⟩)
  have hleft := hUpper (L.map f) (fun z hz => by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hρS, hρp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hzero, h0, h1, him⟩ := hS ρ hρS
    change ¬ (1 / 2 : ℝ) ≤ ρ.re at hρp
    change riemannZeta (1 - ρ) = 0 ∧ 1 / 2 ≤ (1 - ρ).re ∧
      (1 - ρ).re < 1 ∧ |(1 - ρ).im| ≤ T
    refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero h0 h1 hzero, ?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using him)
  have hmap : (∑ ρ ∈ L.map f, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      ∑ ρ ∈ L, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨_, h0, h1, _⟩ := hS ρ (Finset.mem_filter.mp hρ).1
    exact_mod_cast LeanLab.PNTPort.ZetaZeros.ord_one_sub h0 h1
  rw [hmap] at hleft
  rw [← Finset.sum_filter_add_sum_filter_not S p (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))]
  exact (add_le_add hright hleft).trans_eq (by ring)

/-- P0088 page 15. The total count supplies the density range below seven
twelfths. A Vinogradov Korobov region gives a gap of power five sixths.
The density estimate and the explicit formula keep their usual hypotheses. -/
theorem psc_leaf_huxley_short_of_zeta_bounds (Z : ℝ → Finset ℂ)
    (hz : ∀ {T : ℝ} {ρ : ℂ}, ρ ∈ Z T →
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hformula : ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Z T, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        K * x * Real.log x ^ 2 / T)
    (hD : ∃ D d : ℝ, 0 < D ∧ ∀ T σ : ℝ, 2 ≤ T → 7 / 12 ≤ σ → σ ≤ 1 →
      (∑ ρ ∈ (Z T).filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          D * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ d)
    (hZF : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3))) :
    type_of% @psc_leaf_huxley_short := by
  let m (ρ : ℂ) := analyticOrderNatAt riemannZeta ρ
  apply psc_leaf_huxley_short_of_zero_bounds Z m (fun _ _ h => (hz h).2.1.le)
  · obtain ⟨c, hc, hZF⟩ := hZF
    let C : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ)
    refine ⟨c / C, 5 / 6, by positivity, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    intro T hTx ρ hρ
    obtain ⟨hρZ, hρ0, hρ1, hρT⟩ := hz hρ
    let L := Real.log x
    let l := Real.log (|ρ.im| + 3)
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hl1 : 1 < l := h3.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg ρ.im]))
    have hl : 0 < l := by linarith
    have hL : 0 < L := Real.log_pos (by linarith)
    have hlog : l ≤ 2 * L := by
      have hsq : |ρ.im| + 3 ≤ x * x := by nlinarith
      have h := Real.log_le_log (by positivity : 0 < |ρ.im| + 3) hsq
      rw [Real.log_mul (by linarith : x ≠ 0) (by linarith : x ≠ 0)] at h
      linarith
    have hloglog : Real.log l ≤ 2 * (2 * L) ^ (1 / 2 : ℝ) := calc
      _ ≤ l ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
        Real.log_le_rpow_div hl.le (by norm_num)
      _ ≤ _ := by
        have h := Real.rpow_le_rpow hl.le hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
    have hden : l ^ (2 / 3 : ℝ) * Real.log l ^ (1 / 3 : ℝ) ≤ C * L ^ (5 / 6 : ℝ) := calc
      _ ≤ (2 * L) ^ (2 / 3 : ℝ) * (2 * (2 * L) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hl.le hlog (by norm_num))
          (Real.rpow_le_rpow (Real.log_nonneg hl1.le) hloglog (by norm_num))
          (Real.rpow_nonneg (Real.log_nonneg hl1.le) _) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (Real.rpow_nonneg (by positivity : 0 ≤ 2 * L) _),
          ← Real.rpow_mul (by positivity : 0 ≤ 2 * L)]
        rw [show (1 / 2 : ℝ) * (1 / 3) = 1 / 6 by norm_num,
          mul_left_comm, ← Real.rpow_add (by positivity : 0 < 2 * L),
          show (2 / 3 : ℝ) + 1 / 6 = 5 / 6 by norm_num,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le]
        dsimp only [C]
        ring
    have hpos : 0 < l ^ (2 / 3 : ℝ) * Real.log l ^ (1 / 3 : ℝ) := by
      have := Real.log_pos hl1
      positivity
    calc
      _ ≤ 1 - c / (l ^ (2 / 3 : ℝ) * Real.log l ^ (1 / 3 : ℝ)) := hZF ρ hρZ hρ0 hρ1
      _ ≤ 1 - c / (C * L ^ (5 / 6 : ℝ)) :=
        sub_le_sub_left (div_le_div_of_nonneg_left hc.le hpos hden) _
      _ = _ := by rw [div_div]
  · obtain ⟨D, d, hDpos, hD⟩ := hD
    obtain ⟨K, hK, hKbound⟩ := psc_zeta_zero_count
    refine ⟨max D K, max d 1, hDpos.trans_le (le_max_left _ _),
      (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _), ?_⟩
    intro T σ hT hσ
    have hT2 : (2 : ℝ) ≤ T := by linarith
    have hlog : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    by_cases hdenseRange : (7 / 12 : ℝ) ≤ σ
    · calc
        _ ≤ D * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ d := hD T σ hT2 hdenseRange hσ.2
        _ = D * Real.log T ^ d * T ^ ((12 / 5) * (1 - σ)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _))
            (by positivity) (hDpos.le.trans (le_max_left _ _))
    · calc
        _ ≤ ∑ ρ ∈ Z T, (m ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
        _ ≤ K * T * Real.log T := hKbound T (Z T) hT2 (fun _ => hz)
        _ = K * Real.log T ^ (1 : ℝ) * T := by rw [Real.rpow_one]; ring
        _ ≤ _ := by
          apply mul_le_mul _ _ (by linarith) (by positivity)
          · exact mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _))
              (by positivity) (hK.le.trans (le_max_right _ _))
          · simpa only [Real.rpow_one] using
              (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T)
                (by linarith : (1 : ℝ) ≤ (12 / 5) * (1 - σ)))
  · obtain ⟨K, hK, hformula⟩ := hformula
    refine ⟨K, hK, fun x T hx hT hTx => ?_⟩
    exact (by simpa only [m, mul_div_assoc] using hformula x T hx hT hTx :
      _ ≤ K * x * Real.log x ^ 2 / T).trans_eq (by ring)

end LeanLab.KumchevLiu2007.Task556a

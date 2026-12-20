/-
Split of the logarithmic-window minor-arc estimate into the character
remainder square-integral estimate, the local mass bound, and the
minor-arc reduction.  The assembly combines the three leaves with the
logarithmic exponent comparisons.
-/
import LeanLab.Perelli1996.SPLIT_theorem1_logarithmic_window

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- The logarithmic window supplies the same two arc parameters as the
power window, with the scale hypothesis `B ≤ D`. -/
private theorem logwin_arc_parameters (F : ℤ[X]) (hF : Admissible F) (D B : ℝ)
    (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      Real.log N ^ B / N ≤ 1 / 2 ∧ 2 ≤ LeanLab.Perelli1996.Decomp88.fareyOrder F N H B := by
  have ht1 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ht1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually
      (Filter.eventually_ge_atTop 16))
  refine ⟨max 3 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N H hN hH
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hb1 := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN2 : N₂ ≤ N :=
    (le_max_right N₁ N₂).trans ((le_max_right 3 (max N₁ N₂)).trans hN)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le B),
    Real.rpow_one, abs_of_pos hN0] at hb1
  refine ⟨(div_le_iff₀ hN0).mpr (by linarith), ?_⟩
  have hkR : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hF.1
  have hk : (0 : ℝ) < F.natDegree := by exact_mod_cast hF.1
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hH0 : 0 < H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog _)
    exact hp.trans_le hH
  have hNthird : (N ^ (1 / (3 * (F.natDegree : ℝ)))) ^ F.natDegree =
      N ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    field_simp
  have hlogfactor : (Real.log N ^ D) ^ F.natDegree * Real.log N ^ (-B / 4) =
      Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1
    ring
  have hDk : 0 ≤ D * (F.natDegree : ℝ) - B / 4 := by
    have hDkk : D ≤ D * (F.natDegree : ℝ) := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hkR)]
    have hBD : B ≤ D * (F.natDegree : ℝ) := hscale.trans hDkk
    linarith
  have hfactor : 1 ≤ Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) :=
    Real.one_le_rpow hlog1 hDk
  have hpow : (N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D) ^ F.natDegree ≤
      H ^ F.natDegree :=
    pow_le_pow_left₀ (by positivity) hH F.natDegree
  have hprod : N ^ (1 / 3 : ℝ) ≤
      N ^ (1 / 3 : ℝ) * Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := by
    have h := mul_le_mul_of_nonneg_left hfactor
      (Real.rpow_nonneg hN0.le (1 / 3 : ℝ))
    simpa using h
  have harg : 16 ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) := by
    calc
      16 ≤ N ^ (1 / 3 : ℝ) := hN₂ N hN2
      _ ≤ N ^ (1 / 3 : ℝ) * Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := hprod
      _ = (N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D) ^ F.natDegree *
          Real.log N ^ (-B / 4) := by rw [mul_pow, hNthird, mul_assoc, hlogfactor]
      _ ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlog.le _)
  unfold LeanLab.Perelli1996.Decomp88.fareyOrder
  have hs : 4 ≤ Real.sqrt (H ^ F.natDegree * Real.log N ^ (-B / 4)) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact harg)
  linarith

/-- The logarithmic secondary order is at least two and its square
reciprocal exceeds sixteen. -/
private theorem logwin_wl_order_bounds (F : ℤ[X]) (hF : Admissible F) (D B : ℝ)
    (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      16 ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) ∧
        2 ≤ fareyOrder F N H B := by
  obtain ⟨N₀, hN₀, hparam⟩ := logwin_arc_parameters F hF D B hD hB hscale
  refine ⟨N₀, hN₀, ?_⟩
  intro N H hN hH
  have hN3 : 3 ≤ N := hN₀.trans hN
  have hN0 : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hH0 : 0 < H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog _)
    exact hp.trans_le hH
  have hQ := (hparam N H hN hH).2
  unfold fareyOrder at hQ ⊢
  have hs : 4 ≤ Real.sqrt (H ^ F.natDegree * Real.log N ^ (-B / 4)) := by
    linarith
  have h16 : (4 : ℝ) ^ 2 ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mp hs
  constructor
  · norm_num at h16 ⊢
    exact h16
  · exact hQ

/-- The reciprocal interval length on a logarithmic window satisfies the
secondary arc threshold directly from `B ≤ D`. -/
private theorem logwin_wl_inv_H (F : ℤ[X]) (hF : Admissible F) (D B : ℝ)
    (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      1 / H ≤ Real.log N ^ (-B / 4) := by
  refine ⟨3, le_rfl, ?_⟩
  intro N H hN hH
  have hN3 : 3 ≤ N := hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hlogD : Real.log N ^ (B / 4) ≤ Real.log N ^ D :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hNa : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) :=
    Real.one_le_rpow hN1 (by positivity)
  have hlogH : Real.log N ^ (B / 4) ≤ H := by
    calc
      Real.log N ^ (B / 4) ≤ Real.log N ^ D := hlogD
      _ = 1 * Real.log N ^ D := (one_mul _).symm
      _ ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
        mul_le_mul_of_nonneg_right hNa (Real.rpow_nonneg hL.le _)
      _ ≤ H := hH
  rw [show -B / 4 = -(B / 4) by ring, Real.rpow_neg hL.le]
  simpa only [one_div] using
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL _) hlogH

/-- Positivity and the unit lower bound for a logarithmic window. -/
private theorem logwin_one_le_of_window (F : ℤ[X]) (D N H : ℝ) (hD : 0 < D)
    (hN : 3 ≤ N)
    (hH : N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H) :
    0 < H ∧ 1 ≤ H := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
    mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)
  have hH0 : 0 < H := hp.trans_le hH
  have hNa : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) :=
    Real.one_le_rpow hN1 (by positivity)
  have hlogpow : 1 ≤ Real.log N ^ D := Real.one_le_rpow hL1 hD.le
  have hprod := mul_le_mul hNa hlogpow zero_le_one (zero_le_one.trans hNa)
  have hHprod : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D := by
    simpa using hprod
  exact ⟨hH0, hHprod.trans hH⟩

/-- Equation 9: the Weyl decay exponent once the three denominator bounds hold. -/
private theorem logwin_wl_weyl_decay (F : ℤ[X]) (hF : Admissible F)
    (hW : Section2.WeylLemma F) (B : ℝ)
    (hD : 0 < B / 8 + (F.natDegree : ℝ) ^ 2 / 2 - 1) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H α : ℝ, N₀ ≤ N →
      1 ≤ H → H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ a : ℤ, ∀ q : ℕ, 0 < q → Nat.Coprime a.natAbs q →
      |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      1 / (q : ℝ) ≤ Real.log N ^ (-B / 4) →
      1 / H ≤ Real.log N ^ (-B / 4) →
      (q : ℝ) / H ^ F.natDegree ≤ Real.log N ^ (-B / 4) →
      ‖Section2.polynomialKernel F N H α‖ ≤ C * H *
        Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * Section2.weylExponent F)) := by
  let D := B / 8 + (F.natDegree : ℝ) ^ 2 / 2 - 1
  let K := Section2.weylExponent F
  have hK : 0 < K := by dsimp [K, Section2.weylExponent]; positivity
  obtain ⟨C, N₀, hC, hN₀, hw⟩ := hW hF D hD
  refine ⟨C * 4 ^ (1 / K), N₀, by positivity, hN₀, ?_⟩
  intro N H α hN hH hHu a q hq hcop happ h1 h2 h3
  have hN3 := hN₀.trans hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hw' := hw N H α hN hH hHu a q hq hcop happ
  have hfour : -2 * D + (F.natDegree : ℝ) ^ 2 - 2 = -B / 4 := by dsimp [D]; ring
  rw [hfour] at hw'
  have hbase : 1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree +
      Real.log N ^ (-B / 4) ≤ 4 * Real.log N ^ (-B / 4) := by linarith
  have hnon : 0 ≤ 1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree +
      Real.log N ^ (-B / 4) := by positivity
  have hroot := Real.rpow_le_rpow hnon hbase (show 0 ≤ 1 / K by positivity)
  calc
    _ ≤ C * H * (4 * Real.log N ^ (-B / 4)) ^ (1 / K) *
      Real.log N ^ ((D + 1) / K) := by
      exact hw'.trans (by gcongr)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hL.le _),
        ← Real.rpow_mul hL.le]
      have hexp : (-B / 4) * (1 / K) + (D + 1) / K =
          -(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * K) := by dsimp [D]; ring
      calc
        _ = (C * 4 ^ (1 / K)) * H *
            (Real.log N ^ ((-B / 4) * (1 / K)) * Real.log N ^ ((D + 1) / K)) := by ring
        _ = _ := by rw [← Real.rpow_add hL, hexp]

/-- The short interval prime mass set is bounded above. -/
private theorem logwin_shortMass_bddAbove' (M : ℕ) (N B Q : ℝ) :
    BddAbove {x | ∃ t : ℝ, x =
      ∫ α in minorArcs N B ∩ Set.Icc t (t + 1 / (4 * Q ^ 2)), ‖primeSum M α‖ ^ 2} := by
  refine ⟨(Real.log 4 + 4) * (M : ℝ) * Real.log ((M : ℝ) + 1), ?_⟩
  rintro x ⟨t, rfl⟩
  have hcont : Continuous (fun α : ℝ => ‖primeSum M α‖ ^ 2) := by
    unfold primeSum Kernel.e
    fun_prop
  calc
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSum M α‖ ^ 2 := by
      apply setIntegral_mono_set hcont.integrableOn_Icc
      · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      · exact Filter.Eventually.of_forall (fun _ h => Set.diff_subset h.1)
    _ ≤ _ := Parseval103.prime_second_moment M

/-- Every window integral is bounded by the short interval prime mass. -/
private theorem logwin_le_shortMass (M : ℕ) (N B Q t : ℝ) :
    (∫ α in minorArcs N B ∩ Set.Icc t (t + 1 / (4 * Q ^ 2)), ‖primeSum M α‖ ^ 2) ≤
      shortMass M N B Q := by
  unfold shortMass
  exact le_csSup (logwin_shortMass_bddAbove' M N B Q) ⟨t, rfl⟩

/-- A finite union of sets carries at most the sum of the set integrals. -/
private theorem logwin_integral_iUnion_finset_le {ι : Type*} (A : ι → Set ℝ) (t : Set ℝ)
    (g : ℝ → ℝ) (hInt : IntegrableOn g t) (hg : ∀ x, 0 ≤ g x)
    (hmeas : ∀ i, MeasurableSet (t ∩ A i)) (s : Finset ι) :
    (∫ x in t ∩ (⋃ i ∈ s, A i), g x) ≤ ∑ i ∈ s, ∫ x in t ∩ A i, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
      have hU : (⋃ i ∈ insert j s, A i) = A j ∪ ⋃ i ∈ s, A i :=
        Finset.set_biUnion_insert j s A
      rw [hU, Finset.sum_insert hj]
      have hinter : t ∩ ⋃ i ∈ s, A i = ⋃ i ∈ s, (t ∩ A i) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        tauto
      have hmeasU : MeasurableSet (t ∩ ⋃ i ∈ s, A i) := by
        rw [hinter]
        exact Finset.measurableSet_biUnion s (fun i _ => hmeas i)
      have hcover : t ∩ (A j ∪ ⋃ i ∈ s, A i) ⊆
          (t ∩ A j) ∪ (t ∩ ⋃ i ∈ s, A i) := by
        rintro x ⟨hxt, hx | hx⟩
        · exact Or.inl ⟨hxt, hx⟩
        · exact Or.inr ⟨hxt, hx⟩
      have hintU : IntegrableOn g (t ∩ ⋃ i ∈ s, A i) := hInt.mono_set Set.inter_subset_left
      calc
        _ ≤ (∫ x in t ∩ A j, g x) + ∫ x in t ∩ ⋃ i ∈ s, A i, g x :=
          Farey103.integral_two_cover g hg (t ∩ (A j ∪ ⋃ i ∈ s, A i)) (t ∩ A j)
            (t ∩ ⋃ i ∈ s, A i) (hmeas j) hmeasU
            (hInt.mono_set Set.inter_subset_left) hintU hcover
        _ ≤ (∫ x in t ∩ A j, g x) + ∑ i ∈ s, ∫ x in t ∩ A i, g x := by
          exact add_le_add le_rfl ih

/-- Equation 9 on the complement of the secondary rational arcs. -/
private theorem logwin_wl_weyl_secondary (F : ℤ[X]) (hF : Admissible F)
    (hW : Section2.WeylLemma F) (D B : ℝ) (hDwin : 0 < D) (hB : 0 < B) (hscale : B ≤ D)
    (hdenom : 0 < B / 8 + (F.natDegree : ℝ) ^ 2 / 2 - 1) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H α : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ (B / 4) →
        ∀ a : ℤ, Nat.Coprime a.natAbs q →
          1 / ((q : ℝ) * (H ^ F.natDegree * Real.log N ^ (-B / 4))) <
            |α - (a : ℝ) / q|) →
      ‖Section2.polynomialKernel F N H α‖ ≤ C * H *
        Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * Section2.weylExponent F)) := by
  obtain ⟨C, NW, hC, hNW, hw⟩ := logwin_wl_weyl_decay F hF hW B hdenom
  obtain ⟨NH, hNH, hh⟩ := logwin_wl_inv_H F hF D B hDwin hB hscale
  obtain ⟨NG, hNG, hg⟩ := logwin_wl_order_bounds F hF D B hDwin hB hscale
  refine ⟨C, NW + NH + NG + 3, hC, by linarith, ?_⟩
  intro N H α hN hH hHu hminor
  have hNW' : NW ≤ N := by linarith
  have hNH' : NH ≤ N := by linarith
  have hNG' : NG ≤ N := by linarith
  have hN3 : 3 ≤ N := hNW.trans hNW'
  obtain ⟨hH0, hH1⟩ := logwin_one_le_of_window F D N H hDwin hN3 hH
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  let Q := H ^ F.natDegree * Real.log N ^ (-B / 4)
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  have hQ1 : 1 ≤ Q := by
    have h16 := (hg N H hNG' hH).1
    dsimp [Q]
    linarith
  obtain ⟨q, hq, hqQ, a, hcop, happ⟩ := Farey103.dirichlet_real_order α Q hQ1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : ¬ (q : ℝ) ≤ Real.log N ^ (B / 4) := by
    intro hbad
    exact (not_lt_of_ge happ.le) (hminor q hq hbad a hcop)
  have hqLarge : Real.log N ^ (B / 4) ≤ q := (lt_of_not_ge hsmall).le
  have happ' : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happ.le.trans ?_
    apply one_div_le_one_div_of_le (sq_pos_of_pos hq0)
    nlinarith
  apply hw N H α hNW' hH1 hHu a q hq hcop happ'
  · rw [show -B / 4 = -(B / 4) by ring, Real.rpow_neg hL.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL _) hqLarge
  · exact hh N H hNH' hH
  · exact (div_le_iff₀ (pow_pos hH0 _)).mpr (by simpa [Q, mul_comm] using hqQ)

set_option maxHeartbeats 1600000 in
/-- LEAF. Pages 482 and 483 equations 9 through 12.
The Weyl input bounds the complement of the secondary arcs.
At most L to the B over two short intervals cover the secondary arcs. -/
private theorem logwin_leaf_weyl_localization (F : ℤ[X]) (hF : Admissible F)
    (hW : Section2.WeylLemma F) (c : ℝ) (hc : 0 < c)
    (D B : ℝ) (hDwin : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ ξ ∈ minorArcs N B,
      kernelMoment F ⌊c * N⌋₊ N H B ξ ≤
        C * H * Real.log N ^ (B / 2) *
          shortMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        C * H * N * Real.log N ^
          (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) := by
  classical
  obtain ⟨C₁, N₁, hC₁, hN₁, hmom⟩ := Parseval103.prime_second_moment_scaled c hc
  obtain ⟨NO, hNO, hord⟩ := logwin_wl_order_bounds F hF D B hDwin hB hscale
  have hexp0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  by_cases hD : 0 < B / 8 + (F.natDegree : ℝ) ^ 2 / 2 - 1
  · obtain ⟨C₂, N₂, hC₂, hN₂, hdecay⟩ := logwin_wl_weyl_secondary F hF hW D B hDwin hB hscale hD
    refine ⟨max 512 (max (2 * C₁) (C₁ * C₂)), N₁ + (N₂ + (NO + (Real.exp 1 + 3))),
      by positivity, by linarith, ?_⟩
    intro N H hN hH hHu ξ hξ
    have hN1le : N₁ ≤ N := by linarith
    have hN2le : N₂ ≤ N := by linarith
    have hNOle : NO ≤ N := by linarith
    have hNexp : Real.exp 1 ≤ N := by linarith
    have hN3 : 3 ≤ N := hN₁.trans hN1le
    obtain ⟨hH0, hH1⟩ := logwin_one_le_of_window F D N H hDwin hN3 hH
    have hN0 : 0 < N := by linarith
    have hNgt1 : 1 ≤ N := by linarith
    have hL : 0 < Real.log N := Real.log_pos (by linarith)
    have hL1 : 1 ≤ Real.log N := by
      have h := Real.log_le_log (Real.exp_pos 1) hNexp
      simpa using h
    have hξb : |ξ| ≤ 1 := by
      have h := Set.diff_subset hξ
      rw [abs_le]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    set Q : ℝ := fareyOrder F N H B with hQ
    set Qbar : ℝ := H ^ F.natDegree * Real.log N ^ (-B / 4) with hQbar
    obtain ⟨hQbar16, hQ2⟩ := hord N H hNOle hH
    have hQbar0 : 0 < Qbar := by rw [hQbar]; positivity
    have hQ0 : 0 < Q := by linarith
    have hQsq : 4 * Q ^ 2 = Qbar := by
      rw [hQ, hQbar]
      unfold fareyOrder
      have hpos : 0 < H ^ F.natDegree * Real.log N ^ (-B / 4) := by positivity
      rw [div_pow, Real.sq_sqrt hpos.le]
      ring
    have hquarter : 1 / (4 * Q ^ 2) = 1 / Qbar := by rw [hQsq]
    let Qlim : ℕ := ⌈Real.log N ^ (B / 4)⌉₊
    let Arc : ℕ × ℕ → Set ℝ := fun p =>
      Set.Icc (((p.2 : ℝ) - 3 * (Qlim : ℝ)) / (p.1 : ℝ) + ξ - 1 / ((p.1 : ℝ) * Qbar))
        (((p.2 : ℝ) - 3 * (Qlim : ℝ)) / (p.1 : ℝ) + ξ + 1 / ((p.1 : ℝ) * Qbar))
    let T : Finset (ℕ × ℕ) := (Finset.Icc 1 Qlim) ×ˢ Finset.range (6 * Qlim + 1)
    let Sec : Set ℝ := ⋃ p ∈ T, Arc p
    let g : ℝ → ℝ := fun α => ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 *
      ‖Section2.polynomialKernel F N H (α - ξ)‖
    have hcontS : Continuous (fun α : ℝ => ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) := by
      unfold primeSum Kernel.e
      fun_prop
    have hcontK : Continuous (fun α : ℝ => ‖Section2.polynomialKernel F N H (α - ξ)‖) := by
      unfold Section2.polynomialKernel Kernel.e
      fun_prop
    have hcontg : Continuous g := hcontS.mul hcontK
    have hmajor : MeasurableSet (majorArcs N B) := by unfold majorArcs; measurability
    have hminorMeas : MeasurableSet (minorArcs N B) := measurableSet_Icc.diff hmajor
    have hIntg : IntegrableOn g (minorArcs N B) := hcontg.integrableOn_Icc.mono_set Set.diff_subset
    have hg_nonneg : ∀ α : ℝ, 0 ≤ g α := fun α => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hKle : ∀ α : ℝ, ‖Section2.polynomialKernel F N H (α - ξ)‖ ≤ H + 1 := by
      intro α
      have hcard := card_win_le F hN0.le hH0.le
      calc ‖Section2.polynomialKernel F N H (α - ξ)‖
          = ‖∑ n ∈ win F N H, Kernel.e ((Fv F n : ℝ) * (α - ξ))‖ := rfl
        _ ≤ ∑ n ∈ win F N H, ‖Kernel.e ((Fv F n : ℝ) * (α - ξ))‖ := norm_sum_le _ _
        _ = ((win F N H).card : ℝ) := by simp [Kernel.e, Complex.norm_exp]
        _ ≤ H + 1 := hcard
    have hminorSq : (∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) ≤
        C₁ * N * Real.log N := by
      refine le_trans ?_ (hmom N hN1le)
      apply setIntegral_mono_set hcontS.integrableOn_Icc
      · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      · exact Filter.Eventually.of_forall (fun _ h => Set.diff_subset h)
    have harc_le : ∀ p ∈ T,
        (∫ α in minorArcs N B ∩ Arc p, g α) ≤ 8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q := by
      rintro ⟨q, j⟩ hp
      obtain ⟨hpq, hpj⟩ := Finset.mem_product.mp hp
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hpq).1
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      set x0 : ℝ := ((j : ℝ) - 3 * (Qlim : ℝ)) / (q : ℝ) + ξ with hx0
      have hstep1 : (∫ α in minorArcs N B ∩ Arc (q, j), g α) ≤
          (H + 1) * ∫ α in minorArcs N B ∩ Arc (q, j), ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by
        calc (∫ α in minorArcs N B ∩ Arc (q, j), g α)
            ≤ ∫ α in minorArcs N B ∩ Arc (q, j),
                (H + 1) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by
              apply integral_mono
              · exact hIntg.mono_set Set.inter_subset_left
              · exact (continuous_const.mul hcontS).integrableOn_Icc.mono_set
                  (Set.inter_subset_left.trans Set.diff_subset)
              · intro α
                dsimp only [g]
                calc ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * ‖Section2.polynomialKernel F N H (α - ξ)‖
                    ≤ ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * (H + 1) :=
                      mul_le_mul_of_nonneg_left (hKle α) (sq_nonneg _)
                  _ = (H + 1) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by ring
          _ = (H + 1) * ∫ α in minorArcs N B ∩ Arc (q, j), ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 :=
              integral_const_mul _ _
      have hrle : 1 / ((q : ℝ) * Qbar) ≤ 1 / (4 * Q ^ 2) := by
        rw [hquarter]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [hqR, hQbar16]
      have hsub : Arc (q, j) ⊆ Set.Icc (x0 - 1 / (4 * Q ^ 2)) (x0 + 1 / (4 * Q ^ 2)) := by
        intro α hα
        have hα' : ((j : ℝ) - 3 * (Qlim : ℝ)) / (q : ℝ) + ξ - 1 / ((q : ℝ) * Qbar) ≤ α ∧
            α ≤ ((j : ℝ) - 3 * (Qlim : ℝ)) / (q : ℝ) + ξ + 1 / ((q : ℝ) * Qbar) := hα
        rw [hx0]
        constructor <;> linarith [hα'.1, hα'.2, hrle]
      have hcover : minorArcs N B ∩ Arc (q, j) ⊆
          (minorArcs N B ∩ Set.Icc (x0 - 1 / (4 * Q ^ 2)) x0) ∪
            (minorArcs N B ∩ Set.Icc x0 (x0 + 1 / (4 * Q ^ 2))) := by
        rintro α ⟨hαm, hαA⟩
        have h := hsub hαA
        by_cases hle : α ≤ x0
        · exact Or.inl ⟨hαm, h.1, hle⟩
        · exact Or.inr ⟨hαm, le_of_lt (not_le.mp hle), h.2⟩
      have hmeasu : MeasurableSet (minorArcs N B ∩ Set.Icc (x0 - 1 / (4 * Q ^ 2)) x0) :=
        hminorMeas.inter measurableSet_Icc
      have hmeasv : MeasurableSet (minorArcs N B ∩ Set.Icc x0 (x0 + 1 / (4 * Q ^ 2))) :=
        hminorMeas.inter measurableSet_Icc
      have hintS : IntegrableOn (fun α : ℝ => ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) (minorArcs N B) :=
        hcontS.integrableOn_Icc.mono_set Set.diff_subset
      have htwo := Farey103.integral_two_cover (fun α : ℝ => ‖primeSum ⌊c * N⌋₊ α‖ ^ 2)
        (fun _ => sq_nonneg _) (minorArcs N B ∩ Arc (q, j))
        (minorArcs N B ∩ Set.Icc (x0 - 1 / (4 * Q ^ 2)) x0)
        (minorArcs N B ∩ Set.Icc x0 (x0 + 1 / (4 * Q ^ 2))) hmeasu hmeasv
        (hintS.mono_set Set.inter_subset_left) (hintS.mono_set Set.inter_subset_left) hcover
      have hw1 : (∫ α in minorArcs N B ∩ Set.Icc (x0 - 1 / (4 * Q ^ 2)) x0,
          ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) ≤ shortMass ⌊c * N⌋₊ N B Q := by
        have h := logwin_le_shortMass ⌊c * N⌋₊ N B Q (x0 - 1 / (4 * Q ^ 2))
        rwa [show x0 - 1 / (4 * Q ^ 2) + 1 / (4 * Q ^ 2) = x0 by ring] at h
      have hw2 : (∫ α in minorArcs N B ∩ Set.Icc x0 (x0 + 1 / (4 * Q ^ 2)),
          ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) ≤ shortMass ⌊c * N⌋₊ N B Q :=
        logwin_le_shortMass ⌊c * N⌋₊ N B Q x0
      have hstep2 : (∫ α in minorArcs N B ∩ Arc (q, j), ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) ≤
          2 * shortMass ⌊c * N⌋₊ N B Q := by
        calc _ ≤ (∫ α in minorArcs N B ∩ Set.Icc (x0 - 1 / (4 * Q ^ 2)) x0,
              ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) +
              ∫ α in minorArcs N B ∩ Set.Icc x0 (x0 + 1 / (4 * Q ^ 2)),
                ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := htwo
          _ ≤ shortMass ⌊c * N⌋₊ N B Q + shortMass ⌊c * N⌋₊ N B Q := add_le_add hw1 hw2
          _ = 2 * shortMass ⌊c * N⌋₊ N B Q := by ring
      have hs0 : 0 ≤ shortMass ⌊c * N⌋₊ N B Q := shortMass_nonneg _ _ _ _
      calc (∫ α in minorArcs N B ∩ Arc (q, j), g α)
          ≤ (H + 1) * ∫ α in minorArcs N B ∩ Arc (q, j), ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := hstep1
        _ ≤ (H + 1) * (2 * shortMass ⌊c * N⌋₊ N B Q) :=
            mul_le_mul_of_nonneg_left hstep2 (by linarith : (0 : ℝ) ≤ H + 1)
        _ ≤ 8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q := by nlinarith [hs0]
    have hSecMeas : ∀ p : ℕ × ℕ, MeasurableSet (minorArcs N B ∩ Arc p) :=
      fun p => hminorMeas.inter measurableSet_Icc
    have hsum_le : (∫ α in minorArcs N B ∩ Sec, g α) ≤
        ∑ p ∈ T, ∫ α in minorArcs N B ∩ Arc p, g α :=
      logwin_integral_iUnion_finset_le Arc (minorArcs N B) g hIntg hg_nonneg hSecMeas T
    have hQlimR : (Qlim : ℝ) ≤ 2 * Real.log N ^ (B / 4) := by
      have h2 : (Qlim : ℝ) ≤ Real.log N ^ (B / 4) + 1 := by
        have hp : (0 : ℝ) ≤ Real.log N ^ (B / 4) := (Real.rpow_pos_of_pos hL _).le
        have h := Nat.ceil_lt_add_one hp
        simp only [Qlim]
        exact h.le
      have h1 : (1 : ℝ) ≤ Real.log N ^ (B / 4) := Real.one_le_rpow hL1 (by positivity)
      linarith
    have hQlim1 : 1 ≤ Qlim := by
      have h2 : 0 < Real.log N ^ (B / 4) := Real.rpow_pos_of_pos hL _
      have hpos : 0 < Qlim := by
        simp only [Qlim]
        exact Nat.ceil_pos.mpr h2
      omega
    have hcardT : (T.card : ℝ) ≤ 28 * Real.log N ^ (B / 2) := by
      have hcardN : (Finset.Icc 1 Qlim).card ≤ Qlim := by
        rw [Nat.card_Icc]
        omega
      have hcardj : (Finset.range (6 * Qlim + 1)).card ≤ 7 * Qlim := by
        rw [Finset.card_range]
        omega
      have hcardT' : T.card ≤ Qlim * (7 * Qlim) := by
        have hc : T.card = (Finset.Icc 1 Qlim).card * (Finset.range (6 * Qlim + 1)).card := by
          simp only [T, Finset.card_product]
        rw [hc]
        exact Nat.mul_le_mul hcardN hcardj
      have hsq : Real.log N ^ (B / 2) = Real.log N ^ (B / 4) * Real.log N ^ (B / 4) := by
        rw [← Real.rpow_add hL]
        congr 1
        ring
      have hcast : ((Qlim * (7 * Qlim) : ℕ) : ℝ) = 7 * (Qlim : ℝ) * (Qlim : ℝ) := by
        push_cast
        ring
      have hstep1 : (T.card : ℝ) ≤ 7 * (Qlim : ℝ) * (Qlim : ℝ) := by
        rw [← hcast]
        exact_mod_cast hcardT'
      have hstep2 : 7 * (Qlim : ℝ) * (Qlim : ℝ) ≤ 7 * (2 * Real.log N ^ (B / 4)) *
          (2 * Real.log N ^ (B / 4)) := by
        have h0 : (0 : ℝ) ≤ (Qlim : ℝ) := Nat.cast_nonneg Qlim
        apply mul_le_mul
        · nlinarith
        · exact hQlimR
        · exact h0
        · positivity
      calc (T.card : ℝ) ≤ 7 * (Qlim : ℝ) * (Qlim : ℝ) := hstep1
        _ ≤ 7 * (2 * Real.log N ^ (B / 4)) * (2 * Real.log N ^ (B / 4)) := hstep2
        _ = 28 * Real.log N ^ (B / 2) := by rw [hsq]; ring
    have hTsum : ∑ p ∈ T, (∫ α in minorArcs N B ∩ Arc p, g α) ≤
        512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q := by
      have hs0 : 0 ≤ shortMass ⌊c * N⌋₊ N B Q := shortMass_nonneg _ _ _ _
      have hL2 : 0 < Real.log N ^ (B / 2) := Real.rpow_pos_of_pos hL _
      have hstep : ∑ p ∈ T, (∫ α in minorArcs N B ∩ Arc p, g α) ≤
          ∑ p ∈ T, (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) := Finset.sum_le_sum harc_le
      have hconst : ∑ p ∈ T, (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) =
          (T.card : ℝ) * (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst] at hstep
      have hmono : (T.card : ℝ) * (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) ≤
          (28 * Real.log N ^ (B / 2)) * (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) := by
        apply mul_le_mul_of_nonneg_right hcardT
        have hsa := shortMass_nonneg ⌊c * N⌋₊ N B Q
        have hsb : (0 : ℝ) ≤ 8 * (H + 1) := by linarith
        exact mul_nonneg hsb hsa
      have hfin : (28 * Real.log N ^ (B / 2)) * (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) ≤
          512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q := by
        have hH2 : H + 1 ≤ 2 * H := by linarith
        have e1 : (28 * Real.log N ^ (B / 2)) * (8 * (H + 1) * shortMass ⌊c * N⌋₊ N B Q) =
            224 * Real.log N ^ (B / 2) * (H + 1) * shortMass ⌊c * N⌋₊ N B Q := by ring
        rw [e1]
        have hLH : 0 ≤ Real.log N ^ (B / 2) * (H + 1) * shortMass ⌊c * N⌋₊ N B Q := by
          have hsa := shortMass_nonneg ⌊c * N⌋₊ N B Q
          have hsb : (0 : ℝ) ≤ Real.log N ^ (B / 2) * (H + 1) := by positivity
          exact mul_nonneg hsb hsa
        have hLH2 : Real.log N ^ (B / 2) * (H + 1) * shortMass ⌊c * N⌋₊ N B Q ≤
            Real.log N ^ (B / 2) * (2 * H) * shortMass ⌊c * N⌋₊ N B Q := by
          apply mul_le_mul_of_nonneg_right _ hs0
          apply mul_le_mul_of_nonneg_left hH2 hL2.le
        nlinarith [hLH, hLH2]
      exact hstep.trans (hmono.trans hfin)
    have hmeasSec : MeasurableSet Sec := by
      simp only [Sec]
      exact Finset.measurableSet_biUnion T (fun p _ => measurableSet_Icc)
    have hT_le : (∫ α in minorArcs N B \ Sec, g α) ≤
        C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
          (8 * Section2.weylExponent F)) * (C₁ * N * Real.log N) := by
      have hhyp : ∀ α ∈ minorArcs N B \ Sec, ∀ q : ℕ, 0 < q →
          (q : ℝ) ≤ Real.log N ^ (B / 4) → ∀ a : ℤ, Nat.Coprime a.natAbs q →
          1 / ((q : ℝ) * Qbar) < |(α - ξ) - (a : ℝ) / q| := by
        intro α hα q hq hqq a hcop
        by_contra hcon
        push Not at hcon
        have hαI : α ∈ Set.Icc (0 : ℝ) 1 := Set.diff_subset hα.1
        have hqQlim : q ≤ Qlim := by
          have h1 : (q : ℝ) ≤ (⌈Real.log N ^ (B / 4)⌉₊ : ℝ) := hqq.trans (Nat.le_ceil _)
          have h2 : (q : ℝ) ≤ (Qlim : ℝ) := by
            simp only [Qlim]
            exact h1
          exact_mod_cast h2
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
        have hprod : 1 ≤ (q : ℝ) * Qbar := by nlinarith [hqR, hQbar16]
        have hsmall : 1 / ((q : ℝ) * Qbar) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hprod
        have hβ : |α - ξ| ≤ 2 := by
          have h1 : |α| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [hαI.1], by linarith [hαI.2]⟩
          calc |α - ξ| ≤ |α| + |ξ| := abs_sub α ξ
            _ ≤ 2 := by linarith [h1, hξb]
        have hbound : |(a : ℝ) / q| ≤ |α - ξ| + 1 / ((q : ℝ) * Qbar) := by
          have h2 : |(a : ℝ) / q| ≤ |(a : ℝ) / q - (α - ξ)| + |α - ξ| := by
            have h := abs_add_le ((a : ℝ) / q - (α - ξ)) (α - ξ)
            rwa [show ((a : ℝ) / q - (α - ξ)) + (α - ξ) = (a : ℝ) / q by ring] at h
          have h3 : |(a : ℝ) / q - (α - ξ)| = |(α - ξ) - (a : ℝ) / q| := abs_sub_comm _ _
          linarith [h2, h3, hcon]
        have habs : |(a : ℝ)| ≤ 3 * (Qlim : ℝ) := by
          have hmul : |(a : ℝ) / q| * (q : ℝ) = |(a : ℝ)| := by
            rw [abs_div, abs_of_pos hqpos]
            field_simp
          have h1 : |(a : ℝ) / q| * (q : ℝ) ≤ (|α - ξ| + 1 / ((q : ℝ) * Qbar)) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right hbound hqpos.le
          rw [hmul] at h1
          have h2 : |α - ξ| + 1 / ((q : ℝ) * Qbar) ≤ 3 := by linarith
          have h3 : (|α - ξ| + 1 / ((q : ℝ) * Qbar)) * (q : ℝ) ≤ 3 * (q : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hqpos.le
          have h4 : (q : ℝ) ≤ (Qlim : ℝ) := by exact_mod_cast hqQlim
          linarith
        have hlow : -(3 * (Qlim : ℝ)) ≤ (a : ℝ) := (abs_le.mp habs).1
        have hhigh : (a : ℝ) ≤ 3 * (Qlim : ℝ) := (abs_le.mp habs).2
        have hnonneg : (0 : ℤ) ≤ a + 3 * (Qlim : ℤ) := by
          have hh : (-(3 * (Qlim : ℤ))) ≤ a := by exact_mod_cast hlow
          linarith
        have htop : a + 3 * (Qlim : ℤ) ≤ 6 * (Qlim : ℤ) := by
          have hh : a ≤ 3 * (Qlim : ℤ) := by exact_mod_cast hhigh
          linarith
        have hcast : (((a + 3 * (Qlim : ℤ)).toNat : ℤ)) = a + 3 * (Qlim : ℤ) :=
          Int.toNat_of_nonneg hnonneg
        have hlt : (a + 3 * (Qlim : ℤ)).toNat < 6 * Qlim + 1 := by
          have h1 : ((a + 3 * (Qlim : ℤ)).toNat : ℤ) ≤ 6 * (Qlim : ℤ) := by
            rw [hcast]
            exact htop
          have h2 : (a + 3 * (Qlim : ℤ)).toNat ≤ 6 * Qlim := by exact_mod_cast h1
          omega
        have hmem : (q, (a + 3 * (Qlim : ℤ)).toNat) ∈ T := by
          simp only [T, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          exact ⟨⟨hq, hqQlim⟩, hlt⟩
        have harc_eq : ((a + 3 * (Qlim : ℤ)).toNat : ℝ) - 3 * (Qlim : ℝ) = (a : ℝ) := by
          have h1 : ((((a + 3 * (Qlim : ℤ)).toNat : ℤ)) : ℝ) = ((a + 3 * (Qlim : ℤ) : ℤ) : ℝ) := by
            rw [hcast]
          push_cast at h1
          linarith
        have hmemArc : α ∈ Arc (q, (a + 3 * (Qlim : ℤ)).toNat) := by
          have e : ((a + 3 * (Qlim : ℤ)).toNat : ℝ) - 3 * (Qlim : ℝ) = (a : ℝ) := harc_eq
          simp only [Arc, e, Set.mem_Icc]
          rw [abs_le] at hcon
          constructor <;> linarith [hcon.1, hcon.2]
        have hmemSec : α ∈ Sec := by
          simp only [Sec]
          exact Set.mem_iUnion.mpr ⟨(q, (a + 3 * (Qlim : ℤ)).toNat),
            Set.mem_iUnion.mpr ⟨hmem, hmemArc⟩⟩
        exact hα.2 hmemSec
      have hpoint : ∀ α ∈ minorArcs N B \ Sec,
          ‖Section2.polynomialKernel F N H (α - ξ)‖ ≤
            C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
              (8 * Section2.weylExponent F)) := by
        intro α hα
        refine hdecay N H (α - ξ) hN2le hH hHu ?_
        intro q hq hqq a hcop
        have h := hhyp α hα q hq hqq a hcop
        rwa [← hQbar]
      have hcontW : Continuous (fun α : ℝ =>
          (C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
            (8 * Section2.weylExponent F))) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) :=
        continuous_const.mul hcontS
      have hce : (0 : ℝ) ≤ C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
          (8 * Section2.weylExponent F)) := by positivity
      calc (∫ α in minorArcs N B \ Sec, g α)
          ≤ ∫ α in minorArcs N B \ Sec, (C₂ * H * Real.log N ^
              (-(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * Section2.weylExponent F))) *
                ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by
            apply integral_mono_ae
            · exact hIntg.mono_set Set.diff_subset
            · exact hcontW.integrableOn_Icc.mono_set (Set.diff_subset.trans Set.diff_subset)
            · filter_upwards [ae_restrict_mem (hminorMeas.diff hmeasSec)] with α hα
              dsimp only [g]
              calc ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * ‖Section2.polynomialKernel F N H (α - ξ)‖
                  ≤ ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * (C₂ * H * Real.log N ^
                      (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
                        (8 * Section2.weylExponent F))) :=
                    mul_le_mul_of_nonneg_left (hpoint α hα) (sq_nonneg _)
                _ = (C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
                      (8 * Section2.weylExponent F))) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by ring
        _ = (C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
              (8 * Section2.weylExponent F))) * ∫ α in minorArcs N B \ Sec,
                ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := integral_const_mul _ _
        _ ≤ (C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
              (8 * Section2.weylExponent F))) * (C₁ * N * Real.log N) := by
            apply mul_le_mul_of_nonneg_left _ hce
            calc (∫ α in minorArcs N B \ Sec, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2)
                ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 :=
                  setIntegral_mono_set hcontS.integrableOn_Icc
                    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
                    (Filter.Eventually.of_forall (fun _ h => Set.diff_subset h.1))
              _ ≤ C₁ * N * Real.log N := hmom N hN1le
    have hsplit : (∫ α in minorArcs N B, g α) =
        (∫ α in minorArcs N B ∩ Sec, g α) + ∫ α in minorArcs N B \ Sec, g α := by
      have hunion : (minorArcs N B ∩ Sec) ∪ (minorArcs N B \ Sec) = minorArcs N B := by
        ext α
        constructor
        · rintro (h | h)
          · exact h.1
          · exact h.1
        · intro h
          by_cases hs : α ∈ Sec
          · exact Or.inl ⟨h, hs⟩
          · exact Or.inr ⟨h, hs⟩
      have hdisj : Disjoint (minorArcs N B ∩ Sec) (minorArcs N B \ Sec) := by
        rw [Set.disjoint_left]
        rintro α ⟨-, hs⟩ ⟨-, hns⟩
        exact hns hs
      have h := setIntegral_union hdisj (hminorMeas.diff hmeasSec)
        (hIntg.mono_set Set.inter_subset_left) (hIntg.mono_set Set.diff_subset)
      rwa [hunion] at h
    have hexp : -(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * Section2.weylExponent F) + 1 =
        -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
          (8 * Section2.weylExponent F) - 1 := by
      have hK : Section2.weylExponent F ≠ 0 := by
        unfold Section2.weylExponent
        positivity
      field_simp
      ring
    have hW : Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
        (8 * Section2.weylExponent F)) * Real.log N =
        Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
          (8 * Section2.weylExponent F) + 1) := by
      have h := Real.rpow_add hL
        (-(B - 4 * (F.natDegree : ℝ) ^ 2) / (8 * Section2.weylExponent F)) 1
      simp only [Real.rpow_one] at h
      exact h.symm
    have hshort0 : 0 ≤ shortMass ⌊c * N⌋₊ N B Q := shortMass_nonneg _ _ _ _
    have hLB : 0 ≤ Real.log N ^ (B / 2) := (Real.rpow_pos_of_pos hL _).le
    have hLE : 0 ≤ Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
        16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) :=
      (Real.rpow_pos_of_pos hL _).le
    have hsecond : C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
        (8 * Section2.weylExponent F)) * (C₁ * N * Real.log N) =
        C₁ * C₂ * H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
          16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by
      have e1 : C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
          (8 * Section2.weylExponent F)) * (C₁ * N * Real.log N) =
          C₁ * C₂ * H * N * (Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
            (8 * Section2.weylExponent F)) * Real.log N) := by ring
      rw [e1, hW, hexp]
    have hterm1 : 512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q ≤
        max 512 (max (2 * C₁) (C₁ * C₂)) * H * Real.log N ^ (B / 2) *
          shortMass ⌊c * N⌋₊ N B Q := by
      have h512 : (512 : ℝ) ≤ max 512 (max (2 * C₁) (C₁ * C₂)) := le_max_left _ _
      have h0 : 0 ≤ H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q := by
        have hsa := shortMass_nonneg ⌊c * N⌋₊ N B Q
        have hsb : (0 : ℝ) ≤ H * Real.log N ^ (B / 2) := by positivity
        exact mul_nonneg hsb hsa
      calc 512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q =
          512 * (H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q) := by ring
        _ ≤ max 512 (max (2 * C₁) (C₁ * C₂)) *
              (H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q) :=
            mul_le_mul_of_nonneg_right h512 h0
        _ = _ := by ring
    have hterm2 : C₁ * C₂ * H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
        16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) ≤
        max 512 (max (2 * C₁) (C₁ * C₂)) * H * N *
          Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
            16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by
      have hcc : C₁ * C₂ ≤ max 512 (max (2 * C₁) (C₁ * C₂)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h0 : 0 ≤ H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
          16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by positivity
      calc C₁ * C₂ * H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
            16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) =
          (C₁ * C₂) * (H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
            16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1)) := by ring
        _ ≤ max 512 (max (2 * C₁) (C₁ * C₂)) * (H * N * Real.log N ^
            (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F) - 1)) := mul_le_mul_of_nonneg_right hcc h0
        _ = _ := by ring
    calc kernelMoment F ⌊c * N⌋₊ N H B ξ
        = ∫ α in minorArcs N B, g α := rfl
      _ = (∫ α in minorArcs N B ∩ Sec, g α) + ∫ α in minorArcs N B \ Sec, g α := hsplit
      _ ≤ 512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q +
          C₂ * H * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2) /
            (8 * Section2.weylExponent F)) * (C₁ * N * Real.log N) :=
          add_le_add (hsum_le.trans hTsum) hT_le
      _ = 512 * H * Real.log N ^ (B / 2) * shortMass ⌊c * N⌋₊ N B Q +
          C₁ * C₂ * H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
            16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by
          rw [hsecond]
      _ ≤ max 512 (max (2 * C₁) (C₁ * C₂)) * H * Real.log N ^ (B / 2) *
            shortMass ⌊c * N⌋₊ N B Q +
          max 512 (max (2 * C₁) (C₁ * C₂)) * H * N *
            Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F) - 1) := add_le_add hterm1 hterm2
  · refine ⟨2 * C₁ + 1, N₁ + (Real.exp 1 + 3), by positivity, by linarith, ?_⟩
    intro N H hN hH hHu ξ hξ
    have hN1le : N₁ ≤ N := by linarith
    have hNexp : Real.exp 1 ≤ N := by linarith
    have hN3 : 3 ≤ N := hN₁.trans hN1le
    obtain ⟨hH0, hH1⟩ := logwin_one_le_of_window F D N H hDwin hN3 hH
    have hN0 : 0 < N := by linarith
    have hNgt1 : 1 ≤ N := by linarith
    have hL : 0 < Real.log N := Real.log_pos (by linarith)
    have hL1 : 1 ≤ Real.log N := by
      have h := Real.log_le_log (Real.exp_pos 1) hNexp
      simpa using h
    have hKpos : 0 < Section2.weylExponent F := by
      unfold Section2.weylExponent
      positivity
    have hBle : B ≤ 4 * (F.natDegree : ℝ) ^ 2 := by
      have hle : B / 8 + (F.natDegree : ℝ) ^ 2 / 2 - 1 ≤ 0 := not_lt.mp hD
      have hk : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hF.1
      nlinarith
    have hpow1 : 1 ≤ -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
        (8 * Section2.weylExponent F) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith [hBle, hKpos]
    have hKle : ∀ α : ℝ, ‖Section2.polynomialKernel F N H (α - ξ)‖ ≤ H + 1 := by
      intro α
      have hcard := card_win_le F hN0.le hH0.le
      calc ‖Section2.polynomialKernel F N H (α - ξ)‖
          = ‖∑ n ∈ win F N H, Kernel.e ((Fv F n : ℝ) * (α - ξ))‖ := rfl
        _ ≤ ∑ n ∈ win F N H, ‖Kernel.e ((Fv F n : ℝ) * (α - ξ))‖ := norm_sum_le _ _
        _ = ((win F N H).card : ℝ) := by simp [Kernel.e, Complex.norm_exp]
        _ ≤ H + 1 := hcard
    have hcontS : Continuous (fun α : ℝ => ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) := by
      unfold primeSum Kernel.e
      fun_prop
    have hcontK : Continuous (fun α : ℝ => ‖Section2.polynomialKernel F N H (α - ξ)‖) := by
      unfold Section2.polynomialKernel Kernel.e
      fun_prop
    have hminorSq : (∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2) ≤
        C₁ * N * Real.log N := by
      refine le_trans ?_ (hmom N hN1le)
      apply setIntegral_mono_set hcontS.integrableOn_Icc
      · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
      · exact Filter.Eventually.of_forall (fun _ h => Set.diff_subset h)
    have hstep : (∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 *
        ‖Section2.polynomialKernel F N H (α - ξ)‖) ≤
        (H + 1) * ∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by
      calc _ ≤ ∫ α in minorArcs N B, (H + 1) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by
            apply integral_mono
            · exact (hcontS.mul hcontK).integrableOn_Icc.mono_set Set.diff_subset
            · exact (continuous_const.mul hcontS).integrableOn_Icc.mono_set Set.diff_subset
            · intro α
              calc ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * ‖Section2.polynomialKernel F N H (α - ξ)‖
                  ≤ ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 * (H + 1) :=
                    mul_le_mul_of_nonneg_left (hKle α) (sq_nonneg _)
                _ = (H + 1) * ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := by ring
        _ = (H + 1) * ∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 :=
            integral_const_mul _ _
    have hpow : Real.log N ≤ Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
        16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1 hpow1
      simpa using h
    have hcoef : C₁ * (H + 1) * N ≤ (2 * C₁ + 1) * H * N := by
      have h1 : C₁ * (H + 1) * N = C₁ * H * N + C₁ * N := by ring
      have hcN : 0 ≤ C₁ * N := mul_nonneg hC₁.le hN0.le
      have hCHN : 0 ≤ C₁ * H * N := by positivity
      have h2 : C₁ * N ≤ C₁ * H * N := by
        nlinarith [hcN, hCHN, hH1, hC₁]
      have h4 : 0 ≤ H * N := by positivity
      nlinarith [h1, h2, hCHN, h4, hcN]
    have hfin : (H + 1) * (C₁ * N * Real.log N) ≤
        (2 * C₁ + 1) * H * N *
          Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) := by
      have h1 : (H + 1) * (C₁ * N * Real.log N) = C₁ * (H + 1) * N * Real.log N := by ring
      rw [h1]
      have h2 : C₁ * (H + 1) * N * Real.log N ≤ C₁ * (H + 1) * N *
          Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) := by
        have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ C₁ * (H + 1) * N)
        calc C₁ * (H + 1) * N * Real.log N = (C₁ * (H + 1) * N) * Real.log N := by ring
          _ ≤ (C₁ * (H + 1) * N) * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
              16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := this
          _ = C₁ * (H + 1) * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
              16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by ring
      have h3 : C₁ * (H + 1) * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
          16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) ≤
          (2 * C₁ + 1) * H * N * Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 -
            16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hcoef
      exact h2.trans h3
    have hterm : (2 * C₁ + 1) * H * N *
          Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) ≤
        (2 * C₁ + 1) * H * Real.log N ^ (B / 2) *
          shortMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        (2 * C₁ + 1) * H * N *
          Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) := by
      have h1 : 0 ≤ (2 * C₁ + 1) * H * Real.log N ^ (B / 2) *
          shortMass ⌊c * N⌋₊ N B (fareyOrder F N H B) := by
        have hsa := shortMass_nonneg ⌊c * N⌋₊ N B (fareyOrder F N H B)
        have hsb : (0 : ℝ) ≤ (2 * C₁ + 1) * H * Real.log N ^ (B / 2) := by positivity
        exact mul_nonneg hsb hsa
      linarith [h1]
    calc kernelMoment F ⌊c * N⌋₊ N H B ξ
        = ∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 *
            ‖Section2.polynomialKernel F N H (α - ξ)‖ := rfl
      _ ≤ (H + 1) * ∫ α in minorArcs N B, ‖primeSum ⌊c * N⌋₊ α‖ ^ 2 := hstep
      _ ≤ (H + 1) * (C₁ * N * Real.log N) :=
          mul_le_mul_of_nonneg_left hminorSq (by linarith)
      _ ≤ (2 * C₁ + 1) * H * N *
            Real.log N ^ (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F) - 1) := hfin
      _ ≤ _ := hterm



/-- The sealed minor reduction from Parseval, Weyl localization and Farey covering.
CONDITIONAL ON the three smaller leaves. -/
private theorem logwin_minor_reduction (F : ℤ[X]) (hF : Admissible F)
    (hW : Section2.WeylLemma F) (c : ℝ) (hc : 0 < c)
    (D B : ℝ) (hDwin : 0 < D) (hB : 0 < B) (hscale : B ≤ D)
    (hparam : ∃ NP : ℝ, 3 ≤ NP ∧ ∀ N H : ℝ, NP ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H → 2 ≤ fareyOrder F N H B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      minorError F ⌊c * N⌋₊ N H B ≤
        C * H * N * Real.log N ^ (B / 2 + 1) *
          localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        C * H * N ^ 2 * Real.log N ^
          (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F)) := by
  obtain ⟨CP, NP, hCP, hNP, hp⟩ := leaf_parseval F c hc
  obtain ⟨CW, NW, hCW, hNW, hw⟩ := logwin_leaf_weyl_localization F hF hW c hc D B hDwin hB hscale
  obtain ⟨NG, hNG, hg⟩ := hparam
  refine ⟨2 * CP * CW, max NP (max NW NG), by positivity,
    hNP.trans (le_max_left _ _), ?_⟩
  intro N H hN hH hHu hcut
  have hNP' := (le_max_left NP (max NW NG)).trans hN
  have hNW' := (le_max_left NW NG).trans ((le_max_right NP (max NW NG)).trans hN)
  have hNG' := (le_max_right NW NG).trans ((le_max_right NP (max NW NG)).trans hN)
  have hN3 := hNP.trans hNP'
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := (logwin_one_le_of_window F D N H hDwin hN3 hH).1
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  let Q := fareyOrder F N H B
  let M := ⌊c * N⌋₊
  let E := -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
    (8 * Section2.weylExponent F)
  let U := 2 * CW * H * Real.log N ^ (B / 2) * localMass M N B Q +
    CW * H * N * Real.log N ^ (E - 1)
  have hm := localMass_nonneg M N B Q
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hcover := leaf_farey_cover M N B Q (hg N H hNG' hH)
  have hinner : ∀ ξ ∈ minorArcs N B, kernelMoment F M N H B ξ ≤ U := by
    intro ξ hξ
    calc
      _ ≤ CW * H * Real.log N ^ (B / 2) * shortMass M N B Q +
        CW * H * N * Real.log N ^ (E - 1) := hw N H hNW' hH hHu ξ hξ
      _ ≤ CW * H * Real.log N ^ (B / 2) * (2 * localMass M N B Q) +
        CW * H * N * Real.log N ^ (E - 1) := by gcongr
      _ = U := by dsimp [U]; ring
  have hp' := hp N H B U hNP' hU (fun n hn => (hcut n hn).1) hinner
  calc
    _ ≤ CP * N * Real.log N * U := hp'
    _ = 2 * CP * CW * H * N * Real.log N ^ (B / 2 + 1) * localMass M N B Q +
        CP * CW * H * N ^ 2 * Real.log N ^ E := by
      dsimp [U]
      rw [Real.rpow_add hL, Real.rpow_one,
        show Real.log N ^ E = Real.log N * Real.log N ^ (E - 1) by
          calc
            _ = Real.log N ^ (1 + (E - 1)) := by congr 1; ring
            _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]]
      ring
    _ ≤ _ := by
      have hcoef : CP * CW ≤ 2 * CP * CW := by nlinarith [mul_pos hCP hCW]
      gcongr

/-- LEAF. Pages 483 through 485 equations 14 through 17 and 25.
The kernel bound of task60 and the character remainder control every punctured arc. -/
private theorem logwin_local_mass (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hDwin : 0 < D) (hB : 0 < B) (hscale : B ≤ D)
    (hR : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B)) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) ≤ C * N * Real.log N ^ (-B) := by
  classical
  obtain ⟨CR, NR, hCR, hNR, hrem⟩ := hR
  obtain ⟨NP, hNP, hparam⟩ := logwin_arc_parameters F hF D B hDwin hB hscale
  refine ⟨8 * (c + 1) + 2 * CR, max NR NP, by positivity, le_trans hNR (le_max_left _ _), ?_⟩
  intro N H hN hH hHu
  have hNRN := le_trans (le_max_left NR NP) hN
  have hNPN := le_trans (le_max_right NR NP) hN
  have hN3 : 3 ≤ N := hNR.trans hNRN
  have hN0 : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  let P := Real.log N ^ B
  let Q := fareyOrder F N H B
  let M := ⌊c * N⌋₊
  have hP : 0 < P := Real.rpow_pos_of_pos hlog _
  obtain ⟨hradius, hQ⟩ := hparam N H hNPN hH
  have hQ0 : 0 < Q := by dsimp [Q]; linarith
  have hM : ((M + 1 : ℕ) : ℝ) ≤ (c + 1) * N := by
    have hf := Nat.floor_le (show 0 ≤ c * N by positivity)
    dsimp [M]
    push_cast
    linarith
  have hmmajor : MeasurableSet (majorArcs N B) := by unfold majorArcs; measurability
  unfold localMass
  apply csSup_le
  · refine ⟨∫ α in puncturedArc N B Q 1 0, ‖primeSum M α‖ ^ 2, 1, by norm_num, ?_, 0, by norm_num, rfl⟩
    norm_num only [Nat.cast_one]
    linarith
  · rintro x ⟨q, hq, hqQ, a, hcop, rfl⟩
    let t : ℝ := (a : ℝ) / q
    let δ : ℝ := 1 / ((q : ℝ) * Q)
    let s : Set ℝ := {η | t + η ∈ puncturedArc N B Q q a}
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδhalf : δ ≤ 1 / 2 := by
      dsimp [δ]
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * Q)).mpr
      have hQ2 : 2 ≤ Q := hQ
      nlinarith
    have hms : MeasurableSet (puncturedArc N B Q q a) := measurableSet_Icc.diff hmmajor
    have hs : MeasurableSet s := hms.preimage (measurable_const.add measurable_id)
    have hsub : s ⊆ Set.Icc (-δ) δ := by
      intro η hη
      obtain ⟨⟨hl, hu⟩, _⟩ := hη
      change (a : ℝ) / q - δ ≤ t + η at hl
      change t + η ≤ (a : ℝ) / q + δ at hu
      dsimp [t] at hl hu
      constructor <;> linarith
    have hgap : (q : ℝ) ≤ P → ∀ η ∈ s, P / N ≤ |η| := by
      intro hqP η hη
      apply le_of_lt
      apply lt_of_not_ge
      intro hsmall
      apply hη.2
      refine ⟨q, hq, hqP, a, hcop, ?_⟩
      change |t + η - (a : ℝ) / q| ≤ P / N
      simpa [t] using hsmall
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hz : ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hφ.le
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have hf : Continuous (fun η : ℝ => primeSum M (t + η)) := by
      unfold primeSum Kernel.e
      fun_prop
    have hr : Continuous (characterRemainder M q a) := by
      unfold characterRemainder primeSum Kernel.T Kernel.e
      fun_prop
    have hdecomp (η : ℝ) : primeSum M (t + η) =
        ((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ) * Kernel.T 0 (M + 1) η +
          characterRemainder M q a η := by
      unfold characterRemainder
      dsimp [t]
      ring
    have hrr := hrem N H hNRN hH hHu q hq hqQ a hcop
    have hb := LocalBounds88.second_moment_subset (M + 1) q
      (fun η => primeSum M (t + η)) (characterRemainder M q a)
      ((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ)
      hs hf hr hq hP hN0 (show 1 ≤ c + 1 by linarith) hM hradius hδ.le hδhalf hsub hgap hz hdecomp hrr
    rw [LocalBounds88.translate_setIntegral _ hms _ t]
    change (∫ η in s, ‖primeSum M (t + η)‖ ^ 2) ≤ _
    refine hb.trans_eq ?_
    dsimp [P]
    rw [Real.rpow_neg hlog.le]
    ring

/-- LEAF: character-remainder square-integral estimate on the logarithmic
window.  For every modulus up to the smaller Farey order and every reduced
residue, the squared norm of the character remainder over the punctured arc
is bounded by a constant times `N` times `(log N) ^ (-B)`. -/
theorem leaf_logarithmic_character_remainder (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- LEAF: local mass bound on the logarithmic window.  Given the character
remainder square-integral estimate, the supremum of the squared prime sums
over the punctured Farey arcs is bounded by `N` times `(log N) ^ (-B)`. -/
theorem leaf_logarithmic_local_mass (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D)
    (hR : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B)) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) ≤ C * N * Real.log N ^ (-B) := by
  exact logwin_local_mass F hF c hc D B hD hB hscale hR

/-- LEAF: minor-arc reduction on the logarithmic window.  Parseval, Weyl
localization and the Farey cover bound the minor-arc square error by a
local mass term and the residual logarithmic power. -/
theorem leaf_logarithmic_minor_reduction (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      minorError F ⌊c * N⌋₊ N H B ≤
        C * H * N * Real.log N ^ (B / 2 + 1) * localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        C * H * N ^ 2 * Real.log N ^
          (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F)) := by
  obtain ⟨NP, hNP, hparam⟩ := logwin_arc_parameters F hF D B hD hB hscale
  exact logwin_minor_reduction F hF (leaf_weyl F) c hc D B hD hB hscale
    ⟨NP, hNP, fun N H hN hH => (hparam N H hN hH).2⟩

/-- The logarithmic-window minor-arc estimate assembled from the three
leaves. -/
theorem leaf_logarithmic_minor_estimate_split (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B) (hexp : -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) ≤ -A) (hmass : -B / 2 + 1 ≤ -A) (hscale : B ≤ D) : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H → H ≤ N ^ (1 / (F.natDegree : ℝ)) → (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) → LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B ≤ C * H * N ^ 2 * Real.log N ^ (-A) := by
  classical
  have _ : 0 < A := hA
  obtain ⟨C0, N0, hC0, hN0, hchar⟩ :=
    leaf_logarithmic_character_remainder F hF c hc D B hD hB
  obtain ⟨CL, NL, hCL, hNL, hloc⟩ :=
    leaf_logarithmic_local_mass F hF c hc D B hD hB hscale ⟨C0, N0, hC0, hN0, hchar⟩
  obtain ⟨CR, NR, hCR, hNR, hred⟩ :=
    leaf_logarithmic_minor_reduction F hF c hc D B hD hB hscale
  refine ⟨CR * (CL + 1), max (Real.exp 1) (max NR NL), by positivity, ?_, ?_⟩
  · exact hNR.trans ((le_max_left NR NL).trans (le_max_right (Real.exp 1) (max NR NL)))
  · intro N H hN hHlo hHhi hcut
    have hNR' : NR ≤ N :=
      (le_max_left NR NL).trans ((le_max_right (Real.exp 1) (max NR NL)).trans hN)
    have hNL' : NL ≤ N :=
      (le_max_right NR NL).trans ((le_max_right (Real.exp 1) (max NR NL)).trans hN)
    have hNe : Real.exp 1 ≤ N :=
      (le_max_left (Real.exp 1) (max NR NL)).trans hN
    have hN3 : 3 ≤ N := hNR.trans hNR'
    have hN0' : 0 < N := by linarith
    have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
    have hH0 : 0 < H := by
      have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
        mul_pos (Real.rpow_pos_of_pos hN0' _) (Real.rpow_pos_of_pos hlog0 _)
      exact hp.trans_le hHlo
    have hlog : 1 ≤ Real.log N := by
      have h := Real.log_le_log (Real.exp_pos 1) hNe
      simpa using h
    have hredN := hred N H hNR' hHlo hHhi hcut
    have hlocN := hloc N H hNL' hHlo hHhi
    have hpowR := Real.rpow_le_rpow_of_exponent_le hlog hexp
    have hpowL := Real.rpow_le_rpow_of_exponent_le hlog hmass
    calc
      LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B
          ≤ CR * H * N * Real.log N ^ (B / 2 + 1) *
              LeanLab.Perelli1996.Decomp88.localMass ⌊c * N⌋₊ N B
                (LeanLab.Perelli1996.Decomp88.fareyOrder F N H B) +
            CR * H * N ^ 2 * Real.log N ^
              (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
                (8 * Section2.weylExponent F)) := hredN
      _ ≤ CR * H * N * Real.log N ^ (B / 2 + 1) *
            (CL * N * Real.log N ^ (-B)) +
          CR * H * N ^ 2 * Real.log N ^
            (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F)) := by gcongr
      _ = CR * CL * H * N ^ 2 * Real.log N ^ (-B / 2 + 1) +
          CR * H * N ^ 2 * Real.log N ^
            (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F)) := by
        rw [show CR * H * N * Real.log N ^ (B / 2 + 1) *
              (CL * N * Real.log N ^ (-B)) =
            CR * CL * H * N ^ 2 *
              (Real.log N ^ (B / 2 + 1) * Real.log N ^ (-B)) by ring]
        rw [← Real.rpow_add hlog0]
        congr 3
        ring
      _ ≤ CR * CL * H * N ^ 2 * Real.log N ^ (-A) +
          CR * H * N ^ 2 * Real.log N ^ (-A) := by gcongr
      _ = CR * (CL + 1) * H * N ^ 2 * Real.log N ^ (-A) := by ring

end LeanLab.Perelli1996.LogarithmicWindows

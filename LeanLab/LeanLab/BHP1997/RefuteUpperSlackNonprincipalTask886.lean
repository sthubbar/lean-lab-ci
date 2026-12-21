/-
P0069 pages 3 and 53. The arbitrary rescaling in the lab's
nonprincipal prefix leaf admits a modulus three counterexample.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF9781
import LeanLab.BHP1997.UpperPrefixCounterexample866
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- CONDITIONAL on Theorem 4 and Lemma 9. At modulus three, the difference
between two admissible rescalings recovers the entire raw upper mass. This
mass has order at least Y over log x by the local density estimate. -/
theorem nonprincipal_full_mean_value_false_task886
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_nonprincipal_twisted_mean_value) := by
  intro transfer
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let ε : ℝ := 1 / 10 ^ 8
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := le_rfl
  have hA : (0 : ℝ) < 2 := by norm_num
  let χ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
  let r (m : ℕ) : ℝ := ((quadraticChar (ZMod 3) (m : ZMod 3) : ℤ) : ℝ)
  have hχ : χ ≠ 1 := by
    intro he
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod 3) (by
      rw [ZMod.ringChar_zmod_n]
      norm_num)
    have heval : χ (u : ZMod 3) = -1 := by simp [χ, MulChar.ringHomComp_apply, hu]
    rw [he, MulChar.one_apply u.isUnit] at heval
    norm_num at heval
  have hχr (m : ℕ) : χ (m : ZMod 3) = (r m : ℂ) := by
    simp [χ, r, MulChar.ringHomComp_apply]
  have hr (m : ℕ) : -1 ≤ r m ∧ r m ≤ 1 := by
    dsimp only [r]
    by_cases hm : (m : ZMod 3) = 0
    · rw [hm, quadraticChar_zero]
      norm_num
    · rcases quadraticChar_dichotomy (F := ZMod 3) hm with hp | hn
      · rw [hp]
        norm_num
      · rw [hn]
        norm_num
  let lam₀ : ℝ → ℕ → ℝ := fun _ _ => 2
  let lam₁ : ℝ → ℕ → ℝ := fun _ m => 2 + r m
  have hb₀ (x : ℝ) (m : ℕ) : |lam₀ x m| ≤ 2 := by norm_num [lam₀]
  have hb₁ (x : ℝ) (m : ℕ) : |lam₁ x m| ≤ 3 := by
    dsimp [lam₁]
    rw [abs_le]
    constructor <;> linarith [(hr m).1, (hr m).2]
  have hlo₀ : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam₀ x m :=
    ⟨0, fun _ _ _ _ => by norm_num [lam₀]⟩
  have hlo₁ : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam₁ x m := by
    refine ⟨0, fun x hx m hm => ?_⟩
    dsimp [lam₁]
    linarith [(hr m).1]
  obtain ⟨C₀, h₀⟩ := transfer h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb₀ hlo₀ hA
  obtain ⟨C₁, h₁⟩ := transfer h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb₁ hlo₁ hA
  obtain ⟨D, c, _, hc, hDc, _, _, hpre⟩ :=
    upslack_raw_local_density_from_buchstab hω hz hε hε8
  obtain ⟨Cpre, hCpre⟩ := hpre 2 hA
  obtain ⟨X, hX⟩ := upslack_log_pow_lt_rough_level hε hε8 2
  let R := max 2 (2 * (|Cpre| + |C₀| + |C₁| + 1) / c)
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, R < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop R)
  obtain ⟨x, hx₀, hx₁, hxpre, hxX, hx4, hxlog⟩ :=
    ((Filter.eventually_ge_atTop C₀).and ((Filter.eventually_ge_atTop C₁).and
      ((Filter.eventually_ge_atTop Cpre).and ((Filter.eventually_ge_atTop X).and
        ((Filter.eventually_ge_atTop (4 : ℝ)).and hlarge))))).exists
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let J := rightInterval ε x
  let raw := upperRawWeight ε Y
  have hY2 : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hY : 0 < Y := by linarith
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hxlog.le
  have hL : 0 < L := by linarith
  have hmod : (3 : ℝ) ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_ofNat]
    exact (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hL2 2)
  have hsmall : (3 : ℝ) < Y ^ upperC1 ε := hmod.trans_lt (hX x hxX)
  have hfull : J.filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y) = J := by
    apply Finset.filter_true_of_mem
    intro m hm
    have hle : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hm).2
    exact (show (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) by exact_mod_cast hle).trans
      (Nat.floor_le (by positivity))
  have hzero (m : ℕ) (hm : m ∈ J) (hmz : (m : ZMod 3) = 0) : raw m = 0 := by
    have hm0 : m ≠ 0 := ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1).ne'
    have hp : 3 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, (ZMod.natCast_eq_zero_iff m 3).mp hmz, hm0⟩
    exact upslack_raw_eq_zero_of_small_prime hp hsmall
  have hdiff :
      (∑ m ∈ J, (upperNormCoeff ε lam₁ x m : ℂ) * χ (m : ZMod 3)) -
      (∑ m ∈ J, (upperNormCoeff ε lam₀ x m : ℂ) * χ (m : ZMod 3)) =
        ((∑ m ∈ J, raw m : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have hnorm (lam : ℝ → ℕ → ℝ) : upperNormCoeff ε lam x m = lam x m * raw m :=
      ite_eq_left ⟨hY2, hm⟩
    rw [hnorm lam₁, hnorm lam₀]
    by_cases hmz : (m : ZMod 3) = 0
    · simp [hzero m hm hmz]
    · rw [hχr]
      have hsq : (r m : ℂ) ^ 2 = 1 := by
        dsimp only [r]
        exact_mod_cast quadraticChar_sq_one (F := ZMod 3) hmz
      dsimp only [lam₀, lam₁]
      push_cast
      linear_combination (raw m : ℂ) * hsq
  have hb0 := h₀ x hx₀ 3 (by norm_num) hmod χ hχ
  have hb1 := h₁ x hx₁ 3 (by norm_num) hmod χ hχ
  have htwist : |∑ m ∈ J, raw m| ≤ (C₀ + C₁) * Y * L ^ (-2 : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hdiff]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add hb1 hb0
      _ = _ := by ring
  have hprefix := hCpre x hxpre (2 * Y) le_rfl
  change |∑ m ∈ J.filter (fun m : ℕ => (m : ℝ) ≤ 2 * Y),
    (raw m - D x m / Real.log Y)| ≤ Cpre * Y * L ^ (-2 : ℝ) at hprefix
  rw [hfull, Finset.sum_sub_distrib] at hprefix
  have hθ : 0 < 11 / 20 + ε := by linarith
  have hθ1 : 11 / 20 + ε ≤ 1 := by linarith
  have hlogY : Real.log Y = (11 / 20 + ε) * L := Real.log_rpow (by linarith : 0 < x) _
  have hlogYpos : 0 < Real.log Y := by rw [hlogY]; positivity
  have hlogYle : Real.log Y ≤ L := by
    rw [hlogY]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ1 hL.le
  have hmass := Finset.sum_le_sum (s := J) fun m _ =>
    div_le_div_of_nonneg_right (hDc x m) hlogYpos.le
  simp only [Finset.sum_const, nsmul_eq_mul] at hmass
  have hcard : Y / 2 ≤ (J.card : ℝ) := upper_norm_coeff_interval_card_ge hY2
  have hlow : (Y / 2) * c / L ≤ ∑ m ∈ J, D x m / Real.log Y := by
    calc
      _ ≤ (Y / 2) * c / Real.log Y :=
        div_le_div_of_nonneg_left (by positivity) hlogYpos hlogYle
      _ ≤ (J.card : ℝ) * c / Real.log Y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hc.le) hlogYpos.le
      _ = (J.card : ℝ) * (c / Real.log Y) := by ring
      _ ≤ _ := hmass
  have hup : ∑ m ∈ J, D x m / Real.log Y ≤ (Cpre + C₀ + C₁) * Y * L ^ (-2 : ℝ) := by
    calc
      _ ≤ (∑ m ∈ J, raw m) + Cpre * Y * L ^ (-2 : ℝ) := by
        linarith [(abs_le.mp hprefix).1]
      _ ≤ (C₀ + C₁) * Y * L ^ (-2 : ℝ) + Cpre * Y * L ^ (-2 : ℝ) :=
        add_le_add ((le_abs_self _).trans htwist) le_rfl
      _ = _ := by ring
  have hlim := hlow.trans hup
  have hpow : L ^ (-2 : ℝ) = 1 / L ^ (2 : ℕ) := by
    rw [Real.rpow_neg hL.le, Real.rpow_ofNat, one_div]
  rw [hpow, mul_one_div] at hlim
  have hcalc : (Y / 2) * c / L = (c * L / 2 * Y) / L ^ (2 : ℕ) := by
    field_simp [hL.ne']
  rw [hcalc] at hlim
  have hlim' := (mul_le_mul_iff_left₀ hY).mp
    ((div_le_div_iff_of_pos_right (pow_pos hL 2)).mp hlim)
  have hlarge' : 2 * (|Cpre| + |C₀| + |C₁| + 1) / c < L :=
    (le_max_right (2 : ℝ) _).trans_lt hxlog
  have hcontr := (div_lt_iff₀ hc).mp hlarge'
  linarith [le_abs_self Cpre, le_abs_self C₀, le_abs_self C₁]

/-- CONDITIONAL on Theorem 4 and Lemma 9. The arbitrary rescaling prefix
estimate includes the full prefix, so the same example refutes it. -/
theorem upper_slack_split_nonprincipal_twisted_false_task886
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @upper_slack_split_nonprincipal_twisted) := by
  intro transfer
  apply nonprincipal_full_mean_value_false_task886 h4 h9
  intro th4 th9 ω hω hz ε hε hε8 δ hδ lam Λ hb hlo A hA
  obtain ⟨C, hC⟩ := transfer th4 th9 hω hz hε hε8 hδ hb hlo hA
  refine ⟨max C 4, fun x hx q hq hqlog χ hχ => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hbound := hC x ((le_max_left _ _).trans hx) q hq hqlog χ hχ (2 * Y) le_rfl
  rw [Finset.filter_true_of_mem] at hbound
  · exact hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 4) hY)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  · intro m hm
    have hle : m ≤ ⌊2 * Y⌋₊ := (Finset.mem_Ioc.mp hm).2
    exact (show (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) by exact_mod_cast hle).trans
      (Nat.floor_le (by positivity))

/-- CONDITIONAL on Theorem 4 and Lemma 9. At the finite middle endpoint,
prime contributions at nineteen and twenty-nine cancel in the full sum.
The earlier prefix contains just the contribution at nineteen. -/
theorem nonprincipal_prefix_filter_bound_false_task886
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) :
    ¬ (type_of% @LEAF_prefix_filter_bound) := by
  intro bound
  obtain ⟨ω, hω, hz⟩ := Task308.buchstab_model_exists
  let ε : ℝ := 1 / 10 ^ 8
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := le_rfl
  obtain ⟨x, lam, χ, hY, hq, hχ, hb, hlo, hprefix, hfull⟩ :=
    upper_normalized_middle_prefix_counterexample hε hε8
  let Y := x ^ (11 / 20 + ε)
  have htest := bound h4 h9 hω hz hε hε8 (δ := 1) zero_lt_one hb hlo
    (A := 2) (by norm_num) x 3 (by norm_num) hq χ hχ (3 / 2 * Y) (by
      change 3 / 2 * Y ≤ 2 * Y
      linarith [show 2 ≤ Y from hY])
  rw [hprefix, hfull] at htest
  norm_num at htest

end LeanLab.BHP1997.DecompC165d

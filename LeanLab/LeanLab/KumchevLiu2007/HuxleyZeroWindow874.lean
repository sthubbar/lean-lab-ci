import LeanLab.KumchevLiu2007.HuxleyWindow873
import LeanLab.KumchevLiu2007.ThetaZeroDensity749

/-!
P0088 page 15. The Huxley route at the two rounded endpoints of the window.
The analytic estimates are explicit hypotheses. AI wrote the Lean code.
Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Filter Real
open scoped Classical
open LeanLab.KumchevLiu2007.Split1122A12Corr
  (complex_zero_log_saving_of_power_gap davenport_window_height rounded_window_geometry)

/-- P0088 page 15. A truncated explicit formula, a Huxley density bound and a
zero-free gap of logarithmic power below one suffice at the two rounded endpoints.
The truncation height depends on the whole window. -/
theorem psc_leaf_huxley_short_of_zero_bounds (Z : ℝ → Finset ℂ) (m : ℂ → ℕ)
    (hstrip : ∀ T ρ, ρ ∈ Z T → 0 ≤ ρ.re)
    (hgap : ∃ c γ : ℝ, 0 < c ∧ γ < 1 ∧ ∀ᶠ x : ℝ in atTop,
      ∀ T : ℝ, T ≤ x → ∀ ρ ∈ Z T, ρ.re ≤ 1 - c / Real.log x ^ γ)
    (hdensity : ∃ D d : ℝ, 0 < D ∧ 0 ≤ d ∧ ∀ T σ : ℝ, 3 ≤ T → σ ∈ Set.Icc 0 1 →
      (∑ ρ ∈ (Z T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        D * Real.log T ^ d * T ^ ((12 / 5) * (1 - σ)))
    (hformula : ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Z T, (m ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        K * (x / T * Real.log x ^ 2)) :
    type_of% @psc_leaf_huxley_short := by
  intro B ε hB hε hε'
  let A : ℝ := 5 * B
  have hA : 0 < A := by positivity
  have hcap : ε ≤ 7 / 18 := by linarith
  obtain ⟨c, γ, hc, hγ, hgap⟩ := hgap
  obtain ⟨D, d, hD, hd, hdensity⟩ := hdensity
  obtain ⟨K, hK, hformula⟩ := hformula
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((hgap.and (complex_zero_log_saving_of_power_gap A (d + 1) (ε / 2) c 0 γ
      le_rfl (by norm_num) (by positivity) (by linarith) hc hγ)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 D)))
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((davenport_window_height A 0 ε hA hε hcap).and
      (rounded_window_geometry ε hε hcap))
  obtain ⟨M, _, hM⟩ := psc_window_facts B ε hB hε hε'
  refine ⟨22 * K + 2 * (2 : ℝ) ^ A, max (max S M) (max 8 (2 * R)), by positivity,
    (by norm_num : (2 : ℝ) ≤ 8).trans
      ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro X hX u v hu huv hv
  obtain ⟨hSM, hbase⟩ := max_le_iff.mp hX
  obtain ⟨hXS, hXM⟩ := max_le_iff.mp hSM
  obtain ⟨hX8, hXR⟩ := max_le_iff.mp hbase
  obtain ⟨hY1, hY4, hL1, -, -⟩ := hM X hXM
  have hLX : 0 < Real.log X := by linarith
  have hstart : 0 < X - windowY X ε := by linarith
  let a := ⌈u⌉₊ - 1
  let b := ⌈v⌉₊ - 1
  obtain ⟨⟨T, hT3, _, hheight⟩, hgeom⟩ := hS X hXS
  obtain ⟨ha, hab, hb, hwidth, hlog⟩ := hgeom u v hu huv hv
  change X / 2 ≤ (a : ℝ) at ha
  change a ≤ b at hab
  change (b : ℝ) ≤ X at hb
  change (b : ℝ) - a ≤ 2 * windowY X ε at hwidth
  change Real.log X ≤ 2 * Real.log (a : ℝ) at hlog
  have habr : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have hb2 := ha2.trans habr
  have halo : X - windowY X ε - 1 ≤ (a : ℝ) := by
    dsimp only [a]
    rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr (hstart.trans_le hu)), Nat.cast_one]
    linarith [Nat.le_ceil u]
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTaHeight := hheight 1 (by norm_num) (by simp) (a : ℝ) halo
  have hpower : T ^ (12 / 5 : ℝ) ≤ (a : ℝ) ^ (1 - ε / 2) := by
    simpa only [Nat.cast_one, one_mul] using hTaHeight.1
  have hTa : T ≤ (a : ℝ) := calc
    T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
    _ ≤ T ^ (12 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    _ ≤ (a : ℝ) ^ (1 - ε / 2) := hpower
    _ ≤ (a : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (a : ℝ) := Real.rpow_one _
  have hTb := hTa.trans habr
  have hRa : R ≤ (a : ℝ) := by linarith
  obtain ⟨⟨hgapA, hzero⟩, hlogD⟩ := hR (a : ℝ) hRa
  have hLa : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hcount (σ : ℝ) (hσ : σ ∈ Set.Icc 0 1) :
      (∑ ρ ∈ (Z T).filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        Real.log (a : ℝ) ^ (d + 1) * T ^ ((12 / 5) * (1 - σ)) := by
    have hd' := Real.rpow_le_rpow hlogT (Real.log_le_log (by linarith) hTa) hd
    apply (hdensity T σ hT3 hσ).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_add hLa, Real.rpow_one]
    calc
      D * Real.log T ^ d ≤ D * Real.log (a : ℝ) ^ d := mul_le_mul_of_nonneg_left hd' hD.le
      _ ≤ Real.log (a : ℝ) * Real.log (a : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlogD) (by positivity)
      _ = _ := mul_comm _ _
  have hzero' := hzero (b : ℝ) T (Z T) m habr (by linarith) hpower
    (fun ρ hρ => ⟨hstrip T ρ hρ, hgapA T hTa ρ hρ⟩) hcount
  have hlogpow : Real.log (a : ℝ) ^ (-A) ≤ (2 : ℝ) ^ A * Real.log X ^ (-A) := calc
    _ ≤ (Real.log X / 2) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = _ := by
      rw [Real.div_rpow hLX.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
  have hzeroBudget :
      ‖∑ ρ ∈ Z T, (m ρ : ℂ) * (((b : ℝ) : ℂ) ^ ρ - ((a : ℝ) : ℂ) ^ ρ) / ρ‖ ≤
        2 * (2 : ℝ) ^ A * (windowY X ε * Real.log X ^ (-A)) := by
    simp only [mul_div_assoc]
    calc
      _ ≤ ((b : ℝ) - a) * Real.log (a : ℝ) ^ (-A) := hzero'
      _ ≤ (2 * windowY X ε) * ((2 : ℝ) ^ A * Real.log X ^ (-A)) :=
        mul_le_mul hwidth hlogpow (by positivity) (by positivity)
      _ = _ := by ring
  let F (x : ℝ) : ℂ := (Chebyshev.psi x : ℂ) - (x : ℂ) +
    ∑ ρ ∈ Z T, (m ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  have hF (n : ℕ) (hn : (2 : ℝ) ≤ n) (hnX : (n : ℝ) ≤ X) (hTn : T ≤ (n : ℝ)) :
      ‖F (n : ℝ)‖ ≤ 11 * K * (windowY X ε * Real.log X ^ (-A)) := by
    have hnN : 2 ≤ n := by exact_mod_cast hn
    have hbudget := hTaHeight.2 n hnN hnX
    simp only [Nat.cast_one, one_mul, Real.log_one, add_zero] at hbudget
    have hlg : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * T) :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) hT1)
    have hsquare := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)) hlg 2
    have hmono := mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ (n : ℝ) / T)
    have hrem := (hmono.trans
      (show (n : ℝ) / T * Real.log ((n : ℝ) * T) ^ 2 ≤
        11 * windowY X ε * Real.log X ^ (-A) by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]))
    exact (hformula n T hn hT2 hTn).trans
      ((mul_le_mul_of_nonneg_left hrem hK.le).trans_eq (by ring))
  have hdiff :
      (((Chebyshev.psi (b : ℝ) - b) - (Chebyshev.psi (a : ℝ) - a) : ℝ) : ℂ) =
        (F (b : ℝ) - F (a : ℝ)) -
          ∑ ρ ∈ Z T, (m ρ : ℂ) * (((b : ℝ) : ℂ) ^ ρ - ((a : ℝ) : ℂ) ^ ρ) / ρ := by
    push_cast
    simp only [F, Complex.ofReal_natCast, mul_div_assoc, sub_div, mul_sub, Finset.sum_sub_distrib]
    ring
  have hs := psc_centered_sum_eq_psi_difference hstart hu huv hv
  dsimp only at hs
  rw [hs, ← Real.norm_eq_abs, ← Complex.norm_real, hdiff, ← Real.rpow_mul_intCast hLX.le,
    show B * ((-5 : ℤ) : ℝ) = -A by norm_num [A]; ring]
  calc
    _ ≤ ‖F (b : ℝ) - F (a : ℝ)‖ +
         ‖∑ ρ ∈ Z T, (m ρ : ℂ) * (((b : ℝ) : ℂ) ^ ρ - ((a : ℝ) : ℂ) ^ ρ) / ρ‖ :=
      norm_sub_le _ _
    _ ≤ (‖F (b : ℝ)‖ + ‖F (a : ℝ)‖) +
         ‖∑ ρ ∈ Z T, (m ρ : ℂ) * (((b : ℝ) : ℂ) ^ ρ - ((a : ℝ) : ℂ) ^ ρ) / ρ‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by
      have hb' := hF b hb2 hb hTb
      have ha' := hF a ha2 (habr.trans hb) hTa
      exact (add_le_add (add_le_add hb' ha') hzeroBudget).trans_eq (by ring)

end LeanLab.KumchevLiu2007.Task556a

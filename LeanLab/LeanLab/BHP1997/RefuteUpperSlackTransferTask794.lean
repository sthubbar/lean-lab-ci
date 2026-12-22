/-
P0069 page 3 displays 1.8 and 1.9. A spike refutes the lab transfer leaf under its unrestricted quantifiers.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF6087
import LeanLab.BHP1997.SPLIT_upper_normalized_raw_conditions
import LeanLab.BHP1997.Route1129MeanSquareModulusOne
import LeanLab.BHP1997.WindowIntegrability308

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex DecompC165b MeasureTheory Filter

/-- At the exponent used by the counterexample, the short scale equals x. -/
private theorem spike_scale (x : ℝ) : x ^ (11 / 20 + (9 / 20 : ℝ)) = x := by
  rw [show 11 / 20 + (9 / 20 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- At the exponent used by the counterexample, every positive sieve level
in the raw coefficient is at most one. Only its first term survives. -/
private theorem spike_raw_one {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    upperRawWeight (9 / 20) x m = 1 := by
  have hc₁ : upperC1 (9 / 20) ≤ 0 := by norm_num [upperC1]
  have hc₄ : upperC4 (9 / 20) ≤ 0 := by norm_num [upperC4]
  have hz₁ : x ^ upperC1 (9 / 20) ≤ 1 := by
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx hc₁
  have hz₄ : x ^ upperC4 (9 / 20) ≤ 1 := by
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx hc₄
  have hp {p : ℕ} (hpm : p ∈ m.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.mem_primeFactors.mp hpm).1.two_le
  have he : m.primeFactors.filter
      (fun p : ℕ => x ^ upperC1 (9 / 20) ≤ (p : ℝ) ∧ (p : ℝ) < x ^ upperC4 (9 / 20)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp'
    obtain ⟨hpm, _, hlt⟩ := Finset.mem_filter.mp hp'
    linarith [hp hpm]
  unfold upperRawWeight upperG upperH upperJ upperKept
  simp only [he, Finset.sum_empty, sub_zero, add_zero]
  unfold upperRough
  exact ite_eq_left (fun p hpm => hz₁.trans (by linarith [hp hpm]))

/-- At the exponent used by the counterexample the deleted density is zero,
because the upper sieve exponent is below the lower endpoint of the integral. -/
private theorem spike_deleted_integral_zero (ω : ℝ → ℝ) :
    upperDeletedIntegral ω (9 / 20) = 0 := by
  unfold upperDeletedIntegral
  have hlo : 0 ≤ upperGridReal 0 := by norm_num [upperGridReal, upperGridPoint]
  have hab : upperGridReal 0 ≤ upperGridReal 64 := by
    norm_num [upperGridReal, upperGridPoint]
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le hab] at ha
  have ha0 := hlo.trans ha.1
  have hc : upperC4 (9 / 20) < 0 := by norm_num [upperC4]
  have hz (b c : ℝ) : upperDeletedIntegrand ω (9 / 20) a b c = 0 := by
    unfold upperDeletedIntegrand
    rw [ite_eq_right]
    intro hm
    have h := hm.2.2.2.1
    change a ≤ upperC4 (9 / 20) at h
    linarith
  simp only [hz, intervalIntegral.integral_zero]

/-- The multiplier puts all mass on the first integer of the right interval. -/
noncomputable def slackTransferSpike (x : ℝ) (m : ℕ) : ℝ :=
  if m = ⌊x⌋₊ + 1 then x ^ (3 / 4 : ℝ) else 0

/-- The spike index belongs to the right interval for x at least two. -/
private theorem spike_mem_right {x : ℝ} (hx : 2 ≤ x) :
    ⌊x⌋₊ + 1 ∈ rightInterval (9 / 20) x := by
  unfold rightInterval
  rw [spike_scale]
  refine Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, Nat.le_floor ?_⟩
  push_cast
  linarith [Nat.floor_le (show 0 ≤ x by linarith)]

/-- For large x the lab coefficient at this multiplier is the spike itself. -/
private theorem spike_coeff {x : ℝ} (hx : 2 ≤ x) (m : ℕ) :
    upperNormCoeff (9 / 20) slackTransferSpike x m = slackTransferSpike x m := by
  unfold upperNormCoeff
  rw [spike_scale]
  by_cases hm : m = ⌊x⌋₊ + 1
  · rw [ite_eq_left ⟨hx, hm ▸ spike_mem_right hx⟩, spike_raw_one (by linarith), mul_one]
  · simp [slackTransferSpike, hm]

/-- A finite character sum with one possible nonzero term is determined by
membership of the spike index in the summation set. -/
private theorem spike_sum (S : Finset ℕ) (n : ℕ) (v : ℂ) (f : ℕ → ℂ) :
    (∑ m ∈ S, (if m = n then v else 0) * f m) =
      if n ∈ S then v * f n else 0 := by
  by_cases hn : n ∈ S
  · rw [Finset.sum_eq_single_of_mem n hn, ite_eq_left hn]
    · simp
    · intro b _ hb
      simp [hb]
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmn : m ≠ n := fun he => hn (he ▸ hm)
    simp [hmn]

/-- P0069 page 3 display 1.8. The spike satisfies the prefix estimate at
density zero for every log power. -/
theorem slack_transfer_spike_distribution :
    Task308.ShortDistribution (9 / 20) 0 (upperNormCoeff (9 / 20) slackTransferSpike) := by
  intro A hA
  have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C, hC⟩ := eventually_atTop.mp h
  refine ⟨max C 3, fun x hx q _ _ χ t _ => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have ha := hC x ((le_max_left _ _).trans hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hx0 _), one_mul] at ha
  have hxpow : x ^ (3 / 4 : ℝ) * Real.log x ^ A ≤ x := by
    calc x ^ (3 / 4 : ℝ) * Real.log x ^ A ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hcap : x ^ (3 / 4 : ℝ) ≤ x * Real.log x ^ (-A) := by
    rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
    exact hxpow
  have hC1 : 1 ≤ max C 3 := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_right _ _)
  simp only [spike_scale, spike_coeff (by linarith : 2 ≤ x), Complex.ofReal_zero,
    mul_zero, zero_div, sub_zero, slackTransferSpike]
  simp only [apply_ite, Complex.ofReal_zero]
  rw [spike_sum]
  refine (show ‖if ⌊x⌋₊ + 1 ∈ (rightInterval (9 / 20) x).filter
      (fun m : ℕ => (m : ℝ) ≤ t) then
      (x ^ (3 / 4 : ℝ) : ℝ) * χ ((⌊x⌋₊ + 1 : ℕ) : ZMod q) else 0‖ ≤ x ^ (3 / 4 : ℝ) from ?_).trans ?_
  · split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _) (χ.norm_le_one _)
    · rw [norm_zero]
      positivity
  · calc x ^ (3 / 4 : ℝ) ≤ x * Real.log x ^ (-A) := hcap
         _ ≤ max C 3 * x * Real.log x ^ (-A) :=
           mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx0.le hC1) (by positivity)

/-- The window length scale at the spike exponent is the floor of a positive
power of x divided by two. -/
private theorem spike_sieveQ_eq (x : ℝ) (hx : 0 ≤ x) :
    sieveQ (9 / 20) x = ⌊x ^ (1 / 16 - 1 / 10 ^ 5 : ℝ) / 2⌋₊ := by
  unfold sieveQ
  rw [spike_scale, ← Real.rpow_mul hx]
  ring_nf

/-- P0069 page 3. A sufficiently large x has at least two admissible moduli. -/
private theorem spike_sieveQ_two_bounds {x : ℝ} (hx : (4 : ℝ) ^ (32 : ℝ) ≤ x) :
    2 ≤ sieveQ (9 / 20) x ∧ (sieveQ (9 / 20) x : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
  have hx1 : 1 ≤ x := (Real.one_le_rpow (by norm_num) (by norm_num)).trans hx
  have hx0 : 0 ≤ x := by linarith
  rw [spike_sieveQ_eq x hx0]
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ (by norm_num)]
    calc 2 * 2 = ((4 : ℝ) ^ (32 : ℝ)) ^ (1 / 32 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
      _ ≤ x ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · refine (Nat.floor_le (by positivity)).trans ?_
    exact (div_le_self (by positivity) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))

/-- The modulus-one spike violates the proposed bound at every fixed
positive multiple of the sieve window scale. -/
theorem slack_transfer_spike_fixed_shift_false_task895 {κ : ℝ} (hκ : 0 < κ) :
    ¬ (∃ C : ℝ, ∀ x : ℝ, C ≤ x → 4 ≤ x → Even ⌊x⌋₊ → 2 ≤ sieveQ (9 / 20) x →
        ∫ y in (x / 2)..(3 * x),
          ‖∑ m ∈ (rightInterval (9 / 20) x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (κ * (sieveQ (9 / 20) x : ℝ) / x)),
            (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ)‖ ^ 2 ≤
          C * (sieveQ (9 / 20) x : ℝ) ^ 2 * x * Real.log x ^ (-(1 : ℝ))) := by
  rintro ⟨C, hC⟩
  let r := min κ 1
  have hr : 0 < r := lt_min hκ zero_lt_one
  have hrκ : r ≤ κ := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually_gt_atTop (2 * |C| / r))
  let X := max (max C T) (max (Real.exp 1) (max 4 ((4 : ℝ) ^ (32 : ℝ))))
  let k := 2 * ⌈X⌉₊
  let x : ℝ := k
  have hxeven : Even ⌊x⌋₊ := by
    dsimp [x]
    rw [Nat.floor_natCast]
    exact even_two.mul_right _
  have hXx : X ≤ x := (Nat.le_ceil X).trans (Nat.cast_le.mpr (by dsimp [k]; omega))
  have hxC : C ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hXx
  have hxT : T ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hXx
  have hxexp : Real.exp 1 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hXx
  have hx4 : 4 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hXx
  have hx32 : (4 : ℝ) ^ (32 : ℝ) ≤ x := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hXx
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
  obtain ⟨hQ, hQx⟩ := spike_sieveQ_two_bounds hx32
  set Q : ℝ := (sieveQ (9 / 20) x : ℝ)
  have hQ0 : 0 < Q := Nat.cast_pos.mpr (by omega)
  have hQsmall : Q ≤ x := hQx.trans (by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  let z := κ * Q / x
  let d := r * Q / 2
  have hz : 0 ≤ z := by positivity
  have hd : 0 ≤ d := by positivity
  have hdQ : d ≤ Q / 2 := by
    dsimp only [d]
    linarith [mul_le_mul_of_nonneg_right hr1 hQ0.le]
  have hm := hC x hxC hx4 hxeven hQ
  let n := ⌊x⌋₊ + 1
  let F := fun y : ℝ => ‖∑ m ∈ (rightInterval (9 / 20) x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
    (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ)‖ ^ 2
  have hnx : x < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one x
  have hn3 : (n : ℝ) ≤ 3 * x := by
    dsimp [n]
    push_cast
    linarith [Nat.floor_le hx0.le]
  have ha : x / 2 ≤ (n : ℝ) - d := by linarith
  have hab : (n : ℝ) - d ≤ n := by linarith
  have hF : ∀ y ∈ Set.uIcc ((n : ℝ) - d) n, F y = x ^ (3 / 2 : ℝ) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : x / 2 ≤ y := ha.trans hy.1
    have hwin : (n : ℝ) ≤ y + y * z := by
      have hz' : d ≤ y * z := by
        calc
          d ≤ κ * Q / 2 := by
            dsimp only [d]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrκ hQ0.le) (by norm_num)
          _ = (x / 2) * z := by dsimp [z]; field_simp
          _ ≤ y * z := mul_le_mul_of_nonneg_right hy0 hz
      linarith [hy.1]
    have hmem : n ∈ (rightInterval (9 / 20) x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) :=
      Finset.mem_filter.mpr ⟨spike_mem_right hx2, hy.2, hwin⟩
    dsimp [F]
    rw [Finset.sum_eq_single_of_mem n hmem]
    · rw [spike_coeff hx2]
      simp only [slackTransferSpike, n, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    · intro b _ hb
      rw [spike_coeff hx2]
      have hb' : b ≠ ⌊x⌋₊ + 1 := hb
      simp [slackTransferSpike, hb']
  have hsub : (∫ y in ((n : ℝ) - d)..(n : ℝ), F y) ≤ ∫ y in (x / 2)..(3 * x), F y :=
    intervalIntegral.integral_mono_interval ha hab hn3
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Task308.window_sum_sq_intervalIntegrable _ _ z _ _)
  rw [intervalIntegral.integral_congr hF, intervalIntegral.integral_const, smul_eq_mul] at hsub
  have hlower : d * x ^ (3 / 2 : ℝ) ≤ C * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := by
    rw [show (n : ℝ) - ((n : ℝ) - d) = d by ring] at hsub
    exact hsub.trans hm
  have hlog1 : Real.log x ^ (-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)
  have hupper : C * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) ≤ |C| * Q ^ 2 * x := by
    calc _ ≤ |C| * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := by gcongr; exact le_abs_self C
         _ ≤ |C| * Q ^ 2 * x * 1 := by gcongr
         _ = _ := mul_one _
  have hleft : d * x ^ (3 / 2 : ℝ) = Q * x * (r * x ^ (1 / 2 : ℝ) / 2) := by
    dsimp only [d]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    ring
  rw [hleft] at hlower
  have hcancel : r * x ^ (1 / 2 : ℝ) / 2 ≤ |C| * Q := by
    apply le_of_mul_le_mul_left _ (mul_pos hQ0 hx0)
    calc _ ≤ |C| * Q ^ 2 * x := hlower.trans hupper
         _ = _ := by ring
  have hlarge := (div_lt_iff₀ hr).mp (hT x hxT)
  have hstrict : |C| * Q < r * x ^ (1 / 2 : ℝ) / 2 := by
    calc |C| * Q ≤ |C| * x ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hQx (abs_nonneg _)
      _ < (r * x ^ (3 / 8 : ℝ) / 2) * x ^ (1 / 8 : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hx0 _)
      _ = r * (x ^ (3 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) / 2 := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  exact (not_lt_of_ge hcancel) hstrict

/-- P0069 page 3. Even integer values of x already disprove an eventual
modulus one window bound at the logarithmic exponent one. -/
private theorem slack_transfer_spike_even_windows_false :
    ¬ (∃ C : ℝ, ∀ x : ℝ, C ≤ x → Even ⌊x⌋₊ → 2 ≤ sieveQ (9 / 20) x →
        ∫ y in (x / 2)..(3 * x),
          ‖∑ m ∈ (rightInterval (9 / 20) x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * ((sieveQ (9 / 20) x : ℝ) / x)),
            (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ)‖ ^ 2 ≤
          C * (sieveQ (9 / 20) x : ℝ) ^ 2 * x * Real.log x ^ (-(1 : ℝ))) := by
  rintro ⟨C, hC⟩
  apply slack_transfer_spike_fixed_shift_false_task895 (κ := 1) zero_lt_one
  exact ⟨C, fun x hx _ he hQ => by simpa only [one_mul] using hC x hx he hQ⟩

/-- P0069 page 3 display 1.9. At modulus one the spike violates the
power of log saving when the logarithmic exponent is one. -/
private theorem slack_transfer_spike_not_modulus_one :
    ¬ (∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ (9 / 20) x →
      ∀ z : ℝ, (sieveQ (9 / 20) x : ℝ) / (6 * x ^ (11 / 20 + (9 / 20 : ℝ))) ≤ z →
        z ≤ 6 * sieveQ (9 / 20) x / x ^ (11 / 20 + (9 / 20 : ℝ)) →
        ∫ y in (x ^ (11 / 20 + (9 / 20 : ℝ)) / 2)..(3 * x ^ (11 / 20 + (9 / 20 : ℝ))),
          ‖∑ m ∈ (rightInterval (9 / 20) x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ)‖ ^ 2 ≤
          C * (sieveQ (9 / 20) x : ℝ) ^ 2 * x ^ (11 / 20 + (9 / 20 : ℝ)) *
            Real.log x ^ (-(1 : ℝ))) := by
  intro h
  apply slack_transfer_spike_even_windows_false
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, fun x hx _ hQ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hQ0 : 0 ≤ (sieveQ (9 / 20) x : ℝ) := Nat.cast_nonneg _
  let Q : ℝ := sieveQ (9 / 20) x
  have h₁ : Q / (6 * x) ≤ Q / x := div_le_div_of_nonneg_left hQ0 hxpos (by linarith)
  have h₂ : Q / x ≤ 6 * Q / x := by gcongr; linarith
  have hb := hC x ((le_max_left _ _).trans hx) (by omega) (Q / x)
    (by simpa only [spike_scale] using h₁) (by simpa only [spike_scale] using h₂)
  have hCM : C ≤ max C 1 := le_max_left _ _
  calc
    _ ≤ C * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := by simpa only [spike_scale] using hb
    _ ≤ _ := by
      gcongr
      exact Real.rpow_nonneg (Real.log_nonneg hx1) _

/-- P0069 page 3 display 1.9. The spike violates the short mean square
condition at density zero. -/
theorem slack_transfer_spike_not_mean_square :
    ¬Task308.ShortMeanSquare (9 / 20) 0 (upperNormCoeff (9 / 20) slackTransferSpike) := by
  intro hms
  apply slack_transfer_spike_not_modulus_one
  obtain ⟨C, hC⟩ := Task308.short_mean_square_modulus_one hms (A := 1) (by norm_num)
  exact ⟨C, fun x hx hQ z hzlo hzhi => by simpa using hC x hx hQ z hzlo hzhi⟩

/-- P0069 page 53. The unrestricted lab density can be set equal to zero
with positive slack at the exponent of the counterexample. -/
private theorem spike_density_zero :
    0 < -1 / upperC4 (9 / 20) ∧
      (1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) +
        -1 / upperC4 (9 / 20) = 0 := by
  have hc : upperC4 (9 / 20) < 0 := by norm_num [upperC4]
  refine ⟨div_pos_of_neg_of_neg (by norm_num) hc, ?_⟩
  rw [spike_deleted_integral_zero, add_zero]
  ring

/-- At any fixed positive shift multiple, the same positive slack and
spike meet display 1.8 and refute the modulus-one moment at exponent one. -/
theorem slack_transfer_spike_centered_fixed_shift_false_task895 {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧
      let v := (1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) + δ
      Task308.ShortDistribution (9 / 20) v (upperNormCoeff (9 / 20) slackTransferSpike) ∧
        ¬ (∃ C : ℝ, ∀ x : ℝ, C ≤ x → 4 ≤ x →
          let Y := x ^ (11 / 20 + (9 / 20 : ℝ))
          let Q : ℝ := sieveQ (9 / 20) x
          (∑ χ : DirichletCharacter ℂ 1,
            ∫ y in (Y / 2)..(3 * Y),
              ‖∑ m ∈ (rightInterval (9 / 20) x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * (κ * Q / Y)),
                ((upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ) * χ (m : ZMod 1) -
                  Thm2.delta χ * (v : ℂ) / Real.log Y)‖ ^ 2) ≤
            C * Q ^ 2 * Y * Real.log x ^ (-(1 : ℝ))) := by
  obtain ⟨hd, hv⟩ := spike_density_zero
  refine ⟨-1 / upperC4 (9 / 20), hd, ?_⟩
  dsimp only
  rw [hv]
  refine ⟨slack_transfer_spike_distribution, ?_⟩
  rintro ⟨C, hC⟩
  apply slack_transfer_spike_fixed_shift_false_task895 hκ
  refine ⟨C, fun x hx hx4 _ _ => ?_⟩
  have hm := hC x hx hx4
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)
    (fun χ _ hχ => (hχ (Subsingleton.elim χ 1)).elim)] at hm
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simpa only [spike_scale, hχ, mul_one, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
    using hm

/-- P0069 page 3. The sealed lab implication from display 1.8 to display 1.9
admits the spike counterexample. -/
theorem upper_slack_split_mean_square_transfer_false_task794 :
    ¬ (type_of% @upper_slack_split_mean_square_transfer) := by
  intro h
  obtain ⟨hd, hv⟩ := spike_density_zero
  apply slack_transfer_spike_not_mean_square
  have hh := h (ω := fun _ => 1) (ε := 9 / 20) (δ := -1 / upperC4 (9 / 20)) hd slackTransferSpike
  change Task308.ShortDistribution (9 / 20)
      ((1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) +
        -1 / upperC4 (9 / 20)) (upperNormCoeff (9 / 20) slackTransferSpike) →
    Task308.ShortMeanSquare (9 / 20)
      ((1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) +
        -1 / upperC4 (9 / 20)) (upperNormCoeff (9 / 20) slackTransferSpike) at hh
  rw [hv] at hh
  exact hh slack_transfer_spike_distribution


/-- P0069 page 3. The same spike refutes the modulus one leaf of the older
lab transfer split. -/
theorem leaf_slack_transfer_modulus_one_false_task794 :
    ¬ (type_of% @leaf_slack_transfer_modulus_one_F6087) := by
  intro h
  obtain ⟨hd, hv⟩ := spike_density_zero
  have hd' : Task308.ShortDistribution (9 / 20)
      ((1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) +
        -1 / upperC4 (9 / 20)) (upperNormCoeff (9 / 20) slackTransferSpike) := by
    rw [hv]
    exact slack_transfer_spike_distribution
  obtain ⟨C, hC⟩ := h (ω := fun _ => 1) (ε := 9 / 20)
    (δ := -1 / upperC4 (9 / 20)) hd slackTransferSpike hd' (A := 1) (by norm_num)
  apply slack_transfer_spike_not_modulus_one
  refine ⟨C, fun x hx _ z hzlo hzhi => ?_⟩
  specialize hC x hx 1 le_rfl le_rfl z (by simpa using hzlo) (by simpa using hzhi)
  change (∑ χ : DirichletCharacter ℂ 1,
    ∫ y in (x ^ (11 / 20 + (9 / 20 : ℝ)) / 2)..(3 * x ^ (11 / 20 + (9 / 20 : ℝ))),
      ‖∑ m ∈ (rightInterval (9 / 20) x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ) * χ (m : ZMod 1) -
          Thm2.delta χ * (((1 : ℝ) / upperC4 (9 / 20) +
            upperDeletedIntegral (fun _ => 1) (9 / 20) + -1 / upperC4 (9 / 20) : ℝ) : ℂ) /
          Real.log (x ^ (11 / 20 + (9 / 20 : ℝ))))‖ ^ 2) ≤ _ at hC
  rw [hv, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)
    (fun χ _ hχ => (hχ (Subsingleton.elim χ 1)).elim)] at hC
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := fun m => by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simpa only [hχ, mul_one, Complex.ofReal_zero, mul_zero, zero_div, sub_zero, Nat.cast_one, one_mul]
    using hC

/-- P0069 page 3. With the zero profile and no density slack the same spike
refutes the older unrestricted transfer for the exact center. -/
theorem upper_split_mean_square_transfer_false_task794 :
    ¬ (type_of% @upper_split_mean_square_transfer) := by
  intro h
  have hv : (0 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 0) (9 / 20) = 0 := by
    rw [spike_deleted_integral_zero, zero_div, add_zero]
  apply slack_transfer_spike_not_mean_square
  have hh := h (ω := fun _ => 0) (ε := 9 / 20) slackTransferSpike
  change Task308.ShortDistribution (9 / 20)
      ((0 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 0) (9 / 20))
      (upperNormCoeff (9 / 20) slackTransferSpike) →
    Task308.ShortMeanSquare (9 / 20)
      ((0 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 0) (9 / 20))
      (upperNormCoeff (9 / 20) slackTransferSpike) at hh
  rw [hv] at hh
  exact hh slack_transfer_spike_distribution

/-- P0069 page 3. The spike also violates the older transfer leaf for
moduli at least two. The modulus two principal character detects the spike
whenever the integer part of x is even. -/
theorem leaf_slack_transfer_many_characters_false_task794 :
    ¬ (type_of% @leaf_slack_transfer_many_characters_F6087) := by
  intro h
  obtain ⟨hd, hv⟩ := spike_density_zero
  have hd' : Task308.ShortDistribution (9 / 20)
      ((1 : ℝ) / upperC4 (9 / 20) + upperDeletedIntegral (fun _ => 1) (9 / 20) +
        -1 / upperC4 (9 / 20)) (upperNormCoeff (9 / 20) slackTransferSpike) := by
    rw [hv]
    exact slack_transfer_spike_distribution
  obtain ⟨C, hC⟩ := h (ω := fun _ => 1) (ε := 9 / 20)
    (δ := -1 / upperC4 (9 / 20)) hd slackTransferSpike hd' (A := 1) (by norm_num)
  apply slack_transfer_spike_even_windows_false
  let M := max (4 * C) (max C 2)
  refine ⟨M, fun x hx heven hQ => ?_⟩
  have hxC : C ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx₀ : 0 < x := by linarith
  let Q : ℝ := sieveQ (9 / 20) x
  let z : ℝ := Q / x
  have hQ₀ : 0 ≤ Q := Nat.cast_nonneg _
  have hz₁ : 2 * Q / (6 * x) ≤ z := by
    dsimp [z]
    calc 2 * Q / (6 * x) = Q / (3 * x) := by ring
         _ ≤ Q / x := div_le_div_of_nonneg_left hQ₀ hx₀ (by linarith)
  have hz₂ : z ≤ 6 * 2 * Q / x := by dsimp [z]; gcongr; linarith
  have H := hC x hxC 2 le_rfl hQ z
    (by simpa only [spike_scale, Nat.cast_ofNat] using hz₁)
    (by simpa only [spike_scale, Nat.cast_ofNat] using hz₂)
  have hv' : (1 : ℝ) / (1 / 4 + 2 * (1 / 16 - 1 / 10 ^ 5) / 8 - 9 / 20) +
      upperDeletedIntegral (fun _ => 1) (9 / 20) + -1 / upperC4 (9 / 20) = 0 := hv
  rw [hv'] at H
  simp only [spike_scale, Complex.ofReal_zero, mul_zero, zero_div, sub_zero, Nat.cast_ofNat] at H
  let χ₀ : DirichletCharacter ℂ 2 := 1
  have hχ (m : ℕ) :
      (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ) * χ₀ (m : ZMod 2) =
        (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ) := by
    by_cases hm : m = ⌊x⌋₊ + 1
    · have hu : IsUnit (m : ZMod 2) := by
        apply (ZMod.isUnit_iff_coprime _ _).mpr
        rw [hm]
        exact Nat.coprime_two_right.mpr heven.add_one
      have h1 : χ₀ (m : ZMod 2) = 1 := MulChar.one_apply hu
      rw [h1, mul_one]
    · rw [spike_coeff hx₂]
      simp [slackTransferSpike, hm]
  let I := fun χ : DirichletCharacter ℂ 2 =>
    ∫ y in (x / 2)..(3 * x), ‖∑ m ∈ (rightInterval (9 / 20) x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff (9 / 20) slackTransferSpike x m : ℂ) * χ (m : ZMod 2)‖ ^ 2
  have hnon (χ : DirichletCharacter ℂ 2) : 0 ≤ I χ := by
    dsimp [I]
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hsingle : I χ₀ ≤ ∑ χ, I χ :=
    Finset.single_le_sum (fun χ _ => hnon χ) (Finset.mem_univ χ₀)
  have hCM : 4 * C ≤ M := le_max_left _ _
  have hscaled : I χ₀ ≤ M * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := calc
    _ ≤ C * (2 * Q) ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := hsingle.trans H
    _ = (4 * C) * Q ^ 2 * x * Real.log x ^ (-(1 : ℝ)) := by ring
    _ ≤ _ := by
      gcongr
      exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  simpa only [I, hχ, z] using hscaled

end LeanLab.BHP1997.DecompC165d

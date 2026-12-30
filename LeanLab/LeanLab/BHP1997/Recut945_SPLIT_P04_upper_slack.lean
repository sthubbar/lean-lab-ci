/-
Baker, Harman and Pintz, The exceptional set for Goldbach's problem in short intervals.
Sieve Methods, Exponential Sums, and their Applications in Number Theory, 1997, pages 1 to 54.
https://doi.org/10.1017/CBO9780511526091.004

The cut uses the principal polynomial at modulus one without a multiplier. Compare the raw
sum at the requested width with the scaled raw sum at a wider width. At the wider width
the prime number theorem supplies a density. Compare this density to D using the prefix
hypothesis and Lipschitz control. Keep the clipping to J at both widths. Freeze v / D only
after subtracting the density, then identify the principal summand by rough support.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P04_upper_slack
import LeanLab.BHP1997.Prep1121UpslackPrincipal
import LeanLab.BHP1997.Decomp387b

namespace LeanLab.BHP1997.DecompC165d.Recut945
open Classical Complex DecompC165b MeasureTheory
open Task387 (windowSum)
open scoped BigOperators

private noncomputable def sizeY (ε x : ℝ) : ℝ := x ^ (11 / 20 + ε)

private noncomputable def wideWidth (x : ℝ) : ℝ :=
  Real.exp (-4 * Real.log x ^ (1 / 3 : ℝ))

private noncomputable def energy (Y : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ y in (Y / 2)..(3 * Y), ‖f y‖ ^ 2

private noncomputable def budget (ε x A : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ) * sieveQ ε x) ^ 2 * sizeY ε x * Real.log x ^ (-A)

/-- LEAF: P0069 pages 43 to 44 and 48 to 53. HARD.
CONDITIONAL on Theorem 4 and Lemma 9. Use the principal part of Lemma 29 at modulus one. Lemmas 33 and 34 give display 5.2
for the raw b1. Displays 5.18 and 5.19 approximate the two raw window sums by the
same truncated Perron construction. Display 5.21 cancels its linear term in the
difference. The wider width is T0 to the power minus four, which is inside the
range on page 52 and leaves room for the kernel Taylor error. Use the finite
polynomial supported on J and the y range from the estimate on page 44. -/
theorem leaf_raw_width_comparison
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε A : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * sizeY ε x) ≤ z →
        z ≤ 6 * q * sieveQ ε x / sizeY ε x →
        let raw : ℝ → ℝ → ℂ := windowSum (rightInterval ε x)
          (fun m => (upperRawWeight ε (sizeY ε x) m : ℂ))
        energy (sizeY ε x) (fun y => raw z y -
          ((z / wideWidth x : ℝ) : ℂ) * raw (wideWidth x) y) ≤ C * budget ε x A q := by
  sorry

/-- LEAF: P0069 page 51 display 5.17 and page 53, the prime number theorem
calculation for the raw upper weight. HARD.
Apply the prime number theorem with its stated error to the rough part and
the deleted region of the Buchstab decomposition. Keep the local density as a function
of the index. The prefix error allows the T0 to the power minus five term
in display 5.17. The density here is per integer. It includes the logarithm. -/
theorem leaf_raw_reference_prefix
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ ρ : ℝ → ℕ → ℝ, ∃ K₀ C₀ : ℝ, 0 ≤ K₀ ∧ 0 ≤ C₀ ∧
      ∀ x : ℝ, C₀ ≤ x →
        (∀ m ∈ rightInterval ε x, |ρ x m| ≤ K₀) ∧
        (∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
          |ρ x m - ρ x n| ≤ K₀ * |(m : ℝ) - n| / sizeY ε x) ∧
        (∀ t : ℝ, t ≤ 2 * sizeY ε x →
          |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (upperRawWeight ε (sizeY ε x) m - ρ x m)| ≤
            C₀ * sizeY ε x * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ))) := by
  sorry

/-- LEAF: P0069 pages 51 to 53, the comparison at the wider width behind
displays 5.20 and 5.22. MEDIUM.
Prefixes and Lipschitz control force D over log Y and the reference density
to agree pointwise to every logarithmic power. For windows inside J, use
the accurate reference prefix at both endpoints of the wider window, and
compare the two lengths with their integer counts. For windows meeting an
endpoint of J, the total y length is at most a constant times Y times the
wider width. Both sums there are bounded by a constant times qQ after
scaling. This statement uses the same clipped set in both sums. -/
theorem leaf_calibrate_wide_window
    {ε A K : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hA : 0 < A)
    {D ρ : ℝ → ℕ → ℝ} {K₀ C₀ : ℝ} (hK₀ : 0 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (href : ∀ x : ℝ, C₀ ≤ x →
        (∀ m ∈ rightInterval ε x, |ρ x m| ≤ K₀) ∧
        (∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
          |ρ x m - ρ x n| ≤ K₀ * |(m : ℝ) - n| / sizeY ε x) ∧
        (∀ t : ℝ, t ≤ 2 * sizeY ε x →
          |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (upperRawWeight ε (sizeY ε x) m - ρ x m)| ≤
            C₀ * sizeY ε x * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ))))
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / sizeY ε x)
    (hDpre : ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * sizeY ε x →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (sizeY ε x) m - D x m / Real.log (sizeY ε x))| ≤
          C * sizeY ε x * Real.log x ^ (-a)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * sizeY ε x) ≤ z →
        z ≤ 6 * q * sieveQ ε x / sizeY ε x →
        energy (sizeY ε x) (fun y =>
          ((z / wideWidth x : ℝ) : ℂ) * windowSum (rightInterval ε x)
            (fun m => (upperRawWeight ε (sizeY ε x) m : ℂ)) (wideWidth x) y -
          windowSum (rightInterval ε x)
            (fun m => ((D x m / Real.log (sizeY ε x) : ℝ) : ℂ)) z y) ≤
          C * budget ε x A q := by
  sorry

/-- A finite moving sum on J is bounded and square integrable on every bounded interval. -/
private theorem window_memLp (s : Finset ℕ) (a : ℕ → ℂ) (z Y : ℝ) :
    MemLp (windowSum s a z) 2 (volume.restrict (Set.uIoc (Y / 2) (3 * Y))) := by
  classical
  let _ : IsFiniteMeasure (volume.restrict (Set.uIoc (Y / 2) (3 * Y))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm : Measurable (windowSum s a z) := by
    change Measurable (fun y : ℝ =>
      ∑ m ∈ s.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m)
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun m _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z)))
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ m ∈ s, ‖a m‖)
    (Filter.Eventually.of_forall fun y => ?_)
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)

/-- LEAF: P0069 page 53 with page 3 display 1.9. MEDIUM.
This is the discrete multiplier step for the lab normalization. Freeze
v over D at any integer in a nonempty window. In the error term, expand the
centered coefficient so that the term with D cancels its reciprocal. Use
the uniform raw bound and the Lipschitz bound on D. The resulting error per
window is at most a constant times the square of qQ divided by Y. -/
theorem leaf_freeze_multiplier
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / sizeY ε x) :
    ∃ X B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * sizeY ε x) ≤ z →
        z ≤ 6 * q * sieveQ ε x / sizeY ε x →
        let centered : ℕ → ℝ := fun m =>
          upperRawWeight ε (sizeY ε x) m - D x m / Real.log (sizeY ε x)
        energy (sizeY ε x) (windowSum (rightInterval ε x)
          (fun m => (((v / D x m) * centered m : ℝ) : ℂ)) z) ≤
          2 * (|v| / c) ^ 2 * energy (sizeY ε x)
            (windowSum (rightInterval ε x) (fun m => (centered m : ℂ)) z) +
          B * (((q : ℝ) * sieveQ ε x) ^ 4 / sizeY ε x) := by
  classical
  let F := |v| / c
  let G := |v| * |K| / c ^ 2
  let M := 342 * (6175 * G + F * |K|)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨max 4 (Real.exp 2), 5 * M ^ 2, by positivity, ?_⟩
  intro x hx q hq hqQ z hz₁ hz₂
  let Y := sizeY ε x
  let P := (q : ℝ) * sieveQ ε x
  let J := M * P ^ 2 / Y
  have hx₄ : 4 ≤ x := (le_max_left _ _).trans hx
  have hY₂ : 2 ≤ Y := p04_Y_ge_two hε hx₄
  have hY : 0 < Y := by linarith
  have hxlog : 2 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 2) ((le_max_right _ _).trans hx)
  have hlog : 1 ≤ Real.log Y := by
    change 1 ≤ Real.log (x ^ (11 / 20 + ε))
    rw [Real.log_rpow (by linarith)]
    nlinarith [mul_nonneg hε.le (show 0 ≤ Real.log x by linarith)]
  have hlog₀ : 0 < Real.log Y := by linarith
  have hP₁ : 1 ≤ P := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
    simpa only [one_mul] using mul_le_mul hq' hQ' (by norm_num) (by linarith)
  have hP : 0 ≤ P := by linarith
  have hz : 0 ≤ z := le_trans (div_nonneg hP (by positivity)) hz₁
  have hz' : z ≤ 6 * P / Y := by simpa only [P, mul_assoc] using hz₂
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let r := fun m => upperRawWeight ε Y m
  let w := fun m => v / D x m
  let e := fun m => r m - D x m / Real.log Y
  let s := rightInterval ε x
  let f := windowSum s (fun m => (e m : ℂ)) z
  let g := windowSum s (fun m => ((w m * e m : ℝ) : ℂ)) z
  have hw (m : ℕ) : |w m| ≤ F := upslack_lam_bound hc hDc x m
  have hd (m : ℕ) : D x m ≠ 0 := (hc.trans_le (hDc x m)).ne'
  have hpoint : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖g y‖ ≤ F * ‖f y‖ + J := by
    intro y hy
    have hy₀ : 0 ≤ y := by linarith [hy.1]
    have hyuz : y * z ≤ 18 * P := by
      calc
        _ ≤ (3 * Y) * z := mul_le_mul_of_nonneg_right hy.2 hz
        _ ≤ (3 * Y) * (6 * P / Y) := mul_le_mul_of_nonneg_left hz' (by positivity)
        _ = _ := by
          field_simp
          norm_num
    let W := Task387.window s y z
    change ‖∑ m ∈ W, ((w m * e m : ℝ) : ℂ)‖ ≤
      F * ‖∑ m ∈ W, (e m : ℂ)‖ + J
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases W.eq_empty_or_nonempty with hem | ⟨k, hk⟩
    · simpa [hem] using hJ
    have hk' := Finset.mem_filter.mp hk
    have hyz₀ : 0 ≤ y + y * z := by positivity
    let full := Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊
    have hsub : W ⊆ full := fun m hm => by
      obtain ⟨-, hlo, hhi⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff hyz₀).mpr hhi⟩
    have hfull := Task387.window_card_length_error (S := full) hy₀ hz (by rfl)
    rw [Task387.window_eq_integer_interval hyz₀ (S := full) (by rfl)] at hfull
    have hcard : (W.card : ℝ) ≤ 19 * P := by
      have hle : (W.card : ℝ) ≤ full.card := by exact_mod_cast Finset.card_le_card hsub
      have hle' : (full.card : ℝ) - y * z ≤ 1 := (abs_le.mp hfull).2
      linarith
    let err := fun m => (w m - w k) * r m + w k * (D x m - D x k) / Real.log Y
    have hsplit : (∑ m ∈ W, w m * e m) = w k * (∑ m ∈ W, e m) + ∑ m ∈ W, err m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [w, e, err]
      field_simp [hd m, hd k, hlog₀.ne']
      ring
    have hterm : ∀ m ∈ W, |err m| ≤ (6175 * G + F * |K|) * (18 * P) / Y := by
      intro m hm
      obtain ⟨hmJ, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
      have hdist : |(m : ℝ) - k| ≤ 18 * P := by
        refine (abs_le.mpr ⟨?_, ?_⟩).trans hyuz <;> linarith [hk'.2.1, hk'.2.2]
      have hmJ' := Finset.mem_Ioc.mp hmJ
      have hb : |r m| ≤ 6175 := by
        have hmY : (m : ℝ) ≤ 2 * Y := by
          have hfloor : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℕ) := by exact_mod_cast hmJ'.2
          exact hfloor.trans (Nat.floor_le (by positivity))
        exact (p04_raw_abs_le hε8 hY₂ (by omega : m ≠ 0) hmY).trans (by norm_num)
      have hwd : |w m - w k| ≤ G * (18 * P) / Y := by
        calc
          _ ≤ |v| * |K| / (c ^ 2 * Y) * |(m : ℝ) - k| :=
            upslack_inv_lipschitz hc hDc hY (hDLip x) hmJ hk'.1
          _ ≤ |v| * |K| / (c ^ 2 * Y) * (18 * P) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = _ := by dsimp [G]; ring
      have hdd : |D x m - D x k| ≤ |K| * (18 * P) / Y := by
        calc
          _ ≤ K * |(m : ℝ) - k| / Y := hDLip x m hmJ k hk'.1
          _ ≤ |K| * |(m : ℝ) - k| / Y :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)) hY.le
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)) hY.le
      have ha := mul_le_mul hwd hb (abs_nonneg _) (by positivity : 0 ≤ G * (18 * P) / Y)
      have hb' := mul_le_mul (hw k) hdd (abs_nonneg _) hF
      calc
        _ ≤ |w m - w k| * |r m| + |w k| * |D x m - D x k| / Real.log Y := by
          simpa only [err, abs_mul, abs_div, abs_of_pos hlog₀] using
            abs_add_le ((w m - w k) * r m) (w k * (D x m - D x k) / Real.log Y)
        _ ≤ (G * (18 * P) / Y) * 6175 + F * (|K| * (18 * P) / Y) :=
          add_le_add ha ((div_le_self (by positivity) hlog).trans hb')
        _ = _ := by ring
    have herror : |∑ m ∈ W, err m| ≤ J := by
      calc
        _ ≤ ∑ m ∈ W, |err m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ W, (6175 * G + F * |K|) * (18 * P) / Y :=
          Finset.sum_le_sum hterm
        _ = (W.card : ℝ) * ((6175 * G + F * |K|) * (18 * P) / Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 19 * P * ((6175 * G + F * |K|) * (18 * P) / Y) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = J := by dsimp [J, M]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)) herror)
  have hf : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    intervalIntegrable_iff.mpr ((window_memLp s (fun m => (e m : ℂ)) z Y).integrable_norm_pow
      (p := 2) (by decide))
  have hg : IntervalIntegrable (fun y => ‖g y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    intervalIntegrable_iff.mpr
      ((window_memLp s (fun m => ((w m * e m : ℝ) : ℂ)) z Y).integrable_norm_pow
        (p := 2) (by decide))
  have hconstant : IntervalIntegrable (fun _ : ℝ => 2 * J ^ 2) volume (Y / 2) (3 * Y) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : Y / 2 ≤ 3 * Y) hg
    ((hf.const_mul (2 * F ^ 2)).add hconstant) (fun y hy => by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpoint y hy) 2
      nlinarith only [hsq, sq_nonneg (F * ‖f y‖ - J)])
  rw [intervalIntegral.integral_add (hf.const_mul _) hconstant,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  change energy Y g ≤ 2 * F ^ 2 * energy Y f + 5 * M ^ 2 * (P ^ 4 / Y)
  refine hmono.trans_eq ?_
  dsimp [energy, J]
  field_simp [hY.ne']
  ring

/-- LEAF: P0069 page 1 and page 3 for Q, with the roughness threshold on
page 47 and the construction on page 53. EASY.
The modulus is below the roughness cutoff. The square of qQ is at most Y. -/
theorem leaf_modulus_geometry {ε x : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    {q : ℕ} (hy : 1 < sizeY ε x) (hq : q ≤ sieveQ ε x) :
    (q : ℝ) < sizeY ε x ^ upperC1 ε ∧
      ((q : ℝ) * sieveQ ε x) ^ 2 ≤ sizeY ε x := by
  have hy₀ : 0 ≤ sizeY ε x := by linarith
  have hq' : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq
  have hQ₀ : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
  have hQ : (sieveQ ε x : ℝ) ≤ sizeY ε x ^ (1 / 16 : ℝ) := by
    change (⌊(sizeY ε x ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^
      (1 / 2 : ℝ) / 2⌋₊ : ℝ) ≤ _
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← Real.rpow_mul hy₀]
    refine (div_le_self (by positivity) (by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num)
  constructor
  · have hlevel := p04_C1_ge hε8
    exact (hq'.trans hQ).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hy (by linarith))
  · have hp : (q : ℝ) * sieveQ ε x ≤ (sizeY ε x ^ (1 / 16 : ℝ)) ^ 2 := by
      calc
        _ ≤ (sieveQ ε x : ℝ) * sieveQ ε x := mul_le_mul_of_nonneg_right hq' hQ₀
        _ = (sieveQ ε x : ℝ) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ hQ₀ hQ 2
    calc
      _ ≤ ((sizeY ε x ^ (1 / 16 : ℝ)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp 2
      _ = sizeY ε x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hy₀, ← Real.rpow_mul hy₀]
        norm_num
      _ ≤ sizeY ε x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hy.le (show (1 / 4 : ℝ) ≤ 1 by norm_num)

/-- LEAF: P0069 page 3 display 1.9. EASY.
The power saving in the squared multiplier error absorbs any fixed logarithmic loss. -/
theorem leaf_absorb_freezing_error {ε A : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ P : ℝ, P ^ 2 ≤ sizeY ε x →
      P ^ 4 / sizeY ε x ≤ P ^ 2 * (sizeY ε x * Real.log x ^ (-A)) := by
  have h := (isLittleO_log_rpow_rpow_atTop A (show 0 < 11 / 20 + ε by linarith)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X 2, fun x hx P hP => ?_⟩
  have hx₂ : 2 ≤ x := (le_max_right _ _).trans hx
  have hY : 0 < sizeY ε x := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLp : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL _
  have hcomp := hX x ((le_max_left _ _).trans hx)
  change ‖Real.log x ^ A‖ ≤ 1 * ‖sizeY ε x‖ at hcomp
  rw [one_mul, Real.norm_of_nonneg hLp.le, Real.norm_of_nonneg hY.le] at hcomp
  have hgain : 1 ≤ sizeY ε x * Real.log x ^ (-A) := by
    rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hLp).2 (by simpa using hcomp)
  calc
    P ^ 4 / sizeY ε x = P ^ 2 * (P ^ 2 / sizeY ε x) := by ring
    _ ≤ P ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hY).2 (by simpa using hP))
      (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain (sq_nonneg _)

/-- The energy of the sum of two square integrable functions is bounded by twice their total energy. -/
private theorem energy_add_le {Y : ℝ} (hY : 0 ≤ Y) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.uIoc (Y / 2) (3 * Y))))
    (hg : MemLp g 2 (volume.restrict (Set.uIoc (Y / 2) (3 * Y)))) :
    energy Y (fun y => f y + g y) ≤ 2 * (energy Y f + energy Y g) := by
  have hint (u : ℝ → ℂ) (hu : MemLp u 2 (volume.restrict (Set.uIoc (Y / 2) (3 * Y)))) :
      IntervalIntegrable (fun y => ‖u y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    intervalIntegrable_iff.mpr (hu.integrable_norm_pow (p := 2) (by decide))
  have hfg : MemLp (fun y => f y + g y) 2 _ := hf.add hg
  unfold energy
  calc
    _ ≤ ∫ y in (Y / 2)..(3 * Y), 2 * (‖f y‖ ^ 2 + ‖g y‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint _ hfg)
        (((hint _ hf).add (hint _ hg)).const_mul 2) fun y _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f y) (g y)) 2
      nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint _ hf) (hint _ hg)]

/-- P0069 page 3 display 1.9 and pages 51 to 53. The sealed principal mean square
is CONDITIONAL on leaf_raw_width_comparison, leaf_raw_reference_prefix
and leaf_calibrate_wide_window. Theorem 4 and Lemma 9 are explicit inputs. -/
theorem p04_principal_mean_square_recut
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₁, h₁⟩ := leaf_raw_width_comparison h4 h9 hε hε8 hA
  obtain ⟨ρ, K₀, C₀, hK₀, hC₀, hρ⟩ := leaf_raw_reference_prefix hε hε8
  obtain ⟨C₂, h₂⟩ :=
    leaf_calibrate_wide_window hε hε8 hA hK₀ hC₀ hρ hDLip hDpre
  obtain ⟨X₃, B, hB, h₃⟩ := leaf_freeze_multiplier hε hε8 v hc hDc hDLip
  obtain ⟨X₄, h₄⟩ := leaf_absorb_freezing_error (A := A) hε
  let F := 2 * (|v| / c) ^ 2
  let C := max (max 4 (max C₁ C₂)) (max (max X₃ X₄) (F * (2 * (C₁ + C₂)) + B))
  refine ⟨C, fun x hx q hq hqQ z hz₁ hz₂ => ?_⟩
  have ⟨⟨hx₄, hx₁, hx₂⟩, ⟨⟨hx₃, hx₅⟩, hC⟩⟩ :
      (4 ≤ x ∧ C₁ ≤ x ∧ C₂ ≤ x) ∧
      (X₃ ≤ x ∧ X₄ ≤ x) ∧ F * (2 * (C₁ + C₂)) + B ≤ x := by
    simpa only [C, max_le_iff] using hx
  have hconst : F * (2 * (C₁ + C₂)) + B ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hY₂ : 2 ≤ sizeY ε x := p04_Y_ge_two hε hx₄
  have hY₀ : 0 ≤ sizeY ε x := by linarith
  have hY₁ : 1 < sizeY ε x := by linarith
  obtain ⟨hqY, hP⟩ := leaf_modulus_geometry hε8 hY₁ hqQ
  let s := rightInterval ε x
  let raw : ℕ → ℂ := fun m => (upperRawWeight ε (sizeY ε x) m : ℂ)
  let density : ℕ → ℂ := fun m => ((D x m / Real.log (sizeY ε x) : ℝ) : ℂ)
  let short := windowSum s raw z
  let long : ℝ → ℂ := fun y => ((z / wideWidth x : ℝ) : ℂ) * windowSum s raw (wideWidth x) y
  let mainTerm := windowSum s density z
  have hshort := window_memLp s raw z (sizeY ε x)
  have hlong := (window_memLp s raw (wideWidth x) (sizeY ε x)).const_mul
    ((z / wideWidth x : ℝ) : ℂ)
  have hmain := window_memLp s density z (sizeY ε x)
  have htriangle := energy_add_le hY₀ (f := fun y => short y - long y)
    (g := fun y => long y - mainTerm y) (hshort.sub hlong) (hlong.sub hmain)
  have hcancel :
      (fun y => (short y - long y) + (long y - mainTerm y)) =
        windowSum s (fun m => ((upperRawWeight ε (sizeY ε x) m -
          D x m / Real.log (sizeY ε x) : ℝ) : ℂ)) z := by
    funext y
    simp only [short, mainTerm, Task387.windowSum, Complex.ofReal_sub, Complex.ofReal_div,
      Finset.sum_sub_distrib, raw, density]
    ring
  rw [hcancel] at htriangle
  have hb₁ : energy (sizeY ε x) (fun y => short y - long y) ≤ C₁ * budget ε x A q :=
    h₁ x hx₁ q hq hqQ z hz₁ hz₂
  have hb₂ : energy (sizeY ε x) (fun y => long y - mainTerm y) ≤ C₂ * budget ε x A q :=
    h₂ x hx₂ q hq hqQ z hz₁ hz₂
  have hbudget : 0 ≤ budget ε x A q := by
    unfold budget
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hY₀)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hcenter := htriangle.trans (mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (by norm_num))
  have herr : ((q : ℝ) * sieveQ ε x) ^ 4 / sizeY ε x ≤ budget ε x A q := by
    unfold budget
    rw [mul_assoc]
    exact h₄ x hx₅ _ hP
  have hfreeze := h₃ x hx₃ q hq hqQ z hz₁ hz₂
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let normed : ℕ → ℂ := fun m => (((v / D x m) *
    (upperRawWeight ε (sizeY ε x) m - D x m / Real.log (sizeY ε x)) : ℝ) : ℂ)
  have hnormed : energy (sizeY ε x) (windowSum s normed z) ≤ C * budget ε x A q := by
    calc
      _ ≤ F * (2 * (C₁ * budget ε x A q + C₂ * budget ε x A q)) +
          B * budget ε x A q :=
        hfreeze.trans (add_le_add (mul_le_mul_of_nonneg_left hcenter hF)
          (mul_le_mul_of_nonneg_left herr hB))
      _ = (F * (2 * (C₁ + C₂)) + B) * budget ε x A q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst hbudget
  have heq (y : ℝ) :
      (∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (sizeY ε x))) = windowSum s normed z y := by
    refine Finset.sum_congr rfl fun m hm => ?_
    exact upslack_principal_term hc hDc hY₂ hq hqY (Finset.mem_filter.mp hm).1
  change (∫ y in (sizeY ε x / 2)..(3 * sizeY ε x),
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) -
        Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) / Real.log (sizeY ε x))‖ ^ 2)
    ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * sizeY ε x * Real.log x ^ (-A)
  simp_rw [heq]
  simpa only [energy, budget, mul_assoc] using hnormed

end LeanLab.BHP1997.DecompC165d.Recut945

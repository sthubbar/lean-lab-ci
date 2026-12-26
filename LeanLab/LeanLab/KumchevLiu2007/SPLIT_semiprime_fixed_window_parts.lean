/-
P0088 page 15, hypothesis A2.2 for the semiprime part of lambda_0 in the fixed window form
`leaf_block_square_semiprime_fixed_energy`. Page 15 says the methods of Huxley establish A2.2
with f2(u) = 1 / log u + the integral from z0 to sqrt u of dt / (t log t log(u / t)), the second
term accounting for the products p1 p2 with z0 < p1 at most p2, and points to Liu and Zhan 1997
Lemma 5.1 and Mikawa and Peneva 2007 Lemma 2. The proof has two parts. First the short interval
convolution estimate, whose natural model is the discrete density of p1 p2 near m, the sum over
primes p from z0 with p^2 at most m of 1 / (p log(m / p)). Second the prime number theorem with
a power of log saving turns that sum into the integral of page 15, with pointwise error a power
of log X below the main term, which costs nothing in the energy. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_fixed_window
import LeanLab.KumchevLiu2007.SPLIT_semiprime_density_proofs

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, CITED there to the methods of Huxley and to Mikawa and Peneva 2007
Lemma 2, with Liu and Zhan 1997 Lemma 5.1 for the prime case: the short interval convolution
estimate for the products p r with z0 at most p at most r, in the fixed window form, against
the discrete density of those products near m, the sum over primes p from z0 with p * p at
most m of 1 / (p log(m / p)). One primitive character, window length u from Y^(3/5) to 3 W.
Class HARD. -/
theorem leaf_semiprime_fixed_energy_discrete (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, hI⟩ :=
    S5Semiprime.leaf_block_square_semiprime_fixed_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, hD⟩ :=
    S7DensityProof.semiprime_density_integral_proved B ε hB hε hε'
  have hInt : ∀ (Y u : ℝ) (c : ℕ → ℂ),
      IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
        MeasureTheory.volume (Y / 4) Y := by
    intro Y u c
    have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
      simp_rw [Finset.sum_filter]
      refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  have hAdd : ∀ (Y u : ℝ), 0 ≤ Y → ∀ (a b : ℕ → ℂ),
      additiveSquareEnergy Y u (fun m => a m + b m) ≤
        2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b := by
    intro Y u hY a b
    unfold additiveSquareEnergy
    have ha := (hInt Y u a).const_mul (2 : ℝ)
    have hb := (hInt Y u b).const_mul (2 : ℝ)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ha hb]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hInt Y u _) (ha.add hb) (fun t _ => ?_)
    rw [Finset.sum_add_distrib]
    set x := ∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
    set y := ∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), b m
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hCard : ∀ {Y u t : ℝ}, 0 < Y → 0 ≤ u → Y / 4 ≤ t →
      (((squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) ≤
        2 * u / Real.sqrt Y + 1 := by
    intro Y u t hY hu ht
    have ht0 : 0 < t := by linarith
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hsYt : Real.sqrt Y / 2 ≤ Real.sqrt t := by
      have h4 : Real.sqrt (Y / 4) = Real.sqrt Y / 2 := by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]
      exact Real.sqrt_le_sqrt ht
    set a := ⌊Real.sqrt t⌋₊
    set b := ⌊Real.sqrt (t + u)⌋₊
    have hsub : (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ⊆ Finset.Ioc a b := by
      intro m hm
      have hm2 := (Finset.mem_filter.mp hm).2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [Finset.mem_Ioc]
      constructor
      · have h1 : Real.sqrt t < m := by
          have hmw := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
          have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmw
          rw [Real.sqrt_lt' hmpos]
          exact hm2.1
        have h2 : (a : ℝ) < m := (Nat.floor_le hst.le).trans_lt h1
        exact_mod_cast h2
      · apply Nat.le_floor
        rw [Real.le_sqrt hm0 (by linarith)]
        exact hm2.2
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hcard
    have hb : (b : ℝ) ≤ Real.sqrt (t + u) := Nat.floor_le (Real.sqrt_nonneg _)
    have ha : Real.sqrt t < a + 1 := Nat.lt_floor_add_one _
    have hroot : Real.sqrt (t + u) ≤ Real.sqrt t + u / Real.sqrt t := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hdiv : Real.sqrt t * (u / Real.sqrt t) = u := by field_simp
      nlinarith [sq_nonneg (u / Real.sqrt t), div_nonneg hu hst.le]
    have hut : u / Real.sqrt t ≤ 2 * u / Real.sqrt Y := by
      rw [div_le_div_iff₀ hst hsY]
      nlinarith
    have hdiff : ((b - a : ℕ) : ℝ) ≤ 2 * u / Real.sqrt Y + 1 := by
      rcases le_total a b with hab | hab
      · rw [Nat.cast_sub hab]
        linarith
      · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero]
        have : 0 ≤ 2 * u / Real.sqrt Y := by positivity
        linarith
    exact (Nat.cast_le.mpr hcard).trans hdiff
  have hLe : ∀ (Y u η : ℝ), 0 < Y → 0 ≤ u → 0 ≤ η →
      ∀ (c : ℕ → ℂ), (∀ m ∈ squareWindow Y, ‖c m‖ ≤ η) →
      additiveSquareEnergy Y u c ≤ (Y - Y / 4) * (η * (2 * u / Real.sqrt Y + 1)) ^ 2 := by
    intro Y u η hY hu hη c hc
    unfold additiveSquareEnergy
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hInt Y u c)
      (intervalIntegrable_const (c := (η * (2 * u / Real.sqrt Y + 1)) ^ 2)) (fun t ht => ?_)
    · simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
    apply pow_le_pow_left₀ (norm_nonneg _)
    set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
    have h1 : ‖∑ m ∈ S, c m‖ ≤ S.card * η := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum (s := S) (fun m hm => hc m (Finset.mem_filter.mp hm).1)
      simpa using this
    have h2 := hCard hY hu ht.1
    calc ‖∑ m ∈ S, c m‖ ≤ S.card * η := h1
      _ ≤ (2 * u / Real.sqrt Y + 1) * η := mul_le_mul_of_nonneg_right h2 hη
      _ = η * (2 * u / Real.sqrt Y + 1) := by ring
  refine ⟨2 * C1 + 2 * (147 / 4 * C2 ^ 2), max (max X1 X2) 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set z := Task506b.z0 X B ε
  set P := (Real.log X ^ B) ^ (-2 : ℤ) with hPdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hP0 : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _) _
  have hPP : P ^ 2 = (Real.log X ^ B) ^ (-4 : ℤ) := by
    rw [hPdef, ← zpow_natCast, ← zpow_mul]
    norm_num
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu1
  have hsqW : Real.sqrt Y ≤ W := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hW1
  have hW0 : 0 < W := hsY.trans_le hsqW
  set D : ℕ → ℝ := fun m => ∑ p ∈ (Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))
  set I : ℕ → ℝ := fun m => f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ)
  set a := squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
    (fun m => ((I m : ℝ) : ℂ))
  set e : ℕ → ℂ := fun m => if χ = 1 then ((I m - D m : ℝ) : ℂ) else 0
  have hsplit : squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((D m : ℝ) : ℂ)) = fun m => a m + e m := by
    funext m
    simp only [a, e, squareCharacterCoefficient]
    split_ifs <;> push_cast <;> ring
  have hA := hI X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have he : ∀ m ∈ squareWindow Y, ‖e m‖ ≤ C2 * P := by
    intro m hm
    have hb := hD X hx2 m hm
    simp only [e]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hb
    · rw [norm_zero]
      exact mul_nonneg hC2.le hP0
  have hE := hLe Y u (C2 * P) hY0 hu0 (mul_nonneg hC2.le hP0) e he
  have hfac : 2 * u / Real.sqrt Y + 1 ≤ 7 * W / Real.sqrt Y := by
    rw [div_add_one hsY.ne', div_le_div_iff_of_pos_right hsY]
    linarith
  have hfac0 : 0 ≤ 2 * u / Real.sqrt Y + 1 := by positivity
  have hE' : additiveSquareEnergy Y u e ≤ 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
    refine hE.trans ?_
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hstep : (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2 ≤ (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hfac (by positivity)) 2
    calc (Y - Y / 4) * (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2
        ≤ (Y - Y / 4) * (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * P ^ 2 := by
          rw [mul_pow, div_pow, hsq]
          field_simp
          ring
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by rw [hPP]
  change additiveSquareEnergy Y u (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((D m : ℝ) : ℂ))) ≤ _
  rw [hsplit]
  refine (hAdd Y u hY0.le a e).trans ?_
  nlinarith [hA, hE']

/-- LEAF: P0088 page 15, the second term of f2: by the prime number theorem with error
x times log x to the minus A, CITED, and partial summation on the interval from z0 to sqrt m,
the discrete density of the products p r near m differs from the integral from z0 to sqrt m
of dt / (t log t log(m / t)) by at most C times (log X ^ B) ^ (-2), uniformly for m in the
square window, since log z0 is of the order of log X there. Class MEDIUM. -/
theorem leaf_semiprime_density_integral (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ m ∈ squareWindow (windowY X ε),
        |(∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) -
          (f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ))| ≤
          C * (Real.log X ^ B) ^ (-2 : ℤ) := by
  exact S7DensityProof.semiprime_density_integral_proved B ε hB hε hε'

example : type_of% @S7DensityProof.semiprime_density_integral_proved =
    type_of% @leaf_semiprime_density_integral := rfl

/-- P0088 page 5 hypothesis A2.2 in the fixed window form. For fixed coefficients the
fixed window square sum is a bounded measurable step function. -/
theorem additiveSquareEnergy_integrable (Y u : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
      MeasureTheory.volume (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- P0088 page 15. The fixed window energy of a sum of two coefficient sequences is at most
twice the sum of their energies. -/
theorem additiveSquareEnergy_add_le {Y u : ℝ} (hY : 0 ≤ Y) (a b : ℕ → ℂ) :
    additiveSquareEnergy Y u (fun m => a m + b m) ≤
      2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  have ha := (additiveSquareEnergy_integrable Y u a).const_mul (2 : ℝ)
  have hb := (additiveSquareEnergy_integrable Y u b).const_mul (2 : ℝ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_mono_on (by linarith)
    (additiveSquareEnergy_integrable Y u _) (ha.add hb) (fun t _ => ?_)
  rw [Finset.sum_add_distrib]
  set x := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
  set y := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), b m
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- P0088 page 15. For t from Y / 4 on, at most 2 u / sqrt Y + 1 integers m have m ^ 2 in
the window from t to t + u. -/
theorem card_square_window_le {Y u t : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) (ht : Y / 4 ≤ t) :
    (((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) ≤
      2 * u / Real.sqrt Y + 1 := by
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hsYt : Real.sqrt Y / 2 ≤ Real.sqrt t := by
    have h4 : Real.sqrt (Y / 4) = Real.sqrt Y / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt ht
  set a := ⌊Real.sqrt t⌋₊
  set b := ⌊Real.sqrt (t + u)⌋₊
  have hsub : (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ⊆ Finset.Ioc a b := by
    intro m hm
    have hm2 := (Finset.mem_filter.mp hm).2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Finset.mem_Ioc]
    constructor
    · have h1 : Real.sqrt t < m := by
        have hmw := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1
        have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmw
        rw [Real.sqrt_lt' hmpos]
        exact hm2.1
      have h2 : (a : ℝ) < m := (Nat.floor_le hst.le).trans_lt h1
      exact_mod_cast h2
    · apply Nat.le_floor
      rw [Real.le_sqrt hm0 (by linarith)]
      exact hm2.2
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hb : (b : ℝ) ≤ Real.sqrt (t + u) := Nat.floor_le (Real.sqrt_nonneg _)
  have ha : Real.sqrt t < a + 1 := Nat.lt_floor_add_one _
  have hroot : Real.sqrt (t + u) ≤ Real.sqrt t + u / Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hdiv : Real.sqrt t * (u / Real.sqrt t) = u := by field_simp
    nlinarith [sq_nonneg (u / Real.sqrt t), div_nonneg hu hst.le]
  have hut : u / Real.sqrt t ≤ 2 * u / Real.sqrt Y := by
    rw [div_le_div_iff₀ hst hsY]
    nlinarith
  have hdiff : ((b - a : ℕ) : ℝ) ≤ 2 * u / Real.sqrt Y + 1 := by
    rcases le_total a b with hab | hab
    · rw [Nat.cast_sub hab]
      linarith
    · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero]
      have : 0 ≤ 2 * u / Real.sqrt Y := by positivity
      linarith
  exact (Nat.cast_le.mpr hcard).trans hdiff

/-- P0088 page 15. A coefficient sequence bounded by eta on the square window has fixed
window energy at most (3 Y / 4) times (eta (2 u / sqrt Y + 1)) ^ 2. -/
theorem additiveSquareEnergy_le_of_norm_le {Y u η : ℝ} (hY : 0 < Y) (hu : 0 ≤ u)
    (hη : 0 ≤ η) (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ η) :
    additiveSquareEnergy Y u c ≤ (Y - Y / 4) * (η * (2 * u / Real.sqrt Y + 1)) ^ 2 := by
  unfold additiveSquareEnergy
  have hle := intervalIntegral.integral_mono_on (by linarith)
    (additiveSquareEnergy_integrable Y u c)
    (intervalIntegrable_const (c := (η * (2 * u / Real.sqrt Y + 1)) ^ 2)) (fun t ht => ?_)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
  apply pow_le_pow_left₀ (norm_nonneg _)
  set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
  have h1 : ‖∑ m ∈ S, c m‖ ≤ S.card * η := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := S) (fun m hm => hc m (Finset.mem_filter.mp hm).1)
    simpa using this
  have h2 := card_square_window_le hY hu ht.1
  calc ‖∑ m ∈ S, c m‖ ≤ S.card * η := h1
    _ ≤ (2 * u / Real.sqrt Y + 1) * η := mul_le_mul_of_nonneg_right h2 hη
    _ = η * (2 * u / Real.sqrt Y + 1) := by ring

/-- P0088 page 15, the exact statement of `leaf_block_square_semiprime_fixed_energy`, from
`leaf_semiprime_fixed_energy_discrete` and `leaf_semiprime_density_integral`: the integral
model differs from the discrete density by a pointwise error, whose energy is at most a
constant times W ^ 2 (log X ^ B) ^ (-4) since u is at most 3 W and sqrt Y at most W.
CONDITIONAL ON `leaf_semiprime_fixed_energy_discrete`. -/
theorem semiprime_fixed_energy_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_semiprime_fixed_energy_discrete B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_semiprime_density_integral B ε hB hε hε'
  refine ⟨2 * C1 + 2 * (147 / 4 * C2 ^ 2), max (max X1 X2) 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set z := Task506b.z0 X B ε
  set P := (Real.log X ^ B) ^ (-2 : ℤ) with hPdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hY0 : 0 < Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hP0 : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _) _
  have hPP : P ^ 2 = (Real.log X ^ B) ^ (-4 : ℤ) := by
    rw [hPdef, ← zpow_natCast, ← zpow_mul]
    norm_num
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu1
  have hsqW : Real.sqrt Y ≤ W := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)).trans hW1
  have hW0 : 0 < W := hsY.trans_le hsqW
  -- the discrete density and the error coefficient
  set D : ℕ → ℝ := fun m => ∑ p ∈ (Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m), 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))
  set I : ℕ → ℝ := fun m => f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ)
  set a := squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
    (fun m => ((D m : ℝ) : ℂ))
  set e : ℕ → ℂ := fun m => if χ = 1 then ((D m - I m : ℝ) : ℂ) else 0
  have hsplit : squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((I m : ℝ) : ℂ)) = fun m => a m + e m := by
    funext m
    simp only [a, e, squareCharacterCoefficient]
    split_ifs <;> push_cast <;> ring
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have he : ∀ m ∈ squareWindow Y, ‖e m‖ ≤ C2 * P := by
    intro m hm
    have hb := h2 X hx2 m hm
    simp only [e]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hb
    · rw [norm_zero]
      exact mul_nonneg hC2.le hP0
  have hE := additiveSquareEnergy_le_of_norm_le hY0 hu0 (mul_nonneg hC2.le hP0) e he
  have hfac : 2 * u / Real.sqrt Y + 1 ≤ 7 * W / Real.sqrt Y := by
    rw [div_add_one hsY.ne', div_le_div_iff_of_pos_right hsY]
    linarith
  have hfac0 : 0 ≤ 2 * u / Real.sqrt Y + 1 := by positivity
  have hE' : additiveSquareEnergy Y u e ≤ 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
    refine hE.trans ?_
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hstep : (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2 ≤ (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hfac (by positivity)) 2
    calc (Y - Y / 4) * (C2 * P * (2 * u / Real.sqrt Y + 1)) ^ 2
        ≤ (Y - Y / 4) * (C2 * P * (7 * W / Real.sqrt Y)) ^ 2 :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * P ^ 2 := by
          rw [mul_pow, div_pow, hsq]
          field_simp
          ring
      _ = 147 / 4 * C2 ^ 2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by rw [hPP]
  change additiveSquareEnergy Y u (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
      (fun m => ((I m : ℝ) : ℂ))) ≤ _
  rw [hsplit]
  refine (additiveSquareEnergy_add_le hY0.le a e).trans ?_
  have hA' : additiveSquareEnergy Y u a ≤ C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := hA
  nlinarith [hA', hE']

/-- The twin check against the S5-KG2 leaf. -/
example : type_of% @semiprime_fixed_energy_of_parts =
    type_of% @S5Semiprime.leaf_block_square_semiprime_fixed_energy := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime.additiveSquareEnergy_integrable
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime.additiveSquareEnergy_add_le
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime.card_square_window_le
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime.additiveSquareEnergy_le_of_norm_le
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Semiprime.semiprime_fixed_energy_of_parts

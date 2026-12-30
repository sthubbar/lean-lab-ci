/-
A second route to BHP1997 Theorem 1 from Dirichlet GRH.
Sources: Kaczorowski, Perelli and Pintz 1993, its 1995 corrigendum,
and Languasco and Perelli 1996 Section 5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.Thm2Sing
import LeanLab.DERZ1997.Statements
import LeanLab.ExceptionalSet.PrimePowers385
import LeanLab.ExceptionalSet.Counting385

namespace LeanLab.BHP1997.GrhRoute1227

open ArithmeticFunction Classical Filter Finset MeasureTheory
open LeanLab.ExceptionalSet.BG2026
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

private def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private def principal {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then 1 else 0

private def smoothedWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (X h t : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - principal χ) *
      (Real.exp (-(n : ℝ) / X) : ℂ)

private def smoothedFourierError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X η : ℝ) : ℂ :=
  (∑' n : ℕ, (((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) *
    (Real.exp (-(n : ℝ) / X) : ℂ) * phase ((n : ℝ) * η)) -
      principal χ / ((X : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (η : ℂ))

private def evenWindow (X H : ℝ) : Finset ℕ :=
  (Icc ⌈X⌉₊ ⌊X + H⌋₊).filter Even

private def correctedError (X : ℝ) (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) / X) * (r2 m - (m : ℝ) * Thm2.sing (m / 2)) + F m

/-- LEAF: HARD. Kaczorowski, Perelli and Pintz 1993 page 278 display 7,
with the exponential weight from Languasco and Perelli 1996 pages 359 and 360.
The Selberg integral of the centered character window runs over the real line.
CONDITIONAL on Dirichlet GRH. -/
theorem leaf_selberg_smoothed (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          C * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  sorry

/-- LEAF: MEDIUM. Languasco and Perelli 1996 page 360 display 25,
restricted to the moduli and arc widths used in the circle method.
CONDITIONAL on the smoothed Selberg integral. -/
theorem leaf_fourier_mean_square
    (hSelberg : ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖smoothedWindow χ X h t‖ ^ 2) ≤
          C * X * h * Real.log (2 * (q : ℝ) * X) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q) := by
  sorry

/-- LEAF: MEDIUM. The Fejer localization in the 1995 corrigendum pages 215 and 216,
display 18. The circle function includes the indicator of the minor arcs.
CONDITIONAL on integrability, periodicity and the local mass bound. -/
theorem leaf_fejer_localization :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
  sorry

/-- LEAF: HARD. Languasco and Perelli 1996 page 360 display 26 and the bound below it.
The major arc and singular series estimates use Kaczorowski, Perelli and Pintz 1993
pages 277 to 281, including Lemma 2. The minor arc localization uses the 1995
corrigendum. Use the fixed power range with exponent strictly between zero and one.
CONDITIONAL on the smoothed Fourier mean square and Fejer localization. -/
theorem leaf_corrected_energy
    (hFourier : ∃ C : ℝ, 0 < C ∧ ∀ (X Q : ℝ), 2 ≤ X → 1 ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q → (q : ℝ) * Q ≤ X →
        ∀ χ : DirichletCharacter ℂ q,
          (∫ η in -(1 / ((q : ℝ) * Q))..(1 / ((q : ℝ) * Q)),
            ‖smoothedFourierError χ X η‖ ^ 2) ≤
              C * X * Real.log X ^ 2 / ((q : ℝ) * Q))
    (hFejer : ∃ C : ℝ, 0 < C ∧ ∀ (X H M : ℝ) (f : ℝ → ℂ),
      0 ≤ X → 2 ≤ H → 0 ≤ M → Function.Periodic f 1 →
      IntegrableOn f (Set.Icc 0 1) →
      (∀ β : ℝ, (∫ t in (β - 1 / H)..(β + 1 / H), ‖f t‖) ≤ M) →
      (∑ m ∈ evenWindow X H,
        ‖∫ t in (0 : ℝ)..1, f t * phase (-(m : ℝ) * t)‖ ^ 2) ≤
          C * H * M * (∫ t in (0 : ℝ)..1, ‖f t‖))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3 := by
  sorry

/-- LEAF: EASY. Languasco and Perelli 1996 display 26 and BHP1997 page 6.
The smoothed main term has a uniform positive linear lower bound on the window. -/
theorem leaf_main_term :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 < X → ∀ m : ℕ, X ≤ m → (m : ℝ) ≤ 2 * X →
      c * X ≤ Real.exp (-(m : ℝ) / X) * ((m : ℝ) * Thm2.sing (m / 2)) := by
  refine ⟨Real.exp (-2) * (2 * Thm2.C2), by have := Thm2.C2_pos; positivity, ?_⟩
  intro X hX m hlo hhi
  have hC2 := Thm2.C2_pos
  have hsing : 2 * Thm2.C2 ≤ Thm2.sing (m / 2) := by
    unfold Thm2.sing
    exact le_mul_of_one_le_right (by have := Thm2.C2_pos; positivity)
      (LeanLab.ChenExplicit.one_le_oddFactor _)
  have hexp : Real.exp (-2) ≤ Real.exp (-(m : ℝ) / X) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_iff₀ hX).mpr (by linarith)
  calc
    Real.exp (-2) * (2 * Thm2.C2) * X = Real.exp (-2) * (X * (2 * Thm2.C2)) := by ring
    _ ≤ Real.exp (-(m : ℝ) / X) * ((m : ℝ) * Thm2.sing (m / 2)) := by
      gcongr

/-- LEAF: EASY. Kaczorowski, Perelli and Pintz 1993 page 276, passage from the
weighted count to the corollary. At an exceptional index the proper prime powers
contribute less than any fixed positive multiple of the index, eventually. -/
theorem leaf_prime_powers :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ¬ IsGoldbachSum m → |r2 m| ≤ ε * m := by
  intro ε hε
  have hlo := isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num)
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlo.bound (show 0 < ε / 4 by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with m hsmall hm hbad
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hweight : 0 ≤ r2 m := sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hlog : Real.log (m : ℝ) ^ 2 ≤ ε / 4 * Real.sqrt m := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_two,
      abs_of_nonneg (sq_nonneg (Real.log (m : ℝ))), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg (m : ℝ))] using hsmall
  rw [abs_of_nonneg hweight]
  calc r2 m ≤ 4 * Real.sqrt m * Real.log m ^ 2 := r2_le_sqrt_log_sq hm hbad
    _ ≤ 4 * Real.sqrt m * (ε / 4 * Real.sqrt m) := by gcongr
    _ = ε * (Real.sqrt m) ^ 2 := by ring
    _ = ε * m := by rw [Real.sq_sqrt hm0]

/-- LEAF: EASY. Languasco and Perelli 1996 page 360 after display 26,
the finite Chebyshev count on the same closed interval.
CONDITIONAL on the pointwise margin and energy bound. -/
theorem leaf_count {X H a B : ℝ} {f : ℕ → ℝ} (ha : 0 < a)
    (hlarge : ∀ m ∈ evenWindow X H, ¬ IsGoldbachSum m → a ≤ |f m|)
    (henergy : ∑ m ∈ evenWindow X H, (f m) ^ 2 ≤ B) :
    (exceptions X H : ℝ) ≤ B / a ^ 2 := by
  unfold exceptions
  apply count_from_energy (f := f) ha _ _ henergy
  · intro m hm
    obtain ⟨hmem, heven, _⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hmem, heven⟩
  · intro m hm
    obtain ⟨hmem, heven, hbad⟩ := mem_filter.mp hm
    exact hlarge m (mem_filter.mpr ⟨hmem, heven⟩) hbad

/-- Kaczorowski, Perelli and Pintz 1993 page 276 Corollary, in the fixed power range.
Languasco and Perelli 1996 page 360 derives this count from the corrected moment.
CONDITIONAL on the displayed corrected moment and its pointwise correction bound. -/
theorem exception_count_of_corrected_energy {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      (exceptions X (X ^ δ) : ℝ) ≤ K * X ^ (δ / 2) * Real.log X ^ 3 := by
  obtain ⟨c, hc, hmain⟩ := leaf_main_term
  obtain ⟨N₀, hpow⟩ := eventually_atTop.mp (leaf_prime_powers (c / 8) (by positivity))
  obtain ⟨C, hC, henergy⟩ := hmoment
  let K : ℝ := C / (c / 2) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hcorrection := (isLittleO_log_rpow_atTop (r := δ / 8) (by positivity)).bound
    (show 0 < c / (4 * C) by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [henergy, hcorrection, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (N₀ : ℝ)] with X henergy hcorrection hX hN₀
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hshort : X ^ δ ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hδ1.le
  have hroot : Real.sqrt (Real.log X * Real.log (X ^ δ)) ≤ Real.log X := by
    calc
      _ ≤ Real.sqrt (Real.log X ^ 2) := by
        rw [Real.log_rpow hX0]
        apply Real.sqrt_le_sqrt
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hlog.le hδ1.le) hlog.le
      _ = _ := Real.sqrt_sq hlog.le
  have hxcor : 0 < X ^ (δ / 8) := by positivity
  have hclog : Real.log X ≤ c / (4 * C) * X ^ (δ / 8) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos hxcor] using hcorrection
  obtain ⟨F, hF, henergy⟩ := henergy
  have hpoint : ∀ m ∈ evenWindow X (X ^ δ), ¬ IsGoldbachSum m →
      c / 2 * X ≤ |correctedError X F m| := by
    intro m hm hbad
    have hbounds := mem_Icc.mp (mem_filter.mp hm).1
    have hlo : X ≤ (m : ℝ) := Nat.ceil_le.mp hbounds.1
    have hhi : (m : ℝ) ≤ 2 * X :=
      ((Nat.le_floor_iff (by positivity : 0 ≤ X + X ^ δ)).mp hbounds.2).trans
        (by linarith)
    have hmN : N₀ ≤ m := by exact_mod_cast hN₀.trans hlo
    have hr := (le_abs_self (r2 m)).trans (hpow m hmN hbad)
    have hexp0 : 0 ≤ Real.exp (-(m : ℝ) / X) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-(m : ℝ) / X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le)
    have hr' : Real.exp (-(m : ℝ) / X) * r2 m ≤ c / 4 * X := by
      calc
        _ ≤ Real.exp (-(m : ℝ) / X) * (c / 8 * m) :=
          mul_le_mul_of_nonneg_left hr hexp0
        _ ≤ 1 * (c / 8 * m) :=
          mul_le_mul_of_nonneg_right hexp1 (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hhi hc.le]
    have hF' : |F m| ≤ c / 4 * X := by
      calc
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ)) := hF m hm
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) * Real.log X := by gcongr
        _ ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) * (c / (4 * C) * X ^ (δ / 8)) := by
          gcongr
        _ = c / 4 * X := by
          rw [← Real.rpow_mul hX0.le, show δ * (-1 / 8) = -(δ / 8) by ring,
            Real.rpow_neg hX0.le]
          field_simp
    have hneg : correctedError X F m ≤ -(c / 2 * X) := by
      unfold correctedError
      rw [mul_sub]
      linarith [hmain X hX0 m hlo hhi, (le_abs_self (F m)).trans hF']
    exact (by simpa only [neg_neg] using neg_le_neg hneg :
      c / 2 * X ≤ -correctedError X F m).trans (neg_le_abs _)
  have hcount := leaf_count (a := c / 2 * X) (by positivity) hpoint henergy
  convert hcount using 1
  rw [← Real.rpow_mul hX0.le, show δ * (1 / 2) = δ / 2 by ring]
  dsimp only [K]
  field_simp

/-- BHP1997 pages 1 and 2 and Languasco and Perelli 1996 page 360.
CONDITIONAL on the corrected moment and its correction bound at one positive power. -/
theorem theorem1_of_corrected_energy {δ : ℝ} (hδ : 0 < δ) (hδmin : δ < 11 / 160)
    (hmoment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∃ F : ℕ → ℝ,
        (∀ m ∈ evenWindow X (X ^ δ),
          |F m| ≤ C * X * (X ^ δ) ^ (-1 / 8 : ℝ) *
            Real.sqrt (Real.log X * Real.log (X ^ δ))) ∧
        (∑ m ∈ evenWindow X (X ^ δ), (correctedError X F m) ^ 2) ≤
          C * (X ^ δ) ^ (1 / 2 : ℝ) * X ^ 2 * Real.log X ^ 3) : Theorem1 := by
  have hδ1 : δ < 1 := by linarith
  intro θ hθ
  apply Decomp132.cover_short_intervals hδ hδ1 (hδmin.trans_le hθ)
  intro A hA
  obtain ⟨K, hK, hcount⟩ := exception_count_of_corrected_energy hδ hδ1 hmoment
  have hlogs := (isLittleO_log_rpow_rpow_atTop (s := δ / 2) (A + 3)
    (by positivity)).bound (show 0 < 1 / (2 * K) by positivity)
  have hfinal : ∀ᶠ X : ℝ in atTop,
      (exceptions X (X ^ δ) : ℝ) < X ^ δ / Real.log X ^ A := by
    filter_upwards [hcount, hlogs, eventually_ge_atTop (2 : ℝ)] with X hcount hlogs hX
    have hX0 : 0 < X := by linarith
    have hlog : 0 < Real.log X := Real.log_pos (by linarith)
    refine hcount.trans_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr ?_)
    have hxhalf : 0 < X ^ (δ / 2) := by positivity
    have hlogpow : Real.log X ^ (A + 3) ≤ 1 / (2 * K) * X ^ (δ / 2) := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
        abs_of_pos hxhalf] using hlogs
    have hmargin : K * Real.log X ^ (A + 3) < X ^ (δ / 2) := by
      have hh := mul_le_mul_of_nonneg_left hlogpow hK.le
      rw [← mul_assoc, show K * (1 / (2 * K)) = 1 / 2 by field_simp] at hh
      linarith
    have hstrict := mul_lt_mul_of_pos_right hmargin hxhalf
    rw [← Real.rpow_add hX0, show δ / 2 + δ / 2 = δ by ring] at hstrict
    rw [Real.rpow_add hlog, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hstrict
    convert hstrict using 1; ring
  exact eventually_atTop.mp hfinal

/-- BHP1997 page 1 Theorem 1, by the Languasco and Perelli 1996 repair.
CONDITIONAL on Dirichlet GRH and the four open analytic leaves above. -/
theorem theorem1_of_grh (hG : LeanLab.DERZ1997.GRH) : Theorem1 := by
  apply theorem1_of_corrected_energy (δ := 11 / 320) (by norm_num) (by norm_num)
  exact leaf_corrected_energy (leaf_fourier_mean_square (leaf_selberg_smoothed hG))
    leaf_fejer_localization (by norm_num) (by norm_num)

/-- BHP1997 page 1 display 1.2. The restricted convolution is the number of ordered
prime pairs in the two specified intervals whose sum is the target. -/
theorem display12_convolution_eq_card (I J : Finset ℕ) (N : ℕ) :
    Decomp132.convolution I J Decomp132.primeWeight Decomp132.primeWeight N =
      (((I ×ˢ J).filter fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N).card : ℝ) := by
  classical
  calc
    _ = ∑ p ∈ I ×ˢ J, if p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = N then (1 : ℝ) else 0 := by
      rw [Finset.sum_product]
      unfold Decomp132.convolution
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      by_cases hsum : k + m = N
      · by_cases hk : k.Prime <;> by_cases hm : m.Prime <;>
          simp [Decomp132.primeWeight, hk, hm, hsum]
      · simp [hsum]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

end

end LeanLab.BHP1997.GrhRoute1227

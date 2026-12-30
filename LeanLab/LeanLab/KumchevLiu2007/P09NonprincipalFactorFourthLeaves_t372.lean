import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment

/-!
Split leaves for `leaf_P09_nonprincipal_factor_fourth_moment_t369` in
`P09NonprincipalOneWidthLeaves_t369.lean`.
Decomposes the fourth moment of the twisted prime factor polynomial on the
enlarged middle band into the diagonal and off-diagonal decomposition, the
diagonal pair-count bound, the elementary small-exponent range `B < 1 / 10`,
and the off-diagonal oscillatory core for `1 / 10 ≤ B`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Class EASY. Step 1 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal and off-diagonal decomposition for the fourth moment of a prime
logarithmic polynomial: for any finite set `S` of primes, any coefficient
function `c` bounded in norm by one on `S`, and any real band endpoints `a`
and `b`, the integral of the fourth power of `logPolynomial S c t` over
`a ≤ |t| ≤ b` is at most the band integral of the diagonal pair count plus
the band integral of the real part of the off-diagonal double exponential sum. -/
theorem leaf_P09_factor_fourth_decompose_t372
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (a b : ℝ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, ‖logPolynomial S c t‖ ^ 4) ≤
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            (c x.1 * c x.2) * star (c y.1 * c y.2) *
              LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  let Q := S ×ˢ S
  let product : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let coeff : ℕ × ℕ → ℂ := fun x => c x.1 * c x.2
  let phase (t : ℝ) (x : ℕ × ℕ) :=
    LeanLab.PNTPort.LargeSieve.e (Real.log (product x : ℝ) * t)
  let band := {t : ℝ | a ≤ |t| ∧ |t| ≤ b}
  let diag : ℝ := ∑ x ∈ Q, ∑ y ∈ Q, if product x = product y then 1 else 0
  let off (t : ℝ) : ℝ := (∑ x ∈ Q, ∑ y ∈ Q,
    if product x = product y then 0 else coeff x * star (coeff y) *
      phase t x * star (phase t y)).re
  change (∫ t in band, ‖logPolynomial S c t‖ ^ 4) ≤
    (∫ _ in band, diag) + ∫ t in band, off t
  have hband : band ⊆ Set.Icc (-b) b := fun _ ht => abs_le.mp ht.2
  have hleftCont : Continuous (fun t => ‖logPolynomial S c t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hOffCont : Continuous off := by
    apply Complex.continuous_re.comp
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    by_cases h : product x = product y
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false, phase, LeanLab.PNTPort.LargeSieve.e, Complex.star_def]
      fun_prop
  have hleft : IntegrableOn (fun t => ‖logPolynomial S c t‖ ^ 4) band :=
    hleftCont.integrableOn_Icc.mono_set hband
  have hdiag : IntegrableOn (fun _ => diag) band :=
    continuous_const.integrableOn_Icc.mono_set hband
  have hoff : IntegrableOn off band := hOffCont.integrableOn_Icc.mono_set hband
  rw [← integral_add hdiag hoff]
  refine integral_mono hleft (hdiag.add hoff) fun t => ?_
  let A := fun x => coeff x * phase t x
  have hA (x : ℕ × ℕ) (hx : x ∈ Q) : ‖A x‖ ≤ 1 := by
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    dsimp [A, coeff, phase]
    rw [norm_mul, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one]
    simpa only [one_mul] using
      mul_le_mul (hc _ hx1) (hc _ hx2) (norm_nonneg _) zero_le_one
  have hsq : logPolynomial S c t ^ 2 = ∑ x ∈ Q, A x := by
    unfold logPolynomial
    rw [sq, Finset.sum_mul_sum]
    dsimp only [Q]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).ne_zero
    dsimp [A, coeff, phase, product]
    rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
    ring
  calc
    ‖logPolynomial S c t‖ ^ 4 =
        (logPolynomial S c t ^ 2 * star (logPolynomial S c t ^ 2)).re := by
      rw [Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re, ← Complex.sq_norm, norm_pow]
      ring
    _ = ∑ x ∈ Q, ∑ y ∈ Q, (A x * star (A y)).re := by
      rw [hsq, star_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum]
    _ ≤ ∑ x ∈ Q, ∑ y ∈ Q,
        ((if product x = product y then 1 else 0) +
          (if product x = product y then (0 : ℂ) else
            coeff x * star (coeff y) * phase t x * star (phase t y)).re) := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      by_cases h : product x = product y
      · simp only [h, ite_true, Complex.zero_re, add_zero]
        apply (Complex.re_le_norm _).trans
        rw [norm_mul, norm_star]
        simpa only [one_mul] using mul_le_mul (hA x hx) (hA y hy) (norm_nonneg _) zero_le_one
      · simp only [h, ite_false, zero_add]
        apply le_of_eq
        congr 1
        simp only [A, star_mul]
        ring
    _ = diag + off t := by simp only [diag, off, Finset.sum_add_distrib, Complex.re_sum]

/-- LEAF. Class EASY. Step 2 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal band bound for the prime factor fourth moment: for positive B and
epsilon, the integral over the enlarged frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
of the diagonal count of ordered prime pairs in `factorSupport (Real.sqrt Y) z0`
with equal product is at most half of `Y * P ^ (-12 : ℤ)` for all sufficiently
large X. Unique prime factorization bounds the diagonal count by `2 * S.card ^ 2`,
the band measure is at most `4 * T'`, and `Y ^ (7 / 8) * P ^ 8` is eventually
dominated by `Y * P ^ (-12) / 2`. -/
theorem leaf_P09_factor_fourth_diagonal_t372 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤
        Y * P ^ (-12 : ℤ) / 2 := by
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  have hSmall := (isLittleO_log_rpow_rpow_atTop (20 * B)
    (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).bound
      (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with X hSmallX hX hLog
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let E := Y ^ (1 / 8 : ℝ)
  let M := E ^ 2 * P ^ 2
  have hX0 : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX hθ.le
  have hP : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hP1 : 1 ≤ P := Real.one_le_rpow hLog hB.le
  have hE : 0 < E := Real.rpow_pos_of_pos hY _
  have hE1 : 1 ≤ E := Real.one_le_rpow hY1 (by norm_num)
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le _ _
  have hY8 : Y = E ^ 8 := by rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) (one_le_pow₀ hP1)
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = M
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    dsimp only [M]
    field_simp
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change Real.sqrt Y * P ^ 2 / E * P ^ 2 = _
    rw [hY2]
    field_simp <;> ring
  have hCard : (S.card : ℝ) ≤ 2 * M := by
    have hCardN : S.card ≤ ⌊M⌋₊ + 1 := by
      change ((Finset.range (⌊Real.sqrt Y / Task506b.z0 X B ε⌋₊ + 1)).filter _).card ≤ _
      rw [← Finset.card_range (n := ⌊M⌋₊ + 1), ← hMeq]
      exact Finset.card_filter_le _ _
    have hCast : (S.card : ℝ) ≤ (⌊M⌋₊ : ℝ) + 1 := by exact_mod_cast hCardN
    linarith [Nat.floor_le (by linarith : 0 ≤ M)]
  let Q := S ×ˢ S
  let D : ℝ := ∑ x ∈ Q, ∑ y ∈ Q, if x.1 * x.2 = y.1 * y.2 then 1 else 0
  have hPrime : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2.1
  have hD : D ≤ 2 * (S.card : ℝ) ^ 2 := by
    calc
      D ≤ ∑ _ ∈ Q, (2 : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
        have hSub : Q.filter (fun y => x.1 * x.2 = y.1 * y.2) ⊆ {x, x.swap} := by
          intro y hy
          obtain ⟨hy, hEq⟩ := Finset.mem_filter.mp hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
          rcases prime_mul_eq_prime_mul_x4f9 (hPrime _ hy1) (hPrime _ hy2)
              (hPrime _ hx1) (hPrime _ hx2) hEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_le_two
      _ = 2 * (S.card : ℝ) ^ 2 := by
        simp only [Q, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
        ring
  have hD0 : 0 ≤ D := by
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> norm_num
  have hD8 : D ≤ 8 * M ^ 2 := by
    calc
      D ≤ 2 * (S.card : ℝ) ^ 2 := hD
      _ ≤ 2 * (2 * M) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard 2) (by norm_num)
      _ = 8 * M ^ 2 := by ring
  have hT0 : 0 ≤ T' := by rw [hTeq]; positivity
  have hP20 : P ^ 20 = Real.log X ^ (20 * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
    congr 1
    push_cast
    ring
  have hBig : 64 * P ^ 20 ≤ E := by
    rw [hP20, show E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) from
      (Real.rpow_mul hX0.le _ _).symm]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log X) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hSmallX
    linarith
  let band := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'}
  have hVolume : volume.real band ≤ 4 * T' := by
    refine (measureReal_mono (s₂ := Set.Icc (-(2 * T')) (2 * T'))
      (fun _ ht => abs_le.mp ht.2) (measure_Icc_lt_top (μ := volume)).ne).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  change (∫ _ in band, D) ≤ _
  rw [setIntegral_const, smul_eq_mul]
  calc
    volume.real band * D ≤ (4 * T') * (8 * M ^ 2) :=
      mul_le_mul hVolume hD8 hD0 (by positivity)
    _ = 32 * E ^ 7 * P ^ 8 := by rw [hTeq]; dsimp only [M]; ring
    _ ≤ Y * P ^ (-12 : ℤ) / 2 := by
      rw [hY8, zpow_neg, zpow_ofNat]
      rw [show E ^ 8 * (P ^ 12)⁻¹ / 2 = E ^ 8 / (2 * P ^ 12) by field_simp]
      apply (le_div_iff₀ (by positivity)).2
      calc
        32 * E ^ 7 * P ^ 8 * (2 * P ^ 12) = E ^ 7 * (64 * P ^ 20) := by ring
        _ ≤ E ^ 7 * E := mul_le_mul_of_nonneg_left hBig (by positivity)
        _ = E ^ 8 := by ring

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Small-exponent fourth moment on the enlarged middle band: for `0 < B < 1 / 10`
and positive `ε`, the Chebyshev prime count and the Montgomery-Vaughan mean
value theorem applied to the square of the prime factor polynomial bound the
fourth moment over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` by `Y * P ^ (-12 : ℤ)` for all
sufficiently large X and every primitive Dirichlet character of modulus `q ≥ 2`
up to `P`. -/
theorem leaf_P09_factor_fourth_small_B_t372 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [factor_fourth_moment_small_B_wide956 B ε hB hB' hε] with X hWide
  intro Y P T' q _ _ χ _
  have hCont : Continuous (fun t : ℝ =>
      ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
        (fun p => χ p) t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact (setIntegral_mono_set hCont.integrableOn_Icc
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun _ ht => abs_le.mp ht.2)).trans (hWide q χ)

/-- LEAF. Class MEDIUM. Step 4 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Off-diagonal oscillatory fourth-moment bound for `1 / 10 ≤ B`: for positive `ε`
at most `7 / 18`, every conductor `q` from `2` to `P`, and every primitive
Dirichlet character `χ` modulo `q`, the band integral over
`P ^ 64 / 2 ≤ |t| ≤ 2 * T'` of the real part of the off-diagonal double
exponential sum for `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)` is at
most `Y * P ^ (-12 : ℤ) / 2` for all sufficiently large X. -/
theorem leaf_P09_factor_fourth_offdiag_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
                (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
                  LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
                  star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
            Y * P ^ (-12 : ℤ) / 2 := by
  sorry

end

end LeanLab.KumchevLiu2007.BlockSplit628

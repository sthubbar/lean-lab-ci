import LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight
import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2Aux
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
Second split of the two LEAFs of `Decomp536aSplitMass`, burst-20261122, session S123.
Ramare 2013 page 118 Lemmas 4.2 and 4.3.
`low_reciprocal_mass` is reduced to the verified Riemann hypothesis up to height
2.44 * 10 ^ 12 and the critical line form of the Lemma 4.3 sum, using the proved
identity |rho (rho - 1)| = 1/4 + gamma ^ 2 on the critical line.
`high_reciprocal_mass` is reduced to the Lemma 4.2 tail bound for the sum of
1/gamma ^ 2, using the proved bound |rho (rho - 1)| >= gamma ^ 2.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp536aSplitMassP2

/-- Proved helper: every critical-line reciprocal-mass summand is nonnegative. -/
theorem critical_line_summand_nonneg (z : ℂ) :
    0 ≤ (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2) := by
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · positivity

/-- LEAF: Ramare 2013 page 118, the verified Riemann hypothesis input used for
Lemma 4.3: every nontrivial zero of height at most 2.44 * 10 ^ 12 lies on the
critical line. Cited computation, Platt and Trudgian 2021 verify RH up to 3 * 10 ^ 12.
CONDITIONAL ON the open Platt and Trudgian upper-right certificate. -/
theorem verified_rh_low (z : ℂ)
    (hz : riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2.44 * 10 ^ 12) :
    z.re = 1 / 2 := by
  exact Decomp536aVerifiedHeight.ramare_verified_height_of_upper_right
    Decomp536aVerifiedHeight.platt_trudgian_upper_right z hz

/-- Proved helper: on the critical line `2 * (1 / z).re = 1 / (1 / 4 + z.im ^ 2)`.
This is the critical-line form of Ramare 2013 page 118, Lemma 4.3. -/
theorem two_re_inv_of_re_half (z : ℂ) (h : z.re = 1 / 2) :
    2 * (1 / z).re = 1 / (1 / 4 + z.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, h]
  have hp : (0 : ℝ) < 1 / 4 + z.im ^ 2 := by positivity
  field_simp
  ring

/-- LEAF: Ramare 2013 page 118 Lemma 4.3 on the critical line: the sum over all
nontrivial zeros of 1/(rho (1 - rho)) equals 2 + gamma - log 4 pi, about 0.046191,
with positive terms, which on the critical line are 1/(1/4 + gamma ^ 2); hence every
finite set of zeros on the critical line has weighted mass at most 0.0462.
Class HARD. -/
theorem critical_line_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ z.re = 1 / 2) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2)) ≤ 0.0462 := by
  have hsum_nonneg : 0 ≤
      ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2) :=
    Finset.sum_nonneg fun z hz => critical_line_summand_nonneg z
  have hglobal : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) /
      (1 / 4 + z.im ^ 2)) ≤ 0.0462 := by
    -- Ramare 2013 page 118, Lemma 4.3: rewrite each critical-line summand as
    -- `ord * (2 * (1 / z).re)` and bound the finite subsum by the global zero sum
    -- `∑_ρ ord(ρ) * (2 * (1/ρ).re) = 2 + γ - log 4π < 0.0462`.
    have heq : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) /
        (1 / 4 + z.im ^ 2)) =
        ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / z).re) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [two_re_inv_of_re_half z (hs z hz).2, div_eq_mul_one_div]
    rw [heq]
    have hm := lemma43_zero_mass_proof s (fun z hz => by
      refine ⟨(hs z hz).1, ?_, ?_⟩ <;> rw [(hs z hz).2] <;> norm_num)
    linarith [lemma43_constant_lt]
  exact hglobal

/-- Euler–Maclaurin leading-term estimate from the ported `riemannZeta1`:
`|ζ s - (1 + 1/(s-1))| ≤ ‖s‖ / re s` for `0 < re s`, `s ≠ 1`. -/
private theorem zeta_sub_leading_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (1 + 1 / (s - 1))‖ ≤ ‖s‖ / s.re := by
  have domBound {x : ℝ} (hu : x ∈ Set.Ioi 1) :
      |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : MeasureTheory.Integrable (fun x : ℝ => x ^ (-s.re - 1))
      (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / s.re := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
    simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hI]
    refine MeasureTheory.integral_mono_ae (domIntegral.mono' (((measurable_fract).abs.mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
          using domBound hx)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_abs, norm_norm]
    exact domBound hx
  have hmul : ‖s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)
  rw [ZetaAltFormula hs hs1, riemannZeta1]
  have heq : (1 + 1 / (s - 1) -
        s * ∫ (u : ℝ) in Set.Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) -
        (1 + 1 / (s - 1)) = -(s * ∫ (u : ℝ) in Set.Ioi 1,
          (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    ring
  rw [heq, norm_neg]
  exact hmul

/-- `‖ζ (3/2)‖ ≤ 4`. -/
private theorem norm_zeta_three_halves_le : ‖riemannZeta ((3 : ℂ) / 2)‖ ≤ 4 := by
  have h := zeta_sub_leading_le (s := ((3 : ℂ) / 2)) (by norm_num) (by norm_num)
  have hden : ((3 : ℂ) / 2 - 1) = (1 / 2 : ℂ) := by norm_num
  have hc : (1 + 1 / ((3 : ℂ) / 2 - 1)) = (3 : ℂ) := by
    rw [hden]
    norm_num
  rw [hc] at h
  have hb : ‖((3 : ℂ) / 2)‖ / ((3 : ℂ) / 2).re ≤ 1 := by
    have hre : ((3 : ℂ) / 2).re = 3 / 2 := by norm_num
    rw [hre, norm_div]
    simp
  have h1 : ‖riemannZeta ((3 : ℂ) / 2) - (3 : ℂ)‖ ≤ 1 := le_trans h hb
  calc ‖riemannZeta ((3 : ℂ) / 2)‖
      = ‖(riemannZeta ((3 : ℂ) / 2) - 3) + 3‖ := by ring_nf
    _ ≤ ‖riemannZeta ((3 : ℂ) / 2) - 3‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 3 := by
        have h3 : ‖(3 : ℂ)‖ = 3 := by simp
        rw [h3]
        linarith
    _ = 4 := by norm_num

/-- `1/2 ≤ ‖ζ 3‖`, from the real part. -/
private theorem half_le_norm_zeta_three : (1 / 2 : ℝ) ≤ ‖riemannZeta 3‖ := by
  have h := zeta_sub_leading_le (s := (3 : ℂ)) (by norm_num) (by norm_num)
  have hden : ((3 : ℂ) - 1) = (2 : ℂ) := by norm_num
  have hc : (1 + 1 / ((3 : ℂ) - 1)) = (3 : ℂ) / 2 := by
    rw [hden]
    norm_num
  rw [hc] at h
  have hre : (3 : ℂ).re = 3 := by simp
  have hb : ‖(3 : ℂ)‖ / (3 : ℂ).re ≤ 1 := by
    rw [hre]
    simp
  have hle : ‖riemannZeta 3 - (3 : ℂ) / 2‖ ≤ 1 := le_trans h hb
  have h1 : |(riemannZeta 3 - (3 : ℂ) / 2).re| ≤ ‖riemannZeta 3 - (3 : ℂ) / 2‖ :=
    Complex.abs_re_le_norm _
  have h2 : (riemannZeta 3 - (3 : ℂ) / 2).re = (riemannZeta 3).re - 3 / 2 := by
    simp
  rw [h2] at h1
  have h3 := (abs_le.mp (le_trans h1 hle)).1
  have hre3 : (1 / 2 : ℝ) ≤ (riemannZeta 3).re := by linarith
  exact hre3.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

/-- `1/8 ≤ m₀ = ‖ζ 3 / ζ (3/2)‖`. -/
private theorem m0_ge : (1 / 8 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.m0 := by
  have h1 := half_le_norm_zeta_three
  have h2 := norm_zeta_three_halves_le
  have hb : 0 < ‖riemannZeta ((3 : ℂ) / 2)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  unfold LeanLab.PNTPort.ZetaZeros.m0
  rw [norm_div, le_div_iff₀ hb]
  nlinarith

/-- The explicit constant of the Jensen window count: `log B(t) ≤ log |t| + 7`. -/
private theorem log_Bz_le (t : ℝ) (ht : 3 ≤ |t|) :
    Real.log (LeanLab.PNTPort.ZetaZeros.Bz t) ≤ Real.log |t| + 7 := by
  have hm0pos : 0 < LeanLab.PNTPort.ZetaZeros.m0 := LeanLab.PNTPort.ZetaZeros.m0_pos
  have h1 : (0 : ℝ) < 62 + 20 * |t| := by
    have := abs_nonneg t; linarith
  have hsplit : Real.log (LeanLab.PNTPort.ZetaZeros.Bz t) =
      Real.log (62 + 20 * |t|) - Real.log LeanLab.PNTPort.ZetaZeros.m0 := by
    unfold LeanLab.PNTPort.ZetaZeros.Bz
    exact Real.log_div h1.ne' hm0pos.ne'
  have ht0 : (0 : ℝ) < |t| := by linarith
  have h2 : 62 + 20 * |t| ≤ 60 * |t| := by linarith
  have h3 : Real.log (62 + 20 * |t|) ≤ Real.log (60 * |t|) := Real.log_le_log h1 h2
  have h4 : Real.log (60 * |t|) = Real.log 60 + Real.log |t| :=
    Real.log_mul (by norm_num) (ne_of_gt ht0)
  have h5 : -Real.log LeanLab.PNTPort.ZetaZeros.m0 ≤ Real.log 8 := by
    have hm : (1 / 8 : ℝ) ≤ LeanLab.PNTPort.ZetaZeros.m0 := m0_ge
    have hl : Real.log (1 / 8) ≤ Real.log LeanLab.PNTPort.ZetaZeros.m0 :=
      Real.log_le_log (by norm_num) hm
    have h18 : Real.log (1 / 8 : ℝ) = -Real.log 8 := by
      rw [show (1 / 8 : ℝ) = 8⁻¹ by norm_num, Real.log_inv]
    linarith
  have h6 : Real.log 60 + Real.log 8 ≤ 7 := by
    have hsum : Real.log 60 + Real.log 8 = Real.log 480 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hsum, Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 480)]
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (2.718 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
    have hnum : (480 : ℝ) ≤ 2.718 ^ 7 := by norm_num
    rw [h7]
    linarith
  linarith

/-- The lab's Jensen window count with its constant made explicit:
zeros of `ζ` on the critical half strip within `2/5` of height `t`, with multiplicity,
number at most `(log |t| + 7) / log (29/22)`. -/
private theorem window_mass_le (t : ℝ) (ht : 3 ≤ |t|) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ |ρ.im - t| ≤ 2 / 5) :
    (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (Real.log |t| + 7) / Real.log (29 / 22) := by
  classical
  have hfinZ := finiteSetOfZeros_mono
    (show (11 / 15 : ℝ) < 1 by norm_num) (LeanLab.PNTPort.ZetaZeros.fz_finite_zeros ht)
  have himage : s.image (LeanLab.PNTPort.ZetaZeros.affInv t) ⊆ hfinZ.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    rw [Set.Finite.mem_toFinset]
    exact LeanLab.PNTPort.ZetaZeros.affInv_mem ht (hs ρ hρ)
  have hinj : ∀ a ∈ s, ∀ b ∈ s,
      LeanLab.PNTPort.ZetaZeros.affInv t a = LeanLab.PNTPort.ZetaZeros.affInv t b → a = b := by
    intro a _ b _ hab
    have h := congr_arg (LeanLab.PNTPort.ZetaZeros.aff t) hab
    rwa [LeanLab.PNTPort.ZetaZeros.aff_affInv, LeanLab.PNTPort.ZetaZeros.aff_affInv] at h
  have hsum1 : (∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
        (analyticOrderNatAt riemannZeta (LeanLab.PNTPort.ZetaZeros.aff t z) : ℝ)) =
      ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun ρ _ => by rw [LeanLab.PNTPort.ZetaZeros.aff_affInv]
  have hstep : (∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
        (analyticOrderNatAt riemannZeta (LeanLab.PNTPort.ZetaZeros.aff t z) : ℝ)) =
      ∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
        (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    have hnorm : ‖LeanLab.PNTPort.ZetaZeros.affInv t ρ‖ ≤ 11 / 15 :=
      (LeanLab.PNTPort.ZetaZeros.affInv_mem ht (hs ρ hρ)).1
    rw [LeanLab.PNTPort.ZetaZeros.ord_fz ht (by linarith), LeanLab.PNTPort.ZetaZeros.aff_affInv]
  have hle : (∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
        (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ)) ≤
      ∑ z ∈ hfinZ.toFinset, (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg himage (fun z _ _ => Nat.cast_nonneg _)
  have hbig := LeanLab.PNTPort.ZetaZeros.fz_count (t := t) ht
  calc (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ))
      = ∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
          (analyticOrderNatAt riemannZeta (LeanLab.PNTPort.ZetaZeros.aff t z) : ℝ) := hsum1.symm
    _ = ∑ z ∈ s.image (LeanLab.PNTPort.ZetaZeros.affInv t),
          (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) := hstep
    _ ≤ ∑ z ∈ hfinZ.toFinset, (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) := hle
    _ ≤ Real.log (LeanLab.PNTPort.ZetaZeros.Bz t) / Real.log (29 / 22) := hbig
    _ ≤ (Real.log |t| + 7) / Real.log (29 / 22) :=
        div_le_div_of_nonneg_right (log_Bz_le t ht) (Real.log_pos (by norm_num)).le

/-! ### Stage 2: the covering arithmetic of the dyadic band -/

/-- The fractional-part arithmetic behind the window covering. -/
private theorem cover_arith {u : ℝ} (hu : 0 ≤ u) :
    |4 / 5 * (u - (Nat.floor u : ℝ)) - 2 / 5| ≤ 2 / 5 := by
  have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu
  have h2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
  have h3 : (0 : ℝ) ≤ u - (Nat.floor u : ℝ) := by linarith
  have h4 : u - (Nat.floor u : ℝ) < 1 := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- The window index of a height in the band `(X, 2X]`. -/
private theorem band_cover (X : ℝ) (hX : 3 ≤ X) (ρ : ℂ) (h1 : X < |ρ.im|) (h2 : |ρ.im| ≤ 2 * X) :
    ∃ b ∈ (Finset.range 2) ×ˢ (Finset.range (Nat.ceil (5 * X / 4) + 1)),
      |ρ.im - (if b.1 = 0 then (X + 2 / 5 + 4 / 5 * (b.2 : ℝ))
        else -(X + 2 / 5 + 4 / 5 * (b.2 : ℝ)))| ≤ 2 / 5 := by
  have hXpos : (0 : ℝ) < X := by linarith
  have hceil : (5 * X / 4 : ℝ) ≤ (Nat.ceil (5 * X / 4) : ℝ) := Nat.le_ceil _
  have hceil2 : ((Nat.ceil (5 * X / 4) : ℕ) : ℝ) < Nat.ceil (5 * X / 4) + 1 := by
    push_cast; linarith
  rcases lt_or_ge 0 ρ.im with hpos | hneg
  · -- positive height
    have habs : |ρ.im| = ρ.im := abs_of_pos hpos
    rw [habs] at h1 h2
    have hu0 : (0 : ℝ) ≤ (ρ.im - X) * 5 / 4 := by nlinarith
    have hu2 : (ρ.im - X) * 5 / 4 ≤ 5 * X / 4 := by nlinarith
    set u : ℝ := (ρ.im - X) * 5 / 4 with hu
    have hk : ((Nat.floor ((|ρ.im| - X) * 5 / 4) : ℕ) : ℝ) < (Nat.ceil (5 * X / 4) + 1 : ℕ) := by
      have h : (Nat.floor ((|ρ.im| - X) * 5 / 4) : ℝ) ≤ (ρ.im - X) * 5 / 4 := by
        rw [habs]; exact Nat.floor_le hu0
      have : ((Nat.floor ((|ρ.im| - X) * 5 / 4) : ℕ) : ℝ) ≤ 5 * X / 4 := le_trans h hu2
      have h2' : ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) = (Nat.ceil (5 * X / 4) : ℝ) + 1 := by
        push_cast <;> ring
      rw [h2']
      linarith
    refine ⟨(0, Nat.floor ((|ρ.im| - X) * 5 / 4)), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by norm_num, by exact_mod_cast hk⟩
    · rw [show ((0, Nat.floor ((|ρ.im| - X) * 5 / 4)) : ℕ × ℕ).1 = 0 from rfl,
        if_pos rfl]
      have hkey := cover_arith hu0
      have hfl : Nat.floor ((|ρ.im| - X) * 5 / 4) = Nat.floor u := by rw [hu, habs]
      have hrepr : ρ.im = X + 4 / 5 * u := by rw [hu] <;> ring
      have heq : ρ.im - (X + 2 / 5 + 4 / 5 * ((Nat.floor ((|ρ.im| - X) * 5 / 4) : ℕ) : ℝ))
          = 4 / 5 * (u - (Nat.floor u : ℝ)) - 2 / 5 := by
        rw [hfl, hrepr]
        ring
      rw [heq]
      exact hkey
  · -- negative height
    have hlt : ρ.im < 0 := lt_of_le_of_ne hneg (by
      intro h; rw [h] at h1; simp at h1; linarith)
    have habs : |ρ.im| = -ρ.im := abs_of_neg hlt
    rw [habs] at h1 h2
    have hu0 : (0 : ℝ) ≤ (-ρ.im - X) * 5 / 4 := by nlinarith
    have hu2 : (-ρ.im - X) * 5 / 4 ≤ 5 * X / 4 := by nlinarith
    set u : ℝ := (-ρ.im - X) * 5 / 4 with hu
    have hk : ((Nat.floor ((-ρ.im - X) * 5 / 4) : ℕ) : ℝ) < (Nat.ceil (5 * X / 4) + 1 : ℕ) := by
      have h : (Nat.floor ((-ρ.im - X) * 5 / 4) : ℝ) ≤ (-ρ.im - X) * 5 / 4 := Nat.floor_le hu0
      have : ((Nat.floor ((-ρ.im - X) * 5 / 4) : ℕ) : ℝ) ≤ 5 * X / 4 := le_trans h hu2
      have h2' : ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) = (Nat.ceil (5 * X / 4) : ℝ) + 1 := by
        push_cast <;> ring
      rw [h2']
      linarith
    refine ⟨(1, Nat.floor ((-ρ.im - X) * 5 / 4)), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by norm_num, by exact_mod_cast hk⟩
    · rw [show ((1, Nat.floor ((-ρ.im - X) * 5 / 4)) : ℕ × ℕ).1 = 1 from rfl,
        if_neg (by norm_num : ¬ (1 : ℕ) = 0)]
      have hkey := cover_arith hu0
      have hfl : Nat.floor ((-ρ.im - X) * 5 / 4) = Nat.floor u := by rw [hu]
      have hrepr : ρ.im = -X - 4 / 5 * u := by rw [hu] <;> ring
      have heq : ρ.im - -(X + 2 / 5 + 4 / 5 * ((Nat.floor ((-ρ.im - X) * 5 / 4) : ℕ) : ℝ))
          = -(4 / 5 * (u - (Nat.floor u : ℝ)) - 2 / 5) := by
        rw [hfl, hrepr]
        ring
      rw [heq, abs_neg]
      exact hkey


/-! ### Stage 3: fiberwise window sum, band count, band mass, dyadic induction -/

private theorem log_T0_le_dev : Real.log (((2.44 : ℝ) * 10 ^ 12)) ≤ 29 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.7 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 := pow_le_pow_left₀ (by norm_num) h1 29
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2 ⊢
  linarith

private theorem log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul] <;> norm_num
  rw [h2]
  nlinarith

private theorem log_29_22_ge : (7 / 29 : ℝ) ≤ Real.log (29 / 22) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 22 / 29 by norm_num)
  have hinv : Real.log (29 / 22) = -Real.log (22 / 29) := by
    rw [← Real.log_inv]
    norm_num
  rw [hinv]
  linarith

set_option maxHeartbeats 1000000

/-- Zeros of `ζ` with `1/2 ≤ Re ρ` in the band `(X, 2X]`, with multiplicity,
number at most `2 N log X` where `N` counts the windows. -/
private theorem band_count_half (X : ℝ) (hX : 3 ≤ X) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ X < |ρ.im| ∧ |ρ.im| ≤ 2 * X) :
    (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      2 * ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) * ((Real.log X + 9) / Real.log (29 / 22)) := by
  classical
  have hXpos : (0 : ℝ) < X := by linarith
  have hlog : (0 : ℝ) < Real.log (29 / 22) := Real.log_pos (by norm_num)
  set N : ℕ := Nat.ceil (5 * X / 4) + 1 with hN
  set Idx : Finset (ℕ × ℕ) := (Finset.range 2) ×ˢ (Finset.range N) with hIdx
  set tt : ℕ × ℕ → ℝ := fun p =>
    if p.1 = 0 then (X + 2 / 5 + 4 / 5 * (p.2 : ℝ)) else -(X + 2 / 5 + 4 / 5 * (p.2 : ℝ))
    with htt
  have hex0 : ∀ ρ ∈ s, ∃ b ∈ Idx, |ρ.im - tt b| ≤ 2 / 5 := by
    intro ρ hρ
    obtain ⟨-, -, hlt, hle⟩ := hs ρ hρ
    obtain ⟨b, hb, hwin⟩ := band_cover X hX ρ hlt hle
    exact ⟨b, by rw [hIdx, hN]; exact hb, by simpa only [htt] using hwin⟩
  have hex : ∀ ρ : ℂ, ∃ b ∈ Idx, (ρ ∈ s → |ρ.im - tt b| ≤ 2 / 5) := by
    intro ρ
    by_cases hρ : ρ ∈ s
    · obtain ⟨b, hb, hw⟩ := hex0 ρ hρ
      exact ⟨b, hb, fun _ => hw⟩
    · exact ⟨(0, 0), by
        rw [hIdx, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by norm_num, by rw [hN]; exact Nat.succ_pos _⟩, fun h => absurd h hρ⟩
  choose kf hmem hwin using hex
  have htt3 : ∀ b ∈ Idx, (3 : ℝ) ≤ |tt b| ∧ |tt b| ≤ 3 * X := by
    intro b hb
    rw [hIdx, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hb
    obtain ⟨-, hb2⟩ := hb
    have hb2' : ((b.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hb2
    have hNle : (N : ℝ) ≤ 5 * X / 4 + 2 := by
      have hcast : (N : ℝ) = (Nat.ceil (5 * X / 4) : ℝ) + 1 := by
        rw [hN]; push_cast <;> ring
      rw [hcast]
      have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 5 * X / 4 by positivity)
      linarith
    have harg : |tt b| = X + 2 / 5 + 4 / 5 * (b.2 : ℝ) := by
      simp only [htt]
      by_cases h : b.1 = 0
      · rw [if_pos h]; exact abs_of_pos (by positivity)
      · rw [if_neg h, abs_neg]; exact abs_of_pos (by positivity)
    rw [harg]
    constructor <;> nlinarith [hb2', hNle]
  have hfib : (∑ b ∈ Idx, ∑ a ∈ s.filter (fun a => kf a = b),
        (analyticOrderNatAt riemannZeta a : ℝ)) =
      ∑ a ∈ s, (analyticOrderNatAt riemannZeta a : ℝ) :=
    Finset.sum_fiberwise_of_maps_to (fun i _ => hmem i) _
  rw [← hfib]
  calc ∑ b ∈ Idx, ∑ a ∈ s.filter (fun a => kf a = b), (analyticOrderNatAt riemannZeta a : ℝ)
      ≤ ∑ b ∈ Idx, ((Real.log |tt b| + 7) / Real.log (29 / 22)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        refine window_mass_le (tt b) (htt3 b hb).1 _ ?_
        intro a ha
        rw [Finset.mem_filter] at ha
        exact ⟨(hs a ha.1).1, (hs a ha.1).2.1, by rw [← ha.2]; exact hwin a ha.1⟩
    _ ≤ ∑ b ∈ Idx, ((Real.log X + 9) / Real.log (29 / 22)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        apply div_le_div_of_nonneg_right _ hlog.le
        have h3X : Real.log (3 * X) = Real.log 3 + Real.log X :=
          Real.log_mul (by norm_num) (ne_of_gt hXpos)
        have hle := Real.log_le_log (by linarith [(htt3 b hb).1] : (0 : ℝ) < |tt b|)
          (htt3 b hb).2
        have h3 := log_three_le_two
        linarith
    _ = (Idx.card : ℝ) * ((Real.log X + 9) / Real.log (29 / 22)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) * ((Real.log X + 9) / Real.log (29 / 22)) := by
        rw [hIdx, hN, Finset.card_product, Finset.card_range, Finset.card_range]
        push_cast
        ring

/-- Full band count, both halves of the critical strip by `ρ ↦ 1 - ρ`. -/
private theorem band_count_le (X : ℝ) (hX : 3 ≤ X) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ X < |ρ.im| ∧ |ρ.im| ≤ 2 * X) :
    (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      4 * ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) * ((Real.log X + 9) / Real.log (29 / 22)) := by
  classical
  set W : ℝ := 2 * ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) * ((Real.log X + 9) / Real.log (29 / 22))
    with hW
  have hhalf : ∀ u : Finset ℂ, (∀ ρ ∈ u, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ X < |ρ.im| ∧
      |ρ.im| ≤ 2 * X) → (∑ ρ ∈ u, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ W := by
    intro u hu
    exact band_count_half X hX u hu
  rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ : ℂ => (1 / 2 : ℝ) ≤ ρ.re)]
  have hA : (∑ ρ ∈ s.filter (fun ρ : ℂ => (1 / 2 : ℝ) ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ W := by
    refine hhalf _ ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, hre, hlt, hle1, hle2⟩ := hs ρ hρ.1
    exact ⟨hz, hρ.2, hle1, hle2⟩
  have hB : (∑ ρ ∈ s.filter (fun ρ : ℂ => ¬ (1 / 2 : ℝ) ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ W := by
    have himg : (∑ ρ ∈ s.filter (fun ρ : ℂ => ¬ (1 / 2 : ℝ) ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ z ∈ (s.filter (fun ρ : ℂ => ¬ (1 / 2 : ℝ) ≤ ρ.re)).image (fun ρ => 1 - ρ),
          (analyticOrderNatAt riemannZeta z : ℝ) := by
      have hinjB : Set.InjOn (fun ρ : ℂ => 1 - ρ)
          (s.filter (fun ρ : ℂ => ¬ (1 / 2 : ℝ) ≤ ρ.re)) := by
        intro a _ b _ hab
        have h1 : (1 : ℂ) + (-a) = 1 + (-b) := by simpa [sub_eq_add_neg] using hab
        exact neg_inj.mp (add_left_cancel h1)
      rw [Finset.sum_image hinjB]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, hre, hlt, hle⟩ := hs ρ hρ.1
      rw [LeanLab.PNTPort.ZetaZeros.ord_one_sub hre hlt]
    rw [himg]
    refine hhalf _ ?_
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz0, hre, hlt, hle⟩ := hs ρ hρ.1
    have hlt2 : ρ.re < 1 / 2 := not_le.mp hρ.2
    have hre2 : (1 - ρ).re = 1 - ρ.re := by simp
    have him2 : (1 - ρ).im = -ρ.im := by simp
    refine ⟨LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero hre hlt hz0, ?_, ?_, ?_⟩
    · rw [hre2]; linarith
    · rw [him2, abs_neg]; exact hle.1
    · rw [him2, abs_neg]; exact hle.2
  have hsum : 4 * ((Nat.ceil (5 * X / 4) + 1 : ℕ) : ℝ) * ((Real.log X + 9) / Real.log (29 / 22))
      = 2 * W := by
    rw [hW]
    ring
  rw [hsum]
  linarith

/-- The explicit numerical core of the band estimate. -/
private theorem band_numeric (K : ℕ) :
    4 * ((Nat.ceil (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4) + 1 : ℕ) : ℝ) *
        ((Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22)) /
        (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 ≤ (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := by
  have hX0 : (0 : ℝ) < ((2.44 : ℝ) * 10 ^ 12) := by norm_num
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  have hpK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hlogpos : (0 : ℝ) < Real.log (29 / 22) := Real.log_pos (by norm_num)
  -- ceiling
  have hceil : ((Nat.ceil (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4) + 1 : ℕ) : ℝ) ≤
      5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2 := by
    have hcast : ((Nat.ceil (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4) + 1 : ℕ) : ℝ) =
        (Nat.ceil (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4) : ℝ) + 1 := by push_cast <;> ring
    rw [hcast]
    have hc := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ 5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 by positivity)
    linarith
  -- logarithm
  have hlogX : Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ≤ (K : ℝ) + 29 := by
    have h1 : Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) =
        (K : ℝ) * Real.log 2 + Real.log (((2.44 : ℝ) * 10 ^ 12)) := by
      rw [Real.log_mul (ne_of_gt hpK) (ne_of_gt hX0), Real.log_pow]
    have h2 := log_T0_le_dev
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [h1]
    nlinarith
  -- constants
  have hbern : (1 : ℝ) + (K : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ K := by
    have h := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) K
    calc (1 : ℝ) + (K : ℝ) / 2 = 1 + (K : ℝ) * (1 / 2) := by ring
      _ ≤ (1 + 1 / 2) ^ K := h
      _ = (3 / 2 : ℝ) ^ K := by norm_num
  have hpow34 : (3 : ℝ) ^ K = (3 / 2 : ℝ) ^ K * 2 ^ K := by
    rw [← mul_pow]
    norm_num
  -- main chain
  have hstep1 : (Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22) ≤
      ((K : ℝ) + 38) / (7 / 29) := by
    have h1 : Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9 ≤ (K : ℝ) + 38 := by linarith
    have h2 : (0 : ℝ) ≤ (K : ℝ) + 38 := by linarith
    calc (Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22) ≤
          ((K : ℝ) + 38) / Real.log (29 / 22) := div_le_div_of_nonneg_right h1 hlogpos.le
      _ ≤ ((K : ℝ) + 38) / (7 / 29) :=
          div_le_div_of_nonneg_left h2 (by norm_num) log_29_22_ge
  have hstep2 : 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) * (((K : ℝ) + 38) / (7 / 29)) /
        (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 ≤ (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := by
    have hKH : (0 : ℝ) ≤ (K : ℝ) + 38 := by linarith
    have hden : (0 : ℝ) < (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hx2 : (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 = 4 ^ K * (((2.44 : ℝ) * 10 ^ 12)) ^ 2 := by
      have h4 : (4 : ℝ) ^ K = 2 ^ K * 2 ^ K := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      rw [h4, mul_pow, pow_two, pow_two]
    rw [hx2]
    -- reduce to a linear inequality in the atoms `2^K`, `(3/2)^K`
    have hA : 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) * (((K : ℝ) + 38) / (7 / 29)) ≤
        21.2 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((K : ℝ) + 38) := by
      have hprod : (80 : ℝ) ≤ 2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) := by nlinarith [hpK1, hX0]
      have hsmall : 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) ≤
          5.1 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) := by nlinarith [hprod]
      have e : 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) * (((K : ℝ) + 38) / (7 / 29)) =
          (4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2)) * ((K : ℝ) + 38) * (29 / 7) := by
        field_simp
      rw [e]
      have h29 : (5.1 : ℝ) * (29 / 7) ≤ 21.2 := by norm_num
      calc (4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2)) * ((K : ℝ) + 38) * (29 / 7)
          ≤ (5.1 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12)))) * ((K : ℝ) + 38) * (29 / 7) := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hsmall hKH
        _ = (5.1 * (29 / 7)) * ((2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((K : ℝ) + 38)) := by ring
        _ ≤ 21.2 * ((2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((K : ℝ) + 38)) := by
            apply mul_le_mul_of_nonneg_right h29
            positivity
        _ = 21.2 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((K : ℝ) + 38) := by ring
    refine le_trans hA ?_
    have hkey : 21.2 * ((K : ℝ) + 38) ≤ (0.0002 : ℝ) * (((2.44 : ℝ) * 10 ^ 12)) * (3 / 2 : ℝ) ^ K := by
      nlinarith [hbern, hK0]
    have hpos2 : (0 : ℝ) < 2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) := by positivity
    have hL : (3 / 4 : ℝ) ^ K * 4 ^ K = 3 ^ K := by rw [← mul_pow] <;> norm_num
    have hR : (2 : ℝ) ^ K * (3 / 2 : ℝ) ^ K = 3 ^ K := by rw [← mul_pow] <;> norm_num
    have e2 : (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K * (4 ^ K * (((2.44 : ℝ) * 10 ^ 12)) ^ 2) =
        (0.0002 : ℝ) * (((2.44 : ℝ) * 10 ^ 12)) * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * (3 / 2 : ℝ) ^ K := by
      calc (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K * (4 ^ K * (((2.44 : ℝ) * 10 ^ 12)) ^ 2)
          = (0.0002 : ℝ) * ((3 / 4 : ℝ) ^ K * 4 ^ K) * (((2.44 : ℝ) * 10 ^ 12)) ^ 2 := by ring
        _ = (0.0002 : ℝ) * ((2 : ℝ) ^ K * (3 / 2 : ℝ) ^ K) * (((2.44 : ℝ) * 10 ^ 12)) ^ 2 := by rw [hL, hR]
        _ = (0.0002 : ℝ) * (((2.44 : ℝ) * 10 ^ 12)) * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * (3 / 2 : ℝ) ^ K := by ring
    rw [e2]
    calc 21.2 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((K : ℝ) + 38)
        = (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * (21.2 * ((K : ℝ) + 38)) := by ring
      _ ≤ (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * ((0.0002 : ℝ) * (((2.44 : ℝ) * 10 ^ 12)) * (3 / 2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hkey hpos2.le
      _ = (0.0002 : ℝ) * (((2.44 : ℝ) * 10 ^ 12)) * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) * (3 / 2 : ℝ) ^ K := by ring
  calc 4 * ((Nat.ceil (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4) + 1 : ℕ) : ℝ) *
        ((Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22)) /
        (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2
      ≤ 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) *
        ((Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22)) /
        (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 := by
        have hden : (0 : ℝ) < (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 := by positivity
        have hW0 : (0 : ℝ) ≤ (Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) + 9) / Real.log (29 / 22) :=
          div_nonneg (by
            have : (0:ℝ) ≤ Real.log (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) :=
              Real.log_nonneg (by nlinarith [hpK1, hX0])
            linarith) hlogpos.le
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil (by norm_num)) hW0
    _ ≤ 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) * (((K : ℝ) + 38) / (7 / 29)) /
        (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 := by
        have hden : (0 : ℝ) < (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) ^ 2 := by positivity
        have hA0 : (0 : ℝ) ≤ 4 * (5 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) / 4 + 2) := by positivity
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep1 hA0) hden.le
    _ ≤ (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := hstep2


/-- The mass of the band `(2^K X₀, 2^(K+1) X₀]`: at most `0.0002 (3/4)^K`. -/
private theorem band_mass_le (K : ℕ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) < |ρ.im| ∧ |ρ.im| ≤ 2 * (2 ^ K * (((2.44 : ℝ) * 10 ^ 12)))) :
    (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 2) ≤ (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := by
  set X : ℝ := 2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) with hXdef
  have hpK : (0 : ℝ) < 2 ^ K := by positivity
  have hpK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hX0 : (0 : ℝ) < ((2.44 : ℝ) * 10 ^ 12) := by norm_num
  have hXpos : (0 : ℝ) < X := by rw [hXdef]; positivity
  have hX3 : (3 : ℝ) ≤ X := by rw [hXdef]; nlinarith [hX0, hpK1]
  have hmass : (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 2) ≤
      (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) / X ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz1 : X < |z.im| := (hs z hz).2.2.2.1
    have hsq : X ^ 2 ≤ z.im ^ 2 := by
      rw [← sq_abs z.im]
      exact pow_le_pow_left₀ hXpos.le hz1.le 2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
  have hcnt := band_count_le X hX3 s (fun ρ hρ => ⟨(hs ρ hρ).1, (hs ρ hρ).2.1,
    (hs ρ hρ).2.2.1, (hs ρ hρ).2.2.2.1, (hs ρ hρ).2.2.2.2⟩)
  refine le_trans hmass (le_trans (div_le_div_of_nonneg_right hcnt (by positivity)) ?_)
  simpa [hXdef] using band_numeric K

/-- The tail mass up to height `2 ^ K X₀` is at most `0.0008 - 0.0008 (3/4)^K`. -/
private theorem mass_le_bounded (K : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      ((2.44 : ℝ) * 10 ^ 12) < |z.im| ∧ |z.im| ≤ 2 ^ K * (((2.44 : ℝ) * 10 ^ 12))) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤
      (0.0008 : ℝ) - (0.0008 : ℝ) * (3 / 4 : ℝ) ^ K := by
  induction K generalizing s with
  | zero =>
    have hs0 : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have h := hs z hz
      simp at h
      linarith [h.2.2.2.1, h.2.2.2.2]
    subst hs0
    norm_num
  | succ K ih =>
    set X : ℝ := 2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) with hXdef
    have hX0 : (0 : ℝ) < ((2.44 : ℝ) * 10 ^ 12) := by norm_num
    have hpK : (0 : ℝ) < 2 ^ K := by positivity
    have hpK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hX3 : (3 : ℝ) ≤ X := by rw [hXdef]; nlinarith [hX0, hpK1]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z : ℂ => |z.im| ≤ X)]
    have h1 : (∑ z ∈ s.filter (fun z : ℂ => |z.im| ≤ X),
        (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤
        (0.0008 : ℝ) - (0.0008 : ℝ) * (3 / 4 : ℝ) ^ K := by
      refine ih (s.filter (fun z : ℂ => |z.im| ≤ X)) ?_
      intro z hz
      rw [Finset.mem_filter] at hz
      exact ⟨(hs z hz.1).1, (hs z hz.1).2.1, (hs z hz.1).2.2.1, (hs z hz.1).2.2.2.1, hz.2⟩
    have h2 : (∑ z ∈ s.filter (fun z : ℂ => ¬ |z.im| ≤ X),
        (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤ (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := by
      refine band_mass_le K (s.filter (fun z : ℂ => ¬ |z.im| ≤ X)) ?_
      intro z hz
      rw [Finset.mem_filter] at hz
      have h := hs z hz.1
      refine ⟨h.1, h.2.1, h.2.2.1, lt_of_not_ge hz.2, ?_⟩
      have := h.2.2.2.2
      rw [hXdef, pow_succ] at *
      linarith
    have h5 : (0.0008 : ℝ) - (0.0008 : ℝ) * (3 / 4 : ℝ) ^ (K + 1) =
        ((0.0008 : ℝ) - (0.0008 : ℝ) * (3 / 4 : ℝ) ^ K) + (0.0002 : ℝ) * (3 / 4 : ℝ) ^ K := by
      rw [pow_succ]
      ring
    rw [h5]
    linarith

/-- Ramaré 2013 page 118 Lemma 4.2. The Jensen proof bounds the truncated
inverse-square mass by the partial geometric sum through the given shell. -/
theorem high_inverse_square_mass_bounded (K : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      2.44 * 10 ^ 12 < |z.im| ∧ |z.im| ≤ 2 ^ K * (2.44 * 10 ^ 12)) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤
      0.0008 - 0.0008 * (3 / 4 : ℝ) ^ K :=
  mass_le_bounded K s hs

/-- LEAF: Ramare 2013 page 118 Lemma 4.2, the tail of the sum of 1/gamma ^ 2 over
ordinates above 2.44 * 10 ^ 12, of order log T/(pi T) by the zero counting function,
hence at most 0.0008 for every finite set of such zeros. Class HARD. -/
theorem high_inverse_square_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 2.44 * 10 ^ 12 < |z.im|) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / z.im ^ 2) ≤ 0.0008 := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
    ((∑ z ∈ s, |z.im|) / (((2.44 : ℝ) * 10 ^ 12))) (by norm_num : (1 : ℝ) < 2)
  have hb : ∀ z ∈ s, |z.im| ≤ 2 ^ K * (((2.44 : ℝ) * 10 ^ 12)) := by
    intro z hz
    have h1 : |z.im| ≤ ∑ w ∈ s, |w.im| :=
      Finset.single_le_sum (f := fun w : ℂ => |w.im|) (fun w _ => abs_nonneg _) hz
    rw [div_lt_iff₀ (by norm_num)] at hK
    linarith
  have h := mass_le_bounded K s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1, (hs z hz).2.2.1,
    (hs z hz).2.2.2, hb z hz⟩)
  have hp : (0 : ℝ) ≤ (0.0008 : ℝ) * (3 / 4 : ℝ) ^ K := by positivity
  linarith

/-- Proved: on the critical line |rho (rho - 1)| = 1/4 + gamma ^ 2. -/
theorem norm_mul_sub_one_of_re_half (z : ℂ) (h : z.re = 1 / 2) :
    ‖z * (z - 1)‖ = 1 / 4 + z.im ^ 2 := by
  have hz : z * (z - 1) = -((1 / 4 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h, sq] <;> ring
  rw [hz, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- Proved: |rho (rho - 1)| is at least the square of the ordinate. -/
theorem im_sq_le_norm_mul_sub_one (z : ℂ) : z.im ^ 2 ≤ ‖z * (z - 1)‖ := by
  rw [norm_mul]
  have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h2 : |z.im| ≤ ‖z - 1‖ := by
    have := Complex.abs_im_le_norm (z - 1)
    simpa using this
  have : |z.im| * |z.im| ≤ ‖z‖ * ‖z - 1‖ :=
    mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs z.im]

/-- Exact statement of `Decomp536aSplitMass.low_reciprocal_mass`.
CONDITIONAL ON `verified_rh_low` and `critical_line_mass`. -/
theorem low_reciprocal_mass_of_leaves (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2.44 * 10 ^ 12) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0462 := by
  have heq : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) =
      ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / (1 / 4 + z.im ^ 2) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [norm_mul_sub_one_of_re_half z (verified_rh_low z (hs z hz))]
  rw [heq]
  exact critical_line_mass s (fun z hz => ⟨(hs z hz).1, verified_rh_low z (hs z hz)⟩)

/-- Exact statement of `Decomp536aSplitMass.high_reciprocal_mass`.
CONDITIONAL ON `high_inverse_square_mass`. -/
theorem high_reciprocal_mass_of_leaves (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 2.44 * 10 ^ 12 < |z.im|) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.0008 := by
  refine le_trans ?_ (high_inverse_square_mass s hs)
  apply Finset.sum_le_sum
  intro z hz
  have hpos : 0 < z.im ^ 2 := by
    have := (hs z hz).2.2.2
    have : 0 < |z.im| := lt_trans (by norm_num) this
    rw [← sq_abs]
    exact pow_pos this 2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (im_sq_le_norm_mul_sub_one z)

end LeanLab.ChirreHagen2025.Decomp536aSplitMassP2

#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.critical_line_summand_nonneg
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.norm_mul_sub_one_of_re_half
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.im_sq_le_norm_mul_sub_one
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.low_reciprocal_mass_of_leaves
#print axioms LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.high_reciprocal_mass_of_leaves

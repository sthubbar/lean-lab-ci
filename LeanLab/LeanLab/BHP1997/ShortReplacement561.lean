import LeanLab.BHP1997.LongReplacementData561
import LeanLab.BHP1997.Route512MajorSq

namespace LeanLab.BHP1997.Decomp561n

open Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m Route512Major

/-- P0069 page 7 after display 2.5. On a single translated major arc, the
short replacement follows from the character prefix estimates for divisors
of the modulus. The long factor is already in its principal form. -/
theorem short_replacement_arc561 (I : Finset ℕ) (lo hi : ℕ) (b : ℕ → ℂ)
    {q : ℕ} [NeZero q] (r N : ℕ) (hr : r.Coprime q) (w₁ w₂ : ℂ)
    (M T h : ℝ) (hT : (hi : ℝ) ≤ T) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hc : ∀ n : ℕ, n ∣ q → ∀ χ : DirichletCharacter ℂ n, ∀ t : ℝ, t ≤ T →
      ‖∑ m ∈ (Finset.Ioc lo hi).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (b m * χ (m : ZMod n) - delta χ * w₂)‖ ≤ M) :
    let ρ : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
    let c : ℝ := (r : ℝ) / q
    let e (t : ℝ) : ℂ := @fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ))
    let L := polynomial512 I (fun _ => 1)
    let R := polynomial512 (Finset.Ioc lo hi) (fun _ => 1)
    let S := polynomial512 (Finset.Ioc lo hi) b
    ‖(w₁ * ρ * ∫ η in (-h)..h, L η * S (c + η) * e (c + η)) -
      (w₁ * w₂ * ρ ^ 2 * e c * ∫ η in (-h)..h, L η * R η * e η)‖ ≤
      2 * h * (‖w₁‖ * I.card * (Real.sqrt q * (q.divisors.card : ℝ) ^ 2 *
        ((1 + 2 * Real.pi * h * ((hi - lo : ℕ) : ℝ)) * M))) := by
  classical
  dsimp only
  let ρ : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  let c : ℝ := (r : ℝ) / q
  let e (t : ℝ) : ℂ := @fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ))
  let L := polynomial512 I (fun _ => 1)
  let R := polynomial512 (Finset.Ioc lo hi) (fun _ => 1)
  let S := polynomial512 (Finset.Ioc lo hi) b
  let E := Real.sqrt q * (q.divisors.card : ℝ) ^ 2 *
      ((1 + 2 * Real.pi * h * ((hi - lo : ℕ) : ℝ)) * M)
  change ‖(w₁ * ρ * ∫ η in (-h)..h, L η * S (c + η) * e (c + η)) -
    (w₁ * w₂ * ρ ^ 2 * e c * ∫ η in (-h)..h, L η * R η * e η)‖ ≤
      2 * h * (‖w₁‖ * I.card * E)
  by_cases hq : Squarefree q
  · have hunit : IsUnit (((r : ℕ) : ℤ) : ZMod q) := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime r q).mpr hr
    have hρ : ‖ρ‖ ≤ 1 := by
      have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
      have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      dsimp only [ρ]
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right hμ (Nat.cast_nonneg _)).trans
        (div_le_self zero_le_one hφ)
    have hL (η : ℝ) : ‖L η‖ ≤ (I.card : ℝ) := by
      unfold L polynomial512
      simp only [one_mul]
      exact (norm_sum_le _ _).trans_eq (by simp)
    have hRc := Section2MS.continuous_polynomial512 (Finset.Ioc lo hi) (fun _ => 1)
    have hLc := Section2MS.continuous_polynomial512 I (fun _ => 1)
    have hSc := (Section2MS.continuous_polynomial512 (Finset.Ioc lo hi) b).comp
      (continuous_const.add continuous_id : Continuous fun η : ℝ => c + η)
    have hec : Continuous (e ∘ fun η : ℝ => c + η) :=
      ((map_continuous (fourier (T := (1 : ℝ)) (-(N : ℤ)))).comp
        (AddCircle.continuous_mk' 1)).comp (continuous_const.add continuous_id)
    have hshift (η : ℝ) : e (c + η) = e c * e η := by
      simp only [e, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrew : (w₁ * w₂ * ρ ^ 2 * e c * ∫ η in (-h)..h, L η * R η * e η) =
      ∫ η in (-h)..h, w₁ * ρ * (L η * (ρ * w₂ * R η) * e (c + η)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr fun η _ => ?_
      rw [hshift]
      ring
    have hrewrite : (w₁ * ρ * ∫ η in (-h)..h, L η * S (c + η) * e (c + η)) -
        (w₁ * w₂ * ρ ^ 2 * e c * ∫ η in (-h)..h, L η * R η * e η) =
        ∫ η in (-h)..h, w₁ * ρ * (L η * (S (c + η) - ρ * w₂ * R η) * e (c + η)) := by
      rw [hrew, ← intervalIntegral.integral_const_mul]
      have hF : Continuous (fun η => w₁ * ρ * (L η * S (c + η) * e (c + η))) :=
        continuous_const.mul ((hLc.mul hSc).mul hec)
      have hG : Continuous (fun η => w₁ * ρ * (L η * (ρ * w₂ * R η) * e (c + η))) :=
        continuous_const.mul ((hLc.mul (continuous_const.mul hRc)).mul hec)
      rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun η _ => by ring
    rw [hrewrite]
    have bnd (η : ℝ) (hη : |η| ≤ h) : ‖S (c + η) - ρ * w₂ * R η‖ ≤ E := by
      have hs := major_squarefree512j lo hi b hq (r : ℤ) hunit w₂ M T hT hc η
      rw [gauss_principal512j, Int.cast_natCast] at hs
      unfold S R polynomial512 ρ
      simp only [one_mul]
      rw [div_eq_mul_inv, mul_comm (ArithmeticFunction.moebius q : ℂ)]
      refine hs.trans ?_
      dsimp [E]
      gcongr
    have hfin := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -h) (b := h) (C := ‖w₁‖ * I.card * E) (f := fun η =>
        w₁ * ρ * (L η * (S (c + η) - ρ * w₂ * R η) * e (c + η))) (by
        intro η hη
        have hh' := show -h ≤ h by linarith
        rw [Set.uIoc_of_le hh'] at hη
        simp only [norm_mul, show ‖e (c + η)‖ = 1 from fourier_norm512j .., mul_one]
        calc
          _ ≤ (‖w₁‖ * 1) * ((I.card : ℝ) * E) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hρ (norm_nonneg _))
              (mul_le_mul (hL η) (bnd η (abs_le.mpr ⟨hη.1.le, hη.2⟩)) (norm_nonneg _)
                (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = _ := by ring)
    rw [abs_of_nonneg (show 0 ≤ h - -h by linarith), show h - -h = 2 * h by ring] at hfin
    simpa only [mul_comm] using hfin
  · have hzero : ρ = 0 := by simp [ρ, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp only [hzero, mul_zero, zero_mul, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    dsimp [E]
    positivity

/-- P0069 page 7 before display 2.6. Summing the short replacement over all
moduli gives a pointwise error with a fixed power of the major arc cutoff. -/
theorem short_replacement_pointwise561 (ε D x u v : ℝ) (b : ℕ → ℂ) (N : ℕ)
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hlog : 1 ≤ Real.log x) (hY : 1 ≤ length512 ε x)
    (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.log x ^ (2 * D) →
      ∀ χ : DirichletCharacter ℂ n, ∀ t : ℝ, t ≤ 2 * length512 ε x →
        ‖∑ m ∈ (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊).filter
            (fun m : ℕ => (m : ℝ) ≤ t),
          (b m * χ (m : ZMod n) - delta χ * (v / Real.log (length512 ε x)))‖ ≤ M) :
    ‖longPrincipal561 ε D x b u N - principalArc512 ε D x u v N‖ ≤
      6 * (1 + 4 * Real.pi) * |u| * Real.log x ^ (18 * D) * M := by
  classical
  let Y := length512 ε x
  let L := Real.log x
  let Z := L ^ (2 * D)
  let Q := Finset.Icc 1 ⌊Z⌋₊
  let R (q : ℕ) := (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)
  let I := Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊
  let J := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let h (q : ℕ) := L ^ (4 * D) / ((q : ℝ) * Y)
  let ρ (q : ℕ) : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  let e (t : ℝ) : ℂ := @fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ))
  let w₁ : ℂ := (u : ℂ) / (L : ℂ)
  let w₂ : ℂ := (v : ℂ) / (Real.log Y : ℂ)
  let F (q r : ℕ) := w₁ * ρ q * ∫ η in (-h q)..(h q),
    polynomial512 I (fun _ => 1) η * polynomial512 J b ((r : ℝ) / q + η) * e ((r : ℝ) / q + η)
  let G (q r : ℕ) := w₁ * w₂ * (ρ q) ^ 2 * e ((r : ℝ) / q) * ∫ η in (-h q)..(h q),
    polynomial512 I (fun _ => 1) η * polynomial512 J (fun _ => 1) η * e η
  have hL : longPrincipal561 ε D x b u N = ∑ q ∈ Q, ∑ r ∈ R q, F q r := by
    unfold longPrincipal561 F
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [w₁, ρ, h, Y, L, I, J, e]
    ring
  have hP : principalArc512 ε D x u v N = ∑ q ∈ Q, ∑ r ∈ R q, G q r := by
    unfold principalArc512 ramanujan512 integrand512 G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [w₁, w₂, ρ, h, Y, L, I, J, e]
    ring
  have hL0 : 0 ≤ L := zero_le_one.trans hlog
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hZ : 1 ≤ Z := Real.one_le_rpow hlog (by positivity)
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hW : L ^ (4 * D) = Z ^ 2 := by
    unfold Z
    rw [← Real.rpow_mul_natCast hL0]
    congr 1
    push_cast
    ring
  have hlI : (I.card : ℝ) ≤ 3 * Y := by
    unfold I
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have hf₁ : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hf₂ := Nat.lt_floor_add_one (x - 2 * Y)
    linarith
  have hlJ : (↑(⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y := by
    rw [Nat.cast_sub (Nat.floor_mono (by linarith))]
    have hf₁ : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hf₂ : (0 : ℝ) ≤ (⌊Y⌋₊ : ℕ) := Nat.cast_nonneg _
    linarith
  have hw₁ : ‖w₁‖ ≤ |u| := by
    unfold w₁
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hL0]
    exact div_le_self (abs_nonneg _) hlog
  have hqZ (q : ℕ) (hq : q ∈ Q) : (q : ℝ) ≤ Z :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hZ0)
  let C := 6 * (1 + 4 * Real.pi) * |u| * Z ^ 7 * M
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have harc (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ R q) : ‖F q r - G q r‖ ≤ C := by
    have hq1 := (Finset.mem_Icc.mp hq).1
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hqR
    let hNeZero : NeZero q := ⟨Nat.ne_of_gt hq1⟩
    have hqZ' := hqZ q hq
    have hhr : 0 ≤ h q := by unfold h; positivity
    have hwidth : h q ≤ Z ^ 2 / Y := by
      change L ^ (4 * D) / ((q : ℝ) * Y) ≤ Z ^ 2 / Y
      rw [hW]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hY0
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hqR hY0.le)
    have hT : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
    have hprefix (n : ℕ) (hn : n ∣ q) (χ : DirichletCharacter ℂ n) (t : ℝ)
        (ht : t ≤ 2 * Y) :
        ‖∑ m ∈ J.filter (fun m : ℕ => (m : ℝ) ≤ t),
          (b m * χ (m : ZMod n) - delta χ * w₂)‖ ≤ M := by
      have hn0 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero (NeZero.ne q) hn)
      exact hc n hn0 ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hn)).trans hqZ')
        χ t ht
    have he := short_replacement_arc561 I ⌊Y⌋₊ ⌊2 * Y⌋₊ b r N
      (Finset.mem_filter.mp hr).2 w₁ w₂ M (2 * Y) (h q) hT hhr hM hprefix
    dsimp only at he
    change ‖F q r - G q r‖ ≤ _ at he
    have hsqrt : Real.sqrt (q : ℝ) ≤ Z :=
      ((Real.sqrt_le_iff).2 ⟨hq0.le, by nlinarith⟩).trans hqZ'
    have hdiv : (q.divisors.card : ℝ) ≤ Z :=
      (Nat.cast_le.mpr (Nat.card_divisors_le_self q)).trans hqZ'
    have hhJ : h q * (↑(⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Z ^ 2 := calc
      _ ≤ (Z ^ 2 / Y) * (2 * Y) :=
        mul_le_mul hwidth hlJ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp
    have hbJ : 1 + 2 * Real.pi * h q * (↑(⌊2 * Y⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤
        (1 + 4 * Real.pi) * Z ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hhJ Real.two_pi_pos.le
      have h₂ : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
      linarith
    refine he.trans ?_
    calc
      _ ≤ 2 * (Z ^ 2 / Y) * (|u| * (3 * Y) * (Z * Z ^ 2 * ((1 + 4 * Real.pi) * Z ^ 2 * M))) := by
        gcongr
      _ = C := by
        dsimp [C]
        field_simp
        ring
  have hcardQ : (Q.card : ℝ) ≤ Z := by
    unfold Q
    simpa using Nat.floor_le hZ0
  have hcardR (q : ℕ) (hq : q ∈ Q) : ((R q).card : ℝ) ≤ Z := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    simpa using hqZ q hq
  rw [hL, hP, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ R q, ‖F q r - G q r‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _)
    _ ≤ ∑ q ∈ Q, ∑ _r ∈ R q, C :=
      Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => harc q hq r hr
    _ ≤ Z * (Z * C) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      refine (Finset.sum_le_sum fun q hq =>
        mul_le_mul_of_nonneg_right (hcardR q hq) hC).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcardQ (mul_nonneg hZ0 hC)
    _ = _ := by
      have hpow : Z ^ 9 = (Real.log x) ^ (18 * D) := by
        unfold Z L
        rw [← Real.rpow_mul_natCast hL0]
        congr 1
        push_cast
        ring
      rw [← hpow]
      dsimp [C]
      ring

end LeanLab.BHP1997.Decomp561n

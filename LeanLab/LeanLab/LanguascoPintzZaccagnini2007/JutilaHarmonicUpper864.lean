import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_lemma23_1129
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_squarefree_parts1122

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- The Euler factors for a coprimality restriction at a real point to the right of one.
Used for the upper estimate of the reciprocal sum in Jutila page 54.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_coprime_euler_upper864 (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 ≤ t) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 + t)))) ≤
      ((Nat.totient q : ℝ) / q) * (q : ℝ) ^ t := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlocal (p : ℕ) (hp : p ∈ q.primeFactors) :
      1 - (p : ℝ) ^ (-(1 + t)) ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    let u := Real.log p * t
    have hu : 0 ≤ u := mul_nonneg (Real.log_nonneg (by linarith)) ht
    have hsmall : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hexp : (p : ℝ) ^ (-(1 + t)) = (p : ℝ)⁻¹ * Real.exp (-u) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
      dsimp [u]
      ring_nf
    calc
      1 - (p : ℝ) ^ (-(1 + t)) = (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ * (1 - Real.exp (-u)) := by
        rw [hexp]
        ring
      _ ≤ (1 - (p : ℝ)⁻¹) + (1 - (p : ℝ)⁻¹) * u := by
        apply add_le_add le_rfl
        exact (mul_le_mul_of_nonneg_left hsmall hinv0).trans
          (mul_le_mul_of_nonneg_right (by linarith) hu)
      _ = (1 - (p : ℝ)⁻¹) * (1 + u) := by ring
      _ ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t := by
        rw [Real.rpow_def_of_pos hp0]
        exact mul_le_mul_of_nonneg_left (by simpa [u, add_comm] using Real.add_one_le_exp u)
          (by linarith)
  have hnonneg (p : ℕ) (hp : p ∈ q.primeFactors) : 0 ≤ 1 - (p : ℝ) ^ (-(1 + t)) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    apply sub_nonneg.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t :=
      Finset.prod_le_prod₀ hnonneg hlocal
    _ = ((Nat.totient q : ℝ) / q) * (∏ p ∈ q.primeFactors, (p : ℝ)) ^ t := by
      rw [Finset.prod_mul_distrib, jut_totient_prod1129 q hq, Real.finsetProd_rpow]
      exact fun p _ => Nat.cast_nonneg p
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hrad ht)
      (by positivity)

/-- Jutila pages 49 and 54. The reciprocal sum over coprime integers up to R is at most
`2 * exp 2 * φ(q) / q * log D` when both R and q are bounded by D. The same upper bound
then applies with the squarefree restriction. -/
theorem jutila_coprime_harmonic_upper864 (D R : ℝ) (hD : 4 ≤ D) (hR : R ≤ D)
    (q : ℕ) (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) :
    (∑ n ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q), 1 / (n : ℝ)) ≤
      2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D := by
  classical
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  have hDpos : 0 < D := by linarith
  have hlog : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]
    linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log D := by linarith
  let t := (Real.log D)⁻¹
  have ht : 0 < t := inv_pos.mpr hlogpos
  let σ := 1 + t
  have hσ : 1 < σ := by dsimp [σ]; linarith
  let f : ℕ → ℝ := fun n => if Nat.Coprime n q then 1 / (n : ℝ) ^ σ else 0
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hf0 _ (Real.summable_nat_rpow_inv.mpr hσ)
    intro n
    dsimp [f]
    split
    · simp only [one_div, le_refl]
    · positivity
  have hpowD : D ^ t = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hDpos]
    dsimp [t]
    rw [mul_inv_cancel₀ hlogpos.ne']
  let S := (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q)
  have hfinite : (∑ n ∈ S, 1 / (n : ℝ)) ≤ Real.exp 1 * ∑' n, f n := by
    calc
      _ ≤ ∑ n ∈ S, Real.exp 1 * f n := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hnIcc, hcop⟩ := Finset.mem_filter.mp hn
        have hn1 := (Finset.mem_Icc.mp hnIcc).1
        have hnR := (Nat.le_floor_iff' (by omega : n ≠ 0)).mp (Finset.mem_Icc.mp hnIcc).2
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have hnD : (n : ℝ) ≤ D := hnR.trans hR
        have hnPow := (Real.rpow_le_rpow hn0.le hnD ht.le).trans hpowD.le
        simp only [f, ite_eq_left hcop, show σ = 1 + t from rfl, Real.rpow_add hn0, Real.rpow_one]
        have hnPow0 : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn0 _
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hnPow hn0.le]
      _ = Real.exp 1 * ∑ n ∈ S, f n := Finset.mul_sum .. |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum S (fun n _ => hf0 n)) (by positivity)
  have hterm (n : ℕ) : LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) n) (σ : ℂ) n =
      (f n : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hσ0 : σ ≠ 0 := by linarith
      simp [f, Real.zero_rpow hσ0]
    have hcpow : (↑((n : ℝ) ^ σ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [LSeries.term_of_ne_zero hn.ne', ← hcpow]
    by_cases hc : n.Coprime q
    · simp only [f, ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc)]
      push_cast
      rfl
    · have hnu : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
      simp only [f, ite_eq_right hc, MulChar.map_nonunit _ hnu, zero_div, Complex.ofReal_zero]
  have hζ : riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
    congr 1
    funext n
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hL : ((∑' n, f n : ℝ) : ℂ) =
      (((∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))) *
        ∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    calc
      _ = DirichletCharacter.LFunctionTrivChar q (σ : ℂ) := by
        rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ q)
          (by simpa using hσ), LSeries, Complex.ofReal_tsum]
        exact tsum_congr fun n => (hterm n).symm
      _ = _ := by
        rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by exact_mod_cast hσ.ne'), hζ]
        push_cast
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast, Complex.ofReal_neg]
  have hLreal := Complex.ofReal_injective hL
  have hζup : (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2 * Real.log D := by
    refine (iwaniec_zeta_real_upper1122 σ hσ).trans ?_
    have hidentity : σ / (σ - 1) = 1 + Real.log D := by
      dsimp [σ, t]
      rw [add_sub_cancel_left]
      field_simp
      ring
    rw [hidentity]
    linarith
  have hEuler := jutila_coprime_euler_upper864 q hq t ht.le
  have hpower : (q : ℝ) ^ t ≤ Real.exp 1 :=
    (Real.rpow_le_rpow (Nat.cast_nonneg q) hqD ht.le).trans hpowD.le
  have hFup : (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))) ≤
      ((Nat.totient q : ℝ) / q) * Real.exp 1 :=
    hEuler.trans (mul_le_mul_of_nonneg_left hpower (by positivity))
  calc
    _ ≤ Real.exp 1 * ∑' n, f n := hfinite
    _ ≤ Real.exp 1 * (((Nat.totient q : ℝ) / q) * Real.exp 1 * (2 * Real.log D)) := by
      rw [hLreal]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hFup hζup (tsum_nonneg fun n => by positivity) (by positivity)
    _ = _ := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring


/-- The arithmetic coefficient after the residue evaluation on Jutila pages 53 and 54.
Lemma 3 on page 49 removes the unequal pseudocharacter indices. The remaining totient
sum is bounded by the coprime reciprocal sum. -/
theorem jutila_residue_arithmetic_upper864 (D R : ℝ) (hD : 4 ≤ D) (hR : R ≤ D)
    (q : ℕ) (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ ⌊R⌋₊ ∧ Squarefree r ∧ Nat.Coprime r q) :
    (∑ r ∈ S, ∑ r' ∈ S,
      (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) /
        ((r : ℝ) * r')) ≤ 2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D := by
  classical
  calc
    _ = ∑ r ∈ S, (Nat.totient r : ℝ) / (r : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_eq_single r]
      · rw [jutila_lemma3_sum1129 r r (hS r hr).2.1 (hS r hr).2.1, ite_eq_left rfl, pow_two]
      · intro r' hr' hne
        rw [jutila_lemma3_sum1129 r r' (hS r hr).2.1 (hS r' hr').2.1,
          ite_eq_right hne.symm, zero_div]
      · exact fun hn => (hn hr).elim
    _ ≤ ∑ r ∈ S, 1 / (r : ℝ) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (hS r hr).2.1.ne_zero
      calc
        _ ≤ (r : ℝ) / (r : ℝ) ^ 2 := div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.totient_le r) (sq_nonneg _)
        _ = _ := by field_simp
    _ ≤ ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q), 1 / (r : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      obtain ⟨hrR, hrsq, hcop⟩ := hS r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrsq.ne_zero, hrR⟩, hcop⟩
    _ ≤ _ := jutila_coprime_harmonic_upper864 D R hD hR q hq hqD

/-- Absolute divisor coefficients in the contour remainder on Jutila page 53.
Lemma 3 and a count of multiples give the quadratic bound in the cutoff. -/
theorem jutila_contour_coefficient_sum864 (R : ℕ) (S S' : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ R ∧ Squarefree r) (hS' : ∀ r ∈ S', r ≤ R ∧ Squarefree r) :
    (∑ r ∈ S, ∑ r' ∈ S',
      (∑ d ∈ (r * r').divisors, |jutH1129 (fun p => 1 - (p : ℝ)) r r' d|) /
        ((r : ℝ) * r')) ≤ 4 * (R : ℝ) ^ 2 := by
  classical
  let W (r : ℕ) := (∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) / r
  have hW₀ (r : ℕ) : 0 ≤ W r :=
    div_nonneg (Finset.prod_nonneg fun p _ => by positivity) (Nat.cast_nonneg r)
  have hW (r : ℕ) (hr : Squarefree r) : W r = ∑ d ∈ r.divisors, (d : ℝ)⁻¹ := by
    have hprod : (∏ p ∈ r.primeFactors, (p : ℝ)) = r := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
    dsimp [W]
    rw [← hprod, ← Finset.prod_div_distrib]
    calc
      _ = ∏ p ∈ r.primeFactors, (1 + (p : ℝ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        field_simp
      _ = _ := by
        rw [← jut_sum_sqfree_div1129 (fun p => (p : ℝ)⁻¹) r hr.ne_zero]
        apply Finset.sum_congr rfl
        intro d hd
        have hdSq := hr.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        rw [ite_eq_left hdSq, Finset.prod_inv_distrib, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hdSq]
  have hmajor (r : ℕ) (hr : r ∈ Icc 1 R) :
      (∑ d ∈ r.divisors, (d : ℝ)⁻¹) =
        ∑ d ∈ Icc 1 R, if d ∣ r then (d : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    have hr₀ : 0 < r := (Finset.mem_Icc.mp hr).1
    constructor
    · intro hd
      have hdr := Nat.dvd_of_mem_divisors hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hr₀ hdr).trans (Finset.mem_Icc.mp hr).2⟩, hdr⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hr₀.ne'⟩
  have hcount (d : ℕ) : ((Icc 1 R).filter (fun r => d ∣ r)).card = R / d := by
    rw [← Nat.card_multiples']
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
    omega
  have htotal : (∑ r ∈ Icc 1 R, ∑ d ∈ r.divisors, (d : ℝ)⁻¹) ≤ 2 * R := by
    calc
      _ = ∑ d ∈ Icc 1 R, ∑ r ∈ Icc 1 R, if d ∣ r then (d : ℝ)⁻¹ else 0 := by
        rw [← Finset.sum_comm]
        exact Finset.sum_congr rfl hmajor
      _ ≤ ∑ d ∈ Icc 1 R, (R : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro d hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
        calc
          _ ≤ ((R : ℝ) / d) * (d : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (jut_sq_sum1129 R) (Nat.cast_nonneg R)
  have hsingle (T : Finset ℕ) (hT : ∀ r ∈ T, r ≤ R ∧ Squarefree r) :
      (∑ r ∈ T, W r) ≤ 2 * R := by
    calc
      _ = ∑ r ∈ T, ∑ d ∈ r.divisors, (d : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun r hr => hW r (hT r hr).2
      _ ≤ _ := htotal.trans' (Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hT r hr).2.ne_zero, (hT r hr).1⟩)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  calc
    _ ≤ ∑ r ∈ S, ∑ r' ∈ S', W r * W r' := by
      refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => ?_
      dsimp [W]
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_right (jutila_lemma3_abs1129 r r' (hS r hr).2 (hS' r' hr').2)
        (by positivity)
    _ = (∑ r ∈ S, W r) * (∑ r' ∈ S', W r') := (Finset.sum_mul_sum ..).symm
    _ ≤ (2 * (R : ℝ)) * (2 * (R : ℝ)) := mul_le_mul (hsingle S hS) (hsingle S' hS')
      (Finset.sum_nonneg fun r _ => hW₀ r) (by positivity)
    _ = _ := by ring

/-- The modulus factors in the principal residue of Jutila page 54.
For equal primitive characters the two weights have norm q divided by the totient.
The pole contributes the reciprocal factor. -/
theorem jutila_principal_residue_weight864 (D R : ℝ) (hD : 4 ≤ D) (hR : R ≤ D)
    (q : ℕ) (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ ⌊R⌋₊ ∧ Squarefree r ∧ Nat.Coprime r q) :
    ((q : ℝ) / Nat.totient q) ^ 2 * ((Nat.totient q : ℝ) / q) *
      (∑ r ∈ S, ∑ r' ∈ S,
        (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) /
          ((r : ℝ) * r')) ≤ 2 * Real.exp 2 * Real.log D := by
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : q ≠ 0)).ne'
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
  calc
    _ ≤ ((q : ℝ) / Nat.totient q) ^ 2 * ((Nat.totient q : ℝ) / q) *
        (2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D) :=
      mul_le_mul_of_nonneg_left (jutila_residue_arithmetic_upper864 D R hD hR q hq hqD S hS)
        (by positivity)
    _ = _ := by field_simp

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_coprime_euler_upper864
#print axioms LeanLab.LPZ2007.jutila_coprime_harmonic_upper864
#print axioms LeanLab.LPZ2007.jutila_residue_arithmetic_upper864
#print axioms LeanLab.LPZ2007.jutila_contour_coefficient_sum864
#print axioms LeanLab.LPZ2007.jutila_principal_residue_weight864

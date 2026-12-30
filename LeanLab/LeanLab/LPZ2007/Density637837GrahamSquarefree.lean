import LeanLab.LPZ2007.GrahamSquarefreeWeighted942
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
Graham 1978, page 88, Lemma 3. Inclusion and exclusion give the
coprime squarefree count. The principal Dirichlet L-series at two
gives its Euler product main term.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- Möbius inversion detects coprimality with a positive fixed integer. -/
private theorem graham_coprime_indicator_eq {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (∑ e ∈ r.divisors, if e ∣ n then (moebius e : ℝ) else 0) =
      if n.Coprime r then 1 else 0 := by
  classical
  have hgcd : r.divisors.filter (fun e => e ∣ n) = (n.gcd r).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hgcd0 : n.gcd r ≠ 0 := (Nat.gcd_pos_of_pos_right n hr).ne'
    have hr0 : r ≠ 0 := hr.ne'
    tauto
  have hm := congrArg (fun f : ArithmeticFunction ℝ => f (n.gcd r))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [← sum_filter, hgcd]
  simpa only [Nat.Coprime, intCoe_apply, Pi.one_apply] using hm

/-- Graham's coprime squarefree estimate with the main coefficient as reciprocal Möbius sums. -/
private theorem graham_coprime_squarefree_estimate (Q r : ℕ) (hr : 0 < r) :
    |(∑ n ∈ (Ioc 0 Q).filter (fun n => n.Coprime r), (moebius n : ℝ) ^ 2) -
        (Q : ℝ) * (∑ e ∈ r.divisors, (moebius e : ℝ) / e) *
          (∑' d : ℕ, (if d.Coprime r then (moebius d : ℝ) else 0) / (d : ℝ) ^ 2)| ≤
      3 * Real.sqrt (Q : ℝ) * ∑ e ∈ r.divisors, (Real.sqrt (e : ℝ))⁻¹ := by
  let a (d : ℕ) : ℝ := if d.Coprime r then (moebius d : ℝ) else 0
  let M := ∑' d, a d / (d : ℝ) ^ 2
  change |(∑ n ∈ (Ioc 0 Q).filter (fun n => n.Coprime r), (moebius n : ℝ) ^ 2) -
      (Q : ℝ) * (∑ e ∈ r.divisors, (moebius e : ℝ) / e) * M| ≤ _
  have hI (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_add_one_left_eq_Ioc 0 n
  have hAbs (n : ℕ) : |(moebius n : ℝ)| = (moebius n : ℝ) ^ 2 := by
    exact_mod_cast (show |moebius n| = moebius n ^ 2 by rw [abs_moebius, moebius_sq])
  have hcount := graham_squarefree_coprime_grouped_count 0 Q (Nat.zero_le Q) hr.ne'
  simp only [hAbs, Nat.zero_div, Nat.cast_zero, sub_zero, hI, Nat.div_div_eq_div_mul] at hcount
  have hmain :
      (Q : ℝ) * (∑ e ∈ r.divisors, (moebius e : ℝ) / e) * M =
        ∑ e ∈ r.divisors, (moebius e : ℝ) * ((Q : ℝ) / e * M) := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hinner (e : ℕ) :
      |(∑ d ∈ (Ioc 0 (Q / e).sqrt).filter (fun d => d.Coprime r),
          (moebius d : ℝ) * ((Q / (e * d ^ 2) : ℕ) : ℝ)) - ((Q : ℝ) / e) * M| ≤
        3 * Real.sqrt ((Q : ℝ) / e) := by
    let x : ℝ := (Q : ℝ) / e
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hxN : ⌊x⌋₊ = Q / e := Nat.floor_div_eq_div Q e
    have hfloor : ⌊Real.sqrt x⌋₊ = Nat.sqrt (Q / e) := by
      rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
      have hbelow : ((Nat.sqrt (Q / e) : ℝ) ^ 2) ≤ x := by
        refine le_trans ?_ (hxN ▸ Nat.floor_le hx)
        exact_mod_cast Nat.sqrt_le' (Q / e)
      have habove : x < ((Nat.sqrt (Q / e) : ℝ) + 1) ^ 2 := by
        have h := Nat.lt_floor_add_one x
        rw [hxN] at h
        exact h.trans_le (by exact_mod_cast Nat.lt_succ_sqrt' (Q / e))
      constructor
      · have h := Real.sqrt_le_sqrt hbelow
        rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
      · have h := Real.sqrt_lt_sqrt hx habove
        rwa [Real.sqrt_sq (by positivity)] at h
    have hdiv (d : ℕ) : ⌊x / (d : ℝ) ^ 2⌋₊ = Q / (e * d ^ 2) := by
      rw [← Nat.cast_pow, Nat.floor_div_natCast, hxN, Nat.div_div_eq_div_mul]
    have hF :
        (∑' d : ℕ, if d.Coprime r then (moebius d : ℝ) / (d : ℝ) ^ 2 else 0) = M := by
      apply tsum_congr
      intro d
      by_cases hd : d.Coprime r
      · simp only [a, ite_eq_left hd]
      · simp only [a, ite_eq_right hd, zero_div]
    have h := graham_squarefree_scaled_count_error r (a := 0) (b := x) le_rfl hx
    simpa only [hfloor, hI, hdiv, hF, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero] using h
  rw [hcount, hmain, ← sum_sub_distrib]
  conv_rhs => rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul]
  have hmu : |(moebius e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := e)
  have h := mul_le_mul hmu (hinner e) (abs_nonneg _) zero_le_one
  rw [Real.sqrt_div (Nat.cast_nonneg Q)] at h
  simpa only [one_mul, div_eq_mul_inv, mul_assoc] using h

/-- The restricted reciprocal-square Möbius sum is inverse to the principal L-series at two. -/
private theorem graham_coprime_moebius_sq_series (r : ℕ) (hr : 0 < r) :
    (∑' d : ℕ, (if d.Coprime r then (moebius d : ℝ) else 0) / (d : ℝ) ^ 2) *
      (∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) = 6 / Real.pi ^ 2 := by
  let : NeZero r := ⟨hr.ne'⟩
  let χ : DirichletCharacter ℂ r := 1
  let M : ℝ := ∑' d : ℕ, (if d.Coprime r then (moebius d : ℝ) else 0) / (d : ℝ) ^ 2
  let P : ℝ := ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)
  have hlt : 1 < (2 : ℂ).re := by norm_num
  have hχ (n : ℕ) : χ n = if n.Coprime r then 1 else 0 := by
    by_cases hn : n.Coprime r
    · rw [ite_eq_left hn]
      exact MulChar.one_apply (R' := ℂ) ((ZMod.isUnit_iff_coprime n r).mpr hn)
    · rw [ite_eq_right hn]
      exact MulChar.map_nonunit χ fun hu => hn ((ZMod.isUnit_iff_coprime n r).mp hu)
  have hL₂ :
      LSeries (fun n : ℕ => χ n * (moebius n : ℂ)) 2 = (M : ℂ) := by
    rw [LSeries]
    change _ = Complex.ofReal (∑' d : ℕ, (if d.Coprime r then (moebius d : ℝ) else 0) / (d : ℝ) ^ 2)
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases h0 : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero h0, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast, hχ]
      by_cases hn : n.Coprime r
      · simp only [ite_eq_left hn, one_mul, Complex.ofReal_div, Complex.ofReal_intCast,
          Complex.ofReal_pow, Complex.ofReal_natCast]
      · simp only [ite_eq_right hn, zero_mul, zero_div, Complex.ofReal_zero]
  have hL₁ : LSeries (fun n : ℕ => χ n) 2 = (P : ℂ) * (Real.pi : ℂ) ^ 2 / 6 := by
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hlt]
    change DirichletCharacter.LFunctionTrivChar r 2 = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num), riemannZeta_two]
    have hP : (∏ p ∈ r.primeFactors, (1 - (p : ℂ) ^ (-(2 : ℂ)))) = (P : ℂ) := by
      push_cast [P]
      apply prod_congr rfl
      intro p _
      norm_num [Complex.cpow_neg, Complex.cpow_natCast]
    rw [hP]
    ring
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hlt
  change LSeries (fun n : ℕ => χ n) 2 * LSeries (fun n : ℕ => χ n * (moebius n : ℂ)) 2 = 1 at h
  rw [hL₁, hL₂] at h
  have hreal : P * Real.pi ^ 2 / 6 * M = 1 := by exact_mod_cast h
  change M * P = 6 / Real.pi ^ 2
  apply (eq_div_iff (pow_ne_zero 2 Real.pi_ne_zero)).mpr
  linarith

/-- The reciprocal Möbius sum over the divisors is the totient divided by its argument. -/
private theorem graham_moebius_divisor_totient (r : ℕ) (hr : 0 < r) :
    (∑ e ∈ r.divisors, (moebius e : ℝ) / e) = (r.totient : ℝ) / r := by
  let T := (Ioc 0 r).filter fun n => n.Coprime r
  have hT : T.card = r.totient := by
    have hset : Ioc 0 r = Ico 1 (1 + r) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    have heq : T = (Ico 1 (1 + r)).filter (fun x => r.Coprime x) := by
      change (Ioc 0 r).filter (fun n => n.Coprime r) = _
      rw [hset]
      exact filter_congr fun n _ => Nat.coprime_comm
    rw [heq, Nat.filter_coprime_Ico_eq_totient]
  have hcount : (r.totient : ℝ) = ∑ n ∈ Ioc 0 r, if n.Coprime r then 1 else 0 := by
    rw [← hT, ← sum_filter]
    simp [T]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply (eq_div_iff hr'.ne').mpr
  calc
    _ = ∑ e ∈ r.divisors, (moebius e : ℝ) * ((r / e : ℕ) : ℝ) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro e he
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors he) he0]
      ring
    _ = ∑ e ∈ r.divisors, ∑ n ∈ Ioc 0 r, if e ∣ n then (moebius e : ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ = _ := by
      rw [sum_comm, hcount]
      exact sum_congr rfl fun n _ => graham_coprime_indicator_eq hr n

/-- Graham's coprime squarefree asymptotic with its Euler product main term. -/
theorem graham_coprime_squarefree_count (Q r : ℕ) (hr : 0 < r) :
    |(∑ n ∈ (Ioc 0 Q).filter (fun n => n.Coprime r), (moebius n : ℝ) ^ 2) -
        (Q : ℝ) * (6 / Real.pi ^ 2) * (∏ p ∈ r.primeFactors, ((p : ℝ) / (p + 1)))| ≤
      3 * Real.sqrt (Q : ℝ) * ∑ e ∈ r.divisors, (Real.sqrt (e : ℝ))⁻¹ := by
  let M := ∑' d : ℕ, (if d.Coprime r then (moebius d : ℝ) else 0) / (d : ℝ) ^ 2
  have hseries : M * (∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) = 6 / Real.pi ^ 2 :=
    graham_coprime_moebius_sq_series r hr
  have hphi := graham_moebius_divisor_totient r hr
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hphi' : (r.totient : ℝ) / r = ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := by
    apply (div_eq_iff hr').mpr
    rw [mul_comm]
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors r)
    push_cast at h
    exact h
  have hprod :
      (∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹)) =
        (∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
          (∏ p ∈ r.primeFactors, ((p : ℝ) / (p + 1))) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    field_simp
    ring
  have h := graham_coprime_squarefree_estimate Q r hr
  change |(∑ n ∈ (Ioc 0 Q).filter (fun n => n.Coprime r), (moebius n : ℝ) ^ 2) -
      (Q : ℝ) * (∑ e ∈ r.divisors, (moebius e : ℝ) / e) * M| ≤ _ at h
  rw [hphi, hphi', hprod] at h
  have hnorm :
      (Q : ℝ) * (6 / Real.pi ^ 2) * (∏ p ∈ r.primeFactors, ((p : ℝ) / (p + 1))) =
        (Q : ℝ) * ((∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
          (∏ p ∈ r.primeFactors, ((p : ℝ) / (p + 1)))) * M := by
    rw [← hseries]
    ring
  rwa [hnorm]

end LeanLab.LPZ2007.SplitDensity837

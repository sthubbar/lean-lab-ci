/-
Teräväinen, Sections 10.4 and 10.5, pages 42 to 44.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.BohrFourier

open Finset

namespace LeanLab.Teravainen2016

/-- The difference of two additive character values is bounded by
two pi times the distance of their arguments. -/
theorem display71_character_difference (u v : ℝ) :
    ‖eC u - eC v‖ ≤ 2 * Real.pi * |u - v| := by
  have hfactor : eC u - eC v = eC v * (eC (u - v) - 1) := by
    rw [mul_sub, mul_one]
    congr 1
    unfold eC
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hfactor, norm_mul, eC_norm, one_mul, norm_sub_rev]
  have hdist : distInt (v - u) ≤ |u - v| := by
    simpa [distInt, abs_sub_comm] using (round_le (v - u) (0 : ℤ))
  exact (by simpa only [neg_sub] using eC_neg_error (v - u) :
    ‖1 - eC (u - v)‖ ≤ 2 * Real.pi * distInt (v - u)).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity))


/-- The unit constant in the pointwise character comparison on page 42
fails even for arbitrarily small positive changes of phase. -/
theorem display71_character_unit_bound_false {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    x < ‖eC x - 1‖ := by
  have he : eC x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eC
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  have hs : 2 * x ≤ Real.sin (Real.pi * x) := by
    have hle : Real.pi * x ≤ Real.pi / 2 := by
      simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_left hx' Real.pi_pos.le
    refine (le_of_eq ?_).trans (Real.mul_le_sin (by positivity) hle)
    field_simp
  linarith [le_abs_self (2 * Real.sin (Real.pi * x))]

/-- Page 42. A phase in display 7.3 either meets the inverse square
approximation bound used by the Type I and II estimates, or it can be
replaced on products of size at most twice the sieve scale times the
progression modulus. The displayed error is pointwise. -/
theorem display71_minor_arc_phase_choice {K x E ξ : ℝ}
    (hK : 0 < K) (hx : 0 < x) (hE : 0 ≤ E) (a : ℤ) {q : ℕ} (hq : 0 < q)
    (happrox : |ξ - K * a / q| ≤ E / (q * x)) :
    |ξ - K * a / q| ≤ 1 / (K * q) ^ 2 ∨
      ∀ n : ℝ, |n| ≤ 2 * K * x →
        ‖eC (n * (ξ / K)) - eC (n * ((a : ℝ) / q))‖ ≤
          4 * Real.pi * E ^ 2 * K ^ 2 / x := by
  by_cases hsmall : |ξ - K * a / q| ≤ 1 / (K * q) ^ 2
  · exact Or.inl hsmall
  refine Or.inr (fun n hn => ?_)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlarge : x < E * K ^ 2 * q := by
    have hh := (lt_div_iff₀ (mul_pos hqR hx)).mp ((lt_of_not_ge hsmall).trans_le happrox)
    rw [← mul_div_right_comm, one_mul] at hh
    have hh' := (div_lt_iff₀ (by positivity : 0 < (K * (q : ℝ)) ^ 2)).mp hh
    apply (mul_lt_mul_iff_left₀ hqR).mp
    calc
      x * (q : ℝ) < E * (K * q) ^ 2 := by simpa only [mul_comm x] using hh'
      _ = E * K ^ 2 * q * q := by ring
  have hscale : E / q ≤ E ^ 2 * K ^ 2 / x := by
    apply (div_le_div_iff₀ hqR hx).mpr
    calc
      E * x ≤ E * (E * K ^ 2 * q) := mul_le_mul_of_nonneg_left hlarge.le hE
      _ = E ^ 2 * K ^ 2 * q := by ring
  have hdiff : |n * (ξ / K) - n * ((a : ℝ) / q)| = |n| / K * |ξ - K * a / q| := by
    rw [show n * (ξ / K) - n * ((a : ℝ) / q) = n / K * (ξ - K * a / q) by
      field_simp, abs_mul, abs_div, abs_of_pos hK]
  calc
    _ ≤ 2 * Real.pi * (|n| / K * |ξ - K * a / q|) := by
      rw [← hdiff]
      exact display71_character_difference _ _
    _ ≤ 2 * Real.pi * ((2 * K * x) / K * (E / (q * x))) := by
      gcongr
    _ = 4 * Real.pi * (E / q) := by field_simp; ring
    _ ≤ _ := calc
      _ ≤ 4 * Real.pi * (E ^ 2 * K ^ 2 / x) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring


/-- The Type I and Type II geometric kernels multiply the phase by the
progression modulus and its square respectively. The reduced rational
denominator divides out its gcd with the phase multiplier. -/
theorem display71_reduce_scaled_frequency {v q : ℕ} (hv : 0 < v) (hq : 0 < q)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {ξ : ℝ}
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / ((v : ℝ) * (q : ℝ) ^ 2)) :
    ∃ b : ℤ, let d := q / q.gcd v
      1 ≤ d ∧ IsCoprime b (d : ℤ) ∧
        |(v : ℝ) * ξ - b / d| ≤ 1 / (d : ℝ) ^ 2 := by
  let r := Rat.divInt ((v : ℤ) * a) (q : ℤ)
  have hnat : a.natAbs.Coprime q := by
    rw [Int.isCoprime_iff_gcd_eq_one] at hcop
    simpa only [Nat.Coprime, Int.gcd, Int.natAbs_natCast] using hcop
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : r.den = q / q.gcd v := by
    simp only [r, Rat.den_divInt, hqZ, ite_false, Int.natAbs_natCast, Int.gcd, Int.natAbs_mul]
    rw [hnat.gcd_mul_right_cancel_right]
  have hr : (r : ℝ) = (v : ℝ) * a / q := by
    rw [show r = Rat.divInt ((v : ℤ) * a) (q : ℤ) by rfl, Rat.cast_divInt]
    push_cast
    rfl
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hrq : (0 : ℝ) < q := by exact_mod_cast hq
  have hrle : (r.den : ℝ) ≤ q := by exact_mod_cast (hd ▸ Nat.div_le_self q (q.gcd v))
  have hrpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r.num, ?_⟩
  dsimp only
  rw [← hd]
  refine ⟨r.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    simpa only [Int.gcd, Int.natAbs_natCast] using r.reduced
  · rw [← Rat.cast_def, hr, show (v : ℝ) * ξ - v * a / q = v * (ξ - a / q) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v)]
    calc
      _ ≤ (v : ℝ) * (1 / ((v : ℝ) * (q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hξ hvr.le
      _ = 1 / (q : ℝ) ^ 2 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos hrpos _) (pow_le_pow_left₀ hrpos.le hrle _)


/-- One phase serves both geometric kernels in Section 10.4. It is
uniformly close to the original phase on the product interval. After
multiplication by the progression modulus or its square the rational denominator is reduced
by the corresponding greatest common divisor. -/
theorem display71_minor_arc_common_phase {K q : ℕ} (hK : 0 < K) (hq : 0 < q)
    {x E ξ : ℝ} (hx : 0 < x) (hE : 0 ≤ E) {a : ℤ} (hcop : IsCoprime a (q : ℤ))
    (happrox : |ξ - (K : ℝ) * a / q| ≤ E / (q * x)) :
    ∃ θ : ℝ,
      (∀ n : ℝ, |n| ≤ 2 * (K : ℝ) * x →
        ‖eC (n * (ξ / K)) - eC (n * θ)‖ ≤ 4 * Real.pi * E ^ 2 * K ^ 2 / x) ∧
      ∀ v : ℕ, 0 < v → v ≤ K ^ 2 →
        ∃ b : ℤ, let d := q / q.gcd v
          1 ≤ d ∧ IsCoprime b (d : ℤ) ∧
            |(v : ℝ) * θ - b / d| ≤ 1 / (d : ℝ) ^ 2 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hscale {v : ℕ} (hv : 0 < v) (hvK : v ≤ K ^ 2) :
      1 / ((K : ℝ) * q) ^ 2 / K ≤ 1 / ((v : ℝ) * (q : ℝ) ^ 2) := by
    have hvR : (v : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hvK
    have hpow : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * K := by
      simpa using mul_le_mul_of_nonneg_left hK₁ (sq_nonneg (K : ℝ))
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (v : ℝ) * (q : ℝ) ^ 2 ≤ ((K : ℝ) ^ 2 * K) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hvR.trans hpow) (sq_nonneg (q : ℝ))
      _ = ((K : ℝ) * q) ^ 2 * K := by ring
  rcases display71_minor_arc_phase_choice hKR hx hE a hq happrox with hclose | hreplace
  · refine ⟨ξ / K, fun n _ => ?_, fun v hv hvK => ?_⟩
    · rw [sub_self, norm_zero]
      positivity
    apply display71_reduce_scaled_frequency hv hq hcop
    have heq : ξ / K - (a : ℝ) / q = (ξ - (K : ℝ) * a / q) / K := by field_simp
    rw [heq, abs_div, abs_of_pos hKR]
    exact (div_le_div_of_nonneg_right hclose hKR.le).trans (hscale hv hvK)
  · refine ⟨(a : ℝ) / q, hreplace, fun v hv _ => ?_⟩
    apply display71_reduce_scaled_frequency hv hq hcop
    rw [sub_self, abs_zero]
    positivity


/-- A nonnegative weight retains at least half its mass when the distance
of the phase to an integer times the sieve scale is sufficiently small. -/
theorem display71_near_integer_phase_mass {x ξ : ℝ}
    (hclose : distInt ξ * x ≤ 1 / (8 * Real.pi))
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ℝ) ≤ 2 * x)
    (w : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n) :
    (∑ n ∈ S, w n) / 2 ≤ ‖∑ n ∈ S, (w n : ℂ) * eC ((n : ℝ) * ξ)‖ := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp hclose
  have hre (n : ℕ) (hn : n ∈ S) : 1 / 2 ≤ (eC ((n : ℝ) * ξ)).re := by
    have hphase : eC ((n : ℝ) * ξ) = eC ((n : ℝ) * (ξ - round ξ)) := by
      rw [show (n : ℝ) * (ξ - round ξ) = (n : ℝ) * ξ - (((n : ℤ) * round ξ : ℤ) : ℝ) by
        push_cast
        ring, eC_sub_int]
    have hdist : ‖eC ((n : ℝ) * ξ) - 1‖ ≤ 1 / 2 := calc
      _ = ‖eC ((n : ℝ) * (ξ - round ξ)) - eC 0‖ := by rw [hphase]; simp [eC]
      _ ≤ 2 * Real.pi * |(n : ℝ) * (ξ - round ξ) - 0| :=
        display71_character_difference _ _
      _ = 2 * Real.pi * ((n : ℝ) * distInt ξ) := by
        rw [sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), distInt]
      _ ≤ 2 * Real.pi * ((2 * x) * distInt ξ) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hS n hn) (abs_nonneg _)) (by positivity)
      _ ≤ _ := by nlinarith only [h₁]
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hdist)).1
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith
  calc
    _ = ∑ n ∈ S, w n / 2 := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ n ∈ S, ((w n : ℂ) * eC ((n : ℝ) * ξ)).re := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      simpa [Complex.mul_re, div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left (hre n hn) (hw n hn)
    _ ≤ _ := by rw [← Complex.re_sum]; exact Complex.re_le_norm _

/-- A phase close to an integer can retain the order of the untwisted
reciprocal logarithm mass in the semilinear model in display 10.6. -/
theorem display71_reciprocal_log_near_integer {K x ξ : ℝ} (hK : 0 < K)
    (hclose : distInt ξ * x ≤ 1 / (8 * Real.pi)) (I : Finset ℕ)
    (hlo : ∀ n ∈ I, 1 < K * (n : ℝ)) (hhi : ∀ n ∈ I, (n : ℝ) ≤ 2 * x) :
    (I.card : ℝ) / (2 * Real.log (2 * K * x)) ≤
      ‖∑ n ∈ I, (↑((Real.log (K * (n : ℝ)))⁻¹) : ℂ) * eC ((n : ℝ) * ξ)‖ := by
  apply le_trans _ (display71_near_integer_phase_mass hclose I hhi
    (fun n => (Real.log (K * (n : ℝ)))⁻¹)
    (fun n hn => inv_nonneg.mpr (Real.log_pos (hlo n hn)).le))
  calc
    _ = (∑ _ ∈ I, (Real.log (2 * K * x))⁻¹) / 2 := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (sum_le_sum (fun n hn => ?_)) (by norm_num)
      have hmul : K * (n : ℝ) ≤ 2 * K * x := by
        linarith only [mul_le_mul_of_nonneg_left (hhi n hn) hK.le]
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (Real.log_pos (hlo n hn))
        (Real.log_le_log (by linarith only [hlo n hn]) hmul)


#print axioms display71_reciprocal_log_near_integer
#print axioms display71_minor_arc_common_phase
#print axioms display71_near_integer_phase_mass
#print axioms display71_reduce_scaled_frequency
#print axioms display71_character_unit_bound_false
#print axioms display71_character_difference
#print axioms display71_minor_arc_phase_choice

end LeanLab.Teravainen2016

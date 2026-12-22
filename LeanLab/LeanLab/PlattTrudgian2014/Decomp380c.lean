/-
AI wrote this Lean code. Binary Goldbach is open.
P0026 pages 173 to 175, Theorem 2 part b.
-/
import LeanLab.PlattTrudgian2014.Decomp281b
import LeanLab.PlattTrudgian2014.Scalars380
import LeanLab.PlattTrudgian2014.BlockPressure
import LeanLab.PlattTrudgian2014.RealMoments380
import LeanLab.PlattTrudgian2014.Decomp421c

namespace LeanLab.PlattTrudgian2014

open MeasureTheory

/-- LEAF. P0026 page 175 display 4.12 and its written cosine coefficient proof.
Real exponential moments are supermultiplicative in the length.
This statement contains no dyadic quadrature or pressure bound. -/
theorem real_moment_supermultiplicative380 (t : ℝ) (ht : 0 ≤ t) (m n : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G m x).re)) *
      (∫ x : ℝ in 0..1, Real.exp (t * (G n x).re)) ≤
        ∫ x : ℝ in 0..1, Real.exp (t * (G (m + n) x).re) := by
  first | exact @_root_.LeanLab.PlattTrudgian2014.real_moment_supermultiplicative_decomposed421 | (intros; apply _root_.LeanLab.PlattTrudgian2014.real_moment_supermultiplicative_decomposed421 <;> assumption)

/-- LEAF. P0026 page 174 display 4.10 and its nonnegative coefficient proof.
Also HBP arXiv math/0201299 pages 29 to 31, displays 43 to 46, at direction one.
The finite dyadic branch average is largest at zero. There is no length L moment bound. -/
theorem dyadic_branch_max380 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    blockAverage M t 1 β ≤ dyadicMoment281 t M := by
  have hphase_mul : ∀ u v : ℝ, phase u * phase v = phase (u + v) := by
    intro u v
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_star : ∀ u : ℝ, star (phase u) = phase (-u) := by
    intro u
    change (starRingEnd ℂ) (phase u) = phase (-u)
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hphase_prod_fin : ∀ (a : ℕ) (v : Fin a → ℝ),
      (∏ i : Fin a, phase (v i)) = phase (∑ i : Fin a, v i) := by
    intro a v
    induction a with
    | zero => simp [phase]
    | succ a ih =>
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i => v i.succ), hphase_mul]
  have hphase_nat_mul : ∀ (u : ℝ) (n : ℕ), phase (u * n) = phase u ^ n := by
    intro u n
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphase_grid_max : ∀ (k : ℤ) (q : ℕ), 0 < q → ∀ β : ℝ,
      (∑ r ∈ Finset.range q, (phase ((k : ℝ) * ((β + r) / (q : ℝ)))).re) ≤
        ∑ r ∈ Finset.range q, (phase ((k : ℝ) * ((r : ℝ) / (q : ℝ)))).re := by
    intro k q hq β
    let z : ℂ := phase ((k : ℝ) / q)
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hzq : z ^ q = 1 := by
      dsimp only [z]
      rw [← hphase_nat_mul]
      have he : (k : ℝ) / q * q = k := by field_simp [hqr]
      rw [he]
      unfold phase
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    have he (γ : ℝ) :
        (∑ r ∈ Finset.range q, phase ((k : ℝ) * ((γ + r) / (q : ℝ)))) =
          phase ((k : ℝ) * γ / q) * ∑ r ∈ Finset.range q, z ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      dsimp only [z]
      rw [← hphase_nat_mul, hphase_mul]
      congr 1
      ring
    have he0 : (∑ r ∈ Finset.range q, phase ((k : ℝ) * ((r : ℝ) / (q : ℝ)))) =
        ∑ r ∈ Finset.range q, z ^ r := by
      simpa [phase] using he 0
    rw [← Complex.re_sum, ← Complex.re_sum, he, he0]
    by_cases hz : z = 1
    · have hs : (∑ r ∈ Finset.range q, z ^ r) = (q : ℂ) := by simp [hz]
      rw [hs]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      have hb : (phase ((k : ℝ) * β / q)).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq (norm_phase _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg q)
    · have hs : (∑ r ∈ Finset.range q, z ^ r) = 0 := by
        have hh := geom_sum_mul z q
        rw [hzq, sub_self] at hh
        exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hz)
      simp [hs]
  have hG_power_tuples : ∀ (L a : ℕ) (x : ℝ),
      (G L x) ^ a = ∑ u : Fin a → Fin L,
        phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ)) : ℝ) * x) := by
    intro L a x
    have hg : G L x = ∑ j : Fin L, phase ((2 : ℝ) ^ (j : ℕ) * x) := by
      rw [G_eq_sum_phase]
      exact (Fin.sum_univ_eq_sum_range _ _).symm
    rw [hg, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hphase_prod_fin a (fun i => (2 : ℝ) ^ (u i : ℕ) * x)]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have hG_mixed_tuples : ∀ (L a b : ℕ) (x : ℝ),
      (G L x) ^ a * (star (G L x)) ^ b =
        ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L,
          phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ) : ℤ) -
            (∑ i : Fin b, (2 : ℕ) ^ (v i : ℕ) : ℤ) : ℝ) * x) := by
    intro L a b x
    rw [show (star (G L x)) ^ b = star ((G L x) ^ b) by simp]
    rw [hG_power_tuples L a x, hG_power_tuples L b x]
    simp_rw [star_sum, hphase_star]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hphase_mul]
    congr 1
    push_cast
    ring
  have hmixed_grid_max : ∀ (L a b q : ℕ), 0 < q → ∀ β : ℝ,
      (∑ r ∈ Finset.range q,
        ((G L ((β + r) / (q : ℝ))) ^ a * (star (G L ((β + r) / (q : ℝ)))) ^ b).re) ≤
        ∑ r ∈ Finset.range q,
          ((G L ((r : ℝ) / (q : ℝ))) ^ a * (star (G L ((r : ℝ) / (q : ℝ)))) ^ b).re := by
    intro L a b q hq β
    have hswap (f : ℕ → (Fin a → Fin L) → (Fin b → Fin L) → ℝ) :
        (∑ r ∈ Finset.range q, ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L, f r u v) =
          ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L, ∑ r ∈ Finset.range q, f r u v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    simp_rw [hG_mixed_tuples, Complex.re_sum]
    rw [hswap, hswap]
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    simp only [← Int.cast_sub]
    exact hphase_grid_max _ q hq β
  have hreal_power_binomial : ∀ (z : ℂ) (n : ℕ),
      (2 : ℝ) ^ n * z.re ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (z ^ k * (star z) ^ (n - k)).re := by
    intro z n
    have hz : z + star z = ((2 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have h := congrArg Complex.re (add_pow z (star z) n)
    rw [hz] at h
    rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, Complex.re_sum] at h
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, zero_mul, sub_zero, mul_comm] using h
  have hdyadic_power_sum : ∀ (M n : ℕ), 0 < M → ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 →
      (∑ r ∈ Finset.range (2 ^ M), (G M ((β + r) / (2 : ℝ) ^ M)).re ^ n) ≤
        ∑ r ∈ Finset.range (2 ^ M), (G M ((r : ℝ) / (2 : ℝ) ^ M)).re ^ n := by
    intro M n hM β hβ
    let q : ℕ := 2 ^ M
    have hq : 0 < q := by positivity
    have he (γ : ℝ) :
        (2 : ℝ) ^ n * (∑ r ∈ Finset.range q, (G M ((γ + r) / (q : ℝ))).re ^ n) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
            ∑ r ∈ Finset.range q, ((G M ((γ + r) / (q : ℝ))) ^ k *
              (star (G M ((γ + r) / (q : ℝ)))) ^ (n - k)).re := by
      rw [Finset.mul_sum]
      simp_rw [hreal_power_binomial]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    have hm : (2 : ℝ) ^ n * (∑ r ∈ Finset.range q, (G M ((β + r) / (q : ℝ))).re ^ n) ≤
        (2 : ℝ) ^ n * (∑ r ∈ Finset.range q, (G M ((0 + r) / (q : ℝ))).re ^ n) := by
      rw [he, he]
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [zero_add] using hmixed_grid_max M k (n - k) q hq β
    have hh : (∑ r ∈ Finset.range q, (G M ((β + r) / (q : ℝ))).re ^ n) ≤
        ∑ r ∈ Finset.range q, (G M ((0 + r) / (q : ℝ))).re ^ n :=
      (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
      (by simpa only [mul_comm] using hm)
    simpa only [q, zero_add, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hexp_series : ∀ (s : Finset ℕ) (u : ℕ → ℝ),
      HasSum (fun n : ℕ => ∑ r ∈ s, (u r) ^ n / n.factorial)
        (∑ r ∈ s, Real.exp (u r)) := by
    intro s u
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
    | @insert a s ha ih =>
      have he : HasSum (fun n : ℕ => (u a) ^ n / n.factorial) (Real.exp (u a)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      simpa only [Finset.sum_insert ha] using he.add ih
  have hb := hexp_series (Finset.range (2 ^ M))
    (fun (r : ℕ) => t * (G M ((β + r) / (2 : ℝ) ^ M)).re)
  have hz := hexp_series (Finset.range (2 ^ M))
    (fun (r : ℕ) => t * (G M ((r : ℝ) / (2 : ℝ) ^ M)).re)
  have hs : (∑ r ∈ Finset.range (2 ^ M), Real.exp (t * (G M ((β + r) / (2 : ℝ) ^ M)).re)) ≤
      ∑ r ∈ Finset.range (2 ^ M), Real.exp (t * (G M ((r : ℝ) / (2 : ℝ) ^ M)).re) := by
    apply hasSum_le _ hb hz
    intro n
    simp_rw [mul_pow, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hdyadic_power_sum M n hM β hβ)
        (Nat.cast_nonneg n.factorial)) (pow_nonneg ht n)
  unfold blockAverage dyadicMoment281
  simp only [momentIntegrand, one_mul]
  simpa only [zpow_neg, zpow_natCast, one_div] using
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 : ℝ) / 2 ^ M by positivity)

/-- P0026 pages 173 to 174 displays 4.5 to 4.10.
CONDITIONAL ON the finite branch maximum, with the moment iteration proved here. -/
theorem dyadic_block_upper380 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤
      Real.exp (t * M) * Real.exp ((Real.log (dyadicMoment281 t M) / M) * L) := by
  let F := dyadicMoment281 t M
  have hF1 : 1 ≤ F := by
    have hcont := continuous_blockAverage M t 1
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (fun β hβ => dyadic_branch_max380 t M ht hM β hβ)
    have he := expMoment_block_eq 0 M t 1
    simp only [zero_add, momentIntegrand, G, Finset.range_zero, Finset.sum_empty, mul_zero,
      Complex.zero_re, Real.exp_zero, one_mul] at he
    have hmean : 1 ≤ expMoment M t 1 := by
      simpa only [expMoment, momentIntegrand, one_mul] using real_exp_moment_one_le380 t M
    rw [← he] at hi
    have hf : expMoment M t 1 ≤ F := by simpa [F] using hi
    exact hmean.trans hf
  have hF : 0 ≤ F := le_trans (by norm_num) hF1
  have hstep (n : ℕ) : expMoment (n + M) t 1 ≤ F * expMoment n t 1 := by
    rw [expMoment_block_eq]
    have hc : Continuous (fun β : ℝ => momentIntegrand n t 1 β * blockAverage M t 1 β) := by fun_prop
    have hd : Continuous (fun β : ℝ => F * momentIntegrand n t 1 β) := by fun_prop
    calc
      _ ≤ ∫ β : ℝ in 0..1, F * momentIntegrand n t 1 β :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _) (fun β hβ => by
            have hh := mul_le_mul_of_nonneg_left (dyadic_branch_max380 t M ht hM β hβ)
              (Real.exp_nonneg (t * (1 * G n β).re))
            simpa only [momentIntegrand, mul_comm] using hh)
      _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
  have hiter (r n : ℕ) : expMoment (r + n * M) t 1 ≤ F ^ n * expMoment r t 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      calc
        _ ≤ F * expMoment (r + n * M) t 1 := hstep _
        _ ≤ F * (F ^ n * expMoment r t 1) := mul_le_mul_of_nonneg_left ih hF
        _ = _ := by ring
  have hm := hiter (L % M) (L / M)
  have he : L % M + L / M * M = L := by simpa only [Nat.mul_comm] using Nat.mod_add_div L M
  rw [he] at hm
  have hrem : expMoment (L % M) t 1 ≤ Real.exp (t * M) := by
    apply (expMoment_trivial _ ht (by simp : ‖(1 : ℂ)‖ ≤ 1)).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mod_lt L hM).le) ht
  have hfp : 0 < F := lt_of_lt_of_le (by norm_num) hF1
  have hlog : 0 ≤ Real.log F := Real.log_nonneg hF1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : F ^ (L / M) ≤ Real.exp ((Real.log F / M) * L) := by
    rw [show F ^ (L / M) = Real.exp (((L / M : ℕ) : ℝ) * Real.log F) by
      rw [Real.exp_nat_mul, Real.exp_log hfp], Real.exp_le_exp]
    rw [show Real.log F / M * L = ((L : ℝ) * Real.log F) / M by ring, le_div_iff₀ hMr]
    have hq : (((L / M : ℕ) : ℝ) * M) ≤ L := by exact_mod_cast Nat.div_mul_le_self L M
    nlinarith [mul_le_mul_of_nonneg_left hq hlog]
  have hfin := hm.trans ((mul_le_mul_of_nonneg_left hrem (pow_nonneg hF _)).trans
    (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (t * M))))
  simpa only [expMoment, momentIntegrand, one_mul, mul_comm, F] using hfin

/-- P0026 Theorem 2 part b, exactly the existing finite dyadic pressure conclusion.
CONDITIONAL ON supermultiplicativity and the dyadic block envelope. -/
theorem dyadic_real_moment_bound_decomposed380 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤
      Real.exp ((Real.log (dyadicMoment281 t M) / M) * L) := by
  apply supermultiplicative_remove_prefactor380
    (fun n => ∫ x : ℝ in 0..1, Real.exp (t * (G n x).re)) (Real.exp (t * M))
    (Real.log (dyadicMoment281 t M) / M)
  · simp [G]
  · intro n
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.exp_nonneg _)
  · exact real_moment_supermultiplicative380 t ht
  · exact dyadic_block_upper380 t M ht hM

set_option format.width 240
#print axioms real_moment_supermultiplicative380
#print axioms dyadic_branch_max380
#print axioms dyadic_block_upper380
#print axioms dyadic_real_moment_bound_decomposed380

end LeanLab.PlattTrudgian2014

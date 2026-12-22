/-
AI wrote this Lean code. Binary Goldbach is open.
P0026 pages 172 to 175 Theorem 2 and pages 184 to 185 display 7.1 and Corollary 2.
The finite numerical leaf is separate from the uniform analytic transfer.
-/
import LeanLab.PlattTrudgian2014.Decomp281a
import LeanLab.PlattTrudgian2014.Decomp125b

namespace LeanLab.PlattTrudgian2014

open MeasureTheory Complex Finset

/-- P0026 page 174, the normalized dyadic sum E star at length M. -/
noncomputable def dyadicMoment281 (t : ℝ) (M : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(M : ℤ)) *
    ∑ k ∈ Finset.range (2 ^ M), Real.exp (t * (G M ((k : ℝ) / (2 : ℝ) ^ M)).re)

private theorem phase_mul421_k7q2 (u v : ℝ) : phase u * phase v = phase (u + v) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_star421_k7q2 (u : ℝ) : star (phase u) = phase (-u) := by
  change (starRingEnd ℂ) (phase u) = phase (-u)
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem phase_prod421_k7q2 {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∏ i ∈ s, phase (u i)) = phase (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, phase_mul421_k7q2]

private theorem phase_integer_integral421_k7q2 (k : ℤ) :
    (∫ x : ℝ in 0..1, (phase ((k : ℝ) * x)).re) = if k = 0 then 1 else 0 := by
  have he (x : ℝ) : (phase ((k : ℝ) * x)).re =
      Real.cos ((2 * Real.pi * k) * x) := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  simp_rw [he]
  by_cases hk : k = 0
  · simp [hk]
  · have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left Real.cos
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkr)]
    have hs : Real.sin (2 * Real.pi * k) = 0 := by
      convert Real.sin_int_mul_pi (2 * k) using 1 <;> push_cast <;> ring
    simp [integral_cos, hs, hk]

private theorem G_power_tuples421_k7q2 (L a : ℕ) (x : ℝ) :
    (G L x) ^ a = ∑ u : Fin a → Fin L,
      phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ)) : ℝ) * x) := by
  have hg : G L x = ∑ j : Fin L, phase ((2 : ℝ) ^ (j : ℕ) * x) := by
    rw [G_eq_sum_phase]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  rw [hg, Fintype.sum_pow]
  apply sum_congr rfl
  intro u hu
  rw [phase_prod421_k7q2]
  congr 1
  push_cast
  rw [sum_mul]

private theorem real_power_binomial421_k7q2 (z : ℂ) (n : ℕ) :
    (2 : ℝ) ^ n * z.re ^ n =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (z ^ k * (star z) ^ (n - k)).re := by
  have hz : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have h := congrArg Complex.re (add_pow z (star z) n)
  rw [hz] at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, Complex.re_sum] at h
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, zero_mul, sub_zero, mul_comm] using h

private theorem phase_nat_mul421_k7q2 (u : ℝ) (n : ℕ) : phase (u * n) = phase u ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_grid_max421_k7q2 (k : ℤ) (q : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ r ∈ range q, (phase ((k : ℝ) * ((β + r) / (q : ℝ)))).re) ≤
      ∑ r ∈ range q, (phase ((k : ℝ) * ((r : ℝ) / (q : ℝ)))).re := by
  let z : ℂ := phase ((k : ℝ) / q)
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hzq : z ^ q = 1 := by
    dsimp only [z]
    rw [← phase_nat_mul421_k7q2]
    have he : (k : ℝ) / q * q = k := by field_simp [hqr]
    rw [he]
    unfold phase
    rw [Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  have he (γ : ℝ) :
      (∑ r ∈ range q, phase ((k : ℝ) * ((γ + r) / (q : ℝ)))) =
        phase ((k : ℝ) * γ / q) * ∑ r ∈ range q, z ^ r := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    dsimp only [z]
    rw [← phase_nat_mul421_k7q2, phase_mul421_k7q2]
    congr 1
    ring
  have he0 : (∑ r ∈ range q, phase ((k : ℝ) * ((r : ℝ) / (q : ℝ)))) =
      ∑ r ∈ range q, z ^ r := by
    simpa [phase] using he 0
  rw [← Complex.re_sum, ← Complex.re_sum, he, he0]
  by_cases hz : z = 1
  · have hs : (∑ r ∈ range q, z ^ r) = (q : ℂ) := by simp [hz]
    rw [hs]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    have hb : (phase ((k : ℝ) * β / q)).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq (norm_phase _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg q)
  · have hs : (∑ r ∈ range q, z ^ r) = 0 := by
      have hh := geom_sum_mul z q
      rw [hzq, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hz)
    simp [hs]

private theorem G_mixed_tuples421_k7q2 (L a b : ℕ) (x : ℝ) :
    (G L x) ^ a * (star (G L x)) ^ b =
      ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L,
        phase (((∑ i : Fin a, (2 : ℕ) ^ (u i : ℕ) : ℤ) -
          (∑ i : Fin b, (2 : ℕ) ^ (v i : ℕ) : ℤ) : ℝ) * x) := by
  rw [show (star (G L x)) ^ b = star ((G L x) ^ b) by simp]
  rw [G_power_tuples421_k7q2 L a x, G_power_tuples421_k7q2 L b x]
  simp_rw [star_sum, phase_star421_k7q2]
  rw [sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [phase_mul421_k7q2]
  congr 1
  push_cast
  ring

private theorem mixed_grid_max421_k7q2 (L a b q : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ r ∈ range q,
      ((G L ((β + r) / (q : ℝ))) ^ a * (star (G L ((β + r) / (q : ℝ)))) ^ b).re) ≤
      ∑ r ∈ range q,
        ((G L ((r : ℝ) / (q : ℝ))) ^ a * (star (G L ((r : ℝ) / (q : ℝ)))) ^ b).re := by
  have hswap (f : ℕ → (Fin a → Fin L) → (Fin b → Fin L) → ℝ) :
      (∑ r ∈ range q, ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L, f r u v) =
        ∑ u : Fin a → Fin L, ∑ v : Fin b → Fin L, ∑ r ∈ range q, f r u v := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [sum_comm]
  simp_rw [G_mixed_tuples421_k7q2, Complex.re_sum]
  rw [hswap, hswap]
  apply sum_le_sum
  intro u hu
  apply sum_le_sum
  intro v hv
  simp only [← Int.cast_sub]
  exact phase_grid_max421_k7q2 _ q hq β

private theorem dyadic_power_sum_proved421_k7q2 (M n : ℕ) (hM : 0 < M)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∑ r ∈ range (2 ^ M), (G M ((β + r) / (2 : ℝ) ^ M)).re ^ n) ≤
      ∑ r ∈ range (2 ^ M), (G M ((r : ℝ) / (2 : ℝ) ^ M)).re ^ n := by
  let q : ℕ := 2 ^ M
  have hq : 0 < q := by positivity
  have he (γ : ℝ) :
      (2 : ℝ) ^ n * (∑ r ∈ range q, (G M ((γ + r) / (q : ℝ))).re ^ n) =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
          ∑ r ∈ range q, ((G M ((γ + r) / (q : ℝ))) ^ k *
            (star (G M ((γ + r) / (q : ℝ)))) ^ (n - k)).re := by
    rw [mul_sum]
    simp_rw [real_power_binomial421_k7q2]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [mul_sum]
  have hm : (2 : ℝ) ^ n * (∑ r ∈ range q, (G M ((β + r) / (q : ℝ))).re ^ n) ≤
      (2 : ℝ) ^ n * (∑ r ∈ range q, (G M ((0 + r) / (q : ℝ))).re ^ n) := by
    rw [he, he]
    apply sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [zero_add] using mixed_grid_max421_k7q2 M k (n - k) q hq β
  have hh : (∑ r ∈ range q, (G M ((β + r) / (q : ℝ))).re ^ n) ≤
      ∑ r ∈ range q, (G M ((0 + r) / (q : ℝ))).re ^ n :=
    (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
    (by simpa only [mul_comm] using hm)
  simpa only [q, zero_add, Nat.cast_pow, Nat.cast_ofNat] using hh

private theorem finite_exponential_series421_k7q2 {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    HasSum (fun n : ℕ => ∑ r ∈ s, (u r) ^ n / n.factorial)
      (∑ r ∈ s, Real.exp (u r)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  | @insert a s ha ih =>
    have he : HasSum (fun n : ℕ => (u a) ^ n / n.factorial) (Real.exp (u a)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    simpa only [sum_insert ha] using he.add ih

private theorem dyadic_power_sum_max421_k7q2 (M n : ℕ) (hM : 0 < M)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∑ r ∈ range (2 ^ M), (G M ((β + r) / (2 : ℝ) ^ M)).re ^ n) ≤
      ∑ r ∈ range (2 ^ M), (G M ((r : ℝ) / (2 : ℝ) ^ M)).re ^ n :=
  dyadic_power_sum_proved421_k7q2 M n hM β hβ

private theorem G_add_length_k7q2 (L h : ℕ) (x : ℝ) :
    G (L + h) x = G h x + G L ((2 : ℝ) ^ h * x) := by
  rw [Nat.add_comm L h]
  simp only [G_eq_sum_phase, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  rw [pow_add]
  ring

private theorem G_add_nat_k7q2 (L : ℕ) (x : ℝ) (n : ℕ) : G L (x + n) = G L x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, G_add_one, ih]

private theorem G_inverse_branch_k7q2 (L h r : ℕ) (β : ℝ) :
    G (L + h) ((β + r) / (2 : ℝ) ^ h) =
      G h ((β + r) / (2 : ℝ) ^ h) + G L β := by
  rw [G_add_length_k7q2]
  have he : (2 : ℝ) ^ h * ((β + r) / (2 : ℝ) ^ h) = β + r := by field_simp
  rw [he, G_add_nat_k7q2]

private theorem moment_inverse_branch_k7q2 (L h r : ℕ) (β t : ℝ) (ρ : ℂ) :
    momentIntegrand (L + h) t ρ ((β + r) / (2 : ℝ) ^ h) =
      momentIntegrand L t ρ β * momentIntegrand h t ρ ((β + r) / (2 : ℝ) ^ h) := by
  simp only [momentIntegrand, G_inverse_branch_k7q2, mul_add, Complex.add_re, Real.exp_add]
  ring

private theorem integral_branches_k7q2 {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, f x) =
      1 / (n : ℝ) * ∫ β in (0 : ℝ)..1, ∑ r ∈ range n, f ((β + r) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun r : ℕ => (r : ℝ) / n) (n := n)
    (fun k hk => hf.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, div_self hn0] at hsum
  have hbranch (r : ℕ) : (∫ β in (0 : ℝ)..1, f ((β + r) / n)) =
      (n : ℝ) * ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x := by
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_div_add f hn0]
    simp only [zero_div, zero_add, smul_eq_mul]
    congr 1
    congr 1 <;> ring
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [hbranch]
    rw [← Finset.mul_sum]
    rw [show (∑ r ∈ range n, ∫ x in (r : ℝ) / n..((r : ℝ) + 1) / n, f x) =
      ∫ x in (0 : ℝ)..1, f x by simpa only [Nat.cast_add, Nat.cast_one] using hsum]
    field_simp
  · intro r hr
    exact (hf.comp (by fun_prop)).intervalIntegrable _ _

private theorem real_sum_integral_zero380_k7q2 (L : ℕ) :
    (∫ x : ℝ in 0..1, (G L x).re) = 0 := by
  simp only [G_eq_sum_phase, Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_eq_zero
    intro j _
    have he (x : ℝ) : (phase ((2 : ℝ) ^ j * x)).re =
        Real.cos ((2 * Real.pi * (2 : ℝ) ^ j) * x) := by
      unfold phase
      rw [Complex.exp_ofReal_mul_I_re]
      congr 1
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity :
      2 * Real.pi * (2 : ℝ) ^ j ≠ 0)]
    have hs : Real.sin (2 * Real.pi * (2 : ℝ) ^ j) = 0 := by
      convert Real.sin_nat_mul_pi (2 * 2 ^ j) using 1 <;> push_cast <;> ring
    simp [integral_cos, hs]
  · intro j _
    exact (by fun_prop : Continuous (fun x : ℝ => (phase ((2 : ℝ) ^ j * x)).re)).intervalIntegrable _ _

private theorem real_exp_moment_one_le380_k7q2 (t : ℝ) (L : ℕ) :
    1 ≤ ∫ x : ℝ in 0..1, Real.exp (t * (G L x).re) := by
  have hf : Continuous (fun x : ℝ => 1 + t * (G L x).re) := by fun_prop
  have hg : Continuous (fun x : ℝ => Real.exp (t * (G L x).re)) := by fun_prop
  have hm := intervalIntegral.integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)
    (fun x => by linarith [Real.add_one_le_exp (t * (G L x).re)])
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x : ℝ => t * (G L x).re) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => t * (G L x).re)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    real_sum_integral_zero380_k7q2] at hm
  simpa using hm

private theorem supermultiplicative_remove_prefactor380_k7q2 (u : ℕ → ℝ) (C p : ℝ)
    (hzero : u 0 = 1) (hnonneg : ∀ n, 0 ≤ u n)
    (hprod : ∀ m n, u m * u n ≤ u (m + n))
    (hbound : ∀ n, u n ≤ C * Real.exp (p * n)) (L : ℕ) :
    u L ≤ Real.exp (p * L) := by
  have hpow (n : ℕ) : u L ^ n ≤ u (n * L) := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_right ih (hnonneg L)).trans (hprod _ _)
  by_contra h
  have hq : 1 < u L / Real.exp (p * L) :=
    (one_lt_div (Real.exp_pos _)).mpr (lt_of_not_ge h)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hq
  have hle : (u L / Real.exp (p * L)) ^ n ≤ C := by
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos _) n)]
    calc
      _ ≤ u (n * L) := hpow n
      _ ≤ C * Real.exp (p * (n * L : ℕ)) := hbound _
      _ = C * Real.exp (p * L) ^ n := by
        rw [← Real.exp_nat_mul]
        push_cast
        congr 2
        ring
  exact (not_lt_of_ge hle) hn

private theorem phase_real_natAbs421_k7q2 (k : ℤ) (x : ℝ) :
    (phase ((k : ℝ) * x)).re = Real.cos (2 * Real.pi * (k.natAbs : ℝ) * x) := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I_re]
  have he : 2 * Real.pi * ((k : ℝ) * x) = 2 * Real.pi * k * x := by ring
  rw [he]
  cases k with
  | ofNat n => simp
  | negSucc n =>
    change Real.cos (2 * Real.pi * ((Int.negSucc n : ℤ) : ℝ) * x) =
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x)
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring

private theorem finite_cosine_collect421_k7q2 {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ν : ι → ℕ) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Function.HasFiniteSupport b ∧ Summable b ∧
      (∑' k : ℕ, b k) = ∑ i : ι, w i ∧
      ∀ x : ℝ, (∑ i : ι, w i * Real.cos (2 * Real.pi * ν i * x)) =
        ∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * x) := by
  classical
  let b : ℕ → ℝ := fun k => ∑ i : ι, if k = ν i then w i else 0
  have hb (k : ℕ) : 0 ≤ b k := by
    dsimp only [b]
    apply sum_nonneg
    intro i hi
    split_ifs
    · exact hw i
    · exact le_rfl
  have hf : Function.HasFiniteSupport b := by
    change (Function.support b).Finite
    apply (Finset.finite_toSet (univ.image ν)).subset
    intro k hk
    by_contra hnot
    have hne (i : ι) : k ≠ ν i := by
      intro he
      apply hnot
      simpa only [he, Finset.mem_coe] using (mem_image.mpr ⟨i, mem_univ i, rfl⟩ : ν i ∈ univ.image ν)
    have hz : b k = 0 := by simp [b, hne]
    exact hk hz
  have hs (s : Finset ι) (x : ℝ) :
      HasSum (fun k : ℕ => ∑ i ∈ s,
        (if k = ν i then w i else 0) * Real.cos (2 * Real.pi * k * x))
        (∑ i ∈ s, w i * Real.cos (2 * Real.pi * ν i * x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
    | @insert i s hi ih =>
      have hz : HasSum (fun k : ℕ =>
          (if k = ν i then w i else 0) * Real.cos (2 * Real.pi * k * x))
          (w i * Real.cos (2 * Real.pi * ν i * x)) := by
        apply (_root_.hasSum_ite_eq (ν i) (w i * Real.cos (2 * Real.pi * ν i * x))).congr_fun
        intro k
        by_cases he : k = ν i <;> simp [he]
      simpa only [sum_insert hi] using hz.add ih
  have he (x : ℝ) : HasSum (fun k : ℕ => b k * Real.cos (2 * Real.pi * k * x))
      (∑ i : ι, w i * Real.cos (2 * Real.pi * ν i * x)) := by
    simpa only [b, sum_mul] using hs univ x
  have hsum : HasSum b (∑ i : ι, w i) := by simpa using he 0
  exact ⟨b, hb, hf, hsum.summable, hsum.tsum_eq, fun x => (he x).tsum_eq.symm⟩

private theorem real_power_cosine_coefficients_proved421_k7q2 (L n : ℕ) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Function.HasFiniteSupport b ∧ Summable b ∧
      (∑' k : ℕ, b k) = (L : ℝ) ^ n ∧
      ∀ x : ℝ, (G L x).re ^ n = ∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * x) := by
  let I := Σ k : Fin (n + 1), (Fin (k : ℕ) → Fin L) × (Fin (n - (k : ℕ)) → Fin L)
  let w : I → ℝ := fun i => (n.choose (i.1 : ℕ) : ℝ)
  let ν : I → ℕ := fun i =>
    ((∑ j : Fin (i.1 : ℕ), (2 : ℤ) ^ (i.2.1 j : ℕ)) -
      (∑ j : Fin (n - (i.1 : ℕ)), (2 : ℤ) ^ (i.2.2 j : ℕ))).natAbs
  obtain ⟨c, hc, hcf, hcs, hcm, hce⟩ := finite_cosine_collect421_k7q2 w
    (fun i => Nat.cast_nonneg _) ν
  have hp (x : ℝ) : (2 : ℝ) ^ n * (G L x).re ^ n =
      ∑ i : I, w i * Real.cos (2 * Real.pi * ν i * x) := by
    have hh := real_power_binomial421_k7q2 (G L x) n
    simp_rw [G_mixed_tuples421_k7q2, Complex.re_sum, ← Int.cast_sub, phase_real_natAbs421_k7q2] at hh
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hh
    dsimp only [I, w, ν]
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type, ← mul_sum]
    let f : ℕ → ℝ := fun k => (n.choose k : ℝ) *
      ∑ u : Fin k → Fin L, ∑ v : Fin (n - k) → Fin L,
        Real.cos (2 * Real.pi *
          (((∑ j : Fin k, (2 : ℤ) ^ (u j : ℕ)) -
            (∑ j : Fin (n - k), (2 : ℤ) ^ (v j : ℕ))).natAbs : ℝ) * x)
    change (2 : ℝ) ^ n * (G L x).re ^ n = ∑ k : Fin (n + 1), f k
    rw [Fin.sum_univ_eq_sum_range f (n + 1)]
    exact hh
  let b : ℕ → ℝ := fun k => c k / (2 : ℝ) ^ n
  have hbp (k : ℕ) : 0 ≤ b k := div_nonneg (hc k) (by positivity)
  have hbf : Function.HasFiniteSupport b := by
    change (Function.support b).Finite
    apply hcf.subset
    intro k hk
    change c k ≠ 0
    intro he
    apply hk
    simp [b, he]
  have hbs : Summable b := hcs.div_const _
  have hbe (x : ℝ) : (G L x).re ^ n =
      ∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * x) := by
    simp_rw [b, div_mul_eq_mul_div]
    rw [tsum_div_const, ← hce x, ← hp x]
    field_simp
  have hbm : (∑' k : ℕ, b k) = (L : ℝ) ^ n := by
    have he := hbe 0
    simpa [G_eq_sum_phase, phase] using he.symm
  exact ⟨b, hbp, hbf, hbs, hbm, hbe⟩

private theorem real_power_cosine_coefficients421_k7q2 (L n : ℕ) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Function.HasFiniteSupport b ∧ Summable b ∧
      (∑' k : ℕ, b k) = (L : ℝ) ^ n ∧
      ∀ x : ℝ, (G L x).re ^ n = ∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * x) := by
  exact real_power_cosine_coefficients_proved421_k7q2 L n

set_option maxHeartbeats 2000000 in
private theorem cosine_Taylor_regroup421_k7q2 (t A : ℝ) (ht : 0 ≤ t) (hA : 0 ≤ A)
    (f : ℝ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ n k, 0 ≤ b n k)
    (hs : ∀ n, Summable (b n)) (hmass : ∀ n, (∑' k : ℕ, b n k) = A ^ n)
    (hpow : ∀ n x, f x ^ n = ∑' k : ℕ, b n k * Real.cos (2 * Real.pi * k * x)) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable (fun k => |a k|) ∧
      ∀ x : ℝ, Real.exp (t * f x) = ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x) := by
  let w : ℕ → ℕ → ℝ := fun n k => (t ^ n / n.factorial) * b n k
  have hwp (n k : ℕ) : 0 ≤ w n k :=
    mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (hb n k)
  have hw : Summable (fun p : ℕ × ℕ => w p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => hwp p.1 p.2)).mpr
    constructor
    · intro n
      change Summable (fun k : ℕ => (t ^ n / (n.factorial : ℝ)) * b n k)
      exact (hs n).mul_left (t ^ n / (n.factorial : ℝ))
    · change Summable (fun n : ℕ => ∑' k : ℕ, w n k)
      have he (n : ℕ) : (∑' k : ℕ, w n k) = (t * A) ^ n / n.factorial := by
        dsimp only [w]
        rw [tsum_mul_left, hmass n, mul_pow]
        ring
      simp_rw [he]
      exact NormedSpace.expSeries_div_summable (t * A)
  have hws : Summable (fun p : ℕ × ℕ => w p.2 p.1) :=
    hw.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hcols := (summable_prod_of_nonneg (fun p : ℕ × ℕ => hwp p.2 p.1)).mp hws
  let a : ℕ → ℝ := fun k => ∑' n : ℕ, w n k
  have hap (k : ℕ) : 0 ≤ a k := tsum_nonneg fun n => hwp n k
  refine ⟨a, hap, ?_, fun x => ?_⟩
  · have he : (fun k => |a k|) = a := funext fun k => abs_of_nonneg (hap k)
    rw [he]
    exact hcols.2
  · have hbound (p : ℕ × ℕ) :
        ‖w p.1 p.2 * Real.cos (2 * Real.pi * p.2 * x)‖ ≤ w p.1 p.2 := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hwp p.1 p.2)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hwp _ _)).trans_eq (mul_one _)
    have hfunc : Summable (Function.uncurry (fun n k =>
        w n k * Real.cos (2 * Real.pi * k * x))) := hw.of_norm_bounded hbound
    have hrow (n : ℕ) : (∑' k : ℕ, w n k * Real.cos (2 * Real.pi * k * x)) =
        (t * f x) ^ n / n.factorial := by
      calc
        _ = (t ^ n / n.factorial) * (∑' k : ℕ, b n k * Real.cos (2 * Real.pi * k * x)) := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro k
          dsimp only [w]
          ring
        _ = _ := by rw [← hpow n x, mul_pow]; ring
    have hexp : HasSum (fun n : ℕ => (t * f x) ^ n / n.factorial) (Real.exp (t * f x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    calc
      _ = ∑' n : ℕ, (t * f x) ^ n / n.factorial := hexp.tsum_eq.symm
      _ = ∑' n : ℕ, ∑' k : ℕ, w n k * Real.cos (2 * Real.pi * k * x) := by simp_rw [hrow]
      _ = ∑' k : ℕ, ∑' n : ℕ, w n k * Real.cos (2 * Real.pi * k * x) := hfunc.tsum_comm.symm
      _ = _ := by simp_rw [tsum_mul_right]; rfl

private theorem positive_cosine_expansion_decomposed421_k7q2 (t : ℝ) (ht : 0 ≤ t) (L : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable (fun k => |a k|) ∧
      ∀ x : ℝ, Real.exp (t * (G L x).re) =
        ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x) := by
  choose b hb hfin hs hm hp using real_power_cosine_coefficients421_k7q2 L
  exact cosine_Taylor_regroup421_k7q2 t L ht (Nat.cast_nonneg _) (fun x => (G L x).re) b hb hs hm hp

private theorem cosine_integer_integral421_k7q2 (k : ℤ) :
    (∫ x : ℝ in 0..1, Real.cos (2 * Real.pi * k * x)) = if k = 0 then 1 else 0 := by
  have he (x : ℝ) : Real.cos (2 * Real.pi * k * x) = (phase ((k : ℝ) * x)).re := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  simp_rw [he]
  exact phase_integer_integral421_k7q2 k

private theorem cosine_modes_integral421_k7q2 (k n : ℕ) :
    (∫ x : ℝ in 0..1, Real.cos (2 * Real.pi * k * x) *
      Real.cos (2 * Real.pi * n * x)) = if k = n then (if n = 0 then 1 else 1 / 2) else 0 := by
  have he (x : ℝ) :
      2 * (Real.cos (2 * Real.pi * k * x) * Real.cos (2 * Real.pi * n * x)) =
        Real.cos (2 * Real.pi * (((k : ℤ) - n : ℤ) : ℝ) * x) +
          Real.cos (2 * Real.pi * (((k : ℤ) + n : ℤ) : ℝ) * x) := by
    have hsub : 2 * Real.pi * (((k : ℤ) - n : ℤ) : ℝ) * x =
        2 * Real.pi * k * x - 2 * Real.pi * n * x := by push_cast; ring
    have hadd : 2 * Real.pi * (((k : ℤ) + n : ℤ) : ℝ) * x =
        2 * Real.pi * k * x + 2 * Real.pi * n * x := by push_cast; ring
    rw [hsub, hadd]
    simpa only [mul_assoc] using Real.two_mul_cos_mul_cos
      (2 * Real.pi * k * x) (2 * Real.pi * n * x)
  have hi := congrArg (fun f : ℝ → ℝ => ∫ x : ℝ in 0..1, f x) (funext he)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ =>
        Real.cos (2 * Real.pi * (((k : ℤ) - n : ℤ) : ℝ) * x))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ =>
        Real.cos (2 * Real.pi * (((k : ℤ) + n : ℤ) : ℝ) * x))).intervalIntegrable _ _),
    cosine_integer_integral421_k7q2, cosine_integer_integral421_k7q2] at hi
  by_cases hkn : k = n
  · subst k
    by_cases hn : n = 0
    · simp [hn]
    · have hp : (n : ℤ) + n ≠ 0 := by omega
      simp [hn, hp] at hi ⊢
      linarith
  · have hm : (k : ℤ) - n ≠ 0 := by omega
    have hp : (k : ℤ) + n ≠ 0 := by omega
    simp [hkn, hm, hp] at hi ⊢
    linarith

private theorem cosine_series_coefficient421_k7q2 (a : ℕ → ℝ) (ha : Summable (fun k => |a k|)) (n : ℕ) :
    (∫ x : ℝ in 0..1, (∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) *
      Real.cos (2 * Real.pi * n * x)) = if n = 0 then a 0 else a n / 2 := by
  have hb (k : ℕ) (x : ℝ) : ‖a k * Real.cos (2 * Real.pi * k * x)‖ ≤ |a k| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hb' (k : ℕ) (x : ℝ) : ‖(a k * Real.cos (2 * Real.pi * k * x)) *
      Real.cos (2 * Real.pi * n * x)‖ ≤ |a k| := by
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (hb k x) (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  have hs (x : ℝ) : Summable (fun k : ℕ => a k * Real.cos (2 * Real.pi * k * x)) :=
    ha.of_norm_bounded (fun k => hb k x)
  have hm : HasSum (fun k : ℕ => ∫ x : ℝ in 0..1,
      (a k * Real.cos (2 * Real.pi * k * x)) * Real.cos (2 * Real.pi * n * x))
      (∫ x : ℝ in 0..1, (∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) *
        Real.cos (2 * Real.pi * n * x)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k (_ : ℝ) => |a k|)
    · intro k
      exact (by fun_prop : Continuous (fun x : ℝ =>
        (a k * Real.cos (2 * Real.pi * k * x)) * Real.cos (2 * Real.pi * n * x))).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun x hx => hb' k x
    · exact Filter.Eventually.of_forall fun x hx => ha
    · exact continuous_const.intervalIntegrable 0 1
    · exact Filter.Eventually.of_forall fun x hx => (hs x).hasSum.mul_right _
  have hscalar (k : ℕ) : (∫ x : ℝ in 0..1,
      (a k * Real.cos (2 * Real.pi * k * x)) * Real.cos (2 * Real.pi * n * x)) =
      a k * (if k = n then (if n = 0 then 1 else 1 / 2) else 0) := by
    have he (x : ℝ) : (a k * Real.cos (2 * Real.pi * k * x)) * Real.cos (2 * Real.pi * n * x) =
        a k * (Real.cos (2 * Real.pi * k * x) * Real.cos (2 * Real.pi * n * x)) := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, cosine_modes_integral421_k7q2]
  rw [← hm.tsum_eq]
  simp_rw [hscalar]
  by_cases hn : n = 0
  · simp [hn, mul_ite]
  · simp [hn, mul_ite, div_eq_mul_inv]

private theorem cosine_series_product_proved421_k7q2 (a b : ℕ → ℝ)
    (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    (q : ℕ) (hq : 0 < q) :
    (∫ x : ℝ in 0..1,
      (∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) *
        (∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))) =
      a 0 * b 0 + (1 / 2 : ℝ) * ∑' k : ℕ, a ((k + 1) * q) * b (k + 1) := by
  let f : ℝ → ℝ := fun x => ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)
  let A : ℝ := ∑' k : ℕ, |a k|
  have hA : 0 ≤ A := tsum_nonneg fun k => abs_nonneg _
  have ha_bound (k : ℕ) (x : ℝ) : ‖a k * Real.cos (2 * Real.pi * k * x)‖ ≤ |a k| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hf : Continuous f := continuous_tsum (fun k => by fun_prop) ha ha_bound
  have hf_bound (x : ℝ) : ‖f x‖ ≤ A := by
    have hs : Summable (fun k : ℕ => ‖a k * Real.cos (2 * Real.pi * k * x)‖) :=
      ha.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ha_bound k x)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => ha_bound k x) ha)
  have hb_bound (k : ℕ) (x : ℝ) : ‖b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x))‖ ≤ |b k| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hprod_bound (k : ℕ) (x : ℝ) :
      ‖f x * (b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))‖ ≤ A * |b k| := by
    rw [norm_mul]
    exact mul_le_mul (hf_bound x) (hb_bound k x) (norm_nonneg _) hA
  have hm : HasSum (fun k : ℕ => ∫ x : ℝ in 0..1,
      f x * (b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x))))
      (∫ x : ℝ in 0..1, f x * (∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k (_ : ℝ) => A * |b k|)
    · intro k
      exact (hf.mul (by fun_prop : Continuous (fun x : ℝ =>
        b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x))))).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun x hx => hprod_bound k x
    · exact Filter.Eventually.of_forall fun x hx => hb.mul_left A
    · exact continuous_const.intervalIntegrable 0 1
    · exact Filter.Eventually.of_forall fun x hx =>
        (hb.of_norm_bounded (fun k => hb_bound k x)).hasSum.mul_left (f x)
  have hi (k : ℕ) : (∫ x : ℝ in 0..1,
      f x * (b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))) =
        b k * (if k * q = 0 then a 0 else a (k * q) / 2) := by
    have he (x : ℝ) : f x * (b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x))) =
        b k * (f x * Real.cos (2 * Real.pi * ((k * q : ℕ) : ℝ) * x)) := by
      push_cast
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact cosine_series_coefficient421_k7q2 a ha (k * q)
  have hs : Summable (fun k : ℕ => b k * (if k * q = 0 then a 0 else a (k * q) / 2)) :=
    hm.summable.congr hi
  change (∫ x : ℝ in 0..1, f x * (∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))) = _
  rw [← hm.tsum_eq]
  simp_rw [hi]
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.zero_mul, ite_true]
  have hqk (k : ℕ) : (k + 1) * q ≠ 0 := Nat.mul_ne_zero (by omega) hq.ne'
  simp_rw [if_neg (hqk _)]
  have he (k : ℕ) : b (k + 1) * (a ((k + 1) * q) / 2) =
      (1 / 2 : ℝ) * (a ((k + 1) * q) * b (k + 1)) := by ring
  simp_rw [he]
  rw [tsum_mul_left]
  ring

private theorem positive_cosine_expansion421_k7q2 (t : ℝ) (ht : 0 ≤ t) (L : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable (fun k => |a k|) ∧
      ∀ x : ℝ, Real.exp (t * (G L x).re) =
        ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x) := by
  exact positive_cosine_expansion_decomposed421_k7q2 t ht L

private theorem cosine_series_integral421_k7q2 (a : ℕ → ℝ) (ha : Summable (fun k => |a k|)) :
    (∫ x : ℝ in 0..1, ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) = a 0 := by
  have hb (k : ℕ) (x : ℝ) : ‖a k * Real.cos (2 * Real.pi * k * x)‖ ≤ |a k| := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hs (x : ℝ) : Summable (fun k : ℕ => a k * Real.cos (2 * Real.pi * k * x)) :=
    ha.of_norm_bounded (fun k => hb k x)
  have hm : HasSum (fun k : ℕ => ∫ x : ℝ in 0..1,
      a k * Real.cos (2 * Real.pi * k * x))
      (∫ x : ℝ in 0..1, ∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k (_ : ℝ) => |a k|)
    · intro k
      exact (by fun_prop : Continuous (fun x : ℝ =>
        a k * Real.cos (2 * Real.pi * k * x))).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun x hx => hb k x
    · exact Filter.Eventually.of_forall fun x hx => ha
    · exact continuous_const.intervalIntegrable 0 1
    · exact Filter.Eventually.of_forall fun x hx => (hs x).hasSum
  have hc (k : ℕ) : (∫ x : ℝ in 0..1, Real.cos (2 * Real.pi * k * x)) =
      if k = 0 then 1 else 0 := by
    have he (x : ℝ) : Real.cos (2 * Real.pi * k * x) = (phase (((k : ℤ) : ℝ) * x)).re := by
      unfold phase
      rw [Complex.exp_ofReal_mul_I_re]
      push_cast
      congr 1
      ring
    simp_rw [he]
    simpa only [Int.natCast_eq_zero] using phase_integer_integral421_k7q2 (k : ℤ)
  rw [← hm.tsum_eq]
  simp_rw [intervalIntegral.integral_const_mul, hc]
  simp

private theorem cosine_series_product421_k7q2 (a b : ℕ → ℝ)
    (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    (q : ℕ) (hq : 0 < q) :
    (∫ x : ℝ in 0..1,
      (∑' k : ℕ, a k * Real.cos (2 * Real.pi * k * x)) *
        (∑' k : ℕ, b k * Real.cos (2 * Real.pi * k * ((q : ℝ) * x)))) =
      a 0 * b 0 + (1 / 2 : ℝ) * ∑' k : ℕ, a ((k + 1) * q) * b (k + 1) := by
  exact cosine_series_product_proved421_k7q2 a b ha hb q hq

private theorem real_moment_supermultiplicative_decomposed421_k7q2 (t : ℝ) (ht : 0 ≤ t) (m n : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G m x).re)) *
      (∫ x : ℝ in 0..1, Real.exp (t * (G n x).re)) ≤
        ∫ x : ℝ in 0..1, Real.exp (t * (G (m + n) x).re) := by
  obtain ⟨a, ha, has, hae⟩ := positive_cosine_expansion421_k7q2 t ht m
  obtain ⟨b, hb, hbs, hbe⟩ := positive_cosine_expansion421_k7q2 t ht n
  have hma : (∫ x : ℝ in 0..1, Real.exp (t * (G m x).re)) = a 0 := by
    simp_rw [hae]
    exact cosine_series_integral421_k7q2 a has
  have hnb : (∫ x : ℝ in 0..1, Real.exp (t * (G n x).re)) = b 0 := by
    simp_rw [hbe]
    exact cosine_series_integral421_k7q2 b hbs
  have hprod := cosine_series_product421_k7q2 a b has hbs (2 ^ m) (by positivity)
  have he (x : ℝ) : Real.exp (t * (G (m + n) x).re) =
      Real.exp (t * (G m x).re) * Real.exp (t * (G n ((2 : ℝ) ^ m * x)).re) := by
    rw [show m + n = n + m by omega, G_add_length_k7q2, Complex.add_re, mul_add, Real.exp_add]
  rw [hma, hnb]
  calc
    _ ≤ a 0 * b 0 + (1 / 2 : ℝ) * ∑' k : ℕ, a ((k + 1) * 2 ^ m) * b (k + 1) := by
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (tsum_nonneg fun k => mul_nonneg (ha _) (hb _)))
    _ = _ := by
      rw [← hprod]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [he, hae, hbe]
      simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem expMoment_trivial_k7q2 (L : ℕ) {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1) :
    expMoment L t ρ ≤ Real.exp (t * L) := by
  have hc : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]
    have hh : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  calc
    _ ≤ Real.cosh t ^ L := expMoment_le_cosh_pow L ht hρ
    _ ≤ Real.exp t ^ L := pow_le_pow_left₀ (Real.cosh_pos t).le hc L
    _ = Real.exp (t * L) := by rw [mul_comm, Real.exp_nat_mul]

private theorem dyadic_branch_max_local_k7q2 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (2 : ℝ) ^ M) * ∑ r ∈ Finset.range (2 ^ M),
      momentIntegrand M t 1 ((β + r) / (2 : ℝ) ^ M) ≤ dyadicMoment281 t M := by
  have hb := finite_exponential_series421_k7q2 (Finset.range (2 ^ M))
    (fun r => t * (G M ((β + r) / (2 : ℝ) ^ M)).re)
  have hz := finite_exponential_series421_k7q2 (Finset.range (2 ^ M))
    (fun r => t * (G M ((r : ℝ) / (2 : ℝ) ^ M)).re)
  have hs : (∑ r ∈ Finset.range (2 ^ M), Real.exp (t * (G M ((β + r) / (2 : ℝ) ^ M)).re)) ≤
      ∑ r ∈ Finset.range (2 ^ M), Real.exp (t * (G M ((r : ℝ) / (2 : ℝ) ^ M)).re) := by
    apply hasSum_le _ hb hz
    intro n
    simp_rw [mul_pow, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (dyadic_power_sum_max421_k7q2 M n hM β hβ)
        (Nat.cast_nonneg n.factorial)) (pow_nonneg ht n)
  unfold dyadicMoment281
  simp only [momentIntegrand, one_mul]
  simpa only [zpow_neg, zpow_natCast, one_div] using
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 : ℝ) / 2 ^ M by positivity)

private theorem expMoment_block_eq_local_k7q2 (L h : ℕ) (t : ℝ) (ρ : ℂ) :
    expMoment (L + h) t ρ =
      ∫ β in (0 : ℝ)..1, momentIntegrand L t ρ β *
        (1 / (2 : ℝ) ^ h * ∑ r ∈ Finset.range (2 ^ h),
          momentIntegrand h t ρ ((β + r) / (2 : ℝ) ^ h)) := by
  unfold expMoment
  rw [integral_branches_k7q2 (continuous_momentIntegrand _ _ _) (2 ^ h) (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext β
  simp only [moment_inverse_branch_k7q2]
  rw [← Finset.mul_sum]
  ring

private theorem dyadic_block_upper_local_k7q2 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤
      Real.exp (t * M) * Real.exp ((Real.log (dyadicMoment281 t M) / M) * L) := by
  let F := dyadicMoment281 t M
  let B : ℝ → ℝ := fun β =>
    1 / (2 : ℝ) ^ M * ∑ r ∈ Finset.range (2 ^ M),
      momentIntegrand M t 1 ((β + r) / (2 : ℝ) ^ M)
  have hBcont : Continuous B := by
    dsimp only [B]
    fun_prop
  have he0 := expMoment_block_eq_local_k7q2 0 M t 1
  have he : expMoment M t 1 = ∫ β in (0 : ℝ)..1, B β := by
    rw [zero_add] at he0
    simpa only [momentIntegrand, G, Finset.range_zero, Finset.sum_empty, mul_zero,
      Complex.zero_re, Real.exp_zero, one_mul, B] using he0
  have hF1 : 1 ≤ F := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hBcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      (fun β hβ => by simpa [B, F] using dyadic_branch_max_local_k7q2 t M ht hM β hβ)
    have hmean : 1 ≤ expMoment M t 1 := by
      simpa only [expMoment, momentIntegrand, one_mul] using real_exp_moment_one_le380_k7q2 t M
    rw [← he] at hi
    exact hmean.trans (by simpa [F] using hi)
  have hF : 0 ≤ F := le_trans (by norm_num) hF1
  have hstep (n : ℕ) : expMoment (n + M) t 1 ≤ F * expMoment n t 1 := by
    rw [expMoment_block_eq_local_k7q2]
    have hc : Continuous (fun β : ℝ => momentIntegrand n t 1 β * B β) := by
      dsimp only [B]
      fun_prop
    have hd : Continuous (fun β : ℝ => F * momentIntegrand n t 1 β) := by fun_prop
    calc
      _ ≤ ∫ β : ℝ in 0..1, F * momentIntegrand n t 1 β :=
        intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
          (hd.intervalIntegrable _ _) (fun β hβ => by
            have hh := mul_le_mul_of_nonneg_left
              (by simpa [B, F] using dyadic_branch_max_local_k7q2 t M ht hM β hβ)
              (Real.exp_nonneg (t * (1 * G n β).re))
            simpa only [momentIntegrand, mul_comm, B, F, one_div] using hh)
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
  have heL : L % M + L / M * M = L := by simpa only [Nat.mul_comm] using Nat.mod_add_div L M
  rw [heL] at hm
  have hrem : expMoment (L % M) t 1 ≤ Real.exp (t * M) := by
    apply (expMoment_trivial_k7q2 _ ht (by simp : ‖(1 : ℂ)‖ ≤ 1)).trans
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

private theorem dyadic_real_moment_bound_local_k7q2 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤
      Real.exp ((Real.log (dyadicMoment281 t M) / M) * L) := by
  apply supermultiplicative_remove_prefactor380_k7q2
    (fun n => ∫ x : ℝ in 0..1, Real.exp (t * (G n x).re)) (Real.exp (t * M))
    (Real.log (dyadicMoment281 t M) / M)
  · simp [G]
  · intro n
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.exp_nonneg _)
  · exact real_moment_supermultiplicative_decomposed421_k7q2 t ht
  · exact dyadic_block_upper_local_k7q2 t M ht hM


/-- LEAF. P0026 pages 174 to 175, Theorem 2 part b, displays 4.5 to 4.12.
A single finite dyadic sum bounds the exponential rate of every real moment.
This leaf has no norm comparison and no numerical large values threshold. -/
theorem dyadic_real_moment_bound281 (t : ℝ) (M : ℕ) (ht : 0 ≤ t) (hM : 0 < M)
    (L : ℕ) :
    (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤
      Real.exp ((Real.log (dyadicMoment281 t M) / M) * L) := by
  exact dyadic_real_moment_bound_local_k7q2 t M ht hM L

/-- LEAF. P0026 pages 184 to 185, display 7.1 and the Corollary 2 calculation.
Some positive parameter and finite dyadic length give a strict three fifths pressure gap.
The degree 19 polynomial and repeated squaring give this finite numerical input.
This states only the finite calculation and contains no uniform norm moment bound. -/
theorem three_fifths_dyadic_pressure281 :
    ∃ t : ℝ, ∃ M : ℕ, 0 < t ∧ 0 < M ∧
      Real.log (dyadicMoment281 t M) / M + (3 / 5 : ℝ) * Real.log 2 <
        t * 0.7894008449792309 := by
  sorry

/-- P0026 display 7.1 and Corollary 2, exactly the existing moment certificate.
CONDITIONAL ON the finite numerical leaf and the shared analytic comparison leaves. -/
theorem pr_three_fifths_moment_certificate_decomposed281 :
    ∃ t A b : ℝ, 0 < t ∧ 0 ≤ A ∧
      b < t * 0.7894008449792309 - (3 / 5) * Real.log 2 ∧
      ∀ L : ℕ, (∫ x : ℝ in 0..1, Real.exp (t * ‖G L x‖)) ≤
        A * Real.exp (b * L) := by
  obtain ⟨t, M, ht, hM, hgap⟩ := three_fifths_dyadic_pressure281
  let p := Real.log (dyadicMoment281 t M) / M
  let δ := (t * 0.7894008449792309 - (3 / 5 : ℝ) * Real.log 2 - p) / 2
  have hδ : 0 < δ := by dsimp [δ, p]; linarith
  obtain ⟨C, hC, hcomp⟩ := norm_real_moment_comparison281 t ht.le
  obtain ⟨B, hB, habs⟩ := sqrt_prefactor_absorbed281 t δ ht.le hδ
  refine ⟨t, C * B, p + δ, ht, mul_nonneg hC hB, ?_, fun L => ?_⟩
  · dsimp [δ, p]
    linarith
  · have hm : (∫ x : ℝ in 0..1, Real.exp (t * (G L x).re)) ≤ Real.exp (p * L) :=
      dyadic_real_moment_bound281 t M ht.le hM L
    calc
      _ ≤ C * (1 + Real.sqrt (t * L)) * Real.exp (p * L) :=
        (hcomp L).trans (mul_le_mul_of_nonneg_left hm (by positivity))
      _ ≤ C * (B * Real.exp (δ * L)) * Real.exp (p * L) := by
        gcongr
        exact habs L
      _ = C * B * (Real.exp (δ * L) * Real.exp (p * L)) := by ring
      _ = C * B * Real.exp ((p + δ) * L) := by
        rw [← Real.exp_add]
        congr 2
        ring

set_option format.width 240

#print axioms dyadic_real_moment_bound281
#print axioms three_fifths_dyadic_pressure281
#print axioms pr_three_fifths_moment_certificate_decomposed281

end LeanLab.PlattTrudgian2014

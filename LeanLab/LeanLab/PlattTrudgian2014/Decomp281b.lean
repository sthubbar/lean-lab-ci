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

private theorem coeff_cert_z4m8 :
    let tq : ℚ := (10041643 / 10 ^ 7 : ℚ)
    let bQ : Fin 17 → ℚ := ![
  (12684254523343179344041586 / 10000000000000000000000000 : ℚ),
  (11361632398136663072054035 / 10000000000000000000000000 : ℚ),
  (2739478323055305760185131 / 10000000000000000000000000 : ℚ),
  (449161906782585815234089 / 10000000000000000000000000 : ℚ),
  (55683011176992007899076 / 10000000000000000000000000 : ℚ),
  (5545170541379009542425 / 10000000000000000000000000 : ℚ),
  (461265677926691402439 / 10000000000000000000000000 : ℚ),
  (32937000393438924884 / 10000000000000000000000000 : ℚ),
  (2059942821360444860 / 10000000000000000000000000 : ℚ),
  (114597583692434447 / 10000000000000000000000000 : ℚ),
  (5740609444286943 / 10000000000000000000000000 : ℚ),
  (261524458164860 / 10000000000000000000000000 : ℚ),
  (10924603698090 / 10000000000000000000000000 : ℚ),
  (421281369842 / 10000000000000000000000000 : ℚ),
  (15090602746 / 10000000000000000000000000 : ℚ),
  (496766281 / 10000000000000000000000000 : ℚ),
  (15588593 / 10000000000000000000000000 : ℚ)]
    (∀ r : Fin 17, 0 ≤ bQ r) ∧
    (∀ r : Fin 17, taylorCosCoeff125 16 tq r ≤ bQ r) ∧
    (2 * tq ^ 17 / ((17).factorial : ℚ) +
        ∑ r : Fin 17, (if r = 0 then (0 : ℚ) else bQ r - taylorCosCoeff125 16 tq r)
      ≤ bQ 0 - taylorCosCoeff125 16 tq 0) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem matrix_cert_z4m8 :
    let bQ : Fin 17 → ℚ := ![
  (12684254523343179344041586 / 10000000000000000000000000 : ℚ),
  (11361632398136663072054035 / 10000000000000000000000000 : ℚ),
  (2739478323055305760185131 / 10000000000000000000000000 : ℚ),
  (449161906782585815234089 / 10000000000000000000000000 : ℚ),
  (55683011176992007899076 / 10000000000000000000000000 : ℚ),
  (5545170541379009542425 / 10000000000000000000000000 : ℚ),
  (461265677926691402439 / 10000000000000000000000000 : ℚ),
  (32937000393438924884 / 10000000000000000000000000 : ℚ),
  (2059942821360444860 / 10000000000000000000000000 : ℚ),
  (114597583692434447 / 10000000000000000000000000 : ℚ),
  (5740609444286943 / 10000000000000000000000000 : ℚ),
  (261524458164860 / 10000000000000000000000000 : ℚ),
  (10924603698090 / 10000000000000000000000000 : ℚ),
  (421281369842 / 10000000000000000000000000 : ℚ),
  (15090602746 / 10000000000000000000000000 : ℚ),
  (496766281 / 10000000000000000000000000 : ℚ),
  (15588593 / 10000000000000000000000000 : ℚ)]
    let vQ : Fin 17 → ℚ := ![
  (1 : ℚ),
  (1653110774889593 / 5000000000000000 : ℚ),
  (4979409741802519 / 500000000000000000 : ℚ),
  (144726312115867 / 1250000000000000000 : ℚ),
  (3485699783090961 / 5000000000000000000000 : ℚ),
  (2542527131979483 / 1000000000000000000000000 : ℚ),
  (6188718476144399 / 1000000000000000000000000000 : ℚ),
  (1073717359108703 / 100000000000000000000000000000 : ℚ),
  (1381703995359943 / 100000000000000000000000000000000 : ℚ),
  (7698273056078667 / 1000000000000000000000000000000000000 : ℚ),
  (2097357911020713 / 5000000000000000000000000000000000000000 : ℚ),
  (3499525179932427 / 1000000000000000000000000000000000000000000000 : ℚ),
  (751978948332143 / 100000000000000000000000000000000000000000000000000 : ℚ),
  (1121819109881693 / 5000000000000000000000000000000000000000000000000000000000 : ℚ),
  (1 / 100000000000000000000000000000000000000000000000000 : ℚ),
  (1 / 100000000000000000000000000000000000000000000000000000000000000000000 : ℚ),
  (0 : ℚ)]
    let bz : ℤ → ℚ := fun m => if h : 0 ≤ m ∧ m < 17 then bQ ⟨m.toNat, by omega⟩ else 0
    let U : Fin 17 → Fin 17 → ℚ := fun l n =>
      if l = 0 then (1 / 2 : ℚ) * (bz (-(n : ℤ)) + bz (n : ℤ))
      else (1 / 2 : ℚ) * (bz (2 * (l : ℤ) - (n : ℤ)) +
        bz ((n : ℤ) + 2 * (l : ℤ)) + bz ((n : ℤ) - 2 * (l : ℤ)))
    (vQ 0 = 1) ∧
    (∀ l : Fin 17, 0 ≤ vQ l) ∧
    (∑ l : Fin 17, vQ l ≤ 2) ∧
    (∀ l : Fin 17, (∑ n : Fin 17, U l n * vQ n) ≤
      (145761252237973 / 10 ^ 14 : ℚ) * vQ l) := by
  decide +kernel

private theorem G_add_length_z4m8 (L h : ℕ) (x : ℝ) :
    G (L + h) x = G h x + G L ((2 : ℝ) ^ h * x) := by
  rw [Nat.add_comm L h]
  simp only [G_eq_sum_phase, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [pow_add]
  ring


private theorem cos_product_half_average_z4m8 (n j : ℕ) (x : ℝ) :
    (Real.cos (n * x) * Real.cos (j * x) +
      Real.cos (n * (x + Real.pi)) * Real.cos (j * (x + Real.pi))) / 2 =
      (1 + (-1 : ℝ) ^ (n + j)) / 4 *
        (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) := by
  have hn : Real.cos (n * (x + Real.pi)) = (-1 : ℝ) ^ n * Real.cos (n * x) := by
    rw [mul_add, Real.cos_add_nat_mul_pi]
  have hj : Real.cos (j * (x + Real.pi)) = (-1 : ℝ) ^ j * Real.cos (j * x) := by
    rw [mul_add, Real.cos_add_nat_mul_pi]
  have hp : Real.cos (n * x) * Real.cos (j * x) =
      (Real.cos ((n + j : ℕ) * x) + Real.cos (((n : ℝ) - j) * x)) / 2 := by
    rw [show ((n + j : ℕ) : ℝ) * x = n * x + j * x by push_cast; ring,
      show ((n : ℝ) - j) * x = n * x - j * x by ring]
    rw [Real.cos_add, Real.cos_sub]
    ring
  calc
    _ = (1 + (-1 : ℝ) ^ (n + j)) * (Real.cos (n * x) * Real.cos (j * x)) / 2 := by
      rw [hn, hj, pow_add]
      ring
    _ = _ := by rw [hp]; ring

open Finset

private theorem neg_one_pow_two_mul_z4m8 (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

private theorem neg_one_pow_two_mul_add_one_z4m8 (m : ℕ) :
    (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul_z4m8, one_mul]

private theorem sum_indicator_eq_int_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0)
    (m : ℤ) (P : Fin 17 → Prop) [DecidablePred P]
    (hiff : ∀ r : Fin 17, P r ↔ (r : ℤ) = m) :
    (∑ r : Fin 17, b (r : ℤ) * (if P r then (1 : ℝ) else 0)) = b m := by
  by_cases hm : 0 ≤ m ∧ m < 17
  · let r0 : Fin 17 := ⟨m.toNat, by omega⟩
    have hr0 : (r0 : ℤ) = m := by
      dsimp only [r0]
      exact Int.toNat_of_nonneg hm.1
    rw [Finset.sum_eq_single r0]
    · have hp : P r0 := (hiff r0).2 hr0
      simp [hp, hr0]
    · intro r hr hne
      have hnp : ¬ P r := by
        intro hp
        apply hne
        have hrz : (r : ℤ) = (r0 : ℤ) := by rw [(hiff r).1 hp, hr0]
        have hrn : (r : ℕ) = (r0 : ℕ) := by omega
        exact Fin.ext hrn
      simp [hnp]
    · intro hnot
      exact (hnot (Finset.mem_univ r0)).elim
  · have hmzero : b m = 0 := hb m (by omega)
    rw [hmzero]
    apply Finset.sum_eq_zero
    intro r hr
    have hnp : ¬ P r := by
      intro hp
      have hrz : (r : ℤ) = m := (hiff r).1 hp
      have hr0 : 0 ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le (r : ℕ)
      have hr16 : (r : ℤ) < 17 := by exact_mod_cast r.2
      omega
    simp [hnp]

private theorem sum_linear_indicator_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0) (n l : Fin 17) :
    (∑ r : Fin 17,
      b (r : ℤ) * (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0)) =
      b (2 * (l : ℤ) - (n : ℤ)) := by
  apply sum_indicator_eq_int_z4m8 b hb (2 * (l : ℤ) - (n : ℤ))
  intro r
  constructor
  · intro h
    have hz : (r : ℤ) + (n : ℤ) = 2 * (l : ℤ) := by exact_mod_cast h
    omega
  · intro h
    apply Nat.cast_injective (R := ℤ)
    push_cast
    omega

private theorem sum_plus_indicator_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0) (n l : Fin 17) :
    (∑ r : Fin 17,
      b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)) =
      b ((n : ℤ) + 2 * (l : ℤ)) := by
  apply sum_indicator_eq_int_z4m8 b hb ((n : ℤ) + 2 * (l : ℤ))
  intro r
  constructor
  · intro h
    have hz : (r : ℤ) = (n : ℤ) + 2 * (l : ℤ) := by exact_mod_cast h
    omega
  · intro h
    apply Nat.cast_injective (R := ℤ)
    push_cast
    omega

private theorem sum_minus_indicator_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0) (n l : Fin 17) :
    (∑ r : Fin 17,
      b (r : ℤ) * (if (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)) =
      b ((n : ℤ) - 2 * (l : ℤ)) := by
  apply sum_indicator_eq_int_z4m8 b hb ((n : ℤ) - 2 * (l : ℤ))
  intro r
  constructor
  · intro h
    have hz : (n : ℤ) = (r : ℤ) + 2 * (l : ℤ) := by exact_mod_cast h
    omega
  · intro h
    apply Nat.cast_injective (R := ℤ)
    push_cast
    omega

private theorem sum_dist_zero_indicator_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0) (n : Fin 17) :
    (∑ r : Fin 17,
      b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (0 : ℕ) ∨
        (n : ℕ) = (r : ℕ) + 2 * (0 : ℕ) then (1 : ℝ) else 0)) =
      b (n : ℤ) := by
  apply sum_indicator_eq_int_z4m8 b hb (n : ℤ)
  intro r
  constructor
  · intro h
    have hz : (r : ℕ) = (n : ℕ) := by omega
    exact_mod_cast hz
  · intro h
    have hz : (r : ℕ) = (n : ℕ) := by omega
    omega

private theorem coefficient_sum_z4m8 (b : ℤ → ℝ)
    (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0) (n l : Fin 17) :
    (∑ r : Fin 17,
      b (r : ℤ) * ((1 / 2 : ℝ) *
        ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
         (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
            (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)))) =
      if l = 0 then (1 / 2 : ℝ) * (b (-(n : ℤ)) + b (n : ℤ))
      else (1 / 2 : ℝ) * (b (2 * (l : ℤ) - (n : ℤ)) +
        b ((n : ℤ) + 2 * (l : ℤ)) + b ((n : ℤ) - 2 * (l : ℤ))) := by
  have hfirst := sum_linear_indicator_z4m8 b hb n l
  have hsplit :
      (∑ r : Fin 17,
        b (r : ℤ) * ((1 / 2 : ℝ) *
          ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
           (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)))) =
      (1 / 2 : ℝ) * ((∑ r : Fin 17,
          b (r : ℤ) * (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0)) +
        (∑ r : Fin 17,
          b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hsplit, hfirst]
  by_cases hl : l = 0
  · subst l
    rw [if_pos (rfl : (0 : Fin 17) = 0)]
    have hdist0 := sum_dist_zero_indicator_z4m8 b hb n
    simp only [Fin.val_zero, Nat.mul_zero, add_zero, if_true] at hdist0 ⊢
    rw [hdist0]
    have h2 : (2 * ((0 : ℕ) : ℤ) - (n : ℤ)) = -(n : ℤ) := by
      norm_num
    rw [h2]
  · have hlpos : 0 < (l : ℕ) := by
      have hne : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
      omega
    have hdisj : ∀ r : Fin 17,
        ¬ ((r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∧
            (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)) := by
      intro r hpair
      omega
    have hor : ∀ r : Fin 17,
        b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
            (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) =
        b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) +
        b (r : ℤ) * (if (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) := by
      intro r
      by_cases hp : (r : ℕ) = (n : ℕ) + 2 * (l : ℕ)
      · have hq : ¬ (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) := by
          intro hq; exact hdisj r ⟨hp, hq⟩
        rw [if_pos (Or.inl hp), if_pos hp, if_neg hq] <;> ring
      · by_cases hq : (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)
        · rw [if_pos (Or.inr hq), if_neg hp, if_pos hq] <;> ring
        · have hnot : ¬ ((r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)) := by omega
          rw [if_neg hnot, if_neg hp, if_neg hq] <;> ring
    rw [show (∑ r : Fin 17,
        b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
            (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)) =
        (∑ r : Fin 17,
          (b (r : ℤ) * (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) +
           b (r : ℤ) * (if (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0))) from
        Finset.sum_congr rfl (fun r hr => hor r)]
    rw [Finset.sum_add_distrib, sum_plus_indicator_z4m8 b hb n l,
      sum_minus_indicator_z4m8 b hb n l]
    simp only [if_neg hl]
    ring
private theorem sum_cos_indicator_eq_fin_z4m8 (m : ℕ) (hm : m < 17) (x : ℝ) :
    (∑ l : Fin 17, (if (l : ℕ) = m then (1 : ℝ) else 0) *
      Real.cos (2 * Real.pi * (l : ℝ) * x)) =
      Real.cos (2 * Real.pi * (m : ℝ) * x) := by
  let l0 : Fin 17 := ⟨m, hm⟩
  rw [Finset.sum_eq_single l0]
  · simp [l0]
  · intro l hl hne
    have hne' : (l : ℕ) ≠ m := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h
    exact (h (Finset.mem_univ l0)).elim

private theorem mode_identity_z4m8 (r n : Fin 17) (x : ℝ) :
    (1 + (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ))) / 4 *
      (Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) +
       Real.cos (((r : ℝ) - (n : ℝ)) * (Real.pi * x))) =
    ∑ l : Fin 17,
      ((1 / 2 : ℝ) *
        ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
         (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
            (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0))) *
        Real.cos (2 * Real.pi * (l : ℝ) * x) := by
  have hsplit :
      (∑ l : Fin 17,
        ((1 / 2 : ℝ) *
          ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
           (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0))) *
          Real.cos (2 * Real.pi * (l : ℝ) * x)) =
      (1 / 2 : ℝ) * (∑ l : Fin 17,
        (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) *
          Real.cos (2 * Real.pi * (l : ℝ) * x)) +
      (1 / 2 : ℝ) * (∑ l : Fin 17,
        (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
           (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
          Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [hsplit]
  have hmod := Nat.mod_two_eq_zero_or_one ((r : ℕ) + (n : ℕ))
  rcases hmod with h0 | h1
  · -- even branch, modulus zero
    have hseven : ((r : ℕ) + (n : ℕ)) = 2 * (((r : ℕ) + (n : ℕ)) / 2) := by
      have h := Nat.div_add_mod ((r : ℕ) + (n : ℕ)) 2
      omega
    let m : ℕ := ((r : ℕ) + (n : ℕ)) / 2
    have hsm : ((r : ℕ) + (n : ℕ)) = 2 * m := by dsimp [m]; omega
    have hm17 : m < 17 := by
      have hr := r.2
      have hn := n.2
      omega
    have hsum1 :
        (∑ l : Fin 17,
          (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) *
            Real.cos (2 * Real.pi * (l : ℝ) * x)) =
        Real.cos (2 * Real.pi * (m : ℝ) * x) := by
      have hcongr :
          (∑ l : Fin 17,
            (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) *
              Real.cos (2 * Real.pi * (l : ℝ) * x)) =
          (∑ l : Fin 17,
            (if (l : ℕ) = m then (1 : ℝ) else 0) *
              Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hiff : ((r : ℕ) + (n : ℕ) = 2 * (l : ℕ)) ↔ ((l : ℕ) = m) := by
          omega
        by_cases hc : (r : ℕ) + (n : ℕ) = 2 * (l : ℕ)
        · have hcl := hiff.mp hc
          have hclR : (l : ℝ) = (m : ℝ) := by exact_mod_cast hcl
          rw [if_pos hc, if_pos hcl, hclR]
        · have hcl : ¬ ((l : ℕ) = m) := fun h => hc (hiff.mpr h)
          rw [if_neg hc, if_neg hcl] <;> ring
      rw [hcongr]
      exact sum_cos_indicator_eq_fin_z4m8 m hm17 x
    by_cases hrn : (n : ℕ) ≤ (r : ℕ)
    · -- r >= n
      let h : ℕ := m - (n : ℕ)
      have hd : (r : ℕ) = (n : ℕ) + 2 * h := by dsimp [h]; omega
      have hh17 : h < 17 := by omega
      have hsum2' :
          (∑ l : Fin 17,
            (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
               (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
              Real.cos (2 * Real.pi * (l : ℝ) * x)) =
          Real.cos (2 * Real.pi * (h : ℝ) * x) := by
        have hcongr :
            (∑ l : Fin 17,
              (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
                 (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
                Real.cos (2 * Real.pi * (l : ℝ) * x)) =
            (∑ l : Fin 17,
              (if (l : ℕ) = h then (1 : ℝ) else 0) *
                Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hiff : ((r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)) ↔ ((l : ℕ) = h) := by
            constructor
            · rintro (h1 | h2)
              · omega
              · omega
            · intro hlv
              left
              omega
          by_cases hc : (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)
          · have hcl := hiff.mp hc
            have hclR : (l : ℝ) = (h : ℝ) := by exact_mod_cast hcl
            rw [if_pos hc, if_pos hcl, hclR]
          · have hcl : ¬ ((l : ℕ) = h) := fun hh => hc (hiff.mpr hh)
            rw [if_neg hc, if_neg hcl] <;> ring
        rw [hcongr]
        exact sum_cos_indicator_eq_fin_z4m8 h hh17 x
      have harg : ((r : ℝ) - (n : ℝ)) * (Real.pi * x) =
          2 * Real.pi * (h : ℝ) * x := by
        have hdR : (r : ℝ) = (n : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hd
        rw [hdR]
        ring
      have hcos1 : Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) =
          Real.cos (2 * Real.pi * (m : ℝ) * x) := by
        have hsR : ((r : ℕ) + (n : ℕ) : ℕ) = 2 * m := hsm
        have hsR' : ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ)) = 2 * (m : ℝ) := by
          exact_mod_cast hsR
        rw [hsR']
        congr 1
        ring
      have hs_even : (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ)) = 1 := by
        have : (r : ℕ) + (n : ℕ) = 2 * m := hsm
        rw [this, neg_one_pow_two_mul_z4m8]
      rw [hcos1, harg, hs_even, hsum1, hsum2']
      ring
    · -- n > r
      have hlt : (r : ℕ) < (n : ℕ) := by omega
      let h : ℕ := m - (r : ℕ)
      have hd : (n : ℕ) = (r : ℕ) + 2 * h := by dsimp [h]; omega
      have hh17 : h < 17 := by omega
      have hsum2' :
          (∑ l : Fin 17,
            (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
               (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
              Real.cos (2 * Real.pi * (l : ℝ) * x)) =
          Real.cos (2 * Real.pi * (h : ℝ) * x) := by
        have hcongr :
            (∑ l : Fin 17,
              (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
                 (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
                Real.cos (2 * Real.pi * (l : ℝ) * x)) =
            (∑ l : Fin 17,
              (if (l : ℕ) = h then (1 : ℝ) else 0) *
                Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hiff : ((r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)) ↔ ((l : ℕ) = h) := by
            constructor
            · rintro (h1 | h2)
              · omega
              · omega
            · intro hlv
              right
              omega
          by_cases hc : (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
              (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)
          · have hcl := hiff.mp hc
            have hclR : (l : ℝ) = (h : ℝ) := by exact_mod_cast hcl
            rw [if_pos hc, if_pos hcl, hclR]
          · have hcl : ¬ ((l : ℕ) = h) := fun hh => hc (hiff.mpr hh)
            rw [if_neg hc, if_neg hcl] <;> ring
        rw [hcongr]
        exact sum_cos_indicator_eq_fin_z4m8 h hh17 x
      have harg' : Real.cos (((r : ℝ) - (n : ℝ)) * (Real.pi * x)) =
          Real.cos (2 * Real.pi * (h : ℝ) * x) := by
        have hdR : (n : ℝ) = (r : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hd
        have hneg : ((r : ℝ) - (n : ℝ)) * (Real.pi * x) =
            -(2 * Real.pi * (h : ℝ) * x) := by
          rw [hdR]
          ring
        rw [hneg, Real.cos_neg]
      have hcos1 : Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) =
          Real.cos (2 * Real.pi * (m : ℝ) * x) := by
        have hsR : ((r : ℕ) + (n : ℕ) : ℕ) = 2 * m := hsm
        have hsR' : ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ)) = 2 * (m : ℝ) := by
          exact_mod_cast hsR
        rw [hsR']
        congr 1
        ring
      have hs_even : (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ)) = 1 := by
        have : (r : ℕ) + (n : ℕ) = 2 * m := hsm
        rw [this, neg_one_pow_two_mul_z4m8]
      rw [hcos1, harg', hs_even, hsum1, hsum2']
      ring
  · -- odd branch, modulus one
    have hsodd : ((r : ℕ) + (n : ℕ)) = 2 * (((r : ℕ) + (n : ℕ)) / 2) + 1 := by
      have h := Nat.div_add_mod ((r : ℕ) + (n : ℕ)) 2
      omega
    have hneg : (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ)) = -1 := by
      rw [hsodd, neg_one_pow_two_mul_add_one_z4m8]
    have hsum1 :
        (∑ l : Fin 17,
          (if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) *
            Real.cos (2 * Real.pi * (l : ℝ) * x)) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hnot : ¬ ((r : ℕ) + (n : ℕ) = 2 * (l : ℕ)) := by omega
      simp [hnot]
    have hsum2 :
        (∑ l : Fin 17,
          (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
             (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0) *
            Real.cos (2 * Real.pi * (l : ℝ) * x)) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hnot : ¬ ((r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
          (n : ℕ) = (r : ℕ) + 2 * (l : ℕ)) := by omega
      simp [hnot]
    rw [hsum1, hsum2, hneg]
    ring
private theorem transfer_matrix_z4m8
    (b : ℤ → ℝ) (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0)
    (U : Fin 17 → Fin 17 → ℝ)
    (hU : ∀ l n : Fin 17,
      U l n = if l = 0 then (1 / 2 : ℝ) * (b (-(n : ℤ)) + b (n : ℤ))
        else (1 / 2 : ℝ) * (b (2 * (l : ℤ) - (n : ℤ)) +
          b ((n : ℤ) + 2 * (l : ℤ)) + b ((n : ℤ) - 2 * (l : ℤ))))
    (a : Fin 17 → ℝ) (x : ℝ) :
    (1 / 2 : ℝ) *
      ((∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * (x / 2))) *
          (∑ n : Fin 17, a n * Real.cos (2 * Real.pi * (n : ℝ) * (x / 2))) +
        (∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * ((x + 1) / 2))) *
          (∑ n : Fin 17, a n * Real.cos (2 * Real.pi * (n : ℝ) * ((x + 1) / 2))))
    = ∑ l : Fin 17, (∑ n : Fin 17, U l n * a n) *
        Real.cos (2 * Real.pi * (l : ℝ) * x) := by
  have hcos0 : ∀ m : Fin 17,
      Real.cos (2 * Real.pi * (m : ℝ) * (x / 2)) =
        Real.cos ((m : ℝ) * (Real.pi * x)) := by
    intro m
    congr 1
    ring
  have hcos1 : ∀ m : Fin 17,
      Real.cos (2 * Real.pi * (m : ℝ) * ((x + 1) / 2)) =
        Real.cos ((m : ℝ) * (Real.pi * x + Real.pi)) := by
    intro m
    congr 1
    ring
  simp_rw [hcos0, hcos1]
  have hexpand :
      (1 / 2 : ℝ) *
        ((∑ r : Fin 17, b (r : ℤ) * Real.cos ((r : ℝ) * (Real.pi * x))) *
            (∑ n : Fin 17, a n * Real.cos ((n : ℝ) * (Real.pi * x))) +
          (∑ r : Fin 17, b (r : ℤ) * Real.cos ((r : ℝ) * (Real.pi * x + Real.pi))) *
            (∑ n : Fin 17, a n * Real.cos ((n : ℝ) * (Real.pi * x + Real.pi)))) =
      ∑ r : Fin 17, ∑ n : Fin 17, b (r : ℤ) * a n *
        ((Real.cos ((r : ℝ) * (Real.pi * x)) * Real.cos ((n : ℝ) * (Real.pi * x)) +
          Real.cos ((r : ℝ) * (Real.pi * x + Real.pi)) *
            Real.cos ((n : ℝ) * (Real.pi * x + Real.pi))) / 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, mul_add]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hexpand]
  have hterm : ∀ r n : Fin 17,
      (Real.cos ((r : ℝ) * (Real.pi * x)) * Real.cos ((n : ℝ) * (Real.pi * x)) +
        Real.cos ((r : ℝ) * (Real.pi * x + Real.pi)) *
          Real.cos ((n : ℝ) * (Real.pi * x + Real.pi))) / 2 =
      ((1 + (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ))) / 4) *
        (Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) +
         Real.cos (((r : ℝ) - (n : ℝ)) * (Real.pi * x))) := by
    intro r n
    have h := cos_product_half_average_z4m8 (r : ℕ) (n : ℕ) (Real.pi * x)
    simpa only [Nat.cast_add] using h
  calc
    (∑ r : Fin 17, ∑ n : Fin 17, b (r : ℤ) * a n *
        ((Real.cos ((r : ℝ) * (Real.pi * x)) * Real.cos ((n : ℝ) * (Real.pi * x)) +
          Real.cos ((r : ℝ) * (Real.pi * x + Real.pi)) *
            Real.cos ((n : ℝ) * (Real.pi * x + Real.pi))) / 2))
        = ∑ r : Fin 17, ∑ n : Fin 17, b (r : ℤ) * a n *
            (((1 + (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ))) / 4) *
              (Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) +
               Real.cos (((r : ℝ) - (n : ℝ)) * (Real.pi * x)))) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro n hn
          rw [hterm r n]
    _ = ∑ n : Fin 17, a n *
          (∑ r : Fin 17, b (r : ℤ) *
            (((1 + (-1 : ℝ) ^ ((r : ℕ) + (n : ℕ))) / 4) *
              (Real.cos ((((r : ℕ) + (n : ℕ) : ℕ) : ℝ) * (Real.pi * x)) +
               Real.cos (((r : ℝ) - (n : ℝ)) * (Real.pi * x))))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n hn
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ = ∑ n : Fin 17, a n *
          (∑ r : Fin 17, b (r : ℤ) *
            (∑ l : Fin 17,
              ((1 / 2 : ℝ) *
                ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
                 (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
                    (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0))) *
                Real.cos (2 * Real.pi * (l : ℝ) * x))) := by
          apply Finset.sum_congr rfl
          intro n hn
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          rw [mode_identity_z4m8 r n x]
    _ = ∑ n : Fin 17, a n *
          (∑ l : Fin 17,
            (∑ r : Fin 17, b (r : ℤ) *
              ((1 / 2 : ℝ) *
                ((if (r : ℕ) + (n : ℕ) = 2 * (l : ℕ) then (1 : ℝ) else 0) +
                 (if (r : ℕ) = (n : ℕ) + 2 * (l : ℕ) ∨
                    (n : ℕ) = (r : ℕ) + 2 * (l : ℕ) then (1 : ℝ) else 0)))) *
              Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro n hn
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ = ∑ n : Fin 17, a n *
          (∑ l : Fin 17, U l n * Real.cos (2 * Real.pi * (l : ℝ) * x)) := by
          apply Finset.sum_congr rfl
          intro n hn
          congr 1
          apply Finset.sum_congr rfl
          intro l hl
          rw [coefficient_sum_z4m8 b hb n l, ← hU l n]
    _ = ∑ l : Fin 17, (∑ n : Fin 17, U l n * a n) *
          Real.cos (2 * Real.pi * (l : ℝ) * x) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n hn
          ring
private theorem taylor_cos_identity_t0_z4m8 (x : ℝ) :
    (∑ n ∈ Finset.range 17,
      ((((10041643 / 10 ^ 7 : ℚ) : ℝ) * Real.cos x) ^ n) / (n.factorial : ℝ)) =
      ∑ j : Fin 17,
        (taylorCosCoeff125 16 (10041643 / 10 ^ 7 : ℚ) j : ℝ) *
          Real.cos ((j : ℝ) * x) := by
  have hp (y : ℝ) :
      (∑ n ∈ Finset.range 17,
        ((10041643 / 10 ^ 7 : ℚ) : ℝ) ^ n * y ^ n / (n.factorial : ℝ)) =
        ∑ j : Fin 17,
          (taylorCosCoeff125 16 (10041643 / 10 ^ 7 : ℚ) j : ℝ) *
            (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval y := by
    have hT2 := Polynomial.Chebyshev.T_add_two ℝ (0 : ℤ)
    norm_num only [Int.reduceAdd] at hT2
    have hT3 := Polynomial.Chebyshev.T_add_two ℝ (1 : ℤ)
    norm_num only [Int.reduceAdd] at hT3
    have hT4 := Polynomial.Chebyshev.T_add_two ℝ (2 : ℤ)
    norm_num only [Int.reduceAdd] at hT4
    have hT5 := Polynomial.Chebyshev.T_add_two ℝ (3 : ℤ)
    norm_num only [Int.reduceAdd] at hT5
    have hT6 := Polynomial.Chebyshev.T_add_two ℝ (4 : ℤ)
    norm_num only [Int.reduceAdd] at hT6
    have hT7 := Polynomial.Chebyshev.T_add_two ℝ (5 : ℤ)
    norm_num only [Int.reduceAdd] at hT7
    have hT8 := Polynomial.Chebyshev.T_add_two ℝ (6 : ℤ)
    norm_num only [Int.reduceAdd] at hT8
    have hT9 := Polynomial.Chebyshev.T_add_two ℝ (7 : ℤ)
    norm_num only [Int.reduceAdd] at hT9
    have hT10 := Polynomial.Chebyshev.T_add_two ℝ (8 : ℤ)
    norm_num only [Int.reduceAdd] at hT10
    have hT11 := Polynomial.Chebyshev.T_add_two ℝ (9 : ℤ)
    norm_num only [Int.reduceAdd] at hT11
    have hT12 := Polynomial.Chebyshev.T_add_two ℝ (10 : ℤ)
    norm_num only [Int.reduceAdd] at hT12
    have hT13 := Polynomial.Chebyshev.T_add_two ℝ (11 : ℤ)
    norm_num only [Int.reduceAdd] at hT13
    have hT14 := Polynomial.Chebyshev.T_add_two ℝ (12 : ℤ)
    norm_num only [Int.reduceAdd] at hT14
    have hT15 := Polynomial.Chebyshev.T_add_two ℝ (13 : ℤ)
    norm_num only [Int.reduceAdd] at hT15
    have hT16 := Polynomial.Chebyshev.T_add_two ℝ (14 : ℤ)
    norm_num only [Int.reduceAdd] at hT16
    norm_num [Fin.sum_univ_succ, Finset.sum_range_succ, taylorCosCoeff125,
      Nat.choose]
    simp only [hT16, hT15, hT14, hT13, hT12, hT11, hT10, hT9, hT8, hT7, hT6, hT5,
      hT4, hT3, hT2, Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  simpa only [mul_pow, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast] using
    hp (Real.cos x)

private theorem real_exp_taylor_bound_z4m8 (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (u : ℝ) (hu : |u| ≤ t) :
    Real.exp u ≤ (∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ)) +
      2 * t ^ 17 / ((17).factorial : ℝ) := by
  have hxc : ‖(u : ℂ)‖ / (Nat.succ 17 : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hu2 : |u| ≤ 2 := le_trans hu ht2
    have : (Nat.succ 17 : ℝ) = 18 := by norm_num
    rw [this]
    linarith
  have hb := Complex.exp_bound' (x := (u : ℂ)) (n := 17) hxc
  have hnormeq :
      ‖((Real.exp u - ∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ) : ℝ) : ℂ)‖ =
        |Real.exp u - ∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hb2 : |Real.exp u - ∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ)| ≤
      ‖(u : ℂ)‖ ^ 17 / ((17).factorial : ℝ) * 2 := by
    rw [← hnormeq]
    have hbc : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range 17, (u : ℂ) ^ m / ↑m.factorial =
        (((Real.exp u - ∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_div, Complex.ofReal_natCast]
    rw [← hbc]
    exact hb
  have hpow : ‖(u : ℂ)‖ ^ 17 ≤ t ^ 17 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 17
  have hfac : (0 : ℝ) < ((17).factorial : ℝ) := by norm_num
  have hb3 : |Real.exp u - ∑ m ∈ Finset.range 17, u ^ m / (m.factorial : ℝ)| ≤
      2 * t ^ 17 / ((17).factorial : ℝ) := by
    have hnum : 2 * ‖(u : ℂ)‖ ^ 17 ≤ 2 * t ^ 17 := by nlinarith [hpow]
    have hfacdiv : 2 * ‖(u : ℂ)‖ ^ 17 / ((17).factorial : ℝ) ≤
        2 * t ^ 17 / ((17).factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum hfac.le
    have hmid : ‖(u : ℂ)‖ ^ 17 / ((17).factorial : ℝ) * 2 =
        2 * ‖(u : ℂ)‖ ^ 17 / ((17).factorial : ℝ) := by ring
    exact hb2.trans (hmid.trans_le hfacdiv)
  have hup := (abs_le.mp hb3).2
  linarith

private theorem exp_cos_majorant_generic_z4m8
    (tq : ℚ) (ht0 : 0 ≤ (tq : ℝ)) (ht2 : (tq : ℝ) ≤ 2)
    (bins : Fin 17 → ℝ)
    (hcoeff : ∀ j : Fin 17, (taylorCosCoeff125 16 tq j : ℝ) ≤ bins j)
    (hbudget : 2 * (tq : ℝ) ^ 17 / ((17).factorial : ℝ) +
        (∑ j : Fin 17, if j = 0 then (0 : ℝ) else
          bins j - (taylorCosCoeff125 16 tq j : ℝ)) ≤
        bins 0 - (taylorCosCoeff125 16 tq 0 : ℝ))
    (hid : ∀ x : ℝ,
      (∑ n ∈ Finset.range 17, (((tq : ℝ) * Real.cos x) ^ n) / (n.factorial : ℝ)) =
        ∑ j : Fin 17, (taylorCosCoeff125 16 tq j : ℝ) * Real.cos ((j : ℝ) * x))
    (θ : ℝ) :
    Real.exp ((tq : ℝ) * Real.cos θ) ≤
      ∑ j : Fin 17, bins j * Real.cos ((j : ℝ) * θ) := by
  let u : ℝ := (tq : ℝ) * Real.cos θ
  have hu_abs : |u| ≤ (tq : ℝ) := by
    dsimp only [u]
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 (Real.abs_cos_le_one θ)
  have hbound := real_exp_taylor_bound_z4m8 (tq : ℝ) ht0 ht2 u hu_abs
  have hpoly : (∑ n ∈ Finset.range 17, u ^ n / (n.factorial : ℝ)) =
      ∑ j : Fin 17, (taylorCosCoeff125 16 tq j : ℝ) * Real.cos ((j : ℝ) * θ) := by
    have := hid θ
    simpa only [u, mul_pow] using this
  let d : Fin 17 → ℝ := fun j => bins j - (taylorCosCoeff125 16 tq j : ℝ)
  have hd : ∀ j : Fin 17, 0 ≤ d j := by
    intro j
    dsimp only [d]
    exact sub_nonneg.mpr (hcoeff j)
  have hbudget' : 2 * (tq : ℝ) ^ 17 / ((17).factorial : ℝ) +
      (∑ j : Fin 17, if j = 0 then (0 : ℝ) else d j) ≤ d 0 := by
    simpa only [d, Fin.val_zero] using hbudget
  have hsum : d 0 ≤ (∑ j : Fin 17, d j * Real.cos ((j : ℝ) * θ)) +
      ∑ j : Fin 17, if j = 0 then (0 : ℝ) else d j := by
    calc
      d 0 = ∑ j : Fin 17, if j = 0 then d 0 else (0 : ℝ) := by simp
      _ ≤ ∑ j : Fin 17,
          (d j * Real.cos ((j : ℝ) * θ) + if j = 0 then (0 : ℝ) else d j) := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases h0 : j = 0
        · subst j
          simp
        · simp only [if_neg h0, add_zero]
          have hc := Real.neg_one_le_cos ((j : ℝ) * θ)
          have hm := mul_nonneg (hd j) (by linarith : 0 ≤ Real.cos ((j : ℝ) * θ) + 1)
          nlinarith
      _ = _ := by rw [Finset.sum_add_distrib]
  have hexp : Real.exp u ≤
      (∑ j : Fin 17, (taylorCosCoeff125 16 tq j : ℝ) * Real.cos ((j : ℝ) * θ)) +
        2 * (tq : ℝ) ^ 17 / ((17).factorial : ℝ) := by
    rw [← hpoly]
    exact hbound
  have hrhs : (∑ j : Fin 17, bins j * Real.cos ((j : ℝ) * θ)) =
      (∑ j : Fin 17, (taylorCosCoeff125 16 tq j : ℝ) * Real.cos ((j : ℝ) * θ)) +
        (∑ j : Fin 17, d j * Real.cos ((j : ℝ) * θ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [d]
    ring
  rw [hrhs]
  linarith [hexp, hsum, hbudget']

private theorem log_rho_bar_upper_z4m8 :
    Real.log (145761252237973 / 10 ^ 14 : ℝ) ≤
      (37679983858142 / 10 ^ 14 : ℝ) := by
  let xr : ℝ := 45761252237973 / 245761252237973
  have hxabs : |xr| < 1 := by
    dsimp only [xr]
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h := Real.sum_range_sub_log_div_le (x := xr) hxabs 10
  have hratio :
      (1 + xr) / (1 - xr) = (145761252237973 / 10 ^ 14 : ℝ) := by
    dsimp only [xr]
    norm_num
  rw [hratio] at h
  dsimp only [xr] at h
  norm_num [Finset.sum_range_succ] at h
  have hh := (abs_le.mp h).2
  linarith

private theorem sum_range_two_mul_z4m8 (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range (2 * n), f i) =
      (∑ q ∈ Finset.range n, f (2 * q)) +
        (∑ q ∈ Finset.range n, f (2 * q + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (∑ i ∈ Finset.range (2 * (n + 1)), f i)
          = (∑ i ∈ Finset.range (2 * n), f i) + f (2 * n) + f (2 * n + 1) := by
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
              Finset.sum_range_succ,
              show 2 * n + 1 = (2 * n) + 1 by omega,
              Finset.sum_range_succ]
      _ = ((∑ q ∈ Finset.range n, f (2 * q)) +
            (∑ q ∈ Finset.range n, f (2 * q + 1))) + f (2 * n) + f (2 * n + 1) := by
            rw [ih]
      _ = (∑ q ∈ Finset.range (n + 1), f (2 * q)) +
            (∑ q ∈ Finset.range (n + 1), f (2 * q + 1)) := by
            simp only [Finset.sum_range_succ]
            ring

private theorem dyadicMoment_le_iterate_z4m8
    (t : ℝ) (ht : 0 ≤ t)
    (b : ℤ → ℝ) (hb : ∀ m : ℤ, (m < 0 ∨ 16 < m) → b m = 0)
    (U : Fin 17 → Fin 17 → ℝ)
    (hU : ∀ l n : Fin 17,
      U l n = if l = 0 then (1 / 2 : ℝ) * (b (-(n : ℤ)) + b (n : ℤ))
        else (1 / 2 : ℝ) * (b (2 * (l : ℤ) - (n : ℤ)) +
          b ((n : ℤ) + 2 * (l : ℤ)) + b ((n : ℤ) - 2 * (l : ℤ))))
    (hPhi : ∀ y : ℝ, Real.exp (t * Real.cos (2 * Real.pi * y)) ≤
      ∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * y))
    (a : ℕ → Fin 17 → ℝ)
    (ha0 : ∀ l : Fin 17, a 0 l = if l = 0 then (1 : ℝ) else 0)
    (hrec : ∀ (M : ℕ) (l : Fin 17), a (M + 1) l = ∑ n : Fin 17, U l n * a M n)
    (M : ℕ) :
    dyadicMoment281 t M ≤ ∑ l : Fin 17, a M l := by
  let P : ℕ → (ℝ → ℝ) → ℝ → ℝ := fun M f x =>
    (2 : ℝ) ^ (-(M : ℤ)) * ∑ q ∈ Finset.range (2 ^ M),
      Real.exp (t * (G M ((x + (q : ℝ)) / (2 : ℝ) ^ M)).re) *
        f ((x + (q : ℝ)) / (2 : ℝ) ^ M)
  let T1 : (ℝ → ℝ) → ℝ → ℝ := fun f x =>
    (1 / 2 : ℝ) * (Real.exp (t * Real.cos (Real.pi * x)) * f (x / 2) +
      Real.exp (t * Real.cos (Real.pi * (x + 1))) * f ((x + 1) / 2))
  let Tb : (ℝ → ℝ) → ℝ → ℝ := fun f x =>
    (1 / 2 : ℝ) *
      ((∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * (x / 2))) * f (x / 2) +
       (∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * ((x + 1) / 2))) *
          f ((x + 1) / 2))
  have hP0 : ∀ (f : ℝ → ℝ) (x : ℝ), P 0 f x = f x := by
    intro f x
    dsimp only [P]
    have hG0 : ∀ y : ℝ, G 0 y = 0 := by
      intro y
      rw [G_eq_sum_phase]
      simp
    simp [hG0]
  have hG1 : ∀ y : ℝ, (G 1 y).re = Real.cos (2 * Real.pi * y) := by
    intro y
    rw [G_eq_sum_phase]
    have hsum : (∑ j ∈ Finset.range 1, phase (2 ^ j * y)) = phase y := by simp
    rw [hsum]
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
  have hP1 : ∀ (f : ℝ → ℝ) (x : ℝ), P 1 f x = T1 f x := by
    intro f x
    dsimp only [P, T1]
    have hz : (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = 1 / 2 := by
      norm_num [zpow_neg, zpow_natCast, one_div]
    rw [hz]
    have hsum :
        (∑ q ∈ Finset.range (2 ^ 1),
          Real.exp (t * (G 1 ((x + (q : ℝ)) / (2 : ℝ) ^ 1)).re) *
            f ((x + (q : ℝ)) / (2 : ℝ) ^ 1)) =
        Real.exp (t * (G 1 ((x + ((0 : ℕ) : ℝ)) / (2 : ℝ) ^ 1)).re) *
            f ((x + ((0 : ℕ) : ℝ)) / (2 : ℝ) ^ 1) +
          Real.exp (t * (G 1 ((x + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ 1)).re) *
            f ((x + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ 1) := by
      rw [show 2 ^ 1 = 2 by norm_num]
      rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hsum]
    have hy0 : (x + ((0 : ℕ) : ℝ)) / (2 : ℝ) ^ 1 = x / 2 := by norm_num
    have hy1 : (x + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ 1 = (x + 1) / 2 := by norm_num
    rw [hy0, hy1]
    rw [hG1 (x / 2), hG1 ((x + 1) / 2)]
    have hc0 : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
    have hc1 : 2 * Real.pi * ((x + 1) / 2) = Real.pi * (x + 1) := by ring
    rw [hc0, hc1]
  have hGstep : ∀ (M : ℕ) (y : ℝ),
      (G (M + 1) y).re = (G M y).re + Real.cos (2 * Real.pi * ((2 : ℝ) ^ M * y)) := by
    intro M y
    have h := G_add_length_z4m8 1 M y
    rw [show 1 + M = M + 1 by omega] at h
    rw [h, Complex.add_re]
    congr 1
    rw [G_eq_sum_phase]
    have hsum : (∑ j ∈ Finset.range 1, phase (2 ^ j * ((2 : ℝ) ^ M * y))) =
        phase ((2 : ℝ) ^ M * y) := by simp
    rw [hsum]
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
  have hPcomp : ∀ (M : ℕ) (f : ℝ → ℝ) (x : ℝ),
      P (M + 1) f x = T1 (P M f) x := by
    intro M f x
    let F : ℕ → ℝ := fun q =>
      Real.exp (t * (G (M + 1) ((x + (q : ℝ)) / (2 : ℝ) ^ (M + 1))).re) *
        f ((x + (q : ℝ)) / (2 : ℝ) ^ (M + 1))
    change (2 : ℝ) ^ (-(((M + 1 : ℕ)) : ℤ)) *
        (∑ q ∈ Finset.range (2 ^ (M + 1)), F q) =
      (1 / 2 : ℝ) * (Real.exp (t * Real.cos (Real.pi * x)) * (P M f (x / 2)) +
        Real.exp (t * Real.cos (Real.pi * (x + 1))) * (P M f ((x + 1) / 2)))
    have htwo : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ]; ring
    rw [htwo, sum_range_two_mul_z4m8 (2 ^ M) F]
    have hzpow : (2 : ℝ) ^ (-(((M + 1 : ℕ)) : ℤ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℤ)) := by
      have hexp : -(((M + 1 : ℕ)) : ℤ) = (-(M : ℤ)) + (-1 : ℤ) := by
        push_cast
        ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [zpow_neg, one_div]
      ring
    have heven :
        (2 : ℝ) ^ (-(M : ℤ)) * (∑ k ∈ Finset.range (2 ^ M), F (2 * k)) =
          Real.exp (t * Real.cos (Real.pi * x)) * (P M f (x / 2)) := by
      have hFeven : ∀ k : ℕ,
          F (2 * k) = Real.exp (t * Real.cos (Real.pi * x)) *
            (Real.exp (t * (G M (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re) *
              f (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)) := by
        intro k
        have hy : (x + ((2 * k : ℕ) : ℝ)) / (2 : ℝ) ^ (M + 1) =
            ((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M := by
          rw [show (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M by rw [pow_succ]; ring]
          field_simp [pow_ne_zero M (by norm_num : (2 : ℝ) ≠ 0)]
          push_cast
          ring
        dsimp only [F]
        rw [hy]
        have hGrel : (G (M + 1) (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re =
            (G M (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re +
              Real.cos (Real.pi * x) := by
          rw [hGstep]
          congr 1
          have harg : 2 * Real.pi * ((2 : ℝ) ^ M *
              (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)) =
              Real.pi * x + (k : ℕ) * (2 * Real.pi) := by
            field_simp [pow_ne_zero M (by norm_num : (2 : ℝ) ≠ 0)]
          rw [harg, Real.cos_add_nat_mul_two_pi]
        rw [hGrel]
        rw [mul_add, Real.exp_add]
        ring
      calc
        (2 : ℝ) ^ (-(M : ℤ)) * (∑ k ∈ Finset.range (2 ^ M), F (2 * k))
            = (2 : ℝ) ^ (-(M : ℤ)) *
                (Real.exp (t * Real.cos (Real.pi * x)) *
                  (∑ k ∈ Finset.range (2 ^ M),
                    Real.exp (t * (G M (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re) *
                      f (((x / 2) + (k : ℝ)) / (2 : ℝ) ^ M))) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [hFeven k]
        _ = Real.exp (t * Real.cos (Real.pi * x)) *
              (P M f (x / 2)) := by
          dsimp only [P]
          ring
    have hodd :
        (2 : ℝ) ^ (-(M : ℤ)) * (∑ k ∈ Finset.range (2 ^ M), F (2 * k + 1)) =
          Real.exp (t * Real.cos (Real.pi * (x + 1))) * (P M f ((x + 1) / 2)) := by
      have hFodd : ∀ k : ℕ,
          F (2 * k + 1) = Real.exp (t * Real.cos (Real.pi * (x + 1))) *
            (Real.exp (t * (G M ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re) *
              f ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)) := by
        intro k
        have hy : (x + ((2 * k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (M + 1) =
            (((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M := by
          rw [show (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M by rw [pow_succ]; ring]
          field_simp [pow_ne_zero M (by norm_num : (2 : ℝ) ≠ 0)]
          push_cast
          ring
        dsimp only [F]
        rw [hy]
        have hGrel : (G (M + 1) ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re =
            (G M ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re +
              Real.cos (Real.pi * (x + 1)) := by
          rw [hGstep]
          congr 1
          have harg : 2 * Real.pi * ((2 : ℝ) ^ M *
              ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)) =
              Real.pi * (x + 1) + (k : ℕ) * (2 * Real.pi) := by
            field_simp [pow_ne_zero M (by norm_num : (2 : ℝ) ≠ 0)]
          rw [harg, Real.cos_add_nat_mul_two_pi]
        rw [hGrel]
        rw [mul_add, Real.exp_add]
        ring
      calc
        (2 : ℝ) ^ (-(M : ℤ)) * (∑ k ∈ Finset.range (2 ^ M), F (2 * k + 1))
            = (2 : ℝ) ^ (-(M : ℤ)) *
                (Real.exp (t * Real.cos (Real.pi * (x + 1))) *
                  (∑ k ∈ Finset.range (2 ^ M),
                    Real.exp (t * (G M ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M)).re) *
                      f ((((x + 1) / 2) + (k : ℝ)) / (2 : ℝ) ^ M))) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [hFodd k]
        _ = Real.exp (t * Real.cos (Real.pi * (x + 1))) *
              (P M f ((x + 1) / 2)) := by
          dsimp only [P]
          ring
    rw [hzpow]
    calc
      ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(M : ℤ))) *
          ((∑ k ∈ Finset.range (2 ^ M), F (2 * k)) +
           (∑ k ∈ Finset.range (2 ^ M), F (2 * k + 1)))
          = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(M : ℤ)) *
                (∑ k ∈ Finset.range (2 ^ M), F (2 * k))) +
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(M : ℤ)) *
                (∑ k ∈ Finset.range (2 ^ M), F (2 * k + 1))) := by ring
      _ = (1 / 2 : ℝ) *
            (Real.exp (t * Real.cos (Real.pi * x)) * (P M f (x / 2)) +
             Real.exp (t * Real.cos (Real.pi * (x + 1))) * (P M f ((x + 1) / 2))) := by
        rw [heven, hodd]
        ring
  have hPpos : ∀ (M : ℕ) (x : ℝ), 0 ≤ P M (fun _ => (1 : ℝ)) x := by
    intro M x
    dsimp only [P]
    apply mul_nonneg
    · exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(M : ℤ))).le
    · apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
  have hstep : ∀ (M : ℕ) (x : ℝ),
      P M (fun _ => (1 : ℝ)) x ≤
        ∑ l : Fin 17, a M l * Real.cos (2 * Real.pi * (l : ℝ) * x) := by
    intro M
    induction M with
    | zero =>
      intro x
      have hp0 := hP0 (fun _ => (1 : ℝ)) x
      rw [hp0]
      have hbase :
          (∑ l : Fin 17, a 0 l *
            Real.cos (2 * Real.pi * (l : ℝ) * x)) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 17)]
        · simp [ha0]
        · intro l hl hne
          have hne0 : l ≠ 0 := hne
          simp [ha0, hne0]
        · intro h
          exact (h (Finset.mem_univ 0)).elim
      exact le_of_eq hbase.symm
    | succ M ih =>
      intro x
      let aM : Fin 17 → ℝ := fun l => a M l
      let fM : ℝ → ℝ := fun y => ∑ l : Fin 17, aM l * Real.cos (2 * Real.pi * (l : ℝ) * y)
      have hT1Tb : T1 (P M (fun _ => (1 : ℝ))) x ≤ Tb (P M (fun _ => (1 : ℝ))) x := by
        dsimp only [T1, Tb]
        have hp0 : 0 ≤ P M (fun _ => (1 : ℝ)) (x / 2) := hPpos M (x / 2)
        have hp1 : 0 ≤ P M (fun _ => (1 : ℝ)) ((x + 1) / 2) := hPpos M ((x + 1) / 2)
        have hm0 : Real.exp (t * Real.cos (Real.pi * x)) ≤
            ∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * (x / 2)) := by
          have h := hPhi (x / 2)
          have harg : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
          simpa only [harg] using h
        have hm1 : Real.exp (t * Real.cos (Real.pi * (x + 1))) ≤
            ∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * ((x + 1) / 2)) := by
          have h := hPhi ((x + 1) / 2)
          have harg : 2 * Real.pi * ((x + 1) / 2) = Real.pi * (x + 1) := by ring
          simpa only [harg] using h
        have h0 := mul_le_mul_of_nonneg_right hm0 hp0
        have h1 := mul_le_mul_of_nonneg_right hm1 hp1
        linarith
      have hTbm : Tb (P M (fun _ => (1 : ℝ))) x ≤ Tb fM x := by
        dsimp only [Tb]
        have hle : ∀ y, P M (fun _ => (1 : ℝ)) y ≤ fM y := by
          intro y
          simpa only [fM, aM] using ih y
        have hPhi0 : ∀ y : ℝ, 0 ≤ ∑ r : Fin 17, b (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * y) := by
          intro y
          exact le_trans (le_of_lt (Real.exp_pos _)) (hPhi y)
        have h0 := mul_le_mul_of_nonneg_left (hle (x / 2)) (hPhi0 (x / 2))
        have h1 := mul_le_mul_of_nonneg_left (hle ((x + 1) / 2)) (hPhi0 ((x + 1) / 2))
        linarith
      have hTbf : Tb fM x =
          ∑ l : Fin 17, a (M + 1) l * Real.cos (2 * Real.pi * (l : ℝ) * x) := by
        have h := transfer_matrix_z4m8 b hb U hU aM x
        dsimp only [Tb, fM]
        rw [h]
        apply Finset.sum_congr rfl
        intro l hl
        congr 1
        rw [← hrec M l]
      have hcomp' := hPcomp M (fun _ => (1 : ℝ)) x
      rw [hcomp']
      exact le_trans hT1Tb (le_trans hTbm hTbf.le)
  have hPeq : P M (fun _ => (1 : ℝ)) 0 = dyadicMoment281 t M := by
    dsimp only [P, dyadicMoment281]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    simp
  rw [← hPeq]
  simpa using hstep M 0
private theorem collatz_iterate_z4m8
    (U : Fin 17 → Fin 17 → ℝ) (a : ℕ → Fin 17 → ℝ)
    (ha0 : ∀ l : Fin 17, a 0 l = if l = 0 then (1 : ℝ) else 0)
    (hrec : ∀ (M : ℕ) (l : Fin 17), a (M + 1) l = ∑ n : Fin 17, U l n * a M n)
    (v : Fin 17 → ℝ) (rho : ℝ)
    (hU : ∀ l n : Fin 17, 0 ≤ U l n) (hv : ∀ l : Fin 17, 0 ≤ v l)
    (hv0 : v 0 = 1) (hvsum : (∑ l : Fin 17, v l) ≤ 2)
    (hcert : ∀ l : Fin 17, (∑ n : Fin 17, U l n * v n) ≤ rho * v l)
    (hrho : 0 ≤ rho) (M : ℕ) :
    (∑ l : Fin 17, a M l) ≤ 2 * rho ^ M := by
  have hcomp : ∀ (M : ℕ) (l : Fin 17), a M l ≤ rho ^ M * v l := by
    intro M
    induction M with
    | zero =>
      intro l
      rw [ha0]
      rw [pow_zero, one_mul]
      by_cases hl : l = 0
      · subst l
        simp [hv0]
      · simp [hl, hv l]
    | succ M ih =>
      intro l
      rw [hrec M l]
      calc
        (∑ n : Fin 17, U l n * a M n)
            ≤ ∑ n : Fin 17, U l n * (rho ^ M * v n) := by
          apply Finset.sum_le_sum
          intro n hn
          exact mul_le_mul_of_nonneg_left (ih n) (hU l n)
        _ = rho ^ M * (∑ n : Fin 17, U l n * v n) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          ring
        _ ≤ rho ^ M * (rho * v l) := by
          apply mul_le_mul_of_nonneg_left (hcert l) (pow_nonneg hrho M)
        _ = rho ^ (M + 1) * v l := by
          rw [pow_succ]
          ring
  calc
    (∑ l : Fin 17, a M l)
        ≤ ∑ l : Fin 17, rho ^ M * v l := by
      apply Finset.sum_le_sum
      intro l hl
      exact hcomp M l
    _ = rho ^ M * (∑ l : Fin 17, v l) := by
      rw [Finset.mul_sum]
    _ ≤ rho ^ M * 2 := by
      apply mul_le_mul_of_nonneg_left hvsum (pow_nonneg hrho M)
    _ = 2 * rho ^ M := by ring

/-- LEAF. P0026 pages 184 to 185, display 7.1 and the Corollary 2 calculation.
Some positive parameter and finite dyadic length give a strict three fifths pressure gap.
The degree 19 polynomial and repeated squaring give this finite numerical input.
This states only the finite calculation and contains no uniform norm moment bound. -/
theorem three_fifths_dyadic_pressure281 :
    ∃ t : ℝ, ∃ M : ℕ, 0 < t ∧ 0 < M ∧
      Real.log (dyadicMoment281 t M) / M + (3 / 5 : ℝ) * Real.log 2 <
        t * 0.7894008449792309 := by
  let tqQ : ℚ := (10041643 / 10 ^ 7 : ℚ)
  let bQ : Fin 17 → ℚ := ![
    (12684254523343179344041586 / 10000000000000000000000000 : ℚ),
    (11361632398136663072054035 / 10000000000000000000000000 : ℚ),
    (2739478323055305760185131 / 10000000000000000000000000 : ℚ),
    (449161906782585815234089 / 10000000000000000000000000 : ℚ),
    (55683011176992007899076 / 10000000000000000000000000 : ℚ),
    (5545170541379009542425 / 10000000000000000000000000 : ℚ),
    (461265677926691402439 / 10000000000000000000000000 : ℚ),
    (32937000393438924884 / 10000000000000000000000000 : ℚ),
    (2059942821360444860 / 10000000000000000000000000 : ℚ),
    (114597583692434447 / 10000000000000000000000000 : ℚ),
    (5740609444286943 / 10000000000000000000000000 : ℚ),
    (261524458164860 / 10000000000000000000000000 : ℚ),
    (10924603698090 / 10000000000000000000000000 : ℚ),
    (421281369842 / 10000000000000000000000000 : ℚ),
    (15090602746 / 10000000000000000000000000 : ℚ),
    (496766281 / 10000000000000000000000000 : ℚ),
    (15588593 / 10000000000000000000000000 : ℚ)]
  let vQ : Fin 17 → ℚ := ![
    (1 : ℚ),
    (1653110774889593 / 5000000000000000 : ℚ),
    (4979409741802519 / 500000000000000000 : ℚ),
    (144726312115867 / 1250000000000000000 : ℚ),
    (3485699783090961 / 5000000000000000000000 : ℚ),
    (2542527131979483 / 1000000000000000000000000 : ℚ),
    (6188718476144399 / 1000000000000000000000000000 : ℚ),
    (1073717359108703 / 100000000000000000000000000000 : ℚ),
    (1381703995359943 / 100000000000000000000000000000000 : ℚ),
    (7698273056078667 / 1000000000000000000000000000000000000 : ℚ),
    (2097357911020713 / 5000000000000000000000000000000000000000 : ℚ),
    (3499525179932427 / 1000000000000000000000000000000000000000000000 : ℚ),
    (751978948332143 / 100000000000000000000000000000000000000000000000000 : ℚ),
    (1121819109881693 / 5000000000000000000000000000000000000000000000000000000000 : ℚ),
    (1 / 100000000000000000000000000000000000000000000000000 : ℚ),
    (1 / 100000000000000000000000000000000000000000000000000000000000000000000 : ℚ),
    (0 : ℚ)]
  let bzQ : ℤ → ℚ := fun m => if h : 0 ≤ m ∧ m < 17 then bQ ⟨m.toNat, by omega⟩ else 0
  let UQ : Fin 17 → Fin 17 → ℚ := fun l n =>
    if l = 0 then (1 / 2 : ℚ) * (bzQ (-(n : ℤ)) + bzQ (n : ℤ))
    else (1 / 2 : ℚ) * (bzQ (2 * (l : ℤ) - (n : ℤ)) +
      bzQ ((n : ℤ) + 2 * (l : ℤ)) + bzQ ((n : ℤ) - 2 * (l : ℤ)))
  let t0R : ℝ := (tqQ : ℝ)
  let bR : ℤ → ℝ := fun m =>
    if h : 0 ≤ m ∧ m < 17 then (bQ ⟨m.toNat, by omega⟩ : ℝ) else 0
  let A : Fin 17 → Fin 17 → ℝ := fun l n =>
    if l = 0 then (1 / 2 : ℝ) * (bR (-(n : ℤ)) + bR (n : ℤ))
    else (1 / 2 : ℝ) * (bR (2 * (l : ℤ) - (n : ℤ)) +
      bR ((n : ℤ) + 2 * (l : ℤ)) + bR ((n : ℤ) - 2 * (l : ℤ)))
  let vR : Fin 17 → ℝ := fun l => (vQ l : ℝ)
  let rhoR : ℝ := (145761252237973 / 10 ^ 14 : ℝ)
  let M0 : ℕ := 10 ^ 13
  have hcoeff_cert := coeff_cert_z4m8
  obtain ⟨hbnQ, hdomQ, hbudgetQ⟩ := hcoeff_cert
  have hbnQ' : ∀ r : Fin 17, 0 ≤ bQ r := by
    simpa only [bQ] using hbnQ
  have hdomQ' : ∀ r : Fin 17, taylorCosCoeff125 16 tqQ r ≤ bQ r := by
    intro r
    simpa only [bQ, tqQ] using hdomQ r
  have hbudgetQ' : 2 * tqQ ^ 17 / ((17).factorial : ℚ) +
      (∑ j : Fin 17, if j = 0 then (0 : ℚ) else
        bQ j - taylorCosCoeff125 16 tqQ j) ≤
      bQ 0 - taylorCosCoeff125 16 tqQ 0 := by
    simpa only [bQ, tqQ] using hbudgetQ
  have hmatrix_cert := matrix_cert_z4m8
  obtain ⟨ihv0Q, ihvnonnegQ, ihvsumQ, ihcertQ⟩ := hmatrix_cert
  have ihv0Q' : vQ 0 = 1 := by simpa only [vQ] using ihv0Q
  have ihvnonnegQ' : ∀ l : Fin 17, 0 ≤ vQ l := by
    intro l
    simpa only [vQ] using ihvnonnegQ l
  have ihvsumQ' : (∑ l : Fin 17, vQ l) ≤ 2 := by
    simpa only [vQ] using ihvsumQ
  have ihcertQ' : ∀ l : Fin 17,
      (∑ n : Fin 17, UQ l n * vQ n) ≤
        (145761252237973 / 10 ^ 14 : ℚ) * vQ l := by
    intro l
    have h := ihcertQ l
    simpa only [UQ, vQ, bQ, bzQ] using h
  have hbR_fin : ∀ r : Fin 17, bR (r : ℤ) = (bQ r : ℝ) := by
    intro r
    dsimp only [bR]
    have hcond : 0 ≤ (r : ℤ) ∧ (r : ℤ) < 17 := by
      constructor
      · exact_mod_cast Nat.zero_le (r : ℕ)
      · exact_mod_cast r.2
    rw [dif_pos hcond]
    have hr_toNat : ((r : ℤ).toNat : ℕ) = (r : ℕ) := by
      apply Nat.cast_injective (R := ℤ)
      have hz : ((((r : ℤ).toNat : ℕ)) : ℤ) = (r : ℤ) := Int.toNat_of_nonneg hcond.1
      have hrz : ((r : ℕ) : ℤ) = (r : ℤ) := by push_cast; rfl
      exact hz.trans hrz.symm
    have hlt : (r : ℤ).toNat < 17 := (Int.toNat_lt hcond.1).mpr hcond.2
    have hfin : (⟨(r : ℤ).toNat, hlt⟩ : Fin 17) = r := Fin.ext hr_toNat
    rw [hfin]
  have hbR_nonneg : ∀ m : ℤ, 0 ≤ bR m := by
    intro m
    dsimp only [bR]
    split_ifs with h
    · have hh := hbnQ' (⟨m.toNat, by omega⟩ : Fin 17)
      exact_mod_cast hh
    · exact le_rfl
  have hbR_support : ∀ m : ℤ, (m < 0 ∨ 16 < m) → bR m = 0 := by
    intro m hm
    dsimp only [bR]
    have hnot : ¬ (0 ≤ m ∧ m < 17) := by omega
    simp [hnot]
  have hdomR : ∀ j : Fin 17,
      (taylorCosCoeff125 16 tqQ j : ℝ) ≤ bR (j : ℤ) := by
    intro j
    rw [hbR_fin j]
    have h := Rat.cast_mono (K := ℝ) (hdomQ' j)
    simpa using h
  have hbudgetR : 2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
      (∑ j : Fin 17, if j = 0 then (0 : ℝ) else
        bR (j : ℤ) - (taylorCosCoeff125 16 tqQ j : ℝ)) ≤
      bR ((0 : Fin 17) : ℤ) - (taylorCosCoeff125 16 tqQ 0 : ℝ) := by
    have h := Rat.cast_mono (K := ℝ) hbudgetQ'
    push_cast at h
    have hL : 2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
        (∑ i : Fin 17,
          Rat.cast (K := ℝ) (if i = 0 then (0 : ℚ) else
            bQ i - taylorCosCoeff125 16 tqQ i)) =
        2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
        (∑ j : Fin 17, if j = 0 then (0 : ℝ) else
          Rat.cast (K := ℝ) (bQ j) -
            Rat.cast (K := ℝ) (taylorCosCoeff125 16 tqQ j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h0 : j = 0
      · subst j
        simp
      · simp only [if_neg h0]
        rw [Rat.cast_sub]
    have hgoal : 2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
        (∑ j : Fin 17, if j = 0 then (0 : ℝ) else
          Rat.cast (K := ℝ) (bQ j) -
            Rat.cast (K := ℝ) (taylorCosCoeff125 16 tqQ j)) ≤
        Rat.cast (K := ℝ) (bQ 0) -
          Rat.cast (K := ℝ) (taylorCosCoeff125 16 tqQ 0) := by
      calc
        2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
            (∑ j : Fin 17, if j = 0 then (0 : ℝ) else
              Rat.cast (K := ℝ) (bQ j) -
                Rat.cast (K := ℝ) (taylorCosCoeff125 16 tqQ j))
            = 2 * (tqQ : ℝ) ^ 17 / ((17).factorial : ℝ) +
              (∑ i : Fin 17,
                Rat.cast (K := ℝ) (if i = 0 then (0 : ℚ) else
                  bQ i - taylorCosCoeff125 16 tqQ i)) := hL.symm
        _ ≤ Rat.cast (K := ℝ) (bQ 0) -
              Rat.cast (K := ℝ) (taylorCosCoeff125 16 tqQ 0) := h
    simpa only [hbR_fin] using hgoal
  have t0_nonneg : 0 ≤ t0R := by dsimp only [t0R, tqQ]; norm_num
  have t0_le_two : t0R ≤ 2 := by dsimp only [t0R, tqQ]; norm_num
  have hPhi : ∀ y : ℝ, Real.exp (t0R * Real.cos (2 * Real.pi * y)) ≤
      ∑ r : Fin 17, bR (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * y) := by
    intro y
    have hmajor := exp_cos_majorant_generic_z4m8 tqQ t0_nonneg t0_le_two
      (fun j : Fin 17 => bR (j : ℤ)) hdomR hbudgetR
      taylor_cos_identity_t0_z4m8 (2 * Real.pi * y)
    have hsum_cos : (∑ r : Fin 17, bR (r : ℤ) * Real.cos ((r : ℝ) * (2 * Real.pi * y))) =
        ∑ r : Fin 17, bR (r : ℤ) * Real.cos (2 * Real.pi * (r : ℝ) * y) := by
      apply Finset.sum_congr rfl
      intro r hr
      congr 1
      ring
    simpa only [t0R, hsum_cos] using hmajor
  have hA : ∀ l n : Fin 17,
      A l n = if l = 0 then (1 / 2 : ℝ) * (bR (-(n : ℤ)) + bR (n : ℤ))
        else (1 / 2 : ℝ) * (bR (2 * (l : ℤ) - (n : ℤ)) +
          bR ((n : ℤ) + 2 * (l : ℤ)) + bR ((n : ℤ) - 2 * (l : ℤ))) := by
    intro l n
    rfl
  have hA_nonneg : ∀ l n : Fin 17, 0 ≤ A l n := by
    intro l n
    dsimp only [A]
    split_ifs with hl
    · apply mul_nonneg (by norm_num)
      exact add_nonneg (hbR_nonneg _) (hbR_nonneg _)
    · apply mul_nonneg (by norm_num)
      exact add_nonneg (add_nonneg (hbR_nonneg _) (hbR_nonneg _)) (hbR_nonneg _)
  have hbcast : ∀ m : ℤ, ((bzQ m : ℚ) : ℝ) = bR m := by
    intro m
    dsimp only [bzQ, bR]
    by_cases h : 0 ≤ m ∧ m < 17
    · simp [h]
    · simp [h]
  have hUcast : ∀ l n : Fin 17, (UQ l n : ℝ) = A l n := by
    intro l n
    dsimp only [UQ, A]
    by_cases hl : l = 0
    · subst l
      simp only [if_true]
      push_cast
      rw [hbcast, hbcast]
    · simp only [if_neg hl]
      push_cast
      rw [hbcast, hbcast, hbcast]
  have hv0R : vR 0 = 1 := by
    dsimp only [vR]
    rw [ihv0Q']
    norm_num
  have hvnonnegR : ∀ l : Fin 17, 0 ≤ vR l := by
    intro l
    dsimp only [vR]
    exact_mod_cast ihvnonnegQ' l
  have hvsumR : (∑ l : Fin 17, vR l) ≤ 2 := by
    have h := Rat.cast_mono (K := ℝ) ihvsumQ'
    push_cast at h
    simpa only [vR] using h
  have hcertR : ∀ l : Fin 17,
      (∑ n : Fin 17, A l n * vR n) ≤ rhoR * vR l := by
    intro l
    have h := Rat.cast_mono (K := ℝ) (ihcertQ' l)
    push_cast at h
    calc
      (∑ n : Fin 17, A l n * vR n) =
          ∑ n : Fin 17, (UQ l n : ℝ) * (vQ n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hUcast l n]
      _ ≤ rhoR * (vQ l : ℝ) := by
        dsimp only [rhoR]
        exact h
      _ = rhoR * vR l := rfl
  have hrho_nonneg : 0 ≤ rhoR := by dsimp only [rhoR]; norm_num
  let avec : ℕ → Fin 17 → ℝ := fun M =>
    Nat.rec (fun l : Fin 17 => if l = 0 then (1 : ℝ) else 0)
      (fun _ prev l => ∑ n : Fin 17, A l n * prev n) M
  have ha0 : ∀ l : Fin 17, avec 0 l = if l = 0 then (1 : ℝ) else 0 := by
    intro l
    rfl
  have hrec : ∀ (M : ℕ) (l : Fin 17),
      avec (M + 1) l = ∑ n : Fin 17, A l n * avec M n := by
    intro M l
    rfl
  have hdyad_le : dyadicMoment281 t0R M0 ≤ ∑ l : Fin 17, avec M0 l :=
    dyadicMoment_le_iterate_z4m8 t0R t0_nonneg bR hbR_support A hA hPhi
      avec ha0 hrec M0
  have hsum_le : (∑ l : Fin 17, avec M0 l) ≤ 2 * rhoR ^ M0 :=
    collatz_iterate_z4m8 A avec ha0 hrec vR rhoR hA_nonneg hvnonnegR hv0R hvsumR
      hcertR hrho_nonneg M0
  have hrho_pos : 0 < rhoR := by dsimp only [rhoR]; norm_num
  have hEpos : 0 < dyadicMoment281 t0R M0 := by
    dsimp only [dyadicMoment281]
    apply mul_pos
    · exact zpow_pos (by norm_num : (0 : ℝ) < 2) (-(M0 : ℤ))
    · apply Finset.sum_pos
      · intro k hk
        exact Real.exp_pos _
      · exact ⟨0, Finset.mem_range.mpr (by positivity)⟩
  have hdyad_pos_le : dyadicMoment281 t0R M0 ≤ 2 * rhoR ^ M0 :=
    le_trans hdyad_le hsum_le
  have hlog_le : Real.log (dyadicMoment281 t0R M0) ≤
      Real.log 2 + (M0 : ℝ) * Real.log rhoR := by
    calc
      Real.log (dyadicMoment281 t0R M0)
          ≤ Real.log (2 * rhoR ^ M0) := Real.log_le_log hEpos hdyad_pos_le
      _ = Real.log 2 + Real.log (rhoR ^ M0) := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos hrho_pos M0).ne']
      _ = Real.log 2 + (M0 : ℝ) * Real.log rhoR := by
        rw [Real.log_pow]
  have hM0pos : (0 : ℝ) < (M0 : ℝ) := by dsimp only [M0]; norm_num
  have hdiv : Real.log (dyadicMoment281 t0R M0) / (M0 : ℝ) ≤
      Real.log rhoR + Real.log 2 / (M0 : ℝ) := by
    have hd := div_le_div_of_nonneg_right hlog_le hM0pos.le
    have hrhs : (Real.log 2 + (M0 : ℝ) * Real.log rhoR) / (M0 : ℝ) =
        Real.log rhoR + Real.log 2 / (M0 : ℝ) := by
      field_simp [hM0pos.ne']
      ring
    rwa [hrhs] at hd
  have hlogrho : Real.log rhoR ≤ (37679983858142 / 10 ^ 14 : ℝ) := by
    dsimp only [rhoR]
    exact log_rho_bar_upper_z4m8
  have hlog2u := log_two_upper125
  have hlog2val : Real.log 2 ≤ (693147180559946 / 10 ^ 15 : ℝ) := by
    apply le_of_lt
    have heq : (0.693147180559946 : ℝ) = 693147180559946 / 10 ^ 15 := by norm_num
    rwa [heq] at hlog2u
  have hlog2_le : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith
  have hM0eq : (M0 : ℝ) = 10 ^ 13 := by dsimp only [M0]; norm_num
  have hratio_le : Real.log 2 / (M0 : ℝ) ≤ 7 / 10 ^ 14 := by
    rw [hM0eq]
    have h := div_le_div_of_nonneg_right hlog2_le (by positivity : (0 : ℝ) ≤ 10 ^ 13)
    have hrhs : (7 / 10 : ℝ) / 10 ^ 13 = 7 / 10 ^ 14 := by norm_num
    rwa [hrhs] at h
  have hgap : (37679983858142 / 10 ^ 14 : ℝ) +
      (3 / 5 : ℝ) * (693147180559946 / 10 ^ 15 : ℝ) +
      7 / 10 ^ 14 < t0R * 0.7894008449792309 := by
    dsimp only [t0R, tqQ]
    norm_num
  refine ⟨t0R, M0, ?_, ?_, ?_⟩
  · dsimp only [t0R, tqQ]
    norm_num
  · dsimp only [M0]
    norm_num
  · calc
      Real.log (dyadicMoment281 t0R M0) / (M0 : ℝ) + (3 / 5 : ℝ) * Real.log 2
          ≤ (Real.log rhoR + Real.log 2 / (M0 : ℝ)) +
              (3 / 5 : ℝ) * (693147180559946 / 10 ^ 15 : ℝ) := by
        have hmul : (3 / 5 : ℝ) * Real.log 2 ≤
            (3 / 5 : ℝ) * (693147180559946 / 10 ^ 15 : ℝ) := by
          apply mul_le_mul_of_nonneg_left hlog2val (by norm_num)
        linarith [hdiv, hmul]
      _ ≤ (37679983858142 / 10 ^ 14 : ℝ) +
            (3 / 5 : ℝ) * (693147180559946 / 10 ^ 15 : ℝ) +
            7 / 10 ^ 14 := by
        linarith [hlogrho, hratio_le]
      _ < t0R * 0.7894008449792309 := hgap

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

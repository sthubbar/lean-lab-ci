import LeanLab.LPZ2007.GrahamSquarefreeCount942

/-!
The continuous density term for the coprime squarefree interval count.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The inner coprimality sieve factor in the squarefree interval count
is the totient ratio divided by the square of the divisor, and vanishes
when the divisor shares a prime with the squarefree modulus.
See de la Bretèche, Dress and Tenenbaum, page 2 display 2.1. -/
theorem graham_squarefree_coprime_density_factor {d c : ℕ} (hd : 0 < d) (hc : Squarefree c) :
    (∑ e ∈ c.divisors, (μ e : ℝ) / ((d ^ 2).lcm e : ℝ)) =
      if d.Coprime c then ((c.totient : ℝ) / c) / (d : ℝ) ^ 2 else 0 := by
  classical
  let g : ArithmeticFunction ℝ :=
    ⟨fun e ↦ ((d ^ 2).gcd e : ℝ) / e, by simp⟩
  have hge (e : ℕ) : g e = ((d ^ 2).gcd e : ℝ) / e := rfl
  have hgm : g.IsMultiplicative := by
    refine ⟨by simp [hge], ?_⟩
    intro a b hab
    simp only [hge, hab.gcd_mul (d ^ 2), Nat.cast_mul, div_mul_div_comm]
  have ht : (c.totient : ℝ) = (c : ℝ) * ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors c)
    push_cast at h
    exact h
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  calc
    _ = ((d : ℝ) ^ 2)⁻¹ * (∑ e ∈ c.divisors, (μ e : ℝ) * g e) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e he
      rw [hge]
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      have hmul : ((d ^ 2).gcd e : ℝ) * ((d ^ 2).lcm e : ℝ) = (d : ℝ) ^ 2 * (e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm (d ^ 2) e
      have hk0 : ((d ^ 2).lcm e : ℝ) ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hmul
        exact mul_ne_zero (pow_ne_zero _ hd0) he0 hmul.symm
      field_simp
      linear_combination - (μ e : ℝ) * hmul
    _ = ((d : ℝ) ^ 2)⁻¹ * (∏ p ∈ c.primeFactors, (1 - g p)) := by
      rw [← hgm.prodPrimeFactors_one_sub_of_squarefree g hc]
    _ = _ := by
      by_cases hdc : d.Coprime c
      · rw [ite_eq_left hdc, ht]
        have hprod :
            (∏ p ∈ c.primeFactors, (1 - g p)) = ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹) := by
          apply prod_congr rfl
          intro p hp
          have hcp := hdc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)
          rw [hge, (hcp.pow_left 2).gcd_eq_one, Nat.cast_one, one_div]
        rw [hprod]
        field_simp
      · rw [ite_eq_right hdc]
        obtain ⟨p, hp, hpd, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hdc
        have hp' : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, hc.ne_zero⟩
        have hgp : g p = 1 := by
          rw [hge, Nat.gcd_eq_right (dvd_pow hpd (by decide : 2 ≠ 0)),
            div_self (by exact_mod_cast hp.ne_zero)]
        rw [prod_eq_zero hp' (by rw [hgp, sub_self]), mul_zero]

/-- The finite continuous main term for the squarefree coprime count is the
totient ratio times the reciprocal-square Möbius sum over coprime indices.
This gives the truncated form of display 2.1 on page 2. -/
theorem graham_squarefree_coprime_truncated_density (A B : ℕ) (hAB : A ≤ B) {c : ℕ}
    (hc : Squarefree c) :
    |(∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) -
      ((B : ℝ) - A) * (((c.totient : ℝ) / c) *
        (∑ d ∈ (Icc 1 (Nat.sqrt B)).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2))| ≤
        (Nat.sqrt B : ℝ) * c.divisors.card := by
  classical
  have h := graham_squarefree_coprime_floor_error A B hAB hc.ne_zero
  have heq :
      (∑ d ∈ Icc 1 (Nat.sqrt B), ∑ e ∈ c.divisors,
        (μ d : ℝ) * (μ e : ℝ) / ((d ^ 2).lcm e : ℝ)) =
      ((c.totient : ℝ) / c) *
        (∑ d ∈ (Icc 1 (Nat.sqrt B)).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2) := by
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 := (mem_Icc.mp hd).1
    simp_rw [mul_div_assoc, ← mul_sum]
    rw [graham_squarefree_coprime_density_factor hd0 hc]
    split_ifs <;> ring
  rwa [heq] at h

/-- The reciprocal-square density of squarefree integers coprime to c.
The totient factor is the main term for the inner coprime progression count. -/
noncomputable def grahamSquarefreeCoprimeDensity (c : ℕ) : ℝ :=
  ((c.totient : ℝ) / c) *
    ∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

/-- The tail beyond a positive integer of the reciprocal-square Möbius
sum restricted by coprimality is at most the inverse of the cutoff.
This controls the replacement of the finite density factor in display 2.1
by its convergent series. -/
theorem graham_squarefree_density_series_tail (c : ℕ) {N : ℕ} (hN : 0 < N) :
    |(∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) -
      ∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2| ≤ (N : ℝ)⁻¹ := by
  classical
  let f (d : ℕ) : ℝ := if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  let S := Finset.range (N + 1)
  let T := (↑S : Set ℕ)ᶜ
  have hterm (d : ℕ) : ‖f d‖ ≤ ((d : ℝ) ^ 2)⁻¹ := by
    dsimp only [f]
    by_cases h : d.Coprime c
    · rw [ite_eq_left h, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := d))) (sq_nonneg _)
    · simp [h, inv_nonneg.mpr (sq_nonneg (d : ℝ))]
  have hf : Summable (fun d ↦ ‖f d‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    simpa only [one_div] using hasSum_zeta_two.summable
  have hsplit : (∑' d, f d) =
      (∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2) +
        ∑' d : T, f d := by
    rw [← hf.of_norm.sum_add_tsum_subtype_compl S]
    congr 1
    have hS : insert 0 (Icc 1 N) = S := by
      ext n
      simp only [S, mem_insert, mem_Icc, mem_range]
      omega
    rw [← hS, sum_insert (by simp), sum_filter]
    simp [f]
  rw [hsplit, add_sub_cancel_left]
  change ‖∑' d : T, f d‖ ≤ _
  refine (norm_tsum_le_tsum_norm (hf.subtype (· ∈ T))).trans ?_
  apply Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
  intro s
  let t := s.image (fun d : T ↦ d.1)
  have hsub : t ⊆ Ioc N (max N (t.sup id)) := by
    intro d hd
    obtain ⟨k, _, rfl⟩ := mem_image.mp hd
    have hk := k.2
    change ¬ k.1 ∈ S at hk
    exact mem_Ioc.mpr ⟨by simpa only [S, mem_range, not_lt, Nat.add_one_le_iff] using hk,
      (Finset.le_sup (f := id) hd).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ d ∈ s, ((d.1 : ℝ) ^ 2)⁻¹ := sum_le_sum fun _ _ ↦ hterm _
    _ = ∑ d ∈ t, ((d : ℝ) ^ 2)⁻¹ := by
      rw [sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    _ ≤ ∑ d ∈ Ioc N (max N (t.sup id)), ((d : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (N : ℝ)⁻¹ - ((max N (t.sup id) : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hN.ne' (le_max_left _ _)
    _ ≤ _ := sub_le_self _ (by positivity)

/-- For squarefree c, the squarefree coprime count on a natural interval
differs from its density times the interval length by at most three square
roots of the upper endpoint times the divisor count of c. This is the
natural-interval estimate underlying display 2.1 on page 2. -/
theorem graham_squarefree_coprime_interval_density (A B : ℕ) (hAB : A ≤ B) {c : ℕ}
    (hc : Squarefree c) :
    |(∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) -
      ((B : ℝ) - A) * grahamSquarefreeCoprimeDensity c| ≤
        3 * Real.sqrt (B : ℝ) * c.divisors.card := by
  classical
  by_cases hB : B = 0
  · have hA : A = 0 := by omega
    simp [hA, hB]
  let N := Nat.sqrt B
  let L := (B : ℝ) - A
  let C := ∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|
  let P := ((c.totient : ℝ) / c) *
    (∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2)
  have h₁ : |C - L * P| ≤ (N : ℝ) * c.divisors.card :=
    graham_squarefree_coprime_truncated_density A B hAB hc
  have hN : 0 < N := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hB)
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hL : 0 ≤ L := sub_nonneg.mpr (by exact_mod_cast hAB)
  have hsmall : (N : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg N)]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.sqrt_le' B
  have hlarge : Real.sqrt (B : ℝ) ≤ 2 * (N : ℝ) := by
    have hu : (B : ℝ) < ((N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' B
    have hu' := Real.sqrt_le_sqrt hu.le
    rw [Real.sqrt_sq (by positivity)] at hu'
    linarith
  have hφ : ((c.totient : ℝ) / c) ≤ 1 :=
    (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero)).mpr
      (by exact_mod_cast c.totient_le)
  have h₂ : |L * P - L * grahamSquarefreeCoprimeDensity c| ≤ 2 * Real.sqrt (B : ℝ) := by
    dsimp only [P, grahamSquarefreeCoprimeDensity]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hL,
      abs_of_nonneg (show 0 ≤ (c.totient : ℝ) / c by positivity), abs_sub_comm]
    have htail := graham_squarefree_density_series_tail c hN
    calc
      _ ≤ L * (1 * (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hφ htail (abs_nonneg _) (by norm_num)) hL
      _ ≤ (B : ℝ) / N := by
        rw [one_mul, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) A]) hpos.le
      _ ≤ _ := by
        rw [div_le_iff₀ hpos]
        nlinarith [Real.sq_sqrt hB0,
          mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg (B : ℝ))]
  have hd : (1 : ℝ) ≤ c.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd c, hc.ne_zero⟩⟩)
  change |C - L * grahamSquarefreeCoprimeDensity c| ≤ _
  refine (abs_sub_le C (L * P) _).trans ?_
  have hA₁ := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) c.divisors.card)
  have hA₂ := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (B : ℝ))
  nlinarith

end LeanLab.LPZ2007.SplitDensity837

/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, pages 39 to 40.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- The squared change in a sum of prefix norms is controlled by the intervening length
and the quadratic mass of the individual terms. -/
theorem prefix_norm_sq_variation {ι : Type*} (S : Finset ι)
    (z : ι → ℕ → ℂ) {N k t : ℕ} (hkt : k ≤ t) (ht : t ≤ N) :
    (∑ d ∈ S, ‖∑ j ∈ range t, z d j‖ -
      ∑ d ∈ S, ‖∑ j ∈ range k, z d j‖) ^ 2 ≤
      (↑(t - k) : ℝ) * ∑ j ∈ range N, (∑ d ∈ S, ‖z d j‖) ^ 2 := by
  let a (j : ℕ) : ℝ := ∑ d ∈ S, ‖z d j‖
  have hnorm (d : ι) :
      |‖∑ j ∈ range t, z d j‖ - ‖∑ j ∈ range k, z d j‖| ≤
        ∑ j ∈ Ico k t, ‖z d j‖ := by
    calc
      _ ≤ ‖(∑ j ∈ range t, z d j) - ∑ j ∈ range k, z d j‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖∑ j ∈ Ico k t, z d j‖ := by
        rw [sum_Ico_eq_sub _ hkt]
      _ ≤ _ := norm_sum_le _ _
  have hAbs :
      |(∑ d ∈ S, ‖∑ j ∈ range t, z d j‖) -
        ∑ d ∈ S, ‖∑ j ∈ range k, z d j‖| ≤ ∑ j ∈ Ico k t, a j := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ S, |‖∑ j ∈ range t, z d j‖ - ‖∑ j ∈ range k, z d j‖| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, ∑ j ∈ Ico k t, ‖z d j‖ := sum_le_sum fun d _ => hnorm d
      _ = _ := sum_comm
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs] at hSq
  refine hSq.trans ((sq_sum_le_card_mul_sum_sq (s := Ico k t) (f := a)).trans ?_)
  rw [Nat.card_Ico]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · intro j hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le ht)
  · intro j _ _
    exact sq_nonneg (a j)

/-- A quadratic variation bound and an endpoint average control every prefix norm. -/
theorem prefix_norm_le_of_average {ι : Type*} (S : Finset ι)
    (z : ι → ℕ → ℂ) {X : ℕ} (hX : 0 < X) {L E D : ℝ}
    (hL : 1 ≤ L) (hE : 0 ≤ E) (M H : ℕ)
    (hMass : ∑ j ∈ range X, (∑ d ∈ S, ‖z d j‖) ^ 2 ≤ E * X * L ^ M)
    (hAvg : ∑ t ∈ range (X + 1), (∑ d ∈ S, ‖∑ j ∈ range t, z d j‖) ≤
      D * (X : ℝ) ^ 2 / L ^ (M + 3 * H))
    {k : ℕ} (hk : k ≤ X) :
    ∑ d ∈ S, ‖∑ j ∈ range k, z d j‖ ≤ (D + Real.sqrt E) * X / L ^ H := by
  let F (t : ℕ) : ℝ := ∑ d ∈ S, ‖∑ j ∈ range t, z d j‖
  have hFn (t : ℕ) : 0 ≤ F t := sum_nonneg fun _ _ => norm_nonneg _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let A := L ^ (M + 2 * H)
  have hA1 : 1 ≤ A := one_le_pow₀ hL
  have hA : 0 < A := zero_lt_one.trans_le hA1
  let m := ⌊(X : ℝ) / A⌋₊
  have hXm : (X : ℝ) / A ≤ (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hm : (m : ℝ) ≤ (X : ℝ) / A :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hA.le)
  have hmX : m ≤ X := by
    exact_mod_cast hm.trans (div_le_self (Nat.cast_nonneg _) hA1)
  let r := min k (X - m)
  let T := Icc r (r + m)
  have hrk : r ≤ k := min_le_left _ _
  have hkr : k ≤ r + m := by
    dsimp [r]
    omega
  have hrm : r + m ≤ X := by
    have hr : r ≤ X - m := min_le_right _ _
    omega
  have hkT : k ∈ T := mem_Icc.mpr ⟨hrk, hkr⟩
  have hT : T ⊆ range (X + 1) := by
    intro t ht
    have ht' := (mem_Icc.mp ht).2.trans hrm
    exact mem_range.mpr (by omega)
  obtain ⟨t, ht, hmin⟩ := exists_min_image T F ⟨k, hkT⟩
  have hFt : F t ≤ D * X / L ^ H := by
    have hsum : ((m : ℝ) + 1) * F t ≤ D * (X : ℝ) ^ 2 / L ^ (M + 3 * H) := by
      calc
        _ = ∑ s ∈ T, F t := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
          rw [show r + m + 1 - r = m + 1 by omega, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ s ∈ T, F s := sum_le_sum hmin
        _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hT fun s _ _ => hFn s).trans hAvg
    have hprod : ((X : ℝ) / A) * F t ≤
        ((X : ℝ) / A) * (D * X / L ^ H) := by
      calc
        _ ≤ ((m : ℝ) + 1) * F t := mul_le_mul_of_nonneg_right hXm (hFn t)
        _ ≤ _ := hsum.trans_eq (by
          dsimp [A]
          rw [show M + 3 * H = (M + 2 * H) + H by omega, pow_add]
          ring)
    exact le_of_mul_le_mul_left hprod (div_pos (Nat.cast_pos.mpr hX) hA)
  have htk := mem_Icc.mp ht
  have htX := htk.2.trans hrm
  have hosc : (F k - F t) ^ 2 ≤ (m : ℝ) * ∑ j ∈ range X, (∑ d ∈ S, ‖z d j‖) ^ 2 := by
    rcases le_total t k with h | h
    · have hdist : k - t ≤ m := by omega
      exact (prefix_norm_sq_variation S z h hk).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist) (sum_nonneg fun _ _ => sq_nonneg _))
    · have hdist : t - k ≤ m := by omega
      rw [show (F k - F t) ^ 2 = (F t - F k) ^ 2 by ring]
      exact (prefix_norm_sq_variation S z h htX).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdist) (sum_nonneg fun _ _ => sq_nonneg _))
  have hSq : (F k - F t) ^ 2 ≤ (Real.sqrt E * X / L ^ H) ^ 2 := by
    calc
      _ ≤ (m : ℝ) * ∑ j ∈ range X, (∑ d ∈ S, ‖z d j‖) ^ 2 := hosc
      _ ≤ (m : ℝ) * (E * X * L ^ M) := mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
      _ ≤ ((X : ℝ) / A) * (E * X * L ^ M) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by
        dsimp [A]
        rw [pow_add, pow_mul, div_pow, mul_pow, Real.sq_sqrt hE]
        field_simp
        ring
  have hDiff : F k - F t ≤ Real.sqrt E * X / L ^ H := by
    rw [← sq_abs (F k - F t)] at hSq
    exact (le_abs_self _).trans (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hSq)
  change F k ≤ _
  calc
    F k ≤ D * X / L ^ H + Real.sqrt E * X / L ^ H := by linarith
    _ = _ := by ring

/-- In a prefix, each successful convolution term corresponds to exactly one prime in the
reduced product class of display 10.10. CONDITIONAL on the reduced-class equivalence. -/
theorem linear_prime_count_of_reduced_class {K b : ℤ} {d ℓ L U : ℕ}
    (hK : 0 < K) (hℓ : 0 < ℓ) (hδℓ : Int.gcd (b - 1) K ∣ ℓ)
    {c : ℤ}
    (hc : ∀ z : ℤ,
      ((Int.gcd (b - 1) K : ℤ) * z ≡ -1 [ZMOD (d : ℤ)] ∧
        (Int.gcd (b - 1) K : ℤ) * z ≡ b - 1 [ZMOD K]) ↔
        z ≡ c [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]) :
    ((Ico L U).filter fun n : ℕ =>
      (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
      (d : ℤ) ∣ K * (n : ℤ) + b).card =
    ((range ((K * (U : ℤ) + b - 1).toNat + 1)).filter fun p : ℕ =>
      p.Prime ∧ K * (L : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
        (ℓ : ℤ) * p < K * (U : ℤ) + b - 1 ∧
        ((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * p ≡ c
          [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]).card := by
  let δ : ℤ := Int.gcd (b - 1) K
  let f (n : ℕ) : ℕ := ((K * (n : ℤ) + b - 1) / (ℓ : ℤ)).toNat
  let S := (Ico L U).filter fun n : ℕ =>
    (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
    (d : ℤ) ∣ K * (n : ℤ) + b
  let T := (range ((K * (U : ℤ) + b - 1).toNat + 1)).filter fun p : ℕ =>
    p.Prime ∧ K * (L : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
      (ℓ : ℤ) * p < K * (U : ℤ) + b - 1 ∧
      ((ℓ : ℤ) / δ) * p ≡ c [ZMOD (K / δ) * (d : ℤ)]
  have hℓZ : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨q, hq⟩ := hδℓ
  have hδℓZ : δ ∣ (ℓ : ℤ) := by
    refine ⟨(q : ℤ), ?_⟩
    dsimp [δ]
    exact_mod_cast hq
  have hfac (p : ℕ) : δ * (((ℓ : ℤ) / δ) * p) = (ℓ : ℤ) * p := by
    rw [← mul_assoc, Int.mul_ediv_cancel' hδℓZ]
  have hf {n p : ℕ} (he : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) : f n = p := by
    dsimp only [f]
    rw [show K * (n : ℤ) + b - 1 = (ℓ : ℤ) * p by linarith only [he],
      Int.mul_ediv_cancel_left _ hℓZ.ne', Int.toNat_natCast]
  have hEq : S.image f = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn, hnp⟩ := mem_image.mp hp
      obtain ⟨hnI, ⟨q, hq, he⟩, hd⟩ := mem_filter.mp hn
      obtain ⟨hL, hU⟩ := mem_Ico.mp hnI
      have heq : q = p := (hf he).symm.trans hnp
      subst q
      have hLn : (L : ℤ) ≤ n := by exact_mod_cast hL
      have hUn : (n : ℤ) < U := by exact_mod_cast hU
      have hlo : K * (L : ℤ) + b - 1 ≤ (ℓ : ℤ) * p := by
        linarith only [he, mul_le_mul_of_nonneg_left hLn hK.le]
      have hhi : (ℓ : ℤ) * p < K * (U : ℤ) + b - 1 := by
        linarith only [he, mul_lt_mul_of_pos_left hUn hK]
      have hpProd : (p : ℤ) ≤ (ℓ : ℤ) * p := by
        have h1 : (1 : ℤ) ≤ ℓ := by omega
        simpa using mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg p)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hq, hlo, hhi, (hc _).mp ?_⟩
      · have : (p : ℤ) < K * (U : ℤ) + b - 1 := hpProd.trans_lt hhi
        omega
      · rw [hfac]
        constructor
        · apply Int.ModEq.symm
          apply Int.modEq_of_dvd
          convert hd using 1
          linarith only [he]
        · apply Int.ModEq.symm
          exact Int.modEq_of_dvd ⟨n, by linarith only [he]⟩
    · intro hp
      obtain ⟨_, hpP, hlo, hhi, hred⟩ := mem_filter.mp hp
      have hh := (hc (((ℓ : ℤ) / δ) * p)).mpr hred
      rw [hfac] at hh
      obtain ⟨v, hv⟩ := hh.2.symm.dvd
      have hloV : (L : ℤ) ≤ v := by
        apply le_of_mul_le_mul_left _ hK
        linarith only [hv, hlo]
      have hhiV : v < (U : ℤ) := by
        apply lt_of_mul_lt_mul_left _ hK.le
        linarith only [hv, hhi]
      let n := v.toNat
      have hv0 : 0 ≤ v := (Int.natCast_nonneg L).trans hloV
      have hnV : (n : ℤ) = v := Int.toNat_of_nonneg hv0
      have he : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1 := by
        rw [hnV]
        linarith only [hv]
      refine mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,
        ⟨p, hpP, he⟩, ?_⟩, hf he⟩
      · exact_mod_cast hnV.symm ▸ hloV
      · exact_mod_cast hnV.symm ▸ hhiV
      · convert hh.1.symm.dvd using 1
        linarith only [he]
  change S.card = T.card
  rw [← hEq]
  symm
  apply card_image_of_injOn
  intro n hn m hm hnm
  obtain ⟨_, ⟨p, _, hp⟩, _⟩ := mem_filter.mp hn
  obtain ⟨_, ⟨q, _, hq⟩, _⟩ := mem_filter.mp hm
  rw [hf hp, hf hq] at hnm
  subst q
  have he : K * (n : ℤ) = K * (m : ℤ) := by linarith only [hp, hq]
  exact Int.ofNat.inj (mul_left_cancel₀ hK.ne' he)

/-- The shifted logarithmic integral in Section 10.3 differs from the linear model
by at most two endpoint terms before the totient normalization. -/
theorem linear_model_log_integral_error (a L θ : ℝ) (ha : 0 < a)
    (hL : 1 < a * L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (k : ℕ) :
    let S := a * ∑ j ∈ range k, 1 / Real.log (a * (L + j))
    let J := ∫ t in a * (L + θ)..a * (L + k + θ), 1 / Real.log t
    0 ≤ S - J ∧ S - J ≤ 2 * a / Real.log (a * L) := by
  let F (x : ℝ) := 1 / Real.log (a * (L + x))
  let G (x : ℝ) := F (x + θ)
  have hpos {x : ℝ} (hx : 0 ≤ x) : 1 < a * (L + x) := by
    exact hL.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) ha.le)
  have hFn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x :=
    one_div_nonneg.mpr (Real.log_pos (hpos hx)).le
  have hanti : AntitoneOn F (Set.Ici 0) := by
    intro x hx y _ hxy
    exact one_div_le_one_div_of_le (Real.log_pos (hpos hx))
      (Real.log_le_log (zero_lt_one.trans (hpos hx))
        (mul_le_mul_of_nonneg_left (add_le_add_right hxy L) ha.le))
  have hG : AntitoneOn G (Set.Icc 0 (0 + (k : ℝ))) := by
    intro x hx y hy hxy
    exact hanti (add_nonneg hx.1 hθ) (add_nonneg hy.1 hθ) (add_le_add_left hxy θ)
  have hInt : (∫ t in a * (L + θ)..a * (L + k + θ), 1 / Real.log t) =
      a * ∫ x in (0 : ℝ)..k, G x := by
    have h := intervalIntegral.smul_integral_comp_mul_add
      (a := (0 : ℝ)) (b := (k : ℝ)) (fun x : ℝ => 1 / Real.log x) a (a * (L + θ))
    rw [smul_eq_mul, mul_zero, zero_add] at h
    convert h.symm using 2
    · ring
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp [G, F]
      rw [show a * (L + (x + θ)) = a * x + a * (L + θ) by ring]
  have htop : (∫ x in (0 : ℝ)..k, G x) ≤ ∑ j ∈ range k, F j := by
    have h := hG.integral_le_sum
    simp only [zero_add] at h
    refine h.trans (sum_le_sum fun j _ => ?_)
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    exact hanti hj (add_nonneg hj hθ) (le_add_of_nonneg_right hθ)
  have hbot : (∑ j ∈ range k, F (j + 2)) ≤ ∫ x in (0 : ℝ)..k, G x := by
    have h := hG.sum_le_integral
    simp only [zero_add, Nat.cast_add, Nat.cast_one] at h
    refine (sum_le_sum fun j _ => ?_).trans h
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    change F ((j : ℝ) + 2) ≤ F ((j : ℝ) + 1 + θ)
    exact hanti (show 0 ≤ (j : ℝ) + 1 + θ by positivity)
      (show 0 ≤ (j : ℝ) + 2 by positivity) (by linarith)
  have htel (m : ℕ) :
      (∑ j ∈ range m, F j) - (∑ j ∈ range m, F (j + 2)) =
        F 0 + F 1 - F m - F (m + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      linarith only [ih]
  have hcost : (∑ j ∈ range k, F j) - ∫ x in (0 : ℝ)..k, G x ≤ 2 * F 0 := by
    have hfirst : F 1 ≤ F 0 := hanti (by norm_num) (by norm_num) zero_le_one
    linarith only [htel k, hbot, hfirst, hFn (x := k) (Nat.cast_nonneg _),
      hFn (x := k + 1) (by positivity)]
  change 0 ≤ a * (∑ j ∈ range k, F j) - _ ∧
    a * (∑ j ∈ range k, F j) - _ ≤ _
  rw [hInt, ← mul_sub]
  refine ⟨mul_nonneg ha.le (sub_nonneg.mpr htop), ?_⟩
  have h := mul_le_mul_of_nonneg_left hcost ha.le
  simpa only [F, add_zero, div_eq_mul_inv, one_mul, ← mul_assoc, mul_comm a 2] using h

/-- At the linear major-arc scales, excluding primes dividing the sieve modulus removes
at most four prime values from each inner prime count. -/
theorem linear_large_prime_divisors_card_le {X : ℝ} (hX : 1 < X) {d : ℕ}
    (hd : 0 < d) (hD : (d : ℝ) < X ^ (1 / 2 : ℝ)) :
    (d.primeFactors.filter fun p : ℕ => X ^ (1 / 10 : ℝ) ≤ (p : ℝ)).card ≤ 4 := by
  let S := d.primeFactors.filter fun p : ℕ => X ^ (1 / 10 : ℝ) ≤ (p : ℝ)
  have hprod_dvd : ∏ p ∈ S, p ∣ d :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd d)
  have hprod : (∏ p ∈ S, (p : ℝ)) ≤ (d : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hd hprod_dvd
  have hbase : 1 ≤ X ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow hX.le (by norm_num)
  change S.card ≤ 4
  by_contra! h
  have h5 : 5 ≤ S.card := by omega
  have hlow : (X ^ (1 / 10 : ℝ)) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans hbase)
      (fun _ hp => (mem_filter.mp hp).2)
  have hEq : (X ^ (1 / 10 : ℝ)) ^ (5 : ℕ) = X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X)]
    norm_num
  exact hD.not_ge (hEq ▸ (pow_le_pow_right₀ hbase h5).trans (hlow.trans hprod))

/-- At the large convolution scales, the square-root level in the prime variable alone
falls below even the quarter-power sieve level in the original variable. -/
theorem linear_prime_level_lt_sieve_level {X K ℓ : ℝ} (hX : 1 < X)
    (hKX : 3 * K ≤ X ^ (1 / 10 : ℝ)) (hℓ : X ^ (4 / 5 : ℝ) ≤ ℓ) :
    Real.sqrt (3 * K * X / ℓ) < X ^ (1 / 4 : ℝ) := by
  have hXp : 0 < X := zero_lt_one.trans hX
  have hℓp : 0 < ℓ := (Real.rpow_pos_of_pos hXp _).trans_le hℓ
  have hu : 3 * K * X / ℓ ≤ X ^ (3 / 10 : ℝ) := by
    apply (div_le_iff₀ hℓp).mpr
    calc
      _ ≤ X ^ (1 / 10 : ℝ) * X := mul_le_mul_of_nonneg_right hKX hXp.le
      _ = X ^ (3 / 10 : ℝ) * X ^ (4 / 5 : ℝ) := by
        calc
          _ = X ^ (1 / 10 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = X ^ (3 / 10 : ℝ) * X ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]
            congr 1
            norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (Real.rpow_nonneg hXp.le _)
  calc
    _ ≤ Real.sqrt (X ^ (3 / 10 : ℝ)) := Real.sqrt_le_sqrt hu
    _ = X ^ (3 / 20 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
      congr 1
      norm_num
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt hX (by norm_num)

end LeanLab.Teravainen2016.P06

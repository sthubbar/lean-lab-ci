import LeanLab.LPZ2007.Density637837GrahamArithmetic
import LeanLab.LPZ2007.GrahamLogEndpoint942

/-!
The von Mangoldt contribution to Graham 1978, Section 4.
The remaining estimate is on a sum over complementary divisors.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- Graham's von Mangoldt contribution has main term m times the logarithm of the cutoff and a uniform linear error. -/
theorem graham_vonMangoldt_main_term :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 < z → ∀ m : ℕ, z ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          (moebius d : ℝ) * Real.log (z / (d : ℝ))) * vonMangoldt n) -
        (m : ℝ) * Real.log z| ≤ C * (m : ℝ) := by
  obtain ⟨C, hC, h⟩ := graham_log_bilinear_upper_endpoint
  refine ⟨C, hC, fun z hz m hzm => ?_⟩
  have hm : (0 : ℝ) < m := by linarith
  have he := h m z hz hzm
  have hweight (n : ℕ) (hn : n ∈ Icc 2 m) :
      (∑ e ∈ n.divisors.filter (fun e => e ≤ m),
        (moebius e : ℝ) * Real.log ((m : ℝ) / (e : ℝ))) = vonMangoldt n := by
    simp only [← Nat.cast_le (α := ℝ)]
    rw [graham_log_cutoff_complement (mem_Icc.mp hn).1 hm]
    have he : n.divisors.filter (fun d ↦ (m : ℝ) < ((n / d : ℕ) : ℝ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact not_lt_of_ge (by exact_mod_cast (Nat.div_le_self n d).trans (mem_Icc.mp hn).2)
        (mem_filter.mp hd).2
    rw [he, sum_empty, add_zero]
  have hsum :
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          (moebius d : ℝ) * Real.log (z / (d : ℝ))) *
        (∑ e ∈ n.divisors.filter (fun e => e ≤ m),
          (moebius e : ℝ) * Real.log ((m : ℝ) / (e : ℝ)))) =
      ∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          (moebius d : ℝ) * Real.log (z / (d : ℝ))) * vonMangoldt n :=
    sum_congr rfl fun n hn => by rw [hweight n hn]
  rwa [hsum] at he

/-- CONDITIONAL on the uniform complementary-divisor remainder in Graham's large-product range. -/
theorem graham_bilinear_large_prod_of_complementary_tail
    (hrem : ∃ B : ℝ, 0 < B ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
      |(∑ k ∈ Ioc 0 m, ∑ d ∈ (Ioc 0 (m / k)).filter (fun d : ℕ => z2 < (d : ℝ)),
        (∑ e ∈ (d * k).divisors.filter (fun e : ℕ => (e : ℝ) ≤ z1),
          (moebius e : ℝ) * Real.log (z1 / (e : ℝ))) *
        (moebius d : ℝ) * Real.log ((d : ℝ) / z2))| ≤ B * (m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) -
        (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  obtain ⟨A, hA, hmain⟩ := graham_vonMangoldt_main_term
  obtain ⟨B, hB, hrem⟩ := hrem
  refine ⟨A + B, by linarith, ?_⟩
  intro z1 z2 hz1 hz12 m hzm hprod
  have hz2 : 1 < z2 := hz1.trans_le hz12
  let f (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
    (moebius d : ℝ) * Real.log (z1 / (d : ℝ))
  let R (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z2 < (n : ℝ)),
    (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z2))
  have hsplit :
      (∑ n ∈ Icc 2 m, f n *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) =
      (∑ n ∈ Icc 2 m, f n * vonMangoldt n) + ∑ n ∈ Icc 2 m, f n * R n := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [graham_log_cutoff_eq_vonMangoldt_add (mem_Icc.mp hn).1 (by linarith : 0 < z2), mul_add]
  change |(∑ n ∈ Icc 2 m, f n *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (moebius e : ℝ) * Real.log (z2 / (e : ℝ)))) - (m : ℝ) * Real.log z1| ≤ _
  rw [hsplit, add_sub_right_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hmain z1 hz1 m (hz12.trans hzm)) ?_)
  dsimp only [R]
  rw [graham_complementary_tail_sum_eq m hz2.le f]
  exact hrem z1 z2 hz1 hz12 m hzm hprod

/-- Graham's large-product error differs from the double complementary error by a linear error. -/
theorem graham_double_complementary_error :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ, z2 ≤ (m : ℝ) →
      let weight (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        (moebius d : ℝ) * Real.log (z / (d : ℝ))
      let tail (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z < (n : ℝ)),
        (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z))
      |((∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) - (m : ℝ) * Real.log z1) -
        ((∑ n ∈ Icc 2 m, tail z1 n * tail z2 n) - (m : ℝ) * Real.log ((m : ℝ) / z2))| ≤
        C * (m : ℝ) := by
  obtain ⟨A, hA, hmain⟩ := graham_vonMangoldt_main_term
  refine ⟨3 * A, by positivity, ?_⟩
  intro z1 z2 hz1 hz12 m hzm weight tail
  have hz2 : 1 < z2 := hz1.trans_le hz12
  have hm : (1 : ℝ) < m := hz2.trans_le hzm
  have hswitch (z : ℝ) (hz : 0 < z) {n : ℕ} (hn : n ∈ Icc 2 m) :
      weight z n = vonMangoldt n + tail z n :=
    graham_log_cutoff_eq_vonMangoldt_add (mem_Icc.mp hn).1 hz
  have hfull {n : ℕ} (hn : n ∈ Icc 2 m) : weight m n = vonMangoldt n := by
    rw [hswitch (m : ℝ) (by linarith) hn]
    have hfilter :
        n.divisors.filter (fun d : ℕ => (d : ℝ) * (m : ℝ) < (n : ℝ)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun d hd => ?_
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hn).2
      have hmd : (m : ℝ) ≤ d * (m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      exact not_lt_of_ge (hnm.trans hmd)
    simp [tail, hfilter]
  have hpoint {n : ℕ} (hn : n ∈ Icc 2 m) :
      weight z1 n * weight z2 n - tail z1 n * tail z2 n =
        weight z1 n * vonMangoldt n + weight z2 n * vonMangoldt n -
          vonMangoldt n * vonMangoldt n := by
    rw [hswitch z1 (by linarith) hn, hswitch z2 (by linarith) hn]
    ring
  have hsum :
      (∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) -
        (∑ n ∈ Icc 2 m, tail z1 n * tail z2 n) =
      (∑ n ∈ Icc 2 m, weight z1 n * vonMangoldt n) +
        (∑ n ∈ Icc 2 m, weight z2 n * vonMangoldt n) -
        (∑ n ∈ Icc 2 m, vonMangoldt n * vonMangoldt n) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ hn => hpoint hn
  have h1 :
      |(∑ n ∈ Icc 2 m, weight z1 n * vonMangoldt n) - (m : ℝ) * Real.log z1| ≤
        A * (m : ℝ) := hmain z1 hz1 m (hz12.trans hzm)
  have h2 :
      |(∑ n ∈ Icc 2 m, weight z2 n * vonMangoldt n) - (m : ℝ) * Real.log z2| ≤
        A * (m : ℝ) := hmain z2 hz2 m hzm
  have h3 :
      |(∑ n ∈ Icc 2 m, vonMangoldt n * vonMangoldt n) - (m : ℝ) * Real.log m| ≤
        A * (m : ℝ) := by
    have hm' :
        |(∑ n ∈ Icc 2 m, weight (m : ℝ) n * vonMangoldt n) - (m : ℝ) * Real.log m| ≤
          A * (m : ℝ) := hmain (m : ℝ) hm m le_rfl
    rwa [sum_congr rfl fun _ hn => by rw [hfull hn]] at hm'
  rw [Real.log_div (by linarith : (m : ℝ) ≠ 0) (by linarith : z2 ≠ 0)]
  rw [show
    ((∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) - (m : ℝ) * Real.log z1) -
      ((∑ n ∈ Icc 2 m, tail z1 n * tail z2 n) -
        (m : ℝ) * (Real.log m - Real.log z2)) =
    ((∑ n ∈ Icc 2 m, weight z1 n * vonMangoldt n) - (m : ℝ) * Real.log z1) +
      ((∑ n ∈ Icc 2 m, weight z2 n * vonMangoldt n) - (m : ℝ) * Real.log z2) -
      ((∑ n ∈ Icc 2 m, vonMangoldt n * vonMangoldt n) - (m : ℝ) * Real.log m) by
    linear_combination hsum]
  refine (abs_sub _ _).trans ?_
  linarith [abs_add_le
    ((∑ n ∈ Icc 2 m, weight z1 n * vonMangoldt n) - (m : ℝ) * Real.log z1)
    ((∑ n ∈ Icc 2 m, weight z2 n * vonMangoldt n) - (m : ℝ) * Real.log z2)]

/-- Graham's bilinear estimate for cutoffs that are at least a fixed fraction of the limit. -/
theorem graham_bilinear_proportional_cutoffs {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) ≤ K * z1 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2),
            (moebius d : ℝ) * Real.log (z2 / (d : ℝ)))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  obtain ⟨A, hA, herr⟩ := graham_double_complementary_error
  have hlogK := Real.log_nonneg hK
  refine ⟨A + (K * Real.log K) ^ 2 + Real.log K, by positivity, ?_⟩
  intro z1 z2 hz1 hz12 m hzm hzK
  let weight (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
    (moebius d : ℝ) * Real.log (z / (d : ℝ))
  let tail (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) * z < (n : ℝ)),
    (moebius (n / d) : ℝ) * Real.log ((n : ℝ) / ((d : ℝ) * z))
  have hz10 := zero_lt_one.trans hz1
  have hz2 := hz1.trans_le hz12
  have hz20 := zero_lt_one.trans hz2
  have htail {z : ℝ} (hz : 0 < z) (hzmK : (m : ℝ) ≤ K * z)
      {n : ℕ} (hn : n ∈ Icc 2 m) : |tail z n| ≤ K * Real.log K := by
    let V := n.divisors.filter (fun d : ℕ => (d : ℝ) * z < (n : ℝ))
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hn).2
    have hV : V ⊆ Ioc 0 ⌊K⌋₊ := by
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      have hdK : (d : ℝ) ≤ K :=
        le_of_mul_le_mul_right ((mem_filter.mp hd).2.le.trans (hnm.trans hzmK)) hz
      exact mem_Ioc.mpr ⟨hd0, (Nat.le_floor_iff (zero_le_one.trans hK)).mpr hdK⟩
    have hcard : (V.card : ℝ) ≤ K := by
      have h := card_le_card hV
      rw [Nat.card_Ioc, Nat.sub_zero] at h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le (zero_le_one.trans hK))
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ V, Real.log K := by
        apply sum_le_sum
        intro d hd
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hd).1
        have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
        have hdz0 := mul_pos hd0 hz
        have hsmall : (1 : ℝ) ≤ (n : ℝ) / ((d : ℝ) * z) :=
          (one_le_div hdz0).mpr (mem_filter.mp hd).2.le
        have hlarge : (n : ℝ) / ((d : ℝ) * z) ≤ K := by
          apply (div_le_iff₀ hdz0).mpr
          have hzd : z ≤ d * z := by simpa using mul_le_mul_of_nonneg_right hd1 hz.le
          exact (hnm.trans hzmK).trans (mul_le_mul_of_nonneg_left hzd (zero_le_one.trans hK))
        have hmu : |(moebius (n / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n / d)
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg hsmall)]
        simpa only [one_mul] using mul_le_mul hmu
          (Real.log_le_log (zero_lt_one.trans_le hsmall) hlarge) (Real.log_nonneg hsmall) zero_le_one
      _ ≤ K * Real.log K := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hlogK
  have htail₂ : (m : ℝ) ≤ K * z2 :=
    hzK.trans (mul_le_mul_of_nonneg_left hz12 (zero_le_one.trans hK))
  have hsum : |∑ n ∈ Icc 2 m, tail z1 n * tail z2 n| ≤ (K * Real.log K) ^ 2 * (m : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc 2 m, (K * Real.log K) ^ 2 := by
        apply sum_le_sum
        intro n hn
        rw [abs_mul, pow_two]
        exact mul_le_mul (htail hz10 hzK hn) (htail hz20 htail₂ hn) (abs_nonneg _) (by positivity)
      _ ≤ (K * Real.log K) ^ 2 * (m : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [Nat.card_Icc]
        exact_mod_cast (show m + 1 - 2 ≤ m by omega)
  have hlog :
      |(m : ℝ) * Real.log ((m : ℝ) / z2)| ≤ Real.log K * (m : ℝ) := by
    have hone : (1 : ℝ) ≤ (m : ℝ) / z2 := (one_le_div hz20).mpr hzm
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg hone)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (zero_lt_one.trans_le hone) ((div_le_iff₀ hz20).mpr htail₂)) (Nat.cast_nonneg _)
  have hmain := herr z1 z2 hz1 hz12 m hzm
  change |((∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) - (m : ℝ) * Real.log z1) -
    ((∑ n ∈ Icc 2 m, tail z1 n * tail z2 n) - (m : ℝ) * Real.log ((m : ℝ) / z2))| ≤ _ at hmain
  change |(∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) - (m : ℝ) * Real.log z1| ≤ _
  have htri := abs_sub_le
    ((∑ n ∈ Icc 2 m, weight z1 n * weight z2 n) - (m : ℝ) * Real.log z1)
    ((∑ n ∈ Icc 2 m, tail z1 n * tail z2 n) - (m : ℝ) * Real.log ((m : ℝ) / z2)) (0 : ℝ)
  simp only [sub_zero] at htri
  linarith [abs_sub (∑ n ∈ Icc 2 m, tail z1 n * tail z2 n)
    ((m : ℝ) * Real.log ((m : ℝ) / z2))]

end LeanLab.LPZ2007.SplitDensity837

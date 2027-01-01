import LeanLab.Xi2012.AnalyticStatements
import LeanLab.PNTPort.Gallagher.Basic

open Finset

namespace LeanLab.Xi2012.NatEncoding

/-- Page 7 Lemma 5 equation 16 with U at least 1. -/
def Lemma5SecondOneAt (c : ℝ) : Prop :=
  0 < c → ∃ C : ℝ, 0 ≤ C ∧ ∃ x₀ : ℕ, 3 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
    ∀ (α : ℝ) (a q : ℕ), PrintedApproximation x c α a q →
    ∀ U N : ℝ, 1 ≤ U → 0 < N → ∀ θ : ℝ, θ ∈ Set.Icc 0 1 →
      (∑ n ∈ Icc 1 ⌊N⌋₊, clippedReciprocal (U / n) (α * n + θ)) ≤
        C * (N + U / q + q) * Real.log (2 * q * U)

/-- CONDITIONAL on c positive. Page 7 Lemma 5 equation 16 fails even with U at least 1. -/
theorem not_Lemma5SecondOneAt {c : ℝ} (hc : 0 < c) : ¬ Lemma5SecondOneAt c := by
  intro h
  obtain ⟨C, hC, x₀, hx₀, hbound⟩ := h hc
  have hQ : 0 < minorScale x₀ c := by
    have hx : (1 : ℝ) < x₀ := by exact_mod_cast (show 1 < x₀ by omega)
    have hlog : 0 < Real.log x₀ := Real.log_pos hx
    unfold minorScale
    positivity
  have hb (q : ℕ) (hq : 1 ≤ q) :
      (q : ℝ) ^ 2 ≤ C * (1 + 2 * q) * Real.log (2 * (q : ℝ) ^ 3) := by
    have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpos : 0 < (q : ℝ) := by linarith
    have happ : PrintedApproximation x₀ c (1 / (q : ℝ)) 1 q := by
      refine ⟨hq, by simp, ?_⟩
      simp only [Nat.cast_one, sub_self, abs_zero]
      positivity
    have ht : (1 - 1 / (q : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> (field_simp; nlinarith)
    have hh := hbound x₀ le_rfl (1 / (q : ℝ)) 1 q happ ((q : ℝ) ^ 2) 1
      (by nlinarith) (by norm_num) (1 - 1 / (q : ℝ)) ht
    have hphase : (1 / (q : ℝ)) * (1 : ℕ) + (1 - 1 / (q : ℝ)) = 1 := by ring
    norm_num [clippedReciprocal, LeanLab.PNTPort.LargeSieve.dist0, hphase] at hh
    convert hh using 1 <;> field_simp <;> ring
  obtain ⟨n, hn⟩ := exists_nat_gt (100 * (C + 1))
  have hnreal : (100 * (C + 1) : ℝ) < n := hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1nat : 1 ≤ n := by exact_mod_cast hn1
  have hqnat : 1 ≤ n ^ 2 := one_le_pow₀ hn1nat
  have h := hb (n ^ 2) hqnat
  push_cast at h
  have hnlog : Real.log (n : ℝ) ≤ n := Real.log_le_self (by positivity)
  have htwo : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  have hlog : Real.log (2 * ((n : ℝ) ^ 2) ^ 3) ≤ 2 + 6 * n := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
    linarith
  have hfactor : 0 ≤ C * (1 + 2 * (n : ℝ) ^ 2) := by positivity
  have hupper := mul_le_mul_of_nonneg_left hlog hfactor
  nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg ((n : ℝ) ^ 2),
    mul_nonneg hC (sq_nonneg ((n : ℝ) - 1)),
    mul_nonneg hC (sq_nonneg ((n : ℝ) ^ 2))]

/-- CONDITIONAL on c positive. Page 7 Lemma 5 equation 15 with the printed approximation range. -/
theorem not_Lemma5FirstAt {c : ℝ} (hc : 0 < c) : ¬ Lemma5FirstAt c := by
  intro h
  obtain ⟨C, hC, x₀, hx₀, hbound⟩ := h hc
  have hQ : 0 < minorScale x₀ c := by
    have hx : (1 : ℝ) < x₀ := by exact_mod_cast (show 1 < x₀ by omega)
    have hlog : 0 < Real.log x₀ := Real.log_pos hx
    unfold minorScale
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (C + 1))
  let r : ℕ := ⌈minorScale x₀ c⌉₊ + 1
  let q : ℕ := r * (k + 1) + 1
  have hr : 0 < r := by dsimp [r]; omega
  have hqr : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr
  have hQle : minorScale x₀ c ≤ (r : ℝ) := by
    have := Nat.le_ceil (minorScale x₀ c)
    dsimp [r]
    push_cast
    linarith
  have hcop : Nat.Coprime (k + 1) q := by
    dsimp [q]
    rw [Nat.coprime_mul_right_add_right]
    simp
  have happ : PrintedApproximation x₀ c (1 / (r : ℝ)) (k + 1) q := by
    refine ⟨by dsimp [q]; omega, hcop, ?_⟩
    have hdiff : (1 : ℝ) / r - ((k + 1 : ℕ) : ℝ) / q = 1 / ((r : ℝ) * q) := by
      dsimp [q]
      push_cast
      field_simp
      <;> ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hQle hqr.le)
  have hsum := hbound x₀ le_rfl (1 / (r : ℝ)) (k + 1) q happ ((q : ℝ) ^ 2)
      ((r * k : ℕ) : ℝ) (by positivity) (by
        have hkpos : 0 < k := by
          have : (0 : ℝ) < k := by nlinarith
          exact_mod_cast this
        exact_mod_cast (Nat.mul_pos hr hkpos)) 0 (by norm_num)
  have hsub : (Icc 1 k).image (fun j => r * j) ⊆ Icc 1 (r * k) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul_left r hjk⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ clippedReciprocal ((q : ℝ) ^ 2) ((1 / (r : ℝ)) * n + 0) := by
    intro n
    unfold clippedReciprocal
    split_ifs
    · positivity
    · apply le_min
      · positivity
      · exact div_nonneg (by norm_num) (LeanLab.PNTPort.LargeSieve.dist0_nonneg _)
  have hboundSum : (∑ n ∈ (Icc 1 k).image (fun j => r * j),
      clippedReciprocal ((q : ℝ) ^ 2) ((1 / (r : ℝ)) * n + 0)) ≤
      ∑ n ∈ Icc 1 (r * k), clippedReciprocal ((q : ℝ) ^ 2) ((1 / (r : ℝ)) * n + 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; apply hnonneg)
  have himage : (∑ n ∈ (Icc 1 k).image (fun j => r * j),
      clippedReciprocal ((q : ℝ) ^ 2) ((1 / (r : ℝ)) * n + 0)) = (k : ℝ) * (q : ℝ) ^ 2 := by
    rw [Finset.sum_image]
    · simp [clippedReciprocal, LeanLab.PNTPort.LargeSieve.dist0]
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_left hr hab
  rw [himage] at hboundSum
  simp only [Nat.floor_natCast] at hsum
  have hNq : ((r * k : ℕ) : ℝ) ≤ q := by
    dsimp [q]
    push_cast
    nlinarith
  have hA : 1 + ((r * k : ℕ) : ℝ) / q ≤ 2 := by
    have := (div_le_one hqr).2 hNq
    linarith
  have hAnonneg : 0 ≤ 1 + ((r * k : ℕ) : ℝ) / q := by positivity
  have hlog := Real.log_le_self hqr.le
  have hB : (q : ℝ) ^ 2 + q * Real.log q ≤ 2 * (q : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog hqr.le
    nlinarith
  have hBnonneg : 0 ≤ 2 * (q : ℝ) ^ 2 := by positivity
  have hupper1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hC hAnonneg)
  have hupper2 := mul_le_mul_of_nonneg_left hA (mul_nonneg hC hBnonneg)
  have hsq : 0 < (q : ℝ) ^ 2 := by positivity
  nlinarith [mul_pos (show 0 < (k : ℝ) - 4 * C by linarith) hsq]


/-- Page 6, the trivial bound for the unweighted exponential sum. -/
theorem norm_unweightedSum_le_card (X : Finset ℕ) (α : ℝ) :
    ‖unweightedSum X α‖ ≤ (X.card : ℝ) := by
  unfold unweightedSum
  calc
    ‖∑ n ∈ X, fourierPhase α n‖ ≤ ∑ n ∈ X, ‖fourierPhase α n‖ := norm_sum_le _ _
    _ = (X.card : ℝ) := by simp [norm_fourierPhase]

/-- CONDITIONAL on positive distance from alpha to an integer. Page 6 reciprocal bound. -/
theorem norm_unweightedSum_le_inv_dist (x : ℕ) (α : ℝ)
    (hα : 0 < LeanLab.PNTPort.LargeSieve.dist0 α) :
    ‖unweightedSum (Icc 1 x) α‖ ≤
      1 / (2 * LeanLab.PNTPort.LargeSieve.dist0 α) := by
  have hset : Icc 1 x = Ico 1 (x + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  have hphase (j : ℕ) : fourierPhase α (1 + j) =
      LeanLab.PNTPort.LargeSieve.e α * LeanLab.PNTPort.LargeSieve.e ((j : ℝ) * α) := by
    unfold fourierPhase LeanLab.PNTPort.LargeSieve.e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold unweightedSum
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp_rw [hphase, ← Finset.mul_sum]
  rw [norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul]
  exact LeanLab.PNTPort.LargeSieve.norm_geom_le x hα

/-- Page 6, the full clipped reciprocal bound for the exponential sum. -/
theorem norm_unweightedSum_le_clipped (x : ℕ) (α : ℝ) :
    ‖unweightedSum (Icc 1 x) α‖ ≤ clippedReciprocal x α := by
  have hcard : ‖unweightedSum (Icc 1 x) α‖ ≤ (x : ℝ) := by
    simpa using norm_unweightedSum_le_card (Icc 1 x) α
  unfold clippedReciprocal
  split_ifs with hz
  · exact hcard
  · apply le_min hcard
    have hpos : 0 < LeanLab.PNTPort.LargeSieve.dist0 α :=
      lt_of_le_of_ne (LeanLab.PNTPort.LargeSieve.dist0_nonneg α) (Ne.symm hz)
    refine (norm_unweightedSum_le_inv_dist x α hpos).trans ?_
    apply one_div_le_one_div_of_le hpos
    nlinarith

/-- CONDITIONAL on n at most x. Page 6 positive pair count. -/
theorem card_positive_pairs (x n : ℕ) (hn : n ≤ x) :
    (((Icc 1 x) ×ˢ (Icc 1 x)).filter (fun p => p.1 + p.2 = n)).card = n - 1 := by
  have hset : ((Icc 1 x) ×ˢ (Icc 1 x)).filter (fun p => p.1 + p.2 = n) =
      (Icc 1 (n - 1)).image (fun a => (a, n - a)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hax⟩, ⟨hb, hbx⟩⟩, hab⟩
      exact ⟨a, ⟨ha, by omega⟩, rfl, by omega⟩
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl, rfl⟩
      refine ⟨⟨⟨hj1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  rw [hset, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    omega
  · intro a b h
    exact congrArg Prod.fst h

/-- Page 6, the pair-count replacement has a quadratic generic error. -/
theorem page6_pair_replacement_gap (k : ℕ) :
    2 * k ^ 2 ≤ ∑ n ∈ (Icc 1 (2 * k)).filter Even, (4 * k - (n - 1)) := by
  have hcard : ((Icc 1 (2 * k)).filter Even).card = k := by
    rw [LeanLab.Xi2012.card_even_Icc]
    omega
  calc
    2 * k ^ 2 = ∑ _n ∈ (Icc 1 (2 * k)).filter Even, 2 * k := by
      simp [hcard]
      ring
    _ ≤ ∑ n ∈ (Icc 1 (2 * k)).filter Even, (4 * k - (n - 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnle : n ≤ 2 * k := (mem_Icc.mp (mem_filter.mp hn).1).2
      omega

/-- CONDITIONAL on every element of E being at most x. Page 6 exact weighted count. -/
theorem page6_pair_weight_identity (x q : ℕ) (E : Finset ℕ)
    (hE : ∀ n ∈ E, n ≤ x) :
    (∑ n ∈ E, ∑ _p ∈ ((Icc 1 x) ×ˢ (Icc 1 x)).filter
      (fun p => p.1 + p.2 = n), ramanujanSum q n) =
      ∑ n ∈ E, ((n - 1 : ℕ) : ℂ) * ramanujanSum q n := by
  apply Finset.sum_congr rfl
  intro n hn
  simp [card_positive_pairs x n (hE n hn)]

/-- CONDITIONAL on every element of E being at most x. Page 6 exact pair replacement error. -/
theorem page6_weight_replacement_exact (x q : ℕ) (E : Finset ℕ)
    (hE : ∀ n ∈ E, n ≤ x) :
    (∑ n ∈ E, ∑ _p ∈ ((Icc 1 x) ×ˢ (Icc 1 x)).filter
      (fun p => p.1 + p.2 = n), ramanujanSum q n) -
      (x : ℂ) * (∑ n ∈ E, ramanujanSum q n) =
    ∑ n ∈ E, (((n - 1 : ℕ) : ℂ) - (x : ℂ)) * ramanujanSum q n := by
  rw [page6_pair_weight_identity x q E hE, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Page 6, an arbitrary even test set gives quadratic error at modulus one. -/
theorem page6_modulus_one_error (k : ℕ) :
    (2 * (k : ℝ) ^ 2) ≤
      ‖(∑ n ∈ (Icc 1 (2 * k)).filter Even,
          ∑ _p ∈ ((Icc 1 (4 * k)) ×ˢ (Icc 1 (4 * k))).filter
            (fun p => p.1 + p.2 = n), ramanujanSum 1 n) -
        ((4 * k : ℕ) : ℂ) *
          (∑ n ∈ (Icc 1 (2 * k)).filter Even, ramanujanSum 1 n)‖ := by
  let E := (Icc 1 (2 * k)).filter Even
  have hE : ∀ n ∈ E, n ≤ 4 * k := by
    intro n hn
    have := (mem_Icc.mp (mem_filter.mp hn).1).2
    omega
  rw [page6_weight_replacement_exact (4 * k) 1 E hE]
  have hterms : (∑ n ∈ E, (((n - 1 : ℕ) : ℂ) - ((4 * k : ℕ) : ℂ)) * ramanujanSum 1 n) =
      -((∑ n ∈ E, (4 * k - (n - 1) : ℕ) : ℕ) : ℂ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hle : n - 1 ≤ 4 * k := by
      have := hE n hn
      omega
    simp [ramanujanSum, fourierPhase, Nat.cast_sub hle]
    <;> ring
  rw [hterms, norm_neg, Complex.norm_natCast]
  have hgap := page6_pair_replacement_gap k
  exact_mod_cast hgap

/-- Page 6, orthogonality for the positive and negative Fourier phases. -/
theorem integral_fourierPhase_pair (m n : ℕ) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2), fourierPhase β m * fourierPhase (-β) n =
      if m = n then 1 else 0 := by
  have heq (β : ℝ) : fourierPhase β m * fourierPhase (-β) n =
      LeanLab.PNTPort.LargeSieve.e (((m : ℤ) - (n : ℤ) : ℤ) * β) := by
    unfold fourierPhase LeanLab.PNTPort.LargeSieve.e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  rw [LeanLab.PNTPort.Gallagher.integral_e_int]
  by_cases h : m = n <;> simp [h, sub_eq_zero, Int.ofNat_inj]

/-- Page 6, orthogonality turns the integral into an exact positive-pair count. -/
theorem integral_unweighted_pair_count (x n : ℕ) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2),
      unweightedSum (Icc 1 x) β ^ 2 * fourierPhase (-β) n =
    ((((Icc 1 x) ×ˢ (Icc 1 x)).filter (fun p => p.1 + p.2 = n)).card : ℂ) := by
  have hadd (β : ℝ) (a b : ℕ) : fourierPhase β a * fourierPhase β b =
      fourierPhase β (a + b) := by
    unfold fourierPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp (β : ℝ) : unweightedSum (Icc 1 x) β ^ 2 * fourierPhase (-β) n =
      ∑ p ∈ (Icc 1 x) ×ˢ (Icc 1 x),
        fourierPhase β (p.1 + p.2) * fourierPhase (-β) n := by
    rw [Finset.sum_product]
    unfold unweightedSum
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hadd]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_fourierPhase_pair]
    rw [← Finset.sum_filter]
    simp
  · intro p hp
    apply Continuous.intervalIntegrable
    unfold fourierPhase
    fun_prop

/-- CONDITIONAL on every element of E being at most x. Page 6 modulus-one integral. -/
theorem integral_unweighted_exception_sum (x : ℕ) (E : Finset ℕ)
    (hE : ∀ n ∈ E, n ≤ x) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2),
      unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-β) =
    ∑ n ∈ E, ((n - 1 : ℕ) : ℂ) := by
  have hexp (β : ℝ) : unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-β) =
      ∑ n ∈ E, unweightedSum (Icc 1 x) β ^ 2 * fourierPhase (-β) n := by
    unfold unweightedSum
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [integral_unweighted_pair_count, card_positive_pairs x n (hE n hn)]
  · intro n hn
    apply Continuous.intervalIntegrable
    unfold unweightedSum fourierPhase
    fun_prop

/-- Page 6, the modulus-one integral has quadratic replacement error on a test set. -/
theorem page6_integral_modulus_one_error (k : ℕ) :
    (2 * (k : ℝ) ^ 2) ≤
      ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
          unweightedSum (Icc 1 (4 * k)) β ^ 2 *
            unweightedSum ((Icc 1 (2 * k)).filter Even) (-β)) -
        ((4 * k : ℕ) : ℂ) * (((Icc 1 (2 * k)).filter Even).card : ℂ)‖ := by
  let E := (Icc 1 (2 * k)).filter Even
  have hE : ∀ n ∈ E, n ≤ 4 * k := by
    intro n hn
    have := (mem_Icc.mp (mem_filter.mp hn).1).2
    omega
  rw [integral_unweighted_exception_sum (4 * k) E hE]
  have h := page6_modulus_one_error k
  change (2 * (k : ℝ) ^ 2) ≤ ‖(∑ n ∈ E,
      ∑ _p ∈ ((Icc 1 (4 * k)) ×ˢ (Icc 1 (4 * k))).filter
        (fun p => p.1 + p.2 = n), ramanujanSum 1 n) -
      ((4 * k : ℕ) : ℂ) * (∑ n ∈ E, ramanujanSum 1 n)‖ at h
  rw [page6_pair_weight_identity (4 * k) 1 E hE] at h
  simpa [ramanujanSum, fourierPhase] using h

/-- Page 6, no uniform linear error holds for all the even test sets. -/
theorem page6_no_uniform_linear_error :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
          unweightedSum (Icc 1 (4 * k)) β ^ 2 *
            unweightedSum ((Icc 1 (2 * k)).filter Even) (-β)) -
        ((4 * k : ℕ) : ℂ) * (((Icc 1 (2 * k)).filter Even).card : ℂ)‖ ≤
        C * (4 * k : ℕ) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |C| + 1)
  have hkpos : (0 : ℝ) < k := by nlinarith [abs_nonneg C]
  have hkdiff : 0 < (k : ℝ) - 2 * C := by nlinarith [le_abs_self C]
  have hlo := page6_integral_modulus_one_error k
  have hhi := hC k
  push_cast at hlo hhi
  nlinarith [mul_pos hkdiff hkpos]

/-- CONDITIONAL on every element of E being at most x. Page 6 shifted integral. -/
theorem integral_shifted_exception_sum (x a q : ℕ) (E : Finset ℕ)
    (hE : ∀ n ∈ E, n ≤ x) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2),
      unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-((a : ℝ) / q + β)) =
    ∑ n ∈ E, ((n - 1 : ℕ) : ℂ) * fourierPhase (-((a : ℝ) / q)) n := by
  have hadd (β : ℝ) (n : ℕ) : fourierPhase (-((a : ℝ) / q + β)) n =
      fourierPhase (-((a : ℝ) / q)) n * fourierPhase (-β) n := by
    unfold fourierPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp (β : ℝ) :
      unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-((a : ℝ) / q + β)) =
      ∑ n ∈ E, fourierPhase (-((a : ℝ) / q)) n *
        (unweightedSum (Icc 1 x) β ^ 2 * fourierPhase (-β) n) := by
    unfold unweightedSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hadd]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul, integral_unweighted_pair_count,
      card_positive_pairs x n (hE n hn)]
    ring
  · intro n hn
    apply Continuous.intervalIntegrable
    unfold unweightedSum fourierPhase
    fun_prop

/-- CONDITIONAL on q positive. Page 6 negative reduced-residue phase sum. -/
theorem negative_reduced_phase_sum (q n : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      fourierPhase (-((a : ℝ) / q)) n = ramanujanSum q n := by
  have hphase (a : ℕ) : fourierPhase (-((a : ℝ) / q)) n =
      (starRingEnd ℂ) (fourierPhase ((n : ℝ) / q) a) := by
    unfold fourierPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  by_cases hq1 : q = 1
  · subst q
    have h1 : fourierPhase (-(1 : ℝ)) n = 1 := by
      have heq : fourierPhase (-(1 : ℝ)) n =
          LeanLab.PNTPort.LargeSieve.e ((-(n : ℤ) : ℤ) : ℝ) := by
        unfold fourierPhase LeanLab.PNTPort.LargeSieve.e
        congr 1
        push_cast
        ring
      rw [heq, LeanLab.PNTPort.LargeSieve.e_int]
    have hz : fourierPhase (n : ℝ) 0 = 1 := by simp [fourierPhase]
    simp [ramanujanSum, h1, hz]
  · have hset : (Icc 1 q).filter (fun a => Nat.Coprime a q) =
        (range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨ha, haq⟩, hc⟩
        have hne : a ≠ q := by
          intro heq
          subst a
          exact hq1 ((Nat.coprime_self q).mp hc)
        exact ⟨by omega, hc⟩
      · rintro ⟨haq, hc⟩
        have hne : a ≠ 0 := by
          intro heq
          subst a
          exact hq1 ((Nat.coprime_zero_left q).mp hc)
        exact ⟨⟨by omega, by omega⟩, hc⟩
    rw [hset]
    simp_rw [hphase]
    rw [← map_sum]
    change (starRingEnd ℂ) (ramanujanSum q n) = ramanujanSum q n
    rw [ramanujanSum_eq_arithmetic hq n]
    simp

/-- CONDITIONAL on q positive and every element of E being at most x. Page 6 reduced-arc integral. -/
theorem integral_reduced_exception_sum (x q : ℕ) (E : Finset ℕ)
    (hq : 1 ≤ q) (hE : ∀ n ∈ E, n ≤ x) :
    (∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-((a : ℝ) / q + β))) =
    ∑ n ∈ E, ((n - 1 : ℕ) : ℂ) * ramanujanSum q n := by
  simp_rw [integral_shifted_exception_sum x _ q E hE]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.mul_sum, negative_reduced_phase_sum q n hq]

/-- CONDITIONAL on q positive and every element of E being at most x. Page 6 exact reduced-arc error. -/
theorem integral_reduced_replacement_exact (x q : ℕ) (E : Finset ℕ)
    (hq : 1 ≤ q) (hE : ∀ n ∈ E, n ≤ x) :
    (∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        unweightedSum (Icc 1 x) β ^ 2 * unweightedSum E (-((a : ℝ) / q + β))) -
      (x : ℂ) * (∑ n ∈ E, ramanujanSum q n) =
    ∑ n ∈ E, (((n - 1 : ℕ) : ℂ) - (x : ℂ)) * ramanujanSum q n := by
  rw [integral_reduced_exception_sum x q E hq hE, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

end LeanLab.Xi2012.NatEncoding

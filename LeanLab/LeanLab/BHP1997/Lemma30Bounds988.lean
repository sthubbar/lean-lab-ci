/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import Mathlib

namespace LeanLab.BHP1997.Lemma30

/-- Page 45, display 5.6, the nonprincipal case. A bound for the product at the
cutoff height controls the entire weighted height range. -/
theorem case0_weighted_bound {q Y U T F K : ℝ}
    (hq : 0 ≤ q) (hY : 0 ≤ Y) (hU : 0 < U) (hT : 0 ≤ T)
    (hqU : q ≤ U) (hYU : Y ≤ U ^ 2) (hK : 0 ≤ K)
    (hbase : q * U * (q * U + F ^ 2) ≤ K ^ 2) :
    Real.sqrt (q * T + F ^ 2) *
      Real.sqrt (q * (T + U) + q ^ 3 / U + q * Y ^ 2 / U ^ 3) /
        (U ^ 2 + T ^ 2) ≤ 2 * K / U ^ 2 := by
  let W := max 1 (T / U)
  have hW : 1 ≤ W := le_max_left _ _
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hTU : T ≤ W * U := (div_le_iff₀ hU).mp (le_max_right _ _)
  have hqT : 0 ≤ q * T + F ^ 2 := by positivity
  have hU2 : 0 < U ^ 2 := pow_pos hU 2
  have hU3 : 0 < U ^ 3 := pow_pos hU 3
  have hF : q * T + F ^ 2 ≤ W * (q * U + F ^ 2) := by
    calc q * T + F ^ 2 ≤ q * (W * U) + W * F ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hTU hq)
            (le_mul_of_one_le_left (sq_nonneg F) hW)
      _ = W * (q * U + F ^ 2) := by ring
  have hq3 : q ^ 3 / U ≤ q * U := by
    apply (div_le_iff₀ hU).mpr
    calc q ^ 3 = q * q ^ 2 := by ring
      _ ≤ q * U ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqU 2) hq
      _ = q * U * U := by ring
  have hY2 : q * Y ^ 2 / U ^ 3 ≤ q * U := by
    apply (div_le_iff₀ hU3).mpr
    calc q * Y ^ 2 ≤ q * (U ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hYU 2) hq
      _ = q * U * U ^ 3 := by ring
  have hR : q * (T + U) + q ^ 3 / U + q * Y ^ 2 / U ^ 3 ≤ 4 * W * (q * U) := by
    have hT' := mul_le_mul_of_nonneg_left hTU hq
    have hU' := le_mul_of_one_le_left (mul_nonneg hq hU.le) hW
    nlinarith only [hT', hU', hq3, hY2]
  have hprod : (q * T + F ^ 2) * (q * (T + U) + q ^ 3 / U + q * Y ^ 2 / U ^ 3)
      ≤ (2 * W * K) ^ 2 := by
    calc _ ≤ (W * (q * U + F ^ 2)) * (4 * W * (q * U)) :=
          mul_le_mul hF hR (by positivity) (by positivity)
      _ = (4 * W ^ 2) * (q * U * (q * U + F ^ 2)) := by ring
      _ ≤ (4 * W ^ 2) * K ^ 2 := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = (2 * W * K) ^ 2 := by ring
  have hweight : W * U ^ 2 ≤ U ^ 2 + T ^ 2 := by
    by_cases hle : T ≤ U
    · have ht : T / U ≤ 1 := (div_le_one hU).mpr hle
      simpa [W, max_eq_left ht] using (le_add_of_nonneg_right (sq_nonneg T) :
        U ^ 2 ≤ U ^ 2 + T ^ 2)
    · have ht : 1 ≤ T / U := (le_div_iff₀ hU).mpr (by linarith)
      rw [show W = T / U by exact max_eq_right ht]
      calc T / U * U ^ 2 = T * U := by field_simp
        _ ≤ T ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hle) hT]
        _ ≤ U ^ 2 + T ^ 2 := le_add_of_nonneg_left hU2.le
  rw [← Real.sqrt_mul hqT, div_le_div_iff₀ (by positivity) hU2]
  have hprod_sqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * W * K)] at hprod_sqrt
  calc _ ≤ (2 * W * K) * U ^ 2 := mul_le_mul_of_nonneg_right hprod_sqrt hU2.le
    _ = (2 * K) * (W * U ^ 2) := by ring
    _ ≤ (2 * K) * (U ^ 2 + T ^ 2) := mul_le_mul_of_nonneg_left hweight (by positivity)

/-- Pages 44 and 49. The divisor truncation uses the scale of x while the
coefficient cutoff uses the scale of Y. Their product retains a power saving. -/
theorem lemma34_grouped_length_sq {x Y ε θ N D : ℝ}
    (hx : 1 ≤ x) (hY : Y = x ^ (11 / 20 + ε)) (hε : 0 ≤ ε)
    (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hNle : N ≤ Y ^ (1 / 2 + θ / 4 - 2 * ε)) (hDle : D ≤ x ^ (ε / 2)) :
    (N * D) ^ 2 ≤ Y ^ (1 + θ / 2 - 2 * ε) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hY0 : 0 < Y := hY ▸ Real.rpow_pos_of_pos hx0 _
  have hcut : D ≤ Y ^ ε := by
    rw [hY, ← Real.rpow_mul hx0.le]
    exact hDle.trans (Real.rpow_le_rpow_of_exponent_le hx
      (by nlinarith only [hε, sq_nonneg ε]))
  have hprod : N * D ≤ Y ^ (1 / 2 + θ / 4 - ε) := by
    calc N * D ≤ Y ^ (1 / 2 + θ / 4 - 2 * ε) * Y ^ ε :=
          mul_le_mul hNle hcut hD (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (1 / 2 + θ / 4 - ε) := by rw [← Real.rpow_add hY0]; congr 1; ring
  calc (N * D) ^ 2 ≤ (Y ^ (1 / 2 + θ / 4 - ε)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hN hD) hprod 2
    _ = Y ^ (1 + θ / 2 - 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        push_cast
        congr 1; ring

/-- Page 45, nonprincipal case before display 5.7. A factor of four in the
lower bound for Q accounts for the integer floor in the laboratory setup. -/
theorem case0_base_scale {Y Q θ ε F : ℝ} (hY : 1 ≤ Y) (hεθ : ε ≤ θ)
    (hQ : Y ^ (θ / 2) / 4 ≤ Q) (hF : F ^ 2 ≤ Y ^ (1 + θ / 2 - ε)) :
    Y / Q * (Y / Q + F ^ 2) ≤ (5 * Y ^ (1 - ε / 2)) ^ 2 := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hscale : 0 < Y ^ (θ / 2) := Real.rpow_pos_of_pos hY0 _
  have hQ0 : 0 < Q := (by positivity : 0 < Y ^ (θ / 2) / 4).trans_le hQ
  have hquot : Y / Q ≤ 4 * Y ^ (1 - θ / 2) := by
    calc Y / Q ≤ Y / (Y ^ (θ / 2) / 4) :=
          div_le_div_of_nonneg_left hY0.le (by positivity) hQ
      _ = 4 * Y ^ (1 - θ / 2) := by
          rw [Real.rpow_sub hY0, Real.rpow_one]
          ring
  have hrpow : Y ^ (1 - θ / 2) ≤ Y ^ (1 + θ / 2 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hsum : Y / Q + F ^ 2 ≤ 5 * Y ^ (1 + θ / 2 - ε) := by
    linarith [mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 4)]
  calc Y / Q * (Y / Q + F ^ 2) ≤
        (4 * Y ^ (1 - θ / 2)) * (5 * Y ^ (1 + θ / 2 - ε)) :=
        mul_le_mul hquot hsum (by positivity) (by positivity)
    _ = 20 * Y ^ (2 - ε) := by
        rw [show (4 * Y ^ (1 - θ / 2)) * (5 * Y ^ (1 + θ / 2 - ε)) =
            20 * (Y ^ (1 - θ / 2) * Y ^ (1 + θ / 2 - ε)) by ring,
          ← Real.rpow_add hY0]
        congr 2
        ring
    _ ≤ 25 * Y ^ (2 - ε) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hY0.le _)
    _ = (5 * Y ^ (1 - ε / 2)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 - ε / 2)), ← Real.rpow_mul hY0.le]
        push_cast
        rw [show (1 - ε / 2) * 2 = 2 - ε by ring]
        ring

/-- Page 45, for q at most Q and Q at most the fourth root of Y, the
height cutoff Y divided by qQ is at least both q and the square root of Y. -/
theorem case0_cutoff_time_lower {Y q Q : ℝ} (hY : 1 ≤ Y) (hq : 0 < q)
    (hqQ : q ≤ Q) (hQ : Q ≤ Y ^ (1 / 4 : ℝ)) :
    q ≤ Y / (q * Q) ∧ Y ≤ (Y / (q * Q)) ^ 2 := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQ0 : 0 < Q := hq.trans_le hqQ
  have hprod : q * Q ≤ Real.sqrt Y := by
    calc q * Q ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
          mul_le_mul (hqQ.trans hQ) hQ hQ0.le (by positivity)
      _ = Real.sqrt Y := by
          rw [← Real.rpow_add hY0, Real.sqrt_eq_rpow]
          norm_num
  have ht : Real.sqrt Y ≤ Y / (q * Q) := by
    apply (le_div_iff₀ (mul_pos hq hQ0)).mpr
    calc Real.sqrt Y * (q * Q) ≤ Real.sqrt Y * Real.sqrt Y :=
          mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg Y)
      _ = Y := Real.mul_self_sqrt hY0.le
  have hqY : q ≤ Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    exact hqQ.trans (hQ.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)))
  refine ⟨hqY.trans ht, ?_⟩
  exact (Real.sq_sqrt hY0.le).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg Y) ht 2)

open scoped ArithmeticFunction

/-- Page 44, the truncated Möbius term grouped by the product of the first
two divisor indices. -/
theorem truncated_divisor_sum_assoc (a : ℕ → ℝ) (m P : ℕ) (hP : P ≠ 0) (γ : ℝ) :
    (∑ n ∈ m.divisors, a n *
      ∑ d ∈ P.divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ γ),
        (ArithmeticFunction.moebius d : ℝ)) =
    ∑ k ∈ m.divisors, ∑ n ∈ k.divisors, a n *
      (if (k / n) ∣ P ∧ ((k / n : ℕ) : ℝ) ≤ γ then
        (ArithmeticFunction.moebius (k / n) : ℝ) else 0) := by
  classical
  let A : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  let B : ArithmeticFunction ℝ :=
    ⟨fun d => if d ∣ P ∧ (d : ℝ) ≤ γ then (ArithmeticFunction.moebius d : ℝ) else 0,
      by simp⟩
  let R : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else 1, by simp⟩
  have conv (u v : ArithmeticFunction ℝ) (k : ℕ) :
      (u * v) k = ∑ n ∈ k.divisors, u n * v (k / n) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => u a * v b)]
  have part_pos {k n : ℕ} (hn : n ∈ k.divisors) : 0 < k / n := by
    exact Nat.div_pos (Nat.divisor_le hn) (Nat.pos_of_mem_divisors hn)
  have hA {k n : ℕ} (hn : n ∈ k.divisors) : A n = a n := by
    simp [A, (Nat.pos_of_mem_divisors hn).ne']
  have hR {k n : ℕ} (hn : n ∈ k.divisors) : R (k / n) = 1 := by
    simp [R, (part_pos hn).ne']
  have hBR (k : ℕ) (hk : 0 < k) :
      (B * R) k =
        ∑ d ∈ P.divisors.filter (fun d : ℕ => d ∣ k ∧ (d : ℝ) ≤ γ),
          (ArithmeticFunction.moebius d : ℝ) := by
    have hfilter :
        k.divisors.filter (fun d : ℕ => d ∣ P ∧ (d : ℝ) ≤ γ) =
          P.divisors.filter (fun d : ℕ => d ∣ k ∧ (d : ℝ) ≤ γ) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2.1, hP⟩, h.1.1, h.2.2⟩,
        fun h => ⟨⟨h.2.1, hk.ne'⟩, h.1.1, h.2.2⟩⟩
    rw [conv, ← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hR hd, mul_one]
    rfl
  calc _ = (A * (B * R)) m := by
         rw [conv]
         exact Finset.sum_congr rfl (fun n hn => by rw [hA hn, hBR _ (part_pos hn)])
    _ = ((A * B) * R) m := by rw [mul_assoc]
    _ = _ := by
      rw [conv]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hR hk, mul_one, conv]
      exact Finset.sum_congr rfl (fun n hn => by rw [hA hn]; rfl)

/-- Page 45, nonprincipal case of Lemma 30 at the divisor cutoff on page 49.
This is the numerical bound on the product of the two moment factors. -/
theorem lemma34_case0_window_bound {x Y q Q θ ε N D T : ℝ}
    (hx : 1 ≤ x) (hY : 1 ≤ Y) (hYdef : Y = x ^ (11 / 20 + ε))
    (hε : 0 ≤ ε) (hεθ : ε ≤ θ) (hθ : θ ≤ 1 / 2)
    (hq : 0 < q) (hqQ : q ≤ Q)
    (hQlow : Y ^ (θ / 2) / 4 ≤ Q) (hQhigh : Q ≤ Y ^ (θ / 2))
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hNle : N ≤ Y ^ (1 / 2 + θ / 4 - 2 * ε)) (hDle : D ≤ x ^ (ε / 2)) :
    let U : ℝ := Y / (q * Q)
    Real.sqrt (q * T + (N * D) ^ 2) *
      Real.sqrt (q * (T + U) + q ^ 3 / U + q * Y ^ 2 / U ^ 3) /
        (U ^ 2 + T ^ 2) ≤ 10 * Y ^ (1 - ε / 2) / U ^ 2 := by
  let U : ℝ := Y / (q * Q)
  change Real.sqrt (q * T + (N * D) ^ 2) *
      Real.sqrt (q * (T + U) + q ^ 3 / U + q * Y ^ 2 / U ^ 3) /
        (U ^ 2 + T ^ 2) ≤ 10 * Y ^ (1 - ε / 2) / U ^ 2
  have hQpos : 0 < Q := hq.trans_le hqQ
  have hUpos : 0 < U := div_pos (zero_lt_one.trans_le hY) (mul_pos hq hQpos)
  have hQfour : Q ≤ Y ^ (1 / 4 : ℝ) := hQhigh.trans
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
  obtain ⟨hqt, hYt⟩ := case0_cutoff_time_lower hY hq hqQ hQfour
  have hlen : (N * D) ^ 2 ≤ Y ^ (1 + θ / 2 - ε) :=
    (lemma34_grouped_length_sq hx hYdef hε hN hD hNle hDle).trans
      (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
  have hqU : q * U = Y / Q := by dsimp [U]; field_simp
  have hbase : q * U * (q * U + (N * D) ^ 2) ≤ (5 * Y ^ (1 - ε / 2)) ^ 2 := by
    rw [hqU]
    exact case0_base_scale hY hεθ hQlow hlen
  have h := case0_weighted_bound hq.le (zero_le_one.trans hY) hUpos hT hqt hYt
    (by positivity : 0 ≤ 5 * Y ^ (1 - ε / 2)) hbase
  convert h using 1; ring

open Filter

/-- Page 45, display 5.6. The diagonal length term in a direct hybrid
mean-square bound is larger than the desired logarithmically saved scale,
even before adding the conductor and height term. -/
theorem unsaved_diagonal_exceeds_target {A : ℝ} (hA : 0 < A) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ {Y U : ℝ}, 0 < Y → 0 < U →
      C * (Y / U ^ 2) * Real.log x ^ (-A) < Y / U ^ 2 := by
  have hlim : Filter.Tendsto (fun x : ℝ => C * Real.log x ^ (-A)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hA).comp Real.tendsto_log_atTop).const_mul C
  filter_upwards [(tendsto_order.mp hlim).2 (1 : ℝ) zero_lt_one] with x hx Y U hY hU
  calc C * (Y / U ^ 2) * Real.log x ^ (-A) =
      (C * Real.log x ^ (-A)) * (Y / U ^ 2) := by ring
    _ < 1 * (Y / U ^ 2) := mul_lt_mul_of_pos_right hx (div_pos hY (pow_pos hU 2))
    _ = Y / U ^ 2 := one_mul _

/-- Page 44, the grouped coefficient of the truncated Möbius sum.
It has a divisor bound with one extra factor and is supported up to the
product of the two original length cutoffs. -/
theorem truncated_grouped_coefficient (a : ℕ → ℝ) {C B N D : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (ha : ∀ n, |a n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcut : ∀ n : ℕ, N < (n : ℝ) → a n = 0) (P k : ℕ) :
    let c := ∑ n ∈ k.divisors, a n *
      (if (k / n) ∣ P ∧ ((k / n : ℕ) : ℝ) ≤ D then
        (ArithmeticFunction.moebius (k / n) : ℝ) else 0)
    |c| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) ∧
      (N * D < (k : ℝ) → c = 0) := by
  classical
  let w (d : ℕ) : ℝ := if d ∣ P ∧ (d : ℝ) ≤ D then (ArithmeticFunction.moebius d : ℝ) else 0
  change |∑ n ∈ k.divisors, a n * w (k / n)| ≤
      C * ((k.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) ∧
      (N * D < (k : ℝ) → ∑ n ∈ k.divisors, a n * w (k / n) = 0)
  have hw (d : ℕ) : |w d| ≤ 1 := by
    unfold w
    split_ifs
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · norm_num
  constructor
  · calc |∑ n ∈ k.divisors, a n * w (k / n)| ≤
          ∑ n ∈ k.divisors, |a n * w (k / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ k.divisors, C * ((k.divisors.card : ℕ) : ℝ) ^ max B 0 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hnk, hk0⟩ := Nat.mem_divisors.mp hn
        have hτ : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1,
            Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hn).ne'⟩
        have hτk : (n.divisors.card : ℝ) ≤ (k.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk0 hnk)
        have hb := (Real.rpow_le_rpow_of_exponent_le hτ (le_max_left B 0)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hτk (le_max_right B 0))
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans
          ((ha n).trans (mul_le_mul_of_nonneg_left hb hC))
      _ = C * ((k.divisors.card : ℕ) : ℝ) ^ (max B 0 + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add_one' (Nat.cast_nonneg _) (by linarith [le_max_right B (0 : ℝ)])]
        ring
  · intro hk
    apply Finset.sum_eq_zero
    intro n hn
    unfold w
    split_ifs with hd
    · have hnk := (Nat.mem_divisors.mp hn).1
      have hkval : (k : ℝ) = (n : ℝ) * ((k / n : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hnk).symm
      have hnN : N < (n : ℝ) := by
        by_contra! h
        exact (not_lt_of_ge (mul_le_mul h hd.2 (Nat.cast_nonneg _) hN)) (hkval ▸ hk)
      rw [hcut n hnN, zero_mul]
    · exact mul_zero _

/-- Page 44, the polynomial product in the proof of Lemma 30. Multiplying
finite sums indexed by integers gives the divisor convolution on the
product interval. Both original coefficient sequences vanish above their
respective lengths. -/
theorem finite_product_dirichlet_convolution {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (M N : ℕ) (ha : ∀ n, M < n → a n = 0)
    (hb : ∀ n, N < n → b n = 0) (w : ℕ →* R) :
    (∑ n ∈ Finset.Icc 1 M, a n * w n) * (∑ n ∈ Finset.Icc 1 N, b n * w n) =
      ∑ m ∈ Finset.Icc 1 (M * N), (∑ n ∈ m.divisors, a n * b (m / n)) * w m := by
  classical
  let S := Finset.Icc 1 M ×ˢ Finset.Icc 1 N
  let f (p : ℕ × ℕ) := p.1 * p.2
  let g (p : ℕ × ℕ) := a p.1 * b p.2 * w (f p)
  have hmaps : ∀ p ∈ S, f p ∈ Finset.Icc 1 (M * N) := by
    intro p hp
    have h := Finset.mem_product.mp hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp h.1).1 (Finset.mem_Icc.mp h.2).1,
      Nat.mul_le_mul (Finset.mem_Icc.mp h.1).2 (Finset.mem_Icc.mp h.2).2⟩
  calc
    _ = ∑ p ∈ S, g p := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro k hk
      simp only [g, f, map_mul]
      ac_rfl
    _ = ∑ m ∈ Finset.Icc 1 (M * N), ∑ p ∈ S.filter (fun p => f p = m), g p :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 := Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
      rw [← Nat.sum_divisorsAntidiagonal (fun u v => a u * b v), Finset.sum_mul]
      refine Eq.trans (b := ∑ p ∈ m.divisorsAntidiagonal, g p)
        (Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)) ?_
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hm0⟩
      · have hp' := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : 1 ≤ p.1 := by
          by_contra! h
          have hz : p.1 = 0 := by omega
          exact hm0 (by simpa [hz] using hp'.1.symm)
        have hp2 : 1 ≤ p.2 := by
          by_contra! h
          have hz : p.2 = 0 := by omega
          exact hm0 (by simpa [hz] using hp'.1.symm)
        by_cases h1 : M < p.1
        · simp [g, ha _ h1]
        · by_cases h2 : N < p.2
          · simp [g, hb _ h2]
          · exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨hp1, le_of_not_gt h1⟩,
                Finset.mem_Icc.mpr ⟨hp2, le_of_not_gt h2⟩⟩, hp'.1⟩)
      · apply Finset.sum_congr rfl
        intro p hp
        dsimp only [g]
        rw [show f p = m from (Nat.mem_divisorsAntidiagonal.mp hp).1]

/-- Pages 3 and 45. The modulus cutoff leaves enough room for all height
translations in the smoothed product estimate. -/
theorem fejer_scale_within_window {Y Q q : ℝ} (hY : 1 ≤ Y) (hq : 0 < q)
    (hqQ : q ≤ Q) (hQ : Q ≤ Y ^ (1 / 16 : ℝ)) (hYbig : 2 * Real.pi ≤ Y ^ (1 / 8 : ℝ)) :
    2 * Real.pi * Y ^ (3 / 4 : ℝ) ≤ Y / (q * Q) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hQ0 := hq.trans_le hqQ
  have hprod : q * Q ≤ Y ^ (1 / 8 : ℝ) := by
    calc
      q * Q ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) :=
        mul_le_mul (hqQ.trans hQ) hQ hQ0.le (by positivity)
      _ = _ := by rw [← Real.rpow_add hY0]; norm_num
  have hU : Y ^ (7 / 8 : ℝ) ≤ Y / (q * Q) := by
    apply (le_div_iff₀ (mul_pos hq hQ0)).mpr
    calc
      Y ^ (7 / 8 : ℝ) * (q * Q) ≤ Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) := by gcongr
      _ = Y := by rw [← Real.rpow_add hY0]; norm_num
  calc
    2 * Real.pi * Y ^ (3 / 4 : ℝ) ≤ Y ^ (1 / 8 : ℝ) * Y ^ (3 / 4 : ℝ) := by gcongr
    _ = Y ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
    _ ≤ _ := hU

/-- Page 45, display 5.6. At scale Y to three quarters the smoothing error
diagonal has a power saving, with boundary width Y to minus one quarter. -/
theorem fejer_error_power_saving {Y P N : ℝ} (hY : 1 ≤ Y) (hP0 : 0 ≤ P) (hP : P ≤ Y)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * Y ^ (7 / 4 : ℝ)) :
    36 * Y * Y ^ (-(1 / 4 : ℝ)) + 6 +
      (2 / (Real.pi ^ 2 * (Y ^ (3 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ))))) ^ 2 *
        (P * (1 + Real.log N) + N) ≤ 80 * Y ^ (3 / 4 : ℝ) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hp : 1 ≤ Y ^ (3 / 4 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hYp : Y * Y ^ (-(1 / 4 : ℝ)) = Y ^ (3 / 4 : ℝ) := by
    calc
      Y * Y ^ (-(1 / 4 : ℝ)) = Y ^ (1 : ℝ) * Y ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hY0]; norm_num
  have hα : (2 / (Real.pi ^ 2 * (Y ^ (3 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ))))) ^ 2 ≤ 4 / Y := by
    rw [← Real.rpow_add hY0, show (3 / 4 : ℝ) + -(1 / 4) = 1 / 2 by norm_num,
      div_pow, mul_pow, ← Real.rpow_mul_natCast hY0.le, show (1 / 2 : ℝ) * ↑(2 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    norm_num
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hπ4 : (1 : ℝ) ≤ (Real.pi ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ hπ)
    apply div_le_div_of_nonneg_left (by norm_num) hY0
    simpa using mul_le_mul_of_nonneg_right hπ4 hY0.le
  have hlog : 1 + Real.log N ≤ 5 * Y ^ (3 / 4 : ℝ) := by
    rcases hN0.eq_or_lt with h | h
    · simp [← h]; linarith
    have hlogN := Real.log_le_log h hN
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY0 _).ne', Real.log_rpow hY0] at hlogN
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogY := Real.log_le_rpow_div hY0.le (by norm_num : (0 : ℝ) < 3 / 4)
    linarith
  have hN' : N ≤ 2 * Y * Y ^ (3 / 4 : ℝ) := by
    refine hN.trans_eq ?_
    rw [mul_assoc]
    have hh : Y ^ (7 / 4 : ℝ) = Y ^ (1 : ℝ) * Y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    rw [hh, Real.rpow_one]
  have hsum : P * (1 + Real.log N) + N ≤ 7 * Y * Y ^ (3 / 4 : ℝ) := by
    have hh : P * (1 + Real.log N) ≤ Y * (5 * Y ^ (3 / 4 : ℝ)) :=
      (mul_le_mul_of_nonneg_left hlog hP0).trans (mul_le_mul_of_nonneg_right hP (by positivity))
    linarith
  have he : (2 / (Real.pi ^ 2 * (Y ^ (3 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ))))) ^ 2 *
      (P * (1 + Real.log N) + N) ≤ 28 * Y ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ (2 / (Real.pi ^ 2 * (Y ^ (3 / 4 : ℝ) * Y ^ (-(1 / 4 : ℝ))))) ^ 2 *
          (7 * Y * Y ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ ≤ (4 / Y) * (7 * Y * Y ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hα (by positivity)
      _ = _ := by field_simp; norm_num
  rw [mul_assoc (36 : ℝ), hYp]
  linarith

/-- Page 44, Lemma 30. On an interval ending at L the truncated Möbius
coefficient is the finite convolution of the grouped sequence and the
unweighted prefix of length L. -/
theorem truncated_divisor_sum_prefix (a : ℕ → ℝ) {m L P : ℕ} (hm : m ≤ L)
    (hP : P ≠ 0) (γ : ℝ) :
    (∑ n ∈ m.divisors, a n *
      ∑ d ∈ P.divisors.filter (fun d : ℕ => d ∣ m / n ∧ (d : ℝ) ≤ γ),
        (ArithmeticFunction.moebius d : ℝ)) =
    ∑ k ∈ m.divisors, (∑ n ∈ k.divisors, a n *
      (if (k / n) ∣ P ∧ ((k / n : ℕ) : ℝ) ≤ γ then
        (ArithmeticFunction.moebius (k / n) : ℝ) else 0)) *
      (if m / k ≤ L then (1 : ℝ) else 0) := by
  rw [truncated_divisor_sum_assoc a m P hP γ]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ite_eq_left ((Nat.div_le_self m k).trans hm), mul_one]

/-- Pages 44 and 45. Convolving the grouped Möbius coefficient with a
bounded cofactor preserves a divisor bound with exponent increased by one. -/
theorem bounded_cofactor_divisor_bound (a r : ℕ → ℝ) {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : ∀ n, |a n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hr : ∀ n, |r n| ≤ 1) (m : ℕ) :
    |∑ n ∈ m.divisors, a n * r (m / n)| ≤ C * ((m.divisors.card : ℕ) : ℝ) ^ (B + 1) := by
  by_cases hm : m = 0
  · subst m
    simp
    positivity
  have hp : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
  calc
    _ ≤ ∑ n ∈ m.divisors, |a n * r (m / n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ m.divisors, C * ((m.divisors.card : ℕ) : ℝ) ^ B := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      have hcard : (n.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Nat.divisors_subset_of_dvd hm (Nat.mem_divisors.mp hn).1)
      exact (mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _)).trans
        (by
          rw [mul_one]
          exact (ha n).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hB) hC))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add hp, Real.rpow_one]
      ring

/-- Page 45, display 5.6. At the chosen smoothing scale the Fourier weight
costs one power of the logarithm of the ambient parameter. -/
theorem fejer_frequency_norm_scale {x Y : ℝ} (hx : Real.exp 1 ≤ x)
    (hY : 1 ≤ Y) (hYx : Y ≤ x) :
    (2 * max (Real.log (2 * Y) - Real.log Y) 2) / Real.pi *
      Real.log (1 + 2 * Real.pi * Y ^ (3 / 4 : ℝ)) ≤
        ((4 / Real.pi) * (Real.log (1 + 2 * Real.pi) + 1)) * Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hY0 : 0 < Y := by linarith
  have hX : 1 ≤ x := hY.trans hYx
  have hlx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have he : Real.log (2 * Y) - Real.log Y = Real.log 2 := by
    rw [Real.log_mul (by norm_num) hY0.ne', add_sub_cancel_right]
  have hl2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [he, max_eq_right hl2]
  have hk : Y ^ (3 / 4 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hY (show (3 / 4 : ℝ) ≤ 1 by norm_num)).trans
        (show Y ^ (1 : ℝ) ≤ x by simpa using hYx)
  have hc : 1 ≤ 1 + 2 * Real.pi := by linarith [Real.pi_pos]
  have hl : Real.log (1 + 2 * Real.pi * Y ^ (3 / 4 : ℝ)) ≤
      Real.log (1 + 2 * Real.pi) + Real.log x := by
    rw [← Real.log_mul (by positivity : (1 + 2 * Real.pi) ≠ 0) hx0.ne']
    apply Real.log_le_log (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * Real.pi)]
  have h := hl.trans (show Real.log (1 + 2 * Real.pi) + Real.log x ≤
      (Real.log (1 + 2 * Real.pi) + 1) * Real.log x from by
    nlinarith [mul_le_mul_of_nonneg_left hlx (Real.log_nonneg hc)])
  convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 / Real.pi) using 1 <;> ring

/-- Page 45, from a power saving in the window length to the logarithmic
saving in display 5.1. -/
theorem window_power_absorbs_logs {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (A B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (x ^ a) ^ (1 - δ) * Real.log x ^ B ≤ x ^ a * Real.log x ^ (-A) := by
  have h := (isLittleO_log_rpow_rpow_atTop (B + A) (mul_pos ha hδ)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with x hx hh
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hY : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hh
  rw [Real.rpow_mul hx0.le] at hh
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl _),
    mul_assoc, ← Real.rpow_add hl]
  calc
    _ ≤ (x ^ a) ^ (1 - δ) * (x ^ a) ^ δ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [← Real.rpow_add hY, sub_add_cancel, Real.rpow_one]

end LeanLab.BHP1997.Lemma30

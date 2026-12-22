import LeanLab.BHP1997.Decomp561b
import LeanLab.BHP1997.Route512Large
import LeanLab.HeathBrown1985.DivisorEps
import LeanLab.PNTSieve.MertensUpper

namespace LeanLab.BHP1997.Decomp561b

/-- P0069 pages 3 and 8, the short interval scale in displays 2.8 and 2.9.
The square of the frequency length lies strictly below the left endpoint. -/
theorem frequency_length_square_lt561 {ε x : ℝ} (hε : 0 < ε) (hε₁ : ε < 1 / 100)
    (hx : 1 < x) : intervalLength561 ε x ^ 2 < x := by
  unfold intervalLength561
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx.le)]
  calc
    _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num; linarith)
    _ = x := Real.rpow_one x


private theorem divisor_fourth_le_power561 {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ 4 ≤ D * (n : ℝ) ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 : ℝ) (4 / δ))
  have hkR : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hk₁ : 1 ≤ k := by exact_mod_cast hkR
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  have hkd : ((k : ℝ)⁻¹) ≤ δ / 4 := by
    have h : 4 / δ ≤ (k : ℝ) := (le_max_right _ _).trans hk
    rw [inv_eq_one_div, div_le_div_iff₀ hkpos (by norm_num)]
    linarith [(div_le_iff₀ hδ).mp h]
  obtain ⟨D, hD, hdom⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk₁
  refine ⟨D ^ 4, pow_pos hD _, ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoint := (hdom n hn).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hkd) hD.le)
  calc
    _ ≤ (D * (n : ℝ) ^ (δ / 4)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hpoint _
    _ = D ^ 4 * (n : ℝ) ^ δ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num

/-- Shiu 1980 page 162, the multiplicativity and two growth conditions for
the fourth power of the divisor count used with P0069 page 8. -/
theorem divisor_fourth_satisfies_shiu561 :
    ((1 : ℕ).divisors.card : ℝ) ^ 4 = 1 ∧
    (∀ m n : ℕ, m.Coprime n →
      ((m * n).divisors.card : ℝ) ^ 4 = (m.divisors.card : ℝ) ^ 4 * (n.divisors.card : ℝ) ^ 4) ∧
    (∀ p : ℕ, p.Prime → ∀ j : ℕ, ((p ^ j).divisors.card : ℝ) ^ 4 ≤ (16 : ℝ) ^ j) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ 4 ≤ D * (n : ℝ) ^ δ) := by
  refine ⟨by simp, ?_, ?_, fun _ hδ => divisor_fourth_le_power561 hδ⟩
  · intro m n hcop
    rw [Nat.Coprime.card_divisors_mul hcop, Nat.cast_mul, mul_pow]
  · intro p hp j
    have hj : j + 1 ≤ 2 ^ j := by
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    calc
      _ ≤ ((2 : ℝ) ^ j) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hj) _
      _ = (((2 : ℝ) ^ 4) ^ j) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 4]
      _ = _ := by norm_num

/-- P0069 page 8, displays 2.8 and 2.9. The pointwise divisor bound gives a
short interval fourth moment with arbitrary positive power loss. -/
theorem short_interval_divisor_fourth_power_loss561 {ε δ : ℝ} (hε : 0 < ε)
    (hε₁ : ε < 1 / 100) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 < x →
      (∑ N ∈ frequencies561 ε x, (N.divisors.card : ℝ) ^ 4) ≤
        C * intervalLength561 ε x * x ^ δ := by
  obtain ⟨D, hD, hpoint⟩ := divisor_fourth_le_power561 hδ
  refine ⟨2 * D * (2 : ℝ) ^ δ, by positivity, ?_⟩
  intro x hx
  let H := intervalLength561 ε x
  let S := frequencies561 ε x
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  have hH : 1 ≤ H := by
    exact Real.one_le_rpow hx.le (by
      have h : (0 : ℝ) ≤ 2 * (1 / 16 - 1 / 10 ^ 5) := by norm_num
      exact mul_nonneg (by linarith) h)
  have hHx : H ≤ x := by
    have hs := frequency_length_square_lt561 hε hε₁ hx
    change H ^ 2 < x at hs
    exact (le_mul_of_one_le_right (zero_le_one.trans hH) hH).trans (by simpa [pow_two] using hs.le)
  have hcard : (S.card : ℝ) ≤ 2 * H := by
    have hsub : (S.card : ℝ) ≤ (Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hone := Route512.card_multiples_le512 x H hx0 (zero_le_one.trans hH) 1 (by decide)
    simp only [one_dvd, Finset.filter_true, Nat.cast_one, div_one] at hone
    exact hsub.trans (hone.trans (by linarith))
  have hterm (N : ℕ) (hN : N ∈ S) :
      (N.divisors.card : ℝ) ^ 4 ≤ D * (2 * x) ^ δ := by
    have hNW := Finset.mem_Icc.mp (Finset.mem_of_mem_filter N hN)
    have hN₁ : (1 : ℝ) ≤ N := hx.le.trans (Nat.ceil_le.mp hNW.1)
    have hN₁' : 1 ≤ N := by exact_mod_cast hN₁
    have hNle : (N : ℝ) ≤ 2 * x :=
      ((Nat.le_floor_iff (add_nonneg hx0 (zero_le_one.trans hH))).mp hNW.2).trans (by linarith)
    exact (hpoint N hN₁').trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle hδ.le) hD.le)
  calc
    _ ≤ ∑ _N ∈ S, D * (2 * x) ^ δ := Finset.sum_le_sum hterm
    _ ≤ (2 * H) * (D * (2 * x) ^ δ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hx0]; ring


/-- The positive power loss in the elementary fourth moment estimate exceeds
every fixed multiple of the logarithmic factor in the target. -/
theorem short_interval_power_loss_exceeds_log561 {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ^ (16 : ℝ) < x ^ δ := by
  have he := ((isLittleO_log_rpow_rpow_atTop (16 : ℝ) hδ).const_mul_left C).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [he, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x ^ δ := Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0] at hx
  exact ((le_abs_self _).trans hx).trans_lt (by linarith)


/-- P0069 page 8 and Shiu 1980 page 163, Theorem 1 with modulus one.
The specialised Brun-Titchmarsh inequality for the fourth divisor power,
together with the prime reciprocal bound, implies the exact laboratory leaf. -/
theorem short_interval_divisor_fourth_of_shiu561
    (hshiu : ∃ K X : ℝ, 0 ≤ K ∧ ∀ v y : ℝ, X ≤ v →
      v ^ (1 / 20 : ℝ) ≤ y → y ≤ v →
      (∑ n ∈ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ 4) ≤
        K * y / Real.log v * Real.exp (16 *
          ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / p)) :
    type_of% @leaf_short_interval_divisor_fourth_moment561 := by
  intro ε hε hε₁
  obtain ⟨K, X, hK, hshiu⟩ := hshiu
  let C := 2 * K * Real.exp 192 * (2 : ℝ) ^ 15
  refine ⟨max C (max X (Real.exp 1)), ?_⟩
  intro x hx
  have hthreshold := (le_max_right _ _).trans hx
  let H := intervalLength561 ε x
  let v := x + H
  let y := 2 * H
  have hex : Real.exp 1 ≤ x := (le_max_right _ _).trans hthreshold
  have hx₂ : 2 ≤ x := (show (2 : ℝ) ≤ Real.exp 1 by
    linarith [Real.add_one_le_exp (1 : ℝ)]).trans hex
  have hx₀ : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hex
  have hHlow : x ^ (1 / 20 : ℝ) ≤ H := by
    unfold H intervalLength561
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hx₀ _).trans_le hHlow
  have hHhigh : H ≤ x := by
    have hs : H ^ 2 < x := frequency_length_square_lt561 hε hε₁ (by linarith)
    have h1H := (Real.one_le_rpow (by linarith : 1 ≤ x) (by norm_num : 0 ≤ (1 / 20 : ℝ))).trans
      hHlow
    exact (le_mul_of_one_le_right hHpos.le h1H).trans (by simpa [pow_two] using hs.le)
  have hxv : x ≤ v := by dsimp [v]; linarith
  have hv2 : 2 ≤ v := hx₂.trans hxv
  have hvx : v ≤ 2 * x := by dsimp [v]; linarith
  have hvx₂ : v ≤ x ^ (2 : ℕ) := hvx.trans (by nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx₂)])
  have hy : y ≤ v := by dsimp [y, v]; linarith
  have h₂ : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hvy : v ^ (1 / 20 : ℝ) ≤ y := by
    calc
      _ ≤ (2 * x) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by linarith) hvx (by norm_num)
      _ = (2 : ℝ) ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) :=
        Real.mul_rpow (by norm_num) hx₀.le
      _ ≤ 2 * H := mul_le_mul h₂ hHlow (by positivity) (by norm_num)
  have hsub : frequencies561 ε x ⊆ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊ := by
    intro n hn
    have hW := Finset.mem_Icc.mp (Finset.mem_of_mem_filter n hn)
    have hxn : x ≤ (n : ℝ) := Nat.ceil_le.mp hW.1
    have hleft : 0 ≤ v - y := sub_nonneg.mpr hy
    have hlt : v - y < (n : ℝ) := by dsimp [v, y]; linarith
    have hn' : ⌊v - y⌋₊ < n := by
      exact_mod_cast (Nat.floor_le hleft).trans_lt hlt
    exact Finset.mem_Ioc.mpr ⟨hn', hW.2⟩
  have hfloor : 2 ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast hv2)
  have hfloor₂ : (2 : ℝ) ≤ (⌊v⌋₊ : ℕ) := by exact_mod_cast hfloor
  have hLv : 0 < Real.log v := Real.log_pos (by linarith)
  have hLv₁ : 1 ≤ Real.log v := hlogx.trans (Real.log_le_log hx₀ hxv)
  have hLvv : Real.log v ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < v) hvx₂
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hfpos : 1 < (⌊v⌋₊ : ℝ) := by linarith
  have hlogf : Real.log (⌊v⌋₊ : ℕ) ≤ Real.log v :=
    Real.log_le_log (zero_lt_one.trans hfpos) (Nat.floor_le (by linarith))
  have hm := (LeanLab.PNTSieve.Mertens.sum_inv_primes_le ⌊v⌋₊ hfloor).trans
    (add_le_add (Real.log_le_log (Real.log_pos hfpos) hlogf) le_rfl)
  have hE : Real.exp (16 *
      ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.exp 192 * Real.log v ^ (16 : ℕ) := by
    calc
      _ ≤ Real.exp (16 * (Real.log (Real.log v) + 12)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num))
      _ = Real.exp 192 * Real.log v ^ (16 : ℕ) := by
        rw [show 16 * (Real.log (Real.log v) + 12) = 192 + Real.log (Real.log v) * 16 by ring,
          Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hLv]
        norm_num
  have hcoeff : 0 ≤ K * y / Real.log v := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊v - y⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := hshiu v y (((le_max_left _ _).trans hthreshold).trans hxv) hvy hy
    _ ≤ (K * y / Real.log v) * (Real.exp 192 * Real.log v ^ (16 : ℕ)) :=
      mul_le_mul_of_nonneg_left hE hcoeff
    _ = 2 * K * Real.exp 192 * H * Real.log v ^ (15 : ℕ) := by
      dsimp only [y]
      field_simp
    _ ≤ 2 * K * Real.exp 192 * H * (2 * Real.log x) ^ (15 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLv.le hLvv _) (by positivity)
    _ = 2 * K * Real.exp 192 * 2 ^ (15 : ℕ) * H * Real.log x ^ (15 : ℕ) := by
      rw [mul_pow]
      ring
    _ ≤ C * H * Real.log x ^ (16 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hlogx (by decide)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hHpos.le) (by positivity)

end LeanLab.BHP1997.Decomp561b

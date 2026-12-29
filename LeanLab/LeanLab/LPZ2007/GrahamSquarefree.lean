import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
The coprime squarefree count used in Graham's large-product argument.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Filter Finset
open scoped Topology
open scoped ArithmeticFunction.Moebius

/-- The squarefree indicator is the sum of Möbius over square divisors.
This is the identity underlying Graham 1978, page 88, Lemma 3. -/
theorem moebius_sq_eq_sum_square_dvd {n : ℕ} (hn : n ≠ 0) :
    μ n ^ 2 = ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), μ d := by
  let a := Nat.floorRoot 2 n
  have ha : a ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
  have hs : n.divisors.filter (fun d => d ^ 2 ∣ n) = a.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hsq⟩
      exact ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp hsq, ha⟩
    · rintro ⟨hd, _⟩
      have hsq : d ^ 2 ∣ n := Nat.pow_dvd_iff_dvd_floorRoot.mpr hd
      exact ⟨⟨(dvd_pow_self d (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn⟩, hsq⟩
  rw [hs, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  have hfree : Squarefree n ↔ a = 1 := by
    constructor
    · intro h
      apply Nat.isUnit_iff.mp
      exact h a (by simpa only [← pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := n)))
    · intro h d hd
      apply Nat.isUnit_iff.mpr
      have hd' : d ∣ a := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa only [pow_two] using hd)
      exact Nat.dvd_one.mp (h ▸ hd')
  by_cases hf : Squarefree n
  · rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hf, ite_eq_left (hfree.mp hf)]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hf, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ite_eq_right (mt hfree.mpr hf)]

/-- Count squarefree integers coprime to the modulus by switching the
square divisor. Graham 1978, page 88, Lemma 3. -/
theorem sum_coprime_moebius_sq_eq (m q : ℕ) :
    (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), μ n ^ 2) =
      ∑ d ∈ (Icc 1 m).filter (fun d => d.Coprime q),
        μ d * (((Icc 1 (m / d ^ 2)).filter (fun b => b.Coprime q)).card : ℤ) := by
  let S := (Icc 1 m).filter (fun n => n.Coprime q)
  let T (n : ℕ) := n.divisors.filter (fun d => d ^ 2 ∣ n)
  let W (d : ℕ) := (Icc 1 (m / d ^ 2)).filter (fun b => b.Coprime q)
  change (∑ n ∈ S, μ n ^ 2) = ∑ d ∈ S, μ d * ((W d).card : ℤ)
  calc
    _ = ∑ n ∈ S, ∑ d ∈ T n, μ d := by
      refine sum_congr rfl fun n hn => ?_
      have h : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      exact moebius_sq_eq_sum_square_dvd h.ne'
    _ = ∑ d ∈ S, ∑ _b ∈ W d, μ d := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun x => ⟨x.2, x.1 / x.2 ^ 2⟩)
        (fun y => ⟨y.1 ^ 2 * y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, d⟩ hx
        simp only [mem_sigma, S, T, W, mem_filter, mem_Icc, Nat.mem_divisors] at hx ⊢
        obtain ⟨⟨⟨hn₀, hnm⟩, hnq⟩, ⟨⟨hdn, hnne⟩, hd₂⟩⟩ := hx
        have hdp := Nat.pos_of_dvd_of_pos hdn hn₀
        have hdivg := Nat.div_mul_cancel hd₂
        have hpow : 0 < d ^ 2 := pow_pos hdp _
        have hpart : d.Coprime q := hnq.of_dvd_left hdn
        have hpart' : (n / d ^ 2).Coprime q := hnq.of_dvd_left (Nat.div_dvd_of_dvd hd₂)
        refine ⟨⟨⟨hdp, (Nat.le_of_dvd hn₀ hdn).trans hnm⟩, hpart⟩,
          ⟨⟨Nat.div_pos (Nat.le_of_dvd hn₀ hd₂) hpow, ?_⟩, hpart'⟩⟩
        rw [Nat.le_div_iff_mul_le hpow, hdivg]
        exact hnm
      · rintro ⟨d, b⟩ hy
        simp only [mem_sigma, S, T, W, mem_filter, mem_Icc, Nat.mem_divisors] at hy ⊢
        obtain ⟨⟨⟨hd₀, _⟩, hdq⟩, ⟨⟨hb₀, hbm⟩, hbq⟩⟩ := hy
        have hpow : 0 < d ^ 2 := pow_pos hd₀ _
        have hpos : 0 < d ^ 2 * b := mul_pos hpow hb₀
        have htop : d ^ 2 * b ≤ m := by simpa only [Nat.mul_comm b] using (Nat.le_div_iff_mul_le hpow).mp hbm
        have hd₂ : d ^ 2 ∣ d ^ 2 * b := dvd_mul_right _ _
        exact ⟨⟨⟨hpos, htop⟩, (hdq.pow_left 2).mul_left hbq⟩,
          ⟨⟨(dvd_pow_self d (by decide : (2 : ℕ) ≠ 0)).trans hd₂, hpos.ne'⟩, hd₂⟩⟩
      · rintro ⟨n, d⟩ hx
        have hd₂ := (mem_filter.mp (mem_sigma.mp hx).2).2
        rw [Nat.mul_comm, Nat.div_mul_cancel hd₂]
      · rintro ⟨d, b⟩ hy
        have hd := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hy).1).1).1
        rw [Nat.mul_div_cancel_left _ (pow_pos hd 2)]
      · rintro ⟨n, d⟩ _
        rfl
    _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_comm]

/-- Möbius inversion counts positive integers coprime to a positive
modulus. This is the inner count in Graham 1978, page 88, Lemma 3. -/
theorem card_coprime_eq_moebius_floor {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (((Icc 1 m).filter (fun n => n.Coprime q)).card : ℤ) =
      ∑ d ∈ q.divisors, μ d * (m / d : ℕ) := by
  have hp (n : ℕ) : (if n.Coprime q then (1 : ℤ) else 0) =
      ∑ d ∈ q.divisors.filter (fun d => d ∣ n), μ d := by
    have hs : q.divisors.filter (fun d => d ∣ n) = (n.gcd q).divisors := by
      ext d
      have hg : n.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq)).ne'
      constructor
      · intro hd
        obtain ⟨hdq, hdn⟩ := mem_filter.mp hd
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn (Nat.dvd_of_mem_divisors hdq), hg⟩
      · intro hd
        obtain ⟨hdn, hdq⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdq, hq⟩, hdn⟩
    rw [hs, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  calc
    _ = ∑ n ∈ Icc 1 m, if n.Coprime q then (1 : ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ n ∈ Icc 1 m, ∑ d ∈ q.divisors, if d ∣ n then μ d else 0 := by
      simp_rw [hp, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hs : (Icc 1 m).filter (fun n => d ∣ n) =
          (range (m + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [hs, Nat.card_multiples']

/-- Expand the squarefree count into the product of two Möbius weights
and one count of multiples. Graham 1978, page 88, Lemma 3. -/
theorem sum_coprime_moebius_sq_eq_double_floor {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), μ n ^ 2) =
      ∑ d ∈ q.divisors, ∑ a ∈ (Icc 1 m).filter (fun a => a.Coprime q),
        μ a * μ d * (m / (a ^ 2 * d) : ℕ) := by
  rw [sum_coprime_moebius_sq_eq]
  simp_rw [card_coprime_eq_moebius_floor hq, mul_sum, ← mul_assoc, Nat.div_div_eq_div_mul]
  exact sum_comm


/-- A reciprocal-square tail bound for the extension of the inner sum
in Graham 1978, page 88, Lemma 3. -/
theorem reciprocal_square_tail_le {r : ℕ} (hr : 0 < r) :
    (∑' j : ℕ, (((j + (r + 1) : ℕ) : ℝ) ^ 2)⁻¹) ≤ (r : ℝ)⁻¹ := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hsum : Summable (fun j : ℕ => (((j + (r + 1) : ℕ) : ℝ) ^ 2)⁻¹) :=
    hp.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  filter_upwards with N
  let emb : ℕ ↪ ℕ := ⟨fun j => j + (r + 1), fun _ _ h => Nat.add_right_cancel h⟩
  have hmap : (range N).map emb = Ioc r (r + N) := by
    ext j
    simp only [Finset.mem_map, mem_range, mem_Ioc]
    change (∃ i, i < N ∧ i + (r + 1) = j) ↔ r < j ∧ j ≤ r + N
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · intro hj
      exact ⟨j - (r + 1), by omega, by omega⟩
  calc
    _ = ∑ i ∈ Ioc r (r + N), ((i : ℝ) ^ 2)⁻¹ := by rw [← hmap, sum_map]; rfl
    _ ≤ (r : ℝ)⁻¹ - ((r + N : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hr.ne' (Nat.le_add_right r N)
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The floor and the reciprocal-square extension cost at most three
times the square root. This is the error step in Graham 1978, page 88,
Lemma 3, for weights of absolute value at most one. -/
theorem weighted_square_floor_error {x : ℝ} (hx : 1 ≤ x) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) :
    |(∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, f n * (⌊x / (n : ℝ) ^ 2⌋₊ : ℝ)) -
      x * ∑' n : ℕ, f n / (n : ℝ) ^ 2| ≤ 3 * Real.sqrt x := by
  let r := ⌊Real.sqrt x⌋₊
  let g (n : ℕ) := f n / (n : ℝ) ^ 2
  let s := ∑ n ∈ Icc 1 r, f n * (⌊x / (n : ℝ) ^ 2⌋₊ : ℝ)
  change |s - x * ∑' n, g n| ≤ _
  have hx₀ : 0 ≤ x := by linarith
  have hroot₁ : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hr : 1 ≤ r := Nat.le_floor (by simpa using hroot₁)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hru : (r : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hur : Real.sqrt x ≤ 2 * (r : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt x)
    change Real.sqrt x < (r : ℝ) + 1 at h
    linarith
  have hnorm (n : ℕ) : ‖g n‖ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    simp only [g, div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
    exact mul_le_of_le_one_left (by positivity) (hf n)
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hg := hp.of_norm_bounded hnorm
  have hrange : range (r + 1) = insert 0 (Icc 1 r) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hsplit : (∑' n, g n) = (∑ n ∈ Icc 1 r, g n) + ∑' j : ℕ, g (j + (r + 1)) := by
    have h := (hg.sum_add_tsum_nat_add (r + 1)).symm
    rw [hrange, sum_insert (by simp)] at h
    simpa only [g, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero, zero_add] using h
  have hTail : |∑' j : ℕ, g (j + (r + 1))| ≤ (r : ℝ)⁻¹ := by
    have hq : Summable (fun j : ℕ => ((((j + (r + 1) : ℕ) : ℝ) ^ 2)⁻¹)) :=
      hp.comp_injective (fun _ _ h => Nat.add_right_cancel h)
    have hgn := Summable.of_nonneg_of_le (fun j => norm_nonneg (g (j + (r + 1))))
      (fun j => hnorm (j + (r + 1))) hq
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hgn).trans
      ((hgn.tsum_le_tsum (fun j => hnorm (j + (r + 1))) hq).trans
        (reciprocal_square_tail_le hr))
  have hround : |s - x * ∑ n ∈ Icc 1 r, g n| ≤ r := by
    simp only [s, mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Icc 1 r, |f n * (⌊x / (n : ℝ) ^ 2⌋₊ : ℝ) - x * g n| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Icc 1 r, (1 : ℝ) := by
        refine sum_le_sum fun n _ => ?_
        have hpos : 0 ≤ x / (n : ℝ) ^ 2 := by positivity
        have hfloor := Nat.floor_le hpos
        have hnext := Nat.lt_floor_add_one (x / (n : ℝ) ^ 2)
        rw [show x * g n = f n * (x / (n : ℝ) ^ 2) by dsimp [g]; ring, ← mul_sub, abs_mul]
        have he : |(⌊x / (n : ℝ) ^ 2⌋₊ : ℝ) - x / (n : ℝ) ^ 2| ≤ 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr hfloor)]
          linarith
        exact (mul_le_mul (hf n) he (abs_nonneg _) zero_le_one).trans (by norm_num)
      _ = _ := by simp [Nat.card_Icc]
  have htail2 : |x * ∑' j : ℕ, g (j + (r + 1))| ≤ 2 * Real.sqrt x := by
    rw [abs_mul, abs_of_nonneg hx₀]
    calc
      _ ≤ x * (r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hTail hx₀
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < (r : ℝ))]
        calc
          x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx₀).symm
          _ ≤ 2 * Real.sqrt x * r := by
            nlinarith only [mul_le_mul_of_nonneg_left hur (Real.sqrt_nonneg x)]
  rw [hsplit, mul_add, ← sub_sub]
  exact (abs_sub _ _).trans (by linarith only [hround, htail2, hru])

/-- Extend the square-floor error bound to nonnegative real parameters.
The range below one contributes no positive index. Graham 1978, page 88. -/
theorem weighted_square_floor_error_nonneg {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) :
    |(∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, f n * (⌊x / (n : ℝ) ^ 2⌋₊ : ℝ)) -
      x * ∑' n : ℕ, f n / (n : ℝ) ^ 2| ≤ 3 * Real.sqrt x := by
  by_cases hlarge : 1 ≤ x
  · exact weighted_square_floor_error hlarge f hf
  have hx₁ : x < 1 := lt_of_not_ge hlarge
  have hu₁ : Real.sqrt x < 1 := by
    rw [← not_le, Real.one_le_sqrt]
    exact hlarge
  have hu₀ := Real.sqrt_nonneg x
  have hux : x ≤ Real.sqrt x := by
    have hsq := Real.sq_sqrt hx
    nlinarith only [hsq, mul_nonneg hu₀ (sub_nonneg.mpr hu₁.le)]
  have hnorm (n : ℕ) : ‖f n / (n : ℝ) ^ 2‖ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    simp only [div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
    exact mul_le_of_le_one_left (by positivity) (hf n)
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hsumAbs : |∑' n : ℕ, f n / (n : ℝ) ^ 2| ≤ 2 := by
    have hnormSum := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n / (n : ℝ) ^ 2)) hnorm hp
    have hbound := (norm_tsum_le_tsum_norm hnormSum).trans (hnormSum.tsum_le_tsum hnorm hp)
    rw [Real.norm_eq_abs] at hbound
    refine hbound.trans ?_
    have h := (hp.sum_add_tsum_nat_add 2).symm
    simp only [sum_range_succ, range_one, sum_singleton, Nat.cast_zero, Nat.cast_one,
      zero_pow (by decide : (2 : ℕ) ≠ 0), inv_zero, one_pow, inv_one, zero_add] at h
    rw [h]
    have htail := reciprocal_square_tail_le (r := 1) (by decide)
    norm_num at htail ⊢
    linarith only [htail]
  have hfloor := Nat.floor_eq_zero.mpr hu₁
  rw [hfloor, Icc_eq_empty_of_lt (by decide : 0 < 1), sum_empty, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg hx]
  calc
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left hsumAbs hx
    _ ≤ _ := by linarith only [hux, hu₀]

/-- A squarefree count with a square-root remainder. The main term
uses the coprime reciprocal-square series before evaluating its Euler
factors. Graham 1978, page 88, Lemma 3. -/
theorem coprime_squarefree_count_error {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    let main := ∑' a : ℕ, (if a.Coprime q then (μ a : ℝ) else 0) / (a : ℝ) ^ 2
    |(∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2) -
      (∑ d ∈ q.divisors, (μ d : ℝ) * ((m : ℝ) / d)) * main| ≤
      3 * ∑ d ∈ q.divisors, |(μ d : ℝ)| * Real.sqrt ((m : ℝ) / d) := by
  intro main
  let f (a : ℕ) : ℝ := if a.Coprime q then μ a else 0
  let x (d : ℕ) : ℝ := (m : ℝ) / d
  let r (d : ℕ) : ℕ := ⌊Real.sqrt (x d)⌋₊
  let v (d : ℕ) : ℝ := ∑ a ∈ Icc 1 (r d), f a * (⌊x d / (a : ℝ) ^ 2⌋₊ : ℝ)
  have hf (a : ℕ) : |f a| ≤ 1 := by
    by_cases h : a.Coprime q
    · simp only [f, ite_eq_left h]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
    · simp [f, h]
  have heq :
      (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2) =
      ∑ d ∈ q.divisors, ∑ a ∈ (Icc 1 m).filter (fun a => a.Coprime q),
        (μ a : ℝ) * (μ d : ℝ) * (m / (a ^ 2 * d) : ℕ) := by
    have h := congrArg (fun n : ℤ => (n : ℝ)) (sum_coprime_moebius_sq_eq_double_floor hq m)
    push_cast at h
    exact h
  have hrew (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ a ∈ (Icc 1 m).filter (fun a => a.Coprime q),
        (μ a : ℝ) * (μ d : ℝ) * (m / (a ^ 2 * d) : ℕ)) = (μ d : ℝ) * v d := by
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hx : 0 ≤ x d := by dsimp [x]; positivity
    have hxm : x d ≤ m := by
      apply div_le_self (Nat.cast_nonneg m)
      exact_mod_cast hdpos
    have hr : r d ≤ m := by
      apply Nat.floor_le_of_le
      have hmx : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        by_cases hm : m = 0
        · simp [hm]
        · have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
          nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr h₁) (Nat.cast_nonneg (α := ℝ) m)]
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg m, hxm.trans hmx⟩
    have hfloor (a : ℕ) : ⌊x d / (a : ℝ) ^ 2⌋₊ = m / (a ^ 2 * d) := by
      dsimp only [x]
      rw [← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_div_eq_div, Nat.div_div_eq_div_mul,
        Nat.mul_comm d]
    calc
      _ = (μ d : ℝ) * ∑ a ∈ Icc 1 m, f a * (⌊x d / (a : ℝ) ^ 2⌋₊ : ℝ) := by
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [hfloor]
        by_cases h : a.Coprime q
        · simp only [f, ite_eq_left h]
          ring
        · simp only [f, ite_eq_right h, zero_mul, mul_zero]
      _ = _ := by
        congr 1
        symm
        refine sum_subset (Icc_subset_Icc_right hr) fun a ha ham => ?_
        have ha₁ := (mem_Icc.mp ha).1
        have ha₀ : (0 : ℝ) < a := by exact_mod_cast ha₁
        have har : r d < a := by
          by_contra! h
          exact ham (mem_Icc.mpr ⟨ha₁, h⟩)
        have hsa : Real.sqrt (x d) < (a : ℝ) := (Nat.floor_lt (Real.sqrt_nonneg _)).mp (by
          change ⌊Real.sqrt (x d)⌋₊ < a
          exact har)
        have hpow : x d < (a : ℝ) ^ 2 := by
          have hsq := Real.sq_sqrt hx
          calc
            x d = Real.sqrt (x d) ^ 2 := hsq.symm
            _ < (a : ℝ) ^ 2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) ha₀.le).mpr hsa
        rw [Nat.floor_eq_zero.mpr ((div_lt_one (sq_pos_of_pos ha₀)).mpr hpow),
          Nat.cast_zero, mul_zero]
  rw [heq, sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ q.divisors, |(∑ a ∈ (Icc 1 m).filter (fun a => a.Coprime q),
        (μ a : ℝ) * (μ d : ℝ) * (m / (a ^ 2 * d) : ℕ)) - (μ d : ℝ) * x d * main| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ q.divisors, 3 * (|(μ d : ℝ)| * Real.sqrt (x d)) := by
      refine sum_le_sum fun d hd => ?_
      rw [hrew d hd, mul_assoc, ← mul_sub, abs_mul]
      have hX : 0 ≤ x d := by dsimp [x]; positivity
      have hV : |v d - x d * main| ≤ 3 * Real.sqrt (x d) := weighted_square_floor_error_nonneg hX f hf
      convert mul_le_mul_of_nonneg_left hV (abs_nonneg (μ d : ℝ)) using 1
      ring
    _ = _ := by rw [mul_sum]

/-- The coprime Möbius reciprocal square series, multiplied by the omitted
Euler factors, is six over pi squared. Graham 1978, page 88, Lemma 3. -/
theorem coprime_moebius_reciprocal_square_mul_factors {q : ℕ} (hq : q ≠ 0) :
    (∑' a : ℕ, (if a.Coprime q then (μ a : ℝ) else 0) / (a : ℝ) ^ 2) *
      (∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) = 6 / Real.pi ^ 2 := by
  have : NeZero q := ⟨hq⟩
  let χ : DirichletCharacter ℂ q := 1
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hχ (n : ℕ) : χ n = if n.Coprime q then 1 else 0 := by
    unfold χ
    by_cases hn : n.Coprime q
    · rw [ite_eq_left hn]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
    · rw [ite_eq_right hn]
      exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hn)
  have h1 (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
  have hL := DirichletCharacter.LSeries_changeLevel (one_dvd q)
    (1 : DirichletCharacter ℂ 1) hs
  rw [DirichletCharacter.changeLevel_one,
    LSeries_congr (g := 1) (fun {n} _ => h1 n), LSeries_one_eq_riemannZeta hs,
    riemannZeta_two] at hL
  have hp (p : ℕ) : (p : ℂ) ^ (-(2 : ℂ)) = ((p : ℂ) ^ (2 : ℕ))⁻¹ := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp_rw [h1, one_mul, hp] at hL
  have hμ : LSeries ((fun n : ℕ => χ n) * fun n => (μ n : ℂ)) 2 =
      Complex.ofReal (∑' n : ℕ, (if n.Coprime q then (μ n : ℝ) else 0) / (n : ℝ) ^ 2) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_of_ne_zero' (by norm_num), Pi.mul_apply, hχ n, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    congr 1
    split_ifs <;> simp
  have hinv := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [hμ] at hinv
  change LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ q) n) 2 * _ = 1 at hinv
  rw [hL] at hinv
  apply Complex.ofReal_injective
  push_cast
  apply (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).2
  rw [Complex.ofReal_tsum] at hinv
  push_cast at hinv
  linear_combination 6 * hinv

/-- The finite Möbius divisor sum is the totient density in the squarefree count.
Graham 1978, page 88, Lemma 3. -/
theorem moebius_divisor_sum_eq_totient_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (μ d : ℝ) / d) =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hcard : ((Icc 1 q).filter (fun n => n.Coprime q)).card = q.totient := by
    have hinterval : Icc 1 q = Ico 1 (1 + q) := by
      ext n
      simp only [mem_Icc, mem_Ico]
      omega
    simpa only [hinterval, Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient q 1
  have hdensity : (q.totient : ℝ) =
      (q : ℝ) * ∑ d ∈ q.divisors, (μ d : ℝ) / d := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (card_coprime_eq_moebius_floor hq q)
    rw [hcard] at h
    push_cast at h
    rw [h, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [← Int.natCast_ediv, Int.cast_natCast,
      Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by
        exact_mod_cast (Nat.pos_of_mem_divisors hd).ne' : (d : ℝ) ≠ 0)]
    ring
  have htotient := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at htotient
  rw [hdensity] at htotient
  exact mul_left_cancel₀ (by exact_mod_cast hq) htotient

/-- Evaluation of the main term of Graham 1978, page 88, Lemma 3. -/
theorem coprime_squarefree_count_main {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (∑ d ∈ q.divisors, (μ d : ℝ) * ((m : ℝ) / d)) *
      (∑' a : ℕ, (if a.Coprime q then (μ a : ℝ) else 0) / (a : ℝ) ^ 2) =
      (m : ℝ) * (6 / Real.pi ^ 2) * ∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1) := by
  let A := ∑' a : ℕ, (if a.Coprime q then (μ a : ℝ) else 0) / (a : ℝ) ^ 2
  have hsum : (∑ d ∈ q.divisors, (μ d : ℝ) * ((m : ℝ) / d)) =
      (m : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← moebius_divisor_sum_eq_totient_density hq, mul_sum]
    exact sum_congr rfl fun d _ => by ring
  have hfactors :
      (∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
        (∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1)) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have hp₁ : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp₀.ne', hp₁]
    ring
  rw [hsum, ← hfactors]
  change (m : ℝ) * ((∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) *
        (∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1))) * A = _
  rw [show 6 / Real.pi ^ 2 = A * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) from
    (coprime_moebius_reciprocal_square_mul_factors hq).symm]
  ring

/-- The divisor factor in the error of Graham 1978, page 88, Lemma 3.
Each factor comes from choosing whether to include one prime divisor. -/
theorem squarefree_divisor_reciprocal_root_sum {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, |(μ d : ℝ)| * (Real.sqrt (d : ℝ))⁻¹) =
      ∏ p ∈ q.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹) := by
  classical
  let S := q.divisors.filter Squarefree
  have hS : (∑ d ∈ q.divisors, |(μ d : ℝ)| * (Real.sqrt (d : ℝ))⁻¹) =
      ∑ d ∈ S, (Real.sqrt (d : ℝ))⁻¹ := by
    rw [show S = q.divisors.filter Squarefree from rfl, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Squarefree d
    · rw [ite_eq_left hd]
      have hμ : |μ d| = 1 := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd
      have hμR : |(μ d : ℝ)| = 1 := by exact_mod_cast hμ
      rw [hμR, one_mul]
    · simp [hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  rw [hS, prod_one_add]
  refine sum_nbij' Nat.primeFactors (fun t : Finset ℕ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hdq := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    exact mem_powerset.mpr (Nat.primeFactors_mono hdq hq)
  · intro t ht
    have htp (p : ℕ) (hp : p ∈ t) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
    have hdiv := (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd q)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hq⟩, ?_⟩
    refine Finset.squarefree_prod_of_pairwise_isCoprime (f := id)
      (fun p hp r hr hpr => ?_) fun p hp => (htp p hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (htp p hp) (htp r hr)).mpr hpr)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro t ht
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  · intro d hd
    rw [prod_inv_distrib, ← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2]

/-- Graham 1978, page 88, Lemma 3 for positive modulus and natural cutoff.
The constant three comes from the floor and tail estimates. -/
theorem coprime_squarefree_count_graham {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    |(∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) ^ 2) -
      (m : ℝ) * (6 / Real.pi ^ 2) * (∏ p ∈ q.primeFactors, (p : ℝ) / (p + 1))| ≤
      3 * Real.sqrt (m : ℝ) * (∏ p ∈ q.primeFactors, (1 + (Real.sqrt (p : ℝ))⁻¹)) := by
  have h := coprime_squarefree_count_error hq m
  dsimp only at h
  rw [coprime_squarefree_count_main hq m] at h
  refine h.trans_eq ?_
  rw [← squarefree_divisor_reciprocal_root_sum hq]
  simp only [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Real.sqrt_div (Nat.cast_nonneg m), div_eq_mul_inv]
  ring

end LeanLab.LPZ2007.SplitDensity837

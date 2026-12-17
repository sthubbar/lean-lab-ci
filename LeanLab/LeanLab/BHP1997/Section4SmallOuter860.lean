/-
P0069 pages 24, 26 and 27. The Section 4 height bound in the
small outer-scale range.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Section4ZeroOuter860
namespace LeanLab.BHP1997.LowerSupply795
open Classical Complex Filter MeasureTheory DecompC165b Decomp312c Decomp528a
open scoped Interval

/-- P0069 page 26, display 4.7. The tapered Möbius block is the exact
weighted sum of divisibility indicators indexed by both dyadic factors
and the truncated primorial divisor. -/
theorem section4Block_eq_periodic_sum {x : ℝ} (hx : 0 ≤ x) (ε m n : ℝ)
    (a b : ℝ → ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    let M := x ^ m
    let N := x ^ n
    let D := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))
    let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
    section4Block ε m n a b x k =
      ∑ p ∈ P, a x p.1 * b x p.2.1 * (ArithmeticFunction.moebius p.2.2 : ℝ) *
        (if p.1 * p.2.1 * p.2.2 ∣ k then taper x k else 0) := by
  intro M N D P
  let Z := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let G := x ^ (ε / 12)
  let S := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let T := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  change taper x k * finiteConvolution M N (a x) (b x) (fun l => truncatedRough l Z G) k = _
  rw [Decomp528g.finiteConvolution_eq_dyadic (Real.rpow_nonneg hx m)
    (Real.rpow_nonneg hx n) _ _ _ hk]
  change taper x k * (∑ i ∈ S, ∑ j ∈ T, if i * j ∣ k then a x i * b x j *
    truncatedRough (k / (i * j)) Z G else 0) =
      ∑ p ∈ S ×ˢ (T ×ˢ D), a x p.1 * b x p.2.1 * (ArithmeticFunction.moebius p.2.2 : ℝ) *
        (if p.1 * p.2.1 * p.2.2 ∣ k then taper x k else 0)
  rw [Finset.mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i * j ∣ k
  · have hkij : k / (i * j) ≠ 0 := by
      intro h0
      exact hk (by rw [← Nat.div_mul_cancel hij, h0, zero_mul])
    rw [ite_eq_left hij, truncatedRough_eq_primorial_divisor_sum hkij, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have he : d ∣ k / (i * j) ↔ i * j * d ∣ k := Nat.dvd_div_iff_mul_dvd hij
    by_cases hdp : i * j * d ∣ k
    · rw [ite_eq_left hdp, ite_eq_left (he.mpr hdp)]
      ring
    · simp only [ite_eq_right hdp, ite_eq_right (mt he.mp hdp), mul_zero]
  · simp only [ite_eq_right hij, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hf : ¬ i * j * d ∣ k := fun hd => hij ((dvd_mul_right (i * j) d).trans hd)
    rw [ite_eq_right hf, mul_zero]

/-- The norm of the tapered three-factor block is bounded by the sum
over the periodic polynomials in its divisor expansion, weighted by
the outer coefficient magnitudes. P0069 page 26, display 4.7, and
page 27, the product after display 4.12. -/
theorem section4Block_polynomial_le_periodic_sum {x : ℝ} (hx : 0 ≤ x) (ε m n t : ℝ)
    (a b : ℝ → ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    let M := x ^ m
    let N := x ^ n
    let D := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))
    let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ≤
      ∑ p ∈ P, |a x p.1| * |b x p.2.1| *
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (taper x k : ℂ) * (if p.1 * p.2.1 * p.2.2 ∣ k then χ (k : ZMod q) else 0) /
            (k : ℂ) ^ Thm4.half t‖ := by
  intro M N D P
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let w (p : ℕ × ℕ × ℕ) := ((a x p.1 * b x p.2.1 *
    (ArithmeticFunction.moebius p.2.2 : ℝ) : ℝ) : ℂ)
  let F (p : ℕ × ℕ × ℕ) (k : ℕ) : ℂ :=
    (taper x k : ℂ) * (if p.1 * p.2.1 * p.2.2 ∣ k then χ (k : ZMod q) else 0) /
      (k : ℂ) ^ Thm4.half t
  have hsum :
      (∑ k ∈ S, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t) = ∑ p ∈ P, w p * ∑ k ∈ S, F p k := by
    calc
      _ = ∑ k ∈ S, ∑ p ∈ P, w p * F p k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1).ne'
        rw [section4Block_eq_periodic_sum hx ε m n a b hk0, Complex.ofReal_sum,
          Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [w, F]
        by_cases hp : p.1 * p.2.1 * p.2.2 ∣ k
        · simp only [ite_eq_left hp, Complex.ofReal_mul, div_eq_mul_inv]
          ring
        · simp only [ite_eq_right hp, mul_zero, Complex.ofReal_zero, zero_mul, zero_div]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  change ‖∑ k ∈ S, _‖ ≤ ∑ p ∈ P, |a x p.1| * |b x p.2.1| * ‖∑ k ∈ S, F p k‖
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hμ : |(ArithmeticFunction.moebius p.2.2 : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2.2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ)
    (norm_nonneg _)

private theorem dyadic_index_weighted_sum_le {x M : ℝ} (hx : 2 ≤ x)
    (hlog : 1 ≤ Real.log x) (hM : 1 ≤ M) (hMx : M ≤ x) (a : ℕ → ℝ) (B : ℝ)
    (ha : ∀ k, |a k| ≤ (k.divisors.card : ℝ) ^ B) :
    (∑ k ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, |a k| * (k : ℝ)) ≤
      (2 * M) ^ 2 * (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) := by
  let S := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  have hM0 : 0 ≤ M := by linarith
  have hmass := (Decomp528g.dyadic_coefficient_sums_log hx hlog hM hMx a B ha).2
  change (∑ k ∈ S, |a k| * (k : ℝ)) ≤ _
  calc
    _ ≤ 2 * M * (∑ k ∈ S, |a k|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hk2 : (k : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans
        (Nat.floor_le (by positivity))
      exact (mul_le_mul_of_nonneg_left hk2 (abs_nonneg _)).trans_eq (mul_comm _ _)
    _ ≤ 2 * M * (2 * M * (3 * Real.log x) ^ (2 ^ ⌈B⌉₊)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

private theorem sum_product3_mul {ι κ ι₃ : Type*}
    (s : Finset ι) (t : Finset κ) (u : Finset ι₃) (f : ι → ℝ) (g : κ → ℝ) (h : ι₃ → ℝ) :
    ∑ p ∈ s ×ˢ (t ×ˢ u), f p.1 * g p.2.1 * h p.2.2 =
      (∑ i ∈ s, f i) * (∑ j ∈ t, g j) * ∑ k ∈ u, h k := by
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The reciprocal and ordinary period sums of the divisor expansion
are controlled by the harmonic divisor bounds for the dyadic factors.
P0069 page 27, displays 4.10 and 4.13. -/
theorem block_period_sums {x M N G : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ Real.log x)
    (hM : 1 ≤ M) (hMx : M ≤ x) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hG : 1 ≤ G) (hGx : G ≤ x) (z B : ℝ) (a b : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ k, |b k| ≤ (k.divisors.card : ℝ) ^ B) :
    let D := (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ G)
    let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
    let H := (3 * Real.log x) ^ (2 ^ ⌈B⌉₊)
    (∑ p ∈ P, |a p.1| * |b p.2.1| * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)⁻¹) ≤
      H ^ 2 * (8 * Real.log x) ∧
    (∑ p ∈ P, |a p.1| * |b p.2.1| * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) ≤
      16 * (M ^ 2 * N ^ 2 * G ^ 2) * H ^ 2 := by
  intro D P H
  obtain ⟨hsmall, hlarge⟩ := truncated_divisor_period_sums (Thm2.primorialBelow z) hG
  have hlogG : 1 + Real.log G ≤ 2 * Real.log x := by
    linarith [Real.log_le_log (zero_lt_one.trans_le hG) hGx]
  have hrecip : (∑ d ∈ D, (d : ℝ)⁻¹) ≤ 8 * Real.log x := calc
    _ = 4 * (∑ d ∈ D, ((4 * d : ℕ) : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      push_cast
      rw [mul_inv, ← mul_assoc, show (4 : ℝ) * 4⁻¹ = 1 by norm_num, one_mul]
    _ ≤ 4 * (1 + Real.log G) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ ≤ _ := by linarith
  have hmass : (∑ d ∈ D, (d : ℝ)) ≤ G ^ 2 := by
    have hsum : (∑ d ∈ D, ((4 * d : ℕ) : ℝ)) = 4 * ∑ d ∈ D, (d : ℝ) := by
      simp only [Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsum] at hlarge
    linarith
  have hMa := (Decomp528g.dyadic_coefficient_sums_log hx hL hM hMx a B ha).1
  have hNb := (Decomp528g.dyadic_coefficient_sums_log hx hL hN hNx b B hb).1
  have hMa' := dyadic_index_weighted_sum_le hx hL hM hMx a B ha
  have hNb' := dyadic_index_weighted_sum_le hx hL hN hNx b B hb
  let S := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let T := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  constructor
  · calc
      _ = (∑ i ∈ S, |a i| / (i : ℝ)) * (∑ j ∈ T, |b j| / (j : ℝ)) *
            (∑ d ∈ D, (d : ℝ)⁻¹) := by
        rw [← sum_product3_mul]
        apply Finset.sum_congr rfl
        intro p _
        simp only [Nat.cast_mul, mul_inv, div_eq_mul_inv]
        ring
      _ ≤ H * H * (8 * Real.log x) := by gcongr
      _ = _ := by ring
  · calc
      _ = (∑ i ∈ S, |a i| * (i : ℝ)) * (∑ j ∈ T, |b j| * (j : ℝ)) *
            (∑ d ∈ D, (d : ℝ)) := by
        rw [← sum_product3_mul]
        apply Finset.sum_congr rfl
        intro p _
        push_cast
        ring
      _ ≤ ((2 * M) ^ 2 * H) * ((2 * N) ^ 2 * H) * G ^ 2 := by gcongr
      _ = _ := by ring

/-- The total magnitude of the truncated Möbius coefficient expansion
is bounded by the ordinary dyadic sums and the divisor cutoff.
P0069 pages 26 and 27, display 4.7 and the polynomial after 4.12. -/
private theorem block_coefficient_mass_le {x M N G : ℝ} (hx : 2 ≤ x) (hL : 1 ≤ Real.log x)
    (hM : 1 ≤ M) (hMx : M ≤ x) (hN : 1 ≤ N) (hNx : N ≤ x)
    (hG0 : 0 ≤ G) (z B : ℝ) (a b : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ k, |b k| ≤ (k.divisors.card : ℝ) ^ B) :
    let D := (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ G)
    let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
    let H := (3 * Real.log x) ^ (2 ^ ⌈B⌉₊)
    (∑ p ∈ P, |a p.1| * |b p.2.1|) ≤ 4 * (M * N * G) * H ^ 2 := by
  intro D P H
  have hD : D ⊆ Finset.Icc 1 ⌊G⌋₊ := by
    intro d hd
    obtain ⟨hmem, hcut⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hmem, Nat.le_floor hcut⟩
  have hcard : (D.card : ℝ) ≤ G := by
    calc
      _ ≤ ((Finset.Icc 1 ⌊G⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hD
      _ = ⌊G⌋₊ := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.floor_le hG0
  let S := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let T := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  have hMa := (Decomp528g.dyadic_coefficient_sums_log hx hL hM hMx a B ha).2
  have hNb := (Decomp528g.dyadic_coefficient_sums_log hx hL hN hNx b B hb).2
  calc
    _ = (∑ i ∈ S, |a i|) * (∑ j ∈ T, |b j|) * (D.card : ℝ) := by
      simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat] using
        sum_product3_mul S T D (fun i => |a i|) (fun j => |b j|) (fun _ => 1)
    _ ≤ (2 * M * H) * (2 * N * H) * G := by gcongr
    _ = _ := by ring

/-- The tapered block satisfies the height integral when the sum of the
outer exponents is below one tenth plus five quarters of epsilon.
P0069 page 24, display 4.1, and pages 26 and 27, Lemma 12. -/
theorem section4Block_small_outer_scales_meanValue41_extended {ε m n : ℝ}
    (hε : 0 < ε) (hεu : ε < 1 / 10) (hm : 0 ≤ m) (hn : 0 ≤ n) (hsize : m + n < 1 / 10 + 5 * ε / 4)
    (B : ℝ) (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    MeanValue41 ε (section4Block ε m n a b) := by
  intro A _
  let R : ℕ := 2 ^ ⌈B⌉₊
  let A' := A + (2 * (R : ℝ) + 1)
  let E := (2 / 5 : ℝ) + m + n - 5 * ε / 4
  let F := (3 : ℝ) ^ (R * 2)
  obtain ⟨K, C, X, hK, hC, h⟩ := tapered_divisor_supported_height_integral hε hεu A'
  have hθ : (0 : ℝ) < 0.45 - 2 * ε / 3 := by linarith
  have hδ : 0 < (1 / 2 : ℝ) - E := by dsimp only [E]; linarith
  have hLog := (isLittleO_log_rpow_rpow_atTop (2 * A + 2 * (R : ℝ)) hδ).bound
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨F * (8 * K + 4 * C), eventually_atTop.mp ?_⟩
  filter_upwards [hLog, eventually_ge_atTop X, eventually_ge_atTop (Real.exp 1),
    Decomp312aSupplyAdd.eventually_lower_le_upper hθ] with x hLog hxX hx horder
  intro q hq hqlog χ σ hσ
  let lo := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  let hi := x ^ (0.45 - 2 * ε / 3)
  let L := Real.log x
  let H := (3 * L) ^ R
  let G := x ^ (ε / 12)
  let M := x ^ m
  let N := x ^ n
  let Z := Real.exp (L ^ (9 / 10 : ℝ))
  let D := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ G)
  let P := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ ×ˢ D)
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let s (p : ℕ × ℕ × ℕ) := p.1 * p.2.1 * p.2.2
  let w (p : ℕ × ℕ × ℕ) := |a x p.1| * |b x p.2.1|
  let c (p : ℕ × ℕ × ℕ) (k : ℕ) : ℂ := if s p ∣ k then χ (k : ZMod q) else 0
  let g (p : ℕ × ℕ × ℕ) (t : ℝ) :=
    ‖∑ k ∈ S, (taper x k : ℂ) * c p k / (k : ℂ) ^ Thm4.half (σ * t)‖
  let f (t : ℝ) :=
    ‖∑ k ∈ S, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
      (k : ℂ) ^ Thm4.half (σ * t)‖
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx2 : 2 ≤ x := (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hG : 1 ≤ G := Real.one_le_rpow hx1 (by positivity)
  have hGx : G ≤ x := by
    simpa only [G, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show ε / 12 ≤ 1 by linarith)
  have hM : 1 ≤ M := Real.one_le_rpow hx1 hm
  have hMx : M ≤ x := by
    simpa only [M, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show m ≤ 1 by linarith)
  have hN : 1 ≤ N := Real.one_le_rpow hx1 hn
  have hNx : N ≤ x := by
    simpa only [N, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show n ≤ 1 by linarith)
  have hlog : L ^ (2 * A + 2 * (R : ℝ)) ≤ x ^ ((1 / 2 : ℝ) - E) := by
    simpa only [L, E, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hLog
  have hrecip := (block_period_sums hx2 hL hM hMx hN hNx hG hGx Z B (a x) (b x) (ha x) (hb x)).1
  have hmass := block_coefficient_mass_le hx2 hL hM hMx hN hNx
    (zero_le_one.trans hG) Z B (a x) (b x) (ha x) (hb x)
  have hpoint (t : ℝ) : f t ≤ ∑ p ∈ P, w p * g p t :=
    section4Block_polynomial_le_periodic_sum hx0.le ε m n (σ * t) a b χ
  have hf : Continuous f := Decomp312aSupplyAdd.integrand_continuous _ x σ χ
  have hg (p : ℕ × ℕ × ℕ) : Continuous (g p) := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun y k => if s p ∣ k then taper y k else 0) x σ χ
    convert hcont using 2
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : s p ∣ k <;> simp [c, h]
  have hsumCont : Continuous (fun t => ∑ p ∈ P, w p * g p t) :=
    continuous_finsetSum _ (fun p _ => continuous_const.mul (hg p))
  have hI := intervalIntegral.integral_mono_on (μ := volume) horder (hf.intervalIntegrable lo hi)
    (hsumCont.intervalIntegrable lo hi) (fun t _ => hpoint t)
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => ((hg p).intervalIntegrable lo hi).const_mul (w p))] at hI
  simp_rw [intervalIntegral.integral_const_mul] at hI
  have hP (p : ℕ × ℕ × ℕ) (hp : p ∈ P) :
      (∫ t in lo..hi, g p t) ≤
        K * (s p : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * q * x ^ (0.4 - 4 * ε / 3) := by
    have hp' := Finset.mem_product.mp hp
    have hp'' := Finset.mem_product.mp hp'.2
    have hi0 : 0 < p.1 := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp'.1).1
    have hj0 : 0 < p.2.1 := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hp''.1).1
    have hd0 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hp''.2).1
    have hs : 0 < s p := Nat.mul_pos (Nat.mul_pos hi0 hj0) hd0
    have hq0 : 0 < q := by omega
    exact h x hxX q (s p) hq0 hs χ σ hσ
  have htotal : (∑ p ∈ P, w p * ∫ t in lo..hi, g p t) ≤
      K * (H ^ 2 * (8 * L)) * x ^ (1 / 2 : ℝ) * L ^ (-A') +
        C * q * (4 * (M * N * G) * H ^ 2) * x ^ (0.4 - 4 * ε / 3) := by
    calc
      _ ≤ ∑ p ∈ P, w p * (K * (s p : ℝ)⁻¹ * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * q * x ^ (0.4 - 4 * ε / 3)) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hP p hp) (by positivity)
      _ = K * (∑ p ∈ P, w p * (s p : ℝ)⁻¹) * x ^ (1 / 2 : ℝ) * L ^ (-A') +
          C * q * (∑ p ∈ P, w p) * x ^ (0.4 - 4 * ε / 3) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro p _
          ring
        · apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ _ := by gcongr
  have hH2 : H ^ 2 = F * L ^ (2 * (R : ℝ)) := by
    rw [show H ^ 2 = (3 * L) ^ (R * 2) from (pow_mul _ _ _).symm, mul_pow]
    congr 1
    rw [← Real.rpow_natCast]
    push_cast
    ring
  have hLmul : L ^ (2 * (R : ℝ)) * L * L ^ (-A') = L ^ (-A) := calc
    _ = L ^ (2 * (R : ℝ)) * L ^ (1 : ℝ) * L ^ (-A') := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; dsimp [A']; ring
  have hmain : K * (H ^ 2 * (8 * L)) * x ^ (1 / 2 : ℝ) * L ^ (-A') =
      F * (8 * K) * x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [hH2]
    calc
      _ = F * (8 * K) * x ^ (1 / 2 : ℝ) * (L ^ (2 * (R : ℝ)) * L * L ^ (-A')) := by ring
      _ = _ := by rw [hLmul]
  have hE : M * N * G * x ^ (0.4 - 4 * ε / 3) = x ^ E := by
    simp only [M, N, G, ← Real.rpow_add hx0]
    congr 1
    dsimp only [E]
    ring
  have hqpow : (q : ℝ) * L ^ (2 * (R : ℝ)) * (M * N * G * x ^ (0.4 - 4 * ε / 3)) ≤
      x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)).mpr
    have hqL : (q : ℝ) * L ^ (2 * (R : ℝ)) * L ^ A ≤ x ^ ((1 / 2 : ℝ) - E) := calc
      _ ≤ L ^ A * L ^ (2 * (R : ℝ)) * L ^ A := by gcongr
      _ = L ^ (2 * A + 2 * (R : ℝ)) := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
      _ ≤ _ := hlog
    calc
      _ = ((q : ℝ) * L ^ (2 * (R : ℝ)) * L ^ A) *
          (M * N * G * x ^ (0.4 - 4 * ε / 3)) := by ring
      _ ≤ x ^ ((1 / 2 : ℝ) - E) * x ^ E :=
        mul_le_mul hqL hE.le (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0, sub_add_cancel]
  have herror : C * q * (4 * (M * N * G) * H ^ 2) * x ^ (0.4 - 4 * ε / 3) ≤
      F * (4 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A) := by
    rw [hH2]
    calc
      _ = (F * (4 * C)) * (q * L ^ (2 * (R : ℝ)) *
          (M * N * G * x ^ (0.4 - 4 * ε / 3))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hqpow (by positivity)).trans_eq (by ring)
  change (∫ t in lo..hi, f t) ≤ F * (8 * K + 4 * C) * x ^ (1 / 2 : ℝ) * L ^ (-A)
  rw [hmain] at htotal
  exact (hI.trans (htotal.trans (add_le_add le_rfl herror))).trans_eq (by ring)

/-- In the small outer-scale region, the exact tapered Section 4
block satisfies the height integral by periodic summation in the
free factor. P0069 page 24, display 4.1, and pages 26 and 27, Lemma 12. -/
theorem section4Block_small_outer_scales_meanValue41 {ε m n : ℝ}
    (hε : 0 < ε) (hεu : ε < 1 / 10) (hm : 0 ≤ m) (hn : 0 ≤ n) (hsize : m + n < 1 / 20)
    (B : ℝ) (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) :
    MeanValue41 ε (section4Block ε m n a b) := by
  exact section4Block_small_outer_scales_meanValue41_extended hε hεu hm hn (by linarith) B a b ha hb

end LeanLab.BHP1997.LowerSupply795

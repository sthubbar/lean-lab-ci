import LeanLab.BHP1997.DecompF9689
import LeanLab.BHP1997.Task795HilbertGap

namespace LeanLab.BHP1997.DecompC165d

open Complex DecompC165b Filter

/-- P0069 page 49, the block of the Buchstab term. The divisor sum over the
short interval can be written as a sum over the two factors and a cofactor
in the corresponding rescaled interval. -/
theorem s208_block_sum_reindex {α : Type*} [AddCommMonoid α] {Y U : ℝ}
    (hY : 0 < Y) (hU : 0 ≤ U) (R : ℕ → Prop) [DecidablePred R]
    (F : ℕ → ℕ → ℕ → ℕ → α) :
    (∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ U),
        ∑ p ∈ (k / n).primeFactors.filter R, F k n p (k / n / p)) =
      ∑ n ∈ Finset.Ioc 0 ⌊U⌋₊,
        ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p),
          ∑ r ∈ Finset.Ioc ⌊Y / (n * p : ℝ)⌋₊ ⌊2 * (Y / (n * p : ℝ))⌋₊,
            F (n * p * r) n p r := by
  classical
  let I := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let D (k : ℕ) := k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ U)
  let P (k n : ℕ) := (k / n).primeFactors.filter R
  let Ns := Finset.Ioc 0 ⌊U⌋₊
  let Ps := (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p)
  let Cof (n p : ℕ) := Finset.Ioc ⌊Y / (n * p : ℝ)⌋₊ ⌊2 * (Y / (n * p : ℝ))⌋₊
  change (∑ k ∈ I, ∑ n ∈ D k, ∑ p ∈ P k n, F k n p (k / n / p)) =
    ∑ n ∈ Ns, ∑ p ∈ Ps, ∑ r ∈ Cof n p, F (n * p * r) n p r
  simp_rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun z _ => ⟨z.2.1, ⟨z.2.2, z.1 / z.2.1 / z.2.2⟩⟩)
    (fun z _ => ⟨z.1 * z.2.1 * z.2.2, ⟨z.1, z.2.1⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n, p⟩ hk
    simp only [Finset.mem_sigma, I, D, P, Ns, Ps, Cof, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_range, Nat.mem_divisors, Nat.mem_primeFactors] at hk ⊢
    obtain ⟨⟨hk₁, hk₂⟩, ⟨⟨hnd, hk0⟩, hnU⟩, ⟨hp, hpd, _⟩, hR⟩ := hk
    have hn0 := Nat.pos_of_dvd_of_pos hnd (Nat.pos_of_ne_zero hk0)
    have hnp0 : 0 < (n * p : ℝ) := mul_pos (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr hp.pos)
    have hdiv := Nat.mul_dvd_of_dvd_div hnd hpd
    have hf : n * p * (k / n / p) = k := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hdiv]
    have hcast : (n * p : ℝ) * (↑(k / n / p : ℕ) : ℝ) = k := by exact_mod_cast hf
    have hb : p ≤ ⌊2 * Y⌋₊ := (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hk0) hnd) hn0) hpd).trans ((Nat.div_le_self _ _).trans hk₂)
    refine ⟨⟨hn0, Nat.le_floor hnU⟩, ⟨Nat.lt_succ_of_le hb, hp, hR⟩, ?_, ?_⟩
    · apply (Nat.floor_lt (div_nonneg hY.le hnp0.le)).mpr
      rw [div_lt_iff₀ hnp0, mul_comm, hcast]
      exact Nat.lt_of_floor_lt hk₁
    · apply Nat.le_floor
      rw [← mul_div_assoc, le_div_iff₀ hnp0, mul_comm, hcast]
      exact (Nat.cast_le.mpr hk₂).trans (Nat.floor_le (by positivity))
  · rintro ⟨n, p, r⟩ hz
    simp only [Finset.mem_sigma, I, D, P, Ns, Ps, Cof, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_range, Nat.mem_divisors, Nat.mem_primeFactors] at hz ⊢
    obtain ⟨⟨hn, hnU⟩, ⟨_, hp, hR⟩, hr₁, hr₂⟩ := hz
    have hnp0 : 0 < (n * p : ℝ) := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hp.pos)
    have hrlo : Y / (n * p : ℝ) < (r : ℝ) := Nat.lt_of_floor_lt hr₁
    have hr0 : 0 < r := Nat.cast_pos.mp ((div_pos hY hnp0).trans hrlo)
    have hlo : Y < (n * p * r : ℕ) := by
      have hh := (div_lt_iff₀ hnp0).mp hrlo
      push_cast
      nlinarith
    have hhi : (↑(n * p * r : ℕ) : ℝ) ≤ 2 * Y := by
      have hh := (Nat.cast_le.mpr hr₂).trans (Nat.floor_le (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ hnp0] at hh
      push_cast
      nlinarith
    have hfac : n * p * r / n = p * r := by rw [mul_assoc, Nat.mul_div_cancel_left _ hn]
    refine ⟨⟨(Nat.floor_lt hY.le).mpr hlo, Nat.le_floor hhi⟩,
      ⟨⟨⟨p * r, by ring⟩, Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hn hp.pos) hr0)⟩,
        (Nat.le_floor_iff hU).mp hnU⟩, ?_⟩
    rw [hfac]
    exact ⟨⟨hp, dvd_mul_right _ _, Nat.ne_of_gt (Nat.mul_pos hp.pos hr0)⟩, hR⟩
  · rintro ⟨k, n, p⟩ hk
    simp only [Finset.mem_sigma, D, P, Finset.mem_filter, Nat.mem_divisors,
      Nat.mem_primeFactors] at hk
    have hdiv := Nat.mul_dvd_of_dvd_div hk.2.1.1.1 hk.2.2.1.2.1
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hdiv]
  · rintro ⟨n, p, r⟩ hz
    simp only [Finset.mem_sigma, Ns, Ps, Finset.mem_filter, Finset.mem_Ioc] at hz
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.mul_pos hz.1.1 hz.2.1.2.1.pos)]
  · rintro ⟨k, n, p⟩ hk
    simp only [Finset.mem_sigma, D, P, Finset.mem_filter, Nat.mem_divisors,
      Nat.mem_primeFactors] at hk
    have hdiv := Nat.mul_dvd_of_dvd_div hk.2.1.1.1 hk.2.2.1.2.1
    have hf : n * p * (k / n / p) = k := by rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hdiv]
    rw [hf]

/-- P0069 page 49, pointwise form of the block. A bound for each rough
cofactor polynomial yields a bound for the coupled block by the two
harmonic sums over n and p. -/
theorem s208_block_norm_of_rough {Y U : ℝ} (hY : 0 < Y) (hU : 0 ≤ U)
    (R : ℕ → Prop) [DecidablePred R] (a : ℕ → ℝ) (q : ℕ) (t K : ℝ)
    (hrough :
      ∀ n ∈ Finset.Ioc 0 ⌊U⌋₊,
        ∀ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p),
          ‖∑ r ∈ Finset.Ioc ⌊Y / (n * p : ℝ)⌋₊ ⌊2 * (Y / (n * p : ℝ))⌋₊,
            (upperRough r p : ℂ) * (1 : DirichletCharacter ℂ q) (r : ZMod q) /
              (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * (Y / (n * p : ℝ)) ^ (1 / 2 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      ((∑ n ∈ k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ U),
        a n * ∑ p ∈ (k / n).primeFactors.filter R, upperRough (k / n / p) p : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ q) (k : ZMod q) / (k : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      K * Y ^ (1 / 2 : ℝ) * (∑ n ∈ Finset.Ioc 0 ⌊U⌋₊, |a n| / (n : ℝ)) *
        ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p), 1 / (p : ℝ) := by
  classical
  let χ : DirichletCharacter ℂ q := 1
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let Ns := Finset.Ioc 0 ⌊U⌋₊
  let Ps := (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p)
  let Cof (n p : ℕ) := Finset.Ioc ⌊Y / (n * p : ℝ)⌋₊ ⌊2 * (Y / (n * p : ℝ))⌋₊
  let W (n p : ℕ) : ℂ := (a n : ℂ) * χ ((n * p : ℕ) : ZMod q) / ((n * p : ℕ) : ℂ) ^ s
  let G (n p : ℕ) : ℂ := ∑ r ∈ Cof n p, (upperRough r p : ℂ) * χ (r : ZMod q) / (r : ℂ) ^ s
  have hf (n p r : ℕ) :
      (a n : ℂ) * (upperRough r p : ℂ) * χ ((n * p * r : ℕ) : ZMod q) /
        ((n * p * r : ℕ) : ℂ) ^ s =
      W n p * ((upperRough r p : ℂ) * χ (r : ZMod q) / (r : ℂ) ^ s) := by
    let d := n * p
    change (a n : ℂ) * (upperRough r p : ℂ) * χ ((d * r : ℕ) : ZMod q) / ((d * r : ℕ) : ℂ) ^ s =
      ((a n : ℂ) * χ (d : ZMod q) / (d : ℂ) ^ s) *
        ((upperRough r p : ℂ) * χ (r : ZMod q) / (r : ℂ) ^ s)
    have hpow : ((d * r : ℕ) : ℂ) ^ s = (d : ℂ) ^ s * (r : ℂ) ^ s := by
      rw [Nat.cast_mul]
      simpa only [Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg r) s
    rw [Nat.cast_mul (α := ZMod q), map_mul, hpow, div_mul_div_comm]
    ring
  have hreindex := s208_block_sum_reindex hY hU R (fun k n p r =>
    (a n : ℂ) * (upperRough r p : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ s)
  change ‖_‖ ≤ K * Y ^ (1 / 2 : ℝ) * (∑ n ∈ Ns, |a n| / (n : ℝ)) *
    (∑ p ∈ Ps, 1 / (p : ℝ))
  conv_lhs =>
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [hreindex]
    simp only [hf, ← Finset.mul_sum]
  change ‖∑ n ∈ Ns, ∑ p ∈ Ps, W n p * G n p‖ ≤ _
  have hterm (n : ℕ) (hn : n ∈ Ns) (p : ℕ) (hp : p ∈ Ps) :
      ‖W n p * G n p‖ ≤ K * Y ^ (1 / 2 : ℝ) * (|a n| / (n : ℝ)) * (1 / (p : ℝ)) := by
    have hn0 := (Finset.mem_Ioc.mp hn).1
    have hp0 := (Finset.mem_filter.mp hp).2.1.pos
    have hd0 : 0 < (n * p : ℝ) := mul_pos (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr hp0)
    have hs : s.re = 1 / 2 := by norm_num [s, Complex.mul_re]
    have hW : ‖W n p‖ ≤ |a n| / (n * p : ℝ) ^ (1 / 2 : ℝ) := by
      unfold W
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (Nat.mul_pos hn0 hp0), hs, Nat.cast_mul (α := ℝ)]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hd0.le _)
      exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (abs_nonneg (a n))).trans_eq (mul_one _)
    have hG : ‖G n p‖ ≤ K * (Y / (n * p : ℝ)) ^ (1 / 2 : ℝ) := hrough n hn p hp
    have hhalf : (n * p : ℝ) ^ (1 / 2 : ℝ) * (n * p : ℝ) ^ (1 / 2 : ℝ) = n * p := by
      rw [← Real.rpow_add hd0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc
      _ ≤ (|a n| / (n * p : ℝ) ^ (1 / 2 : ℝ)) * (K * (Y / (n * p : ℝ)) ^ (1 / 2 : ℝ)) := by
        rw [norm_mul]
        exact mul_le_mul hW hG (norm_nonneg _) (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hd0.le _))
      _ = K * Y ^ (1 / 2 : ℝ) * (|a n| / (n : ℝ)) * (1 / (p : ℝ)) := by
        rw [Real.div_rpow hY.le hd0.le, ← mul_div_assoc, div_mul_div_comm, hhalf]
        field_simp
  calc
    _ ≤ ∑ n ∈ Ns, ∑ p ∈ Ps, ‖W n p * G n p‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ Ns, ∑ p ∈ Ps, K * Y ^ (1 / 2 : ℝ) * (|a n| / (n : ℝ)) * (1 / (p : ℝ)) :=
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun p hp => hterm n hn p hp
    _ = _ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]

/-- P0069 page 49. The reciprocal height estimate for each rough
cofactor yields the same height decay for the exact coupled coefficient. -/
theorem s208_block_pointwise_inverse_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ P q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
      |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
      ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) * Real.log x ^ ((2 ^ (⌈B⌉₊ : ℕ) : ℕ) + 2 : ℝ) / |t| := by
  classical
  obtain ⟨C₀, hC₀⟩ := ha
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208b_rough_long_inverse_height hε hε8
  let θ : ℝ := 11 / 20 + ε
  let β : ℝ := 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; norm_num at hε8 ⊢; linarith
  have hβ1 : β ≤ 1 := by dsimp [β]; norm_num; linarith
  have hsum : β + upperC1 ε ≤ 2 / 3 := by dsimp [β, upperC1]; norm_num; linarith
  have hc1 : upperC1 ε ≤ 1 / 3 := by unfold upperC1; norm_num; linarith
  let j : ℕ := ⌈B⌉₊
  let ν : ℕ := 2 ^ j
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ^ (-(1 / 10 : ℝ)) ≤ θ / 3 :=
    Real.tendsto_log_atTop.eventually
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
        (eventually_le_nhds (show 0 < θ / 3 by positivity)))
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hev
  refine ⟨b, hb, 3 * K * |C₀| * (2 : ℝ) ^ ν, max (Real.exp 1) (max X Z), by positivity, ?_⟩
  intro x hx P q hq hqQ t htlo hthi
  have hxE := (le_max_left _ _).trans hx
  have hxXZ := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxE
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let L := Real.log x
  let Y := x ^ θ
  let U := Y ^ β
  let E := Real.exp (L ^ (9 / 10 : ℝ))
  let R (p : ℕ) : Prop :=
    ((E ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC1 ε) ∧ Y ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)
  let Ns := Finset.Ioc 0 ⌊U⌋₊
  let Ps := (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p => p.Prime ∧ R p)
  let T := K * L / |t|
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxE
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 hθ.le
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hU0 : 0 ≤ U := Real.rpow_nonneg hY0.le _
  have hU : U ≤ Y := by
    change Y ^ β ≤ Y
    calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 hβ1
      _ = _ := Real.rpow_one _
  have hYx : Y ≤ x := by
    change x ^ θ ≤ x
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
      _ = _ := Real.rpow_one _
  have hT0 : 0 ≤ T := by positivity
  have hE : E ≤ Y ^ (1 / 3 : ℝ) := by
    unfold E Y
    rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    calc
      _ = L ^ (1 : ℝ) * L ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_add hL0, show (1 : ℝ) + -(1 / 10) = 9 / 10 by norm_num]
      _ ≤ L * (θ / 3) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (hZ x ((le_max_right _ _).trans hxXZ)) hL0.le
      _ = _ := by ring
  have hrop (n : ℕ) (hn : n ∈ Ns) (p : ℕ) (hp : p ∈ Ps) :
      ‖∑ r ∈ Finset.Ioc ⌊Y / (n * p : ℝ)⌋₊ ⌊2 * (Y / (n * p : ℝ))⌋₊,
        (upperRough r p : ℂ) * (1 : DirichletCharacter ℂ q) (r : ZMod q) /
          (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ T * (Y / (n * p : ℝ)) ^ (1 / 2 : ℝ) := by
    obtain ⟨hn1, hnU⟩ := Finset.mem_Ioc.mp hn
    obtain ⟨_, hp', ⟨⟨hpE, hpY⟩, _⟩, _⟩ := Finset.mem_filter.mp hp
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp'.pos
    have hnp1 : (1 : ℝ) ≤ n * p := one_le_mul_of_one_le_of_one_le hnR hpR
    have hnp0 : (0 : ℝ) < n * p := zero_lt_one.trans_le hnp1
    let M := Y / (n * p : ℝ)
    have hnp : (n * p : ℝ) ≤ Y ^ (2 / 3 : ℝ) := calc
      _ ≤ (Y ^ β) * (Y ^ upperC1 ε) :=
        mul_le_mul ((Nat.le_floor_iff hU0).mp hnU) hpY.le (Nat.cast_nonneg _)
          (Real.rpow_nonneg hY0.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY1 hsum
    have hM : Y ^ (1 / 3 : ℝ) ≤ M := (le_div_iff₀ hnp0).mpr (calc
      _ ≤ Y ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hnp (Real.rpow_nonneg hY0.le _)
      _ = _ := by rw [← Real.rpow_add hY0]; norm_num)
    have hM0 : 0 < M := div_pos hY0 hnp0
    have hpM : (p : ℝ) ≤ M := hpY.le.trans ((Real.rpow_le_rpow_of_exponent_le hY1 hc1).trans hM)
    have hM2 : M ≤ Y := div_le_self hY0.le hnp1
    have hset : (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun r : ℕ => M < (r : ℝ) ∧ (r : ℝ) ≤ 2 * M) =
        Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ := by
      ext r
      simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨_, hr₁, hr₂⟩
        exact ⟨(Nat.floor_lt hM0.le).2 hr₁, Nat.le_floor hr₂⟩
      · rintro ⟨hr₁, hr₂⟩
        exact ⟨Nat.lt_succ_of_le hr₂, (Nat.floor_lt hM0.le).1 hr₁,
          (Nat.cast_le.mpr hr₂).trans (Nat.floor_le (by positivity))⟩
    have hb := hX x ((le_max_left _ _).trans hxXZ) q hq hqQ (p : ℝ) M M (2 * M)
      hpE (by linarith) (hE.trans hM) hM2 le_rfl (by linarith) le_rfl t htlo hthi
    rw [hset] at hb
    change _ ≤ T * M ^ (1 / 2 : ℝ)
    exact hb.trans_eq (by dsimp [T, L]; ring)
  have hnbd : ∑ n ∈ Ns, |a x n| / (n : ℝ) ≤ |C₀| * (2 : ℝ) ^ ν * L ^ (ν : ℝ) := by
    have hs : Ns = Finset.Icc 1 ⌊U⌋₊ := by
      ext n
      simp only [Ns, Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hlogU : Real.log (⌊U⌋₊ : ℕ) ≤ L := by
      by_cases hzero : ⌊U⌋₊ = 0
      · simpa [hzero] using hL0.le
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))
          ((Nat.floor_le hU0).trans (hU.trans hYx))
    have hsum : ∑ n ∈ Ns, |a x n| / (n : ℝ) ≤ |C₀| * EnergyLogC165.harmonicDivisorMoment j ⌊U⌋₊ := by
      rw [EnergyLogC165.harmonicDivisorMoment, ← hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn0 := (Finset.mem_Ioc.mp hn).1
      have hd : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩
      have hc' : |a x n| ≤ |C₀| * (n.divisors.card : ℝ) ^ j := calc
        _ ≤ _ := hC₀ x n
        _ ≤ |C₀| * (n.divisors.card : ℝ) ^ B :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd (Nat.le_ceil _))
            (abs_nonneg _)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)
    have hXlog : 0 ≤ 1 + Real.log (⌊U⌋₊ : ℕ) := by
      exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)
    have hL_U : 1 + Real.log (⌊U⌋₊ : ℕ) ≤ 2 * L := by linarith
    refine hsum.trans ((mul_le_mul_of_nonneg_left
      ((EnergyLogC165.harmonicDivisorMoment_le j ⌊U⌋₊).trans
        (pow_le_pow_left₀ hXlog hL_U ν)) (abs_nonneg _)).trans_eq ?_)
    rw [mul_pow, Real.rpow_natCast, mul_assoc]
  have hpbd : ∑ p ∈ Ps, 1 / (p : ℝ) ≤ 3 * L := by
    have hsub : Ps ⊆ Finset.Icc 1 ⌊2 * Y⌋₊ := by
      intro p hp
      obtain ⟨hpr, hp', _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩
    calc
      _ ≤ EnergyLogC165.harmonicDivisorMoment 0 ⌊2 * Y⌋₊ := by
        unfold EnergyLogC165.harmonicDivisorMoment
        simp only [pow_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log (⌊2 * Y⌋₊ : ℕ) := EnergyLogC165.harmonicDivisorMoment_zero_le _
      _ ≤ _ := by
        have hf1 : 1 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by simpa using (show 1 ≤ 2 * Y by linarith))
        have hl := Real.log_le_log (Nat.cast_pos.mpr hf1)
          ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hYx zero_le_two))
        rw [Real.log_mul (by norm_num) hx0.ne'] at hl
        have hlog2 : Real.log 2 ≤ 1 := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
          norm_num at hh
          exact hh
        linarith
  have hn0 : 0 ≤ ∑ n ∈ Ns, |a x n| / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hp0 : 0 ≤ ∑ p ∈ Ps, 1 / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hbound := s208_block_norm_of_rough hY0 hU0 R (a x) q t T hrop
  simp_rw [hc]
  refine hbound.trans ?_
  calc
    _ ≤ T * Y ^ (1 / 2 : ℝ) * (|C₀| * (2 : ℝ) ^ ν * L ^ (ν : ℝ)) * (3 * L) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnbd (by positivity)) hpbd hp0 (by positivity)
    _ = _ := by
      change (K * L / |t|) * Y ^ (1 / 2 : ℝ) * (|C₀| * (2 : ℝ) ^ ν * L ^ (ν : ℝ)) * (3 * L) =
        (3 * K * |C₀| * (2 : ℝ) ^ ν) * Y ^ (1 / 2 : ℝ) * L ^ ((ν : ℝ) + 2) / |t|
      rw [Real.rpow_add hL0, Real.rpow_two]
      ring

/-- P0069 page 49, the coupled block at an individual height. The
rough cofactor estimate gives every logarithmic saving through the
lower height band without changing the arithmetic coefficient. -/
theorem s208_block_pointwise_low_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 < A → ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ P q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
      |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
      ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := s208_block_pointwise_inverse_height hε hε8 a ha c hc
  let d : ℝ := (2 ^ (⌈B⌉₊ : ℕ) : ℕ) + 2
  refine ⟨b, hb, fun A _ => ?_⟩
  obtain ⟨U, hU⟩ := f11051_height_log_saving (A + d)
  refine ⟨K, max 2 (max X U), hK, ?_⟩
  intro x hx P q hq hqQ t htlo hthi
  have hx2 := (le_max_left (2 : ℝ) (max X U)).trans hx
  have hxXU := (le_max_right _ _).trans hx
  let L := Real.log x
  have hL0 : 0 < L := Real.log_pos (by linarith)
  refine (hX x ((le_max_left _ _).trans hxXU) P q hq hqQ t htlo hthi).trans ?_
  change K * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) * L ^ d / |t| ≤
    K * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) * L ^ (-A)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    L ^ d / |t| = L ^ d * (1 / |t|) := div_eq_mul_one_div _ _
    _ ≤ L ^ d * L ^ (-(A + d)) :=
      mul_le_mul_of_nonneg_left (hU x ((le_max_right _ _).trans hxXU) t htlo)
        (Real.rpow_nonneg hL0.le _)
    _ = L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      congr 1; ring

/-- P0069 pages 46 and 49, a restricted block mean square. The
pointwise rough factor bound suffices when the height set has cardinality
at most a fixed power of log x and lies in the lower height band. -/
theorem s208_block_mean_square_low_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) (D : ℝ) (hD : 0 ≤ D) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 < A → ∃ K X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ P q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ S : Finset ℝ,
      (S.card : ℝ) ≤ Real.log x ^ D →
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| ∧
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ))) →
      ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        K * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨b, hb, hpoint⟩ := s208_block_pointwise_low_height hε hε8 a ha c hc
  refine ⟨b, hb, fun A hA => ?_⟩
  let A₀ := (A + D) / 2
  obtain ⟨K, X, _hK, hX⟩ := hpoint A₀ (by dsimp [A₀]; linarith)
  refine ⟨K ^ 2, max X (Real.exp 1), ?_⟩
  intro x hx P q hq hqQ S hcS hS
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  have hx0 : 0 < x := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hx)
  have hlog : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hx)
  have hL0 : 0 < L := zero_lt_one.trans_le hlog
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hx0.le _
  have heY : (Y ^ (1 / 2 : ℝ)) ^ 2 = Y := by
    rw [← Real.rpow_mul_natCast hY0, show (1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have heL : L ^ D * (L ^ (-A₀)) ^ 2 = L ^ (-A) := by
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
    congr 1
    dsimp [A₀]
    ring
  calc
    _ ≤ ∑ _t ∈ S, (K * Y ^ (1 / 2 : ℝ) * L ^ (-A₀)) ^ 2 :=
      Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _)
        (hX x ((le_max_left _ _).trans hx) P q hq hqQ t (hS t ht).1 (hS t ht).2) 2
    _ ≤ L ^ D * (K * Y ^ (1 / 2 : ℝ) * L ^ (-A₀)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcS (sq_nonneg _)
    _ = K ^ 2 * (Y ^ (1 / 2 : ℝ)) ^ 2 * (L ^ D * (L ^ (-A₀)) ^ 2) := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by rw [heY, heL]

/-- P0069 pages 46 and 49. The coupled block mean square holds for every
one-spaced sample set in the lower height band. The reciprocal square sum
supplies the logarithmic saving with the original coefficient. -/
theorem s208_block_well_spaced_low_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ)) :
    ∃ b : ℝ, 0 < b ∧ ∀ A : ℝ, 0 < A → ∃ K X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ P q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ S : Finset ℝ,
      (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| ∧
        |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ))) →
      ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        K * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  classical
  obtain ⟨b, hb, K, X, _hK, hX⟩ := s208_block_pointwise_inverse_height hε hε8 a ha c hc
  refine ⟨b, hb, fun A _ => ?_⟩
  let d : ℝ := (2 ^ (⌈B⌉₊ : ℕ) : ℕ) + 2
  obtain ⟨U, hU⟩ := f11051_height_log_saving (A + 2 * d)
  refine ⟨4 * K ^ 2, max (Real.exp 1) (max X U), ?_⟩
  intro x hx P q hq hqQ S hsp hS
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let T := Real.exp (L ^ (1 / 3 : ℝ))
  have hx0 : 0 < x := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hx)
  have hlog : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hx)
  have hL0 : 0 < L := zero_lt_one.trans_le hlog
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hx0.le _
  have hT0 : 0 < T := Real.exp_pos _
  have hT : 1 ≤ T := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
  have hzero : (0 : ℝ) ∉ S := by
    intro ht
    have hh : T ≤ |(0 : ℝ)| := (hS 0 ht).1
    exact hT0.not_ge (by rwa [abs_zero] at hh)
  let S' := insert (0 : ℝ) S
  let δ (t : ℝ) := if t = 0 then T else 1
  have hδ (t : ℝ) (_ht : t ∈ S') : 0 < δ t := by
    by_cases ht : t = 0 <;> simp [δ, ht, hT0]
  have hgap (t : ℝ) (ht : t ∈ S') (t' : ℝ) (ht' : t' ∈ S') (hne : t ≠ t') :
      δ t ≤ |id t - id t'| := by
    change δ t ≤ |t - t'|
    by_cases ht0 : t = 0
    · subst t
      have ht'M : t' ∈ S := (Finset.mem_insert.mp ht').resolve_left hne.symm
      simpa [δ, abs_neg, T] using (hS t' ht'M).1
    · rw [show δ t = 1 from ite_eq_right ht0]
      have htM : t ∈ S := (Finset.mem_insert.mp ht).resolve_left ht0
      by_cases ht'0 : t' = 0
      · subst t'
        rw [sub_zero]
        exact hT.trans (hS t htM).1
      · exact hsp t htM t' ((Finset.mem_insert.mp ht').resolve_left ht'0) hne
  have hg := LeanLab.BHP1997.Task795.weighted_inverse_square_gap_bound S' id δ 0
    (Finset.mem_insert_self _ _) hδ hgap
  have herase : S'.erase 0 = S := Finset.erase_insert hzero
  rw [herase] at hg
  have hins : (∑ t ∈ S, 1 / |t| ^ 2) ≤ 4 / T := by
    have he : (∑ t ∈ S, 1 / |t| ^ 2) = ∑ t ∈ S, δ t / |id t - id 0| ^ 2 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht0 : t ≠ 0 := fun hh => hzero (hh ▸ ht)
      simp [δ, ht0]
    simpa only [he, δ, ite_eq_left rfl] using hg
  have hlogT : 1 / T ≤ L ^ (-(A + 2 * d)) := by
    simpa only [abs_of_pos hT0] using
      hU x ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) T (le_abs_self T)
  have heY : (Y ^ (1 / 2 : ℝ)) ^ 2 = Y := by
    rw [← Real.rpow_mul_natCast hY0, show (1 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  let W := K * Y ^ (1 / 2 : ℝ) * L ^ d
  have hW : W ^ 2 = K ^ 2 * Y * L ^ (2 * d) := by
    dsimp only [W]
    rw [mul_pow, mul_pow, heY, ← Real.rpow_mul_natCast hL0.le,
      show d * (↑(2 : ℕ) : ℝ) = 2 * d by norm_cast; ring]
  calc
    _ ≤ ∑ t ∈ S, (W / |t|) ^ 2 :=
      Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _)
        (hX x ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) P q hq hqQ t
          (hS t ht).1 (hS t ht).2) 2
    _ = W ^ 2 * ∑ t ∈ S, 1 / |t| ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [div_pow, ← div_eq_mul_one_div]
    _ ≤ W ^ 2 * (4 / T) := mul_le_mul_of_nonneg_left hins (sq_nonneg _)
    _ ≤ W ^ 2 * (4 * L ^ (-(A + 2 * d))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogT (by norm_num)) (sq_nonneg _)
    _ = _ := by
      rw [hW]
      have he : L ^ (2 * d) * L ^ (-(A + 2 * d)) = L ^ (-A) := by
        rw [← Real.rpow_add hL0]
        congr 1
        ring
      change K ^ 2 * Y * L ^ (2 * d) * (4 * L ^ (-(A + 2 * d))) = 4 * K ^ 2 * Y * L ^ (-A)
      calc
        _ = 4 * K ^ 2 * Y * (L ^ (2 * d) * L ^ (-(A + 2 * d))) := by ring
        _ = _ := by rw [he]

end LeanLab.BHP1997.DecompC165d

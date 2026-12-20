/-
Split of `theorem2_logarithmic_window` in `Perelli1996/LogarithmicWindows.lean`
into three leaves: the first moment of the representation error on the
logarithmic window, the average of the singular series over the window, and
the total size of the singular series over the window. The assembly
`theorem2_logarithmic_window_split` derives the sealed statement from the
leaves with no gap: it splits the window sum through `Delta`, bounds the
error part by the first-moment leaf, and compares the singular-series main
term with `averageConstant` through the elementary polynomial comparison on
the window, the power-beats-log step and the two singular-series leaves.
-/
import LeanLab.Perelli1996.LogarithmicWindows
import LeanLab.Perelli1996.Average88

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical

/-- The power `Real.log N ^ r` is eventually at most `N ^ s` when `0 <= r`
and `0 < s`: the power-beats-log step, from the asymptotic comparison of the
logarithm with real powers. -/
private theorem log_rpow_le_rpow_eventually (r s : ℝ) (hr : 0 ≤ r) (hs : 0 < s) :
    ∃ X : ℝ, ∀ N : ℝ, X ≤ N → 0 < N → Real.log N ^ r ≤ N ^ s := by
  have hb := (isLittleO_log_rpow_rpow_atTop r hs).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hb
  refine ⟨X, fun N hN hN0 => ?_⟩
  have h1 := hX N hN
  have h2 : |Real.log N ^ r| ≤ (1 : ℝ) * |N ^ s| := by
    simpa only [Real.norm_eq_abs] using h1
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg hN0.le s)] at h2
  calc Real.log N ^ r ≤ |Real.log N ^ r| := le_abs_self _
    _ ≤ N ^ s := h2

/-- Bernoulli comparison: for `0 <= v <= u` and `m >= 1`,
`u^m <= v^m + m (u - v) u^(m-1)`. -/
private theorem pow_le_pow_add_mul (m : ℕ) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    1 ≤ m → u ^ m ≤ v ^ m + (m : ℝ) * (u - v) * u ^ (m - 1) := by
  induction m with
  | zero => intro hm; exact absurd hm (by omega)
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one,
        Nat.sub_self]
      linarith
    · have hexp : (n + 1 : ℕ) - 1 = n := by omega
      rw [hexp]
      have hmono : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv hvu n
      have hstep : u ^ (n - 1) * u = u ^ n := by
        rw [← pow_succ u (n - 1)]
        congr 1
        omega
      have h0 : u ^ (n + 1) = u ^ n * u := pow_succ u n
      have h1 : u ^ n * u ≤ v ^ n * u + (n : ℝ) * (u - v) * u ^ n := by
        have h1a : u ^ n * u ≤ (v ^ n + (n : ℝ) * (u - v) * u ^ (n - 1)) * u :=
          mul_le_mul_of_nonneg_right (ih hn) (by linarith)
        have h1b : (v ^ n + (n : ℝ) * (u - v) * u ^ (n - 1)) * u =
            v ^ n * u + (n : ℝ) * (u - v) * (u ^ (n - 1) * u) := by ring
        rw [hstep] at h1b
        linarith [h1a, h1b]
      have h3 : v ^ n * u ≤ v ^ (n + 1) + (u - v) * u ^ n := by
        have h3a : v ^ n * u = v ^ n * v + (u - v) * v ^ n := by ring
        have h4 : v ^ (n + 1) = v ^ n * v := pow_succ v n
        have h5 : (u - v) * v ^ n ≤ (u - v) * u ^ n :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
        linarith [h3a, h4, h5]
      have h6 : ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n =
          (u - v) * u ^ n + (n : ℝ) * (u - v) * u ^ n := by
        push_cast
        ring
      have hfin : u ^ (n + 1) ≤ v ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n := by
        calc u ^ (n + 1) = u ^ n * u := h0
          _ ≤ v ^ n * u + (n : ℝ) * (u - v) * u ^ n := h1
          _ ≤ (v ^ (n + 1) + (u - v) * u ^ n) + (n : ℝ) * (u - v) * u ^ n := by
              linarith [h3]
          _ = v ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n := by rw [h6]; ring
      exact hfin

/-- The value of `F` at a positive integer is its leading term plus an error
of size `C_F n^(k-1)`, where `C_F` is the sum of the absolute values of the
lower coefficients. -/
private theorem eval_sub_lead_le (F : ℤ[X]) (n : ℕ) (hn : 1 ≤ n) :
    |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree| ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) := by
  set G : ℝ[X] := F.map (Int.castRingHom ℝ) with hG
  have hinj : Function.Injective (Int.castRingHom ℝ) := (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hco : ∀ i : ℕ, G.coeff i = (F.coeff i : ℝ) := fun i => by simp [hG]
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) := leadingCoeff_map_of_injective hinj F
  have hev : G.eval ((n : ℕ) : ℝ) = ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    simp [hG, Polynomial.eval_map]
  rw [Fv, ← hev, ← hlc, ← hdeg]
  simp only [fun i => (hco i).symm]
  have hsum : G.eval ((n : ℕ) : ℝ) - (G.leadingCoeff : ℝ) * (n : ℝ) ^ G.natDegree =
      ∑ i ∈ Finset.range G.natDegree, G.coeff i * (n : ℝ) ^ i := by
    have h0 := G.eval_eq_sum_range ((n : ℕ) : ℝ)
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at h0
    linarith
  rw [hsum]
  have hterm : ∀ i ∈ Finset.range G.natDegree,
      |G.coeff i * (n : ℝ) ^ i| ≤ |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) := by
    intro i hi
    have him : i < G.natDegree := Finset.mem_range.mp hi
    have hi1 : (n : ℝ) ^ i ≤ (n : ℝ) ^ (G.natDegree - 1) := by
      rcases Nat.lt_or_ge (G.natDegree - 1) i with hlt | hle
      · exact absurd hlt (by have h2 := Finset.mem_range.mp hi; omega)
      · exact pow_le_pow_right₀ (by exact_mod_cast hn) hle
    calc |G.coeff i * (n : ℝ) ^ i| = |G.coeff i| * (n : ℝ) ^ i :=
        by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ i)]
      _ ≤ |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) :=
          mul_le_mul_of_nonneg_left hi1 (abs_nonneg _)
  calc |∑ i ∈ Finset.range G.natDegree, G.coeff i * (n : ℝ) ^ i| ≤
      ∑ i ∈ Finset.range G.natDegree, |G.coeff i * (n : ℝ) ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range G.natDegree, |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range G.natDegree, |G.coeff j|) * (n : ℝ) ^ (G.natDegree - 1) :=
        (Finset.sum_mul _ _ _).symm

/-- The association identity relating `averageConstant` to its leading
coefficient times the root-count product, with the product opaque. -/
private theorem avg_assoc (a c s p : ℝ) : a * c / 2 * s * p = a * (c / 2 * s * p) := by ring

/-- Window membership bounds. -/
private theorem win_bounds {F : ℤ[X]} {N H : ℝ} (hN : 0 ≤ N) (hH : 0 ≤ H) {n : ℕ}
    (hn : n ∈ win F N H) :
    (N ^ (1 / (F.natDegree : ℝ)) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) + H := by
  simp only [win, Finset.mem_Icc] at hn
  have hxH : 0 ≤ (N ^ (1 / (F.natDegree : ℝ)) : ℝ) + H := by positivity
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hn.1),
    (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hxH)⟩

private theorem logwin_inv_sub_one_sq_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ^ 2 ≤ 4 / p ^ 2 := by
  have h1 : 0 < p - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The product of the Sing factors converges at a positive argument. -/
private theorem logwin_multipliable_singBody {n : ℕ} (hn : n ≠ 0) :
    Multipliable (fun p : {p : ℕ // p.Prime} =>
      if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2) := by
  have hf : (fun p : {p : ℕ // p.Prime} =>
      if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2)
      = fun p => 1 + (if p.1 ∣ n then 1 / ((p.1 : ℝ) - 1)
        else -(1 / ((p.1 : ℝ) - 1) ^ 2)) := by
    funext p; split_ifs <;> ring
  rw [hf]
  apply Real.multipliable_one_add_of_summable
  have hg : Summable (fun p : {p : ℕ // p.Prime} => 4 / ((p.1 : ℝ)) ^ 2) := by
    have : Summable (fun m : ℕ => 4 / ((m : ℝ)) ^ 2) := by
      simpa [div_eq_mul_inv] using
        (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left 4
    exact this.subtype _
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {p : {p : ℕ // p.Prime} | ¬ (n < p.1)}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (Set.finite_Iic n).subset
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hp
    exact hp
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  have hnd : ¬ p.1 ∣ n := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h) (by omega)
  have h2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  rw [if_neg hnd, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact logwin_inv_sub_one_sq_le h2

/-- `Sing m` written as the explicit prime product. -/
private theorem logwin_sing_as_tprod (m : ℕ) (hm : 0 < m) :
    (Sing m : ℂ) = ∏' p : {p : ℕ // p.Prime},
      ((if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  show ((∏' p : {p : ℕ // p.Prime},
      (if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2) : ℝ) : ℂ) = _
  exact (logwin_multipliable_singBody hm.ne').map_tprod Complex.ofRealHom Complex.continuous_ofReal

open Finset

/-- **Growth on the window**: for admissible `F` there is `X₀ ≥ 0` with
`F(n) ≥ n^k / 2` for every natural `n ≥ X₀`. -/
private theorem logwin_poly_lower (F : ℤ[X]) (hF : Admissible F) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ n : ℕ, X₀ ≤ n → (n : ℝ) ^ F.natDegree / 2 ≤ (Fv F n : ℝ) := by
  set G := F.map (Int.castRingHom ℝ) with hGdef
  have hinj : Function.Injective (Int.castRingHom ℝ) := (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) := leadingCoeff_map_of_injective hinj F
  have hlc1 : (1 : ℝ) ≤ F.leadingCoeff := by exact_mod_cast hF.2
  have hE := (isEquivalent_atTop_lead (P := G)).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hE
  refine ⟨max X 1, by positivity, fun n hn => ?_⟩
  have hnX : X ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hb := hX n hnX
  rw [hdeg, hlc] at hb
  have hev : eval (n : ℝ) G = (Fv F n : ℝ) := by
    have := eval_intCast_map (Int.castRingHom ℝ) F (n : ℤ)
    simp [Fv, hGdef]
  simp only [Pi.sub_apply, hev, Real.norm_eq_abs] at hb
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ F.natDegree := one_le_pow₀ hn1
  have hv : 0 < (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := by positivity
  rw [abs_of_pos hv] at hb
  have := (abs_le.1 hb).1
  nlinarith


open Finset

/-- The zero modulus contributes zero. -/
private theorem logwin_coefficient_zero (m : ℕ) : (((ArithmeticFunction.moebius (0 : ℕ) : ℂ) ^ 2 / ((0 : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (0 : ℕ) (m)) = 0 := by simp

/-- The modulus one contributes one. -/
private theorem logwin_coefficient_one (m : ℕ) : (((ArithmeticFunction.moebius (1 : ℕ) : ℂ) ^ 2 / ((1 : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (1 : ℕ) (m)) = 1 := by
  rw [Ramanujan103.ramanujanSum_dvd 1 m (by norm_num) (one_dvd m)]
  simp

/-- The coefficient is multiplicative in its modulus. -/
private theorem logwin_coefficient_mul (m q r : ℕ) (hcop : Nat.Coprime q r) :
    (((ArithmeticFunction.moebius ((q * r) : ℕ) : ℂ) ^ 2 / (((q * r) : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum ((q * r) : ℕ) (m)) = (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) * (((ArithmeticFunction.moebius (r : ℕ) : ℂ) ^ 2 / ((r : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (r : ℕ) (m)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [logwin_coefficient_zero]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [logwin_coefficient_zero]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    Nat.totient_mul hcop, Ramanujan103.ramanujanSum_mul q r m hq hr hcop]
  push_cast
  ring

/-- The coefficient vanishes at nonsquarefree moduli. -/
private theorem logwin_coefficient_nonsquarefree (m q : ℕ) (hq : ¬ Squarefree q) : (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) = 0 := by
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- The prime factor of the Ramanujan series is the prime factor of Sing. -/
private theorem logwin_coefficient_prime (m p : ℕ) (hp : p.Prime) :
    1 + (((ArithmeticFunction.moebius (p : ℕ) : ℂ) ^ 2 / ((p : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (p : ℕ) (m)) = ((if p ∣ m then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1R : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : (p : ℂ) - 1 ≠ 0 := by exact_mod_cast hp1R
  rw [ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp, Ramanujan103.ramanujanSum_prime p m hp]
  rw [Nat.cast_sub hp.one_le]
  simp only [Nat.cast_one, Int.cast_neg, Int.cast_one, neg_one_sq]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The norm of every finite coefficient tail obeys the divisor totient majorant. -/
private theorem logwin_sum_norm_tail (m : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 0 < P → ∀ s : Finset ℕ,
      (∀ q ∈ s, 0 < q ∧ P < (q : ℝ)) →
      (∑ q ∈ s, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) ≤
        K / P * ((m : ℝ) * m.divisors.card / m.totient) := by
  obtain ⟨K, hK, htail⟩ := InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, ?_⟩
  intro P hP s hs
  calc
    _ ≤ ∑ q ∈ s, 1 / ((q.totient : ℝ) * (q / Nat.gcd q m).totient) :=
      Finset.sum_le_sum (fun q hq => Ramanujan400.norm_weighted_ramanujanSum_le q m (hs q hq).1)
    _ ≤ _ := Tail320.finite_totient_tail m hm P K hP htail s hs

/-- The Ramanujan coefficient series is absolutely convergent at a positive frequency. -/
private theorem logwin_summable_norm_coefficient (m : ℕ) (hm : 0 < m) :
    Summable (fun q : ℕ => ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) := by
  obtain ⟨K, hK, htail⟩ := logwin_sum_norm_tail m hm
  apply summable_of_sum_le (fun q => norm_nonneg _) (c := K / (1 / 2) *
    ((m : ℝ) * m.divisors.card / m.totient))
  intro s
  have hfilter : (∑ q ∈ s, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) =
      ∑ q ∈ s.filter (fun q => 0 < q), ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hq0 : q = 0 := by simp only [Finset.mem_filter, hq, true_and] at hnot; omega
    simp [hq0, logwin_coefficient_zero]
  rw [hfilter]
  apply htail (1 / 2) (by norm_num)
  intro q hq
  have hpos := (Finset.mem_filter.mp hq).2
  refine ⟨hpos, ?_⟩
  have h : (1 : ℝ) ≤ q := by exact_mod_cast hpos
  linarith

/-- The full Ramanujan series is the existing prime product Sing. -/
private theorem logwin_tsum_coefficient (m : ℕ) (hm : 0 < m) :
    (∑' q : ℕ, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) = (Sing m : ℂ) := by
  have heuler := EulerProduct.eulerProduct_tprod (f := fun q : ℕ => (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) (logwin_coefficient_one m)
    (fun {_ _} h => logwin_coefficient_mul m _ _ h) (logwin_summable_norm_coefficient m hm) (logwin_coefficient_zero m)
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, (((ArithmeticFunction.moebius ((p.1 ^ e) : ℕ) : ℂ) ^ 2 / (((p.1 ^ e) : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum ((p.1 ^ e) : ℕ) (m))) =
      ((if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : (((ArithmeticFunction.moebius ((p.1 ^ e) : ℕ) : ℂ) ^ 2 / (((p.1 ^ e) : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum ((p.1 ^ e) : ℕ) (m)) = 0 := by
      apply logwin_coefficient_nonsquarefree
      have he2 : 2 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
      rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
      simp only [not_and]
      intro _
      omega
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one,
      logwin_coefficient_one]
    simpa only using logwin_coefficient_prime m p.1 p.2
  calc
    _ = ∏' p : Nat.Primes, ∑' e : ℕ, (((ArithmeticFunction.moebius ((p.1 ^ e) : ℕ) : ℂ) ^ 2 / (((p.1 ^ e) : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum ((p.1 ^ e) : ℕ) (m)) := heuler.symm
    _ = ∏' p : Nat.Primes, ((if p.1 ∣ m then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 : ℝ) : ℂ) := tprod_congr hfactor
    _ = (Sing m : ℂ) := (logwin_sing_as_tprod m hm).symm

/-- The finite singular series approximates Sing with the exact inverse cutoff loss. -/
private theorem logwin_partial_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m → ∀ P : ℝ, 1 ≤ P →
      ‖(Sing m : ℂ) - ∑ q ∈ Icc 1 ⌊P⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ ≤
        K * ((m : ℝ) * m.divisors.card / m.totient) / P := by
  obtain ⟨K, hK, htail⟩ := InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, ?_⟩
  intro m hm P hP
  have hP0 : 0 < P := by linarith
  have hnorm := logwin_summable_norm_coefficient m hm
  have hs := hnorm.of_norm
  let s := Icc 1 ⌊P⌋₊
  have hsplit := hs.sum_add_tsum_subtype_compl s
  rw [logwin_tsum_coefficient m hm] at hsplit
  have hid : (Sing m : ℂ) - ∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) =
      ∑' q : {q : ℕ // q ∉ s}, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) := by
    rw [← hsplit]
    ring
  rw [hid]
  calc
    _ ≤ ∑' q : {q : ℕ // q ∉ s}, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ :=
      norm_tsum_le_tsum_norm (hnorm.subtype _)
    _ ≤ K * ((m : ℝ) * m.divisors.card / m.totient) / P := by
      apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
      intro u
      let v : Finset ℕ := (u.image Subtype.val).filter (fun q => 0 < q)
      have hmap : (∑ q ∈ u, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) = ∑ q ∈ v, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ := by
        calc
          _ = ∑ q ∈ u.image Subtype.val, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ :=
            (Finset.sum_image (f := fun q : ℕ => ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖)
              (fun a _ b _ h => Subtype.ext h)).symm
          _ = ∑ q ∈ v, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro q hq hnot
            have hq0 : q = 0 := by simp only [Finset.mem_filter, hq, true_and] at hnot; omega
            simp [hq0, logwin_coefficient_zero]
      rw [hmap]
      have hv : ∀ q ∈ v, 0 < q ∧ P < (q : ℝ) := by
        intro q hq
        obtain ⟨hqmem, hqpos⟩ := Finset.mem_filter.mp hq
        obtain ⟨r, hr, hrq⟩ := Finset.mem_image.mp hqmem
        have hnot := r.2
        have hqfloor : ⌊P⌋₊ < q := by
          simp only [s, Finset.mem_Icc] at hnot
          rw [hrq] at hnot
          omega
        refine ⟨hqpos, ?_⟩
        exact (Nat.lt_floor_add_one P).trans_le (by exact_mod_cast (show ⌊P⌋₊ + 1 ≤ q by omega))
      calc
        _ ≤ ∑ q ∈ v, 1 / ((q.totient : ℝ) * (q / Nat.gcd q m).totient) :=
          Finset.sum_le_sum (fun q hq => Ramanujan400.norm_weighted_ramanujanSum_le q m (hv q hq).1)
        _ ≤ K / P * ((m : ℝ) * m.divisors.card / m.totient) :=
          Tail320.finite_totient_tail m hm P K hP0 htail v hv
        _ = _ := by ring

private theorem logwin_ratio_eq_product (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hEuler : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  have hid : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
      (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  apply (div_eq_iff hφ.ne').mpr
  rw [hEuler]
  nlinarith [congrArg (fun x : ℝ => (n : ℝ) * x) hid]

/-- The totient ratio is at most twice one plus log n, for every positive n. -/
private theorem logwin_ratio_le_log (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ 2 * (1 + Real.log n) := by
  classical
  let s := n.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hshift : ∀ p ∈ s.image (fun p => p + 1), 3 ≤ p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have := (hs q hq).two_le
    omega
  have hC' := LeanLab.Perelli1996.B.prod_ge_half (s.image (fun p => p + 1)) hshift
  have hC : (1 : ℝ) / 2 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [Finset.prod_image (by intro a ha b hb h; dsimp at h; omega)] at hC'
    simpa using hC'
  have hid : (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) *
      (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) = ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  let D : ℕ := ∏ p ∈ s, p
  have hDsq : Squarefree D := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
    · intro p hp
      exact (hs p hp).squarefree
  have hDprime : D.primeFactors = s := Nat.primeFactors_prod_primeFactors n
  let af : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩
  have haf : af.IsMultiplicative := by
    refine ⟨by simp [af], fun {a b} _ => ?_⟩
    change ((a * b : ℕ) : ℝ)⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
    simp [mul_comm]
  have hsum : (∏ p ∈ s, (1 + 1 / (p : ℝ))) = ∑ d ∈ D.divisors, (d : ℝ)⁻¹ := by
    have h := haf.prodPrimeFactors_one_add_of_squarefree hDsq
    rw [hDprime] at h
    simpa [af, one_div] using h
  have hsub : D.divisors ⊆ Icc 1 n := by
    intro d hd
    have hdn : d ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.prod_primeFactors_dvd n)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn hdn⟩
  have hE : (∏ p ∈ s, (1 + 1 / (p : ℝ))) ≤ 1 + Real.log n := by
    rw [hsum]
    calc
      _ ≤ ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (harmonic n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_le_one_add_log n
  have hR : 0 ≤ ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hC hR
  rw [logwin_ratio_eq_product n hn]
  change (∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)) ≤ _
  nlinarith [hid, hE, hmul]


/-- The norm of the coefficient at modulus one. -/
private theorem logwin_coeff_norm_one (m : ℕ) : ‖(((ArithmeticFunction.moebius (1 : ℕ) : ℂ) ^ 2 / ((1 : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (1 : ℕ) (m))‖ = 1 := by
  rw [logwin_coefficient_one, norm_one]

/-- The norm of the coefficient vanishes at modulus zero. -/
private theorem logwin_coeff_norm_zero (m : ℕ) : ‖(((ArithmeticFunction.moebius (0 : ℕ) : ℂ) ^ 2 / ((0 : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (0 : ℕ) (m))‖ = 0 := by
  rw [logwin_coefficient_zero, norm_zero]

/-- The norm of the coefficient is multiplicative in the modulus. -/
private theorem logwin_coeff_norm_mul (m q r : ℕ) (h : Nat.Coprime q r) :
    ‖(((ArithmeticFunction.moebius ((q * r) : ℕ) : ℂ) ^ 2 / (((q * r) : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum ((q * r) : ℕ) (m))‖ = ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ * ‖(((ArithmeticFunction.moebius (r : ℕ) : ℂ) ^ 2 / ((r : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (r : ℕ) (m))‖ := by
  rw [logwin_coefficient_mul m q r h, norm_mul]

open Finset Real

/-- The positive prime envelope for the absolute Ramanujan coefficients is summable. -/
private theorem logwin_summable_prime_envelope :
    Summable (fun p : Nat.Primes => 1 / ((p.1 : ℝ) - 1) ^ 2) := by
  have hs : Summable (fun p : Nat.Primes => 4 / (p.1 : ℝ) ^ 2) := by
    have h : Summable (fun n : ℕ => 4 / (n : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4
    exact h.subtype _
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (hf := hs)
  intro p
  exact logwin_inv_sub_one_sq_le (by exact_mod_cast p.2.two_le)

/-- The absolute coefficient sum is at most an absolute constant times m over phi m. -/
private theorem logwin_sum_norm_le_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      (∑' q : ℕ, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) ≤ C * ((m : ℝ) / m.totient) := by
  classical
  let a : Nat.Primes → ℝ := fun p => 1 / ((p.1 : ℝ) - 1) ^ 2
  let T := ∑' p : Nat.Primes, a p
  let C := Real.exp T
  have hC : 0 < C := Real.exp_pos _
  have ha : ∀ p : Nat.Primes, 0 ≤ a p := fun _ => by dsimp [a]; positivity
  have hsum : Summable a := logwin_summable_prime_envelope
  have henvelope (s : Finset Nat.Primes) : (∏ p ∈ s, (1 + a p)) ≤ C := by
    calc
      _ ≤ ∏ p ∈ s, Real.exp (a p) := by
        apply Finset.prod_le_prod₀ (fun p _ => by have := ha p; linarith)
        intro p hp
        have h := Real.add_one_le_exp (a p)
        linarith
      _ = Real.exp (∑ p ∈ s, a p) := by rw [Real.exp_sum]
      _ ≤ C := Real.exp_le_exp.mpr (hsum.sum_le_tsum s (fun p _ => ha p))
  refine ⟨C, hC, ?_⟩
  intro m hm
  let f : ℕ → ℝ := fun q => ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖
  have hf1 : f 1 = 1 := by
    simp only [f]
    exact logwin_coeff_norm_one m
  have hf0 : f 0 = 0 := by
    simp only [f]
    exact logwin_coeff_norm_zero m
  have hfmul {q r : ℕ} (h : Nat.Coprime q r) : f (q * r) = f q * f r := by
    simp only [f]
    exact logwin_coeff_norm_mul m q r h
  have hsf : Summable (fun q => ‖f q‖) := (logwin_summable_norm_coefficient m hm).norm
  have heuler := EulerProduct.eulerProduct_hasProd (f := f) hf1 (fun {_ _} h => hfmul h) hsf hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = 1 + f p.1 := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have he2 : 2 ≤ e := by simp only [Finset.mem_insert, Finset.mem_singleton] at he; omega
      have hns : ¬ Squarefree (p.1 ^ e) := by
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        intro _
        omega
      simp only [f]
      rw [logwin_coefficient_nonsquarefree m _ hns, norm_zero]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
  have hprod : HasProd (fun p : Nat.Primes => 1 + f p.1) (∑' q : ℕ, f q) := by
    simpa only [hfactor] using heuler
  have hnormp (p : Nat.Primes) : f p.1 =
      if p.1 ∣ m then 1 / ((p.1 : ℝ) - 1) else 1 / ((p.1 : ℝ) - 1) ^ 2 := by
    have hh := logwin_coefficient_prime m p.1 p.2
    have heq : (((ArithmeticFunction.moebius (p.1 : ℕ) : ℂ) ^ 2 / ((p.1 : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (p.1 : ℕ) (m)) =
        ((if p.1 ∣ m then 1 / ((p.1 : ℝ) - 1) else -(1 / ((p.1 : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
      split_ifs at hh ⊢ <;> push_cast at * <;> linear_combination hh
    dsimp [f]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    let r : ℕ := p.1
    change |(if r ∣ m then 1 / ((r : ℝ) - 1) else -(1 / ((r : ℝ) - 1) ^ 2))| =
      if r ∣ m then 1 / ((r : ℝ) - 1) else 1 / ((r : ℝ) - 1) ^ 2
    have hp2 : (2 : ℝ) ≤ r := by exact_mod_cast p.2.two_le
    have hpos : 0 ≤ 1 / ((r : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    have hsquare : 0 ≤ 1 / ((r : ℝ) - 1) ^ 2 := by positivity
    split_ifs <;> simp only [abs_neg, abs_of_nonneg hpos, abs_of_nonneg hsquare]
  have hpoint (p : Nat.Primes) : 1 + f p.1 ≤ (1 + a p) *
      (if p.1 ∣ m then (p.1 : ℝ) / ((p.1 : ℝ) - 1) else 1) := by
    rw [hnormp]
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp1 : 0 < (p.1 : ℝ) - 1 := by linarith
    by_cases hd : p.1 ∣ m
    · rw [if_pos hd, if_pos hd]
      have heq : 1 + 1 / ((p.1 : ℝ) - 1) = (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by field_simp <;> ring
      rw [heq]
      have := ha p
      have hnon : 0 ≤ (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by positivity
      nlinarith
    · simp [hd, a]
  have hfinite (s : Finset Nat.Primes) : (∏ p ∈ s, (1 + f p.1)) ≤ C * ((m : ℝ) / m.totient) := by
    let u := s.filter (fun p => p.1 ∣ m)
    let v := u.image (fun p : Nat.Primes => (p : ℕ))
    have hv : v ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.mem_primeFactors.mpr ⟨q.2, (Finset.mem_filter.mp hq).2, hm.ne'⟩
    have hratio : (∏ p ∈ s, if p.1 ∣ m then (p.1 : ℝ) / ((p.1 : ℝ) - 1) else 1) ≤
        (m : ℝ) / m.totient := by
      rw [← Finset.prod_filter]
      change (∏ p ∈ u, (p.1 : ℝ) / ((p.1 : ℝ) - 1)) ≤ _
      have heq : (∏ p ∈ v, (p : ℝ) / ((p : ℝ) - 1)) =
          ∏ p ∈ u, (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by
        dsimp [v]
        exact Finset.prod_image Nat.Primes.coe_nat_injective.injOn
      rw [← heq]
      rw [logwin_ratio_eq_product m hm]
      apply Finset.prod_le_prod_of_subset_of_one_le₀ hv
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hv hp)).two_le
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      · intro p hp hnot
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        apply (le_div_iff₀ (by linarith)).mpr
        linarith
    have hratioProd0 : 0 ≤ ∏ p ∈ s,
        if p.1 ∣ m then (p.1 : ℝ) / ((p.1 : ℝ) - 1) else 1 := by
      apply Finset.prod_nonneg
      intro p hp
      split_ifs
      · have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      · norm_num
    calc
      _ ≤ ∏ p ∈ s, (1 + a p) *
          (if p.1 ∣ m then (p.1 : ℝ) / ((p.1 : ℝ) - 1) else 1) := by
        exact Finset.prod_le_prod₀ (fun p _ => by dsimp [f]; positivity) (fun p _ => hpoint p)
      _ = (∏ p ∈ s, (1 + a p)) *
          (∏ p ∈ s, if p.1 ∣ m then (p.1 : ℝ) / ((p.1 : ℝ) - 1) else 1) := by
        rw [Finset.prod_mul_distrib]
      _ ≤ C * ((m : ℝ) / m.totient) :=
        mul_le_mul (henvelope s) hratio hratioProd0 hC.le
  exact le_of_tendsto hprod (Filter.Eventually.of_forall hfinite)

/-- The absolute Ramanujan coefficient sum has an elementary logarithmic bound. -/
private theorem logwin_sum_norm_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
      (∑' q : ℕ, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖) ≤ C * (1 + Real.log m) := by
  obtain ⟨C, hC, hbound⟩ := logwin_sum_norm_le_ratio
  refine ⟨2 * C, by positivity, ?_⟩
  intro m hm
  have h := mul_le_mul_of_nonneg_left (logwin_ratio_le_log m hm) hC.le
  exact (hbound m hm).trans (by nlinarith)


/-- Pointwise logarithmic bound for the singular series at positive integers,
proved from the absolutely convergent Ramanujan expansion. -/
private theorem sing_abs_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → |Sing m| ≤ C * (1 + Real.log m) := by
  obtain ⟨C, hC, hbound⟩ := logwin_sum_norm_le_log
  refine ⟨C, hC, ?_⟩
  intro m hm
  have hsum := logwin_summable_norm_coefficient m hm
  have htsum := logwin_tsum_coefficient m hm
  have hnorm : |Sing m| = ‖(Sing m : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← htsum]
  calc
    ‖∑' q : ℕ, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖
        ≤ ∑' q : ℕ, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ :=
          norm_tsum_le_tsum_norm hsum
    _ ≤ C * (1 + Real.log m) := hbound m hm

/-- Corrected window bound for the singular series: with `H + 1` in place of
`H` the singleton-window counterexample disappears, and `1 ≤ H` recovers the
original shape. -/
private theorem sing_sum_le_card_log (F : ℤ[X]) (hF : Admissible F) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → 0 < H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C * (H + 1) * Real.log N := by
  obtain ⟨Cs, hCs, hsing⟩ := sing_abs_le_log
  obtain ⟨c, Nc, hc, hNc, hcut⟩ := LeanLab.Perelli1996.Decomp88.leaf_cutoff F hF
  obtain ⟨X₀, hX₀, hlower⟩ := logwin_poly_lower F hF
  let C : ℝ := Cs * (2 + Real.log (max c 1))
  have hCpos : 0 < C := by
    dsimp [C]
    apply mul_pos hCs
    have hmax : 0 ≤ Real.log (max c 1) := Real.log_nonneg (le_max_right c 1)
    linarith
  refine ⟨C, max (max Nc 3) (max (Real.exp 1) (X₀ ^ F.natDegree)),
    hCpos, ?_, ?_⟩
  · exact le_trans (le_max_right Nc 3) (le_max_left _ _)
  · intro N H hN hHpos hHu
    have hNcN : Nc ≤ N :=
      le_trans (le_max_left Nc 3) ((le_max_left _ _).trans hN)
    have hN3 : (3 : ℝ) ≤ N :=
      le_trans (le_max_right Nc 3) ((le_max_left _ _).trans hN)
    have hNexp : Real.exp 1 ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hNpow : X₀ ^ F.natDegree ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hNpos : 0 < N := by linarith
    have hk0 : F.natDegree ≠ 0 := by have := hF.1; omega
    have hkR : (0 : ℝ) < (F.natDegree : ℝ) := by exact_mod_cast (show 0 < F.natDegree by omega)
    have hL1 : 1 ≤ Real.log N := by
      simpa using Real.log_le_log (Real.exp_pos 1) hNexp
    have hLpos : 0 < Real.log N := by linarith
    have hXle : X₀ ≤ N ^ (1 / (F.natDegree : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ X₀ ^ F.natDegree)
        hNpow (by positivity : (0 : ℝ) ≤ 1 / (F.natDegree : ℝ))
      have heq : (X₀ ^ F.natDegree : ℝ) ^ (1 / (F.natDegree : ℝ)) = X₀ := by
        rw [← Real.rpow_natCast X₀ F.natDegree, ← Real.rpow_mul hX₀]
        have hmul : (F.natDegree : ℝ) * (1 / (F.natDegree : ℝ)) = 1 := by
          field_simp
        rw [hmul, Real.rpow_one]
      rwa [heq] at hr
    have hcard : ((win F N H).card : ℝ) ≤ H + 1 :=
      LeanLab.Perelli1996.Decomp103.card_win_le F hNpos.le hHpos.le
    have hterm : ∀ n ∈ win F N H,
        |Sing (Fv F n).toNat| ≤ C * Real.log N := by
      intro n hn
      have hnlo : N ^ (1 / (F.natDegree : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      have hnX : X₀ ≤ (n : ℝ) := hXle.trans hnlo
      have hn1 : (1 : ℝ) ≤ n := by
        have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ N)
          (by positivity : (0 : ℝ) ≤ 1 / (F.natDegree : ℝ))
        simpa using this.trans hnlo
      have hl := hlower n hnX
      have hposv : (0 : ℝ) < (Fv F n : ℝ) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hpowpos : (0 : ℝ) < (n : ℝ) ^ F.natDegree := pow_pos hnpos _
        linarith
      have hpos : 0 < Fv F n := by exact_mod_cast hposv
      have hmpos : 0 < (Fv F n).toNat := by
        exact Nat.pos_of_ne_zero (by
          intro hzero
          have hcast : ((Fv F n).toNat : ℤ) = Fv F n := Int.toNat_of_nonneg hpos.le
          omega)
      have hcutn := hcut N H hNcN hHpos.le hHu n hn
      have hmN : ((Fv F n).toNat : ℝ) ≤ c * N := by
        have h1 : ((Fv F n).toNat : ℝ) ≤ (⌊c * N⌋₊ : ℝ) := by exact_mod_cast hcutn.2
        exact h1.trans (Nat.floor_le (by positivity))
      have hmposR : (0 : ℝ) < ((Fv F n).toNat : ℝ) := by exact_mod_cast hmpos
      have hlogm : Real.log ((Fv F n).toNat : ℝ) ≤ Real.log (c * N) :=
        Real.log_le_log hmposR hmN
      have hcpos : 0 < c := hc
      have hlogc : Real.log (c * N) = Real.log c + Real.log N :=
        Real.log_mul hcpos.ne' hNpos.ne'
      have hlogc_le : Real.log c ≤ Real.log (max c 1) := by
        apply Real.log_le_log hcpos
        exact le_max_left _ _
      have hlogmax0 : 0 ≤ Real.log (max c 1) := by
        apply Real.log_nonneg
        exact le_trans (by norm_num : (1 : ℝ) ≤ 1) (le_max_right _ _)
      have h1log : 1 + Real.log ((Fv F n).toNat : ℝ) ≤
          (2 + Real.log (max c 1)) * Real.log N := by
        rw [hlogc] at hlogm
        have hmul : Real.log (max c 1) * 1 ≤ Real.log (max c 1) * Real.log N :=
          mul_le_mul_of_nonneg_left hL1 hlogmax0
        nlinarith
      calc
        |Sing (Fv F n).toNat| ≤ Cs * (1 + Real.log ((Fv F n).toNat : ℝ)) := hsing _ hmpos
        _ ≤ Cs * ((2 + Real.log (max c 1)) * Real.log N) :=
          mul_le_mul_of_nonneg_left h1log hCs.le
        _ = C * Real.log N := by dsimp [C]; ring
    calc
      ∑ n ∈ win F N H, |Sing (Fv F n).toNat|
          ≤ ∑ _n ∈ win F N H, C * Real.log N := Finset.sum_le_sum hterm
      _ = ((win F N H).card : ℝ) * (C * Real.log N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H + 1) * (C * Real.log N) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hCpos.le hLpos.le)
      _ = C * (H + 1) * Real.log N := by ring

/-- With `1 ≤ H` the corrected bound has the original shape `C * H * log N`. -/
private theorem sing_sum_le_log_of_one_le (F : ℤ[X]) (hF : Admissible F) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → 1 ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C * H * Real.log N := by
  obtain ⟨C, N₀, hC, hN₀, hbound⟩ := sing_sum_le_card_log F hF
  refine ⟨2 * C, N₀, by positivity, hN₀, ?_⟩
  intro N H hN hH1 hHu
  have hN3 : (3 : ℝ) ≤ N := hN₀.trans hN
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have h := hbound N H hN (by linarith) hHu
  have hH : H + 1 ≤ 2 * H := by linarith
  calc
    ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C * (H + 1) * Real.log N := h
    _ ≤ C * (2 * H) * Real.log N := by gcongr
    _ = 2 * C * H * Real.log N := by ring

/-- Cauchy-Schwarz in the form used for the first-moment reduction. -/
private theorem sum_abs_le_sqrt_card_mul_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ s, |f n| ≤ Real.sqrt ((s.card : ℝ) * ∑ n ∈ s, f n ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s := s) (f := fun n => |f n|)
    (g := fun _ : ℕ => (1 : ℝ))
  have h1 : ∑ n ∈ s, |f n| * (fun _ : ℕ => (1 : ℝ)) n = ∑ n ∈ s, |f n| := by simp
  have h2 : ∑ n ∈ s, (fun _ : ℕ => (1 : ℝ)) n ^ 2 = (s.card : ℝ) := by simp
  rw [h1, h2] at h
  have h3 : ∑ n ∈ s, |f n| ^ 2 = ∑ n ∈ s, f n ^ 2 := by
    apply Finset.sum_congr rfl
    intro n _
    rw [sq_abs]
  calc
    ∑ n ∈ s, |f n| ≤ Real.sqrt (∑ n ∈ s, |f n| ^ 2) * Real.sqrt (s.card : ℝ) := h
    _ = Real.sqrt ((∑ n ∈ s, |f n| ^ 2) * (s.card : ℝ)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _).symm
    _ = Real.sqrt ((s.card : ℝ) * ∑ n ∈ s, f n ^ 2) := by rw [h3, mul_comm]

/-- The first-moment leaf follows from a log-window mean-square estimate with
exponent `1 / (6 * F.natDegree)` and twice the requested saving. -/
private theorem delta_first_moment_of_log_mean_square (F : ℤ[X]) (hF : Admissible F)
    (A : ℝ) (hA : 0 < A)
    (hms : ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      ∑ n ∈ win F N H, Delta F n ^ 2 ≤ K * H * N ^ 2 * Real.log N ^ (-(2 * A))) :
    ∃ D K' N₀ : ℝ, 0 < D ∧ 0 < K' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      ∑ n ∈ win F N H, |Delta F n| ≤ K' * H * N * Real.log N ^ (-A) := by
  obtain ⟨D, K, N₀, hD, hK, hN₀, hbound⟩ := hms
  refine ⟨D, Real.sqrt (2 * K) + 1, N₀, hD, by positivity, hN₀, ?_⟩
  intro N H hN hlo hhi
  have hN3 : (3 : ℝ) ≤ N := hN₀.trans hN
  have hNpos : 0 < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    linarith [Real.exp_one_lt_three]
  have hLpos : 0 < Real.log N := by linarith
  have hkpos : (0 : ℝ) < (F.natDegree : ℝ) := by
    exact_mod_cast (show 0 < F.natDegree by have := hF.1; omega)
  have hNpow1 : (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := by
    have h := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ N)
      (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 6 * (F.natDegree : ℝ)))
    simpa using h
  have hlogpow1 : 1 ≤ Real.log N ^ D := Real.one_le_rpow hL1 hD.le
  have hH1 : 1 ≤ H := by
    calc
      (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * 1 := by rw [mul_one]; exact hNpow1
      _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D :=
        mul_le_mul_of_nonneg_left hlogpow1 (Real.rpow_nonneg hNpos.le _)
      _ ≤ H := hlo
  have hcard : ((win F N H).card : ℝ) ≤ 2 * H := by
    have h1 : ((win F N H).card : ℝ) ≤ H + 1 :=
      LeanLab.Perelli1996.Decomp103.card_win_le F hNpos.le (by linarith)
    linarith
  have hmsum := hbound N H hN hlo hhi
  have hsqsum : 0 ≤ ∑ n ∈ win F N H, Delta F n ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : ((win F N H).card : ℝ) * ∑ n ∈ win F N H, Delta F n ^ 2 ≤
      (2 * H) * (K * H * N ^ 2 * Real.log N ^ (-(2 * A))) := by
    apply mul_le_mul hcard hmsum hsqsum (by positivity)
  have hsqrt := sum_abs_le_sqrt_card_mul_sq (win F N H) (Delta F)
  have hsq : (Real.sqrt (2 * K) * H * N * Real.log N ^ (-A)) ^ 2 =
      (2 * H) * (K * H * N ^ 2 * Real.log N ^ (-(2 * A))) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hLsq : (Real.log N ^ (-A)) ^ 2 = Real.log N ^ (-(2 * A)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      ring
    rw [hLsq]
    ring
  have hsqrt_le : Real.sqrt (((win F N H).card : ℝ) * ∑ n ∈ win F N H, Delta F n ^ 2) ≤
      Real.sqrt (2 * K) * H * N * Real.log N ^ (-A) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [hsq]
    exact hprod
  have hcoef : Real.sqrt (2 * K) ≤ Real.sqrt (2 * K) + 1 := by linarith [Real.sqrt_nonneg (2 * K)]
  calc
    ∑ n ∈ win F N H, |Delta F n|
        ≤ Real.sqrt (((win F N H).card : ℝ) * ∑ n ∈ win F N H, Delta F n ^ 2) := hsqrt
    _ ≤ Real.sqrt (2 * K) * H * N * Real.log N ^ (-A) := hsqrt_le
    _ ≤ (Real.sqrt (2 * K) + 1) * H * N * Real.log N ^ (-A) := by
      have hnon : 0 ≤ H * N * Real.log N ^ (-A) := by positivity
      have := mul_le_mul_of_nonneg_right hcoef hnon
      nlinarith

/-- LEAF. First moment of the representation error on the logarithmic window.
This is the error-term step of the proof: for each admissible polynomial and
each saving exponent there are a logarithmic power, a constant and a height
such that on the logarithmic window the sum of `|Delta F n|` over `win F N H`
is at most `K H N log^(-A) N`. -/
theorem leaf_delta_first_moment (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      ∑ n ∈ win F N H, |Delta F n| ≤ K * H * N * Real.log N ^ (-A) := by
  sorry

/-- LEAF. Average of the singular series over the window: the main-term step.
For each positive epsilon there are a constant and a height such that on
`0 <= H <= N^(1/k)` the sum of `Sing (Fv F n).toNat` over the window is the
root-count product written out below, times `H`, up to `C N^ε`. -/
theorem leaf_singular_average (F : ℤ[X]) (hF : Admissible F) :
    ∀ ε : ℝ, 0 < ε → ∃ C N₀ : ℝ, 0 ≤ C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      0 ≤ H → H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
        C * N ^ ε := by
  intro ε hε
  obtain ⟨C, N₀, hb⟩ := LeanLab.Perelli1996.Section3.singularAverage F hF ε hε
  refine ⟨|C|, max N₀ 3, abs_nonneg C, le_max_right _ _, ?_⟩
  intro N H hN hH hHu
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 3) hN
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right N₀ 3) hN
  have h := hb N H hN0 hH hHu
  calc
    |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|
        ≤ C * N ^ ε := h
    _ ≤ |C| * N ^ ε :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by linarith) ε)

/-- LEAF. Size of the singular series over the window: for a constant and a
height, the sum of `|Sing (Fv F n).toNat|` over the window is at most
`C H log N` on `0 < H <= N^(1/k)`. Pointwise this is `|Sing m| <= C log(m+1)`
for `m >= 1`, from the Mertens product over the primes up to the largest
prime factor of `m`; the window holds at most `H + 1` integers. -/
theorem leaf_sing_sum_log (F : ℤ[X]) (hF : Admissible F) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      0 < H → H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C * H * Real.log N := by
  sorry

/-- Assembly of the logarithmic-window first moment from the three leaves:
the sum is split through `Delta`, the error part is bounded by the
first-moment leaf, and the singular-series main term is compared with
`averageConstant` through the elementary polynomial comparison on the
window, the power-beats-log step and the two singular-series leaves. -/
theorem theorem2_logarithmic_window_split (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      |(∑ n ∈ win F N H, R (Fv F n).toNat) - averageConstant F * H * N| ≤
        K * H * N * Real.log N ^ (-A) := by
  classical
  have hk12pos : (0 : ℝ) < 12 * (F.natDegree : ℝ) := by
    have h1 := hF.1
    have h : (0 : ℕ) < 12 * F.natDegree := by omega
    exact_mod_cast h
  obtain ⟨D₁, K₁, N₁, hD₁, hK₁, hN₁, hfm⟩ := leaf_delta_first_moment F hF A hA
  obtain ⟨C₂, N₂, hC₂, hN₂, hsa⟩ :=
    leaf_singular_average F hF (1 / (12 * (F.natDegree : ℝ)))
      (div_pos one_pos hk12pos)
  obtain ⟨C₃, N₃, hC₃, hN₃, hss⟩ := leaf_sing_sum_log F hF
  obtain ⟨X₁, hX₁⟩ := log_rpow_le_rpow_eventually (1 + A) (1 / (F.natDegree : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 + A)
    (div_pos one_pos (by exact_mod_cast hF.1 : (0 : ℝ) < (F.natDegree : ℝ)))
  have ha0 : 0 < (F.leadingCoeff : ℝ) := by exact_mod_cast hF.2
  have hkpos : 0 < (F.natDegree : ℝ) := by exact_mod_cast hF.1
  have hCF0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2p : 0 < (2 : ℝ) ^ (F.natDegree - 1) := pow_pos (by norm_num) _
  have hK2 : 0 ≤ (F.leadingCoeff : ℝ) * C₂ := mul_nonneg ha0.le hC₂
  have hK3a : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hC₃.le
  have hK3b : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
      (2 : ℝ) ^ (F.natDegree - 1) * C₃ := mul_nonneg (mul_nonneg hCF0 h2p.le) hC₃.le
  refine ⟨max D₁ (2 + A),
    K₁ + (F.leadingCoeff : ℝ) * C₂ +
      (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ +
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) * C₃,
    max (max N₁ N₂) (max N₃ X₁), lt_of_lt_of_le hD₁ (le_max_left _ _),
    by linarith [hK₁, hK2, hK3a, hK3b],
    (hN₁.trans (le_max_left N₁ N₂)).trans (le_max_left (max N₁ N₂) (max N₃ X₁)), ?_⟩
  intro N H hN hlo hhi
  have hN1 : N₁ ≤ N := (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) (max N₃ X₁))).trans hN
  have hN2 : N₂ ≤ N := (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) (max N₃ X₁))).trans hN
  have hN3 : N₃ ≤ N := (le_trans (le_max_left N₃ X₁) (le_max_right (max N₁ N₂) (max N₃ X₁))).trans hN
  have hNX : X₁ ≤ N := (le_trans (le_max_right N₃ X₁) (le_max_right (max N₁ N₂) (max N₃ X₁))).trans hN
  have hn3 : (3 : ℝ) ≤ N :=
    ((show (3 : ℝ) ≤ N₁ from hN₁).trans (le_max_left N₁ N₂)).trans
      ((le_max_left (max N₁ N₂) (max N₃ X₁)).trans hN)
  have hN0 : 0 < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    have hlt : (Real.exp 1 : ℝ) < N := lt_of_lt_of_le Real.exp_one_lt_three hn3
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at h
    linarith
  have hL0 : 0 ≤ Real.log N := le_trans (by norm_num : (0 : ℝ) ≤ 1) hL1
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hxp : 0 < 1 / (F.natDegree : ℝ) :=
    div_pos one_pos (by exact_mod_cast hF.1 : (0 : ℝ) < (F.natDegree : ℝ))
  have hx1 : 1 ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3) hxp.le
    rwa [Real.one_rpow] at h
  have hx0 : 0 < N ^ (1 / (F.natDegree : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hxk : (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      (by field_simp : (1 : ℝ) / (F.natDegree : ℝ) * (F.natDegree : ℝ) = 1)]
    rw [Real.rpow_one]
  have hxk2 : (F.natDegree - 1 : ℕ) + 1 = F.natDegree := by
    have h1 := hF.1
    omega
  have hDmax : D₁ ≤ max D₁ (2 + A) := le_max_left _ _
  have hHup : H ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have h2 : Real.log N ^ (-(max D₁ (2 + A))) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith : (-(max D₁ (2 + A))) ≤ 0)
      rwa [Real.rpow_zero] at h
    calc H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A))) := hhi
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) * 1 := mul_le_mul_of_nonneg_left h2 hx0.le
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) := by rw [mul_one]
  have hHpos : 0 < H := by
    have h1 : (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3)
        (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 6 * (F.natDegree : ℝ)))
      rwa [Real.one_rpow] at h
    have h2 : (1 : ℝ) ≤ Real.log N ^ (max D₁ (2 + A)) := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith : (0 : ℝ) ≤ (max D₁ (2 + A)))
      rwa [Real.rpow_zero] at h
    have hH1 : (1 : ℝ) ≤ H := by
      calc (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := h1
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * 1 := by rw [mul_one]
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)
        _ ≤ H := hlo
    linarith
  -- the three leaves on the assembly window
  have hfm' : ∑ n ∈ win F N H, |Delta F n| ≤ K₁ * H * N * Real.log N ^ (-A) := by
    refine hfm N H hN1 ?_ ?_
    · have hLmono : Real.log N ^ D₁ ≤ Real.log N ^ (max D₁ (2 + A)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 hDmax
      calc N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D₁
          ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
            mul_le_mul_of_nonneg_left hLmono (Real.rpow_nonneg hN0.le _)
        _ ≤ H := hlo
    · have hLmono : Real.log N ^ (-(max D₁ (2 + A))) ≤ Real.log N ^ (-D₁) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A))) := hhi
        _ ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D₁) :=
            mul_le_mul_of_nonneg_left hLmono (Real.rpow_nonneg hN0.le _)
  have hss' : ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C₃ * H * Real.log N :=
    hss N H hN3 hHpos hHup
  -- the averageConstant relation
  have hav : averageConstant F = (F.leadingCoeff : ℝ) *
      (((Roots.rootResidues F 2).card : ℝ) / 2 * singularConstant *
        ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
          (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
    rw [averageConstant]
    exact avg_assoc _ _ _ _
  have hsa' : |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
      C₂ * N ^ (1 / (12 * (F.natDegree : ℝ))) :=
    hsa N H hN2 (by linarith) hHup
  -- the split through Delta
  have hRsplit : (∑ n ∈ win F N H, R (Fv F n).toNat) =
      (∑ n ∈ win F N H, Delta F n) +
        (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Delta]
    ring
  have hT1 : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
      (F.leadingCoeff : ℝ) * N * (∑ n ∈ win F N H, Sing (Fv F n).toNat) =
      ∑ n ∈ win F N H, ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  -- per-window-point bounds
  have hmem : ∀ n ∈ win F N H,
      N ^ (1 / (F.natDegree : ℝ)) ≤ (n : ℝ) ∧ (n : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) + H :=
    fun n hn => win_bounds hN0.le hHpos.le hn
  have hn1 : ∀ n ∈ win F N H, 1 ≤ (n : ℝ) := fun n hn => hx1.trans (hmem n hn).1
  have hn2x : ∀ n ∈ win F N H, (n : ℝ) ≤ 2 * N ^ (1 / (F.natDegree : ℝ)) := by
    intro n hn
    have h1 := (hmem n hn).2
    linarith [hHup, h1]
  have hxmono : ∀ n ∈ win F N H, (n : ℝ) ^ (F.natDegree - 1) ≤
      ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
    fun n hn => pow_le_pow_left₀ (by positivity) (hn2x n hn) _
  have hxk1 : ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) =
      (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
    mul_pow _ _ _
  have hxk2 : (F.natDegree - 1 : ℕ) + 1 = F.natDegree := by
    have h1 := hF.1
    omega
  have hpowN : ∀ n ∈ win F N H,
      (n : ℝ) ^ F.natDegree ≤ N + (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
        (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) ∧
      N ≤ (n : ℝ) ^ F.natDegree := by
    intro n hn
    constructor
    · have hbern := pow_le_pow_add_mul F.natDegree
        (N ^ (1 / (F.natDegree : ℝ)) + H) (N ^ (1 / (F.natDegree : ℝ)))
        hx0.le (by linarith) hF.1
      have hmono2 : (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) ≤
          ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [hHup]) (F.natDegree - 1)
      have hkH : 0 ≤ (F.natDegree : ℝ) * H := mul_nonneg hkpos.le hHpos.le
      have hstep3 : (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree +
            (F.natDegree : ℝ) *
              (N ^ (1 / (F.natDegree : ℝ)) + H - N ^ (1 / (F.natDegree : ℝ))) *
              (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) =
          N + (F.natDegree : ℝ) * H * (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := by
        rw [hxk]; ring
      calc (n : ℝ) ^ F.natDegree ≤ (N ^ (1 / (F.natDegree : ℝ)) + H) ^ F.natDegree :=
            pow_le_pow_left₀ (by positivity) (hmem n hn).2 _
        _ ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree +
              (F.natDegree : ℝ) *
                (N ^ (1 / (F.natDegree : ℝ)) + H - N ^ (1 / (F.natDegree : ℝ))) *
                (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := hbern
        _ = N + (F.natDegree : ℝ) * H *
              (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := hstep3
        _ ≤ N + (F.natDegree : ℝ) * H *
              ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
              by linarith [mul_le_mul_of_nonneg_left hmono2 hkH]
        _ = N + (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
              rw [hxk1]; ring
    · calc N = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := hxk.symm
        _ ≤ (n : ℝ) ^ F.natDegree := pow_le_pow_left₀ (by positivity) (hmem n hn).1 _
  have hpt : ∀ n ∈ win F N H,
      |((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
          |Sing (Fv F n).toNat| := by
    intro n hn
    have h1 := eval_sub_lead_le F n (by exact_mod_cast hn1 n hn : (1 : ℕ) ≤ n)
    have h2 := hpowN n hn
    have habs2 : |(n : ℝ) ^ F.natDegree - N| = (n : ℝ) ^ F.natDegree - N :=
      abs_of_nonneg (by linarith [h2.2])
    have htri : |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N| ≤
        |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree| +
          (F.leadingCoeff : ℝ) * |(n : ℝ) ^ F.natDegree - N| := by
      have hsplit : (Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N =
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree) +
            (F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N) := by ring
      have h2a := abs_add_le
        ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree)
        ((F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N))
      rw [hsplit]
      exact h2a.trans_eq (by rw [abs_mul, abs_of_pos ha0])
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hstep : (n : ℝ) ^ (F.natDegree - 1) ≤
        (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      calc (n : ℝ) ^ (F.natDegree - 1) ≤
            ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := hxmono n hn
        _ = (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by rw [hxk1]
    have hCFstep : (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) ≤
        (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      calc (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) ≤
            (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
              ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
            mul_le_mul_of_nonneg_left (hxmono n hn) hCF0
        _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * ((2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) := by rw [hxk1]
        _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by ring
    have hsub : (n : ℝ) ^ F.natDegree - N ≤
        (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      linarith [h2.1]
    have hNat : (F.leadingCoeff : ℝ) * |(n : ℝ) ^ F.natDegree - N| ≤
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      rw [habs2]
      calc (F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N) ≤
            (F.leadingCoeff : ℝ) * ((F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) :=
            mul_le_mul_of_nonneg_left hsub ha0.le
        _ = (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by ring
    linarith [htri, h1, hCFstep, hNat]
  have hT1b : |∑ n ∈ win F N H,
        ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N := by
    have hB0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
        (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      have hB1 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        mul_nonneg (mul_nonneg hCF0 h2p.le) (pow_nonneg hx0.le _)
      have hB2 : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
          H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hHpos.le)
          (pow_nonneg hx0.le _)
      linarith
    calc |∑ n ∈ win F N H,
            ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
        ∑ n ∈ win F N H,
          |((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ win F N H,
            (((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
                  (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
                (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
                  (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
              |Sing (Fv F n).toNat|) := Finset.sum_le_sum hpt
      _ = ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
            ∑ n ∈ win F N H, |Sing (Fv F n).toNat| := by rw [Finset.mul_sum]
      _ ≤ ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
            (C₃ * H * Real.log N) := mul_le_mul_of_nonneg_left hss' hB0
      _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * H *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N := by ring
  -- the two power conversions
  have hXL : Real.log N ^ (1 + A) ≤ N ^ (1 / (F.natDegree : ℝ)) :=
    hX₁ N hNX hN0
  have hHL : H * Real.log N ^ (1 + A) ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have hstep : H * Real.log N ^ (1 + A) ≤
        (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A)))) *
          Real.log N ^ (1 + A) :=
      mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hL0 _)
    have hjoin : (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A)))) *
        Real.log N ^ (1 + A) =
        N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) := by
      rw [Real.rpow_add hLpos (1 + A) (-(max D₁ (2 + A)))]
      ring
    have hsmall : Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_right D₁ (2 + A)] :
          ((1 : ℝ) + A) + -(max D₁ (2 + A)) ≤ 0)
      rwa [Real.rpow_zero] at h
    calc H * Real.log N ^ (1 + A) ≤
          N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) := by
            linarith [hstep, hjoin]
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsmall hx0.le
      _ = N ^ (1 / (F.natDegree : ℝ)) := by ring
  have hP1b : (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
      (2 : ℝ) ^ (F.natDegree - 1) *
      (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
      C₃ * H * N * Real.log N ^ (-A) := by
    have hsplitL : Real.log N = Real.log N ^ (1 + A) * Real.log N ^ (-A) := by
      have hexp : (1 : ℝ) + A + -A = 1 := by ring
      calc Real.log N = Real.log N ^ 1 := (Real.rpow_one _).symm
        _ = Real.log N ^ ((1 : ℝ) + A + -A) := by rw [hexp]
        _ = Real.log N ^ (1 + A) * Real.log N ^ (-A) := Real.rpow_add hLpos (1 + A) (-A)
    have h1 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := by
      calc (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (Real.log N ^ (1 + A) * Real.log N ^ (-A)) := by
            conv_lhs => rw [hsplitL]
        _ = ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
                Real.log N ^ (1 + A)) * Real.log N ^ (-A) := by ring
        _ ≤ ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
                N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXL (pow_nonneg hx0.le _))
                (Real.rpow_nonneg hL0 _)
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := by ring
    have h2 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
        (N ^ (1 / (F.natDegree : ℝ))) = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := by
      rw [← pow_succ (N ^ (1 / (F.natDegree : ℝ))) (F.natDegree - 1), hxk2]
    have hkey : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        N * Real.log N ^ (-A) := by
      calc (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := h1
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) := by ring
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree * Real.log N ^ (-A) := by rw [h2]
        _ = N * Real.log N ^ (-A) := by rw [hxk]
    have hc0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
        (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H :=
      mul_nonneg (mul_nonneg (mul_nonneg hCF0 h2p.le) hC₃.le) hHpos.le
    have hkeym : ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
        ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) ≤
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) * (N * Real.log N ^ (-A)) :=
      mul_le_mul_of_nonneg_left hkey hc0
    calc (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N
        = ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) := by ring
      _ ≤ ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) * (N * Real.log N ^ (-A)) := hkeym
      _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            C₃ * H * N * Real.log N ^ (-A) := by ring
  have hP1a : (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ *
      H * H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
      (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
      Real.log N ^ (-A) := by
    have hsplitL : Real.log N = Real.log N ^ (1 + A) * Real.log N ^ (-A) := by
      have hexp : (1 : ℝ) + A + -A = 1 := by ring
      calc Real.log N = Real.log N ^ 1 := (Real.rpow_one _).symm
        _ = Real.log N ^ ((1 : ℝ) + A + -A) := by rw [hexp]
        _ = Real.log N ^ (1 + A) * Real.log N ^ (-A) := Real.rpow_add hLpos (1 + A) (-A)
    have h1 : H * Real.log N ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A) := by
      calc H * Real.log N
          = H * (Real.log N ^ (1 + A) * Real.log N ^ (-A)) := by
            conv_lhs => rw [hsplitL]
        _ = (H * Real.log N ^ (1 + A)) * Real.log N ^ (-A) := by ring
        _ ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right hHL (Real.rpow_nonneg hL0 _)
    have h2 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
        (N ^ (1 / (F.natDegree : ℝ))) = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := by
      rw [← pow_succ (N ^ (1 / (F.natDegree : ℝ))) (F.natDegree - 1), hxk2]
    have hkey : H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        N * Real.log N ^ (-A) := by
      calc H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * (H * Real.log N) := by ring
        _ ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0.le _)
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) := by ring
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree * Real.log N ^ (-A) := by rw [h2]
        _ = N * Real.log N ^ (-A) := by rw [hxk]
    have hc0 : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
        C₃ * H :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hC₃.le) hHpos.le
    have hkeym : ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
          C₃ * H) * (H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) ≤
        ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          (N * Real.log N ^ (-A)) :=
      mul_le_mul_of_nonneg_left hkey hc0
    calc (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ *
          H * H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
        = ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          (H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) := by ring
      _ ≤ ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
            (N * Real.log N ^ (-A)) := hkeym
      _ = (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
            Real.log N ^ (-A) := by ring
  have hP2 : (F.leadingCoeff : ℝ) * N *
      |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
      (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A) := by
    have h1 : N ^ (1 / (12 * (F.natDegree : ℝ))) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := by
      have h12 : (12 : ℝ) * (F.natDegree : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hkpos)
      have h6 : (6 : ℝ) * (F.natDegree : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hkpos)
      have hexp : (1 : ℝ) / (12 * (F.natDegree : ℝ)) ≤ (1 : ℝ) / (6 * (F.natDegree : ℝ)) := by
        field_simp
        linarith [hkpos]
      exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3) hexp
    have h2 : Real.log N ^ A ≤ Real.log N ^ (max D₁ (2 + A)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_right D₁ (2 + A)])
    have hkey : N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A ≤ H := by
      calc N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A
          ≤ N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0 _)
        _ ≤ H := hlo
    have hkey2 : N ^ (1 / (12 * (F.natDegree : ℝ))) ≤ H * Real.log N ^ (-A) := by
      have hsplitL : Real.log N ^ A * Real.log N ^ (-A) = 1 := by
        rw [← Real.rpow_add hLpos, (by ring : A + -A = 0), Real.rpow_zero]
      calc N ^ (1 / (12 * (F.natDegree : ℝ)))
          = N ^ (1 / (12 * (F.natDegree : ℝ))) * (Real.log N ^ A * Real.log N ^ (-A)) := by
              rw [hsplitL, mul_one]
        _ = (N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A) * Real.log N ^ (-A) := by
              ring
        _ ≤ H * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hL0 _)
    calc (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
        (F.leadingCoeff : ℝ) * N * (C₂ * N ^ (1 / (12 * (F.natDegree : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsa' (mul_nonneg ha0.le hN0.le)
      _ ≤ (F.leadingCoeff : ℝ) * N * (C₂ * (H * Real.log N ^ (-A))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hkey2 hC₂) (mul_nonneg ha0.le hN0.le)
      _ = (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A) := by ring
  -- the middle identity and the final assembly
  have hid : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
      averageConstant F * H * N =
      (∑ n ∈ win F N H,
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat) +
        (F.leadingCoeff : ℝ) * N *
          ((∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
    have hflat : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
        averageConstant F * H * N =
        (∑ n ∈ win F N H,
            ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat) +
          (F.leadingCoeff : ℝ) * N * (∑ n ∈ win F N H, Sing (Fv F n).toNat) -
          (F.leadingCoeff : ℝ) * N *
            (((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) /
                  ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
      rw [← hT1, hav]
      ring
    rw [hflat]
    generalize hw : ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
      ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))) = w
    rw [← hT1]
    ring
  have hmid : |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
        averageConstant F * H * N| ≤
      |∑ n ∈ win F N H,
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| +
        (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| := by
    rw [hid]
    refine le_trans (abs_add_le _ _) ?_
    have habs1 : |(F.leadingCoeff : ℝ) * N *
          ((∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))))| =
        (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hN0.le]
    rw [habs1]
  calc |(∑ n ∈ win F N H, R (Fv F n).toNat) - averageConstant F * H * N|
      = |(∑ n ∈ win F N H, Delta F n) +
          ((∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N)| := by rw [hRsplit]; ring
    _ ≤ |(∑ n ∈ win F N H, Delta F n)| +
          |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N| := abs_add_le _ _
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (le_refl _)
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          (|∑ n ∈ win F N H,
              ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| +
            (F.leadingCoeff : ℝ) * N *
              |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
                ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
                  ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                    (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|) := add_le_add (le_refl _) hmid
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H *
              H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N +
            (F.leadingCoeff : ℝ) * N *
              |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
                ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
                  ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                    (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|) :=
          add_le_add (le_refl _) (by linarith [hT1b])
    _ ≤ K₁ * H * N * Real.log N ^ (-A) +
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          C₃ * H * N * Real.log N ^ (-A) +
        ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
          Real.log N ^ (-A) + (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A))) := by
        linarith [hfm', hP1b, hP1a, hP2]
    _ = (K₁ + (F.leadingCoeff : ℝ) * C₂ +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ +
          (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃) * H * N * Real.log N ^ (-A) := by
        ring

end LeanLab.Perelli1996.LogarithmicWindows

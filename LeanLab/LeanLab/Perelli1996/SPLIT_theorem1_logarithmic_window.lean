/-
The logarithmic-window mean square estimate is assembled from separate
 major-arc and minor-arc estimates on a common logarithmic scale.
-/
import LeanLab.Perelli1996.LogarithmicWindows

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- The logarithmic window supplies the same two arc parameters as the
power window, with the scale hypothesis `B ≤ D`. -/
private theorem logwin_arc_parameters (F : ℤ[X]) (hF : Admissible F) (D B : ℝ)
    (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      Real.log N ^ B / N ≤ 1 / 2 ∧ 2 ≤ LeanLab.Perelli1996.Decomp88.fareyOrder F N H B := by
  have ht1 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ht1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually
      (Filter.eventually_ge_atTop 16))
  refine ⟨max 3 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N H hN hH
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hb1 := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN2 : N₂ ≤ N :=
    (le_max_right N₁ N₂).trans ((le_max_right 3 (max N₁ N₂)).trans hN)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog.le B),
    Real.rpow_one, abs_of_pos hN0] at hb1
  refine ⟨(div_le_iff₀ hN0).mpr (by linarith), ?_⟩
  have hkR : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hF.1
  have hk : (0 : ℝ) < F.natDegree := by exact_mod_cast hF.1
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hH0 : 0 < H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog _)
    exact hp.trans_le hH
  have hNthird : (N ^ (1 / (3 * (F.natDegree : ℝ)))) ^ F.natDegree =
      N ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    field_simp
  have hlogfactor : (Real.log N ^ D) ^ F.natDegree * Real.log N ^ (-B / 4) =
      Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1
    ring
  have hDk : 0 ≤ D * (F.natDegree : ℝ) - B / 4 := by
    have hDkk : D ≤ D * (F.natDegree : ℝ) := by
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hkR)]
    have hBD : B ≤ D * (F.natDegree : ℝ) := hscale.trans hDkk
    linarith
  have hfactor : 1 ≤ Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) :=
    Real.one_le_rpow hlog1 hDk
  have hpow : (N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D) ^ F.natDegree ≤
      H ^ F.natDegree :=
    pow_le_pow_left₀ (by positivity) hH F.natDegree
  have hprod : N ^ (1 / 3 : ℝ) ≤
      N ^ (1 / 3 : ℝ) * Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := by
    have h := mul_le_mul_of_nonneg_left hfactor
      (Real.rpow_nonneg hN0.le (1 / 3 : ℝ))
    simpa using h
  have harg : 16 ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) := by
    calc
      16 ≤ N ^ (1 / 3 : ℝ) := hN₂ N hN2
      _ ≤ N ^ (1 / 3 : ℝ) * Real.log N ^ (D * (F.natDegree : ℝ) - B / 4) := hprod
      _ = (N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D) ^ F.natDegree *
          Real.log N ^ (-B / 4) := by rw [mul_pow, hNthird, mul_assoc, hlogfactor]
      _ ≤ H ^ F.natDegree * Real.log N ^ (-B / 4) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlog.le _)
  unfold LeanLab.Perelli1996.Decomp88.fareyOrder
  have hs : 4 ≤ Real.sqrt (H ^ F.natDegree * Real.log N ^ (-B / 4)) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact harg)
  linarith

/- The major-arc development below is transplanted from `Decomp103`;
only the three window-facing statements use logarithmic hypotheses. -/
/-- `1/(p-1)^2 <= 4/p^2` for `p >= 2`. -/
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


open Finset Real MeasureTheory
open LeanLab.Perelli1996.Decomp88

/-- An integer phase is trivial. -/
private theorem logwin_e_intCast (k : ℤ) : Kernel.e (k : ℝ) = 1 := by
  unfold Kernel.e
  rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- The additive kernel has modulus one. -/
private theorem logwin_norm_e (x : ℝ) : ‖Kernel.e x‖ = 1 := by
  simp [Kernel.e, Complex.norm_exp]

/-- Integer frequencies are periodic with period one. -/
private theorem logwin_e_int_mul_add_one (k : ℤ) (x : ℝ) : Kernel.e ((k : ℝ) * (x + 1)) = Kernel.e ((k : ℝ) * x) := by
  rw [mul_add, mul_one, Parseval103.e_add, logwin_e_intCast, mul_one]

/-- The coefficient integrand is continuous. -/
private theorem logwin_coefficientIntegrand_continuous (M m : ℕ) : Continuous (coefficientIntegrand M m) := by
  unfold coefficientIntegrand primeSum Kernel.e
  fun_prop

/-- The coefficient integrand has period one. -/
private theorem logwin_coefficientIntegrand_periodic (M m : ℕ) :
    Function.Periodic (coefficientIntegrand M m) 1 := by
  intro α
  unfold coefficientIntegrand primeSum
  have h1 : ∀ n : ℕ, Kernel.e ((n : ℝ) * (α + 1)) = Kernel.e ((n : ℝ) * α) := fun n => by
    simpa using logwin_e_int_mul_add_one (n : ℤ) α
  have h2 : Kernel.e (-(m : ℝ) * (α + 1)) = Kernel.e (-(m : ℝ) * α) := by
    simpa using logwin_e_int_mul_add_one (-(m : ℤ)) α
  simp only [h1, h2]

/-- The principal model weight mu q over phi q has modulus at most one. -/
private theorem logwin_norm_model_le (q : ℕ) (hq : 0 < q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  rw [norm_div]
  have hμ : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hφn : ‖(q.totient : ℂ)‖ = q.totient := by simp
  rw [hφn, div_le_one (by linarith)]
  linarith

/-- The prime sum of page 480 is the lab's Vinogradov sum S, since Lambda 0 is zero. -/
private theorem logwin_primeSum_eq_S (M : ℕ) (α : ℝ) : primeSum M α = LeanLab.PNTPort.Vinogradov.S M α := by
  unfold primeSum LeanLab.PNTPort.Vinogradov.S
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, Finset.mem_range] at hx hx'
    have : x = 0 := by omega
    subst this
    simp

/-- The kernel T on 0 to M is one plus the lab's Vinogradov kernel V. -/
private theorem logwin_T_eq_one_add_V (M : ℕ) (η : ℝ) :
    Kernel.T 0 (M + 1) η = 1 + LeanLab.PNTPort.Vinogradov.V M η := by
  unfold Kernel.T LeanLab.PNTPort.Vinogradov.V
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp [Kernel.e]
  · have hI : Finset.Icc 1 M = Finset.Ico (0 + 1) (M + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, ← Finset.sum_Ico_add' (fun n : ℕ => LeanLab.PNTPort.LargeSieve.e ((n : ℝ) * η)) 0 M 1,
      ← Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro n _
    simp only [zero_add]
    rfl

set_option maxHeartbeats 1600000 in
/-- Page 481 equation 2 via Vaughan 1981 Chapter 3, Lemma 3.1, from the
Siegel Walfisz theorem with partial summation: on the arc at a over q with q at most
L^B, the prime sum equals mu q over phi q times the kernel T up to an error saving any
fixed power of L. The radius L^B over N keeps the partial summation factor 1 plus N
times eta below a power of L. PROVED from LeanLab.PNTPort.Vinogradov.major_arc, which rests on
the lab's unconditional PNTPort.PsiChi.siegelWalfisz. -/
private theorem logwin_leaf_arc_pointwise (c : ℝ) (hc : 0 < c) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log N ^ B → ∀ a : ℕ, Nat.Coprime a q → ∀ η : ℝ,
      |η| ≤ Real.log N ^ B / N →
      ‖primeSum ⌊c * N⌋₊ ((a : ℝ) / q + η) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          Kernel.T 0 (⌊c * N⌋₊ + 1) η‖ ≤ C * N * Real.log N ^ (-A) := by
  obtain ⟨c', hc', K, hK, hmaj⟩ := LeanLab.PNTPort.Vinogradov.major_arc (B + 1) (by positivity)
  set D := A + 2 * B with hD
  have hF1 := (isLittleO_log_rpow_rpow_atTop (D + 2) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hF1
  have hsq : Filter.Tendsto (fun N : ℝ => Real.sqrt (Real.log N)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hF2 := (isLittleO_rpow_exp_pos_mul_atTop (2 * D) (by positivity : 0 < c' / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hsq.eventually hF2)
  set N₀ := max (max 3 (max N₁ N₂))
    (max ((2 * Real.exp 4 + 2) / c) (Real.exp (2 * |Real.log (c / 2)| + 2 ^ (B + 1) + 1)))
    with hN₀def
  set C := (1 + 2 * π * c) * (7 * Real.sqrt c + K * c + (|Real.log c| + 1) / Real.log 2) + 2
    with hCdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, N₀, by positivity, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro N hN q hq hqL a hcop η hη
  have hN3 : 3 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN1' : N₁ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN2' : N₂ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hNc : (2 * Real.exp 4 + 2) / c ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : Real.exp (2 * |Real.log (c / 2)| + 2 ^ (B + 1) + 1) ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hLdef
  have hLbig : 2 * |Real.log (c / 2)| + 2 ^ (B + 1) + 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNe
    rwa [Real.log_exp] at this
  have h2B : (0 : ℝ) < 2 ^ (B + 1) := by positivity
  have habs : 0 ≤ |Real.log (c / 2)| := abs_nonneg _
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hcN : 2 * Real.exp 4 + 2 ≤ c * N := by
    have := (div_le_iff₀ hc).mp hNc
    linarith
  set M := ⌊c * N⌋₊ with hMdef
  have hMhi : (M : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hMlt : c * N < M + 1 := Nat.lt_floor_add_one _
  have he4 : 0 < Real.exp 4 := Real.exp_pos 4
  have hMlo : c * N / 2 ≤ M := by linarith
  have hM4 : Real.exp 4 ≤ M := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  set LM := Real.log M with hLMdef
  have hLMlo : L / 2 ≤ LM := by
    have h1 := Real.log_le_log (by positivity) hMlo
    rw [show c * N / 2 = (c / 2) * N by ring, Real.log_mul (by positivity) hN0.ne'] at h1
    have : -|Real.log (c / 2)| ≤ Real.log (c / 2) := neg_abs_le _
    linarith
  have hLMhi : LM ≤ (|Real.log c| + 1) * L := by
    have h1 := Real.log_le_log hMpos hMhi
    rw [Real.log_mul hc.ne' hN0.ne'] at h1
    have : Real.log c ≤ |Real.log c| := le_abs_self _
    nlinarith [abs_nonneg (Real.log c)]
  -- the modulus condition of the major arc lemma
  have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hq' : (q : ℝ) ≤ LM ^ (B + 1) := by
    have h1 : L ^ B ≤ (L / 2) ^ (B + 1) := by
      rw [Real.div_rpow hL.le (by norm_num), Real.rpow_add_one hL.ne', Real.rpow_add_one
        (by norm_num : (2 : ℝ) ≠ 0)]
      rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)] at h2B hLbig
      have hLB : 0 < L ^ B := by positivity
      have h2 : (0 : ℝ) < 2 ^ B := by positivity
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show 2 ^ B * 2 ≤ L by linarith) hLB.le]
    have h2 : (L / 2) ^ (B + 1) ≤ LM ^ (B + 1) :=
      Real.rpow_le_rpow (by positivity) hLMlo (by positivity)
    linarith
  have hmaj' := hmaj M hM4 q hq hq' (a : ℤ) (Nat.isCoprime_iff_coprime.mpr hcop) η
  simp only [Int.cast_natCast] at hmaj'
  rw [logwin_primeSum_eq_S, logwin_T_eq_one_add_V]
  set d : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) with hd
  have hdn : ‖d‖ ≤ 1 := logwin_norm_model_le q hq
  have hsplit : LeanLab.PNTPort.Vinogradov.S M (a / q + η) - d * (1 +
      LeanLab.PNTPort.Vinogradov.V M η) =
      (LeanLab.PNTPort.Vinogradov.S M (a / q + η) - d * LeanLab.PNTPort.Vinogradov.V M η) - d := by
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  -- bounds on the pieces of the major arc error
  set E := Real.exp (-c' * (Real.sqrt L / 2)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hY : 1 + 2 * π * |η| * M ≤ (1 + 2 * π * c) * L ^ B := by
    have h1 : |η| * M ≤ c * L ^ B := by
      calc |η| * M ≤ (L ^ B / N) * (c * N) := mul_le_mul hη hMhi (by positivity) (by positivity)
        _ = c * L ^ B := by field_simp
    nlinarith [Real.pi_pos]
  have hsqM : Real.sqrt M ≤ Real.sqrt c * Real.sqrt N := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hMhi
  have hEM : Real.exp (-c' * Real.sqrt (LM / 2)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h1 : Real.sqrt L / 2 ≤ Real.sqrt (LM / 2) := by
      have h4 : Real.sqrt L / 2 = Real.sqrt (L / 4) := by
        rw [Real.sqrt_div' L (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hlogq : Real.log q ≤ L ^ B := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q by exact_mod_cast hq)
    linarith
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hLM0 : 0 ≤ LM := by linarith
  have hbr : 7 * Real.sqrt M + q * K * M * Real.exp (-c' * Real.sqrt (LM / 2)) +
      Real.log q / Real.log 2 * LM ≤
      7 * Real.sqrt c * Real.sqrt N + L ^ B * K * (c * N) * E +
        L ^ B * ((|Real.log c| + 1) * L) / Real.log 2 := by
    have t1 : 7 * Real.sqrt M ≤ 7 * Real.sqrt c * Real.sqrt N := by nlinarith
    have t2 : q * K * M * Real.exp (-c' * Real.sqrt (LM / 2)) ≤ L ^ B * K * (c * N) * E := by
      have := Real.exp_pos (-c' * Real.sqrt (LM / 2))
      gcongr
    have t3 : Real.log q / Real.log 2 * LM ≤ L ^ B * ((|Real.log c| + 1) * L) / Real.log 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
    linarith
  -- the four comparisons with N L^(-A)
  have hLA : L ^ A * L ^ (-A) = 1 := by
    rw [Real.rpow_neg hL.le, mul_inv_cancel₀ (by positivity)]
  have hW0 : 0 < L ^ (-A) := by positivity
  have hF1N := hN₁ N hN1'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul] at hF1N
  have hsqN : Real.sqrt N = N ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow N
  have hsqN1 : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left]
    · nlinarith
    · linarith
  have hsqsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hmono : ∀ x : ℝ, x ≤ D + 2 → L ^ x ≤ Real.sqrt N := fun x hx => by
    rw [hsqN]
    exact (Real.rpow_le_rpow_of_exponent_le hL1 hx).trans hF1N
  have w1 : Real.sqrt N * L ^ B ≤ N * L ^ (-A) := by
    have h1 : L ^ B * L ^ A ≤ Real.sqrt N := by
      rw [← Real.rpow_add hL]
      exact hmono _ (by rw [hD]; linarith)
    calc Real.sqrt N * L ^ B = Real.sqrt N * (L ^ B * L ^ A) * L ^ (-A) := by
          linear_combination (-(Real.sqrt N * L ^ B)) * hLA
      _ ≤ Real.sqrt N * Real.sqrt N * L ^ (-A) := by gcongr
      _ = N * L ^ (-A) := by rw [hsqsq]
  have w2 : L ^ B * L ^ B * E * N ≤ N * L ^ (-A) := by
    have hF2N := hN₂ N hN2'
    simp only [Real.norm_eq_abs] at hF2N
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_mul] at hF2N
    have hpow : Real.sqrt L ^ (2 * D) = L ^ D := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      congr 1
      ring
    rw [hpow] at hF2N
    have h1 : L ^ B * L ^ B * L ^ A ≤ Real.exp (c' * (Real.sqrt L / 2)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      calc L ^ (B + B + A) = L ^ D := by rw [hD]; congr 1; ring
        _ ≤ _ := by convert hF2N using 2; ring
    have hEE : Real.exp (c' * (Real.sqrt L / 2)) * E = 1 := by
      rw [hEdef, ← Real.exp_add]
      simp
    calc L ^ B * L ^ B * E * N = (L ^ B * L ^ B * L ^ A) * E * N * L ^ (-A) := by
          linear_combination (-(L ^ B * L ^ B * E * N)) * hLA
      _ ≤ Real.exp (c' * (Real.sqrt L / 2)) * E * N * L ^ (-A) := by gcongr
      _ = N * L ^ (-A) := by rw [hEE]; ring
  have w3 : L ^ B * L ^ B * L ≤ N * L ^ (-A) := by
    have h1 : L ^ B * L ^ B * L * L ^ A ≤ N := by
      have : L ^ B * L ^ B * L * L ^ A = L ^ (B + B + 1 + A) := by
        rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
      rw [this]
      exact (hmono _ (by rw [hD]; linarith)).trans hsqN1
    calc L ^ B * L ^ B * L = (L ^ B * L ^ B * L * L ^ A) * L ^ (-A) := by
          linear_combination (-(L ^ B * L ^ B * L)) * hLA
      _ ≤ N * L ^ (-A) := by gcongr
  have w4 : 1 ≤ N * L ^ (-A) := by
    have h1 : L ^ A ≤ N := (hmono _ (by rw [hD]; linarith)).trans hsqN1
    calc (1 : ℝ) = L ^ A * L ^ (-A) := hLA.symm
      _ ≤ N * L ^ (-A) := by gcongr
  have hY0 : 0 ≤ 1 + 2 * π * |η| * M := by positivity
  have hbr0 : 0 ≤ 7 * Real.sqrt c * Real.sqrt N + L ^ B * K * (c * N) * E +
        L ^ B * ((|Real.log c| + 1) * L) / Real.log 2 := by positivity
  have hX := mul_le_mul hbr hY hY0 hbr0
  have hexpand : (7 * Real.sqrt c * Real.sqrt N + L ^ B * K * (c * N) * E +
        L ^ B * ((|Real.log c| + 1) * L) / Real.log 2) * ((1 + 2 * π * c) * L ^ B) =
      (1 + 2 * π * c) * (7 * Real.sqrt c * (Real.sqrt N * L ^ B) +
        K * c * (L ^ B * L ^ B * E * N) +
        (|Real.log c| + 1) / Real.log 2 * (L ^ B * L ^ B * L)) := by
    field_simp
  rw [hexpand] at hX
  have hk1 : 0 ≤ 1 + 2 * π * c := by positivity
  have hk2 : 0 ≤ 7 * Real.sqrt c := by positivity
  have hk3 : 0 ≤ K * c := by positivity
  have hk4 : 0 ≤ (|Real.log c| + 1) / Real.log 2 := by positivity
  have hsum : 7 * Real.sqrt c * (Real.sqrt N * L ^ B) + K * c * (L ^ B * L ^ B * E * N) +
      (|Real.log c| + 1) / Real.log 2 * (L ^ B * L ^ B * L) ≤
      (7 * Real.sqrt c + K * c + (|Real.log c| + 1) / Real.log 2) * (N * L ^ (-A)) := by
    have := mul_le_mul_of_nonneg_left w1 hk2
    have := mul_le_mul_of_nonneg_left w2 hk3
    have := mul_le_mul_of_nonneg_left w3 hk4
    nlinarith
  have hX2 := hX.trans (mul_le_mul_of_nonneg_left hsum hk1)
  calc _ ≤ (1 + 2 * π * c) * ((7 * Real.sqrt c + K * c + (|Real.log c| + 1) / Real.log 2) *
          (N * L ^ (-A))) + 1 := add_le_add (hmaj'.trans hX2) hdn
    _ ≤ C * N * L ^ (-A) := by
      rw [hCdef]
      nlinarith

/-- Coprimality of an integer numerator with a natural modulus. -/
private theorem logwin_coprime_iff_isCoprime (a : ℤ) (q : ℕ) : Nat.Coprime a.natAbs q ↔ IsCoprime a (q : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  rfl

/-- Page 480: the primary major arcs are invariant under translation by one. -/
private theorem logwin_mem_majorArcs_add_one (N B α : ℝ) : α + 1 ∈ majorArcs N B ↔ α ∈ majorArcs N B := by
  constructor
  · rintro ⟨q, hq, hqB, a, hcop, hα⟩
    refine ⟨q, hq, hqB, a - q, ?_, ?_⟩
    · rw [logwin_coprime_iff_isCoprime] at hcop ⊢
      have := hcop.add_mul_left_left (-1)
      rwa [mul_neg_one, ← sub_eq_add_neg] at this
    · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have : α - ((a - q : ℤ) : ℝ) / q = α + 1 - (a : ℝ) / q := by
        push_cast; field_simp; ring
      rwa [this]
  · rintro ⟨q, hq, hqB, a, hcop, hα⟩
    refine ⟨q, hq, hqB, a + q, ?_, ?_⟩
    · rw [logwin_coprime_iff_isCoprime] at hcop ⊢
      have := hcop.add_mul_left_left 1
      rwa [mul_one] at this
    · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have : α + 1 - ((a + q : ℤ) : ℝ) / q = α - (a : ℝ) / q := by
        push_cast; field_simp; ring
      rwa [this]

/-- Page 480: two primary arcs with moduli at most P and radius r, 2 r P^2 below one, meet
only when they are the same arc. -/
private theorem logwin_arcs_eq_of_mem (P r : ℝ) (hsmall : 2 * r * (P * P) < 1) (q q' a a' : ℕ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqP : (q : ℝ) ≤ P) (hqP' : (q' : ℝ) ≤ P)
    (hc : Nat.Coprime a q) (hc' : Nat.Coprime a' q') (x : ℝ)
    (hx : x ∈ Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r))
    (hx' : x ∈ Set.Icc ((a' : ℝ) / q' - r) ((a' : ℝ) / q' + r)) : q = q' ∧ a = a' := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hdiff : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ 2 * r := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hk : ((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ) = ((a : ℝ) / q - (a' : ℝ) / q') * (q * q') := by
    push_cast; field_simp
  have hqq : (q : ℝ) * q' ≤ P * P := mul_le_mul hqP hqP' hq0'.le (hq0.le.trans hqP)
  have hbound : |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| < 1 := by
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
    have hr0 : 0 ≤ r := by linarith [abs_nonneg ((a : ℝ) / q - (a' : ℝ) / q')]
    calc |(a : ℝ) / q - (a' : ℝ) / q'| * (q * q') ≤ 2 * r * (q * q') := by gcongr
      _ ≤ 2 * r * (P * P) := by gcongr
      _ < 1 := hsmall
  have heq : a * q' = a' * q := by
    rw [abs_lt] at hbound
    have h1 : ((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) < 1 := by
      have := hbound.2; exact_mod_cast this
    have h2 : -1 < ((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) := by
      have := hbound.1; exact_mod_cast this
    omega
  have hd1 : q ∣ q' := by
    have : q ∣ q' * a := ⟨a', by rw [mul_comm q' a, heq, mul_comm]⟩
    exact hc.symm.dvd_of_dvd_mul_right this
  have hd2 : q' ∣ q := by
    have : q' ∣ q * a' := ⟨a, by rw [mul_comm q a', ← heq, mul_comm]⟩
    exact hc'.symm.dvd_of_dvd_mul_right this
  have hqq' : q = q' := Nat.dvd_antisymm hd1 hd2
  refine ⟨hqq', ?_⟩
  subst hqq'
  exact Nat.eq_of_mul_eq_mul_right hq heq

/-- PROVED. Page 480, definition of the primary major arcs: for N large the arcs at a over q
with q at most L^B and radius L^B over N are disjoint, the arcs at 0 and 1 join by
periodicity, and the integral over the major arcs in the unit interval is the sum of the
integrals over the single arcs, indexed by q at most L^B and the reduced residues a. -/
private theorem logwin_leaf_arc_integral_split (B : ℝ) (hB : 0 < B) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ f : ℝ → ℂ, Continuous f →
      Function.Periodic f 1 →
      ∫ α in Set.Icc 0 1 ∩ majorArcs N B, f α =
        ∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∫ η in (-(Real.log N ^ B / N))..(Real.log N ^ B / N), f ((a : ℝ) / q + η) := by
  have hF := (isLittleO_log_rpow_rpow_atTop (3 * B) (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hF
  refine ⟨max 3 N₁, le_max_left _ _, ?_⟩
  intro N hN f hf hper
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  set P := Real.log N ^ B with hP
  set r := P / N with hr
  have hP0 : 0 < P := by positivity
  have hr0 : 0 < r := by positivity
  have hsmall : 2 * r * (P * P) < 1 := by
    have h1 := hN₁ N ((le_max_right _ _).trans hN)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), Real.rpow_one] at h1
    have h3 : Real.log N ^ (3 * B) = P * P * P := by
      rw [hP, ← Real.rpow_add hL, ← Real.rpow_add hL]; congr 1; ring
    rw [h3] at h1
    have : 2 * r * (P * P) = 2 * (P * P * P) / N := by rw [hr]; field_simp
    rw [this, div_lt_one hN0]
    linarith
  have hqr : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P → 2 * r * q < 1 := by
    intro q hq hqP
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (q : ℝ) ≤ P * P := by nlinarith
    calc 2 * r * q ≤ 2 * r * (P * P) := by gcongr
      _ < 1 := hsmall
  have hinv : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P → 2 * r < 1 / q := by
    intro q hq hqP
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    rw [lt_div_iff₀ hq0]
    exact hqr q hq hqP
  have hMA : MeasurableSet (majorArcs N B) := by
    unfold majorArcs; measurability
  have hgper : Function.Periodic ((majorArcs N B).indicator f) 1 := by
    intro α
    simp only [Set.indicator, hper α]
    by_cases h : α ∈ majorArcs N B
    · rw [if_pos ((logwin_mem_majorArcs_add_one N B α).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((logwin_mem_majorArcs_add_one N B α).mp h')), if_neg h]
  set Q := ⌊P⌋₊ with hQ
  let idx := (Icc 1 Q).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))
  let J : (Σ _ : ℕ, ℕ) → Set ℝ := fun i => Set.Icc ((i.2 : ℝ) / i.1 - r) ((i.2 : ℝ) / i.1 + r)
  have hmemidx : ∀ i ∈ idx, 1 ≤ i.1 ∧ (i.1 : ℝ) ≤ P ∧ i.2 < i.1 ∧ Nat.Coprime i.2 i.1 := by
    intro i hi
    simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1.1, (Nat.cast_le.mpr hi.1.2).trans (Nat.floor_le hP0.le), hi.2.1, hi.2.2⟩
  have step1 : ∫ α in Set.Icc 0 1 ∩ majorArcs N B, f α =
      ∫ α in (0 : ℝ)..1, (majorArcs N B).indicator f α := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hMA]
  have step2 : ∫ α in (0 : ℝ)..1, (majorArcs N B).indicator f α =
      ∫ α in Set.Ioc (-r) (-r + 1) ∩ majorArcs N B, f α := by
    have := hgper.intervalIntegral_add_eq 0 (-r)
    rw [zero_add] at this
    rw [this, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hMA]
  have hae : (Set.Ioc (-r) (-r + 1) ∩ majorArcs N B : Set ℝ) =ᵐ[volume] ⋃ i ∈ idx, J i := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · apply measure_mono_null _ (measure_singleton (-r + 1))
      rintro α ⟨⟨⟨hlo, hhi⟩, q, hq, hqP, a, hcop, hα⟩, hU⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      apply hU
      rw [abs_le] at hα
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have h2r := hinv q hq hqP
      rcases lt_or_ge a 0 with ha | ha
      · exfalso
        have ha1 : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
        have : (a : ℝ) / q ≤ -1 / q := div_le_div_of_nonneg_right ha1 hq0.le
        have h1q : -1 / (q : ℝ) = -(1 / q) := by ring
        linarith
      rcases lt_or_ge a q with haq | haq
      · lift a to ℕ using ha
        simp only [Set.mem_iUnion]
        refine ⟨⟨q, a⟩, ?_, ?_⟩
        · simp only [idx, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨hq, Nat.le_floor hqP⟩, by exact_mod_cast haq, ?_⟩
          simpa using hcop
        · simp only [J, Set.mem_Icc]
          push_cast at hα
          constructor <;> linarith
      · exfalso
        have ha1 : (q : ℝ) ≤ a := by exact_mod_cast haq
        have : (1 : ℝ) ≤ (a : ℝ) / q := by rw [le_div_iff₀ hq0]; linarith
        apply hne
        linarith
    · apply measure_mono_null _ (measure_singleton (-r))
      intro α hα
      simp only [Set.mem_diff, Set.mem_iUnion] at hα
      obtain ⟨⟨i, hi, hαi⟩, hn⟩ := hα
      obtain ⟨hq1, hqP, haq, hcop⟩ := hmemidx i hi
      rw [Set.mem_singleton_iff]
      by_contra hne
      apply hn
      have hq0 : (0 : ℝ) < i.1 := by exact_mod_cast hq1
      have h2r := hinv i.1 hq1 hqP
      simp only [J, Set.mem_Icc] at hαi
      have ha0 : (0 : ℝ) ≤ (i.2 : ℝ) / i.1 := by positivity
      have haq' : (i.2 : ℝ) + 1 ≤ i.1 := by exact_mod_cast haq
      have hfrac0 : (i.2 : ℝ) / i.1 ≤ ((i.1 : ℝ) - 1) / i.1 :=
        div_le_div_of_nonneg_right (by linarith) hq0.le
      have hfrace : ((i.1 : ℝ) - 1) / i.1 = 1 - 1 / i.1 := by field_simp
      refine ⟨⟨lt_of_le_of_ne (by linarith) (Ne.symm hne), by linarith⟩, i.1, hq1, hqP,
        (i.2 : ℤ), by simpa using hcop, ?_⟩
      rw [abs_le]; push_cast; constructor <;> linarith
  have hdisj : Set.Pairwise (↑idx) (Function.onFun Disjoint J) := by
    intro i hi j hj hij
    show Disjoint (J i) (J j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨hq1, hqP, -, hcop⟩ := hmemidx i hi
    obtain ⟨hq1', hqP', -, hcop'⟩ := hmemidx j hj
    obtain ⟨h1, h2⟩ := logwin_arcs_eq_of_mem P r hsmall i.1 j.1 i.2 j.2 hq1 hq1' hqP hqP' hcop hcop'
      x hxi hxj
    exact hij (Sigma.ext h1 (heq_of_eq h2))
  rw [step1, step2, setIntegral_congr_set hae,
    integral_biUnion_finset idx (fun i _ => measurableSet_Icc) hdisj
      (fun i _ => hf.integrableOn_Icc), Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  simp only [J]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left f ((a : ℝ) / q), sub_eq_add_neg]

/-- Page 481 equation 2: the Ramanujan coefficient as a sum over reduced residues of the
squared principal model weight times the phase at minus m a over q. -/
private theorem logwin_coefficient_eq_sum (m q : ℕ) (hq : 0 < q) :
    (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) =
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) := by
  have h := RamanujanInt400.ramanujanSumInt_eq_natAbs q (-(m : ℤ)) hq
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at h
  rw [← h, RamanujanInt400.ramanujanSumInt, Finset.mul_sum, div_pow]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  push_cast
  ring

/-- Page 481 equation 2, PROVED from logwin_leaf_arc_pointwise and logwin_leaf_arc_integral_split, both proved:
the major arc integral of the coefficient integrand is the finite singular partial sum
times the central kernel integral, up to N L^(-A/2). The error on each arc is the
pointwise error times twice the kernel bound times the arc length, and there are at
most L^(2B) arcs. -/
private theorem logwin_arc_model (c : ℝ) (hc : 0 < c) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ m : ℕ,
      ‖(∫ α in Set.Icc 0 1 ∩ majorArcs N B, coefficientIntegrand ⌊c * N⌋₊ m α) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) *
          (∫ α in (-(Real.log N ^ B / N))..(Real.log N ^ B / N),
            Kernel.T 0 (⌊c * N⌋₊ + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α))‖ ≤
        C * N * Real.log N ^ (-A / 2) := by
  obtain ⟨N₁, hN₁, hsplit⟩ := logwin_leaf_arc_integral_split B hB
  obtain ⟨C₁, N₂, hC₁, hN₂, hpt⟩ := logwin_leaf_arc_pointwise c hc (3 * B + A / 2) B
    (by positivity) hB
  refine ⟨2 * C₁ * (C₁ + 2 * c + 2), max (max N₁ N₂) (Real.exp 1), by positivity,
    hN₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN m
  have hN₁' : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂' : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := hN₁.trans hN₁'
  have hN0 : 0 < N := by linarith
  have hL1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) hNe
  have hL : 0 < Real.log N := by linarith
  set M := ⌊c * N⌋₊ with hM
  set L := Real.log N with hLdef
  set r := L ^ B / N with hr
  set Q := ⌊L ^ B⌋₊ with hQ
  have hr0 : 0 ≤ r := by positivity
  set ε := C₁ * N * L ^ (-(3 * B + A / 2)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεN : ε ≤ C₁ * N := by
    have : L ^ (-(3 * B + A / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
      have : 0 < 3 * B + A / 2 := by positivity
      linarith)
    calc ε = C₁ * N * L ^ (-(3 * B + A / 2)) := rfl
      _ ≤ C₁ * N * 1 := by gcongr
      _ = C₁ * N := by ring
  have hMN : (M : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  set d : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) with hd
  set g : ℝ → ℂ := fun η => Kernel.T 0 (M + 1) η ^ 2 * Kernel.e (-(m : ℝ) * η) with hg
  have hgc : Continuous g := by
    simp only [hg, Kernel.T, Kernel.e]
    fun_prop
  have hfc := logwin_coefficientIntegrand_continuous M m
  rw [hsplit N hN₁' _ hfc (logwin_coefficientIntegrand_periodic M m)]
  -- rewrite the main term as a sum over the arcs
  have hmain : (∑ q ∈ Icc 1 Q, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) * (∫ η in (-r)..r, g η) =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ η in (-r)..r, d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [logwin_coefficient_eq_sum m q (Finset.mem_Icc.mp hq).1, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_const_mul]
  rw [hmain, ← Finset.sum_sub_distrib]
  -- the bound on one arc
  have harc : ∀ q ∈ Icc 1 Q, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ‖(∫ η in (-r)..r, coefficientIntegrand M m ((a : ℝ) / q + η)) -
        ∫ η in (-r)..r, d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η‖ ≤
        ε * (ε + 2 * (M + 1)) * (2 * r) := by
    intro q hq a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ L ^ B :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
    have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have hi1 : IntervalIntegrable (fun η => coefficientIntegrand M m ((a : ℝ) / q + η))
        volume (-r) r := by
      apply Continuous.intervalIntegrable
      exact hfc.comp (continuous_const.add continuous_id)
    have hi2 : IntervalIntegrable
        (fun η => d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η) volume (-r) r := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul hgc
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -r) (b := r) (C := ε * (ε + 2 * (M + 1)))
      (f := fun η => coefficientIntegrand M m ((a : ℝ) / q + η) -
        d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η) ?_
    · have hlen : |r - -r| = 2 * r := by rw [abs_of_nonneg (by linarith)]; ring
      simpa only [hlen] using hbound
    intro η hη
    have hηr : |η| ≤ r := by
      rw [Set.uIoc_of_le (by linarith)] at hη
      exact abs_le.mpr ⟨hη.1.le, hη.2⟩
    have hE := hpt N hN₂' q hq1 hqQ a hcop η hηr
    set S := primeSum M ((a : ℝ) / q + η) with hS
    set T := Kernel.T 0 (M + 1) η with hT
    have hdT : ‖d q * T‖ ≤ M + 1 := by
      rw [norm_mul]
      have h1 := logwin_norm_model_le q hq1
      have h2 : ‖T‖ ≤ ((M + 1 : ℕ) : ℝ) := Kernel.norm_T_le 0 (M + 1) η
      push_cast at h2
      calc ‖d q‖ * ‖T‖ ≤ 1 * (M + 1) := by gcongr
        _ = M + 1 := one_mul _
    have hphase : Kernel.e (-(m : ℝ) * ((a : ℝ) / q + η)) =
        Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * Kernel.e (-(m : ℝ) * η) := by
      rw [mul_add, Parseval103.e_add]
    have hexp : coefficientIntegrand M m ((a : ℝ) / q + η) -
        d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η =
        Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * Kernel.e (-(m : ℝ) * η) *
          ((S - d q * T) * ((S - d q * T) + 2 * (d q * T))) := by
      simp only [coefficientIntegrand, hg, hphase]
      rw [← hS, ← hT]
      ring
    rw [hexp, norm_mul, norm_mul, logwin_norm_e, logwin_norm_e, one_mul, one_mul, norm_mul]
    have hsum : ‖(S - d q * T) + 2 * (d q * T)‖ ≤ ε + 2 * (M + 1) := by
      calc ‖(S - d q * T) + 2 * (d q * T)‖ ≤ ‖S - d q * T‖ + ‖2 * (d q * T)‖ := norm_add_le _ _
        _ = ‖S - d q * T‖ + 2 * ‖d q * T‖ := by rw [norm_mul]; norm_num
        _ ≤ ε + 2 * (M + 1) := by gcongr
    exact mul_le_mul hE hsum (norm_nonneg _) hε0
  -- count the arcs
  have hcount : ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ε * (ε + 2 * (M + 1)) * (2 * r) ≤ (Q : ℝ) * Q * (ε * (ε + 2 * (M + 1)) * (2 * r)) := by
    have hX : 0 ≤ ε * (ε + 2 * (M + 1)) * (2 * r) := by positivity
    calc ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ε * (ε + 2 * (M + 1)) * (2 * r)
        ≤ ∑ q ∈ Icc 1 Q, (Q : ℝ) * (ε * (ε + 2 * (M + 1)) * (2 * r)) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have h1 : ((range q).filter (fun a => Nat.Coprime a q)).card ≤ q :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast h1.trans (Finset.mem_Icc.mp hq).2
      _ = (Q : ℝ) * Q * (ε * (ε + 2 * (M + 1)) * (2 * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          simp only [add_tsub_cancel_right]
          ring
  have hQB : (Q : ℝ) ≤ L ^ B := Nat.floor_le (by positivity)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hfinal : (Q : ℝ) * Q * (ε * (ε + 2 * (M + 1)) * (2 * r)) ≤
      2 * C₁ * (C₁ + 2 * c + 2) * N * L ^ (-A / 2) := by
    have hinner : ε + 2 * ((M : ℝ) + 1) ≤ (C₁ + 2 * c + 2) * N := by
      nlinarith
    have hpow : L ^ B * L ^ B * L ^ B * L ^ (-(3 * B + A / 2)) = L ^ (-A / 2) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    have hQQ : (Q : ℝ) * Q ≤ L ^ B * L ^ B := mul_le_mul hQB hQB hQ0 (by positivity)
    calc (Q : ℝ) * Q * (ε * (ε + 2 * (M + 1)) * (2 * r))
        ≤ L ^ B * L ^ B * (ε * ((C₁ + 2 * c + 2) * N) * (2 * r)) := by
          apply mul_le_mul hQQ _ (by positivity) (by positivity)
          gcongr
      _ = 2 * C₁ * (C₁ + 2 * c + 2) * N * (L ^ B * L ^ B * L ^ B * L ^ (-(3 * B + A / 2))) := by
          rw [hε, hr]
          field_simp
      _ = 2 * C₁ * (C₁ + 2 * c + 2) * N * L ^ (-A / 2) := by rw [hpow]
  calc _ ≤ ∑ q ∈ Icc 1 Q, ‖(∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∫ η in (-r)..r, coefficientIntegrand M m ((a : ℝ) / q + η)) -
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∫ η in (-r)..r, d q ^ 2 * Kernel.e (-(m : ℝ) * ((a : ℝ) / q)) * g η‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ε * (ε + 2 * (M + 1)) * (2 * r) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => harc q hq a ha))
    _ ≤ _ := hcount
    _ ≤ _ := hfinal


open Finset Real

/-- The reciprocal Euler product for the positive totient ratio. -/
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


open Finset Real MeasureTheory

/-- Every finite Ramanujan principal model has a logarithmic central kernel error. -/
private theorem logwin_finite_model_error :
    ∃ C : ℝ, 0 < C ∧ ∀ m M : ℕ, 0 < m → m ≤ M → ∀ s : Finset ℕ,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ‖(∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) *
          (∫ α in (-δ)..δ, Kernel.T 0 (M + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α)) -
        (m : ℂ) * (∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)))‖ ≤
        C * (1 + Real.log m) * (1 + 1 / (2 * δ)) := by
  obtain ⟨C, hC, hbound⟩ := logwin_sum_norm_le_log
  refine ⟨C, hC, ?_⟩
  intro m M hm hmM s δ hδ hhalf
  have hs : ‖∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ ≤ C * (1 + Real.log m) := by
    calc
      _ ≤ ∑ q ∈ s, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ := norm_sum_le _ _
      _ ≤ ∑' q : ℕ, ‖(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))‖ :=
        (logwin_summable_norm_coefficient m hm).sum_le_tsum s (fun _ _ => norm_nonneg _)
      _ ≤ _ := hbound m hm
  have hk := PrincipalTail320.central_coefficient_error M m hmM δ hδ hhalf
  have heq : (∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) *
        (∫ α in (-δ)..δ, Kernel.T 0 (M + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α)) -
      (m : ℂ) * (∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) =
      (∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) *
        ((∫ α in (-δ)..δ, Kernel.T 0 (M + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α)) - (m : ℂ)) := by ring
  rw [heq, norm_mul]
  exact mul_le_mul hs hk (norm_nonneg _) (by positivity)

/-- At primary radius P over N the finite principal model has error C N log N over P.
Page 481 equation 2, with the prime sum comparison excluded. -/
private theorem logwin_finite_model_error_scaled (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N P : ℝ, Real.exp 1 ≤ N → 0 < P → P / N ≤ 1 / 2 →
      ∀ m M : ℕ, 0 < m → m ≤ M → (m : ℝ) ≤ c * N → ∀ s : Finset ℕ,
      ‖(∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) *
          (∫ α in (-(P / N))..(P / N), Kernel.T 0 (M + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α)) -
        (m : ℂ) * (∑ q ∈ s, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)))‖ ≤
        C * N * Real.log N / P := by
  obtain ⟨C, hC, hbound⟩ := logwin_finite_model_error
  refine ⟨C * (2 + |Real.log c|), by positivity, ?_⟩
  intro N P hN hP hhalf m M hm hmM hmN s
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) hN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm := Real.log_le_log hmR hmN
  rw [Real.log_mul hc.ne' hN0.ne'] at hlogm
  have hlog : 1 + Real.log m ≤ (2 + |Real.log c|) * Real.log N := by
    have hprod := mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr hL1)
    have hlogc := le_abs_self (Real.log c)
    nlinarith
  have hratio : 2 ≤ N / P := by
    apply (le_div_iff₀ hP).mpr
    have h := (div_le_iff₀ hN0).mp hhalf
    linarith
  have hkernel : 1 + 1 / (2 * (P / N)) ≤ N / P := by
    have heq : 1 / (2 * (P / N)) = N / (2 * P) := by field_simp
    rw [heq]
    have hdiv : N / P = 2 * (N / (2 * P)) := by ring
    linarith
  have hb := hbound m M hm hmM s (P / N) (div_pos hP hN0) hhalf
  calc
    _ ≤ C * (1 + Real.log m) * (1 + 1 / (2 * (P / N))) := hb
    _ ≤ C * ((2 + |Real.log c|) * Real.log N) * (N / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le) hkernel (by positivity) (by positivity)
    _ = _ := by ring


/-- Page 480 before equation 1. Polynomial values on the window are eventually positive. -/
private theorem logwin_window_pos (F : ℤ[X]) (hF : Admissible F) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → ∀ n ∈ win F N H,
      0 < (Fv F n).toNat := by
  obtain ⟨X₀, hX₀, hX⟩ := logwin_poly_lower F hF
  have hk : (0 : ℝ) < F.natDegree := by exact_mod_cast (show 0 < F.natDegree by have := hF.1; omega)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (one_div_pos.mpr hk)).eventually
      (Filter.eventually_ge_atTop (max X₀ 1)))
  refine ⟨max 3 N₁, le_max_left _ _, ?_⟩
  intro N H hN n hn
  have hlo : max X₀ 1 ≤ (n : ℝ) :=
    (hN₁ N ((le_max_right _ _).trans hN)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
  have hp := hX n ((le_max_left _ _).trans hlo)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hlo
  have hv : (0 : ℝ) < Fv F n := by
    have : (0 : ℝ) < (n : ℝ) ^ F.natDegree := pow_pos (by linarith) _
    linarith
  have hvI : 0 < Fv F n := by exact_mod_cast hv
  omega

/-- Page 481 equation 2, the prime sum comparison on the primary arcs.
On the arc at a over q with q at most L^B, Vaughan 1981 Chapter 3, Lemma 3.1 with the
Siegel Walfisz theorem, replaces the prime sum by mu q over phi q times the kernel T.
Summing the squared model over the reduced residues a gives the Ramanujan coefficient
(((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)) times the central kernel integral over radius L^B over N.
Cited input: Vaughan 1981 Chapter 3; Perelli 1996 page 481 equation 2.
PROVED from logwin_arc_model, whose pieces logwin_leaf_arc_pointwise, via the lab's
PNTPort Siegel Walfisz major arc lemma, and logwin_leaf_arc_integral_split are proved. -/
private theorem logwin_prime_model_arc (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      ∀ n ∈ win F N H,
      ‖(∫ α in Set.Icc 0 1 ∩ majorArcs N B,
          coefficientIntegrand ⌊c * N⌋₊ (Fv F n).toNat α) -
        (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) ((Fv F n).toNat))) *
          (∫ α in (-(Real.log N ^ B / N))..(Real.log N ^ B / N),
            Kernel.T 0 (⌊c * N⌋₊ + 1) α ^ 2 * Kernel.e (-((Fv F n).toNat : ℝ) * α))‖ ≤
        C * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) := by
  obtain ⟨C, N₀, hC, hN₀, h⟩ := logwin_arc_model c hc A B hA hB
  refine ⟨C, N₀, hC, hN₀, ?_⟩
  intro N H hN _ _ _ n _
  have hN0 : 0 < N := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  refine (h N hN _).trans ?_
  have hy : 0 ≤ Real.log N ^ (1 - B) := Real.rpow_nonneg hL _
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy) (by positivity)

/-- Page 481 equation 2 before completing the singular series.
PROVED from logwin_prime_model_arc; the principal model error is PROVED in PrincipalModel320.
Vaughan Chapter 3 supplies the prime approximation.
The primary rectangular arcs are exactly the arcs defined on page 480. -/
private theorem logwin_finite_major_arc (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      ∀ n ∈ win F N H,
      ‖(∫ α in Set.Icc 0 1 ∩ majorArcs N B,
          coefficientIntegrand ⌊c * N⌋₊ (Fv F n).toNat α) -
        (Fv F n : ℂ) * (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) ((Fv F n).toNat)))‖ ≤
        C * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) := by
  obtain ⟨CP, NP, hCP, hNP, hprime⟩ := logwin_prime_model_arc F hF c hc A D B hA hD hB hscale
  obtain ⟨CM, hCM, hmodel⟩ := logwin_finite_model_error_scaled c hc
  obtain ⟨NA, hNA, harc⟩ := logwin_arc_parameters F hF D B hD hB hscale
  obtain ⟨NW, hNW, hpos⟩ := logwin_window_pos F hF
  refine ⟨CP + CM, max (max NP NA) (max NW (Real.exp 1)), by positivity,
    hNP.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N H hN hH hHu hcut n hn
  have hNP' : NP ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNA' : NA ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNW' : NW ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : Real.exp 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hL1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) hNe
  have hL : 0 < Real.log N := by linarith
  set m := (Fv F n).toNat with hm_def
  have hmpos : 0 < m := hpos N H hNW' n hn
  have hmcast : (m : ℝ) = (Fv F n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hcut n hn).1
  have hmC : (Fv F n : ℂ) = (m : ℂ) := by
    have : ((Fv F n : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by rw [hmcast]
    simpa using this
  have hmN : (m : ℝ) ≤ c * N :=
    (by exact_mod_cast (hcut n hn).2 : (m : ℝ) ≤ (⌊c * N⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hmM : m ≤ ⌊c * N⌋₊ := (hcut n hn).2
  have hP : 0 < Real.log N ^ B := Real.rpow_pos_of_pos hL B
  have hhalf := (harc N H hNA' hH).1
  have h1 := hprime N H hNP' hH hHu hcut n hn
  have h2 := hmodel N (Real.log N ^ B) hNe hP hhalf m ⌊c * N⌋₊ hmpos hmM hmN
    (Icc 1 ⌊Real.log N ^ B⌋₊)
  have hscale : Real.log N / Real.log N ^ B = Real.log N ^ (1 - B) := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  rw [mul_div_assoc, hscale] at h2
  rw [hmC]
  set I : ℂ := ∫ α in Set.Icc 0 1 ∩ majorArcs N B, coefficientIntegrand ⌊c * N⌋₊ m α
  set S : ℂ := ∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))
  set J : ℂ := ∫ α in (-(Real.log N ^ B / N))..(Real.log N ^ B / N),
    Kernel.T 0 (⌊c * N⌋₊ + 1) α ^ 2 * Kernel.e (-(m : ℝ) * α)
  have htri : ‖I - (m : ℂ) * S‖ ≤ ‖I - S * J‖ + ‖S * J - (m : ℂ) * S‖ := by
    have : I - (m : ℂ) * S = (I - S * J) + (S * J - (m : ℂ) * S) := by ring
    rw [this]
    exact norm_add_le _ _
  have hA2 : 0 ≤ Real.log N ^ (-A / 2) := by positivity
  have hB1 : 0 ≤ Real.log N ^ (1 - B) := by positivity
  calc ‖I - (m : ℂ) * S‖ ≤ ‖I - S * J‖ + ‖S * J - (m : ℂ) * S‖ := htri
    _ ≤ CP * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) +
        CM * N * Real.log N ^ (1 - B) := add_le_add h1 h2
    _ ≤ (CP + CM) * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) := by
      nlinarith [mul_nonneg (mul_nonneg hCM.le hN0.le) hA2]
/-- Page 481 equation 3 and the singular series expansion used in equation 2.
Only the arithmetic completion of the finite Ramanujan series is estimated here. -/
private theorem logwin_singular_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ P : ℝ, 1 ≤ P →
      ‖(Sing m : ℂ) - (∑ q ∈ Icc 1 ⌊P⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)))‖ ≤
        C * ((m : ℝ) * m.divisors.card / m.totient) / P := by
  obtain ⟨C, hC, htail⟩ := logwin_partial_tail
  refine ⟨C, hC, ?_⟩
  intro m hm P hP
  exact htail m hm P hP


/-- LEAF. Page 481 equations 2 and 3, squared.
Vaughan 1981 Chapter 3 supplies the major arc approximation.
This states the required variant for the sealed rectangular major arcs. -/
private theorem logwin_leaf_major_pointwise (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      ∀ n ∈ win F N H,
      ‖(∫ α in Set.Icc 0 1 ∩ majorArcs N B,
          coefficientIntegrand ⌊c * N⌋₊ (Fv F n).toNat α) -
        ((Fv F n : ℝ) * Sing (Fv F n).toNat : ℂ)‖ ^ 2 ≤
        C * N ^ 2 * (Real.log N ^ (-2 * B) * majorWeight (Fv F n).toNat N ^ 2 +
          Real.log N ^ (-A)) := by

  obtain ⟨CF, NF, hCF, hNF, hfinite⟩ := logwin_finite_major_arc F hF c hc A D B hA hD hB hscale
  obtain ⟨CT, hCT, htail⟩ := logwin_singular_tail
  obtain ⟨NP, hNP, hpos⟩ := logwin_window_pos F hF
  let K := CF + c * CT
  refine ⟨4 * K ^ 2, max (max NF NP) (Real.exp 1), by dsimp [K]; positivity,
    hNF.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N H hN hH hHu hcut n hn
  have hNF' := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNP' := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 3 ≤ N := hNF.trans hNF'
  have hN0 : 0 < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hN)
  have hL : 0 < Real.log N := by linarith
  let m := (Fv F n).toNat
  let w : ℝ := (m : ℝ) * m.divisors.card / m.totient
  have hmpos : 0 < m := hpos N H hNP' n hn
  have hmcast : (m : ℝ) = (Fv F n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hcut n hn).1
  have hmN : (m : ℝ) ≤ c * N :=
    (by exact_mod_cast (hcut n hn).2 : (m : ℝ) ≤ (⌊c * N⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have ht := htail m hmpos (Real.log N ^ B) (Real.one_le_rpow hL1 hB.le)
  have hpart := hfinite N H hNF' hH hHu hcut n hn
  let I : ℂ := ∫ α in Set.Icc 0 1 ∩ majorArcs N B,
    coefficientIntegrand ⌊c * N⌋₊ m α
  have htriangle : ‖I - (Fv F n : ℂ) * (Sing m : ℂ)‖ ≤
      CF * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) +
        c * N * (CT * w / Real.log N ^ B) := by
    calc
      _ ≤ ‖I - (Fv F n : ℂ) * (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)))‖ +
          ‖(Fv F n : ℂ) * ((∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) - (Sing m : ℂ))‖ := by
            have heq : I - (Fv F n : ℂ) * (Sing m : ℂ) =
                (I - (Fv F n : ℂ) * (∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m)))) +
                (Fv F n : ℂ) * ((∑ q ∈ Icc 1 ⌊Real.log N ^ B⌋₊, (((ArithmeticFunction.moebius (q : ℕ) : ℂ) ^ 2 / ((q : ℕ).totient : ℂ) ^ 2) * Ramanujan103.ramanujanSum (q : ℕ) (m))) - (Sing m : ℂ)) := by ring
            rw [heq]
            exact norm_add_le _ _
      _ ≤ CF * N * (Real.log N ^ (1 - B) + Real.log N ^ (-A / 2)) +
          c * N * (CT * w / Real.log N ^ B) := by
            apply add_le_add hpart
            rw [norm_mul, norm_sub_rev]
            have hnorm : ‖(Fv F n : ℂ)‖ = (m : ℝ) := by
              rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
                ← hmcast, abs_of_nonneg (Nat.cast_nonneg _)]
            rw [hnorm]
            exact mul_le_mul hmN ht (norm_nonneg _) (by positivity)
  have hpow1 : Real.log N ^ (1 - B) = Real.log N ^ (-B) * Real.log N := by
    rw [show 1 - B = -B + 1 by ring, Real.rpow_add hL, Real.rpow_one]
  have hpow2 : CT * w / Real.log N ^ B = CT * (Real.log N ^ (-B) * w) := by
    rw [Real.rpow_neg hL.le]
    ring
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound : ‖I - (Fv F n : ℂ) * (Sing m : ℂ)‖ ≤
      K * N * (Real.log N ^ (-B) * majorWeight m N + Real.log N ^ (-A / 2)) := by
    refine htriangle.trans ?_
    rw [hpow1, hpow2]
    change CF * N * (Real.log N ^ (-B) * Real.log N + Real.log N ^ (-A / 2)) +
      c * N * (CT * (Real.log N ^ (-B) * w)) ≤
      K * N * (Real.log N ^ (-B) * (w + Real.log N) + Real.log N ^ (-A / 2))
    have hcoeff1 : CF ≤ K := by dsimp [K]; linarith [mul_pos hc hCT]
    have hcoeff2 : c * CT ≤ K := by dsimp [K]; linarith
    have hx : 0 ≤ Real.log N ^ (-B) * Real.log N + Real.log N ^ (-A / 2) := by positivity
    have hy : 0 ≤ Real.log N ^ (-B) * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcoeff1 (mul_nonneg hN0.le hx),
      mul_le_mul_of_nonneg_right hcoeff2 (mul_nonneg hN0.le hy)]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hadd := add_sq_le (a := Real.log N ^ (-B) * majorWeight m N)
    (b := Real.log N ^ (-A / 2))
  have he1 : (Real.log N ^ (-B) * majorWeight m N) ^ 2 =
      Real.log N ^ (-2 * B) * majorWeight m N ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 2
    ring
  have he2 : (Real.log N ^ (-A / 2)) ^ 2 = Real.log N ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [he1, he2] at hadd
  have hnon : 0 ≤ Real.log N ^ (-2 * B) * majorWeight m N ^ 2 + Real.log N ^ (-A) := by positivity
  change ‖I - (Fv F n : ℂ) * (Sing m : ℂ)‖ ^ 2 ≤ _
  calc
    _ ≤ (K * N * (Real.log N ^ (-B) * majorWeight m N + Real.log N ^ (-A / 2))) ^ 2 := hsquare
    _ = K ^ 2 * N ^ 2 * (Real.log N ^ (-B) * majorWeight m N + Real.log N ^ (-A / 2)) ^ 2 := by ring
    _ ≤ K ^ 2 * N ^ 2 * (2 * (Real.log N ^ (-2 * B) * majorWeight m N ^ 2 + Real.log N ^ (-A))) :=
      mul_le_mul_of_nonneg_left hadd (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ K ^ 2 * N ^ 2 by positivity) hnon]


/-- Logarithmic-window form of the explicit Nair mean, transplanted from
`Nair103.nair_mean_explicit`. -/
private theorem logwin_nair_mean (F : ℤ[X]) (hk : 1 ≤ F.natDegree) (ha : 0 < F.leadingCoeff) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ D : ℝ, 0 < D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ Finset.Icc ⌈N ^ (1 / (F.natDegree : ℝ))⌉₊ ⌊N ^ (1 / (F.natDegree : ℝ)) + H⌋₊,
        (((F.eval (n : ℤ)).toNat : ℝ) * (F.eval (n : ℤ)).toNat.divisors.card /
          (F.eval (n : ℤ)).toNat.totient + Real.log N) ^ 2 ≤ C * H * Real.log N ^ d := by
  obtain ⟨c, G, _hc, hprim, hdeg, _hGl, hev⟩ := LeanLab.Perelli1996.Nair103.primPart_facts F hk ha
  have hkG : 1 ≤ G.natDegree := by rw [hdeg]; exact hk
  obtain ⟨M, C₀, hC₀, hsum⟩ := LeanLab.Perelli1996.Nair103.tau_pow_sum G hkG hprim 4 (by norm_num)
  obtain ⟨cc, _hcc1, hcut⟩ := LeanLab.Perelli1996.Nair103.window_cutoff G hkG
  rw [hdeg] at hsum hcut
  obtain ⟨N₀, hN₀, hfl⟩ := LeanLab.Perelli1996.Nair103.floor_pow_ge F.natDegree hk cc
  have hkR : (1 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (F.natDegree : ℝ) := by linarith
  refine ⟨(M : ℝ) + 2, by positivity, ?_⟩
  intro D hD
  have hA0 : (0 : ℝ) ≤ (c.divisors.card : ℝ) ^ 4 := by positivity
  refine ⟨4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M + 4, N₀, ?_, hN₀, ?_⟩
  · have : (0 : ℝ) ≤ 4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M := by positivity
    linarith
  intro N H hN hHl hHu
  have hN3 : (3 : ℝ) ≤ N := hN₀.trans hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_three
    linarith
  have h3k : (0 : ℝ) ≤ 1 / (3 * (F.natDegree : ℝ)) := by positivity
  have hy1 : (1 : ℝ) ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) := Real.one_le_rpow hN1 h3k
  have hlogpow : 1 ≤ Real.log N ^ D := Real.one_le_rpow hL1 hD.le
  have hyH : N ^ (1 / (3 * (F.natDegree : ℝ))) ≤ H := by
    calc
      N ^ (1 / (3 * (F.natDegree : ℝ))) =
          N ^ (1 / (3 * (F.natDegree : ℝ))) * 1 := (mul_one _).symm
      _ ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
        mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg hN0.le _)
      _ ≤ H := hHl
  have hH1 : (1 : ℝ) ≤ H := hy1.trans hyH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hx0 : (0 : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) := Real.rpow_nonneg hN0.le _
  have hxN : N ^ (1 / (F.natDegree : ℝ)) ≤ N := by
    have h1 : 1 / (F.natDegree : ℝ) ≤ 1 := by
      rw [div_le_one hkpos]
      exact hkR
    have h2 := Real.rpow_le_rpow_of_exponent_le hN1 h1
    rwa [Real.rpow_one] at h2
  have hD1 : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by exact_mod_cast hH1)
  have hD1R : (1 : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hD1
  have hDH : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
  have hDN : (⌊H⌋₊ : ℝ) ≤ N := hDH.trans (hHu.trans hxN)
  have hlogD0 : 0 ≤ Real.log (⌊H⌋₊ : ℝ) := Real.log_nonneg hD1R
  have hlogD : Real.log (⌊H⌋₊ : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hDN
  have hceil : ((⌈N ^ (1 / (F.natDegree : ℝ))⌉₊ : ℕ) : ℝ) < N ^ (1 / (F.natDegree : ℝ)) + 1 :=
    Nat.ceil_lt_add_one hx0
  -- name the endpoints
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ, lo = ⌈N ^ (1 / (F.natDegree : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊H⌋₊ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  have hsub := LeanLab.Perelli1996.Nair103.win_subset (N ^ (1 / (F.natDegree : ℝ))) H hx0 hH0
  have hflN := hfl N H hN hyH
  rw [← hlo] at hsub hceil ⊢
  rw [← hD] at hsub hD1 hD1R hDH hlogD0 hlogD hflN
  rw [← hLdef] at hL1 hlogD ⊢
  have hL0 : (0 : ℝ) ≤ L := by linarith
  -- cutoff
  have hb : ∀ n ∈ Finset.Icc lo (lo + D),
      G.eval (n : ℤ) ≤ (D : ℤ) ^ (4 * (F.natDegree * (F.natDegree + 1))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnR : (n : ℝ) ≤ (lo : ℝ) + (D : ℝ) := by exact_mod_cast hn.2
    have hn' : (n : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) + H + 1 := by linarith
    have h1 := hcut N H hN1 hH0 hHu n hn'
    have h2 : ((G.eval (n : ℤ) : ℤ) : ℝ) ≤
        ((((D : ℤ) ^ (4 * (F.natDegree * (F.natDegree + 1))) : ℤ)) : ℝ) := by
      push_cast
      exact h1.trans hflN
    exact Int.cast_le.mp h2
  have hS := hsum lo (lo + D) D hD1 hb
  rw [Nat.add_sub_cancel_left] at hS
  obtain ⟨SG, hSG⟩ : ∃ SG : ℝ, SG = ∑ n ∈ Finset.Icc lo (lo + D),
      (((G.eval (n : ℤ)).toNat.divisors.card : ℝ)) ^ 4 := ⟨_, rfl⟩
  rw [← hSG] at hS
  have hpowM : (1 + Real.log (D : ℝ)) ^ M ≤ 2 ^ M * L ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) M
  have hSG2 : SG ≤ C₀ * (2 * H) * (2 ^ M * L ^ M) := by
    refine hS.trans ?_
    apply mul_le_mul _ hpowM (pow_nonneg (by linarith) M) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
  -- pointwise bound and summation
  have hterm : ∀ n ∈ Finset.Icc lo (lo + D),
      (((F.eval (n : ℤ)).toNat : ℝ) * (F.eval (n : ℤ)).toNat.divisors.card /
          (F.eval (n : ℤ)).toNat.totient + L) ^ 2 ≤
        2 * ((c.divisors.card : ℝ) ^ 4 * (((G.eval (n : ℤ)).toNat.divisors.card : ℝ)) ^ 4) +
          2 * L ^ 2 := by
    intro n _
    rw [hev (n : ℤ), LeanLab.Perelli1996.Nair103.toNat_natCast_mul_eq]
    exact LeanLab.Perelli1996.Nair103.term_le c _ L
  have hcard : ((Finset.Icc lo (lo + D)).card : ℝ) ≤ 2 * H := by
    rw [Nat.card_Icc]
    have h : lo + D + 1 - lo = D + 1 := by omega
    rw [h]
    push_cast
    linarith
  have hmain : ∑ n ∈ Finset.Icc lo ⌊N ^ (1 / (F.natDegree : ℝ)) + H⌋₊,
      (((F.eval (n : ℤ)).toNat : ℝ) * (F.eval (n : ℤ)).toNat.divisors.card /
          (F.eval (n : ℤ)).toNat.totient + L) ^ 2 ≤
      2 * (c.divisors.card : ℝ) ^ 4 * SG + (2 * H) * (2 * L ^ 2) := by
    calc _ ≤ ∑ n ∈ Finset.Icc lo (lo + D),
          (((F.eval (n : ℤ)).toNat : ℝ) * (F.eval (n : ℤ)).toNat.divisors.card /
            (F.eval (n : ℤ)).toNat.totient + L) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)
      _ ≤ ∑ n ∈ Finset.Icc lo (lo + D),
          (2 * ((c.divisors.card : ℝ) ^ 4 *
            (((G.eval (n : ℤ)).toNat.divisors.card : ℝ)) ^ 4) + 2 * L ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * (c.divisors.card : ℝ) ^ 4 * SG +
            ((Finset.Icc lo (lo + D)).card : ℝ) * (2 * L ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hSG,
            Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 2 * (c.divisors.card : ℝ) ^ 4 * SG + (2 * H) * (2 * L ^ 2) := by
          have : (0 : ℝ) ≤ 2 * L ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right hcard this
          linarith
  have hrpow : L ^ ((M : ℝ) + 2) = L ^ (M + 2) := by
    have : ((M : ℝ) + 2) = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [hrpow]
  have hP1 : L ^ M ≤ L ^ (M + 2) := pow_le_pow_right₀ hL1 (by omega)
  have hP2 : L ^ 2 ≤ L ^ (M + 2) := pow_le_pow_right₀ hL1 (by omega)
  have hc1 : (0 : ℝ) ≤ 4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M * H := by positivity
  have hc2 : (0 : ℝ) ≤ 4 * H := by linarith
  have hq1 := mul_le_mul_of_nonneg_left hP1 hc1
  have hq2 := mul_le_mul_of_nonneg_left hP2 hc2
  have hq0 : 2 * (c.divisors.card : ℝ) ^ 4 * SG ≤
      2 * (c.divisors.card : ℝ) ^ 4 * (C₀ * (2 * H) * (2 ^ M * L ^ M)) :=
    mul_le_mul_of_nonneg_left hSG2 (by positivity)
  calc _ ≤ 2 * (c.divisors.card : ℝ) ^ 4 * SG + (2 * H) * (2 * L ^ 2) := hmain
    _ ≤ 2 * (c.divisors.card : ℝ) ^ 4 * (C₀ * (2 * H) * (2 ^ M * L ^ M)) +
          (2 * H) * (2 * L ^ 2) := by linarith
    _ = 4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M * H * L ^ M + 4 * H * L ^ 2 := by ring
    _ ≤ 4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M * H * L ^ (M + 2) +
          4 * H * L ^ (M + 2) := by linarith
    _ = (4 * (c.divisors.card : ℝ) ^ 4 * C₀ * 2 ^ M + 4) * H * L ^ (M + 2) := by ring

/-- The logarithmic Nair mean expressed with `win` and `majorWeight`. -/
private theorem logwin_nair_mean_win (F : ℤ[X]) (hF : Admissible F) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ D : ℝ, 0 < D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, majorWeight (Fv F n).toNat N ^ 2 ≤
        C * H * Real.log N ^ d := by
  exact logwin_nair_mean F hF.1 hF.2

/-- LEAF: Major-arc estimate on the logarithmic window. Once the window's
logarithmic exponent dominates the arc exponent, the major-arc square error
has the two logarithmic error terms used in the final balancing step. -/
theorem leaf_logarithmic_major_estimate (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ A D B : ℝ, 0 < A → 0 < D → 0 < B → B ≤ D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
        N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
        H ≤ N ^ (1 / (F.natDegree : ℝ)) →
        (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
        LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B ≤
          C * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := by
  obtain ⟨d, hd, hmean⟩ := logwin_nair_mean_win F hF
  refine ⟨d, hd, ?_⟩
  intro A D B hA hD hB hscale
  obtain ⟨CP, NP, hCP, hNP, hpoint⟩ := logwin_leaf_major_pointwise F hF c hc A D B hA hD hB hscale
  obtain ⟨CM, NM, hCM, hNM, hmean⟩ := hmean D hD
  refine ⟨CP * (CM + 2), max NP NM, by positivity, hNP.trans (le_max_left _ _), ?_⟩
  intro N H hN hH hHu hcut
  have hNP' := (le_max_left NP NM).trans hN
  have hNM' := (le_max_right NP NM).trans hN
  have hN3 := hNP.trans hNP'
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hNa : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hlogpow : 1 ≤ Real.log N ^ D := Real.one_le_rpow hL1 hD.le
  have hHprod : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D := by
    have hprod := mul_le_mul hNa hlogpow zero_le_one (zero_le_one.trans hNa)
    simpa using hprod
  have hH1 : 1 ≤ H := hHprod.trans hH
  have hcard : ((win F N H).card : ℝ) ≤ 2 * H :=
    (card_win_le F hN0.le (by linarith)).trans (by linarith)
  have hsum := Finset.sum_le_sum (hpoint N H hNP' hH hHu hcut)
  have hm := hmean N H hNM' hH hHu
  unfold majorError
  calc
    _ ≤ ∑ n ∈ win F N H, CP * N ^ 2 *
        (Real.log N ^ (-2 * B) * majorWeight (Fv F n).toNat N ^ 2 + Real.log N ^ (-A)) := hsum
    _ = CP * N ^ 2 * (Real.log N ^ (-2 * B) *
        (∑ n ∈ win F N H, majorWeight (Fv F n).toNat N ^ 2) +
        ((win F N H).card : ℝ) * Real.log N ^ (-A)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ CP * N ^ 2 * (Real.log N ^ (-2 * B) * (CM * H * Real.log N ^ d) +
        (2 * H) * Real.log N ^ (-A)) := by gcongr
    _ = CP * CM * H * N ^ 2 * Real.log N ^ (-2 * B + d) +
        2 * CP * H * N ^ 2 * Real.log N ^ (-A) := by
      rw [show Real.log N ^ (-2 * B) * (CM * H * Real.log N ^ d) =
        CM * H * (Real.log N ^ (-2 * B) * Real.log N ^ d) by ring,
        ← Real.rpow_add hL]
      ring
    _ ≤ _ := by
      have h1 : CP * CM ≤ CP * (CM + 2) := by nlinarith
      have h2 : 2 * CP ≤ CP * (CM + 2) := by nlinarith
      rw [mul_add]
      gcongr

/-- LEAF: Minor-arc estimate on the same logarithmic window. When the two
Weyl exponents save the requested logarithmic power and the window exponent
is at least the arc exponent, the minor-arc square error has that saving. -/
theorem leaf_logarithmic_minor_estimate (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B)
    (hexp :
      -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
        (8 * Section2.weylExponent F) ≤ -A)
    (hmass : -B / 2 + 1 ≤ -A) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B ≤
        C * H * N ^ 2 * Real.log N ^ (-A) := by
  sorry

/-- Assembly of the logarithmic-window bound from the two arc estimates. -/
theorem theorem1_logarithmic_window_split (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, Delta F n ^ 2 ≤ K * H * N ^ 2 * Real.log N ^ (-A) := by
  classical
  obtain ⟨c, Nc, hc, hNc, hcut⟩ :=
    LeanLab.Perelli1996.Decomp88.leaf_cutoff F hF
  obtain ⟨d, hd, hmajor⟩ := leaf_logarithmic_major_estimate F hF c hc
  let k : ℝ := F.natDegree
  let W : ℝ := Section2.weylExponent F
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast hF.1
  have hW : 1 ≤ W := by
    dsimp [W, Section2.weylExponent]
    exact one_le_pow₀ (by norm_num)
  let B := 8 * W * (A + 2) + 4 * k ^ 2 + d + A + 1
  obtain ⟨hB, heM, heR, _, _, _⟩ := Section2.parameter_choice hA.le hd hk hW
  change 0 < B at hB
  change -2 * B + d ≤ -A at heM
  change -(B - 4 * k ^ 2 - 16 * W) / (8 * W) ≤ -A at heR
  have hmass : -B / 2 + 1 ≤ -A := by
    dsimp [B]
    have hWA : 0 ≤ W * A := mul_nonneg (by linarith) hA.le
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    nlinarith
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hscale : B ≤ D := le_max_right _ _
  obtain ⟨CM, NM, hCM, hNM, hM⟩ := hmajor A D B hA hD hB hscale
  obtain ⟨CR, NR, hCR, hNR, hR⟩ :=
    leaf_logarithmic_minor_estimate F hF c hc A D B hA hD hB heR hmass hscale
  refine ⟨D, 4 * CM + 2 * CR,
    max 3 (max (Real.exp 1) (max Nc (max NM NR))),
    hD, by positivity, le_max_left _ _, ?_⟩
  intro N H hN hlo hhi
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN
  have hN0 : 0 < N := by linarith
  have hexpN : Real.exp 1 ≤ N :=
    (le_max_left (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)
  have hNcN : Nc ≤ N := (le_max_left Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN))
  have hNMN : NM ≤ N := (le_max_left NM NR).trans ((le_max_right Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)))
  have hNRN : NR ≤ N := (le_max_right NM NR).trans ((le_max_right Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)))
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) hexpN
    simpa using h
  have hH0 : 0 < H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog0 _)
    exact hp.trans_le hlo
  have hcutN := hcut N H hNcN hH0.le hhi
  have hmajorN := hM N H hNMN hlo hhi hcutN
  have hminorN := hR N H hNRN hlo hhi hcutN
  have hpowM := Real.rpow_le_rpow_of_exponent_le hlog heM
  have hmain : LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B ≤
      2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by
    calc
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) :=
        hmajorN
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-A) + Real.log N ^ (-A)) := by
        gcongr
      _ = 2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by ring
  have hsplit := LeanLab.Perelli1996.Decomp88.leaf_split F ⌊c * N⌋₊ N H B
    (fun n hn => (hcutN n hn).2)
  calc
    _ ≤ 2 * LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B +
        2 * LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B := hsplit
    _ ≤ 2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) +
        2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) := by gcongr
    _ = (4 * CM + 2 * CR) * H * N ^ 2 * Real.log N ^ (-A) := by ring

end LeanLab.Perelli1996.LogarithmicWindows

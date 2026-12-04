/-
P0029 Bhowmik and Grimmelt 2026, arXiv 2607.27282, Section 7.4, pages 28 and 29.
Split of `leaf_pole_pole_S10` from S10_prop75merged.lean into two LEAFs:

* `leaf_pole_integral_S10`, display 7.20 page 29 at `ρ₁ = ρ₂ = 1` with `B_φ(1, 1) = 1` by
  display 7.1: `I_q^φ(N; 1, 1) = N + O_A(N ^ (-A))`, summed against `A_q(N; χ₀, χ₀)`, `q ≤ R`.
* `leaf_singular_tail_S10`, the tail `q > R` of the singular series, display 7.17 page 28:
  `N Σ_{q ≤ R} A_q(N; χ₀, χ₀) - N 𝔖(N)` in mean square.

`pole_pole_from_leaves_S10` is the exact statement of `leaf_pole_pole_S10`, without sorry from
the two leaves. No new definitions.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.S10_prop75merged
import LeanLab.BhowmikGrimmelt2026.Decomp107

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable


/-! ## Private helpers: Ramanujan sums as divisor sums, and totient bounds -/

private lemma ee_add' (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ee_nat_mul (k : ℕ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  induction k with
  | zero => simp [ee]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add', ih, pow_succ]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  exact mul_ne_zero h1 Complex.I_ne_zero

private lemma ee_one : ee (1 : ℝ) = 1 := by unfold ee; norm_num

private lemma ee_int_mul (k : ℤ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  unfold ee
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ))
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_int_mul]

private lemma ee_int_cast (k : ℤ) : ee ((k : ℝ)) = 1 := by
  have h := ee_int_mul k 1
  rw [mul_one] at h
  rw [h, ee_one, one_zpow]

private lemma ee_eq_one_iff {x : ℝ} : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    have h' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 := h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨n, ?_⟩
    have hx : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero hx)
  · rintro ⟨k, rfl⟩
    exact ee_int_cast k

/-- The orthogonality relation `Σ_{b<m} e(bN/m) = m` if `m ∣ N`, else `0`. -/
private lemma sum_ee_orth {m : ℕ} (hm : 0 < m) (N : ℤ) :
    ∑ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) =
      if (m : ℤ) ∣ N then (m : ℝ) else 0 := by
  have hmR : ((m : ℝ)) ≠ 0 := by positivity
  set c : ℂ := ee ((N : ℝ) / m) with hc
  have hterm : ∀ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) = c ^ b := by
    intro b _
    have harg : ((b : ℝ) * (N : ℝ)) / m = (b : ℝ) * ((N : ℝ) / m) := by field_simp
    rw [harg, ee_nat_mul]
  rw [Finset.sum_congr rfl hterm]
  have hcm : c ^ m = 1 := by
    have h1 : c ^ m = ee ((m : ℝ) * ((N : ℝ) / m)) := by
      rw [hc]; exact (ee_nat_mul m ((N : ℝ) / m)).symm
    rw [h1, mul_div_cancel₀ (N : ℝ) hmR, ee_int_cast]
  have hiff : c = 1 ↔ (m : ℤ) ∣ N := by
    rw [hc, ee_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (N : ℝ) = (k : ℝ) * (m : ℝ) := by
        rw [div_eq_iff hmR] at hk
        linarith [hk]
      have h3 : N = k * (m : ℤ) := by exact_mod_cast h2
      exact ⟨k, by rw [h3]; ring⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp
  by_cases h1 : c = 1
  · rw [ite_eq_left (hiff.mp h1)]
    simp [h1]
  · rw [ite_eq_right (fun h => h1 (hiff.mpr h))]
    rw [geom_sum_eq h1 m, hcm]
    simp

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := moebius) (x := n)
  rw [moebius_mul_coe_zeta] at h
  rw [← h]
  exact ArithmeticFunction.one_apply

private lemma divisors_filter_dvd_eq_gcd {q a : ℕ} (hq : q ≠ 0) :
    q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
  have hg : a.gcd q ∣ q := Nat.gcd_dvd_right a q
  have hg0 : a.gcd q ≠ 0 := by
    rcases Nat.eq_zero_or_pos (a.gcd q) with h | h
    · rw [h] at hg; exact absurd (Nat.eq_zero_of_zero_dvd hg) hq
    · exact h.ne'
  rw [← Nat.divisors_filter_dvd_of_dvd hq hg]
  refine Finset.filter_congr (fun d hd => ?_)
  simp only [Nat.mem_divisors] at hd
  exact ⟨fun h => Nat.dvd_gcd h hd.1, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left a q)⟩

private lemma indicator_coprime {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.gcd q = 1 then (1:ℂ) else 0)
      = ∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0) := by
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_gcd hq]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (sum_moebius_divisors (a.gcd q))
  push_cast at h
  exact h.symm

private lemma sum_range_filter_dvd {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), g a
      = ∑ b ∈ Finset.range (q / d), g (d * b) := by
  have hdq' : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hset : (Finset.range q).filter (fun a => d ∣ a)
      = (Finset.range (q / d)).image (fun b => d * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨haq, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [← hdq'] at haq
      exact Nat.lt_of_mul_lt_mul_left haq
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      rw [← hdq']
      exact Nat.mul_lt_mul_of_pos_left hb hd
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hd hxy

/-- The Ramanujan sum as a divisor sum: `c_q(N) = Σ_{d ∣ q, (q/d) ∣ N} μ(d)·(q/d)`. -/
private lemma ramanujan_eq_complex (q : ℕ) (N : ℤ) :
    ramanujan q N = ∑ d ∈ q.divisors,
      (moebius d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else 0) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [ramanujan]
  have hq0 : q ≠ 0 := hq.ne'
  have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => a.gcd q = 1) :=
    Finset.filter_congr (fun a _ => Nat.coprime_iff_gcd_eq_one)
  rw [ramanujan, hfilter, Finset.sum_filter]
  have hstep1 : ∑ a ∈ Finset.range q, (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0)
      = ∑ a ∈ Finset.range q,
          (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
            * ee (((a : ℝ) * (N : ℝ)) / q) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (if a.gcd q = 1 then (1:ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
        = (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
      by_cases h : a.gcd q = 1 <;> simp [h]
    rw [← h1, indicator_coprime hq0 a]
  rw [hstep1]
  have hstep2 : ∀ a ∈ Finset.range q,
      (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
        * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ d ∈ q.divisors,
          (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q) := by
    intro a _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd0
  have hfac : ∑ a ∈ Finset.range q,
        (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ a ∈ Finset.range q,
          (if d ∣ a then (moebius d : ℂ) * ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : d ∣ a <;> simp [h]
  rw [hfac, ← Finset.sum_filter, sum_range_filter_dvd hd0 hdvd, ← Finset.mul_sum]
  congr 1
  have hqd : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  have hqd0 : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ∀ b : ℕ, ee (((d * b : ℕ) : ℝ) * (N : ℝ) / q)
      = ee (((b : ℝ) * (N : ℝ)) / (((q / d : ℕ)) : ℝ)) := by
    intro b
    congr 1
    rw [Nat.cast_div hdvd (by positivity : ((d : ℕ) : ℝ) ≠ 0), ← hqd]
    push_cast
    have hdR : ((d : ℕ) : ℝ) ≠ 0 := by positivity
    have hmR : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun b _ => harg b), sum_ee_orth hm0 N]
  have hcd : ((q : ℤ) / (d : ℤ)) = (((q / d : ℕ)) : ℤ) := (Int.natCast_div q d).symm
  by_cases h : (((q / d : ℕ)) : ℤ) ∣ N
  · rw [ite_eq_left h, ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- The Ramanujan sum, with the real divisor sum written out. -/
private lemma ramanujan_eq_real (N q : ℕ) :
    ramanujan q (N : ℤ) = ∑ d ∈ q.divisors,
      ((((moebius d : ℤ)) : ℝ) : ℂ) *
        ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
  rw [ramanujan_eq_complex]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hiff : ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) ↔ (q / d : ℕ) ∣ N := Int.natCast_dvd_natCast
  have hmc : (moebius d : ℂ) = ((((moebius d : ℤ)) : ℝ) : ℂ) := by push_cast; ring
  have hif : (if ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) then (((q / d : ℕ)) : ℂ) else 0)
      = ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
    by_cases hd : (q / d : ℕ) ∣ N
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
      norm_num
    · rw [ite_eq_right (fun hh => hd (hiff.mp hh)), ite_eq_right hd]
  rw [hmc, hif]

private lemma cN_eq (N q : ℕ) :
    (ramanujan q (N : ℤ)).re = ∑ d ∈ q.divisors,
      ((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
  rw [ramanujan_eq_real, Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : (q / d : ℕ) ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_right hd, ite_eq_right hd]
    simp

/-! ### New in this pass: the tail bound -/

/-- `|c_q(N)| ≤ Σ_{e ∣ N, e ∣ q} e`. -/
private lemma cN_abs_le_dvd (N q : ℕ) (hN : 1 ≤ N) :
    |(ramanujan q (N : ℤ)).re| ≤ ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := by
  rw [cN_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hmu1 : ∀ d : ℕ, |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    intro d
    have h := abs_moebius_le_one (n := d)
    rw [abs_le] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hstep1 : ∑ d ∈ q.divisors,
      |((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
      ≤ ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    have hmu := hmu1 d
    have hnn : (0 : ℝ) ≤ (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
      split_ifs <;> positivity
    calc |((moebius d : ℤ) : ℝ)| * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
        ≤ 1 * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| :=
          mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| := one_mul _
      _ = (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := abs_of_nonneg hnn
  refine le_trans hstep1 ?_
  have himg : (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d) ⊆
      N.divisors.filter (fun e => e ∣ q) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hdN : (q / d : ℕ) ∣ N := (Finset.mem_filter.mp hd).2
    have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_of_mem_filter d hd)).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdN, by omega⟩, Nat.div_dvd_of_dvd hdq⟩
  have hinj : Set.InjOn (fun d => q / d) ↑(q.divisors.filter (fun d => (q / d : ℕ) ∣ N)) := by
    intro d hd d' hd' heq
    have hd1 : d ∈ q.divisors := Finset.mem_of_mem_filter d hd
    have hd1' : d' ∈ q.divisors := Finset.mem_of_mem_filter d' hd'
    obtain ⟨hdq, hq0⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨hdq', -⟩ := Nat.mem_divisors.mp hd1'
    have h1 : q / (q / d) = d := Nat.div_div_self hdq hq0
    have h2 : q / (q / d') = d' := Nat.div_div_self hdq' hq0
    have heq' : q / d = q / d' := heq
    rw [heq'] at h1
    rw [h1] at h2
    exact h2
  calc ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)
      = ∑ d ∈ q.divisors.filter (fun d => (q / d : ℕ) ∣ N), ((q / d : ℕ) : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d), (e : ℝ) :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ N.divisors.filter (fun e => e ∣ q), (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => by positivity)
    _ = ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := Finset.sum_filter _ _

/-- `n ≤ φ(n) d(n)`, since `n / φ(n) = Π_{p ∣ n} p/(p-1) ≤ 2 ^ ω(n) ≤ d(n)`. -/
private lemma le_totient_mul_card_divisors (n : ℕ) :
    n ≤ Nat.totient n * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hid := Nat.totient_mul_prod_primeFactors n
  have h2 : ∏ p ∈ n.primeFactors, p ≤
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Nat.totient n * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ


/-- `n ^ a / φ(n)² ≤ K n ^ (a - 2 + 2t)`, from the elementary `n / φ(n) ≤ e (1 + ω(n))`,
`ω(n) log 2 ≤ log n` and `log n ≤ n ^ t / t`. -/
private lemma totient_rpow_bound {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ,
      (n : ℝ) ^ a / (Nat.totient n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (a - 2 + 2 * t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨(Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2, by positivity, ?_⟩
  set K : ℝ := (Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2 with hK
  intro n hn a
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by linarith
  have hφ : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hω : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le n hn
  have hlog : Real.log n ≤ (n : ℝ) ^ t / t := Real.log_le_rpow_div hnR.le ht
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht.le
  have hinv : (1 : ℝ) ≤ (Real.log 2)⁻¹ := by
    rw [← one_div, one_le_div hl2]
    exact hl2le
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) ≤
      Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by
    have h1 := LeanLab.HeathBrown1985.div_totient_le n hn
    have h2 : 1 + (n.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * (1 + Real.log n) := by
      have h3 : Real.log n / Real.log 2 = (Real.log 2)⁻¹ * Real.log n := div_eq_inv_mul ..
      rw [h3] at hω
      nlinarith [hinv, hω]
    have h4 : 1 + Real.log n ≤ (1 + t⁻¹) * (n : ℝ) ^ t := by
      have h5 : Real.log n ≤ t⁻¹ * (n : ℝ) ^ t := by
        rw [← div_eq_inv_mul]; exact hlog
      nlinarith [hnt1, h5]
    calc (n : ℝ) / (Nat.totient n : ℝ) ≤ Real.exp 1 * (1 + (n.primeFactors.card : ℝ)) := h1
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * ((1 + t⁻¹) * (n : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hl2.le)
      _ = Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by ring
  have hsq : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / (Nat.totient n : ℝ)) hratio 2
    rw [mul_pow] at h
    have e : ((n : ℝ) ^ t) ^ 2 = (n : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      push_cast
      ring
    rwa [e] at h
  have hφsq : (0 : ℝ) < (Nat.totient n : ℝ) ^ 2 := by positivity
  have hsq' : (n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2 := by
    rw [div_pow] at hsq
    exact (div_le_iff₀ hφsq).mp hsq
  rw [div_le_iff₀ hφsq]
  calc (n : ℝ) ^ a = (n : ℝ) ^ (a - 2) * (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnR]
        congr 1
        ring
    _ ≤ (n : ℝ) ^ (a - 2) * (K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq' (Real.rpow_pos_of_pos hnR _).le
    _ = K * (n : ℝ) ^ (a - 2 + 2 * t) * (Nat.totient n : ℝ) ^ 2 := by
        rw [Real.rpow_add hnR]
        ring

/-- Summing `if IsUnit` over `ZMod Q` is summing over the coprime residues below `Q`. -/
private lemma zmod_sum_ite_isUnit (Q : ℕ) [NeZero Q] (f : ℕ → ℂ) :
    (∑ a : ZMod Q, if IsUnit a then f a.val else 0)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), f a := by
  have hA : Finset.univ.image (fun u : (ZMod Q)ˣ => (u : ZMod Q))
      = Finset.univ.filter (fun a : ZMod Q => IsUnit a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun ha => ⟨ha.unit, ha.unit_spec⟩⟩
  have hB : Finset.univ.image (fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val)
      = (Finset.range Q).filter (fun a => Nat.Coprime a Q) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
      fun ⟨hbQ, hbc⟩ => ⟨ZMod.unitOfCoprime b hbc,
        by rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hbQ]⟩⟩
  rw [← Finset.sum_filter, ← hA, ← hB]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val) (f := fun b : ℕ => f b)
      (fun x _ y _ h => Units.ext (ZMod.val_injective Q h))]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => (u : ZMod Q)) (f := fun a : ZMod Q => f a.val)
      (fun x _ y _ h => Units.ext h)]

/-- `c_Q(1) = μ(Q)`: the twisted Ramanujan sum at `N = 1` is the Möbius function. -/
private lemma ramanujan_one_eq_moebius (Q : ℕ) (hQ : 0 < Q) :
    (∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q))
      = (moebius Q : ℂ) := by
  have h := ramanujan_eq_complex Q (1 : ℤ)
  have hL : ramanujan Q (1 : ℤ)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q) := by
    rw [ramanujan]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    norm_num
  rw [hL] at h
  have hdiv : (∑ d ∈ Q.divisors, (moebius d : ℂ) *
      (if (((Q / d : ℕ) : ℤ) ∣ (1 : ℤ)) then (((Q / d : ℕ)) : ℂ) else 0))
      = (moebius Q : ℂ) := by
    refine (Finset.sum_eq_single Q ?_ ?_).trans ?_
    · intro d hd hdne
      have hdvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
      have h1 : (Q / d : ℕ) ≠ 1 := by
        intro h1
        exact hdne (by rw [← Nat.mul_div_cancel' hdvd, h1, mul_one])
      have hnd : ¬ ((Q / d : ℕ) : ℤ) ∣ (1 : ℤ) := by
        intro hh
        exact h1 (Nat.dvd_one.mp (by exact_mod_cast hh))
      rw [if_neg hnd, mul_zero]
    · intro hmem
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl Q, hQ.ne'⟩) hmem
    · rw [Nat.div_self hQ]
      simp
  rw [hdiv] at h
  exact h

/-- The Gauss sum of the trivial character is `μ(Q)`. -/
private lemma tauConj_one (Q : ℕ) [NeZero Q] :
    tauConj (1 : DirichletCharacter ℂ Q) = (moebius Q : ℂ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hpt : ∀ a : ZMod Q,
      starRingEnd ℂ ((1 : DirichletCharacter ℂ Q) a) * ee ((a.val : ℝ) / Q)
        = (if IsUnit a then ee ((a.val : ℝ) / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, map_one, one_mul]
    · rw [if_neg ha]
      have hz : ((1 : DirichletCharacter ℂ Q) a) = 0 := MulChar.map_nonunit _ ha
      rw [hz]
      simp
  rw [tauConj, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) / Q))]
  exact ramanujan_one_eq_moebius Q hQ

/-- The twisted Ramanujan sum of the trivial character is `c_Q(N)`. -/
private lemma cChi_one (Q : ℕ) [NeZero Q] (N : ℤ) :
    cChi (1 : DirichletCharacter ℂ Q) N = ramanujan Q N := by
  have hpt : ∀ a : ZMod Q,
      (1 : DirichletCharacter ℂ Q) a * ee ((a.val : ℝ) * N / Q)
        = (if IsUnit a then ee ((a.val : ℝ) * N / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, one_mul]
    · rw [if_neg ha, MulChar.map_nonunit _ ha, zero_mul]
  rw [cChi, ramanujan, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) * N / Q))]

/-- The modulus-`Q` term at the pair of trivial characters is `μ(Q)^2 c_Q(N) / φ(Q)^2`. -/
private lemma Aq_chi1_chi1 (N : ℤ) (Q : ℕ) [NeZero Q] :
    Aq chi1 chi1 N Q = (moebius Q : ℂ) ^ 2 * ramanujan Q N / (Nat.totient Q : ℂ) ^ 2 := by
  rw [Aq]
  split_ifs with h
  · simp only [chi1, DirichletCharacter.changeLevel_one, one_mul]
    rw [tauConj_one, cChi_one]
    ring
  · exact absurd ⟨one_dvd Q, one_dvd Q⟩ h

/-- The Ramanujan sum is real. -/
private lemma ramanujan_im_zero (N q : ℕ) : (ramanujan q (N : ℤ)).im = 0 := by
  rw [ramanujan_eq_real, Complex.im_sum]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  by_cases h : (q / d : ℕ) ∣ N
  · rw [if_pos h, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [if_neg h]
    simp

/-- Hence it is the image of its real part. -/
private lemma ramanujan_eq_re (N q : ℕ) :
    ramanujan q (N : ℤ) = ((ramanujan q (N : ℤ)).re : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp
  · simp [ramanujan_im_zero]


/-! ## Private helpers: the two leaves -/

/-- The tail of the singular series beyond `⌊X ^ ϑ⌋`: `≤ K X ^ (-(3/4) ϑ) d(N)`, uniformly in
`X ≥ 2`, `1 ≤ N`.  From `|c_q(N)| ≤ Σ_{e ∣ (q, N)} e`, the Rankin factor `(q/R) ^ (3/4)` on
`q > R`, `φ(em) ≥ φ(e) φ(m)` and `n / φ(n) ≤ K n ^ (1/16)`. -/
private lemma singular_tail_cut (ϑ : ℝ) (hϑ0 : 0 < ϑ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 / (Nat.totient k : ℝ) ^ 2 *
            (ramanujan k (N : ℤ)).re - singular N| ≤
        K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound (t := 1 / 16) (by norm_num)
  set G : ℕ → ℝ := fun k => (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by rw [hG]; positivity
  have hGsum : Summable G := by
    have hbase : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (9 / 8 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le hG0 (fun m => ?_) (hbase.mul_left K1)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [hG]
    · have hKm := hK1 m h (3 / 4)
      rw [show G m = (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2 from rfl]
      calc (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2
          ≤ K1 * (m : ℝ) ^ ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) := hKm
        _ = K1 * (1 / (m : ℝ) ^ (9 / 8 : ℝ)) := by
            rw [show ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(9 / 8) by norm_num,
              Real.rpow_neg (Nat.cast_nonneg m), one_div]
  set S : ℝ := ∑' m : ℕ, G m with hS
  have hS1 : 1 ≤ S := by
    have h := hGsum.sum_le_tsum (Finset.range 2) (fun m _ => hG0 m)
    have e : ∑ m ∈ Finset.range 2, G m = 1 := by
      simp [Finset.sum_range_succ, hG]
    rw [hS, ← e]
    exact h
  refine ⟨S * K1 * (K1 + 1) + 1, by positivity, ?_⟩
  intro X hX N hN
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hX0 ϑ
  set M : ℕ := ⌊R⌋₊ with hM
  have hRlt : ∀ k : ℕ, M < k → R < (k : ℝ) := by
    intro k hk
    have h1 : ((M : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have h2 : M + 1 ≤ k := hk
      exact_mod_cast h2
    have h3 : R < (M : ℝ) + 1 := by
      have := Nat.lt_floor_add_one R
      simpa [hM, Nat.cast_add, Nat.cast_one] using this
    linarith
  set f : ℕ → ℝ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
      (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re with hf
  set g : ℕ → ℝ := fun k => if k ≤ M then f k else 0 with hgg
  set hh : ℕ → ℝ := fun k => if k ≤ M then 0 else f k with hhh
  have hgs : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (M + 1))
    intro k hk
    have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
    simp only [hgg, ite_eq_right hk']
  have hgt : ∑' k, g k = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hg0 : g 0 = 0 := by simp [hgg, hf]
      rw [hg0, zero_add]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2
      simp only [hgg, ite_eq_left hk']
    · intro k hk
      have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
      simp only [hgg, ite_eq_right hk']
  -- pointwise majorant
  have hpt : ∀ k : ℕ, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
    intro k
    have hscr : (0 : ℝ) ≤ ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0) :=
      Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
    by_cases hk : k ≤ M
    · simp only [hhh, ite_eq_left hk, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hR0.le _) (mul_nonneg (hG0 k) hscr)
    · simp only [hhh, ite_eq_right hk]
      have hkM : M < k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
      have hφ2 : (0 : ℝ) < (Nat.totient k : ℝ) ^ 2 := by positivity
      have hmu : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 ≤ 1 := by
        refine (sq_le_one_iff_abs_le_one _).mpr ?_
        have h := abs_moebius_le_one (n := k)
        rw [abs_le] at h
        rw [abs_le]
        constructor
        · exact_mod_cast h.1
        · exact_mod_cast h.2
      have hc := cN_abs_le_dvd N k hN
      have hfabs : |f k| ≤
          (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) / (Nat.totient k : ℝ) ^ 2 := by
        have e1 : |f k| = ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 *
            |(ramanujan k (N : ℤ)).re| / (Nat.totient k : ℝ) ^ 2 := by
          rw [hf, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ2.le]
          ring
        rw [e1]
        calc ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 * |(ramanujan k (N : ℤ)).re| /
              (Nat.totient k : ℝ) ^ 2
            ≤ 1 * (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hφ2.le
              exact mul_le_mul hmu hc (abs_nonneg _) (by norm_num)
          _ = (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by rw [one_mul]
      have hkey : 1 ≤ R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.rpow_neg hR0.le, inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR0.le (le_of_lt (hRlt k hkM)) (by norm_num)
      calc |f k| ≤ (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2 := hfabs
        _ = 1 * ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4)) *
            ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right hkey
              positivity
        _ = R ^ (-(3 / 4) : ℝ) * (G k *
            ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
              rw [show G k = (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 from rfl]
              field_simp
              try ring
  -- per-divisor sums
  have hdiv : ∀ e ∈ N.divisors, ∀ M₀ : ℕ,
      ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k ≤
        (e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S := by
    intro e he M₀
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hφe : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
    have hGe : ∀ m : ℕ, G (e * m) ≤
        ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m := by
      intro m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp [hG]
      · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hφm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
        have hsup : (Nat.totient e : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (e * m) : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative e m
        have hsup2 : ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 ≤
            (Nat.totient (e * m) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsup 2
        have hnum : ((e : ℝ) ^ ((3 : ℝ) / 4)) * ((m : ℝ) ^ ((3 : ℝ) / 4)) =
            ((e * m : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Nat.cast_mul, ← Real.mul_rpow heR.le hmR.le]
        have hstep : G (e * m) ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 := by
          rw [hG, hnum]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsup2
        have hsplit : ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 =
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) *
              ((m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2) := by
          field_simp
          try ring
        rw [hsplit] at hstep
        exact hstep
    have hsub : (Finset.range M₀).filter (fun k => e ∣ k) ⊆
        (Finset.range M₀).image (fun m => e * m) := by
      intro k hk
      obtain ⟨hkM, hdk⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkM
      refine Finset.mem_image.mpr ⟨k / e, ?_, Nat.mul_div_cancel' hdk⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Nat.div_le_self k e) hkM
    have hinj : Set.InjOn (fun m => e * m) ↑(Finset.range M₀) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left he1 hxy
    calc ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k
        ≤ ∑ k ∈ (Finset.range M₀).image (fun m => e * m), G k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hG0 k)
      _ = ∑ m ∈ Finset.range M₀, G (e * m) := Finset.sum_image hinj
      _ ≤ ∑ m ∈ Finset.range M₀, ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m :=
          Finset.sum_le_sum (fun m _ => hGe m)
      _ = ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * ∑ m ∈ Finset.range M₀, G m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * S :=
          mul_le_mul_of_nonneg_left (hGsum.sum_le_tsum _ (fun m _ => hG0 m)) (by positivity)
  have hswap : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀,
      (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) =
      ∑ e ∈ N.divisors, (e : ℝ) *
        ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0))
        = ∑ k ∈ Finset.range M₀,
            ∑ e ∈ N.divisors, (G k * (if e ∣ k then (e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ e ∈ N.divisors,
            ∑ k ∈ Finset.range M₀, (G k * (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_comm
      _ = ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases h : e ∣ k
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h, mul_zero]
  have hEbound : ∀ e ∈ N.divisors,
      (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) ≤ K1 * 1 := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have h := hK1 e he1 (7 / 4)
    have hpow : (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) ≤ 1 := by
      rw [show ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(1 / 8) by norm_num, Real.rpow_neg
        (Nat.cast_nonneg e)]
      rw [inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by exact_mod_cast he1) (by norm_num)
    have e1 : (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) =
        (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 := by
      have heR : (0 : ℝ) < e := by exact_mod_cast he1
      rw [show ((7 : ℝ) / 4) = 1 + (3 : ℝ) / 4 by norm_num, Real.rpow_add heR,
        Real.rpow_one]
      ring
    rw [e1]
    calc (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 ≤ K1 * (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) := h
      _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hpow hK1pos.le
  have hpartial : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, |hh k|
        ≤ ∑ k ∈ Finset.range M₀,
            R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ = R ^ (-(3 / 4) : ℝ) * ∑ k ∈ Finset.range M₀,
            (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
          rw [Finset.mul_sum]
      _ = R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          rw [hswap M₀]
      _ ≤ R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          refine Finset.sum_le_sum (fun e he => ?_)
          exact mul_le_mul_of_nonneg_left (hdiv e he M₀) (by positivity)
      _ = R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors,
            (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          ring
      _ ≤ R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors, K1 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_sum (fun e he => hEbound e he)
      _ = R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsabs : Summable (fun k => |hh k|) :=
    summable_of_sum_range_le (fun k => abs_nonneg _) hpartial
  have hhs : Summable hh := hsabs.of_abs
  have htail : |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    have h1 := norm_tsum_le_tsum_norm (f := hh) (by simpa [Real.norm_eq_abs] using hsabs)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) hpartial)
  have hfgh : ∀ k, f k = g k + hh k := by
    intro k
    by_cases hk : k ≤ M
    · simp only [hgg, hhh, ite_eq_left hk, add_zero]
    · simp only [hgg, hhh, ite_eq_right hk, zero_add]
  have hsum : ∑' k, f k = ∑ k ∈ Finset.Icc 1 M, f k + ∑' k, hh k := by
    rw [show (∑' k, f k) = ∑' k, (g k + hh k) from congrArg tsum (funext hfgh),
      hgs.tsum_add hhs, hgt]
  have hAsing : singular N = ∑' k, f k := rfl
  have hkey : ∑ k ∈ Finset.Icc 1 M, f k - singular N = -(∑' k, hh k) := by
    rw [hAsing, hsum]; ring
  rw [hkey, abs_neg]
  have hRpow : R ^ (-(3 / 4) : ℝ) = (X : ℝ) ^ (-(3 / 4) * ϑ) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  calc |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := htail
    _ = (S * K1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        rw [hRpow]; ring
    _ ≤ (S * K1 * (K1 + 1) + 1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Nat.cast_nonneg _))
        have hSK : 0 ≤ S * K1 := mul_nonneg (tsum_nonneg hG0) hK1pos.le
        calc S * K1 = S * K1 * 1 := by ring
          _ ≤ S * K1 * (K1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hSK
          _ ≤ S * K1 * (K1 + 1) + 1 := by linarith
    _ = (S * K1 * (K1 + 1) + 1) * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
        ring

/-- LEAF: display 7.20 page 29, Lemma 7.6, at `ρ₁ = ρ₂ = 1`, with `B_φ(1, 1) = 1` from
display 7.1 page 26, inserted into the pole pole sum of page 28. Class MEDIUM. Pointwise
`I_q^φ(N; 1, 1) = N B_φ(1, 1) + O_A(N ^ (-A))` for `1 ≤ T_q ≤ N`; the error times
`Σ_{q ≤ R} |A_q(N; χ₀, χ₀)|` is small in mean square. -/
theorem leaf_pole_integral_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  sorry

/-- LEAF: the tail `q > R` of the singular series in the main term `N 𝔖(N)` of display 7.17
page 28, with `A_q(N; χ₀, χ₀) = μ(q)² c_q(N) / φ(q)²` from display 6.4 page 23 and the
singular series 2.9 page 6. Class MEDIUM. -/
theorem leaf_singular_tail_S10 (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨K, hKpos, hK⟩ := singular_tail_cut ϑ hϑ0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hpX : ∀ a : ℝ, (0 : ℝ) ≤ (X : ℝ) ^ a := fun a => Real.rpow_nonneg (by positivity) a
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log X := by linarith
  set M : ℕ := ⌊(X : ℝ) ^ ϑ⌋₊ with hM
  set D : ℝ := K * (X : ℝ) ^ (-(3 / 4) * ϑ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- the `A_q` sum is the cast of the real truncation of the singular series
  have hsumEq : ∀ N : ℕ, (∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1)) =
      (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) := by
    intro N
    have hterm : ∀ q : ℕ, Aq chi1 chi1 (N : ℤ) (q + 1) =
        ((((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 / (Nat.totient (q + 1) : ℝ) ^ 2 *
          (ramanujan (q + 1) (N : ℤ)).re : ℝ) : ℂ) := by
      intro q
      rw [Aq_chi1_chi1, ramanujan_eq_re]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Complex.ofReal_sum]
    congr 1
    have step : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) =
        ∑ q ∈ Finset.range M, ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 /
          (Nat.totient (q + 1) : ℝ) ^ 2 * (ramanujan (q + 1) (N : ℤ)).re := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun q _ => by rw [add_comm])
    rw [step]
  -- pointwise bound
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ≤ (N : ℝ) * D * (N.divisors.card : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hb := hK X hX N hN1
    rw [hsumEq N]
    have hcast : ((N : ℂ) * (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) -
          (N : ℂ) * ((singular N : ℝ) : ℂ)) =
        (((N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      show |(N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N| =
        (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N| from by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]]
    rw [hD]
    calc (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N|
        ≤ (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) * (N.divisors.card : ℝ) := by ring
  -- summation
  have hsum_le : ∑ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
      (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
        ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 ≤
        (X : ℝ) * (1 + Real.log X) ^ 3 := by
      have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
      have hH : (LeanLab.HeathBrown1985.Hn X) ≤ 1 + Real.log X :=
        LeanLab.HeathBrown1985.Hn_le X
      have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    have hstep1 : ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
        ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun N hN => ?_)
      have h1 := hpoint N hN
      have h2 : (0 : ℝ) ≤ ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ := norm_nonneg _
      have hNle : (N : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hN).2
      have hd0 : (0 : ℝ) ≤ (N.divisors.card : ℝ) := by positivity
      have h3 : (N : ℝ) * D * (N.divisors.card : ℝ) ≤ ((X : ℝ) * D) * (N.divisors.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hd0
        exact mul_le_mul_of_nonneg_right hNle hD0
      calc ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
            (N : ℂ) * (singular N : ℂ)‖ ^ 2
          ≤ ((N : ℝ) * D * (N.divisors.card : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ h2 h1 2
        _ ≤ (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
    have hstep2 : ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 =
        (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      ring
    -- the powers
    have hXD : (X : ℝ) ^ 2 * D ^ 2 = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
      rw [hD]
      have h1 : ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2 = (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        push_cast
        ring
      have h2 : (X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) =
          (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
        congr 1
        push_cast
        ring
      calc (X : ℝ) ^ 2 * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2
          = (X : ℝ) ^ 2 * (K ^ 2 * ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2) := by ring
        _ = (X : ℝ) ^ 2 * (K ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by rw [h1]
        _ = K ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by ring
        _ = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by rw [h2]
    have hlogb : (1 + Real.log X) ^ 3 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
      have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
        have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
          rw [← div_eq_inv_mul, le_div_iff₀ hl2]
          linarith
        nlinarith
      have h3 : (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := by
        have : (1 + Real.log X) ^ 5 = (1 + Real.log X) ^ 3 * (1 + Real.log X) ^ 2 := by ring
        rw [this]
        have h4 : (1 : ℝ) ≤ (1 + Real.log X) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by positivity) h4
      calc (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := h3
        _ ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
        _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
    have hXpow : (X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ) = (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by
      rw [show (3 : ℝ) - 3 / 2 * ϑ = (2 - 3 / 2 * ϑ) + 1 by ring, Real.rpow_add hX0,
        Real.rpow_one]
    have hXpow2 : (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXpow0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by positivity
    calc ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2
        ≤ ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := hstep1
      _ = (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := hstep2
      _ ≤ (X : ℝ) ^ 2 * D ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hd2
          exact mul_nonneg (by positivity) (by positivity)
      _ = K ^ 2 * ((X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ)) * (1 + Real.log X) ^ 3 := by
          rw [hXD]; ring
      _ = K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3 := by rw [hXpow]
      _ ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) * ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := by
          have h1 : K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_le_mul_of_nonneg_left hXpow2 (by positivity)
          have h2 : (0 : ℝ) ≤ (1 + Real.log X) ^ 3 := by positivity
          have h3 : (0 : ℝ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_nonneg (by positivity) (hpX _)
          calc K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3
              ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) * (1 + Real.log X) ^ 3 :=
                mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) *
                  ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
                mul_le_mul_of_nonneg_left hlogb h3
      _ = (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by ring
      _ ≤ (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (hpX _)
  exact hsum_le


/-- Assembly, without sorry: the exact statement of `leaf_pole_pole_S10` from
`leaf_pole_integral_S10` and `leaf_singular_tail_S10`, by `P - N 𝔖 = (P - N Σ A) + (N Σ A - N 𝔖)`. -/
theorem pole_pole_from_leaves_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  have h := ms_add4_S10
    (fun X N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1))
    (fun X N => (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N)
    (fun _ _ => 0) (fun _ _ => 0)
    (fun X => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5)
    (by obtain ⟨C, hC⟩ := leaf_pole_integral_S10 ϕ G hϕ hG ϑ hϑ0 hϑ
        exact ⟨C, fun X hX => by simpa [mul_assoc] using hC X hX⟩)
    (by obtain ⟨C, hC⟩ := leaf_singular_tail_S10 ϑ hϑ0 hϑ
        exact ⟨C, fun X hX => by simpa [mul_assoc] using hC X hX⟩)
    ⟨0, fun X _ => by simp⟩ ⟨0, fun X _ => by simp⟩
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun X hX => ?_⟩
  have := hC X hX
  simp only [add_zero] at this
  calc _ = ∑ N ∈ Finset.Icc 1 X,
        ‖(polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1)) +
         ((N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun N _ => ?_
          congr 2; ring
    _ ≤ _ := by linarith [this]

#print axioms leaf_pole_integral_S10
#print axioms leaf_singular_tail_S10
#print axioms pole_pole_from_leaves_S10

end LeanLab.BhowmikGrimmelt2026

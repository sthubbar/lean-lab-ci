import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_principal_one_width
import LeanLab.PNTPort.StrongPNT.Bridge

/-!
FALSE LAND. `leaf_P09_principal_low_weight` in
`KumchevLiu2007/SPLIT_leaf_P09_principal_one_width.lean` is false as stated:
at `B = 3/2` and `ε = 1/4` the distinct semiprime indicator coefficient
`g m = if IsSquare m then 0 else (if m ∈ semiprimes X B ε then 1 else 0)`
is nonnegative and the Dirichlet polynomial of `g` has, for all frequencies of
absolute value at most `1 / (6 * log (Real.sqrt (windowY X ε)))`, real part
at least half of its total mass on the square window; hence the integral of
its squared norm over the low band is at least
`R ^ 2 / (4352 * log X ^ 5)` with `R = Real.sqrt (windowY X ε)`, which
exceeds `(windowY X ε / 4) * (Real.log X ^ B) ^ (-4 : ℤ)` for all sufficiently
large `X`.
The semiprime mass is bounded below by counting, for each prime `p` in
`[z0, Y ^ (1/4) / 2]`, the primes `r` in `[R / (2p), R / p)`; the needed
primes-in-interval lower bound comes from the prime number theorem with
de la Vallee Poussin error term (`LeanLab.PNTPort.psi_explicit_strong`).
The statement of the leaf is not changed.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem cos_half_of_abs_le_wq3k7 {x : ℝ} (h : |x| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos x := by
  have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : Real.cos (Real.pi / 3) ≤ Real.cos |x| :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
  have h3 : Real.cos x = Real.cos |x| := by
    by_cases h0' : 0 ≤ x
    · rw [abs_of_nonneg h0']
    · rw [abs_of_neg (by linarith), Real.cos_neg]
  rw [← h1, h3]
  exact h2

private theorem e_re_wq3k7 (t : ℝ) :
    (LeanLab.PNTPort.LargeSieve.e t).re = Real.cos (2 * Real.pi * t) := by
  have he : LeanLab.PNTPort.LargeSieve.e t =
      Complex.cos ((2 * Real.pi * t : ℝ) : ℂ) +
        Complex.sin ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    unfold LeanLab.PNTPort.LargeSieve.e
    rw [mul_comm Complex.I (((2 * Real.pi * t : ℝ) : ℂ))]
    exact Complex.exp_mul_I _
  rw [he, Complex.add_re]
  have h2 : (Complex.sin ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]
    simp
  rw [h2, Complex.cos_ofReal_re, add_zero]

private theorem poly_re_lb_wq3k7 (S : Finset ℕ) (g : ℕ → ℝ) (t : ℝ)
    (hg : ∀ m ∈ S, 0 ≤ g m)
    (hcos : ∀ m ∈ S, 1 / 2 ≤ Real.cos (2 * Real.pi * (Real.log m * t))) :
    (∑ m ∈ S, g m) / 2 ≤
      (logPolynomial S (fun m => ((g m : ℝ) : ℂ)) t).re := by
  have hdecomp : ∀ m ∈ S,
      (((g m : ℝ) : ℂ) * LeanLab.PNTPort.LargeSieve.e (Real.log m * t)).re =
        g m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro m hm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      e_re_wq3k7]
  unfold logPolynomial
  rw [Complex.re_sum, Finset.sum_congr rfl hdecomp]
  have hc : ∀ m ∈ S, g m / 2 ≤ g m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro m hm
    have h0 := hg m hm
    have h1 := hcos m hm
    nlinarith [h0, h1]
  calc (∑ m ∈ S, g m) / 2 = ∑ m ∈ S, g m / 2 := Finset.sum_div _ _ _
    _ ≤ ∑ m ∈ S, g m * Real.cos (2 * Real.pi * (Real.log m * t)) := Finset.sum_le_sum hc

private theorem psi_pair_ge_wq3k7 :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / 2 ≤ Chebyshev.psi (2 * (n : ℝ)) - Chebyshev.psi (n : ℝ) := by
  obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
  set K' : ℝ := |K| + 1 with hK'def
  have hK'pos : 0 < K' := by
    rw [hK'def]
    have := abs_nonneg K
    linarith
  have hK' : ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ K' * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
    intro x hx
    have h1 := hK x hx
    have hle : K * x * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        K' * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
      have h2 : K ≤ K' := le_of_abs_le (by
        rw [hK'def]; have := abs_nonneg K; linarith [le_abs_self K, neg_abs_le K])
      have h3 : (0 : ℝ) ≤ x := by linarith
      have h4 : (0 : ℝ) ≤ Real.exp (-c * Real.sqrt (Real.log x)) := (Real.exp_pos _).le
      calc K * x * Real.exp (-c * Real.sqrt (Real.log x))
          ≤ K' * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
            apply mul_le_mul_of_nonneg_right _ h4
            exact mul_le_mul_of_nonneg_right h2 h3
        _ = K' * x * Real.exp (-(c * Real.sqrt (Real.log x))) := by
            congr 2
            ring_nf
    exact h1.trans hle
  have hlim : Filter.Tendsto
      (fun n : ℕ => Real.exp (-(c * Real.sqrt (Real.log (n : ℝ))))) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun n : ℕ => c * Real.sqrt (Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
      (tendsto_const_mul_atTop_of_pos hc).mpr
        (Real.tendsto_sqrt_atTop.comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h4
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))) ≤ 1 / (6 * K') :=
    (hlim.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / (6 * K') from by positivity))).mono
      fun n hn => le_of_lt hn
  filter_upwards [hsmall, Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn hn2
  have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
  have hn01 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hψ2 := hK' (2 * (n : ℝ)) h2n
  have hψ1 := hK' (n : ℝ) (by exact_mod_cast hn2)
  have hmono : Real.exp (-(c * Real.sqrt (Real.log (2 * (n : ℝ))))) ≤
      Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hlogle : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by nlinarith [hn2, hn01])
    have h1' : (0 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h3 : c * Real.sqrt (Real.log (n : ℝ)) ≤ c * Real.sqrt (Real.log (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogle) hc.le
    have h4 : -(c * Real.sqrt (Real.log (2 * (n : ℝ)))) ≤ -(c * Real.sqrt (Real.log (n : ℝ))) := by
      linarith [h3]
    exact h4
  have hexp2 : Real.exp (-(c * Real.sqrt (Real.log (2 * (n : ℝ))))) ≤ 1 / (6 * K') :=
    hmono.trans hn
  rw [abs_le] at hψ1 hψ2
  have hmain : (n : ℝ) / 2 ≤ Chebyshev.psi (2 * (n : ℝ)) - Chebyshev.psi (n : ℝ) := by
    have hK'm : (0 : ℝ) < K' := hK'pos
    have h2nn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have hx : K' * (2 * (n : ℝ)) * Real.exp (-(c * Real.sqrt (Real.log (2 * (n : ℝ))))) ≤
        K' * (2 * (n : ℝ)) * (1 / (6 * K')) :=
      mul_le_mul_of_nonneg_left hexp2 (by positivity)
    have hx1 : K' * (2 * (n : ℝ)) * (1 / (6 * K')) = (n : ℝ) / 3 := by
      field_simp
      ring
    rw [hx1] at hx
    have hx1' : K' * (n : ℝ) * Real.exp (-(c * Real.sqrt (Real.log (n : ℝ)))) ≤
        K' * (n : ℝ) * (1 / (6 * K')) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    have hx2 : K' * (n : ℝ) * (1 / (6 * K')) = (n : ℝ) / 6 := by
      field_simp
    rw [hx2] at hx1'
    linarith [hψ2.1, hψ2.2, hψ1.1, hψ1.2]
  exact hmain


private theorem theta_pair_ge_wq3k7 :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / 3 ≤ Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) := by
  have hlim' : Filter.Tendsto (fun y : ℝ => Real.log y ^ 2 / y) Filter.atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simpa using h
  have h2atTop : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
      tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ y : ℝ in Filter.atTop, Real.log y ^ 2 / y < 1 / 576 :=
    hlim'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 576 from by norm_num))
  have hsmallN : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (2 * (n : ℝ)) ^ 2 / (2 * (n : ℝ)) < 1 / 576 :=
    h2atTop.eventually hsmall
  filter_upwards [psi_pair_ge_wq3k7, hsmallN,
      Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hn hsmall hn2
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnge1 : (1 : ℝ) ≤ (2 * (n : ℝ)) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hL2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg hnge1
  have hlogsq : Real.log (2 * (n : ℝ)) ^ 2 ≤ (n : ℝ) / 288 := by
    have h := hsmall
    rw [div_lt_iff₀ h2npos] at h
    linarith
  have hlogle : Real.log (2 * (n : ℝ)) ≤ Real.sqrt ((n : ℝ) / 288) :=
    (Real.le_sqrt' (show (0 : ℝ) < Real.log (2 * (n : ℝ)) from by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < 2 * n))).mpr (by nlinarith [hlogsq])
  have htheta2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := 2 * (n : ℝ))
    (by linarith [hnge1])
  have hdrop : 0 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  rw [abs_le] at htheta2
  have hsmall2 : 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) / 6 := by
    calc 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ))
        ≤ 2 * Real.sqrt (2 * (n : ℝ)) * Real.sqrt ((n : ℝ) / 288) := by
          apply mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ = 2 * (Real.sqrt (2 * (n : ℝ)) * Real.sqrt ((n : ℝ) / 288)) := by
          rw [mul_assoc]
      _ = 2 * Real.sqrt (2 * (n : ℝ) * ((n : ℝ) / 288)) := by
          rw [Real.sqrt_mul' (2 * (n : ℝ)) (by positivity : (0 : ℝ) ≤ (n : ℝ) / 288)]
      _ = 2 * Real.sqrt (((n : ℝ) / 12) ^ 2) := by congr 1; ring
      _ = 2 * ((n : ℝ) / 12) := by rw [Real.sqrt_sq (by positivity)]
      _ = (n : ℝ) / 6 := by ring
  have e1 : Chebyshev.theta (2 * (n : ℝ)) =
      Chebyshev.psi (2 * (n : ℝ)) -
        (Chebyshev.psi (2 * (n : ℝ)) - Chebyshev.theta (2 * (n : ℝ))) := by ring
  have e2 : Chebyshev.theta (n : ℝ) =
      Chebyshev.psi (n : ℝ) -
        (Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)) := by ring
  rw [e1, e2]
  linarith [hn, hsmall2, hdrop, htheta2.1, htheta2.2]

private theorem ioc_zero_eq_ico_wq3k7 {n m : ℕ} (_h : n ≤ m) :
    Finset.Ioc n m = Finset.Ico (n + 1) (m + 1) := by
  ext p
  constructor
  · intro h'
    rw [Finset.mem_Ioc] at h'
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro h'
    rw [Finset.mem_Ico] at h'
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩

private theorem filter_prime_count_sub_wq3k7 {n m : ℕ} (h : n ≤ m) :
    ((Finset.Ico n m).filter Nat.Prime).card = Nat.count Nat.Prime m - Nat.count Nat.Prime n := by
  induction m with
  | zero =>
      simp only [Nat.le_zero] at h
      subst h
      simp
  | succ k ih =>
      by_cases hk : n ≤ k
      · have hstep : Finset.Ico n (k + 1) = insert k (Finset.Ico n k) := by
          ext p
          constructor
          · intro hp
            rw [Finset.mem_Ico] at hp
            by_cases hpk : p = k
            · subst hpk
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Ico.mpr ⟨hp.1, by omega⟩))
          · intro hp
            rw [Finset.mem_insert] at hp
            rcases hp with rfl | hp
            · exact Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩
            · rw [Finset.mem_Ico] at hp
              exact Finset.mem_Ico.mpr ⟨hp.1, by omega⟩
        have hcm : Nat.count Nat.Prime n ≤ Nat.count Nat.Prime k :=
          Nat.count_monotone (p := Nat.Prime) hk
        by_cases hp : Nat.Prime k
        · rw [hstep, Finset.filter_insert, if_pos hp, Finset.card_insert_of_notMem,
              ih hk, Nat.count_succ, if_pos hp]
          · omega
          · rw [Finset.mem_filter, Finset.mem_Ico]
            rintro ⟨hX, _⟩
            omega
        · rw [hstep, Finset.filter_insert, if_neg hp, ih hk, Nat.count_succ, if_neg hp]
          omega
      · have hnk : n = k + 1 := by omega
        subst hnk
        rw [Nat.sub_self, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]

private theorem filter_prime_union_wq3k7 (n : ℕ) :
    (Finset.Ioc (0 : ℕ) (2 * n)).filter Nat.Prime =
      (Finset.Ioc 0 n).filter Nat.Prime ∪ (Finset.Ioc n (2 * n)).filter Nat.Prime := by
  apply Finset.ext
  intro p
  constructor
  · intro h
    rw [Finset.mem_filter, Finset.mem_Ioc] at h
    obtain ⟨⟨h0, h2n⟩, hp⟩ := h
    by_cases h3 : p ≤ n
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, h3⟩, hp⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2n⟩, hp⟩))
  · intro h
    rw [Finset.mem_union] at h
    rcases h with h | h
    · rw [Finset.mem_filter, Finset.mem_Ioc] at h
      obtain ⟨⟨h0, hn⟩, hp⟩ := h
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨h0, by omega⟩, hp⟩
    · rw [Finset.mem_filter, Finset.mem_Ioc] at h
      obtain ⟨⟨hn, h2n⟩, hp⟩ := h
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, h2n⟩, hp⟩

private theorem filter_prime_disjoint_wq3k7 (n : ℕ) :
    Disjoint ((Finset.Ioc 0 n).filter Nat.Prime)
      ((Finset.Ioc n (2 * n)).filter Nat.Prime) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
  omega

private theorem filter_prime_card_wq3k7 (n : ℕ) :
    ((Finset.Ioc n (2 * n)).filter Nat.Prime).card =
      Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  have h1 := ioc_zero_eq_ico_wq3k7 (n := n) (m := 2 * n) (by omega)
  rw [h1, filter_prime_count_sub_wq3k7 (n := n + 1) (m := 2 * n + 1) (by omega)]
  rfl

private theorem icc_eq_ico_succ_wq3k7 (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext p
  constructor
  · intro h
    rw [Finset.mem_Icc] at h
    exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩
  · intro h
    rw [Finset.mem_Ico] at h
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩

private theorem pi_interval_wq3k7 :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) / (8 * Real.log (2 * (n : ℝ))) ≤
        (Nat.primeCounting (2 * n) : ℝ) - (Nat.primeCounting n : ℝ) := by
  filter_upwards [theta_pair_ge_wq3k7, Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩] with n hθ hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2n : 0 < Real.log (2 * (n : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
  have e1 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have e2 : ⌊2 * (n : ℝ)⌋₊ = 2 * n := by
    rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hθeq : Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log p := by
    have hdisj' := filter_prime_disjoint_wq3k7 n
    have hfu := filter_prime_union_wq3k7 n
    unfold Chebyshev.theta
    rw [e1, e2, hfu, Finset.sum_union hdisj']
    ring
  have hsumle : ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log p ≤
      Real.log (2 * (n : ℝ)) * (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
    have hb : ∀ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime,
        Real.log (p : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp2 : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp.1.2
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have hpn : (0 : ℕ) < p :=
          lt_of_lt_of_le (show (0 : ℕ) < 2 by omega) (le_trans hn2 (Nat.le_of_lt hp.1.1))
        exact_mod_cast hpn
      exact Real.log_le_log hp0 hp2
    have h := Finset.sum_le_card_nsmul ((Finset.Ioc n (2 * n)).filter Nat.Prime)
      (fun p => Real.log (p : ℝ)) (Real.log (2 * (n : ℝ))) hb
    rw [nsmul_eq_mul] at h
    exact h.trans_eq (mul_comm _ _)
  have hcard := filter_prime_card_wq3k7 n
  have hcast : (Nat.primeCounting (2 * n) : ℝ) - (Nat.primeCounting n : ℝ) =
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
    rw [hcard]
    exact (Nat.cast_sub (Nat.monotone_primeCounting (by omega : n ≤ 2 * n))).symm
  have h1 : (n : ℝ) / 3 ≤ Real.log (2 * (n : ℝ)) *
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
    calc (n : ℝ) / 3
        ≤ Chebyshev.theta (2 * (n : ℝ)) - Chebyshev.theta (n : ℝ) := hθ
      _ = ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log p := hθeq
      _ ≤ Real.log (2 * (n : ℝ)) *
            (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := hsumle
  have hcardlb : (n : ℝ) / 3 / Real.log (2 * (n : ℝ)) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) :=
    (div_le_iff₀ hlog2n).mpr (by linarith [h1])
  rw [hcast]
  calc (n : ℝ) / (8 * Real.log (2 * (n : ℝ)))
      = (3 / 8 : ℝ) * ((n : ℝ) / 3 / Real.log (2 * (n : ℝ))) := by field_simp
    _ ≤ (3 / 8 : ℝ) * (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left hcardlb (by norm_num)
    _ ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) :=
        mul_le_of_le_one_left (by positivity) (by norm_num)

set_option maxHeartbeats 12000000 in
theorem not_leaf_P09_principal_low_weight :
    ¬ (type_of% @leaf_P09_principal_low_weight) := by
  intro h
  have hB : (0 : ℝ) < 3 / 2 := by norm_num
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have hε' : (1 / 4 : ℝ) ≤ 7 / 18 := by norm_num
  obtain ⟨Np, hNp⟩ := Filter.eventually_atTop.mp pi_interval_wq3k7
  set X0 : ℝ := (2 * (Np + 2 : ℕ) : ℝ) ^ 6 with hX0def
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (3 / 2) (1 / 4) hB hε hε')
  set Xc : ℝ := max N (max (Real.exp (Real.exp 9)) (max (Real.exp 20000) X0)) with hXcdef
  have hQX : (∫ t in Icc (-((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)))
                  ((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow (windowY Xc (1 / 4 : ℝ)))
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight Xc (3 / 2 : ℝ) (1 / 4 : ℝ) m)) t‖ ^ 2) ≤
      (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) :=
    hN Xc (by
      rw [hXcdef]
      exact le_max_left N _)
  have hXc : Real.exp 20000 ≤ Xc := by
    rw [hXcdef]
    exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans (le_max_right _ _)
  have hXcX0 : X0 ≤ Xc := by
    rw [hXcdef]
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans (le_max_right _ _)
  have hXpos : 0 < Xc := (Real.exp_pos _).trans_le hXc
  have hX1 : 1 ≤ Xc := by
    have h := Real.add_one_le_exp (Real.exp 9)
    have h6 : (0 : ℝ) < Real.exp 9 := Real.exp_pos 9
    rw [hXcdef]
    have h7 : Real.exp (Real.exp 9) ≤ Xc := by
      rw [hXcdef]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [hXc, h, h6, h7]
  set L : ℝ := Real.log Xc with hLdef
  have h20000 : (20000 : ℝ) ≤ L := by
    rw [hLdef]
    have h := Real.log_le_log (Real.exp_pos 20000) hXc
    rwa [Real.log_exp] at h
  have hLge : (512 : ℝ) ≤ L := by linarith [h20000]
  have hLpos : 0 < L := by linarith
  have hlogL21 : Real.log L ≤ L / 21 := by
    have hL2 : (262144 : ℝ) ≤ L ^ 2 := by
      have hL2' : (512 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hLge 2
      norm_num at hL2'
      exact hL2'
    have hL23 : (64 : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
      have h2 : (262144 : ℝ) ^ (1 / 3 : ℝ) = 64 := by
        rw [show (262144 : ℝ) = (64 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast (64 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64)]
        norm_num
      have h3 : L ^ (2 / 3 : ℝ) = (L ^ 2) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]
        norm_num
      rw [h3, ← h2]
      exact Real.rpow_le_rpow (by norm_num) hL2 (by norm_num)
    have hL13 : L ^ (1 / 3 : ℝ) ≤ L / 64 := by
      have hL13nn : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
      have h5 : 64 * L ^ (1 / 3 : ℝ) ≤ L := by
        have h6 : (64 : ℝ) * L ^ (1 / 3 : ℝ) ≤ L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hL23 hL13nn
        have h7 : L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) = L := by
          rw [← Real.rpow_add hLpos]
          norm_num
        linarith [h6, h7]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
      linarith [h5]
    have hlogLle : Real.log L ≤ 3 * L ^ (1 / 3 : ℝ) := by
      have h := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1 / 3)
      have h2 : L ^ (1 / 3 : ℝ) / (1 / 3 : ℝ) = 3 * L ^ (1 / 3 : ℝ) := by ring
      rwa [h2] at h
    linarith [hlogLle, hL13, hLpos]
  have h512 : (512 : ℝ) ≤ L := hLge
  have hlogLge' : (9 : ℝ) ≤ Real.log L := by
    have h1 : Real.log 20000 ≤ Real.log L := Real.log_le_log (by norm_num) h20000
    have h2 : (9 : ℝ) ≤ Real.log 20000 := by
      have h3 : Real.log 20000 = 5 * Real.log 2 + 4 * Real.log 5 := by
        rw [show (20000 : ℝ) = 2 ^ (5 : ℕ) * 5 ^ (4 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      rw [h3]
      have h4 := Real.log_two_gt_d9
      have h5 := Real.log_five_gt_d9
      nlinarith
    linarith [h1, h2]
  have hlogLpos : (0 : ℝ) < Real.log L := by linarith [hlogLge']
  set Y : ℝ := windowY Xc (1 / 4 : ℝ) with hYdef
  set R : ℝ := Real.sqrt Y with hRdef
  have hY17 : Y = Xc ^ (17 / 24 : ℝ) := by
    rw [hYdef]
    show Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ) = Xc ^ (17 / 24 : ℝ)
    congr 1
    norm_num
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by norm_num)
  have hRpos : 0 < R := Real.sqrt_pos.mpr hYpos
  have hRY : R = Xc ^ (17 / 48 : ℝ) := by
    rw [hRdef, Real.sqrt_eq_rpow, hY17, ← Real.rpow_mul hXpos.le]
    norm_num
  have hR2 : R ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hRYL : Real.log R = (17 / 48 : ℝ) * L := by
    rw [hRY, Real.log_rpow hXpos, ← hLdef]
  set W : Finset ℕ := squareWindow Y with hWdef
  set Y14 : ℝ := Y ^ (1 / 4 : ℝ) with hY14def
  have hY14pos : 0 < Y14 := Real.rpow_pos_of_pos hYpos _
  have hY14eq : Y14 = Xc ^ (17 / 96 : ℝ) := by
    rw [hY14def, hY17, ← Real.rpow_mul hXpos.le]
    norm_num
  have hY14ge : (2 * (Np + 2 : ℕ) : ℝ) ≤ Y14 := by
    have h1 : X0 ^ (17 / 96 : ℝ) ≤ Xc ^ (17 / 96 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hXcX0 (by norm_num)
    have h2 : X0 ^ (17 / 96 : ℝ) = (2 * (Np + 2 : ℕ) : ℝ) ^ (17 / 16 : ℝ) := by
      rw [hX0def, ← Real.rpow_natCast ((2 * (Np + 2 : ℕ) : ℝ)) 6,
        ← Real.rpow_mul (by positivity : (0:ℝ) ≤ (2 * (Np + 2 : ℕ) : ℝ))
          ((6 : ℕ) : ℝ) (17 / 96 : ℝ)]
      norm_num
    calc (2 * (Np + 2 : ℕ) : ℝ) = (2 * (Np + 2 : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (2 * (Np + 2 : ℕ) : ℝ) ^ (17 / 16 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ 2 * (Np + 2)) : (1 : ℝ) ≤ (2 * (Np + 2 : ℕ) : ℝ))
            (by norm_num : (1 : ℝ) ≤ 17 / 16)
      _ = X0 ^ (17 / 96 : ℝ) := h2.symm
      _ ≤ Xc ^ (17 / 96 : ℝ) := h1
      _ = Y14 := hY14eq.symm
  have hRY2 : R = Y ^ (1 / 2 : ℝ) := by rw [hRdef, Real.sqrt_eq_rpow]
  have hY14sq : Y14 ^ 2 = R := by
    rw [hY14def, ← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le, hRY2]
    norm_num
  have hRge : (Real.exp 7000 : ℝ) ≤ R := by
    have h1 : (Real.exp 20000 : ℝ) ^ (17 / 48 : ℝ) ≤ Xc ^ (17 / 48 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hXc (by norm_num)
    have h2 : (Real.exp 20000 : ℝ) ^ (17 / 48 : ℝ) = Real.exp (20000 * (17 / 48 : ℝ)) :=
      (Real.exp_mul _ _).symm
    have h3 : (7000 : ℝ) ≤ 20000 * (17 / 48 : ℝ) := by norm_num
    rw [hRY]
    calc (Real.exp 7000 : ℝ) ≤ Real.exp (20000 * (17 / 48 : ℝ)) := Real.exp_le_exp.mpr h3
      _ = (Real.exp 20000 : ℝ) ^ (17 / 48 : ℝ) := h2.symm
      _ ≤ Xc ^ (17 / 48 : ℝ) := h1
  have hY14ge3000 : (Real.exp 3000 : ℝ) ≤ Y14 := by
    have h1 : (Real.exp 20000 : ℝ) ^ (17 / 96 : ℝ) ≤ Xc ^ (17 / 96 : ℝ) :=
      Real.rpow_le_rpow (Real.exp_pos _).le hXc (by norm_num)
    have h2 : (Real.exp 20000 : ℝ) ^ (17 / 96 : ℝ) = Real.exp (20000 * (17 / 96 : ℝ)) :=
      (Real.exp_mul _ _).symm
    have h3 : (3000 : ℝ) ≤ 20000 * (17 / 96 : ℝ) := by norm_num
    rw [hY14eq]
    calc (Real.exp 3000 : ℝ) ≤ Real.exp (20000 * (17 / 96 : ℝ)) := Real.exp_le_exp.mpr h3
      _ = (Real.exp 20000 : ℝ) ^ (17 / 96 : ℝ) := h2.symm
      _ ≤ Xc ^ (17 / 96 : ℝ) := h1
  set P₀ : Finset ℕ := (Task506b.primeWindow Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter
    (fun p => (p : ℝ) ≤ Y14 / 2) with hP₀def
  set z0 : ℝ := Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ) with hz0def
  have hlogY14 : Real.log Y14 = (17 / 96 : ℝ) * L := by
    rw [hY14def, Real.log_rpow hYpos, hY17, Real.log_rpow hXpos, ← hLdef]
    ring
  have h1000 : (1000 : ℝ) * L ≤ Y14 := by
    apply (Real.log_le_log_iff (by positivity) hY14pos).mp
    have hL1000 : Real.log (1000 * L) = Real.log 1000 + Real.log L := by
      rw [Real.log_mul (by norm_num) hLpos.ne']
    rw [hL1000]
    have hlog1000 : Real.log 1000 ≤ 7 := by
      have h2 := Real.exp_one_gt_d9
      have h3 : (27 / 10 : ℝ) ^ (7 : ℕ) ≤ Real.exp 1 ^ (7 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 7
      norm_num at h3
      have h5 : (1000 : ℝ) ≤ Real.exp 7 := by linarith [h3]
      calc Real.log 1000 ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) h5
        _ = 7 := Real.log_exp 7
    nlinarith [hlogY14, hlogL21, hlog1000]
  have h128 : (128 : ℝ) * L ^ 2 ≤ Y14 := by
    apply (Real.log_le_log_iff (by positivity) hY14pos).mp
    have hL128 : Real.log ((128 : ℝ) * L ^ 2) = Real.log 128 + 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    rw [hL128]
    have hlog2lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      have h := Real.exp_one_gt_two
      linarith
    have hlog128 : Real.log 128 < 7 := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
      push_cast
      nlinarith [hlog2lt1]
    nlinarith [hlogY14, hlogL21, hlog128]
  have h384 : (384 : ℝ) * L ^ 2 ≤ R := by
    apply (Real.log_le_log_iff (by positivity) hRpos).mp
    have hlogR384 : Real.log ((384 : ℝ) * L ^ 2) = Real.log 384 + 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    rw [hlogR384, hRYL]
    have hlog2lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      have h := Real.exp_one_gt_two
      linarith
    have hlog384 : Real.log 384 < 9 := by
      rw [show (384 : ℝ) = 2 ^ (8 : ℕ) * 3 / 2 by norm_num]
      rw [Real.log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_mul (by positivity) (by norm_num : (3 : ℝ) ≠ 0), Real.log_pow]
      push_cast
      have hlog3 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
        have h2 := Real.exp_one_gt_d9
        have h3 : (27 / 10 : ℝ) ^ (2 : ℕ) ≤ Real.exp 1 ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have h4 : Real.exp 1 ^ (2 : ℕ) = Real.exp 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h4] at h3
        linarith [h3]
      nlinarith [hlog2lt1, hlog3]
    nlinarith [hRYL, hlogL21, hlog384]
  have hY14L1 : (1 : ℝ) ≤ Y14 := by
    have h := hY14ge3000
    have h1 : (1 : ℝ) ≤ Real.exp 3000 := by
      linarith [Real.add_one_le_exp (3000 : ℝ), Real.exp_pos 3000]
    linarith [h1, h]
  have hSqY14 : Y14 ≤ R / (128 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 128 * L ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left h128 hY14pos.le, hY14sq]
  have hzdef : z0 = Y14 / L ^ 3 := by
    rw [hz0def]
    have h1 : Task506b.z0 Xc (3 / 2 : ℝ) (1 / 4 : ℝ) =
        (Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ)) ^ (1 / 4 : ℝ) *
          (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-2 : ℤ) := rfl
    rw [h1, show Xc ^ (7 / 12 + 1 / 4 / 2 : ℝ) = Y from rfl, ← hY14def, ← hLdef]
    rw [zpow_neg, zpow_ofNat]
    have hL32 : (L ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = L ^ 3 := by
      rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hLpos.le]
      have h23 : ((3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h23, Real.rpow_natCast]
    rw [hL32, div_eq_mul_inv]
  have hz0 : z0 ≤ Y14 / (8 * L) := by
    rw [hzdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8L : (8 : ℝ) * L ≤ L ^ 3 := by nlinarith [h512]
    nlinarith [hY14pos, h8L]
  have hP₀sub : (Finset.Icc ⌈z0⌉₊ ⌊Y14 / 2⌋₊).filter Nat.Prime ⊆
      P₀ := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hp_mem, hpprime⟩ := hp
    rw [Finset.mem_Icc] at hp_mem
    obtain ⟨hp1, hp2⟩ := hp_mem
    have hpz : z0 ≤ (p : ℝ) := (Nat.ceil_le).mp hp1
    have hp_le : (p : ℝ) ≤ Y14 / 2 := by
      have h1 := Nat.floor_le (div_nonneg hY14pos.le (by norm_num : (0 : ℝ) ≤ 2))
      have h2 : (p : ℝ) ≤ ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hp2
      linarith
    have hpY14 : (p : ℝ) < Y14 := by nlinarith [hp_le, hY14pos]
    have hY14fl : ⌊Y14 / 2⌋₊ ≤ ⌊Y14⌋₊ := Nat.floor_mono (by nlinarith [hY14pos])
    have hp_range : p < ⌊Y14⌋₊ + 1 := Nat.lt_succ_of_le (hp2.trans hY14fl)
    refine ⟨?_, hp_le⟩
    rw [Task506b.primeWindow, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp_range, hpprime, hpz, hpY14⟩
  have h1000' : (1000 : ℝ) ≤ Y14 / L := by
    rw [le_div_iff₀ hLpos]
    nlinarith [h1000]
  have hpii : (16 / 17 : ℝ) * (Y14 / L) ≤ (Nat.primeCounting ⌊Y14 / 2⌋₊ : ℝ) := by
    have hge2 : (2 : ℕ) ≤ ⌊Y14 / 2⌋₊ :=
      Nat.le_floor (show (2 : ℝ) ≤ Y14 / 2 by
        have h9 := Real.exp_one_gt_two
        have h10 : (4 : ℝ) ≤ Real.exp 3000 := by
          have h11 : Real.exp 1 ^ (3000 : ℕ) = Real.exp 3000 := by
            rw [← Real.exp_nat_mul]
            norm_num
          have h12 : (2 : ℝ) ^ (3000 : ℕ) ≤ Real.exp 1 ^ (3000 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) h9.le 3000
          have h13 : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (3000 : ℕ) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 3000)
          norm_num at h13
          have h14 := h13.trans h12
          rwa [h11] at h14
        nlinarith [hY14ge3000, h10])
    have hlogt_pos : 0 < Real.log ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by
      have h3 : (1 : ℕ) < ⌊Y14 / 2⌋₊ :=
        lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hge2
      exact Real.log_pos (by exact_mod_cast h3)
    have hlogt_le : Real.log ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤ (17 / 96 : ℝ) * L := by
      have h1 : ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤ Y14 / 2 := Nat.floor_le
        (div_nonneg hY14pos.le (by norm_num : (0 : ℝ) ≤ 2))
      have htp1 : (0 : ℝ) < ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by
        have h3 : (0 : ℕ) < ⌊Y14 / 2⌋₊ :=
          lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hge2
        exact_mod_cast h3
      have h3 : Real.log ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤ Real.log (Y14 / 2) :=
        Real.log_le_log htp1 h1
      have h4 : Real.log (Y14 / 2) ≤ (17 / 96 : ℝ) * L := by
        rw [Real.log_div hY14pos.ne' (by norm_num), hlogY14]
        have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      exact h3.trans h4
    have ht_lb : Y14 / 3 ≤ ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Y14 / 2)
      nlinarith [hY14ge3000]
    have htp1_le : ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) + 1 ≤ Y14 := by
      have h1 : ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤ Y14 / 2 := Nat.floor_le
        (div_nonneg hY14pos.le (by norm_num : (0 : ℝ) ≤ 2))
      nlinarith [hY14pos]
    have hnum : Y14 / 6 ≤
        (⌊Y14 / 2⌋₊ : ℕ) * Real.log 2 - Real.log (((⌊Y14 / 2⌋₊ : ℕ) : ℝ) + 1) := by
      have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        nlinarith
      have h1 : (2 / 3 : ℝ) * ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤
          (⌊Y14 / 2⌋₊ : ℕ) * Real.log 2 := by
        have h1' := mul_le_mul_of_nonneg_right hlog2
          (by positivity : (0:ℝ) ≤ ((⌊Y14 / 2⌋₊ : ℕ) : ℝ))
        rwa [mul_comm (Real.log 2) ((⌊Y14 / 2⌋₊ : ℕ) : ℝ)] at h1'
      have h2 : Real.log (((⌊Y14 / 2⌋₊ : ℕ) : ℝ) + 1) ≤ (17 / 96 : ℝ) * L := by
        have h3 : Real.log (((⌊Y14 / 2⌋₊ : ℕ) : ℝ) + 1) ≤ Real.log Y14 :=
          Real.log_le_log (by positivity) htp1_le
        rwa [hlogY14] at h3
      have h6 : (2 / 9 : ℝ) * Y14 ≤ (2 / 3 : ℝ) * ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by
        nlinarith [ht_lb]
      have h7 : (17 / 96 : ℝ) * L ≤ Y14 / 18 := by
        nlinarith [h1000', hLpos, hY14pos]
      nlinarith [h1, h2, h6, h7]
    have hpi := Chebyshev.pi_ge ⌊Y14 / 2⌋₊
    have h4 : (Y14 / 6) / Real.log ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) ≤
        (Nat.primeCounting ⌊Y14 / 2⌋₊ : ℝ) :=
      (div_le_div_of_nonneg_right hnum hlogt_pos.le).trans hpi
    have h7 : (Y14 / 6) / ((17 / 96 : ℝ) * L) ≤
        (Y14 / 6) / Real.log ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_left (div_nonneg hY14pos.le (by norm_num : (0 : ℝ) ≤ 6))
        hlogt_pos hlogt_le
    have h8 : (Y14 / 6) / ((17 / 96 : ℝ) * L) = (16 / 17 : ℝ) * (Y14 / L) := by
      field_simp
      ring
    rw [h8] at h7
    linarith [h7, h4]
  have hcardIcc : ((Finset.Icc ⌈z0⌉₊ ⌊Y14 / 2⌋₊).filter Nat.Prime).card =
      Nat.primeCounting ⌊Y14 / 2⌋₊ - Nat.primeCounting' ⌈z0⌉₊ := by
    have hz0Y : z0 ≤ Y14 / 2 := by
      rw [hzdef, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2L3 : (2 : ℝ) ≤ L ^ 3 := by nlinarith [h512]
      exact mul_le_mul_of_nonneg_left h2L3 hY14pos.le
    have hceil : ⌈z0⌉₊ ≤ ⌊Y14 / 2⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      have h1 := Nat.lt_floor_add_one (Y14 / 2)
      have h2 : ((⌊Y14 / 2⌋₊ : ℕ) : ℝ) + 1 = ((⌊Y14 / 2⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h2] at h1
      linarith [hz0Y, h1]
    rw [icc_eq_ico_succ_wq3k7, filter_prime_count_sub_wq3k7 hceil]
    rfl
  have h1c : Y14 / (4 * L) ≤ (16 / 17 : ℝ) * (Y14 / L) := by
    rw [show (Y14 / (4 * L) : ℝ) = 1 / 4 * (Y14 / L) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 16 / 17)
      (div_nonneg hY14pos.le hLpos.le)
  have hP₀card : (1 / 2 : ℝ) * (Y14 / L) ≤ ((P₀).card : ℝ) := by
    have hz0pos : (0 : ℝ) ≤ z0 := by rw [hzdef]; positivity
    have h1a : (⌈z0⌉₊ : ℝ) ≤ z0 + 1 :=
      (Nat.ceil_lt_add_one hz0pos).le
    have h1b : z0 + 1 ≤ Y14 / (4 * L) := by
      have h15 : (1 : ℝ) ≤ Y14 / (8 * L) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [h1000]
      have h3 : Y14 / (8 * L) + Y14 / (8 * L) = Y14 / (4 * L) := by
        field_simp
        ring
      linarith [hz0, h15, h3]
    have h3 : ⌈z0⌉₊ ≤ Nat.primeCounting ⌊Y14 / 2⌋₊ := by
      have hxb : (⌈z0⌉₊ : ℝ) ≤ (16 / 17 : ℝ) * (Y14 / L) := by
        linarith [h1a, h1b, h1c]
      exact_mod_cast hxb.trans hpii
    have hsub : Nat.primeCounting' ⌈z0⌉₊ ≤ Nat.primeCounting ⌊Y14 / 2⌋₊ :=
      le_trans (Nat.count_le Nat.Prime) h3
    have h4 : (1 / 2 : ℝ) * (Y14 / L) ≤ (Nat.primeCounting ⌊Y14 / 2⌋₊ : ℝ) -
        (Nat.primeCounting' ⌈z0⌉₊ : ℝ) := by
      have hcount_nat : Nat.primeCounting' ⌈z0⌉₊ ≤ ⌈z0⌉₊ := Nat.count_le Nat.Prime
      have hcount_le_real : (Nat.primeCounting' ⌈z0⌉₊ : ℝ) ≤ z0 + 1 := by
        have h1 : (Nat.primeCounting' ⌈z0⌉₊ : ℝ) ≤ (⌈z0⌉₊ : ℝ) := by exact_mod_cast hcount_nat
        linarith [h1a]
      have h5a : (1 / 2 : ℝ) * (Y14 / L) + (z0 + 1) ≤ (16 / 17 : ℝ) * (Y14 / L) := by
        have h2 : (1 / 2 : ℝ) * (Y14 / L) + Y14 / (4 * L) = (3 / 4 : ℝ) * (Y14 / L) := by
          field_simp
          ring
        have h3 : (3 / 4 : ℝ) * (Y14 / L) ≤ (16 / 17 : ℝ) * (Y14 / L) :=
          mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 16 / 17)
            (div_nonneg hY14pos.le hLpos.le)
        linarith [h1b, h2, h3]
      linarith [hpii, hcount_le_real, h5a]
    have hcard : ((Finset.Icc ⌈z0⌉₊ ⌊Y14 / 2⌋₊).filter Nat.Prime).card =
        Nat.primeCounting ⌊Y14 / 2⌋₊ - Nat.primeCounting' ⌈z0⌉₊ := hcardIcc
    have h5 : ((P₀).card : ℝ) ≥
        (((Finset.Icc ⌈z0⌉₊ ⌊Y14 / 2⌋₊).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hP₀sub
    calc (1 / 2 : ℝ) * (Y14 / L)
        ≤ (Nat.primeCounting ⌊Y14 / 2⌋₊ : ℝ) -
            (Nat.primeCounting' ⌈z0⌉₊ : ℝ) := h4
      _ = (((Finset.Icc ⌈z0⌉₊ ⌊Y14 / 2⌋₊).filter Nat.Prime).card : ℝ) := by
          rw [hcard, Nat.cast_sub hsub]
      _ ≤ ((P₀).card : ℝ) := h5
  have hS : (1 / L : ℝ) ≤ ∑ p ∈ P₀, (1 / (p : ℝ)) := by
    have h1 : ∀ p ∈ P₀, (2 / Y14 : ℝ) ≤ 1 / (p : ℝ) := by
      intro p hp
      rw [hP₀def, Finset.mem_filter] at hp
      have hpprime : p.Prime := by
        rw [Task506b.primeWindow, Finset.mem_filter, Finset.mem_range] at hp
        exact hp.1.2.1
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      have hp_le : (p : ℝ) ≤ Y14 / 2 := hp.2
      rw [div_le_div_iff₀ (by positivity) hppos]
      nlinarith [hp_le, hY14pos]
    have hsum1 : P₀.card * (2 / Y14 : ℝ) ≤ ∑ p ∈ P₀, (1 / (p : ℝ)) := by
      have h2 : ∑ p ∈ P₀, (2 / Y14 : ℝ) ≤ ∑ p ∈ P₀, (1 / (p : ℝ)) :=
        Finset.sum_le_sum (fun p hp => h1 p hp)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have h2 : P₀.card * (2 / Y14 : ℝ) ≥ (1 / 2 * (Y14 / L)) * (2 / Y14 : ℝ) :=
      mul_le_mul_of_nonneg_right hP₀card (by positivity)
    have h3 : (1 / 2 * (Y14 / L)) * (2 / Y14 : ℝ) = 1 / L := by
      field_simp
    linarith [hsum1, h2, h3]
  -- ===== the fibre injection: p ∈ P₀ contributes the primes r ∈ [a, 2a−2], a = ⌈R/(2p)⌉₊ =====
  have hYeqT : Task506b.Y Xc (1 / 4 : ℝ) = Xc ^ (17 / 24 : ℝ) := by
    show Xc ^ (7 / 12 + (1 / 4 : ℝ) / 2 : ℝ) = Xc ^ (17 / 24 : ℝ)
    congr 1
    norm_num
  have hsqrtT : Real.sqrt (Task506b.Y Xc (1 / 4 : ℝ)) = R := by
    rw [hYeqT, ← hY17, hRdef]
  have hY14T : (Task506b.Y Xc (1 / 4 : ℝ)) ^ (1 / 4 : ℝ) = Y14 := by
    rw [hYeqT, ← Real.rpow_mul hXpos.le,
      show (17 / 24 : ℝ) * (1 / 4 : ℝ) = 17 / 96 by norm_num, ← hY14eq]
  have hP₀mem : ∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ Y14 / 2 ∧ z0 ≤ (p : ℝ) ∧ (p : ℝ) < Y14 := by
    intro p hp
    rw [hP₀def, Finset.mem_filter] at hp
    obtain ⟨hpw, hpY14⟩ := hp
    have hpwraw : p ∈ Task506b.primeWindow Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := hpw
    rw [Task506b.primeWindow, Finset.mem_filter, Finset.mem_range] at hpwraw
    obtain ⟨_, hpprime, hz0p, hpY14'⟩ := hpwraw
    exact ⟨hpprime, hpY14, hz0p, by rwa [hY14T] at hpY14'⟩
  have hsemi_sub_W : Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) ⊆ W := by
    intro q hq
    rw [Task506b.semiprimes, Finset.mem_filter, Finset.mem_range, hsqrtT] at hq
    obtain ⟨hqrange, hqlo, hqhi, _⟩ := hq
    rw [hWdef]
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range, ← hRdef]
    exact ⟨hqrange, hqlo, hqhi⟩
  have hmem_semi : ∀ p ∈ P₀, ∀ r ∈
      (Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime,
      p * r ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := by
    intro p hp r hr
    obtain ⟨hpprime, hpY14, _, _⟩ := hP₀mem p hp
    rw [Finset.mem_filter] at hr
    obtain ⟨hrIcc, hrprime⟩ := hr
    obtain ⟨hra1, hr2a⟩ := Finset.mem_Icc.mp hrIcc
    set a : ℕ := ⌈R / (2 * (p : ℝ))⌉₊ with hadef
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have h2pY14 : (2 : ℝ) * (p : ℝ) ≤ Y14 := by linarith [hpY14]
    have hRdiv : R / Y14 = Y14 := by
      rw [div_eq_iff hY14pos.ne', ← hY14sq, pow_two]
    have hRdp : (Y14 : ℝ) ≤ R / (2 * (p : ℝ)) := by
      rw [← hRdiv]
      exact div_le_div_of_nonneg_left hRpos.le (mul_pos (by norm_num) hp0) h2pY14
    have hpa : R / (2 * (p : ℝ)) ≤ (a : ℝ) := Nat.le_ceil _
    have hpa' : (a : ℝ) < R / (2 * (p : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hRpos.le (by positivity))
    have hra1' : (a : ℝ) ≤ (r : ℝ) := by exact_mod_cast hra1
    have hrY14 : (Y14 : ℝ) ≤ (r : ℝ) := by linarith [hRdp, hpa, hra1']
    have hr_le : (r : ℝ) ≤ 2 * (a : ℝ) - 2 := by
      have h1 : r ≤ 2 * a - 2 := hr2a
      have ha1 : 1 ≤ a := by
        have h1' : (1 : ℝ) ≤ (a : ℝ) := by linarith [hRdp, hpa, hY14pos]
        exact_mod_cast h1'
      have h2 : ((2 * a - 2 : ℕ) : ℝ) = 2 * (a : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * a)]
        push_cast
        ring
      calc (r : ℝ) ≤ ((2 * a - 2 : ℕ) : ℝ) := by exact_mod_cast h1
        _ = 2 * (a : ℝ) - 2 := h2
    have hqlo : R / 2 ≤ (p : ℝ) * (r : ℝ) := by
      have hpa2 : R ≤ 2 * (p : ℝ) * (a : ℝ) := by
        have h := hpa
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (p : ℝ))] at h
        linarith [h, hp0]
      have hpr : (p : ℝ) * (a : ℝ) ≤ (p : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hra1' hp0.le
      linarith [hpa2, hpr]
    have hpa3 : (a : ℝ) * (2 * (p : ℝ)) < R + 2 * (p : ℝ) := by
      have h := hpa'
      have h2 : (a : ℝ) * (2 * (p : ℝ)) < (R / (2 * (p : ℝ)) + 1) * (2 * (p : ℝ)) :=
        mul_lt_mul_of_pos_right h (by positivity)
      have h3 : (R / (2 * (p : ℝ)) + 1) * (2 * (p : ℝ)) = R + 2 * (p : ℝ) := by
        field_simp
      linarith [h2, h3]
    have hqhi : (p : ℝ) * (r : ℝ) < R := by
      have hpr : (p : ℝ) * (r : ℝ) ≤ (p : ℝ) * (2 * (a : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hr_le hp0.le
      linarith [hpa3, hpr]
    have hple : p ≤ r := by
      have h1 : (p : ℝ) < (r : ℝ) := by
        have h2 : (p : ℝ) ≤ Y14 / 2 := hpY14
        linarith [h2, hrY14, hY14pos]
      have h1' : (p : ℝ) ≤ (r : ℝ) := le_of_lt h1
      exact_mod_cast h1'
    have hpw : p ∈ Task506b.primeWindow Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := by
      rw [hP₀def, Finset.mem_filter] at hp
      exact hp.1
    have hqR : p * r < ⌊R⌋₊ + 1 := by
      have h1 : ((p * r : ℕ) : ℝ) < R := by
        rw [Nat.cast_mul]
        exact hqhi
      have h2 : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
      have h3 : ((p * r : ℕ) : ℝ) < ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
        have h4 : ((⌊R⌋₊ + 1 : ℕ) : ℝ) = (⌊R⌋₊ : ℝ) + 1 := by push_cast; ring
        rw [h4]
        linarith
      exact_mod_cast h3
    rw [Task506b.semiprimes]
    simp only [Finset.mem_filter, Finset.mem_range, hsqrtT]
    refine ⟨hqR, ?_, ?_, p, hpw, r, hrprime, hple, rfl⟩
    · rw [Nat.cast_mul]
      exact hqlo
    · rw [Nat.cast_mul]
      exact hqhi
  -- ===== the fibres are disjoint across p =====
  have hdisj : (↑P₀ : Set ℕ).PairwiseDisjoint (fun p =>
      ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
        (fun r => p * r)) := by
    intro p hp p' hp' hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    rw [Finset.mem_image] at hq hq'
    obtain ⟨r₁, hr₁, hpq₁⟩ := hq
    obtain ⟨r₂, hr₂, hpq₂⟩ := hq'
    have hpr : p * r₁ = p' * r₂ := hpq₁.trans hpq₂.symm
    rw [Finset.mem_filter] at hr₁ hr₂
    obtain ⟨hr₁I, r₁prime⟩ := hr₁
    obtain ⟨hr₂I, _⟩ := hr₂
    rw [Finset.mem_Icc] at hr₁I hr₂I
    obtain ⟨hr₁a, -⟩ := hr₁I
    obtain ⟨hr₂a, -⟩ := hr₂I
    obtain ⟨hpprime, hpY14, _, _⟩ := hP₀mem p hp
    obtain ⟨hp'prime, hp'Y14, _, _⟩ := hP₀mem p' hp'
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have hp'0 : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'prime.pos
    have h2pY14 : (2 : ℝ) * (p : ℝ) ≤ Y14 := by linarith [hpY14]
    have h2p'Y14 : (2 : ℝ) * (p' : ℝ) ≤ Y14 := by linarith [hp'Y14]
    have hRdiv : R / Y14 = Y14 := by
      rw [div_eq_iff hY14pos.ne', ← hY14sq, pow_two]
    have hRdp : (Y14 : ℝ) ≤ R / (2 * (p : ℝ)) := by
      rw [← hRdiv]
      exact div_le_div_of_nonneg_left hRpos.le (mul_pos (by norm_num) hp0) h2pY14
    have hRdp' : (Y14 : ℝ) ≤ R / (2 * (p' : ℝ)) := by
      rw [← hRdiv]
      exact div_le_div_of_nonneg_left hRpos.le (mul_pos (by norm_num) hp'0) h2p'Y14
    have hr₁Y14 : (Y14 : ℝ) ≤ (r₁ : ℝ) := by
      have h1 : (⌈R / (2 * (p : ℝ))⌉₊ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁a
      have h2 : R / (2 * (p : ℝ)) ≤ (⌈R / (2 * (p : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      linarith [hRdp]
    have hpd : p ∣ p' * r₂ := ⟨r₁, hpr.symm⟩
    rcases (Nat.Prime.dvd_mul hpprime).mp hpd with hpp' | hp_r2
    · have hd := (Nat.dvd_prime hp'prime).mp hpp'
      rcases hd with h1 | h1
      · exact hpprime.ne_one h1
      · exact hne h1
    · obtain ⟨s, hs⟩ := hp_r2
      have hA : p * r₁ = p' * (p * s) := by rw [← hs]; exact hpr
      have hB : p' * (p * s) = p * (p' * s) := by ring
      rw [hB] at hA
      have hC : r₁ = p' * s := Nat.mul_left_cancel hpprime.pos hA
      have hSD : s ∣ r₁ := ⟨p', by rw [mul_comm]; exact hC⟩
      rcases (Nat.dvd_prime r₁prime).mp hSD with hS1 | hS2
      · rw [hS1, mul_one] at hC
        have hcontra : (r₁ : ℝ) = (p' : ℝ) := by exact_mod_cast hC
        linarith [hr₁Y14, hp'Y14]
      · rw [hS2] at hC
        have hr₁pos : 0 < r₁ := r₁prime.pos
        have h5 : r₁ * 1 = r₁ * p' := by
          calc r₁ * 1 = r₁ := mul_one _
            _ = p' * r₁ := hC
            _ = r₁ * p' := mul_comm _ _
        have h6 : (1 : ℕ) = p' := Nat.mul_left_cancel hr₁pos h5
        exact hp'prime.ne_one h6.symm
  -- ===== the sub-fibre union of semiprimes covers a large set =====
  have hsub : Finset.biUnion P₀ (fun p =>
      ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
        (fun r => p * r)) ⊆ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, hpq⟩ := hq
    rw [← hpq]
    exact hmem_semi p hp r hr
  have hcard_bi : (Finset.biUnion P₀ (fun p =>
      ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
        (fun r => p * r))).card =
      ∑ p ∈ P₀, (((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
        (fun r => p * r)).card :=
    Finset.card_biUnion hdisj
  have hcardle : (Finset.biUnion P₀ (fun p =>
      ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
        (fun r => p * r))).card ≤ (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card :=
    Finset.card_le_card hsub
  -- ===== the lower bound on each fibre, via the PNT primes-in-interval estimate =====
  have hGp_lb : ∀ p ∈ P₀,
      (R / (24 * (p : ℝ) * L)) ≤
        (((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).card : ℝ) := by
    intro p hp
    obtain ⟨hpprime, hpY14, _, _⟩ := hP₀mem p hp
    set a : ℕ := ⌈R / (2 * (p : ℝ))⌉₊ with hadef
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have h2pY14 : (2 : ℝ) * (p : ℝ) ≤ Y14 := by linarith [hpY14]
    have hRdiv : R / Y14 = Y14 := by
      rw [div_eq_iff hY14pos.ne', ← hY14sq, pow_two]
    have hRdp : (Y14 : ℝ) ≤ R / (2 * (p : ℝ)) := by
      rw [← hRdiv]
      exact div_le_div_of_nonneg_left hRpos.le (mul_pos (by norm_num) hp0) h2pY14
    have hpa : R / (2 * (p : ℝ)) ≤ (a : ℝ) := Nat.le_ceil _
    have hpa' : (a : ℝ) < R / (2 * (p : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hRpos.le (by positivity))
    have haY14 : (Y14 : ℝ) ≤ (a : ℝ) := by linarith [hRdp, hpa]
    have ha1 : 1 ≤ a := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) := by linarith [hY14L1, haY14]
      exact_mod_cast h1
    have ha2 : 2 ≤ a := by
      have h1 : (2 : ℝ) ≤ (a : ℝ) := by
        have h2 : (2 : ℝ) ≤ Y14 := by linarith [hY14ge3000]
        linarith [haY14]
      exact_mod_cast h1
    have ha2' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have haNp : Np + 2 ≤ a := by
      have h1 : ((Np + 2 : ℕ) : ℝ) ≤ Y14 := by
        have h := hY14ge
        have h2 : ((Np + 2 : ℕ) : ℝ) ≤ (2 : ℝ) * ((Np + 2 : ℕ) : ℝ) := by
          have hnn : (0 : ℝ) ≤ ((Np + 2 : ℕ) : ℝ) := by positivity
          linarith
        linarith [h, h2]
      have h3 : ((Np + 2 : ℕ) : ℝ) ≤ (a : ℝ) := le_trans h1 haY14
      exact_mod_cast h3
    have hcard : (((Finset.Icc a (2 * a - 2)).filter Nat.Prime).card : ℝ)
        = (Nat.primeCounting (2 * (a - 1)) : ℝ) - (Nat.primeCounting (a - 1) : ℝ) := by
      have heq : Finset.Icc a (2 * a - 2) = Finset.Ico a (2 * a - 1) := by
        rw [icc_eq_ico_succ_wq3k7]
        congr 1
        omega
      have h2a' : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
      have hcast1 : Nat.primeCounting (2 * (a - 1)) = Nat.count Nat.Prime (2 * a - 1) := by
        rw [Nat.primeCounting_eq_primeCounting'_succ, h2a']
        rfl
      have hcast2 : Nat.primeCounting (a - 1) = Nat.count Nat.Prime a := by
        rw [Nat.primeCounting_eq_primeCounting'_succ, show a - 1 + 1 = a from by omega]
        rfl
      have hcp : ((Finset.Icc a (2 * a - 2)).filter Nat.Prime).card
          = Nat.primeCounting (2 * (a - 1)) - Nat.primeCounting (a - 1) := by
        rw [heq, filter_prime_count_sub_wq3k7 (n := a) (m := 2 * a - 1) (by omega),
          hcast1, hcast2]
      rw [hcp, Nat.cast_sub (Nat.monotone_primeCounting (by omega : a - 1 ≤ 2 * (a - 1)))]
    have hcast_a : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub ha1, Nat.cast_one]
    have hNp' := hNp (a - 1) (by omega : Np ≤ a - 1)
    have hlog_le : Real.log (2 * ((a - 1 : ℕ) : ℝ)) ≤ (17 / 48 : ℝ) * L := by
      have h4 : (a : ℝ) ≤ R / 4 + 1 := by
        have h5 : R / (2 * (p : ℝ)) ≤ R / 4 := by
          apply div_le_div_of_nonneg_left hRpos.le (by norm_num : (0:ℝ) < 4)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
          linarith
        linarith [hpa]
      have h1 : (2 : ℝ) * ((a - 1 : ℕ) : ℝ) ≤ R / 2 := by
        rw [hcast_a]
        linarith [h4]
      have hpos : (0 : ℝ) < 2 * ((a - 1 : ℕ) : ℝ) := by
        rw [hcast_a]
        linarith [ha2']
      have h1' : Real.log (2 * ((a - 1 : ℕ) : ℝ)) ≤ Real.log (R / 2) := Real.log_le_log hpos h1
      have h2' : Real.log (R / 2) ≤ Real.log R :=
        Real.log_le_log (by positivity) (by linarith [hRpos])
      rw [hRYL] at h2'
      exact h1'.trans h2'
    have hlogpos : (0 : ℝ) < Real.log (2 * ((a - 1 : ℕ) : ℝ)) := by
      apply Real.log_pos
      rw [hcast_a]
      linarith [ha2']
    have ha1' : (R / (3 * (p : ℝ))) ≤ ((a - 1 : ℕ) : ℝ) := by
      rw [hcast_a]
      have hpa2 : R ≤ 2 * (p : ℝ) * (a : ℝ) := by
        have h := hpa
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * (p : ℝ))] at h
        linarith [h, hp0]
      have h6 : (6 : ℝ) * (p : ℝ) ≤ R := by
        have h7 : (6 : ℝ) * (p : ℝ) ≤ 3 * Y14 := by linarith [hpY14]
        have h8 : (3 : ℝ) * Y14 ≤ R := by
          have h3 : (3 : ℝ) ≤ Y14 := by
            have h10 := Real.add_one_le_exp (3000 : ℝ)
            linarith [h10, Real.exp_pos 3000, hY14ge3000]
          have h10 : (3 : ℝ) * Y14 ≤ Y14 * Y14 := by nlinarith [h3, hY14pos]
          have h11 : Y14 * Y14 = R := by rw [← pow_two]; exact hY14sq
          linarith [h10, h11]
        linarith
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 3 * (p : ℝ))]
      linarith [hpa2, h6]
    have hlb2 : (R / (3 * (p : ℝ))) / (8 * ((17 / 48 : ℝ) * L)) ≤
        ((a - 1 : ℕ) : ℝ) / (8 * Real.log (2 * ((a - 1 : ℕ) : ℝ))) := by
      have hstep1 : (R / (3 * (p : ℝ))) / (8 * ((17 / 48 : ℝ) * L)) ≤
          ((a - 1 : ℕ) : ℝ) / (8 * ((17 / 48 : ℝ) * L)) :=
        div_le_div_of_nonneg_right ha1' (by positivity)
      have hstep2 : ((a - 1 : ℕ) : ℝ) / (8 * ((17 / 48 : ℝ) * L)) ≤
          ((a - 1 : ℕ) : ℝ) / (8 * Real.log (2 * ((a - 1 : ℕ) : ℝ))) := by
        apply div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by norm_num : (0:ℝ) < 8) hlogpos)
        exact mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0:ℝ) ≤ 8)
      linarith [hstep1, hstep2]
    have hfinal : R / (24 * (p : ℝ) * L) ≤
        (R / (3 * (p : ℝ))) / (8 * ((17 / 48 : ℝ) * L)) := by
      rw [div_div, div_le_div_iff₀ (by positivity : (0:ℝ) < 24 * (p : ℝ) * L)
        (by positivity : (0:ℝ) < (3 * (p : ℝ)) * (8 * ((17 / 48 : ℝ) * L)))]
      have harg : (3 * (p : ℝ)) * (8 * ((17 / 48 : ℝ) * L)) = (17 / 2) * (p : ℝ) * L := by ring
      rw [harg]
      have hRPL : (0:ℝ) ≤ R * (p : ℝ) * L := by positivity
      linarith [hRPL]
    rw [hcard]
    calc R / (24 * (p : ℝ) * L)
        ≤ (R / (3 * (p : ℝ))) / (8 * ((17 / 48 : ℝ) * L)) := hfinal
      _ ≤ ((a - 1 : ℕ) : ℝ) / (8 * Real.log (2 * ((a - 1 : ℕ) : ℝ))) := hlb2
      _ ≤ (Nat.primeCounting (2 * (a - 1)) : ℝ) - (Nat.primeCounting (a - 1) : ℝ) := hNp'
  -- ===== semiprimes.card ≥ R/(24 L²) =====
  have hsemi_card : R / (24 * L ^ 2) ≤
      ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card : ℝ) := by
    have hhimg : ∀ p ∈ P₀,
        (((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
          (fun r => p * r)).card =
        ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).card := by
      intro p hp
      exact Finset.card_image_of_injective _ (fun r₁ r₂ h =>
        Nat.mul_left_cancel ((hP₀mem p hp).1.pos) h)
    have h3 : (∑ p ∈ P₀,
          (((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).card : ℝ)) ≤
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card : ℝ) := by
      rw [← Nat.cast_sum]
      have h4 : (∑ p ∈ P₀,
            ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).card) =
          (Finset.biUnion P₀ (fun p =>
            ((Finset.Icc ⌈R / (2 * (p : ℝ))⌉₊ (2 * ⌈R / (2 * (p : ℝ))⌉₊ - 2)).filter Nat.Prime).image
              (fun r => p * r))).card := by
        rw [hcard_bi]
        exact Finset.sum_congr rfl (fun p hp => (hhimg p hp).symm)
      rw [h4]
      exact_mod_cast hcardle
    have hsum1 : (∑ p ∈ P₀, (R / (24 * (p : ℝ) * L))) ≤
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card : ℝ) :=
      le_trans (Finset.sum_le_sum (fun p hp => hGp_lb p hp)) h3
    have hrw : (∑ p ∈ P₀, (R / (24 * (p : ℝ) * L))) =
        (R / (24 * L)) * ∑ p ∈ P₀, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_mul_div_comm, mul_one]
      congr 1
      ring
    rw [hrw] at hsum1
    have h5 : (R / (24 * L)) * (1 / L) = R / (24 * L ^ 2) := by
      rw [div_mul_div_comm, mul_one]
      congr 1
      ring
    have h6 : (R / (24 * L)) * (1 / L) ≤ (R / (24 * L)) * ∑ p ∈ P₀, (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    rw [h5] at h6
    linarith [h6, hsum1]
  -- ===== the square semiprimes are few: at most ⌊Y14⌋₊ + 1 =====
  have himgsq : (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare ⊆
      Finset.image (fun s => s * s) ((Finset.range (⌊Y14⌋₊ + 1)).filter Nat.Prime) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmsemi, hmsq⟩ := hm
    obtain ⟨s, hs⟩ := hmsq
    rw [Task506b.semiprimes, Finset.mem_filter] at hmsemi
    obtain ⟨_, _, _, p, hpw, r, hrprime, _, hmul⟩ := hmsemi
    have hpwraw : p ∈ Task506b.primeWindow Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := hpw
    have hpprime : p.Prime := by
      rw [Task506b.primeWindow, Finset.mem_filter] at hpwraw
      exact hpwraw.2.1
    have hY14p : (p : ℝ) < Y14 := by
      rw [Task506b.primeWindow, Finset.mem_filter, Finset.mem_range] at hpwraw
      have h5 := hpwraw.2.2.2
      rwa [hY14T] at h5
    have h1 : s * s = p * r := by rw [← hs, hmul]
    have hp_dvd_s : p ∣ s := (hpprime.dvd_mul.mp ⟨r, h1⟩).elim id id
    obtain ⟨t, ht⟩ := hp_dvd_s
    have h2 : p * (p * (t * t)) = p * r := by
      have h3 : (p * t) * (p * t) = p * (p * (t * t)) := by ring
      rw [← h3]
      rw [ht] at h1
      exact h1
    have h4 : p * (t * t) = r := Nat.mul_left_cancel hpprime.pos h2
    have ht1 : t = 1 := by
      have httd : (t * t) ∣ r := ⟨p, h4.symm.trans (mul_comm p (t * t))⟩
      rcases (Nat.dvd_prime hrprime).mp httd with h8 | h8
      · have ht1 : t = 1 := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0] at h8
            norm_num at h8
          · rcases Nat.lt_or_ge t 2 with h2 | h2
            · omega
            · have h4 : 2 * 2 ≤ t * t := Nat.mul_le_mul h2 h2
              omega
        exact ht1
      · have httr : t ∣ r := h8 ▸ ⟨t, rfl⟩
        rcases (Nat.dvd_prime hrprime).mp httr with h9 | h9
        · exact h9
        · have h10 : r * r = r := by
            have h11 : r * r = t * t := by rw [← h9]
            rw [h11]
            exact h8
          have h13 : r * r = r * 1 := by rw [h10, mul_one]
          have h14 : r = 1 := Nat.mul_left_cancel hrprime.pos h13
          exact absurd h14 hrprime.ne_one
    have hs_eq : s = p := by rw [ht, ht1, mul_one]
    have hsY14 : (s : ℝ) < Y14 := by rw [hs_eq]; exact hY14p
    have hslt : s < ⌊Y14⌋₊ + 1 := by
      have h1 : s ≤ ⌊Y14⌋₊ := Nat.le_floor (le_of_lt hsY14)
      omega
    have hsPrime : s.Prime := hs_eq ▸ hpprime
    rw [Finset.mem_image]
    exact ⟨s, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hslt, hsPrime⟩, hs.symm⟩
  have hsquares_real : (((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card : ℝ) ≤
      R / (96 * L ^ 2) := by
    have h6 : (((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card : ℝ) ≤ Y14 + 1 := by
      calc (((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card : ℝ)
          ≤ (Finset.image (fun s => s * s) ((Finset.range (⌊Y14⌋₊ + 1)).filter Nat.Prime)).card := by
            exact_mod_cast Finset.card_le_card himgsq
        _ ≤ ((Finset.range (⌊Y14⌋₊ + 1)).filter Nat.Prime).card := by
            exact_mod_cast Finset.card_image_le
        _ ≤ (Finset.range (⌊Y14⌋₊ + 1)).card := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = ((⌊Y14⌋₊ + 1 : ℕ) : ℝ) := by rw [Finset.card_range]
        _ ≤ Y14 + 1 := by
            have h1 := Nat.floor_le hY14pos.le
            push_cast
            linarith
    have h7 : (1 : ℝ) ≤ R / (384 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 384 * L ^ 2)]
      linarith [h384]
    have h8 : R / (128 * L ^ 2) + R / (384 * L ^ 2) = R / (96 * L ^ 2) := by
      field_simp
      ring
    linarith [hSqY14, h6, h7, h8]
  -- ===== the Dirichlet polynomial of the non-square semiprime indicator =====
  set gfun : ℕ → ℝ := fun m => if IsSquare m then 0 else
    if m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) then 1 else 0 with hgfundef
  have hgfuneq : ∀ m, gfun m = if IsSquare m then (0 : ℝ) else
      if m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) then 1 else 0 := fun _ => rfl
  have hgnn : ∀ m ∈ W, 0 ≤ gfun m := by
    intro m _
    rw [hgfuneq m]
    by_cases hm : IsSquare m
    · rw [if_pos hm]
    · rw [if_neg hm]
      by_cases hm2 : m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)
      · rw [if_pos hm2]
        exact zero_le_one
      · rw [if_neg hm2]
  set G0 : ℝ := ∑ m ∈ W, gfun m with hG0def
  have hG0lb : R / (32 * L ^ 2) ≤ G0 := by
    rw [hG0def]
    have hDecomp : (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter (fun m => ¬IsSquare m) ∪
        (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare =
        Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj' : Disjoint ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter (fun m => ¬IsSquare m))
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare) := by
      rw [Finset.disjoint_left]
      intro m hm hm2
      rw [Finset.mem_filter] at hm hm2
      exact hm.2 hm2.2
    have h7n : ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter (fun m => ¬IsSquare m)).card
        = (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card -
          ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card := by
      have h8 := Finset.card_union_of_disjoint hdisj'
      rw [hDecomp] at h8
      have hsq_le : ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card ≤
          (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have h1' : ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter (fun m => ¬IsSquare m)).card ≤
        ((W.filter (fun m => ¬IsSquare m ∧ m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ))).card) :=
      Finset.card_le_card (by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        obtain ⟨hmsemi, hmns⟩ := hm
        exact ⟨hsemi_sub_W hmsemi, hmns, hmsemi⟩)
    have hsum_card : (∑ m ∈ W, gfun m) =
        ((W.filter (fun m => ¬IsSquare m ∧ m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ))).card : ℝ) := by
      have h1 : ∀ m ∈ W, gfun m = if (¬IsSquare m ∧ m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ))
          then (1 : ℝ) else 0 := by
        intro m _
        rw [hgfuneq m]
        by_cases hm : IsSquare m
        · rw [if_pos hm, if_neg (fun h => h.1 hm)]
        · rw [if_neg hm]
          by_cases hm2 : m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)
          · rw [if_pos hm2, if_pos ⟨hm, hm2⟩]
          · rw [if_neg hm2, if_neg (fun h => hm2 h.2)]
      rw [Finset.sum_congr rfl h1, Finset.sum_boole]
    rw [hsum_card]
    have hle : (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card -
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card ≤
        ((W.filter (fun m => ¬IsSquare m ∧ m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ))).card) :=
      h7n ▸ h1'
    have hsq_le : ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card ≤
        (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hsubcast : (((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card -
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card : ℕ) : ℝ) =
        (Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card -
          ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card :=
      Nat.cast_sub hsq_le
    have hle' : ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).card : ℝ) -
        ((Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)).filter IsSquare).card ≤
        ((W.filter (fun m => ¬IsSquare m ∧ m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ))).card : ℝ) := by
      rw [← hsubcast]
      exact_mod_cast hle
    have h9 := hsemi_card
    have hsq := hsquares_real
    have hcomb : R / (24 * L ^ 2) - R / (96 * L ^ 2) = R / (32 * L ^ 2) := by
      field_simp
      ring
    linarith [h9, hsq, hle', hcomb]
  have hG0nn : 0 ≤ G0 := by
    rw [hG0def]
    apply Finset.sum_nonneg
    intro m hm
    exact hgnn m hm
  have hce : (fun m => (if IsSquare m then (0 : ℂ) else blockSquareSemiprimeWeight Xc (3 / 2 : ℝ) (1 / 4 : ℝ) m)) =
      (fun m => ((gfun m : ℝ) : ℂ)) := by
    funext m
    rw [hgfuneq m]
    by_cases hm : IsSquare m
    · simp [hm]
    · rw [if_neg hm, if_neg hm]
      by_cases hm2 : m ∈ Task506b.semiprimes Xc (3 / 2 : ℝ) (1 / 4 : ℝ)
      · rw [if_pos hm2]
        unfold blockSquareSemiprimeWeight
        rw [if_pos hm2]
        norm_num
      · rw [if_neg hm2]
        unfold blockSquareSemiprimeWeight
        rw [if_neg hm2]
        norm_num
  have hWchar : ∀ m ∈ W, Real.sqrt Y / 2 ≤ (m : ℝ) ∧ (m : ℝ) < R := by
    intro m hm
    rw [hWdef] at hm
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨hm.2.1, hm.2.2⟩
  set F : ℝ → ℝ := fun t =>
    ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ ^ 2 with hFdef
  have hFcont : Continuous F := by
    have hc : Continuous (fun t : ℝ => logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t) := by
      unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact (hc.norm).pow 2
  have hFi : IntegrableOn F (Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ))) :=
    hFcont.integrableOn_Icc
  have hP64 : (Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ) = L ^ (96 : ℕ) := by
    rw [← hLdef, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 64, ← Real.rpow_mul hLpos.le]
    have h96 : ((3 / 2 : ℝ) * ((64 : ℕ) : ℝ)) = ((96 : ℕ) : ℝ) := by norm_num
    rw [h96, Real.rpow_natCast]
  set δ : ℝ := 1 / (6 * ((17 / 48 : ℝ) * L)) with hδdef
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ L ^ (96 : ℕ) := by
    have h1 : (1 : ℝ) ≤ 6 * ((17 / 48 : ℝ) * L) := by linarith [hLge]
    have h2 : δ ≤ 1 := by
      rw [hδdef, div_le_one (by positivity : (0:ℝ) < 6 * ((17 / 48 : ℝ) * L))]
      exact h1
    have h3 : (1 : ℝ) ≤ L ^ (96 : ℕ) := one_le_pow₀ (by linarith : (1:ℝ) ≤ L)
    linarith
  have hcosbound : ∀ t : ℝ, |t| ≤ δ → ∀ m ∈ W,
      1 / 2 ≤ Real.cos (2 * Real.pi * (Real.log m * t)) := by
    intro t ht m hm
    obtain ⟨hhm_lo, hmR⟩ := hWchar m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith [hRpos]
    have h8a : (8 : ℝ) ≤ Real.exp 7000 := by
      have h := Real.add_one_le_exp (7000 : ℝ)
      linarith [Real.exp_pos 7000]
    have hm1 : 1 ≤ m := by
      have h8 : (4 : ℝ) ≤ (m : ℝ) := by linarith [hhm_lo, hRge, h8a]
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
    have hlogm_nonneg : 0 ≤ Real.log m :=
      Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
    have hlogm_hi : Real.log (m : ℝ) ≤ (17 / 48 : ℝ) * L := by
      have h0 : Real.log (m : ℝ) ≤ Real.log R := Real.log_le_log hm0 (le_of_lt hmR)
      rwa [hRYL] at h0
    have hpi := Real.pi_pos
    have hL0 : (0:ℝ) < (17 / 48 : ℝ) * L := by positivity
    have habs : |2 * Real.pi * (Real.log m * t)| ≤ Real.pi / 3 := by
      have h1 : |Real.log m * t| = Real.log m * |t| := by
        rw [abs_mul, abs_of_nonneg hlogm_nonneg]
      have habs_t : |t| ≤ 1 / (6 * ((17 / 48 : ℝ) * L)) := ht
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2),
        abs_of_nonneg Real.pi_nonneg, h1]
      have h3 : Real.log m * |t| ≤ (17 / 48 : ℝ) * L *
          (1 / (6 * ((17 / 48 : ℝ) * L))) :=
        mul_le_mul hlogm_hi habs_t (abs_nonneg t) hL0.le
      have h6 : (17 / 48 : ℝ) * L * (1 / (6 * ((17 / 48 : ℝ) * L))) = 1 / 6 := by
        field_simp
      rw [h6] at h3
      have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [show (2 : ℝ) * Real.pi * (1 / 6) = Real.pi / 3 by ring] at h7
    exact cos_half_of_abs_le_wq3k7 habs
  have hnorm : ∀ t : ℝ, |t| ≤ δ →
      G0 / 2 ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := by
    intro t ht
    have hre : (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re =
        ∑ m ∈ W, gfun m * Real.cos (2 * Real.pi * (Real.log m * t)) := by
      unfold logPolynomial
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        e_re_wq3k7]
    have h1 : G0 / 2 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := by
      rw [hG0def]
      exact poly_re_lb_wq3k7 W gfun t hgnn (hcosbound t ht)
    have hre0 : 0 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := by
      rw [hre]
      apply Finset.sum_nonneg
      intro m hm
      have hcos := hcosbound t ht m hm
      exact mul_nonneg (hgnn m hm) (by linarith)
    calc G0 / 2 ≤ (logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re := h1
      _ ≤ |(logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t).re| := le_abs_self _
      _ ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := Complex.abs_re_le_norm _
  have hsubIcc' : Set.Icc (-δ) δ ⊆ Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)) := by
    intro t ht
    rw [Set.mem_Icc] at ht
    rw [Set.mem_Icc]
    have h1 : δ ≤ L ^ (96 : ℕ) := hδle
    exact ⟨by linarith [ht.1, h1], by linarith [ht.2, h1]⟩
  have hIntMono : (∫ t in Set.Icc (-δ) δ, F t) ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    apply MeasureTheory.setIntegral_mono_set hFi
    · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    · exact Filter.Eventually.of_forall hsubIcc'
  have hsmall : (2 * δ) * (G0 / 2) ^ 2 ≤ ∫ t in Set.Icc (-δ) δ, F t := by
    rw [show (∫ t in Set.Icc (-δ) δ, F t) = ∫ t in (-δ)..δ, F t from by
      rw [intervalIntegral.integral_of_le (by linarith [hδpos] : (-δ : ℝ) ≤ δ)]
      exact integral_Icc_eq_integral_Ioc]
    have hfi2 : IntervalIntegrable F volume (-δ) δ := hFcont.intervalIntegrable (-δ) δ
    have h5 := intervalIntegral.integral_mono_on (by linarith [hδpos] : (-δ : ℝ) ≤ δ)
      (intervalIntegrable_const (μ := volume) (c := (G0 / 2) ^ 2)) hfi2
      (fun t ht => by
        rw [Set.mem_Icc] at ht
        have htabs : |t| ≤ δ := abs_le.mpr ht
        have h1 : G0 / 2 ≤ ‖logPolynomial W (fun m => ((gfun m : ℝ) : ℂ)) t‖ := hnorm t htabs
        exact pow_le_pow_left₀ (div_nonneg hG0nn (by norm_num : (0:ℝ) ≤ 2)) h1 2)
    have h6 : (∫ t in (-δ)..δ, (fun _ => (G0 / 2) ^ 2) t) = (δ - -δ) * (G0 / 2) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hδsum : δ - (-δ) = 2 * δ := by ring
    rwa [h6, hδsum] at h5
  have hLower : δ * (R / (32 * L ^ 2)) ^ 2 / 2 ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    have h2 : (R / (32 * L ^ 2) / 2) ^ 2 ≤ (G0 / 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [hG0lb, hRpos, hLpos]
    have h3 : (2 * δ) * (R / (32 * L ^ 2) / 2) ^ 2 ≤ (2 * δ) * (G0 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 * δ) * (R / (32 * L ^ 2) / 2) ^ 2 ≤ ∫ t in Set.Icc (-δ) δ, F t :=
      h3.trans hsmall
    have h5 : δ * (R / (32 * L ^ 2)) ^ 2 / 2 =
        2 * δ * (R / (32 * L ^ 2) / 2) ^ 2 := by ring
    rw [h5]
    exact h4.trans hIntMono
  have hLowerFinal : R ^ 2 / (4352 * L ^ 5) ≤
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    have h1 := hLower
    have h2 : δ * (R / (32 * L ^ 2)) ^ 2 / 2 = R ^ 2 / (4352 * L ^ 5) := by
      rw [hδdef]
      field_simp
      ring
    rwa [h2] at h1
  have hAllowed : (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) =
      R ^ 2 / (4 * L ^ 6) := by
    rw [zpow_neg, zpow_ofNat]
    have hY2 : windowY Xc (1 / 4 : ℝ) = R ^ 2 := hR2.symm
    have hP64' : (Real.log Xc ^ (3 / 2 : ℝ)) ^ (4 : ℕ) = L ^ 6 := by
      rw [← hLdef, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hLpos.le]
      have h62 : ((3 / 2 : ℝ) * ((4 : ℕ) : ℝ)) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h62, Real.rpow_natCast]
    rw [hY2, hP64']
    field_simp [hLpos.ne']
  have hLt : (windowY Xc (1 / 4 : ℝ) / 4) * (Real.log Xc ^ (3 / 2 : ℝ)) ^ (-4 : ℤ) <
      R ^ 2 / (4352 * L ^ 5) := by
    rw [hAllowed, div_lt_div_iff₀ (by positivity : (0:ℝ) < 4 * L ^ 6) (by positivity : (0:ℝ) < 4352 * L ^ 5)]
    have h1 : (4352 : ℝ) < 4 * L := by linarith [h20000]
    have h2 : (0:ℝ) < L ^ 5 := by positivity
    have h3 : (4352 : ℝ) * L ^ 5 < 4 * L * L ^ 5 := mul_lt_mul_of_pos_right h1 h2
    have h4 : R ^ 2 * (4352 * L ^ 5) < R ^ 2 * (4 * L * L ^ 5) := mul_lt_mul_of_pos_left h3 (by positivity)
    have h5 : (4 : ℝ) * L * L ^ 5 = 4 * L ^ 6 := by ring
    rwa [h5] at h4
  have hEq : (∫ t in Icc (-((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)))
                  ((Real.log Xc ^ (3 / 2 : ℝ)) ^ (64 : ℕ)),
      ‖logPolynomial W (fun m => (if IsSquare m then (0 : ℂ) else blockSquareSemiprimeWeight Xc (3 / 2 : ℝ) (1 / 4 : ℝ) m)) t‖ ^ 2) =
      ∫ t in Set.Icc (-(L ^ (96 : ℕ))) (L ^ (96 : ℕ)), F t := by
    rw [hP64, hce]
  rw [hEq] at hQX
  exact not_le.mpr (hLt.trans_le hLowerFinal) hQX

end LeanLab.KumchevLiu2007.BlockSplit628

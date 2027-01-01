/-
Split of the sealed short distribution leaf of task3579 into two raw twisted prefix estimates,
one for the principal character and one for nonprincipal characters, together with a finite
weighted partial summation bound. No existing statement is changed.
-/
import LeanLab.task3579.DecompF3579

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem upperRough_zero_of_prime_lt_q9w2 {n : ℕ} {w : ℝ} {r : ℕ}
    (hr : r.Prime) (hrmem : r ∈ n.primeFactors) (hrw : (r : ℝ) < w) :
    upperRough n w = 0 := by
  have hnot : ¬ (∀ p ∈ n.primeFactors, w ≤ (p : ℝ)) := fun hall =>
    absurd (hall r hrmem) (not_le_of_gt hrw)
  unfold upperRough
  by_cases hcond : (∀ p ∈ n.primeFactors, w ≤ (p : ℝ))
  · exact absurd hcond hnot
  · rw [if_neg hcond]

private theorem dvd_div_right_q9w2 {n p r : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hrne : r ≠ p) (hrn : r ∣ n) (hpn : p ∣ n) (_hn : n ≠ 0) : r ∣ n / p := by
  have hn_eq : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  have h := hrn
  rw [hn_eq] at h
  rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h2
  · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h1
    exact absurd hrp hrne
  · exact h2

private theorem upperRawWeight_eq_zero_q9w2 {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) {m r : ℕ}
    (hr : r.Prime) (hrDvd : r ∣ m) (hm0 : m ≠ 0) (hrSm : (r : ℝ) < Y ^ upperC1 ε) :
    upperRawWeight ε Y m = 0 := by
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have h : (0 : ℝ) < (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by norm_num
    linarith
  have hpf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrDvd, hm0⟩
  have hdiv1 : ∀ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
      r ∣ m / p1 ∧ m / p1 ≠ 0 := by
    intro p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    have hp1pf := hp1'.1
    have hp1prime : p1.Prime := (Nat.mem_primeFactors.mp hp1pf).1
    have hp1dvd : p1 ∣ m := (Nat.mem_primeFactors.mp hp1pf).2.1
    have hp1ge : Y ^ upperC1 ε ≤ (p1 : ℝ) := hp1'.2.1
    have hrne : r ≠ p1 := by
      intro hrr
      rw [hrr] at hrSm
      linarith
    have hrdiv : r ∣ m / p1 := dvd_div_right_q9w2 hr hp1prime hrne hrDvd hp1dvd hm0
    have hmnz : m / p1 ≠ 0 := by
      have hle : p1 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp1dvd
      exact (Nat.div_pos hle hp1prime.pos).ne'
    exact ⟨hrdiv, hmnz⟩
  have hdiv2 : ∀ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
      ∀ p2 ∈ (m / p1).primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
        r ∣ (m / p1) / p2 ∧ (m / p1) / p2 ≠ 0 := by
    intro p1 hp1 p2 hp2
    obtain ⟨hrdiv1, hmnz1⟩ := hdiv1 p1 hp1
    have hp2' := Finset.mem_filter.mp hp2
    have hp2pf := hp2'.1
    have hp2prime : p2.Prime := (Nat.mem_primeFactors.mp hp2pf).1
    have hp2dvd : p2 ∣ m / p1 := (Nat.mem_primeFactors.mp hp2pf).2.1
    have hp2ge : Y ^ upperC1 ε ≤ (p2 : ℝ) := hp2'.2.1
    have hrne : r ≠ p2 := by
      intro hrr
      rw [hrr] at hrSm
      linarith
    have hrdiv : r ∣ (m / p1) / p2 :=
      dvd_div_right_q9w2 hr hp2prime hrne hrdiv1 hp2dvd hmnz1
    have hmnz : (m / p1) / p2 ≠ 0 := by
      have hle : p2 ≤ m / p1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hmnz1) hp2dvd
      exact (Nat.div_pos hle hp2prime.pos).ne'
    exact ⟨hrdiv, hmnz⟩
  have hG : upperG ε Y m = 0 := by
    unfold upperG
    exact upperRough_zero_of_prime_lt_q9w2 hr hpf hrSm
  have hH : upperH ε Y m = 0 := by
    unfold upperH
    apply Finset.sum_eq_zero
    intro p1 hp1
    obtain ⟨hrdiv, hmnz⟩ := hdiv1 p1 hp1
    exact upperRough_zero_of_prime_lt_q9w2 hr
      (Nat.mem_primeFactors.mpr ⟨hr, hrdiv, hmnz⟩) hrSm
  have hJ : upperJ ε Y m = 0 := by
    unfold upperJ
    apply Finset.sum_eq_zero
    intro p1 hp1
    apply Finset.sum_eq_zero
    intro p2 hp2
    obtain ⟨hrdiv, hmnz⟩ := hdiv2 p1 hp1 p2 hp2
    exact upperRough_zero_of_prime_lt_q9w2 hr
      (Nat.mem_primeFactors.mpr ⟨hr, hrdiv, hmnz⟩) hrSm
  have hK : upperKept ε Y m = 0 := by
    unfold upperKept
    apply Finset.sum_eq_zero
    intro p1 hp1
    apply Finset.sum_eq_zero
    intro p2 hp2
    apply Finset.sum_eq_zero
    intro p3 hp3
    obtain ⟨hrdiv2, hmnz2⟩ := hdiv2 p1 hp1 p2 hp2
    have hp3' := Finset.mem_filter.mp hp3
    have hp3pf := hp3'.1
    have hp3prime : p3.Prime := (Nat.mem_primeFactors.mp hp3pf).1
    have hp3dvd : p3 ∣ (m / p1) / p2 := (Nat.mem_primeFactors.mp hp3pf).2.1
    have hp3ge : Y ^ upperC1 ε ≤ (p3 : ℝ) := hp3'.2.1
    have hrne : r ≠ p3 := by
      intro hrr
      rw [hrr] at hrSm
      linarith
    have hrdiv : r ∣ (m / p1) / p2 / p3 :=
      dvd_div_right_q9w2 hr hp3prime hrne hrdiv2 hp3dvd hmnz2
    have hmnz : (m / p1) / p2 / p3 ≠ 0 := by
      have hle : p3 ≤ (m / p1) / p2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hmnz2) hp3dvd
      exact (Nat.div_pos hle hp3prime.pos).ne'
    have hrmem : r ∈ ((m / p1) / p2 / p3).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrdiv, hmnz⟩
    have hr3 : (r : ℝ) < (p3 : ℝ) := lt_of_lt_of_le hrSm hp3ge
    have hzero : upperRough ((m / p1) / p2 / p3) (p3 : ℝ) = 0 :=
      upperRough_zero_of_prime_lt_q9w2 hr hrmem hr3
    split_ifs with hcov
    · exact hzero
    · rfl
  unfold upperRawWeight
  rw [hG, hH, hJ, hK]
  ring


/-- LEAF: the principal-character raw prefix estimate. For the raw page 53 weight with the
local density profile D, the centered prefix sum twisted by the principal character is bounded
by a constant times Y over a negative power of log x, uniformly for all moduli at most a power
of log x and all cutoffs up to 2Y. This is one half of the twisted raw prefix input behind the
short distribution condition, and it involves only the raw weight rather than the rescaled
normalized coefficient. -/
theorem leaf_raw_prefix_principal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C0, hC0⟩ := hDpre A hA
  have hc1 : 0 < upperC1 ε := by
    unfold upperC1
    have h : (0 : ℝ) < (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by norm_num
    linarith
  have hθ : 0 < (11 / 20 + ε) * upperC1 ε := by positivity
  have hrθ : 0 < (11 / 20 + ε) * upperC1 ε / (2 * A) :=
    div_pos (mul_pos (by linarith) hc1) (by linarith)
  have hIsLittleO : Asymptotics.IsLittleO Filter.atTop Real.log
      (fun x : ℝ => x ^ ((11 / 20 + ε) * upperC1 ε / (2 * A))) :=
    isLittleO_log_rpow_atTop hrθ
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hIsLittleO.bound one_pos)
  have hxlo : ∀ x : ℝ, max X0 1 ≤ x → Real.log x ≤ x ^ ((11 / 20 + ε) * upperC1 ε / (2 * A)) := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans (le_max_right X0 1) hx
    have hxX : X0 ≤ x := le_trans (le_max_left X0 1) hx
    have h := hX0 x hxX
    rw [one_mul] at h
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : 0 ≤ x := by linarith
    rwa [Real.norm_eq_abs, abs_of_nonneg hlog0, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0 _)] at h
  refine ⟨max C0 (max X0 4), fun x hx q hq hqx χ hχ t ht => ?_⟩
  have hxC0 : C0 ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right X0 4) (le_max_right C0 _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hθlt : (Real.log x) ^ A < x ^ ((11 / 20 + ε) * upperC1 ε) := by
    have hx04 : max X0 4 ≤ x := le_trans (le_max_right C0 (max X0 4)) hx
    have hxX1 : max X0 1 ≤ x :=
      le_trans (max_le_max le_rfl (by norm_num : (1 : ℝ) ≤ 4)) hx04
    have h1 := hxlo x hxX1
    have h2 := Real.rpow_le_rpow hlog0 h1 hA.le
    have hAe : (11 / 20 + ε) * upperC1 ε / (2 * A) * A = (11 / 20 + ε) * upperC1 ε / 2 := by
      field_simp [hA.ne']
    have h2' : (x ^ ((11 / 20 + ε) * upperC1 ε / (2 * A))) ^ A
        = x ^ ((11 / 20 + ε) * upperC1 ε / 2) := by
      rw [← Real.rpow_mul hx0, hAe]
    rw [h2'] at h2
    have h3 : x ^ ((11 / 20 + ε) * upperC1 ε / 2) < x ^ ((11 / 20 + ε) * upperC1 ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x)
        (by linarith)
    exact lt_of_le_of_lt h2 h3
  have hYθ : x ^ ((11 / 20 + ε) * upperC1 ε) = (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
    rw [← Real.rpow_mul hx0]
  have hpt : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
      ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)
        = ((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) := by
    intro m hm
    by_cases hu : IsUnit (m : ZMod q)
    · rw [hχ, MulChar.one_apply hu, mul_one]
    · have hmn0 : m ≠ 0 := by
        have hm' : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
        have hgt : ⌊x ^ (11 / 20 + ε)⌋₊ < m := (Finset.mem_Ioc.mp hm').1
        have hfloor : 1 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ :=
          (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx1 (by linarith))
        omega
      have hcop : ¬ Nat.Coprime m q := by
        intro hcop
        exact hu ((ZMod.isUnit_iff_coprime m q).mpr hcop)
      have hgcd : Nat.gcd m q ≠ 1 := by
        intro h1
        exact hcop (Nat.coprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨r, hrPrime, hrDvdGcd⟩ := Nat.exists_prime_and_dvd hgcd
      have hrPrime' : r.Prime := hrPrime
      have hrM : r ∣ m := dvd_trans hrDvdGcd (Nat.gcd_dvd_left m q)
      have hrQ : r ∣ q := dvd_trans hrDvdGcd (Nat.gcd_dvd_right m q)
      have hrq : r ≤ q := Nat.le_of_dvd (by omega : 0 < q) hrQ
      have hrA : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
      have hrlt : (r : ℝ) < x ^ ((11 / 20 + ε) * upperC1 ε) := lt_of_le_of_lt (le_trans hrA hqx) hθlt
      rw [hYθ] at hrlt
      have h0 := upperRawWeight_eq_zero_q9w2 hε8 hrPrime' hrM hmn0 hrlt
      rw [h0]
      simp
  have hδ : Thm2.delta χ = 1 := by simp [Thm2.delta, hχ]
  have hsum_eq :
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε))))
        = ((∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
            D x m / Real.log (x ^ (11 / 20 + ε))) : ℝ) : ℂ) := by
    have step : ∀ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))
          = (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) -
            (D x m : ℝ) / Real.log (x ^ (11 / 20 + ε))) := by
      intro m hm
      rw [hpt m hm, hδ, one_mul]
    rw [Finset.sum_congr rfl step]
    push_cast
    rfl
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
  have hlogpos : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0 _
  have hxpos' : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
  calc |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), (upperRawWeight ε (x ^ (11 / 20 + ε)) m -
            D x m / Real.log (x ^ (11 / 20 + ε)))|
      ≤ C0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hC0 x hxC0 t ht
    _ ≤ max C0 (max X0 4) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        have e1 : C0 ≤ max C0 (max X0 4) := le_max_left _ _
        have e2 : C0 * x ^ (11 / 20 + ε) ≤ max C0 (max X0 4) * x ^ (11 / 20 + ε) :=
          mul_le_mul_of_nonneg_right e1 hxpos'
        exact mul_le_mul_of_nonneg_right e2 hlogpos


/-- LEAF: the nonprincipal-character raw prefix estimate. For the raw page 53 weight with the
local density profile D, the centered prefix sum twisted by every nonprincipal character is
bounded by a constant times Y over a negative power of log x, uniformly for all moduli at most
a power of log x and all cutoffs up to 2Y. The principal character is excluded, so this is the
other half of the twisted raw prefix input. -/
theorem leaf_raw_prefix_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

private theorem abel_identity_q9w2 (k : ℕ) (v : ℕ → ℂ) (A : ℕ → ℂ) :
    ∑ i ∈ Finset.range (k + 1), v i * (A (i + 1) - A i)
      = v k * A (k + 1) - v 0 * A 0 +
        ∑ i ∈ Finset.range k, (v i - v (i + 1)) * A (i + 1) := by
  induction k with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_one]
      ring
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- LEAF: finite weighted partial summation. For a finite set S of naturals, a complex
sequence a whose prefixes up to 2Y are bounded by B, and a real weight w bounded by W with
Lipschitz step L/Y and diameter at most 2Y, every weighted prefix up to 2Y is bounded by
(W + 2L) times B. This is the elementary summation-by-parts step that turns the raw twisted
prefix estimate into the rescaled normalized estimate. -/
theorem leaf_weighted_prefix_bound
    (S : Finset ℕ) (a : ℕ → ℂ) (w : ℕ → ℝ) {B W L Y : ℝ}
    (hY : 0 < Y) (hB0 : 0 ≤ B) (hW0 : 0 ≤ W) (hL0 : 0 ≤ L)
    (hW : ∀ m ∈ S, |w m| ≤ W)
    (hL : ∀ m ∈ S, ∀ m' ∈ S, |w m - w m'| ≤ L * |(m : ℝ) - (m' : ℝ)| / Y)
    (hdiam : ∀ m ∈ S, ∀ m' ∈ S, |(m : ℝ) - (m' : ℝ)| ≤ 2 * Y)
    (hB : ∀ t : ℝ, t ≤ 2 * Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ B) :
    ∀ T : ℝ, T ≤ 2 * Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ T), (w m : ℂ) * a m‖ ≤
        (W + 2 * L) * B := by
  intro T hT
  classical
  set P : Finset ℕ := S.filter (fun m : ℕ => (m : ℝ) ≤ T) with hPdef
  by_cases hPempty : P = ∅
  · rw [hPempty, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by linarith : (0 : ℝ) ≤ W + 2 * L) hB0
  · have hn1 : 1 ≤ P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPempty)
    obtain ⟨k, hk⟩ : ∃ k, P.card = k + 1 := ⟨P.card - 1, by omega⟩
    let m : ℕ → ℕ := fun i => if h : i < k + 1 then P.orderEmbOfFin hk ⟨i, h⟩ else 0
    have hmn_orderEmb : ∀ {i : ℕ} (h : i < k + 1),
        m i = P.orderEmbOfFin hk ⟨i, h⟩ := by
      intro i h
      show (if h' : i < k + 1 then P.orderEmbOfFin hk ⟨i, h'⟩ else 0) = _
      rw [dif_pos h]
    have hm_memP : ∀ {i : ℕ}, i < k + 1 → m i ∈ P := by
      intro i hi; rw [hmn_orderEmb hi]; exact Finset.orderEmbOfFin_mem P hk ⟨i, hi⟩
    have hm_memS : ∀ {i : ℕ}, i < k + 1 → m i ∈ S := by
      intro i hi
      have h := hm_memP hi
      rw [hPdef] at h
      exact (Finset.mem_filter.mp h).1
    have hm_le_T : ∀ {i : ℕ}, i < k + 1 → (m i : ℝ) ≤ T := by
      intro i hi
      have h := hm_memP hi
      rw [hPdef] at h
      exact (Finset.mem_filter.mp h).2
    have hm_strictMono : ∀ {i j : ℕ}, i < k + 1 → j < k + 1 → i < j → m i < m j := by
      intro i j hi hj hij
      rw [hmn_orderEmb hi, hmn_orderEmb hj]
      exact OrderEmbedding.strictMono (P.orderEmbOfFin hk) hij
    have hm_mono : ∀ {i j : ℕ}, i < k + 1 → j < k + 1 → i ≤ j → m i ≤ m j := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with h | h
      · subst h; exact le_rfl
      · exact (hm_strictMono hi hj h).le
    have hm_inj : ∀ {i j : ℕ}, i < k + 1 → j < k + 1 → m i = m j → i = j := by
      intro i j hi hj hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (hm_strictMono hi hj h))
      · exact absurd hij.symm (ne_of_lt (hm_strictMono hj hi h))
    have hm_image : Finset.image m (Finset.range (k + 1)) = P := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hm_memP hj
      · intro hx
        have hx' : x ∈ Finset.image (P.orderEmbOfFin hk) Finset.univ := by
          rw [Finset.image_orderEmbOfFin_univ]; exact hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
        refine ⟨i.val, i.2, ?_⟩
        exact hmn_orderEmb i.2
    have hsum : ∑ x ∈ P, (w x : ℂ) * a x
        = ∑ i ∈ Finset.range (k + 1), (w (m i) : ℂ) * a (m i) := by
      rw [← hm_image, Finset.sum_image]
      intro i hi j hj hjj
      exact hm_inj (Finset.mem_range.mp (Finset.mem_coe.mp hi))
        (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hjj
    let u : ℕ → ℂ := fun i => a (m i)
    let v : ℕ → ℂ := fun i => ((w (m i) : ℝ) : ℂ)
    let A : ℕ → ℂ := fun i => ∑ j ∈ Finset.range i, u j
    have hA_succ : ∀ i : ℕ, A (i + 1) = A i + u i := by
      intro i
      show ∑ j ∈ Finset.range (i + 1), u j = _
      rw [Finset.sum_range_succ]
    have hA0 : A 0 = 0 := by simp [A]
    have hu_diff : ∀ i : ℕ, u i = A (i + 1) - A i := by
      intro i; rw [hA_succ i]; ring
    have hA_le : ∀ i : ℕ, i ≤ k + 1 → ‖A i‖ ≤ B := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [hA0, norm_zero]; exact hB0
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have him1_lt : i - 1 < k + 1 := by omega
      have himage : (Finset.range i).image m =
          S.filter (fun x : ℕ => (x : ℝ) ≤ (m (i - 1) : ℝ)) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hjS : j < k + 1 := lt_of_lt_of_le hj hi
          refine ⟨hm_memS hjS, ?_⟩
          have hle : m j ≤ m (i - 1) := hm_mono hjS him1_lt (by omega)
          exact_mod_cast hle
        · intro hx
          obtain ⟨hxS, hxT⟩ := hx
          have hxP : x ∈ P := by
            rw [hPdef]
            exact Finset.mem_filter.mpr ⟨hxS, le_trans hxT (hm_le_T him1_lt)⟩
          have hx' : x ∈ Finset.image (P.orderEmbOfFin hk) Finset.univ := by
            rw [Finset.image_orderEmbOfFin_univ]; exact hxP
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
          have hj_lt : j.val < k + 1 := j.2
          have hxT' : ((P.orderEmbOfFin hk j : ℕ) : ℝ) ≤ (m (i - 1) : ℝ) := hxT
          rw [← hmn_orderEmb hj_lt] at hxT'
          have hmj_le : m j.val ≤ m (i - 1) := by exact_mod_cast hxT'
          have hle : j.val ≤ i - 1 := by
            by_contra hgt
            have hg : i - 1 < j.val := by omega
            have hlt := hm_strictMono him1_lt hj_lt hg
            exact absurd hmj_le (not_le_of_gt hlt)
          exact ⟨j.val, by omega, by rw [hmn_orderEmb hj_lt]⟩
      have hA_eq : A i = ∑ x ∈ S.filter (fun x : ℕ => (x : ℝ) ≤ (m (i - 1) : ℝ)), a x := by
        have hinj : Set.InjOn m ↑(Finset.range i) := fun j hj j' hj' hjj' =>
          hm_inj (by have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega)
                 (by have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hj'); omega) hjj'
        have step1 : ∑ x ∈ (Finset.range i).image m, a x = A i := by
          rw [show A i = ∑ j ∈ Finset.range i, a (m j) from rfl]
          rw [Finset.sum_image hinj]
        rw [← step1, himage]
      rw [hA_eq]
      exact hB _ (le_trans (hm_le_T him1_lt) hT)
    have hsum2 : ∑ x ∈ P, (w x : ℂ) * a x
        = ∑ i ∈ Finset.range (k + 1), v i * (A (i + 1) - A i) := by
      rw [hsum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      calc (w (m i) : ℂ) * a (m i) = ((w (m i) : ℝ) : ℂ) * u i := rfl
        _ = v i * (A (i + 1) - A i) := by rw [← hu_diff i]
    have hnorm : ‖∑ x ∈ P, (w x : ℂ) * a x‖
        ≤ |w (m k)| * B + ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))| * B := by
      rw [hsum2, abel_identity_q9w2 k v A, hA0, mul_zero, sub_zero]
      have hk_lt : k < k + 1 := by omega
      have hA_k1 : ‖A (k + 1)‖ ≤ B := hA_le (k + 1) le_rfl
      have h1 : ‖v k * A (k + 1)‖ ≤ |w (m k)| * B := by
        show ‖((w (m k) : ℝ) : ℂ) * A (k + 1)‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hA_k1 (abs_nonneg _)
      have h3 : ∀ i ∈ Finset.range k, ‖(v i - v (i + 1)) * A (i + 1)‖
          ≤ |w (m i) - w (m (i + 1))| * B := by
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        have hA' : ‖A (i + 1)‖ ≤ B := hA_le (i + 1) (by omega)
        have hv : v i - v (i + 1) = (((w (m i) - w (m (i + 1)) : ℝ)) : ℂ) := by
          show ((w (m i) : ℝ) : ℂ) - ((w (m (i + 1)) : ℝ) : ℂ) = _
          rw [Complex.ofReal_sub]
        rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hA' (abs_nonneg _)
      calc ‖v k * A (k + 1) + ∑ i ∈ Finset.range k, (v i - v (i + 1)) * A (i + 1)‖
          ≤ ‖v k * A (k + 1)‖ + ‖∑ i ∈ Finset.range k, (v i - v (i + 1)) * A (i + 1)‖ :=
            norm_add_le _ _
        _ ≤ ‖v k * A (k + 1)‖ + ∑ i ∈ Finset.range k, ‖(v i - v (i + 1)) * A (i + 1)‖ :=
            add_le_add (le_refl _) (norm_sum_le _ _)
        _ ≤ |w (m k)| * B + ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))| * B :=
            add_le_add h1 (Finset.sum_le_sum h3)
    have hvar : ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))| ≤ 2 * L := by
      have hstep : ∀ i ∈ Finset.range k, |w (m i) - w (m (i + 1))|
          ≤ (L / Y) * ((m (i + 1) : ℝ) - (m i : ℝ)) := by
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        have hi_lt : i < k + 1 := by omega
        have hi1_lt : i + 1 < k + 1 := by omega
        have hle : (m i : ℝ) ≤ (m (i + 1) : ℝ) := by
          exact_mod_cast hm_mono hi_lt hi1_lt (by omega)
        have habs : |(m i : ℝ) - (m (i + 1) : ℝ)| = (m (i + 1) : ℝ) - (m i : ℝ) := by
          rw [abs_of_nonpos (by linarith : (m i : ℝ) - (m (i + 1) : ℝ) ≤ 0)]
          ring
        have h := hL (m i) (hm_memS hi_lt) (m (i + 1)) (hm_memS hi1_lt)
        rw [habs] at h
        calc |w (m i) - w (m (i + 1))| ≤ L * ((m (i + 1) : ℝ) - (m i : ℝ)) / Y := h
          _ = (L / Y) * ((m (i + 1) : ℝ) - (m i : ℝ)) := by ring
      calc ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))|
          ≤ ∑ i ∈ Finset.range k, (L / Y) * ((m (i + 1) : ℝ) - (m i : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = (L / Y) * ((m k : ℝ) - (m 0 : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (m i : ℝ)) k]
        _ ≤ 2 * L := by
            have hdiam' := hdiam (m 0) (hm_memS (by omega)) (m k) (hm_memS (by omega))
            have hle0k : (m 0 : ℝ) ≤ (m k : ℝ) := by
              exact_mod_cast hm_mono (by omega : (0 : ℕ) < k + 1) (by omega : k < k + 1) (Nat.zero_le k)
            have habs0k : |(m 0 : ℝ) - (m k : ℝ)| = (m k : ℝ) - (m 0 : ℝ) := by
              rw [abs_of_nonpos (by linarith : (m 0 : ℝ) - (m k : ℝ) ≤ 0)]
              ring
            rw [habs0k] at hdiam'
            have hLY : 0 ≤ L / Y := div_nonneg hL0 (le_of_lt hY)
            calc (L / Y) * ((m k : ℝ) - (m 0 : ℝ)) ≤ (L / Y) * (2 * Y) :=
                  mul_le_mul_of_nonneg_left hdiam' hLY
              _ = 2 * L := by field_simp [ne_of_gt hY]
    have hWk : |w (m k)| ≤ W := hW (m k) (hm_memS (by omega))
    calc ‖∑ x ∈ P, (w x : ℂ) * a x‖
        ≤ |w (m k)| * B + ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))| * B := hnorm
      _ ≤ W * B + 2 * L * B := by
          have e1 : |w (m k)| * B ≤ W * B := mul_le_mul_of_nonneg_right hWk hB0
          have e2 : ∑ i ∈ Finset.range k, |w (m i) - w (m (i + 1))| * B ≤ 2 * L * B := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right hvar hB0
          linarith
      _ = (W + 2 * L) * B := by ring

private theorem raw_prefix_both
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 4 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cp, hCp⟩ :=
    leaf_raw_prefix_principal h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  obtain ⟨Cn, hCn⟩ :=
    leaf_raw_prefix_nonprincipal h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  refine ⟨max (max Cp Cn) 4, ?_, ?_⟩
  · exact le_max_right (max Cp Cn) 4
  intro x hx q hq hqx χ t ht
  have hx4 : 4 ≤ x := (le_max_right (max Cp Cn) 4).trans hx
  have hxcp : Cp ≤ x :=
    (le_trans (le_max_left Cp Cn) (le_max_left (max Cp Cn) 4)).trans hx
  have hxcn : Cn ≤ x :=
    (le_trans (le_max_right Cp Cn) (le_max_left (max Cp Cn) 4)).trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hCp_le : Cp ≤ max (max Cp Cn) 4 :=
    le_trans (le_max_left Cp Cn) (le_max_left (max Cp Cn) 4)
  have hCn_le : Cn ≤ max (max Cp Cn) 4 :=
    le_trans (le_max_right Cp Cn) (le_max_left (max Cp Cn) 4)
  by_cases hχ : χ = 1
  · have h := hCp x hxcp q hq hqx χ hχ t ht
    have hle : Cp * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max Cp Cn) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_le hY0) hlogpow
    exact h.trans hle
  · have h := hCn x hxcn q hq hqx χ hχ t ht
    have hle : Cn * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max Cp Cn) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn_le hY0) hlogpow
    exact h.trans hle

private theorem weight_abs {D : ℝ → ℕ → ℝ} {c v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m) (x : ℝ) (m : ℕ) :
    |v / D x m| ≤ v / c := by
  have hD : 0 < D x m := lt_of_lt_of_le hc (hDc x m)
  rw [abs_of_pos (div_pos hv hD)]
  exact div_le_div_of_nonneg_left hv.le hc (hDc x m)

private theorem weight_lip {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    {ε x : ℝ} (hxpos : 0 < x) {m m' : ℕ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hm : m ∈ rightInterval ε x) (hm' : m' ∈ rightInterval ε x) :
    |v / D x m - v / D x m'| ≤
      (v * |K| / c ^ 2) * |(m : ℝ) - (m' : ℝ)| / x ^ (11 / 20 + ε) := by
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hDm : 0 < D x m := lt_of_lt_of_le hc (hDc x m)
  have hDm' : 0 < D x m' := lt_of_lt_of_le hc (hDc x m')
  have hDdiff : |D x m - D x m'| ≤ |K| * |(m : ℝ) - (m' : ℝ)| / Y := by
    have ha : 0 ≤ |(m : ℝ) - (m' : ℝ)| / Y := by positivity
    have hK := hDLip x m hm m' hm'
    rw [← hYdef] at hK
    have hKa : K * |(m : ℝ) - (m' : ℝ)| / Y = K * (|(m : ℝ) - (m' : ℝ)| / Y) := by ring
    rw [hKa] at hK
    have hKle : K * (|(m : ℝ) - (m' : ℝ)| / Y) ≤ |K| * |(m : ℝ) - (m' : ℝ)| / Y := by
      calc
        K * (|(m : ℝ) - (m' : ℝ)| / Y) ≤ |K| * (|(m : ℝ) - (m' : ℝ)| / Y) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) ha
        _ = |K| * |(m : ℝ) - (m' : ℝ)| / Y := by ring
    exact hK.trans hKle
  have heq : v / D x m - v / D x m' =
      v * (D x m' - D x m) / (D x m * D x m') := by
    field_simp [hDm.ne', hDm'.ne']
  rw [heq]
  have hnum : |v * (D x m' - D x m)| = v * |D x m - D x m'| := by
    rw [abs_mul, abs_of_pos hv, abs_sub_comm]
  have hden : |D x m * D x m'| = D x m * D x m' := abs_of_pos (mul_pos hDm hDm')
  rw [abs_div, hnum, hden]
  have hnum_le : v * |D x m - D x m'| ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) :=
    mul_le_mul_of_nonneg_left hDdiff hv.le
  have hnum_nonneg : 0 ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) := by positivity
  have hden_le : c ^ 2 ≤ D x m * D x m' := by
    have h1 := hDc x m
    have h2 := hDc x m'
    nlinarith
  have hden_pos : 0 < D x m * D x m' := mul_pos hDm hDm'
  calc
    v * |D x m - D x m'| / (D x m * D x m')
        ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) / (D x m * D x m') :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) / c ^ 2 :=
          div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
    _ = (v * |K| / c ^ 2) * |(m : ℝ) - (m' : ℝ)| / Y := by
          field_simp [hY.ne']

private theorem rightInterval_diam {ε x : ℝ} (hY0 : 0 ≤ 2 * x ^ (11 / 20 + ε))
    {m m' : ℕ} (hm : m ∈ rightInterval ε x) (hm' : m' ∈ rightInterval ε x) :
    |(m : ℝ) - (m' : ℝ)| ≤ 2 * x ^ (11 / 20 + ε) := by
  have hmk := Finset.mem_Ioc.mp hm
  have hm'k := Finset.mem_Ioc.mp hm'
  have hm_hi : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    exact le_trans (by exact_mod_cast hmk.2) (Nat.floor_le hY0)
  have hm'_hi : (m' : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    exact le_trans (by exact_mod_cast hm'k.2) (Nat.floor_le hY0)
  have hm_lo : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hm'_lo : (0 : ℝ) ≤ m' := by exact_mod_cast Nat.zero_le m'
  rw [abs_le]
  constructor <;> linarith

/-- The sealed statement of `leaf_short_distribution` of task3579, assembled from the three
new leaves. -/
theorem leaf_short_distribution_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    Task308.ShortDistribution ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  intro A hA
  obtain ⟨Craw, hCraw4, hCraw⟩ :=
    raw_prefix_both h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  set W : ℝ := v / c with hWdef
  set L : ℝ := v * |K| / c ^ 2 with hLdef
  have hW0 : 0 ≤ W := by
    rw [hWdef]
    positivity
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    positivity
  refine ⟨max (max Craw 4) ((W + 2 * L) * Craw), ?_⟩
  intro x hxC q hq hqx χ t ht
  have hxCraw : Craw ≤ x :=
    (le_trans (le_max_left Craw 4) (le_max_left (max Craw 4) _)).trans hxC
  have hx4 : 4 ≤ x :=
    (le_trans (le_max_right Craw 4) (le_max_left (max Craw 4) _)).trans hxC
  have hxpos : 0 < x := by linarith
  have hYge2 : 2 ≤ x ^ (11 / 20 + ε) := upper_Y_ge_two hε hx4
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hrpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := hYpos.le
  have hB0 : 0 ≤ Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hc0 : 0 ≤ Craw := by linarith
    positivity
  let a : ℕ → ℂ := fun m =>
    (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))
  let w : ℕ → ℝ := fun m => v / D x m
  have hW : ∀ m ∈ rightInterval ε x, |w m| ≤ W := by
    intro m hm
    rw [hWdef]
    exact weight_abs hc hv hDc x m
  have hL : ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |w m - w m'| ≤ L * |(m : ℝ) - (m' : ℝ)| / x ^ (11 / 20 + ε) := by
    intro m hm m' hm'
    rw [hLdef]
    exact weight_lip hc hv hDc hxpos hDLip hm hm'
  have hdiam : ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(m : ℝ) - (m' : ℝ)| ≤ 2 * x ^ (11 / 20 + ε) := by
    intro m hm m' hm'
    exact rightInterval_diam (by linarith) hm hm'
  have hbound : ∀ T : ℝ, T ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ T), a m‖ ≤
        Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro T hT
    exact hCraw x hxCraw q hq hqx χ T hT
  have hweighted := leaf_weighted_prefix_bound (rightInterval ε x) a w
    (B := Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (W := W) (L := L) (Y := x ^ (11 / 20 + ε))
    hYpos hB0 hW0 hL0 hW hL hdiam hbound t ht
  rw [upper_norm_coeff_centered_sum_factor hc hDc hYge2 χ]
  calc
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (w m : ℂ) * a m‖
        ≤ (W + 2 * L) * (Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hweighted
    _ = ((W + 2 * L) * Craw) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max (max Craw 4) ((W + 2 * L) * Craw) *
          (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        exact mul_le_mul_of_nonneg_right
          (le_max_right (max Craw 4) ((W + 2 * L) * Craw))
          (mul_nonneg hY0 hrpow)
    _ = max (max Craw 4) ((W + 2 * L) * Craw) * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d

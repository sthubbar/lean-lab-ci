/-
PP1993 pages 46 to 48, displays 14 to 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
Full symmetric rational envelopes bound the Farey arcs used by the paper.
The geometry and analytic reductions are distinct OPEN leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.RationalGlue489

namespace LeanLab.Languasco2004.Decomp489b
open Finset Real MeasureTheory Decomp279b Decomp413a Decomp413b Decomp489a Decomp489f
noncomputable section

/-- LEAF. Page 46 display 14 and page 47 display 15, geometric reduction.
Each local window meets at most two Farey arcs. The full symmetric envelope
only increases each nonnegative mass. The factor four also includes the
square of the principal plus remainder decomposition. -/
theorem farey_local_reduction :
    ∃ N₀ : ℝ, ∀ N Y H B P R : ℝ, N₀ ≤ N → 0 < Y → 16 ≤ H → 0 ≤ B →
      0 ≤ P → 0 ≤ R →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder H → principalArcMass N Y H B q ≤ P) →
      (∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder H →
        1 ≤ a → a ≤ q → Nat.Coprime a q → remainderArcMass N Y H B q a ≤ R) →
      ∀ ξ : ℝ, localMass N Y H B ξ ≤ 4 * (P + R) := by
  exact RationalGlue489.local_reduction_from_cover

/-! ### Pointwise kernel bounds -/

/-- Each phase has norm one. -/
private lemma phase_norm489b (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Integer powers of one phase are the phase of the multiple. -/
private lemma phase_pow489b (t : ℝ) (k : ℕ) : phase ((k : ℝ) * t) = phase t ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A finite unit circle geometric sum over the index set `Icc 1 M` is
bounded by two over the chord to one. -/
private lemma geom_Icc_norm_le489b {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (M : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 M, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hshift : ∑ k ∈ Finset.range M, z ^ (1 + k) = z * ∑ k ∈ Finset.range M, z ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add, pow_one]
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, hshift, geom_sum_eq hne,
    norm_mul, norm_div, hz, one_mul]
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow]; norm_num
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

/-- Jordan's inequality controls the phase chord on a nearest integer cell. -/
private lemma phase_gap_lower489b {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖phase t - 1‖ := by
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi * t) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos])
  have hcancel : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  rw [abs_mul, abs_of_pos Real.pi_pos, hcancel] at hs
  have heq : phase t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The reciprocal distance bound for the second geometric model away from
the origin. -/
private lemma secondModel_pointwise_inv489b {Y t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖secondModel Y t‖ ≤ |t|⁻¹ := by
  have hat : 0 < |t| := abs_pos.mpr ht0
  have hgap := phase_gap_lower489b ht
  have hden : 0 < ‖phase t - 1‖ := by linarith
  have hne : phase t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hden
    exact absurd hden (lt_irrefl 0)
  have hsum : secondModel Y t = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, phase t ^ k := by
    unfold secondModel
    exact Finset.sum_congr rfl (fun k _ => phase_pow489b t k)
  rw [hsum]
  refine (geom_Icc_norm_le489b (phase_norm489b t) hne ⌊Y⌋₊).trans ?_
  have h1 : (2 : ℝ) / ‖phase t - 1‖ ≤ 2 / (4 * |t|) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap
  have h2 : 2 / (4 * |t|) = |t|⁻¹ / 2 := by
    rw [inv_eq_one_div]
    field_simp
    ring
  have h3 : |t|⁻¹ / 2 ≤ |t|⁻¹ := by
    have := inv_nonneg.mpr (le_of_lt hat)
    linarith
  linarith

/-- The trivial size bound for the second geometric model. -/
private lemma secondModel_norm_le_floor489b (Y t : ℝ) :
    ‖secondModel Y t‖ ≤ (⌊Y⌋₊ : ℝ) := by
  unfold secondModel
  calc ‖∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, phase ((k : ℝ) * t)‖ ≤
      ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ‖phase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ = ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) := by simp [phase_norm489b]
    _ = (⌊Y⌋₊ : ℝ) := by
      rw [Nat.card_Icc]
      have : ⌊Y⌋₊ + 1 - 1 = ⌊Y⌋₊ := by omega
      rw [this]

/-- The principal rational weight has norm at most one. -/
private lemma rationalWeight_norm_le489b {q : ℕ} (hq : 1 ≤ q) : ‖rationalWeight q‖ ≤ 1 := by
  have hpos : 0 < q := by omega
  have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    have h : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hpos
    exact_mod_cast h
  have hphi0 : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
  have hmu : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    have h : ArithmeticFunction.moebius q ^ 2 = if Squarefree q then 1 else 0 :=
      ArithmeticFunction.moebius_sq
    have hreal : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 =
        if Squarefree q then (1 : ℝ) else 0 := by
      have hc := congrArg (fun m : ℤ => (m : ℝ)) h
      push_cast at hc
      simpa using hc
    have hz : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [hreal]
      split_ifs <;> norm_num
    have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      rw [sq_abs]; exact hz
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
  unfold rationalWeight
  rw [Complex.norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h1 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (Nat.totient q : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by
    apply div_le_div_of_nonneg_right hmu (le_of_lt hphi0)
  have h2 : 1 / (Nat.totient q : ℝ) ≤ 1 := by
    rw [div_le_one hphi0]
    exact hphi1
  linarith

/-! ### The elementary totient lower bound `φ n ^ 2 ≥ n / 2` -/

/-- For `n` not divisible by two the totient already dominates the square root. -/
private lemma totient_sq_of_not_two_dvd489b : ∀ n : ℕ, ¬ 2 ∣ n → (n : ℝ) ≤ (n.totient : ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h2n
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · have hn : n = 1 := by
        rcases Nat.lt_or_ge n 1 with h | h
        · have hz : n = 0 := by omega
          rw [hz] at h2n
          exact absurd (dvd_zero 2) h2n
        · have hle : n ≤ 2 := by omega
          interval_cases n
          · rfl
          · exact absurd (by norm_num) h2n
      subst hn
      simp
    · have hn0 : 0 < n := by omega
      have hn1 : n ≠ 1 := by omega
      set p := n.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp2 : p ≠ 2 := by
        intro h
        rw [h] at hpdvd
        exact h2n hpdvd
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      set m := n / p with hmdef
      have hnm : n = p * m := (Nat.mul_div_cancel' hpdvd).symm
      have hm_lt : m < n := by
        rw [hmdef]
        exact Nat.div_lt_self hn0 (by omega)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hnm; omega
        · exact h
      have h2m : ¬ 2 ∣ m := by
        intro h
        apply h2n
        rw [hnm]
        exact dvd_mul_of_dvd_right h p
      have hih : (m : ℝ) ≤ (m.totient : ℝ) ^ 2 := ih m hm_lt h2m
      have hcast : ((n : ℝ)) = (p : ℝ) * (m : ℝ) := by
        rw [hnm]; push_cast; ring
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have := hp.two_le
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast ‹2 ≤ p›
        linarith
      have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hphi0 : (0 : ℝ) ≤ (m.totient : ℝ) := by positivity
      by_cases hsq : p * p ∣ n
      · have hpm : p ∣ m := by
          have h' : p * p ∣ p * m := by rwa [← hnm]
          exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) h'
        have hphi : (p * m).totient = p * m.totient := Nat.totient_mul_of_prime_of_dvd hp hpm
        have hcast2 : ((n.totient : ℝ)) = (p : ℝ) * (m.totient : ℝ) := by
          rw [hnm, hphi]; push_cast; ring
        have hstep1 : (p : ℝ) * (m : ℝ) ≤ (p : ℝ) * ((m.totient : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hih (le_of_lt hp0)
        have hstep2 : (p : ℝ) * ((p : ℝ) * (m : ℝ)) ≤
            (p : ℝ) * ((p : ℝ) * ((m.totient : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep1 (le_of_lt hp0)
        rw [hcast2, hcast]
        nlinarith [hstep2, hp3r, hm0, hphi0]
      · have hpm : ¬ p ∣ m := by
          intro h
          apply hsq
          rw [hnm]
          exact mul_dvd_mul_left p h
        have hphi : (p * m).totient = (p - 1) * m.totient :=
          Nat.totient_mul_of_prime_of_not_dvd hp hpm
        have hp1 : 1 ≤ p := by omega
        have hcast2 : ((n.totient : ℝ)) = ((p : ℝ) - 1) * (m.totient : ℝ) := by
          rw [hnm, hphi, Nat.cast_mul, Nat.cast_sub hp1]
          push_cast
          ring
        have hcoef : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hstep : (p : ℝ) * (m : ℝ) ≤ ((p : ℝ) - 1) ^ 2 * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hm0
        have hstep2 : ((p : ℝ) - 1) * (m : ℝ) ≤
            ((p : ℝ) - 1) * ((m.totient : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
        rw [hcast2, hcast]
        nlinarith [hstep, hstep2, hcoef, hm0, hih,
          sq_nonneg (((p : ℝ) - 1) * (m.totient : ℝ))]

/-- Two times the square of the totient dominates the argument. -/
private lemma totient_sq_bound489b : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n
      · norm_num
      · norm_num [Nat.totient_two]
    · by_cases h2 : 2 ∣ n
      · obtain ⟨m, hm⟩ := h2
        have hm1 : 1 ≤ m := by omega
        have hm_lt : m < n := by omega
        have hncast : ((n : ℝ)) = 2 * (m : ℝ) := by rw [hm]; push_cast; ring
        by_cases h2m : 2 ∣ m
        · have hphi : (2 * m).totient = 2 * m.totient :=
            Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2m
          have hcast2 : ((n.totient : ℝ)) = 2 * (m.totient : ℝ) := by
            rw [hm, hphi]; push_cast; ring
          have hih := ih m hm_lt hm1
          rw [hcast2, hncast]
          nlinarith [sq_nonneg ((m.totient : ℝ)), hih]
        · have hphi : (2 * m).totient = (2 - 1) * m.totient :=
            Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h2m
          have hcast2 : ((n.totient : ℝ)) = (m.totient : ℝ) := by
            rw [hm, hphi]; push_cast; ring
          have hA := totient_sq_of_not_two_dvd489b m h2m
          rw [hcast2, hncast]
          nlinarith [sq_nonneg ((m.totient : ℝ)), hA]
      · have hA := totient_sq_of_not_two_dvd489b n h2
        nlinarith [sq_nonneg ((n.totient : ℝ)), hA]

/-! ### Elementary integral identities for the punctured envelope -/

/-- Reciprocal squares as an integer power. -/
private lemma inv_sq_eq_zpow489b (t : ℝ) : (t * t)⁻¹ = t ^ (-2 : ℤ) := by
  rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat, sq]

/-- The integral of the reciprocal square over an interval avoiding zero. -/
private lemma integral_inv_sq489b {a b : ℝ} (ha : (0 : ℝ) ∉ Set.uIcc a b) :
    ∫ x in a..b, (x * x)⁻¹ = a⁻¹ - b⁻¹ := by
  have hfun : (fun x : ℝ => (x * x)⁻¹) = fun x => x ^ (-2 : ℤ) := by
    funext x
    exact inv_sq_eq_zpow489b x
  rw [hfun, integral_zpow (Or.inr ⟨by norm_num, ha⟩),
    show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one, zpow_neg_one]
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha Set.right_mem_uIcc
  have ha' : a ≠ 0 := by
    rintro rfl
    exact ha Set.left_mem_uIcc
  field_simp
  ring

/-- A set integral over a closed interval is the interval integral. -/
private lemma setIntegral_Icc_eq489b (g : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- The squared kernel is dominated by the reciprocal square away from zero. -/
private lemma secondModel_sq_le_inv_sq489b {Y t : ℝ} (ht : |t| ≤ 1 / 2) (ht0 : t ≠ 0) :
    ‖secondModel Y t‖ ^ 2 ≤ (t * t)⁻¹ := by
  have h : ‖secondModel Y t‖ ≤ |t|⁻¹ := secondModel_pointwise_inv489b ht ht0
  have h2 : ‖secondModel Y t‖ ^ 2 ≤ (|t|⁻¹) ^ 2 := by
    calc ‖secondModel Y t‖ ^ 2 = ‖secondModel Y t‖ * ‖secondModel Y t‖ := by ring
      _ ≤ |t|⁻¹ * |t|⁻¹ := mul_self_le_mul_self (norm_nonneg _) h
      _ = (|t|⁻¹) ^ 2 := by ring
  have h3 : (|t|⁻¹) ^ 2 = (t * t)⁻¹ := by
    rw [inv_pow, sq_abs, sq]
  linarith

/-- The principal mass is bounded by the squared kernel integral. -/
private lemma principalArcMass_le_integral489b {N Y H B : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    principalArcMass N Y H B q ≤ ∫ t in puncturedEnvelope N Y H B q, ‖secondModel Y t‖ ^ 2 := by
  have hw := rationalWeight_norm_le489b hq
  unfold principalArcMass
  apply setIntegral_mono_on
  · refine (Continuous.integrableOn_Icc ?_).mono_set (Set.sdiff_subset)
    unfold secondModel phase rationalWeight
    fun_prop
  · refine (Continuous.integrableOn_Icc ?_).mono_set (Set.sdiff_subset)
    unfold secondModel phase
    fun_prop
  · exact (MeasurableSet.diff measurableSet_Icc (by measurability))
  · intro t _
    calc ‖rationalWeight q * secondModel Y t‖ ^ 2
        = ‖rationalWeight q‖ ^ 2 * ‖secondModel Y t‖ ^ 2 := by
          rw [norm_mul, mul_pow]
      _ ≤ 1 ^ 2 * ‖secondModel Y t‖ ^ 2 := by
          have hw2 : ‖rationalWeight q‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
            nlinarith [norm_nonneg (rationalWeight q), hw]
          exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
      _ = ‖secondModel Y t‖ ^ 2 := by ring

/-- The reciprocal square is continuous on any interval avoiding zero. -/
private lemma continuousOn_inv_sq489b {a b : ℝ} (h : (0 : ℝ) ∉ Set.uIcc a b) :
    ContinuousOn (fun t : ℝ => (t * t)⁻¹) (Set.uIcc a b) := by
  apply ContinuousOn.inv₀ (by fun_prop)
  intro x hx
  have hx' : x ≠ 0 := by
    intro h0
    exact h (h0 ▸ hx)
  exact mul_ne_zero hx' hx'

/-- The reciprocal square as an interval integral, stated through the
closed interval. -/
private lemma setIntegral_Icc_inv_sq489b {a b : ℝ} (ha : (0 : ℝ) ∉ Set.uIcc a b)
    (hab : a ≤ b) :
    ∫ t in Set.Icc a b, (t * t)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [setIntegral_Icc_eq489b _ hab, integral_inv_sq489b ha]

/-- Case `q ≤ L ^ B`: the puncture removes the peak and the reciprocal square
bound applies on the two remaining pieces. -/
private lemma punctured_mass_le_low489b {N Y H B : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hY : 0 < Y) (hlogN : 0 < Real.log N)
    (hqB : (q : ℝ) ≤ Real.log N ^ B)
    (hδc : Real.log N ^ (2 * B) / ((q : ℝ) * Y) ≤ 1 / ((q : ℝ) * fareyOrder H))
    (hc2 : 1 / ((q : ℝ) * fareyOrder H) ≤ 1 / 2) :
    principalArcMass N Y H B q ≤ 2 * ((q : ℝ) * Y) / Real.log N ^ (2 * B) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set c := 1 / ((q : ℝ) * fareyOrder H) with hc
  set δ := Real.log N ^ (2 * B) / ((q : ℝ) * Y) with hd
  have hδpos : 0 < δ := by
    rw [hd]
    positivity
  have hcpos : 0 < c := lt_of_lt_of_le hδpos hδc
  have hset : puncturedEnvelope N Y H B q = Set.Icc (-c) (-δ) ∪ Set.Icc δ c := by
    unfold puncturedEnvelope
    rw [if_pos hqB, ← hc, ← hd]
    ext t
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h4 : t ≤ -δ
      · exact Or.inl ⟨h1, h4⟩
      · push_neg at h4
        refine Or.inr ⟨?_, h2⟩
        by_contra h5
        push_neg at h5
        exact h3 ⟨h4, h5⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨h1, by linarith [le_of_lt hδpos]⟩, ?_⟩
        intro hcon
        linarith [hcon.1, hcon.2, h2]
      · refine ⟨⟨by linarith [le_of_lt hδpos], h2⟩, ?_⟩
        intro hcon
        linarith [hcon.1, hcon.2, h1]
  have hFcont : Continuous (fun t : ℝ => ‖secondModel Y t‖ ^ 2) := by
    unfold secondModel phase
    fun_prop
  have hmass := principalArcMass_le_integral489b (N := N) (Y := Y) (H := H) (B := B)
    (q := q) hq
  rw [hset] at hmass
  have hdisj : Disjoint (Set.Icc (-c) (-δ)) (Set.Icc δ c) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    linarith [h1.2, h2.1]
  have hsplit : ∫ t in (Set.Icc (-c) (-δ) ∪ Set.Icc δ c), ‖secondModel Y t‖ ^ 2 =
      (∫ t in Set.Icc (-c) (-δ), ‖secondModel Y t‖ ^ 2) +
        ∫ t in Set.Icc δ c, ‖secondModel Y t‖ ^ 2 :=
    setIntegral_union (μ := volume) hdisj measurableSet_Icc hFcont.integrableOn_Icc
      hFcont.integrableOn_Icc
  rw [hsplit] at hmass
  have hleft : ∫ t in Set.Icc (-c) (-δ), ‖secondModel Y t‖ ^ 2 ≤ δ⁻¹ - c⁻¹ := by
    rw [setIntegral_Icc_eq489b _ (by linarith : -c ≤ -δ)]
    have hmono := intervalIntegral.integral_mono_on (by linarith : -c ≤ -δ)
      (hFcont.intervalIntegrable (-c) (-δ))
      ((continuousOn_inv_sq489b (by
        rw [Set.uIcc_of_le (by linarith : -c ≤ -δ)]
        simp only [Set.mem_Icc]
        intro h
        linarith [h.2, hδpos])).intervalIntegrable (μ := volume))
      (by
        intro t ht
        have ht1 : t ≤ -δ := ht.2
        have ht2 : -c ≤ t := ht.1
        have htabs : |t| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hc2]
        have ht0 : t ≠ 0 := by
          intro h0
          rw [h0] at ht1
          linarith [hδpos]
        exact secondModel_sq_le_inv_sq489b htabs ht0)
    have hval : (-c)⁻¹ - (-δ)⁻¹ = δ⁻¹ - c⁻¹ := by
      rw [inv_neg, inv_neg]
      ring
    rwa [integral_inv_sq489b (by
      rw [Set.uIcc_of_le (by linarith : -c ≤ -δ)]
      simp only [Set.mem_Icc]
      intro h
      linarith [h.2, hδpos]), hval] at hmono
  have hright : ∫ t in Set.Icc δ c, ‖secondModel Y t‖ ^ 2 ≤ δ⁻¹ - c⁻¹ := by
    rw [setIntegral_Icc_eq489b _ hδc]
    have hmono := intervalIntegral.integral_mono_on hδc
      (hFcont.intervalIntegrable δ c)
      ((continuousOn_inv_sq489b (by
        rw [Set.uIcc_of_le hδc]
        simp only [Set.mem_Icc]
        intro h
        linarith [h.1, hδpos])).intervalIntegrable (μ := volume))
      (by
        intro t ht
        have htabs : |t| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2, hc2]
        have ht0 : t ≠ 0 := by
          intro h0
          rw [h0] at ht
          linarith [hδpos, ht.1]
        exact secondModel_sq_le_inv_sq489b htabs ht0)
    rwa [integral_inv_sq489b (by
      rw [Set.uIcc_of_le hδc]
      simp only [Set.mem_Icc]
      intro h
      linarith [h.1, hδpos])] at hmono
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hδinv : δ⁻¹ = ((q : ℝ) * Y) / Real.log N ^ (2 * B) := by
    rw [hd, inv_div]
  have hgoal2 : 2 * (((q : ℝ) * Y) / Real.log N ^ (2 * B)) =
      2 * ((q : ℝ) * Y) / Real.log N ^ (2 * B) := by ring
  linarith [hmass, hleft, hright, hcinv, hδinv, hgoal2]

/-- The principal rational weight is bounded by the reciprocal totient. -/
private lemma rationalWeight_norm_le_inv_totient489b {q : ℕ} (hq : 1 ≤ q) :
    ‖rationalWeight q‖ ≤ ((Nat.totient q : ℝ))⁻¹ := by
  have hpos : 0 < q := by omega
  have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    have h : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hpos
    exact_mod_cast h
  have hphi0 : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
  have hmu : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    have h : ArithmeticFunction.moebius q ^ 2 = if Squarefree q then 1 else 0 :=
      ArithmeticFunction.moebius_sq
    have hreal : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 =
        if Squarefree q then (1 : ℝ) else 0 := by
      have hc := congrArg (fun m : ℤ => (m : ℝ)) h
      push_cast at hc
      simpa using hc
    have hz : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      rw [hreal]
      split_ifs <;> norm_num
    have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      rw [sq_abs]; exact hz
    nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
  unfold rationalWeight
  rw [Complex.norm_div, Complex.norm_intCast, Complex.norm_natCast, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hmu (le_of_lt hphi0)

/-- The squared kernel is bounded by the square of its floor. -/
private lemma secondModel_sq_le_floor_sq489b (Y t : ℝ) :
    ‖secondModel Y t‖ ^ 2 ≤ (⌊Y⌋₊ : ℝ) ^ 2 := by
  have h := secondModel_norm_le_floor489b Y t
  have h0 : (0 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by positivity
  calc ‖secondModel Y t‖ ^ 2 = ‖secondModel Y t‖ * ‖secondModel Y t‖ := by ring
    _ ≤ (⌊Y⌋₊ : ℝ) * (⌊Y⌋₊ : ℝ) := mul_self_le_mul_self (norm_nonneg _) h
    _ = (⌊Y⌋₊ : ℝ) ^ 2 := by ring

/-- Case `q > L ^ B`: the envelope is the whole symmetric interval; the
totient factor supplies the saving. -/
private lemma unpunctured_mass_le_high489b {N Y H B : ℝ} {q : ℕ} {E : ℝ}
    (hq : 1 ≤ q) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hlogN : 0 < Real.log N)
    (hQpos : 0 < fareyOrder H)
    (hqB : ¬ (q : ℝ) ≤ Real.log N ^ B)
    (hc2 : 1 / ((q : ℝ) * fareyOrder H) ≤ 1 / 2)
    (hφ : Real.log N ^ E ≤ (Nat.totient q : ℝ) ^ 2) :
    principalArcMass N Y H B q ≤ 4 * Y / Real.log N ^ E := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set c := 1 / ((q : ℝ) * fareyOrder H) with hc
  set m := (⌊Y⌋₊ : ℝ) with hm
  have hm1 : 1 ≤ m := by
    rw [hm]
    have h : (1:ℕ) ≤ ⌊Y⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast h
  have hmpos : 0 < m := lt_of_lt_of_le one_pos hm1
  have hmY : m ≤ Y := by
    rw [hm]
    exact Nat.floor_le (show (0 : ℝ) ≤ Y by linarith)
  have hcpos : 0 < c := by
    rw [hc]
    exact one_div_pos.mpr (by positivity)
  have hFcont : Continuous (fun t : ℝ => ‖secondModel Y t‖ ^ 2) := by
    unfold secondModel phase
    fun_prop
  have hset : puncturedEnvelope N Y H B q = Set.Icc (-c) c := by
    unfold puncturedEnvelope
    rw [if_neg hqB, ← hc]
    simp
  have hw2 : ‖rationalWeight q‖ ^ 2 ≤ ((Nat.totient q : ℝ) ^ 2)⁻¹ := by
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      have h : 1 ≤ Nat.totient q := Nat.totient_pos.mpr (by omega)
      exact_mod_cast h
    have hphi0 : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
    have h1 : ‖rationalWeight q‖ ≤ ((Nat.totient q : ℝ))⁻¹ :=
      rationalWeight_norm_le_inv_totient489b hq
    have h2 : ‖rationalWeight q‖ ^ 2 ≤ (((Nat.totient q : ℝ))⁻¹) ^ 2 := by
      calc ‖rationalWeight q‖ ^ 2 = ‖rationalWeight q‖ * ‖rationalWeight q‖ := by ring
        _ ≤ ((Nat.totient q : ℝ))⁻¹ * ((Nat.totient q : ℝ))⁻¹ :=
            mul_self_le_mul_self (norm_nonneg _) h1
        _ = (((Nat.totient q : ℝ))⁻¹) ^ 2 := by ring
    have h3 : (((Nat.totient q : ℝ))⁻¹) ^ 2 = ((Nat.totient q : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow]
    linarith [h2, h3.le, h3.ge]
  have hbound4 : ∫ t in Set.Icc (-c) c, ‖secondModel Y t‖ ^ 2 ≤ 4 * m := by
    rw [setIntegral_Icc_eq489b _ (by linarith : -c ≤ c)]
    have hii : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => ‖secondModel Y t‖ ^ 2) volume a b :=
      fun a b => hFcont.intervalIntegrable a b
    by_cases hcM : 1 / m ≤ c
    · have h1 : ∫ t in -c..(-(1 / m)), ‖secondModel Y t‖ ^ 2 ≤ m := by
        have hmono := intervalIntegral.integral_mono_on (by linarith : -c ≤ -(1 / m))
          (hii _ _)
          ((continuousOn_inv_sq489b (by
            rw [Set.uIcc_of_le (by linarith : -c ≤ -(1 / m))]
            simp only [Set.mem_Icc]
            intro h
            have : (0:ℝ) < 1 / m := by positivity
            linarith [h.2])).intervalIntegrable (μ := volume))
          (by
            intro t ht
            have ht1 : t ≤ -(1 / m) := ht.2
            have hm0 : (0:ℝ) < 1 / m := by positivity
            have htabs : |t| ≤ 1 / 2 := by
              rw [abs_le]
              constructor <;> linarith [ht.1, hc2, ht1, hm0]
            have ht0 : t ≠ 0 := by
              intro h0
              rw [h0] at ht1
              have : (0:ℝ) < 1 / m := by positivity
              linarith
            exact secondModel_sq_le_inv_sq489b htabs ht0)
        have hval : ∫ t in -c..(-(1 / m)), (t * t)⁻¹ = -c⁻¹ + m := by
          have hm0 : (0:ℝ) < 1 / m := by positivity
          have hinv : (1 / m)⁻¹ = m := by
            rw [inv_div, div_one]
          rw [integral_inv_sq489b (by
            rw [Set.uIcc_of_le (by linarith : -c ≤ -(1 / m))]
            simp only [Set.mem_Icc]
            intro h
            linarith [h.2, hm0]), inv_neg, inv_neg, hinv, sub_neg_eq_add]
        rw [hval] at hmono
        have hcinv : 0 < c⁻¹ := inv_pos.mpr hcpos
        linarith [hmono, hcinv]
      have hm0 : (0:ℝ) < 1 / m := by positivity
      have h2 : ∫ t in (-(1 / m))..(1 / m), ‖secondModel Y t‖ ^ 2 ≤ 2 * m := by
        have hInt := intervalIntegral.integral_mono_on (by linarith : -(1 / m) ≤ (1 / m))
          (hii _ _) (intervalIntegrable_const (μ := volume))
          (fun t _ => secondModel_sq_le_floor_sq489b Y t)
        have hval : ∫ t in (-(1 / m))..(1 / m), m ^ 2 = m ^ 2 * (2 / m) := by
          rw [intervalIntegral.integral_const]
          ring
        have hsimp : m ^ 2 * (2 / m) = 2 * m := by
          field_simp
        linarith [hInt, hval.le, hsimp.le, hsimp.ge]
      have h3 : ∫ t in (1 / m)..c, ‖secondModel Y t‖ ^ 2 ≤ m := by
        have hmono := intervalIntegral.integral_mono_on hcM (hii _ _)
          ((continuousOn_inv_sq489b (by
            rw [Set.uIcc_of_le hcM]
            simp only [Set.mem_Icc]
            intro h
            linarith [h.1, hm0])).intervalIntegrable (μ := volume))
          (by
            intro t ht
            have htabs : |t| ≤ 1 / 2 := by
              rw [abs_le]
              constructor <;> linarith [ht.1, ht.2, hc2, hm0]
            have ht0 : t ≠ 0 := by
              intro h0
              rw [h0] at ht
              linarith [hm0, ht.1]
            exact secondModel_sq_le_inv_sq489b htabs ht0)
        have hval : ∫ t in (1 / m)..c, (t * t)⁻¹ = m - c⁻¹ := by
          have hm0 : (0:ℝ) < 1 / m := by positivity
          have hinv : (1 / m)⁻¹ = m := by
            rw [inv_div, div_one]
          rw [integral_inv_sq489b (by
            rw [Set.uIcc_of_le hcM]
            simp only [Set.mem_Icc]
            intro h
            linarith [h.1, hm0]), hinv]
        rw [hval] at hmono
        have hcinv : 0 < c⁻¹ := inv_pos.mpr hcpos
        linarith [hmono, hcinv]
      have e1 := intervalIntegral.integral_add_adjacent_intervals
        (hii (-c) (-(1 / m))) (hii (-(1 / m)) c)
      have e2 := intervalIntegral.integral_add_adjacent_intervals
        (hii (-(1 / m)) (1 / m)) (hii (1 / m) c)
      rw [← e1, ← e2]
      linarith [h1, h2, h3]
    · -- The middle interval already contains the whole range.
      have hInt := intervalIntegral.integral_mono_on (by linarith : -c ≤ c)
        (hii _ _) (intervalIntegrable_const (μ := volume))
        (fun t _ => secondModel_sq_le_floor_sq489b Y t)
      have hval : ∫ t in -c..c, m ^ 2 = m ^ 2 * (2 * c) := by
        rw [intervalIntegral.integral_const]
        ring
      have hsmall : m ^ 2 * (2 * c) ≤ 2 * m := by
        have hcm : c * m < 1 := by
          have h2 : c < 1 / m := not_le.mp hcM
          rw [lt_div_iff₀ hmpos] at h2
          linarith
        nlinarith [hcm, hmpos, hcpos]
      linarith [hInt, hval.le, hsmall]
  have hInt_nonneg : (0:ℝ) ≤ ∫ t in Set.Icc (-c) c, ‖secondModel Y t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _)
  have hmass_eq : principalArcMass N Y H B q =
      ∫ t in Set.Icc (-c) c, ‖rationalWeight q * secondModel Y t‖ ^ 2 := by
    unfold principalArcMass
    rw [hset]
  have hconst : ∫ t in Set.Icc (-c) c, ‖rationalWeight q * secondModel Y t‖ ^ 2 =
      ‖rationalWeight q‖ ^ 2 * ∫ t in Set.Icc (-c) c, ‖secondModel Y t‖ ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    simp only [norm_mul, mul_pow]
  have hLpos : 0 < Real.log N ^ E := Real.rpow_pos_of_pos hlogN E
  have hφpos : 0 < (Nat.totient q : ℝ) ^ 2 := by
    have h : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have h2 : (0:ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast h
    positivity
  have hφinv : ((Nat.totient q : ℝ) ^ 2)⁻¹ ≤ (Real.log N ^ E)⁻¹ :=
    (inv_le_inv₀ hφpos hLpos).mpr hφ
  have hstep1 : ‖rationalWeight q‖ ^ 2 * (∫ t in Set.Icc (-c) c, ‖secondModel Y t‖ ^ 2) ≤
      ((Nat.totient q : ℝ) ^ 2)⁻¹ * (4 * m) :=
    mul_le_mul hw2 hbound4 hInt_nonneg (by positivity)
  have hstep2 : ((Nat.totient q : ℝ) ^ 2)⁻¹ * (4 * m) ≤
      (Real.log N ^ E)⁻¹ * (4 * Y) := by
    apply mul_le_mul hφinv _ (by positivity) (le_of_lt (inv_pos.mpr hLpos))
    linarith
  have hstep3 : (Real.log N ^ E)⁻¹ * (4 * Y) = 4 * Y / Real.log N ^ E := by
    rw [inv_eq_one_div]
    ring
  rw [hmass_eq, hconst]
  linarith [hstep1, hstep2, hstep3.le, hstep3.ge]

/-- LEAF. Page 47 following display 15: only the principal rational term.
This is an elementary geometric sum tail estimate, separate from characters. -/
theorem principal_arc_bound :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
      principalArcMass N (localization N η) (windowLength N η) (arcExponent η A) q ≤
        C * localization N η / Real.log N ^ (2 * A + 3) := by
  refine ⟨1, one_pos, ?_⟩
  intro η A hη hη1 hA
  refine ⟨4, Real.exp 100, by norm_num, ?_⟩
  intro N hN q hq hqQ
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 100) hN
  have hexp1 : (1 : ℝ) < Real.exp 100 := by
    have h := Real.exp_lt_exp.mpr (by norm_num : (0:ℝ) < 100)
    simpa using h
  have hNlt : (1 : ℝ) < N := lt_of_lt_of_le hexp1 hN
  have hN1 : 1 ≤ N := le_of_lt hNlt
  have hL100 : 100 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 100) hN
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log N := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith
  have hlen : 7 / 36 ≤ lengthExponent η := by
    unfold lengthExponent
    nlinarith [hη]
  have hH16 : 16 ≤ windowLength N η := by
    unfold windowLength
    have hstep1 : Real.exp (175 / 9) ≤ N ^ (7 / 36 : ℝ) := by
      have h2 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos 100)) hN
        (by norm_num : (0:ℝ) ≤ 7 / 36)
      have h3 : (Real.exp 100) ^ (7 / 36 : ℝ) = Real.exp (175 / 9) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
        norm_num
      rwa [h3] at h2
    have hstep2 : N ^ (7 / 36 : ℝ) ≤ N ^ lengthExponent η :=
      Real.rpow_le_rpow_of_exponent_le hN1 hlen
    have hstep3 : (16 : ℝ) ≤ Real.exp (175 / 9) := by
      have h4 : Real.log 16 ≤ 175 / 9 := by
        have h5 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
        linarith
      exact (Real.log_le_iff_le_exp (x := 16) (y := 175 / 9) (by norm_num)).mp h4
    linarith
  have hQ2 : 2 ≤ fareyOrder (windowLength N η) := by
    unfold fareyOrder
    have h4 : (4 : ℝ) ≤ Real.sqrt (windowLength N η) := by
      have hsq : (4:ℝ) ^ 2 ≤ (Real.sqrt (windowLength N η)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : (0:ℝ) ≤ windowLength N η)]
        linarith
      nlinarith [Real.sqrt_nonneg (windowLength N η), hsq]
    linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc2 : 1 / ((q : ℝ) * fareyOrder (windowLength N η)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hQ2, hq1]
  have hY1 : (1 : ℝ) ≤ localization N η := by
    unfold localization
    exact Real.one_le_rpow hN1 (by linarith : (0:ℝ) ≤ 7 / 12 + η)
  have hYpos : 0 < localization N η := lt_of_lt_of_le one_pos hY1
  have hexpB : 2 * A + 3 ≤ arcExponent η A := by
    unfold arcExponent
    have h3 : 0 < 2 * A + 25 := by linarith
    rw [show (3:ℝ) / η * (2 * A + 25) = 3 * (2 * A + 25) / η by field_simp]
    rw [le_div_iff₀ hη]
    nlinarith [hη1, hη, hA]
  have hexpB2 : 2 * (2 * A + 3) ≤ arcExponent η A := by
    unfold arcExponent
    have h3 : 0 < 2 * A + 25 := by linarith
    rw [show (3:ℝ) / η * (2 * A + 25) = 3 * (2 * A + 25) / η by field_simp]
    rw [le_div_iff₀ hη]
    nlinarith [hη1, hη, hA]
  have hLB : Real.log N ^ (2 * A + 3) ≤ Real.log N ^ arcExponent η A :=
    Real.rpow_le_rpow_of_exponent_le hL1 hexpB
  have hP2 : Real.log N ^ (3 : ℝ) ≤ Real.log N ^ (2 * A + 3) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP3 : (2 : ℝ) ≤ Real.log N ^ (2 * A + 3) := by
    have hstep : Real.log N ^ (3 : ℝ) ≤ Real.log N ^ (2 * A + 3) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (3:ℝ) ≤ 2 * A + 3)
    have hbig : (2 : ℝ) ≤ Real.log N ^ (3 : ℝ) := by
      have h3eq : Real.log N ^ (3 : ℝ) = (Real.log N) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3eq]
      have hp1 : (100:ℝ) * 100 ≤ Real.log N * Real.log N :=
        mul_self_le_mul_self (by norm_num) hL100
      have hp2 : (100:ℝ) * 100 * 100 ≤ (Real.log N * Real.log N) * Real.log N :=
        mul_le_mul hp1 hL100 (by norm_num) (by positivity)
      calc (2:ℝ) ≤ 100 * 100 * 100 := by norm_num
        _ ≤ (Real.log N * Real.log N) * Real.log N := hp2
        _ = (Real.log N) ^ 3 := by ring
    linarith [hstep, hbig]
  have hcmp : (q : ℝ) ≤ Real.log N ^ arcExponent η A →
      2 * ((q : ℝ) * localization N η) / Real.log N ^ (2 * arcExponent η A) ≤
      4 * localization N η / Real.log N ^ (2 * A + 3) := by
    intro hqB
    have hB2 : Real.log N ^ (2 * arcExponent η A) =
        Real.log N ^ arcExponent η A * Real.log N ^ arcExponent η A := by
      rw [show (2 * arcExponent η A) = arcExponent η A + arcExponent η A by ring,
        Real.rpow_add hLpos]
    have hLA : 0 < Real.log N ^ (2 * A + 3) := Real.rpow_pos_of_pos hLpos _
    have hLBpos : 0 < Real.log N ^ arcExponent η A := Real.rpow_pos_of_pos hLpos _
    rw [hB2, div_le_div_iff₀ (by positivity) hLA]
    have h1 : (q : ℝ) * Real.log N ^ (2 * A + 3) ≤
        Real.log N ^ arcExponent η A * Real.log N ^ arcExponent η A := by
      have hqa : (q : ℝ) ≤ Real.log N ^ arcExponent η A := hqB
      have hb : Real.log N ^ (2 * A + 3) ≤ Real.log N ^ arcExponent η A := hLB
      nlinarith [hqa, hb, hq0, hLA, hLBpos]
    have hY0 : (0 : ℝ) ≤ localization N η := le_of_lt hYpos
    nlinarith [h1, hY0, hLA]
  by_cases hqB : (q : ℝ) ≤ Real.log N ^ arcExponent η A
  · by_cases hδc : Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η) ≤
        1 / ((q : ℝ) * fareyOrder (windowLength N η))
    · have h1 := punctured_mass_le_low489b (N := N) (Y := localization N η)
        (H := windowLength N η) (B := arcExponent η A) (q := q) hq hYpos hLpos hqB hδc hc2
      linarith [h1, hcmp hqB]
    · have hzero : principalArcMass N (localization N η) (windowLength N η) (arcExponent η A) q = 0 := by
        have hgt : 1 / ((q : ℝ) * fareyOrder (windowLength N η)) <
            Real.log N ^ (2 * arcExponent η A) / ((q : ℝ) * localization N η) := not_le.mp hδc
        have hemp : puncturedEnvelope N (localization N η) (windowLength N η)
            (arcExponent η A) q = ∅ := by
          unfold puncturedEnvelope
          rw [if_pos hqB]
          ext t
          simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩
          exact h3 ⟨by linarith [hgt, h1], by linarith [hgt, h2]⟩
        unfold principalArcMass
        rw [hemp]
        simp
      rw [hzero]
      have : (0:ℝ) ≤ 4 * localization N η / Real.log N ^ (2 * A + 3) := by positivity
      linarith
  · have hqLB : Real.log N ^ arcExponent η A < (q : ℝ) := not_le.mp hqB
    have hφ : Real.log N ^ (2 * A + 3) ≤ (Nat.totient q : ℝ) ^ 2 := by
      have ht := totient_sq_bound489b q hq
      have hPP : Real.log N ^ (2 * A + 3) * Real.log N ^ (2 * A + 3) ≤
          Real.log N ^ arcExponent η A := by
        rw [← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hexpB2])
      have h1 : Real.log N ^ (2 * A + 3) * Real.log N ^ (2 * A + 3) <
          2 * (Nat.totient q : ℝ) ^ 2 := by linarith [hPP, hqLB, ht]
      have ht0 : (0 : ℝ) ≤ (Nat.totient q : ℝ) ^ 2 := by positivity
      nlinarith [h1, hP3, ht0]
    have h1 := unpunctured_mass_le_high489b (N := N) (Y := localization N η)
      (H := windowLength N η) (B := arcExponent η A) (q := q) (E := 2 * A + 3)
      hq hYpos hY1 hLpos (by linarith : 0 < fareyOrder (windowLength N η)) hqB hc2 hφ
    linarith [h1]


/-! ### Helpers for the character expansion (remainder_to_good) -/

private lemma phase_add489b (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_nat_div_eq_stdAddChar489b {q : ℕ} [NeZero q] (m : ℕ) :
    phase ((m : ℝ) / q) = ZMod.stdAddChar (m : ZMod q) := by
  have hm : ((m : ℤ) : ZMod q) = (m : ZMod q) := by simp
  rw [← hm, ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

private lemma char_inv_apply_inv489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {m : ZMod q} (hm : IsUnit m) :
    χ⁻¹ (m⁻¹) = χ m := by
  rw [MulChar.inv_apply_eq_inv']
  have hmul : χ (m⁻¹) * χ m = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit m hm, map_one]
  exact (eq_inv_of_mul_eq_one_right hmul).symm

private lemma gaussSum_norm_le489b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ Real.sqrt q := by
  classical
  let e136 : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let G : ZMod q → ℂ := fun a => gaussSum χ (e136.mulShift a)
  have hortho (t : ZMod q) : ∑ a : ZMod q, e136 (t * a) = if t = 0 then (q : ℂ) else 0 := by
    by_cases ht : t = 0
    · simp [ht, e136]
    · rw [ite_eq_right ht]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  have hstar (x : ZMod q) : star (e136 x) = e136 (-x) := by
    simpa [e136, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv] using
      (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))).symm
  have henergy : (∑ a : ZMod q, G a * star (G a)) =
      q * ∑ x : ZMod q, χ x * star (χ x) := by
    simp only [G, gaussSum, star_sum, star_mul, AddChar.mulShift_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hterm (a y : ZMod q) :
        χ x * e136 (a * x) * (star (e136 (a * y)) * star (χ y)) =
          (χ x * star (χ y)) * e136 ((x - y) * a) := by
      rw [hstar]
      calc
        _ = (χ x * star (χ y)) * (e136 (a * x) * e136 (-(a * y))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2 <;> ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hortho]
    simp [sub_eq_zero, mul_ite]
    ring
  have hchars : (∑ x : ZMod q, χ x * star (χ x)) = (q.totient : ℂ) := by
    have ht (x : ZMod q) : χ x * star (χ x) = (1 : DirichletCharacter ℂ q) x := by
      by_cases hx : IsUnit x
      · change χ x * (starRingEnd ℂ) (χ x) = _
        rw [Complex.mul_conj', ← hx.unit_spec, χ.unit_norm_eq_one]
        simp [MulChar.one_apply hx]
      · simp [MulChar.map_nonunit _ hx]
    simp_rw [ht]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  rw [hchars] at henergy
  change (∑ a : ZMod q, G a * (starRingEnd ℂ) (G a)) = _ at henergy
  simp_rw [Complex.mul_conj'] at henergy
  have hreal : (∑ a : ZMod q, ‖G a‖ ^ 2) = (q : ℝ) * q.totient := by
    exact_mod_cast henergy
  have hunit (u : (ZMod q)ˣ) : ‖G u‖ = ‖gaussSum χ e136‖ := by
    dsimp [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have htriv : (∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re) = (q.totient : ℝ) := by
    have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    have hh := congrArg (fun z : ℂ => Complex.reCLM z) h
    rw [map_sum] at hh
    simpa using hh
  have hlow : (q.totient : ℝ) * ‖gaussSum χ e136‖ ^ 2 ≤ ∑ a : ZMod q, ‖G a‖ ^ 2 := by
    calc
      _ = ∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re * ‖gaussSum χ e136‖ ^ 2 := by
        rw [← Finset.sum_mul, htriv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · rw [← ha.unit_spec, MulChar.one_apply (Units.isUnit ha.unit), Complex.one_re, one_mul,
            hunit]
        · rw [MulChar.map_nonunit _ ha, Complex.zero_re, zero_mul]
          positivity
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  change ‖gaussSum χ e136‖ ^ 2 ≤ (q : ℝ)
  rw [hreal] at hlow
  nlinarith

private lemma stdAddChar_eq_sum_gauss489b {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) :
    ZMod.stdAddChar m = (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * gaussSum χ ZMod.stdAddChar := by
  unfold gaussSum
  have h_inner : ∀ χ : DirichletCharacter ℂ q,
      χ m⁻¹ * ∑ a : ZMod q, χ a * ZMod.stdAddChar a =
      ∑ a : ZMod q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) := by
    intro χ
    rw [Finset.mul_sum]
  simp_rw [h_inner]
  rw [Finset.sum_comm]
  have h_sum : ∀ a : ZMod q,
      ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * (χ a * ZMod.stdAddChar a) =
      (∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a) * ZMod.stdAddChar a := by
    intro a
    have : (fun χ : DirichletCharacter ℂ q => χ m⁻¹ * (χ a * ZMod.stdAddChar a)) =
        (fun χ : DirichletCharacter ℂ q => (χ m⁻¹ * χ a) * ZMod.stdAddChar a) := by
      ext χ
      rw [mul_assoc]
    rw [this, Finset.sum_mul]
  simp_rw [h_sum]
  have h_char_sum : ∀ a : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ m⁻¹ * χ a =
      if m = a then (q.totient : ℂ) else 0 := by
    intro a
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm]
  simp_rw [h_char_sum]
  have h_eval : ∑ a : ZMod q, (if m = a then (q.totient : ℂ) else 0) * ZMod.stdAddChar a =
      (q.totient : ℂ) * ZMod.stdAddChar m := by
    rw [Finset.sum_eq_single m]
    · split_ifs with h_if
      · rfl
      · contradiction
    · intro b _ hb
      split_ifs with h_if
      · exact False.elim (hb h_if.symm)
      · rw [zero_mul]
    · intro h
      exfalso
      exact h (Finset.mem_univ m)
  rw [h_eval, ← mul_assoc]
  have h_div : (1 / (q.totient : ℂ)) * (q.totient : ℂ) = 1 := by
    rw [one_div, inv_mul_cancel₀]
    have h_totient_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
    exact_mod_cast ne_of_gt h_totient_pos
  rw [h_div, one_mul]

private lemma stdAddChar_eq_sum_gauss_inv489b {q : ℕ} [NeZero q] {m : ZMod q} (hm : IsUnit m) :
    ZMod.stdAddChar m = (1 / (q.totient : ℂ)) *
      ∑ ψ : DirichletCharacter ℂ q, ψ m * gaussSum ψ⁻¹ ZMod.stdAddChar := by
  rw [stdAddChar_eq_sum_gauss489b hm]
  congr 1
  symm
  refine Finset.sum_bij (fun ψ _ => ψ⁻¹) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ψ₁ _ ψ₂ _ h
    simpa using congrArg (fun z : DirichletCharacter ℂ q => z⁻¹) h
  · intro χ _
    exact ⟨χ⁻¹, Finset.mem_univ _, inv_inv χ⟩
  · intro ψ _
    rw [char_inv_apply_inv489b ψ hm]

private lemma ramanujan_coprime489b {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q), phase ((a : ℝ) * b / q) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  classical
  let c : ℕ → ℂ := fun n => ∑ b ∈ (Finset.range n).filter (fun b => Nat.Coprime b n), phase ((a : ℝ)*b/n)
  have hfiber : ∀ n : ℕ, 0 < n → ∀ d ∈ n.divisors,
      (∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), phase ((a : ℝ)*b/n)) = c (n/d) := by
    intro n hn d hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    obtain ⟨r, rfl⟩ := Nat.dvd_of_mem_divisors hd
    rw [Nat.mul_div_cancel_left r hd0]
    dsimp [c]
    symm
    apply Finset.sum_bij (fun b _ => d*b)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨by nlinarith [hb.1], ?_⟩
      rw [Nat.gcd_mul_left, show Nat.gcd r b=1 from hb.2.symm, mul_one]
    · intro b hb b' hb' he
      exact Nat.eq_of_mul_eq_mul_left hd0 he
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      have hdb : d ∣ b := hb.2 ▸ Nat.gcd_dvd_right (d*r) b
      obtain ⟨u, rfl⟩ := hdb
      refine ⟨u, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact (Nat.mul_lt_mul_left hd0).mp hb.1
      · rw [Nat.gcd_mul_left] at hb
        have hg : Nat.gcd r u = 1 := by nlinarith [hb.2]
        exact (show Nat.Coprime r u from hg).symm
    · intro b hb
      have hr0 : r ≠ 0 := by intro hr; subst r; simp at hn
      have hr0R : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
      push_cast
      field_simp [hr0R]
  have hgroup : ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, c d) =
      ∑ b ∈ Finset.range n, phase ((a : ℝ)*b/n) := by
    intro n hn
    rw [← Nat.sum_div_divisors n c]
    calc (∑ d ∈ n.divisors, c (n/d)) = ∑ d ∈ n.divisors,
        ∑ b ∈ (Finset.range n).filter (fun b => Nat.gcd n b = d), phase ((a : ℝ)*b/n) := by
          apply Finset.sum_congr rfl
          intro d hd; exact (hfiber n hn d hd).symm
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun b hb => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n b, by omega⟩) _
  have htotal : ∀ n : ℕ, 0 < n → n ∣ q →
      (∑ b ∈ Finset.range n, phase ((a : ℝ)*b/n)) = if n=1 then 1 else 0 := by
    intro n hn hnq
    by_cases hn1 : n=1
    · subst n; simp [phase]
    · rw [ite_eq_right hn1]
      have hac : Nat.Coprime a n := ha.of_dvd_right hnq
      have hp : IsPrimitiveRoot (phase ((a : ℝ)/n)) n := by
        convert Complex.isPrimitiveRoot_exp_of_coprime a n (by omega) hac using 1
        unfold phase; push_cast; ring
      have hepow : ∀ b : ℕ, phase ((a : ℝ)*b/n) = phase ((a : ℝ)/n)^b := by
        intro b
        induction b with
        | zero => simp [phase]
        | succ b ih =>
            have hcast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
            have harg : (a : ℝ) * ((b : ℝ) + 1) / n = ((a : ℝ) * b / n) + ((a : ℝ) / n) := by
              field_simp
            rw [hcast, harg, phase_add489b, ih, pow_succ]
      simp_rw [hepow]
      exact hp.geom_sum_eq_zero (by omega)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := c) (g := fun n => if n=1 then (1 : ℂ) else 0) {n | n ∣ q}
    (fun m n hmn hn => hmn.trans hn)).mp
      (fun n hn hnq => (hgroup n hn).trans (htotal n hn hnq)) q (by omega) (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal (fun d r => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if r=1 then 1 else 0))] at hinv
  have hs : (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if q/d=1 then 1 else 0)) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega), ite_eq_left rfl, mul_one]
    · intro d hd hdq
      have hd' := Nat.dvd_of_mem_divisors hd
      have hneq : q/d ≠ 1 := by
        intro h
        have := Nat.div_mul_cancel hd'
        rw [h, one_mul] at this
        exact hdq this
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact False.elim (h (Nat.mem_divisors_self q (by omega)))
  rw [hs] at hinv
  exact hinv.symm

private lemma gaussSum_one489b {q : ℕ} [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have hsum : gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase ((1 : ℝ) * a / q) := by
    unfold gaussSum
    rw [Finset.sum_filter]
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a _
      exact Finset.mem_range.mpr a.val_lt
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro b hb
      refine ⟨(b : ZMod q), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    · intro a _
      have hcop : IsUnit a ↔ Nat.Coprime a.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      by_cases ha : IsUnit a
      · rw [MulChar.one_apply ha, one_mul, if_pos (hcop.mp ha)]
        have he := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he
        rw [he]
        unfold phase
        congr 1
        push_cast
        ring
      · rw [MulChar.map_nonunit _ ha, zero_mul, if_neg (fun h => ha (hcop.mpr h))]
  rw [hsum]
  simpa using ramanujan_coprime489b (q := q) (a := 1) (NeZero.pos q) (Nat.coprime_one_left q)

private lemma coprime_sum_charSum489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Y t : ℝ) :
    ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
        (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) * phase ((k : ℝ) * t)
      = characterSum χ Y t + (if χ = 1 then secondModel Y t else 0) := by
  classical
  have hWi : characterSum χ Y t + (if χ = 1 then secondModel Y t else 0)
      = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) * phase ((k : ℝ) * t) := by
    unfold characterSum secondModel
    by_cases hχ : χ = 1
    · subst hχ
      simp only [if_true]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp only [hχ, if_false, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hχ, if_false, sub_zero]
  rw [hWi]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊Y⌋₊) (fun k => Nat.Coprime k q)]
  have hzero : ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
      (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) * phase ((k : ℝ) * t) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnc : ¬ Nat.Coprime k q := (Finset.mem_filter.mp hk).2
    have hnotunit : ¬ IsUnit (k : ZMod q) := by
      intro hu
      exact hnc ((ZMod.isUnit_iff_coprime k q).mp hu)
    rw [MulChar.map_nonunit χ hnotunit, mul_zero, zero_mul]
  rw [hzero, add_zero]

private lemma secondSum_char_expansion489b {q : ℕ} [NeZero q] (hq : 1 ≤ q) (a : ℕ)
    (ha : Nat.Coprime a q) (Y t : ℝ) :
    secondSum Y ((a : ℝ) / q + t) =
      ((1 : ℂ) / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar * characterSum χ Y t)
      + rationalWeight q * secondModel Y t
      + ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) *
            phase ((k : ℝ) * ((a : ℝ) / q + t)) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hphase (k : ℕ) :
      phase ((k : ℝ) * ((a : ℝ) / q + t)) =
        phase (((k * a : ℕ) : ℝ) / q) * phase ((k : ℝ) * t) := by
    rw [← phase_add489b]
    congr 1
    push_cast
    field_simp
  have hexp (k : ℕ) (hk : Nat.Coprime k q) :
      phase (((k * a : ℕ) : ℝ) / q) =
        ((1 : ℂ) / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q) * χ (k : ZMod q) *
              gaussSum (χ⁻¹) ZMod.stdAddChar := by
    rw [phase_nat_div_eq_stdAddChar489b (q := q) (m := k * a)]
    have hcast : ((k * a : ℕ) : ZMod q) = (k : ZMod q) * (a : ZMod q) := by
      push_cast; ring
    rw [hcast]
    have hka : Nat.Coprime (k * a) q :=
      (Nat.coprime_mul_iff_left).mpr ⟨hk, ha⟩
    have hunit : IsUnit ((k : ZMod q) * (a : ZMod q)) := by
      rw [← hcast]
      exact (ZMod.isUnit_iff_coprime (k * a) q).mpr hka
    rw [stdAddChar_eq_sum_gauss_inv489b hunit]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    rw [map_mul]
    ring
  have hcop_sum :
      (∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
        (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t)))
      = ((1 : ℂ) / (Nat.totient q : ℂ)) *
        (∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar * characterSum χ Y t)
        + rationalWeight q * secondModel Y t := by
    have h1 :
        (∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t)))
        = ((1 : ℂ) / (Nat.totient q : ℂ)) *
          ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
              (∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
                (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) * phase ((k : ℝ) * t)) := by
      calc
        (∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
            (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t)))
            = ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
                ((1 : ℂ) / (Nat.totient q : ℂ)) *
                  ∑ χ : DirichletCharacter ℂ q,
                    χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
                      ((ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
                        phase ((k : ℝ) * t)) := by
                apply Finset.sum_congr rfl
                intro k hk
                have hk_cop : Nat.Coprime k q := (Finset.mem_filter.mp hk).2
                rw [hphase k, hexp k hk_cop]
                simp only [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro χ _
                ring
        _ = ((1 : ℂ) / (Nat.totient q : ℂ)) *
              ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
                ∑ χ : DirichletCharacter ℂ q,
                  χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
                    ((ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
                      phase ((k : ℝ) * t)) := by
              rw [Finset.mul_sum]
        _ = ((1 : ℂ) / (Nat.totient q : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q,
                ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
                  χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
                    ((ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
                      phase ((k : ℝ) * t)) := by
              rw [Finset.sum_comm]
        _ = ((1 : ℂ) / (Nat.totient q : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q,
                χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
                  (∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => Nat.Coprime k q),
                    (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
                      phase ((k : ℝ) * t)) := by
              congr 1
              apply Finset.sum_congr rfl
              intro χ _
              rw [Finset.mul_sum]
    rw [h1]
    rw [Finset.sum_congr rfl (fun χ _ => by rw [coprime_sum_charSum489b χ Y t])]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    have hite :
        (∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q) * gaussSum (χ⁻¹) ZMod.stdAddChar *
            (if χ = 1 then secondModel Y t else 0))
        = (ArithmeticFunction.moebius q : ℂ) * secondModel Y t := by
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
      · have hunit_a : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
        have hone : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply hunit_a
        simp only [if_true, inv_one, gaussSum_one489b, hone, one_mul]
      · intro χ _ hχ
        simp [hχ]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hite]
    unfold rationalWeight
    ring
  unfold secondSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊Y⌋₊) (fun k => Nat.Coprime k q)]
  rw [hcop_sum]

/-- Page 44 display 3: integer exponential orthogonality on a full period. -/
private lemma integer_period_integral489b (n : ℤ) (a : ℝ) :
    (∫ x in Set.Icc a (a + 1), Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)))
      = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      have hreal : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by exact_mod_cast hn)
      rw [show (2 * Real.pi * Complex.I * (n : ℂ)) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hreal) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    apply div_eq_zero_iff.mpr
    left
    rw [sub_eq_zero]
    have heq : (2 * (Real.pi : ℂ) * Complex.I * n) * ((a + 1 : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * n) * (a : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Page 44 display 3: conjugating one integer phase leaves the difference frequency. -/
private lemma phase_conjugate_product489b (n m : ℕ) (x : ℝ) :
    phase ((n : ℝ) * x) * (starRingEnd ℂ) (phase ((m : ℝ) * x)) =
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  norm_num
  rw [map_ofNat]
  ring

/-- Page 44 display 3: finite Parseval, with an arbitrary real period start.
This statement has no prime hypothesis and no infinite Fourier series. -/
private lemma finite_parseval489b (s : Finset ℕ) (w : ℕ → ℂ) (a : ℝ) :
    (∫ x in Set.Icc a (a + 1), ‖∑ n ∈ s, w n * phase ((n : ℝ) * x)‖ ^ 2) =
      ∑ n ∈ s, ‖w n‖ ^ 2 := by
  classical
  have hpoint (x : ℝ) : ((‖∑ n ∈ s, w n * phase ((n : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, (w n * (starRingEnd ℂ) (w m)) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    calc ((‖∑ n ∈ s, w n * phase ((n : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
        (∑ n ∈ s, w n * phase ((n : ℝ) * x)) *
          (starRingEnd ℂ) (∑ m ∈ s, w m * phase ((m : ℝ) * x)) := by
            simpa only [Complex.ofReal_pow] using
              (Complex.mul_conj' (∑ n ∈ s, w n * phase ((n : ℝ) * x))).symm
      _ = ∑ n ∈ s, ∑ m ∈ s,
          (w n * phase ((n : ℝ) * x)) * ((starRingEnd ℂ) (w m) * (starRingEnd ℂ) (phase ((m : ℝ) * x))) := by
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mul_sum]
            simp only [map_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro m hm
        calc _ = (w n * (starRingEnd ℂ) (w m)) *
            (phase ((n : ℝ) * x) * (starRingEnd ℂ) (phase ((m : ℝ) * x))) := by ring
          _ = _ := by rw [phase_conjugate_product489b]
  have hint (n m : ℕ) : IntegrableOn (fun x : ℝ => (w n * (starRingEnd ℂ) (w m)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)))
      (Set.Icc a (a + 1)) volume := by
    apply Continuous.integrableOn_Icc
    fun_prop
  have hsums (n : ℕ) : IntegrableOn (fun x : ℝ => ∑ m ∈ s, (w n * (starRingEnd ℂ) (w m)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)))
      (Set.Icc a (a + 1)) volume := by
    exact integrable_finsetSum s (fun m _ => hint n m)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc (∫ x in Set.Icc a (a + 1), ((‖∑ n ∈ s, w n * phase ((n : ℝ) * x)‖ ^ 2 : ℝ) : ℂ)) =
      ∫ x in Set.Icc a (a + 1), ∑ n ∈ s, ∑ m ∈ s, (w n * (starRingEnd ℂ) (w m)) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑ n ∈ s, ∑ m ∈ s, ∫ x in Set.Icc a (a + 1), (w n * (starRingEnd ℂ) (w m)) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
      rw [integral_finsetSum s (fun n _ => hsums n)]
      apply Finset.sum_congr rfl
      intro n hn
      exact integral_finsetSum s (fun m _ => hint n m)
    _ = ∑ n ∈ s, ∑ m ∈ s, (w n * (starRingEnd ℂ) (w m)) * (if n = m then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      rw [integral_const_mul, integer_period_integral489b]
      congr 2
      apply propext
      exact_mod_cast (sub_eq_zero : (n : ℤ) - m = 0 ↔ (n : ℤ) = m)
    _ = ((∑ n ∈ s, ‖w n‖ ^ 2 : ℝ) : ℂ) := by
      simp [Finset.sum_ite_eq', Complex.mul_conj', apply_ite]



private lemma characterSum_parseval489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    ∫ t in Set.Icc (-1/2 : ℝ) (1/2), ‖characterSum χ Y t‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
          (if χ = 1 then (1 : ℂ) else 0)‖ ^ 2 := by
  have h := finite_parseval489b (Finset.Icc 1 ⌊Y⌋₊)
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
      (if χ = 1 then (1 : ℂ) else 0)) (-1/2)
  have h' : (-1/2 : ℝ) + 1 = 1/2 := by norm_num
  rw [← h']
  convert h using 2
  ext x
  by_cases hχ : χ = 1 <;> simp [characterSum, hχ]

private lemma characterSum_parseval_bound489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {Y N : ℝ} (hY0 : 0 ≤ Y) (hYleN : Y ≤ N)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ Real.log N) :
    ∫ t in Set.Icc (-1/2 : ℝ) (1/2), ‖characterSum χ Y t‖ ^ 2 ≤
      4 * Y * (Real.log N) ^ 2 := by
  rw [characterSum_parseval489b χ Y]
  set L := Real.log N with hLdef
  have hNpos : 0 < N := by linarith
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
        (if χ = 1 then (1 : ℂ) else 0)‖ ≤ 2 * L := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnY : (n : ℝ) ≤ Y := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (Nat.floor_le hY0)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hYpos1 : 1 ≤ Y := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hYpos : 0 < Y := by linarith
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
      ArithmeticFunction.vonMangoldt_le_log
    have hlogn_le : Real.log n ≤ Real.log Y := Real.log_le_log hnpos hnY
    have hlogY_le : Real.log Y ≤ L := by
      rw [hLdef]
      exact Real.log_le_log hYpos hYleN
    have hΛleL : ArithmeticFunction.vonMangoldt n ≤ L := by linarith
    have hΛnonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hχle : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one (n : ZMod q)
    have hite : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    calc
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
          (if χ = 1 then (1 : ℂ) else 0)‖
          ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ +
              ‖(if χ = 1 then (1 : ℂ) else 0)‖ := norm_sub_le _ _
      _ ≤ (ArithmeticFunction.vonMangoldt n) * 1 + 1 := by
            apply add_le_add
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛnonneg]
              exact mul_le_mul_of_nonneg_left hχle hΛnonneg
            · exact hite
      _ ≤ L + 1 := by nlinarith [hΛleL]
      _ ≤ 2 * L := by linarith
  calc
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
          (if χ = 1 then (1 : ℂ) else 0)‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (2 * L) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have h := hterm n hn
          have h0 := norm_nonneg ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
            (if χ = 1 then (1 : ℂ) else 0))
          nlinarith
    _ = ((Finset.Icc 1 ⌊Y⌋₊).card : ℝ) * (2 * L) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (⌊Y⌋₊ : ℝ) * (2 * L) ^ 2 := by
          congr 1
          rw [Nat.card_Icc]
          have : ⌊Y⌋₊ + 1 - 1 = ⌊Y⌋₊ := by omega
          rw [this]
    _ ≤ Y * (2 * L) ^ 2 := by
          apply mul_le_mul_of_nonneg_right (Nat.floor_le hY0) (sq_nonneg _)
    _ = 4 * Y * L ^ 2 := by ring

private lemma measurableSet_puncturedEnvelope489b (N Y H B : ℝ) (q : ℕ) :
    MeasurableSet (puncturedEnvelope N Y H B q) := by
  unfold puncturedEnvelope
  by_cases h : (q : ℝ) ≤ Real.log N ^ B
  · rw [if_pos h]
    exact measurableSet_Icc.diff measurableSet_Ioo
  · rw [if_neg h]
    simpa using measurableSet_Icc

private lemma characterSum_continuous489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Y : ℝ) :
    Continuous (fun t : ℝ => characterSum χ Y t) := by
  unfold characterSum phase
  fun_prop

private lemma secondRemainder_continuous489b {q : ℕ} (a : ℕ) (Y : ℝ) :
    Continuous (fun t : ℝ => secondRemainder Y q a t) := by
  unfold secondRemainder secondSum secondModel phase rationalWeight
  fun_prop

private lemma characterSum_punctured_bound489b {N Y H B : ℝ} {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hY0 : 0 ≤ Y) (hYleN : Y ≤ N)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ Real.log N) (hQ2 : 2 ≤ fareyOrder H) :
    ∫ t in puncturedEnvelope N Y H B q, ‖characterSum χ Y t‖ ^ 2 ≤
      4 * Y * (Real.log N) ^ 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQpos : 0 < fareyOrder H := by linarith
  have hqQ : 2 ≤ (q : ℝ) * fareyOrder H := by
    simpa using mul_le_mul hq1 hQ2 (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
  have hsub : puncturedEnvelope N Y H B q ⊆ Set.Icc (-1/2 : ℝ) (1/2) := by
    intro t ht
    have hbase : t ∈ Set.Icc (-(1 / ((q : ℝ) * fareyOrder H))) (1 / ((q : ℝ) * fareyOrder H)) := by
      rw [puncturedEnvelope] at ht
      exact ht.1
    have hle : 1 / ((q : ℝ) * fareyOrder H) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Set.mem_Icc] at hbase ⊢
    constructor <;> linarith [hbase.1, hbase.2, hle]
  have hcont : Continuous (fun t : ℝ => ‖characterSum χ Y t‖ ^ 2) := by
    have hc : Continuous (fun t : ℝ => characterSum χ Y t) := characterSum_continuous489b χ Y
    exact (continuous_norm.comp hc).pow 2
  have hint : IntegrableOn (fun t : ℝ => ‖characterSum χ Y t‖ ^ 2)
      (Set.Icc (-1/2 : ℝ) (1/2)) volume := hcont.integrableOn_Icc
  have hmono := setIntegral_mono_set hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hsub)
  exact hmono.trans (characterSum_parseval_bound489b χ hY0 hYleN hN1 hL1)

private lemma mult_pos489b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h1 : ρ.re < 1) :
    1 ≤ LeanLab.LanguascoPerelli1996.mult χ ρ := by
  have hρ : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _)
      |>.isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hρ' : ρ ∈ ({1}ᶜ : Set ℂ) := hρ
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction _ _ (.inl hs)).differentiableWithinAt
  have hne_top : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    refine han.analyticOrderAt_ne_top_of_isPreconnected hpc h2 hρ' ?_
    have h0 : analyticOrderAt (DirichletCharacter.LFunction χ) 2 = 0 := by
      rw [analyticOrderAt_eq_zero]
      right
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num))
        (by norm_num)
    rw [h0]
    exact ENat.zero_ne_top
  have hanρ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := han ρ hρ'
  have hpos : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hanρ, hz⟩
  unfold LeanLab.LanguascoPerelli1996.mult
  rw [← Nat.cast_analyticOrderNatAt hne_top] at hpos
  have hne0 : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    exact_mod_cast hpos
  omega

private lemma one_le_zeroCount489b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ T : ℝ} {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hσ : σ ≤ ρ.re) (hre1 : ρ.re < 1) (him : |ρ.im| ≤ T) (hex : χ ≠ 1 ∨ ρ ≠ 1) :
    (1 : ENNReal) ≤ Density279.zeroCount χ σ T := by
  unfold Density279.zeroCount
  refine le_trans ?_ (ENNReal.le_tsum ρ)
  rw [if_pos ⟨hz, hσ, him, hex⟩]
  exact_mod_cast mult_pos489b χ hz hre1

private lemma totient_lower_bound489b {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ≤ Real.exp 24 * (Real.log n) ^ 2 * (n.totient : ℝ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hsub : n.primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ n := Nat.le_of_mem_primeFactors hp
    exact ⟨⟨hpP.one_le, hle⟩, hpP⟩
  have hsum_le : ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log n) + 12 := by
    calc
      ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ ≤ Real.log (Real.log n) + 12 :=
            LeanLab.PNTSieve.Mertens.sum_inv_primes_le n (by omega)
  have hprodpos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_pos (by linarith) (by linarith)
  have hlog_prod : Real.log (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))
      ≤ 2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
    rw [Real.log_prod (fun p hp => ne_of_gt (by
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_pos (by linarith) (by linarith)))]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hx : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hx
    have h2 : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp1]
      ring
    have h3 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h4 : 2 / (p : ℝ) = 2 * ((1 : ℝ) / (p : ℝ)) := by ring
    linarith
  have hprod_le : (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))
      ≤ Real.exp 24 * (Real.log n) ^ 2 := by
    have h1 : (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))
        ≤ Real.exp (2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)) := by
      rw [← Real.exp_log hprodpos]
      exact Real.exp_le_exp.mpr hlog_prod
    have h2 : 2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ≤
        2 * Real.log (Real.log n) + 24 := by linarith
    have h3 : Real.exp (2 * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
        Real.exp (2 * Real.log (Real.log n) + 24) := Real.exp_le_exp.mpr h2
    have h4 : Real.exp (2 * Real.log (Real.log n) + 24) =
        Real.exp 24 * (Real.log n) ^ 2 := by
      rw [Real.exp_add]
      have h5 : Real.exp (2 * Real.log (Real.log n)) = (Real.log n) ^ 2 := by
        rw [show (2 : ℝ) * Real.log (Real.log n) = (2 : ℕ) * Real.log (Real.log n) by norm_num,
          Real.exp_nat_mul, Real.exp_log hlogpos]
      rw [h5, mul_comm]
    linarith
  have hφQ := Nat.totient_eq_mul_prod_factors n
  have hφ : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hφQ
    push_cast at h
    simpa using h
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)
      = (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp [hp0]
  have hEpos : 0 < Real.exp 24 * (Real.log n) ^ 2 := by positivity
  have hinv : (Real.exp 24 * (Real.log n) ^ 2)⁻¹ ≤
      (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ :=
    inv_anti₀ hprodpos hprod_le
  have hφeq : (n.totient : ℝ) =
      (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)))⁻¹ := by
    rw [hφ, hprod_eq]
  have h1 : (n : ℝ) * (Real.exp 24 * (Real.log n) ^ 2)⁻¹ ≤ (n.totient : ℝ) := by
    rw [hφeq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h2 : (n : ℝ) = (Real.exp 24 * (Real.log n) ^ 2) *
      ((n : ℝ) * (Real.exp 24 * (Real.log n) ^ 2)⁻¹) := by
    field_simp [ne_of_gt hEpos]
  calc
    (n : ℝ) = (Real.exp 24 * (Real.log n) ^ 2) *
        ((n : ℝ) * (Real.exp 24 * (Real.log n) ^ 2)⁻¹) := h2
    _ ≤ (Real.exp 24 * (Real.log n) ^ 2) * (n.totient : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hEpos)
    _ = Real.exp 24 * (Real.log n) ^ 2 * (n.totient : ℝ) := by ring

private lemma eventually_log_div_rpow_lt489b {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L in Filter.atTop, Real.log L / L ^ a < c := by
  have h : Filter.Tendsto (fun L : ℝ => Real.log L / L ^ a) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  exact h.eventually (gt_mem_nhds hc)

private lemma eventually_log_rpow_le_rpow489b (r s : ℝ) (hs : 0 < s) :
    ∀ᶠ N in Filter.atTop, Real.log N ^ r ≤ N ^ s := by
  have h : Filter.Tendsto (fun N : ℝ => Real.log N ^ r / N ^ s) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
    Filter.eventually_gt_atTop (0 : ℝ)] with N hN hNpos
  have hNs : 0 < N ^ s := Real.rpow_pos_of_pos hNpos s
  rw [div_lt_one hNs] at hN
  exact le_of_lt hN


private lemma badCharacters_card_le489b
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) {N Y B C_d : ℝ}
    (hL1 : 1 ≤ Real.log N) (hY2 : 2 ≤ Y) (hB : 0 ≤ B)
    (hqY : (q : ℝ) * Y ≤ N)
    (hCd : 0 < C_d)
    (hdens : (∑ χ : DirichletCharacter ℂ q,
        Density279.zeroCount χ (1 - 2 * B * Real.log (Real.log N) / Real.log N) Y) ≤
      ENNReal.ofReal (C_d * ((q : ℝ) * Y) ^ ((12 / 5 + 1) *
          (1 - (1 - 2 * B * Real.log (Real.log N) / Real.log N))) *
        Real.log ((q : ℝ) * Y) ^ (14 : ℕ))) :
    (((Finset.univ : Finset (DirichletCharacter ℂ q)) \
        goodCharacters q N Y B).card : ℝ) ≤
      C_d * Real.log N ^ ((34 / 5) * B + 14) := by
  classical
  haveI : NeZero q := ⟨show q ≠ 0 by omega⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hLpos : 0 < Real.log N := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  set L := Real.log N with hLdef
  set σ₀ := 1 - 2 * B * Real.log (Real.log N) / Real.log N with hσdef
  have hσ_le : σ₀ ≤ 1 := by
    rw [hσdef]
    have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL1
    have hdiv : 0 ≤ 2 * B * Real.log (Real.log N) / Real.log N := by positivity
    linarith
  have hgood_eq : goodCharacters q N Y B =
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ∀ ρ : ℂ,
        (χ ≠ 1 ∨ ρ ≠ 1) → σ₀ ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ Y →
        DirichletCharacter.LFunction χ ρ ≠ 0) := by
    unfold goodCharacters
    rw [dif_neg (show ¬ q = 0 by omega)]
  set bad := (Finset.univ : Finset (DirichletCharacter ℂ q)) \
    goodCharacters q N Y B with hbaddef
  have hbad_zero : ∀ χ ∈ bad, ∃ ρ : ℂ,
      DirichletCharacter.LFunction χ ρ = 0 ∧ σ₀ ≤ ρ.re ∧ ρ.re ≤ 1 ∧
        |ρ.im| ≤ Y ∧ (χ ≠ 1 ∨ ρ ≠ 1) := by
    intro χ hχ
    rw [hbaddef, Finset.mem_sdiff, hgood_eq, Finset.mem_filter] at hχ
    have hnot : ¬ (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) → σ₀ ≤ ρ.re → ρ.re ≤ 1 →
        |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) := by
      intro h; exact hχ.2 ⟨Finset.mem_univ χ, h⟩
    push_neg at hnot
    obtain ⟨ρ, hne, hσ, hre, him, hzero⟩ := hnot
    exact ⟨ρ, hzero, hσ, hre, him, hne⟩
  have hcard_le_tsum : ((bad.card : ℕ) : ENNReal) ≤
      ∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ₀ Y := by
    calc
      ((bad.card : ℕ) : ENNReal) = ∑ χ ∈ bad, (1 : ENNReal) := by simp
      _ ≤ ∑ χ ∈ bad, Density279.zeroCount χ σ₀ Y := by
            apply Finset.sum_le_sum
            intro χ hχ
            obtain ⟨ρ, hz, hσ, hre_le, him, hne⟩ := hbad_zero χ hχ
            have hre1 : ρ.re < 1 := by
              refine lt_of_le_of_ne hre_le ?_
              intro hEq
              have hnn : DirichletCharacter.LFunction χ ρ ≠ 0 :=
                DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) hne (by rw [hEq])
              exact hnn hz
            exact one_le_zeroCount489b χ hz hσ hre1 him hne
      _ ≤ ∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ₀ Y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
              (fun _ _ _ => bot_le)
  set R := C_d * ((q : ℝ) * Y) ^ ((12 / 5 + 1) * (1 - σ₀)) *
      Real.log ((q : ℝ) * Y) ^ (14 : ℕ) with hRdef
  have hdens_q : (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ₀ Y) ≤
      ENNReal.ofReal R := by
    simpa [hRdef, hσdef] using hdens
  have hqY_ge1 : 1 ≤ (q : ℝ) * Y := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hlogqY_nonneg : 0 ≤ Real.log ((q : ℝ) * Y) := Real.log_nonneg hqY_ge1
  have hRnn : 0 ≤ R := by
    rw [hRdef]
    exact mul_nonneg (mul_nonneg (le_of_lt hCd)
      (Real.rpow_nonneg (by positivity) _)) (pow_nonneg hlogqY_nonneg 14)
  have hineq : ((bad.card : ℕ) : ENNReal) ≤ ENNReal.ofReal R :=
    hcard_le_tsum.trans hdens_q
  have hcard_real : (bad.card : ℝ) ≤ R := by
    have hne_top : ((bad.card : ℕ) : ENNReal) ≠ ⊤ := by simp
    rw [ENNReal.le_ofReal_iff_toReal_le hne_top hRnn] at hineq
    simpa using hineq
  have h1σ : 1 - σ₀ = 2 * B * Real.log L / L := by
    rw [hσdef, hLdef]
    ring
  have hexp_nonneg : 0 ≤ (34 / 5 : ℝ) * B * (Real.log L / L) := by
    apply mul_nonneg
    · positivity
    · exact div_nonneg (Real.log_nonneg hL1) (le_of_lt hLpos)
  have hlogqY_le : Real.log ((q : ℝ) * Y) ≤ L := by
    rw [hLdef]
    exact Real.log_le_log (by positivity) hqY
  have hpow_le : ((q : ℝ) * Y) ^ ((12 / 5 + 1) * (1 - σ₀)) ≤ L ^ ((34 / 5) * B) := by
    rw [h1σ]
    have hexp_eq : (12 / 5 + 1 : ℝ) * (2 * B * Real.log L / L) =
        (34 / 5 : ℝ) * B * (Real.log L / L) := by ring
    rw [hexp_eq]
    rw [Real.rpow_def_of_pos (by positivity : 0 < (q : ℝ) * Y),
      Real.rpow_def_of_pos hLpos]
    have hle : Real.log ((q : ℝ) * Y) * ((34 / 5 : ℝ) * B * (Real.log L / L)) ≤
        L * ((34 / 5 : ℝ) * B * (Real.log L / L)) :=
      mul_le_mul_of_nonneg_right hlogqY_le hexp_nonneg
    refine (Real.exp_le_exp.mpr hle).trans_eq ?_
    congr 1
    field_simp [ne_of_gt hLpos]
  have hlogpow_le : Real.log ((q : ℝ) * Y) ^ (14 : ℕ) ≤ L ^ (14 : ℕ) :=
    pow_le_pow_left₀ hlogqY_nonneg hlogqY_le 14
  have hLpow_pos : 0 < L ^ ((34 / 5) * B) := Real.rpow_pos_of_pos hLpos _
  have hL14_nonneg : 0 ≤ L ^ (14 : ℕ) := pow_nonneg (le_of_lt hLpos) 14
  have hprod_le : ((q : ℝ) * Y) ^ ((12 / 5 + 1) * (1 - σ₀)) *
        Real.log ((q : ℝ) * Y) ^ (14 : ℕ) ≤ L ^ ((34 / 5) * B + 14) := by
    calc
      ((q : ℝ) * Y) ^ ((12 / 5 + 1) * (1 - σ₀)) *
            Real.log ((q : ℝ) * Y) ^ (14 : ℕ)
          ≤ L ^ ((34 / 5) * B) * L ^ (14 : ℕ) :=
            mul_le_mul hpow_le hlogpow_le (pow_nonneg hlogqY_nonneg 14) (le_of_lt hLpow_pos)
      _ = L ^ ((34 / 5) * B + 14) := by
            rw [← Real.rpow_natCast L 14, ← Real.rpow_add hLpos]
            ring_nf
  have hR_le : R ≤ C_d * L ^ ((34 / 5) * B + 14) := by
    rw [hRdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod_le (le_of_lt hCd)
  calc
    (bad.card : ℝ) ≤ R := hcard_real
    _ ≤ C_d * L ^ ((34 / 5) * B + 14) := hR_le
    _ = C_d * Real.log N ^ ((34 / 5) * B + 14) := by rw [hLdef]


private lemma bad_modulus_ge489b
    {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    {c K B N Y L : ℝ} (hK : 0 < K) (hc : 0 < c) (hB : 0 < B)
    (hL : L = Real.log N) (hL3 : 3 ≤ L) (hY2N : Y + 2 ≤ N)
    (hzf : ∀ χ : DirichletCharacter ℂ q, ∀ s : ℂ,
      (χ ≠ 1 ∨ s ≠ 1) →
      1 - c / max ((q : ℝ) ^ (1 / K)) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0)
    (hCbig : L ^ (4 / 5 : ℝ) < c * L / (2 * B * Real.log L))
    {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hzeroρ : DirichletCharacter.LFunction χ ρ = 0)
    (hσ : 1 - 2 * B * Real.log L / L ≤ ρ.re)
    (him : |ρ.im| ≤ Y) (hex : χ ≠ 1 ∨ ρ ≠ 1) :
    (c * L / (2 * B * Real.log L)) ^ K ≤ (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hLpos : 0 < L := by linarith
  have hlogLpos : 0 < Real.log L := Real.log_pos (by linarith)
  have hDen : 0 < 2 * B * Real.log L := by positivity
  have hKpos : 0 < 1 / K := by positivity
  set M := max ((q : ℝ) ^ (1 / K)) (Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ)) with hMdef
  have hqpowpos : 0 < (q : ℝ) ^ (1 / K) := Real.rpow_pos_of_pos hq0 _
  have hMpos : 0 < M := lt_of_lt_of_le hqpowpos (le_max_left _ _)
  have hnotlt : ¬ (1 - c / M < ρ.re) := by
    intro hlt
    exact ((hzf χ ρ hex) hlt) hzeroρ
  have hle1 : ρ.re ≤ 1 - c / M := le_of_not_gt hnotlt
  have h1 : c / M ≤ 2 * B * Real.log L / L := by linarith
  have hC_le_M : c * L / (2 * B * Real.log L) ≤ M := by
    have hs := (div_le_iff₀ hMpos).mp h1
    rw [div_le_iff₀ hDen]
    have hm := mul_le_mul_of_nonneg_right hs (le_of_lt hLpos)
    have heq : ((2 * B * Real.log L / L) * M) * L = M * (2 * B * Real.log L) := by
      field_simp [ne_of_gt hLpos]
    linarith
  have him2 : |ρ.im| + 2 ≤ N := by linarith [him, hY2N]
  have hlogle : Real.log (|ρ.im| + 2) ≤ L := by
    rw [hL]
    exact Real.log_le_log (by positivity) him2
  have hlog_nonneg : 0 ≤ Real.log (|ρ.im| + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
    linarith
  have hlogterm_le : Real.log (|ρ.im| + 2) ^ (4 / 5 : ℝ) ≤ L ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow hlog_nonneg hlogle (by norm_num)
  have hqpow_ge : c * L / (2 * B * Real.log L) ≤ (q : ℝ) ^ (1 / K) := by
    by_contra hlt
    push_neg at hlt
    have hmaxlt : M < c * L / (2 * B * Real.log L) := by
      rw [hMdef]
      exact max_lt hlt (lt_of_le_of_lt hlogterm_le hCbig)
    exact not_lt_of_ge hC_le_M hmaxlt
  have hCK : (c * L / (2 * B * Real.log L)) ^ K ≤ ((q : ℝ) ^ (1 / K)) ^ K :=
    Real.rpow_le_rpow (by positivity) hqpow_ge (le_of_lt hK)
  have hqeq : ((q : ℝ) ^ (1 / K)) ^ K = (q : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hq0) (1 / K) K]
    have hm : (1 / K) * K = 1 := by field_simp [ne_of_gt hK]
    rw [hm, Real.rpow_one]
  linarith [hCK, hqeq]


private lemma norm_sum_mul_sq_le489b {ι : Type*} (s : Finset ι) (z w : ι → ℂ) :
    ‖∑ i ∈ s, z i * w i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * (∑ i ∈ s, ‖w i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, z i * w i‖ ≤ ∑ i ∈ s, ‖z i‖ * ‖w i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖z i‖) (fun i => ‖w i‖)
  calc
    ‖∑ i ∈ s, z i * w i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖ * ‖w i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * (∑ i ∈ s, ‖w i‖ ^ 2) := h2

private lemma norm_sum_three_sq489b (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := norm_add_le (x + y) z
  have h2 := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hz := norm_nonneg z
  have hq : (‖x‖ + ‖y‖ + ‖z‖) ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]
  calc
    ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith [h, h2]
    _ ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := hq

private lemma z_norm_sq_le489b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ℕ} (ha_unit : IsUnit (a : ZMod q)) :
    ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤ (q : ℝ) := by
  rw [norm_mul, mul_pow]
  have hχa : ‖χ (a : ZMod q)‖ = 1 := by
    rw [← ha_unit.unit_spec, χ.unit_norm_eq_one]
  have hτ := gaussSum_norm_le489b χ⁻¹
  have hsq : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤ (Real.sqrt q) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hτ 2
  have hq : (0 : ℝ) ≤ q := by positivity
  rw [hχa, Real.sq_sqrt hq] at *
  simpa using hsq

private lemma good_sum_norm_sq_le489b {q : ℕ} [NeZero q]
    (Sg : Finset (DirichletCharacter ℂ q)) (a : ℕ) (ha_unit : IsUnit (a : ZMod q))
    (hcard : (Sg.card : ℝ) ≤ (Nat.totient q : ℝ)) (Y t : ℝ) :
    ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sg, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
      ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Sg, ‖characterSum χ Y t‖ ^ 2 := by
  classical
  have hqpos : 0 < q := NeZero.pos q
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hfac : ‖(1 : ℂ) / (Nat.totient q : ℂ)‖ = 1 / (Nat.totient q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hnorm : ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sg, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
      = (1 / (Nat.totient q : ℝ) ^ 2) *
        ‖∑ χ ∈ Sg, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2 := by
    rw [norm_mul, hfac, mul_pow]
    field_simp [ne_of_gt hφpos]
  have hcs := norm_sum_mul_sq_le489b Sg
    (fun χ => χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar)
    (fun χ => characterSum χ Y t)
  have hzsum : ∑ χ ∈ Sg, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤
      (Nat.totient q : ℝ) * (q : ℝ) := by
    have h1 : ∑ χ ∈ Sg, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤
        (Sg.card : ℝ) * (q : ℝ) := by
      calc
        ∑ χ ∈ Sg, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2
            ≤ ∑ _χ ∈ Sg, (q : ℝ) :=
              Finset.sum_le_sum (fun χ _ => z_norm_sq_le489b χ ha_unit)
        _ = (Sg.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (q : ℝ))
    linarith
  have hsumw_nonneg : 0 ≤ ∑ χ ∈ Sg, ‖characterSum χ Y t‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sg, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
        = (1 / (Nat.totient q : ℝ) ^ 2) *
          ‖∑ χ ∈ Sg, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
            characterSum χ Y t‖ ^ 2 := hnorm
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) *
          ((∑ χ ∈ Sg, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2) *
            (∑ χ ∈ Sg, ‖characterSum χ Y t‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left hcs
            positivity
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) *
          (((Nat.totient q : ℝ) * (q : ℝ)) *
            (∑ χ ∈ Sg, ‖characterSum χ Y t‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_right hzsum hsumw_nonneg
            · positivity
    _ = ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Sg, ‖characterSum χ Y t‖ ^ 2 := by
            field_simp [ne_of_gt hφpos]

private lemma bad_sum_norm_sq_le489b {q : ℕ} [NeZero q]
    (Sb : Finset (DirichletCharacter ℂ q)) (a : ℕ) (ha_unit : IsUnit (a : ZMod q))
    (Y t : ℝ) :
    ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sb, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
      ≤ ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (Sb.card : ℝ) *
        ∑ χ ∈ Sb, ‖characterSum χ Y t‖ ^ 2 := by
  classical
  have hqpos : 0 < q := NeZero.pos q
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hfac : ‖(1 : ℂ) / (Nat.totient q : ℂ)‖ = 1 / (Nat.totient q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hnorm : ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sb, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
      = (1 / (Nat.totient q : ℝ) ^ 2) *
        ‖∑ χ ∈ Sb, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2 := by
    rw [norm_mul, hfac, mul_pow]
    field_simp [ne_of_gt hφpos]
  have hcs := norm_sum_mul_sq_le489b Sb
    (fun χ => χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar)
    (fun χ => characterSum χ Y t)
  have hzsum : ∑ χ ∈ Sb, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 ≤
      (Sb.card : ℝ) * (q : ℝ) := by
    calc
      ∑ χ ∈ Sb, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2
          ≤ ∑ _χ ∈ Sb, (q : ℝ) :=
            Finset.sum_le_sum (fun χ _ => z_norm_sq_le489b χ ha_unit)
      _ = (Sb.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsumw_nonneg : 0 ≤ ∑ χ ∈ Sb, ‖characterSum χ Y t‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Sb, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
          characterSum χ Y t‖ ^ 2
        = (1 / (Nat.totient q : ℝ) ^ 2) *
          ‖∑ χ ∈ Sb, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
            characterSum χ Y t‖ ^ 2 := hnorm
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) *
          ((∑ χ ∈ Sb, ‖χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2) *
            (∑ χ ∈ Sb, ‖characterSum χ Y t‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left hcs
            positivity
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) *
          (((Sb.card : ℝ) * (q : ℝ)) *
            (∑ χ ∈ Sb, ‖characterSum χ Y t‖ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left
            · exact mul_le_mul_of_nonneg_right hzsum hsumw_nonneg
            · positivity
    _ = ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (Sb.card : ℝ) *
          ∑ χ ∈ Sb, ‖characterSum χ Y t‖ ^ 2 := by
            field_simp [ne_of_gt hφpos]

private lemma nonCoprime_error_norm489b {q : ℕ} (hq : 1 ≤ q) {N Y : ℝ}
    (hY1 : 1 ≤ Y) (hYleN : Y ≤ N) (a : ℕ) (t : ℝ) :
    ‖∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
      (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t))‖
      ≤ 2 * (q : ℝ) * Real.log N := by
  have hsum_comp : ‖∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
      (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t))‖
      ≤ ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℝ) := by
    calc
      ‖∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
          (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t))‖
          ≤ ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
              ‖(ArithmeticFunction.vonMangoldt k : ℂ) *
                phase ((k : ℝ) * ((a : ℝ) / q + t))‖ := norm_sum_le _ _
      _ = ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
              (ArithmeticFunction.vonMangoldt k : ℝ) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, phase_norm489b, mul_one]
  have hpsi := LeanLab.PNTPort.BV.psiBad_le hY1 hq
  have hpsi_eq : LeanLab.PNTPort.BV.psiBad Y q =
      ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
        (ArithmeticFunction.vonMangoldt k : ℝ) := rfl
  rw [hpsi_eq] at hpsi
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq_le : Real.log (q : ℝ) ≤ (q : ℝ) := by
    have := Real.log_le_sub_one_of_pos hqpos
    linarith
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinvlog2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2pos]
    linarith [Real.log_two_gt_d9]
  have hcoef : Real.log (q : ℝ) / Real.log 2 ≤ 2 * (q : ℝ) := by
    have h := mul_le_mul hlogq_le hinvlog2 (by positivity) (le_of_lt hqpos)
    calc
      Real.log (q : ℝ) / Real.log 2 = Real.log (q : ℝ) * (1 / Real.log 2) := by ring
      _ ≤ (q : ℝ) * 2 := h
      _ = 2 * (q : ℝ) := by ring
  have hlogY_le : Real.log Y ≤ Real.log N := Real.log_le_log (by linarith) hYleN
  have hlogY_nonneg : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hcoef_nonneg : 0 ≤ Real.log (q : ℝ) / Real.log 2 :=
    div_nonneg hlogq_nonneg (le_of_lt hlog2pos)
  have h2 : Real.log (q : ℝ) / Real.log 2 * Real.log Y ≤ 2 * (q : ℝ) * Real.log N := by
    have h := mul_le_mul hcoef hlogY_le hlogY_nonneg (by positivity : 0 ≤ 2 * (q : ℝ))
    calc
      Real.log (q : ℝ) / Real.log 2 * Real.log Y ≤ (2 * (q : ℝ)) * Real.log N := h
      _ = 2 * (q : ℝ) * Real.log N := by ring
  linarith

private lemma badCharacters_exists_zero489b {q : ℕ} [NeZero q] {N Y B : ℝ}
    {χ : DirichletCharacter ℂ q}
    (hχ : χ ∈ (Finset.univ \ goodCharacters q N Y B)) :
    ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
      (1 - 2 * B * Real.log (Real.log N) / Real.log N) ≤ ρ.re ∧
      ρ.re ≤ 1 ∧ |ρ.im| ≤ Y ∧ (χ ≠ 1 ∨ ρ ≠ 1) := by
  classical
  have hgood_eq : goodCharacters q N Y B =
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ∀ ρ : ℂ,
        (χ ≠ 1 ∨ ρ ≠ 1) →
        1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
        ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) := by
    unfold goodCharacters
    rw [dif_neg (show ¬ q = 0 by exact NeZero.ne q)]
  rw [Finset.mem_sdiff, hgood_eq, Finset.mem_filter] at hχ
  have hnot : ¬ (∀ ρ : ℂ, (χ ≠ 1 ∨ ρ ≠ 1) →
      1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
      ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0) := by
    intro h; exact hχ.2 ⟨Finset.mem_univ χ, h⟩
  push_neg at hnot
  obtain ⟨ρ, hne, hσ, hre, him, hzero⟩ := hnot
  exact ⟨ρ, hzero, hσ, hre, him, hne⟩

private lemma characterSum_Iq_bound489b {N Y H : ℝ} {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hY0 : 0 ≤ Y) (hYleN : Y ≤ N)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ Real.log N) (hQ2 : 2 ≤ fareyOrder H) :
    ∫ t in Set.Icc (-(1 / ((q : ℝ) * fareyOrder H))) (1 / ((q : ℝ) * fareyOrder H)),
      ‖characterSum χ Y t‖ ^ 2 ≤ 4 * Y * (Real.log N) ^ 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQpos : 0 < fareyOrder H := by linarith
  have hqQ : 2 ≤ (q : ℝ) * fareyOrder H := by
    simpa using mul_le_mul hq1 hQ2 (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
  have hsub : Set.Icc (-(1 / ((q : ℝ) * fareyOrder H))) (1 / ((q : ℝ) * fareyOrder H))
      ⊆ Set.Icc (-1/2 : ℝ) (1/2) := by
    intro t ht
    have hle : 1 / ((q : ℝ) * fareyOrder H) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Set.mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2, hle]
  have hcont : Continuous (fun t : ℝ => ‖characterSum χ Y t‖ ^ 2) := by
    have hc : Continuous (fun t : ℝ => characterSum χ Y t) := characterSum_continuous489b χ Y
    exact (continuous_norm.comp hc).pow 2
  have hint : IntegrableOn (fun t : ℝ => ‖characterSum χ Y t‖ ^ 2)
      (Set.Icc (-1/2 : ℝ) (1/2)) volume := hcont.integrableOn_Icc
  have hmono := setIntegral_mono_set hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hsub)
  exact hmono.trans (characterSum_parseval_bound489b χ hY0 hYleN hN1 hL1)


private lemma basic_eventually489b {η : ℝ} (hη : 0 < η) (hη10 : η < 1 / 10) :
    ∀ᶠ N : ℝ in Filter.atTop,
      Real.exp 100 ≤ N ∧
      3 ≤ Real.log N ∧
      2 ≤ localization N η ∧
      localization N η + 2 ≤ N ∧
      localization N η ≤ N ∧
      2 ≤ fareyOrder (windowLength N η) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        (q : ℝ) * localization N η ≤ N) := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 100)] with N hN
  have hNpos : 0 < N := (Real.exp_pos 100).trans_le hN
  have hN4 : (4 : ℝ) ≤ N := by
    have h101 : (101 : ℝ) ≤ Real.exp 100 := by
      have h := Real.add_one_le_exp (100 : ℝ)
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hL100 : 100 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 100) hN
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log N := by linarith
  have hL3 : 3 ≤ Real.log N := by linarith
  have hY1 : (1 : ℝ) ≤ localization N η := by
    unfold localization
    exact Real.one_le_rpow hN1 (by linarith : (0 : ℝ) ≤ 7 / 12 + η)
  have hY2_le : localization N η ≤ N ^ (41 / 60 : ℝ) := by
    unfold localization
    apply Real.rpow_le_rpow_of_exponent_le hN1
    linarith
  have hpow19 : (2 : ℝ) ≤ N ^ (19 / 60 : ℝ) := by
    have hbase : (Real.exp 100) ^ (19 / 60 : ℝ) ≤ N ^ (19 / 60 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt (Real.exp_pos 100)) hN (by norm_num)
    have hexp : (Real.exp 100) ^ (19 / 60 : ℝ) = Real.exp (100 * (19 / 60 : ℝ)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
    have hge2 : (2 : ℝ) ≤ Real.exp (100 * (19 / 60 : ℝ)) := by
      have hx : (1 : ℝ) ≤ 100 * (19 / 60 : ℝ) := by norm_num
      have := Real.add_one_le_exp (100 * (19 / 60 : ℝ))
      linarith
    linarith [hbase, hexp, hge2]
  have hsplit : N = N ^ (41 / 60 : ℝ) * N ^ (19 / 60 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hYbound : localization N η ≤ N / 2 := by
    have hpos41 : 0 ≤ N ^ (41 / 60 : ℝ) := Real.rpow_nonneg hNpos.le _
    nlinarith [hY2_le, hpow19, hsplit, hpos41]
  have hYadd2 : localization N η + 2 ≤ N := by linarith
  have hYleN : localization N η ≤ N := by linarith
  have hY2 : (2 : ℝ) ≤ localization N η := by
    have hbase : (Real.exp 100) ^ (7 / 12 + η) ≤ N ^ (7 / 12 + η) :=
      Real.rpow_le_rpow (le_of_lt (Real.exp_pos 100)) hN (by linarith)
    have hexp : (Real.exp 100) ^ (7 / 12 + η) = Real.exp (100 * (7 / 12 + η)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
    have hge2 : (2 : ℝ) ≤ Real.exp (100 * (7 / 12 + η)) := by
      have hx : (1 : ℝ) ≤ 100 * (7 / 12 + η) := by nlinarith
      have := Real.add_one_le_exp (100 * (7 / 12 + η))
      linarith
    unfold localization
    linarith
  have hlen : 7 / 36 ≤ lengthExponent η := by
    unfold lengthExponent
    nlinarith [hη, hη10]
  have hH16 : 16 ≤ windowLength N η := by
    unfold windowLength
    have hstep1 : Real.exp (175 / 9) ≤ N ^ (7 / 36 : ℝ) := by
      have h2 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos 100)) hN
        (by norm_num : (0 : ℝ) ≤ 7 / 36)
      have h3 : (Real.exp 100) ^ (7 / 36 : ℝ) = Real.exp (175 / 9) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
        norm_num
      rwa [h3] at h2
    have hstep2 : N ^ (7 / 36 : ℝ) ≤ N ^ lengthExponent η :=
      Real.rpow_le_rpow_of_exponent_le hN1 hlen
    have hstep3 : (16 : ℝ) ≤ Real.exp (175 / 9) := by
      have h4 : Real.log 16 ≤ 175 / 9 := by
        have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
        linarith
      exact (Real.log_le_iff_le_exp (x := 16) (y := 175 / 9) (by norm_num)).mp h4
    linarith
  have hQ2 : 2 ≤ fareyOrder (windowLength N η) := by
    unfold fareyOrder
    have h4 : (4 : ℝ) ≤ Real.sqrt (windowLength N η) := by
      have hsq : (4 : ℝ) ^ 2 ≤ (Real.sqrt (windowLength N η)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ windowLength N η)]
        linarith
      nlinarith [Real.sqrt_nonneg (windowLength N η), hsq]
    linarith
  have hexp_bound : lengthExponent η / 2 + 7 / 12 + η ≤ 1 := by
    unfold lengthExponent
    nlinarith [hη, hη10, mul_nonneg (le_of_lt hη) (by linarith : 0 ≤ 1 / 10 - η)]
  have hqY : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
      (q : ℝ) * localization N η ≤ N := by
    intro q hq hqQ
    have hYpos : 0 ≤ localization N η := by
      unfold localization
      exact (Real.rpow_pos_of_pos hNpos _).le
    have hQle : (q : ℝ) ≤ N ^ (lengthExponent η / 2) := by
      have hQdef : fareyOrder (windowLength N η) = Real.sqrt (windowLength N η) / 2 := rfl
      have hsqrt_nonneg : 0 ≤ Real.sqrt (windowLength N η) := Real.sqrt_nonneg _
      have hQle' : (q : ℝ) ≤ Real.sqrt (windowLength N η) := by linarith
      have hsqrt_eq : Real.sqrt (windowLength N η) = N ^ (lengthExponent η / 2) := by
        rw [Real.sqrt_eq_rpow]
        unfold windowLength
        rw [← Real.rpow_mul hNpos.le]
        congr 1
        ring
      linarith [hQle', hsqrt_eq]
    calc
      (q : ℝ) * localization N η ≤ N ^ (lengthExponent η / 2) * N ^ (7 / 12 + η) := by
        rw [show localization N η = N ^ (7 / 12 + η) from rfl]
        exact mul_le_mul hQle le_rfl (by positivity) (by positivity)
      _ = N ^ (lengthExponent η / 2 + (7 / 12 + η)) := by
          rw [← Real.rpow_add hNpos]
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one N
  exact ⟨hN, hL3, hY2, hYadd2, hYleN, hQ2, hqY⟩

private lemma analytic_eventually489b {η A B c : ℝ} (hη : 0 < η) (hη10 : η < 1 / 10)
    (hA : 0 < A) (hB : B = arcExponent η A) (hBpos : 0 < B) (hc : 0 < c) :
    ∀ᶠ N : ℝ in Filter.atTop,
      Real.log N ^ (2 * A + 5) ≤ N ^ (7 / 12 : ℝ) ∧
      2 * B * Real.log (Real.log N) / Real.log N ≤ 1 / 2 ∧
      (Real.log N) ^ (4 / 5 : ℝ) < c * Real.log N / (2 * B * Real.log (Real.log N)) ∧
      (Real.log N) ^ (3 / 4 : ℝ) ≤ c * Real.log N / (2 * B * Real.log (Real.log N)) := by
  have hlogtend : Filter.Tendsto (fun N : ℝ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hev1 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log (Real.log N) / (Real.log N) ^ (1 : ℝ) < 1 / (4 * B) :=
    hlogtend.eventually (eventually_log_div_rpow_lt489b (a := 1) (by norm_num) (by positivity))
  have hev2 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log (Real.log N) / (Real.log N) ^ (1 / 5 : ℝ) < c / (2 * B) :=
    hlogtend.eventually (eventually_log_div_rpow_lt489b (a := 1 / 5) (by norm_num) (by positivity))
  have hev3 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log (Real.log N) / (Real.log N) ^ (1 / 4 : ℝ) < c / (2 * B) :=
    hlogtend.eventually (eventually_log_div_rpow_lt489b (a := 1 / 4) (by norm_num) (by positivity))
  have hevL : ∀ᶠ N : ℝ in Filter.atTop, (1 : ℝ) < Real.log N :=
    hlogtend.eventually (Filter.eventually_gt_atTop (1 : ℝ))
  have hevErr : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log N ^ (2 * A + 5) ≤ N ^ (7 / 12 : ℝ) :=
    eventually_log_rpow_le_rpow489b (2 * A + 5) (7 / 12) (by norm_num)
  filter_upwards [hev1, hev2, hev3, hevL, hevErr] with N h1 h2 h3 hLgt hErr
  have hLpos : 0 < Real.log N := by linarith
  have hlogLpos : 0 < Real.log (Real.log N) := Real.log_pos hLgt
  refine ⟨hErr, ?_, ?_, ?_⟩
  · have h1' : Real.log (Real.log N) / Real.log N < 1 / (4 * B) := by
      simpa [Real.rpow_one] using h1
    have hm := mul_lt_mul_of_pos_left h1' (by positivity : 0 < 2 * B)
    have heq : 2 * B * (1 / (4 * B)) = 1 / 2 := by field_simp; ring
    calc
      2 * B * Real.log (Real.log N) / Real.log N
          = 2 * B * (Real.log (Real.log N) / Real.log N) := by ring
      _ ≤ 1 / 2 := by linarith [hm, heq]
  · have hL15pos : 0 < (Real.log N) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have h2' : 2 * B * (Real.log (Real.log N) / (Real.log N) ^ (1 / 5 : ℝ)) < c := by
      have hm := mul_lt_mul_of_pos_left h2 (by positivity : 0 < 2 * B)
      have heq : 2 * B * (c / (2 * B)) = c := by field_simp
      linarith [hm, heq]
    have h3' : 2 * B * Real.log (Real.log N) < c * (Real.log N) ^ (1 / 5 : ℝ) := by
      have hm := mul_lt_mul_of_pos_right h2' hL15pos
      have heq : (2 * B * (Real.log (Real.log N) / (Real.log N) ^ (1 / 5 : ℝ))) *
            (Real.log N) ^ (1 / 5 : ℝ) = 2 * B * Real.log (Real.log N) := by
        field_simp [ne_of_gt hL15pos]
      linarith [hm, heq]
    have hdenpos : 0 < 2 * B * Real.log (Real.log N) := by positivity
    have h4 : 1 < c * (Real.log N) ^ (1 / 5 : ℝ) / (2 * B * Real.log (Real.log N)) := by
      rw [lt_div_iff₀ hdenpos]
      linarith [h3']
    have hL45pos : 0 < (Real.log N) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hmul := mul_lt_mul_of_pos_right h4 hL45pos
    have hmulpow : (Real.log N) ^ (1 / 5 : ℝ) * (Real.log N) ^ (4 / 5 : ℝ) = Real.log N := by
      rw [← Real.rpow_add hLpos]
      norm_num
    calc
      (Real.log N) ^ (4 / 5 : ℝ) = 1 * (Real.log N) ^ (4 / 5 : ℝ) := by ring
      _ < (c * (Real.log N) ^ (1 / 5 : ℝ) / (2 * B * Real.log (Real.log N))) *
            (Real.log N) ^ (4 / 5 : ℝ) := hmul
      _ = c * Real.log N / (2 * B * Real.log (Real.log N)) := by
          rw [div_mul_eq_mul_div]
          have hn : c * (Real.log N) ^ (1 / 5 : ℝ) * (Real.log N) ^ (4 / 5 : ℝ) =
              c * Real.log N := by rw [mul_assoc, hmulpow]
          rw [hn]
  · have hL14pos : 0 < (Real.log N) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have h2' : 2 * B * (Real.log (Real.log N) / (Real.log N) ^ (1 / 4 : ℝ)) < c := by
      have hm := mul_lt_mul_of_pos_left h3 (by positivity : 0 < 2 * B)
      have heq : 2 * B * (c / (2 * B)) = c := by field_simp
      linarith [hm, heq]
    have h3' : 2 * B * Real.log (Real.log N) < c * (Real.log N) ^ (1 / 4 : ℝ) := by
      have hm := mul_lt_mul_of_pos_right h2' hL14pos
      have heq : (2 * B * (Real.log (Real.log N) / (Real.log N) ^ (1 / 4 : ℝ))) *
            (Real.log N) ^ (1 / 4 : ℝ) = 2 * B * Real.log (Real.log N) := by
        field_simp [ne_of_gt hL14pos]
      linarith [hm, heq]
    have hdenpos : 0 < 2 * B * Real.log (Real.log N) := by positivity
    have h4 : 1 < c * (Real.log N) ^ (1 / 4 : ℝ) / (2 * B * Real.log (Real.log N)) := by
      rw [lt_div_iff₀ hdenpos]
      linarith [h3']
    have hL34pos : 0 < (Real.log N) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hmul := mul_lt_mul_of_pos_right h4 hL34pos
    have hmulpow : (Real.log N) ^ (1 / 4 : ℝ) * (Real.log N) ^ (3 / 4 : ℝ) = Real.log N := by
      rw [← Real.rpow_add hLpos]
      norm_num
    calc
      (Real.log N) ^ (3 / 4 : ℝ) = 1 * (Real.log N) ^ (3 / 4 : ℝ) := by ring
      _ ≤ (c * (Real.log N) ^ (1 / 4 : ℝ) / (2 * B * Real.log (Real.log N))) *
            (Real.log N) ^ (3 / 4 : ℝ) := by linarith [hmul]
      _ = c * Real.log N / (2 * B * Real.log (Real.log N)) := by
          rw [div_mul_eq_mul_div]
          have hn : c * (Real.log N) ^ (1 / 4 : ℝ) * (Real.log N) ^ (3 / 4 : ℝ) =
              c * Real.log N := by rw [mul_assoc, hmulpow]
          rw [hn]


private lemma interval_const_alg489b (c z : ℝ) (hz : z ≠ 0) :
    (1 / z - -(1 / z)) • c = c * (2 / z) := by
  rw [smul_eq_mul, sub_neg_eq_add, ← add_div]
  have h2 : (1 + 1) / z = 2 / z := by norm_num
  rw [h2, mul_comm]

private lemma err_const_algebra489b (q Q L : ℝ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (2 * q * L) ^ 2 * (2 / (q * Q)) = 8 * (q / Q) * L ^ 2 := by
  field_simp [hq, hQ]
  ring

set_option maxHeartbeats 2000000

/-- LEAF. Page 47 displays 17 to 20: discard the bad characters using their
large modulus, their density and Parseval. The good character energy is
retained as a variable V, without estimating it. CONDITIONAL ON the two inputs. -/
theorem remainder_to_good
    (hzero : CharacterZeroFreeRegion) (hdensity : FixedModulusDensity) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ V : ℝ, 0 ≤ V →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        goodEnergy q N (localization N η) (windowLength N η) (arcExponent η A) ≤ V) →
      ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        1 ≤ a → a ≤ q → Nat.Coprime a q →
        remainderArcMass N (localization N η) (windowLength N η) (arcExponent η A) q a ≤
          C * (V + localization N η / Real.log N ^ (2 * A + 3)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro η A hη hη10 hA
  have hBpos0 : 0 < arcExponent η A := by
    unfold arcExponent
    apply mul_pos (by positivity) (by linarith)
  set B : ℝ := arcExponent η A with hBdef
  have hBpos : 0 < B := by rw [hBdef]; exact hBpos0
  set M : ℝ := (34 / 5) * B + 14 with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  set K : ℝ := (4 / 3) * (2 * M + 2 * A + 10) with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  obtain ⟨C_d, hCd, hdens0⟩ := hdensity 1 one_pos
  obtain ⟨c, hc, hzf0⟩ := hzero (1 / K) (by positivity)
  set C : ℝ := 3 * (4 * Real.exp 48 * C_d ^ 2 + 9) with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, ?_⟩
  have hev_basic := basic_eventually489b hη hη10
  have hev_ana := analytic_eventually489b hη hη10 hA hBdef hBpos hc
  have hev : ∀ᶠ N : ℝ in Filter.atTop,
      (Real.exp 100 ≤ N ∧
        3 ≤ Real.log N ∧
        2 ≤ localization N η ∧
        localization N η + 2 ≤ N ∧
        localization N η ≤ N ∧
        2 ≤ fareyOrder (windowLength N η) ∧
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
          (q : ℝ) * localization N η ≤ N)) ∧
      (Real.log N ^ (2 * A + 5) ≤ N ^ (7 / 12 : ℝ) ∧
        2 * B * Real.log (Real.log N) / Real.log N ≤ 1 / 2 ∧
        (Real.log N) ^ (4 / 5 : ℝ) < c * Real.log N / (2 * B * Real.log (Real.log N)) ∧
        (Real.log N) ^ (3 / 4 : ℝ) ≤ c * Real.log N / (2 * B * Real.log (Real.log N))) := by
    filter_upwards [hev_basic, hev_ana] with N hb ha
    exact ⟨hb, ha⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, hCpos, ?_⟩
  intro N hN V hV hgood q a hq hqQ ha1 haq hcop
  obtain ⟨⟨hNexp, hL3, hY2, hYadd2, hYleN, hQ2, hqYall⟩,
    ⟨herr, hsigma, hCbig, hCge⟩⟩ := hN₀ N hN
  have hNpos : 0 < N := (Real.exp_pos 100).trans_le hNexp
  have hN1 : 1 ≤ N := by
    have h101 : (101 : ℝ) ≤ Real.exp 100 := by
      have h := Real.add_one_le_exp (100 : ℝ)
      linarith
    linarith
  have hL1 : 1 ≤ Real.log N := by linarith
  have hLpos : 0 < Real.log N := by linarith
  have hYpos : 0 < localization N η := by linarith
  have hQpos : 0 < fareyOrder (windowLength N η) := by linarith
  haveI : NeZero q := ⟨show q ≠ 0 by omega⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqY : (q : ℝ) * localization N η ≤ N := hqYall q hq hqQ
  have hq_le_N : (q : ℝ) ≤ N := by
    have h := mul_le_mul_of_nonneg_left hY2 hq0.le
    nlinarith
  have hq_le_Q : (q : ℝ) ≤ fareyOrder (windowLength N η) := hqQ
  have hunit_a : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hφpos : 0 < Nat.totient q := Nat.totient_pos.mpr (show 0 < q by omega)
  have hφposR : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hφpos
  let Y : ℝ := localization N η
  let H : ℝ := windowLength N η
  let Q : ℝ := fareyOrder H
  let Iq : Set ℝ := Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q))
  let Eset : Set ℝ := puncturedEnvelope N Y H B q
  have hY_eq : Y = localization N η := rfl
  have hH_eq : H = windowLength N η := rfl
  have hQ_eq : Q = fareyOrder (windowLength N η) := rfl
  have hEset_meas : MeasurableSet Eset :=
    measurableSet_puncturedEnvelope489b N Y H B q
  have hEset_sub_Iq : Eset ⊆ Iq := by
    intro t ht
    dsimp [Eset, Iq, puncturedEnvelope] at ht ⊢
    exact ht.1
  have hsubset_half : Iq ⊆ Set.Icc (-1/2 : ℝ) (1/2) := by
    intro t ht
    dsimp [Iq, Q] at ht ⊢
    have hqQ : 2 ≤ (q : ℝ) * fareyOrder (windowLength N η) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := hq1
      have h2 : (2 : ℝ) ≤ fareyOrder (windowLength N η) := hQ2
      simpa using mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    have hle : 1 / ((q : ℝ) * fareyOrder (windowLength N η)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Set.mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2, hle]
  -- good and bad character sets
  let goodSet : Finset (DirichletCharacter ℂ q) := goodCharacters q N Y B
  let badSet : Finset (DirichletCharacter ℂ q) := Finset.univ \ goodSet
  have hcard_good : (goodSet.card : ℝ) ≤ (Nat.totient q : ℝ) := by
    have hsub : goodSet ⊆ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
      Finset.subset_univ _
    have hcard_le : goodSet.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
      Finset.card_le_card hsub
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [huniv] at hcard_le
    exact_mod_cast hcard_le
  -- functions
  let φc : ℂ := (Nat.totient q : ℂ)
  let G : ℝ → ℂ := fun t => (1 / φc) *
    ∑ χ ∈ goodSet, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
      characterSum χ Y t
  let Bd : ℝ → ℂ := fun t => (1 / φc) *
    ∑ χ ∈ badSet, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar *
      characterSum χ Y t
  let Err : ℝ → ℂ := fun t =>
    ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k => ¬ Nat.Coprime k q),
      (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * ((a : ℝ) / q + t))
  have hsplit : ∀ t : ℝ, secondRemainder Y q a t = G t + Bd t + Err t := by
    intro t
    have hexp := secondSum_char_expansion489b hq a hcop Y t
    have hsum_split :
        (∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * characterSum χ Y t)
        = (∑ χ ∈ goodSet, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * characterSum χ Y t)
          + ∑ χ ∈ badSet, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * characterSum χ Y t := by
      have h := Finset.sum_sdiff (s₁ := goodSet) (s₂ := Finset.univ) (f := fun χ =>
        χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * characterSum χ Y t)
        (Finset.subset_univ goodSet)
      dsimp [badSet]
      rw [← h, add_comm]
    dsimp [G, Bd, Err]
    unfold secondRemainder
    rw [hexp, hsum_split]
    ring
  -- continuity and integrability
  have hGcont : Continuous G := by
    dsimp [G]
    apply continuous_const.mul
    exact continuous_finsetSum _ (fun χ _ =>
      continuous_const.mul (characterSum_continuous489b χ Y))
  have hBdcont : Continuous Bd := by
    dsimp [Bd]
    apply continuous_const.mul
    exact continuous_finsetSum _ (fun χ _ =>
      continuous_const.mul (characterSum_continuous489b χ Y))
  have hErrcont : Continuous Err := by
    dsimp [Err]
    apply continuous_finsetSum
    intro k _
    apply continuous_const.mul
    unfold phase
    fun_prop
  have hG2cont : Continuous (fun t : ℝ => ‖G t‖ ^ 2) :=
    (continuous_norm.comp hGcont).pow 2
  have hBd2cont : Continuous (fun t : ℝ => ‖Bd t‖ ^ 2) :=
    (continuous_norm.comp hBdcont).pow 2
  have hErr2cont : Continuous (fun t : ℝ => ‖Err t‖ ^ 2) :=
    (continuous_norm.comp hErrcont).pow 2
  have intIq : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f Iq volume := by
    intro f hf
    have h := hf.integrableOn_Icc (μ := volume)
      (a := -(1 / ((q : ℝ) * Q))) (b := 1 / ((q : ℝ) * Q))
    simpa [Iq] using h
  have intEset : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f Eset volume := by
    intro f hf
    exact (intIq hf).mono_set hEset_sub_Iq
  have hIntG : IntegrableOn (fun t : ℝ => ‖G t‖ ^ 2) Eset volume := intEset hG2cont
  have hIntBd : IntegrableOn (fun t : ℝ => ‖Bd t‖ ^ 2) Eset volume := intEset hBd2cont
  have hIntErr : IntegrableOn (fun t : ℝ => ‖Err t‖ ^ 2) Eset volume := intEset hErr2cont
  have hIntSum : IntegrableOn
      (fun t : ℝ => ‖G t‖ ^ 2 + ‖Bd t‖ ^ 2 + ‖Err t‖ ^ 2) Eset volume :=
    (hIntG.add hIntBd).add hIntErr
  have hdecomp : remainderArcMass N Y H B q a ≤
      3 * ((∫ t in Eset, ‖G t‖ ^ 2) + (∫ t in Eset, ‖Bd t‖ ^ 2) +
        (∫ t in Eset, ‖Err t‖ ^ 2)) := by
    have hmono : ∫ t in Eset, ‖secondRemainder Y q a t‖ ^ 2 ≤
        ∫ t in Eset, 3 * (‖G t‖ ^ 2 + ‖Bd t‖ ^ 2 + ‖Err t‖ ^ 2) := by
      apply setIntegral_mono_on
      · have hc : Continuous (fun t : ℝ => ‖secondRemainder Y q a t‖ ^ 2) :=
          (continuous_norm.comp (secondRemainder_continuous489b a Y)).pow 2
        exact intEset hc
      · have hc : Continuous (fun t : ℝ => 3 * (‖G t‖ ^ 2 + ‖Bd t‖ ^ 2 + ‖Err t‖ ^ 2)) :=
          continuous_const.mul (hG2cont.add hBd2cont |>.add hErr2cont)
        exact intEset hc
      · exact hEset_meas
      · intro t _
        rw [hsplit t]
        exact norm_sum_three_sq489b (G t) (Bd t) (Err t)
    have hsimp : ∫ t in Eset, 3 * (‖G t‖ ^ 2 + ‖Bd t‖ ^ 2 + ‖Err t‖ ^ 2) =
        3 * ((∫ t in Eset, ‖G t‖ ^ 2) + (∫ t in Eset, ‖Bd t‖ ^ 2) +
          (∫ t in Eset, ‖Err t‖ ^ 2)) := by
      rw [integral_const_mul]
      have hIntG' : Integrable (fun t : ℝ => ‖G t‖ ^ 2) (volume.restrict Eset) := hIntG
      have hIntBd' : Integrable (fun t : ℝ => ‖Bd t‖ ^ 2) (volume.restrict Eset) := hIntBd
      have hIntErr' : Integrable (fun t : ℝ => ‖Err t‖ ^ 2) (volume.restrict Eset) := hIntErr
      have h1 : ∫ t in Eset, (‖G t‖ ^ 2 + ‖Bd t‖ ^ 2 + ‖Err t‖ ^ 2) =
          (∫ t in Eset, ‖G t‖ ^ 2) + (∫ t in Eset, ‖Bd t‖ ^ 2) +
            (∫ t in Eset, ‖Err t‖ ^ 2) := by
        rw [integral_add (μ := volume.restrict Eset)
          (f := fun t : ℝ => ‖G t‖ ^ 2 + ‖Bd t‖ ^ 2)
          (g := fun t : ℝ => ‖Err t‖ ^ 2) (hIntG'.add hIntBd') hIntErr']
        rw [integral_add (μ := volume.restrict Eset)
          (f := fun t : ℝ => ‖G t‖ ^ 2) (g := fun t : ℝ => ‖Bd t‖ ^ 2)
          hIntG' hIntBd']
      rw [h1]
    have hgoal : remainderArcMass N Y H B q a =
        ∫ t in Eset, ‖secondRemainder Y q a t‖ ^ 2 := by
      dsimp [remainderArcMass, Eset]
    rw [hgoal]
    exact hmono.trans_eq hsimp
  have hIntG_le : ∫ t in Eset, ‖G t‖ ^ 2 ≤ V := by
    have hpt : ∀ t : ℝ, ‖G t‖ ^ 2 ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ goodSet, ‖characterSum χ Y t‖ ^ 2 := by
      intro t
      dsimp [G]
      exact good_sum_norm_sq_le489b (q := q) goodSet a hunit_a hcard_good Y t
    let F : ℝ → ℝ := fun t => ∑ χ ∈ goodSet, ‖characterSum χ Y t‖ ^ 2
    have hFcont : Continuous F := by
      dsimp [F]
      exact continuous_finsetSum _ (fun χ _ =>
        (characterSum_continuous489b χ Y).norm.pow 2)
    have hFintIq : IntegrableOn F Iq volume := intIq hFcont
    have hFintE : IntegrableOn F Eset volume := intEset hFcont
    have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hmonoG : ∫ t in Eset, ‖G t‖ ^ 2 ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) * ∫ t in Eset, F t := by
      have h := setIntegral_mono_on hIntG (hFintE.const_mul ((q : ℝ) / (Nat.totient q : ℝ)))
        hEset_meas (fun t _ => hpt t)
      rw [integral_const_mul] at h
      exact h
    have hF_le : ∫ t in Eset, F t ≤ ∫ t in Iq, F t :=
      setIntegral_mono_set hFintIq (Filter.Eventually.of_forall hF_nonneg)
        (Filter.Eventually.of_forall hEset_sub_Iq)
    have hF_eq : ∫ t in Iq, F t = ∑ χ ∈ goodSet,
        ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2 := by
      dsimp [F]
      rw [integral_finsetSum goodSet (fun χ _ =>
        intIq (f := fun t => ‖characterSum χ Y t‖ ^ 2)
          ((characterSum_continuous489b χ Y).norm.pow 2))]
    have hgoodE : goodEnergy q N Y H B = ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ goodSet, ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2 := by
      dsimp [goodEnergy, goodSet, Iq, Q, H, Y]
    have hgood_B : goodEnergy q N Y H B ≤ V := by
      have h := hgood q hq hqQ
      simpa [Y, H, ← hBdef] using h
    calc
      ∫ t in Eset, ‖G t‖ ^ 2 ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ∫ t in Eset, F t := hmonoG
      _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ∫ t in Iq, F t := by
          apply mul_le_mul_of_nonneg_left hF_le
          positivity
      _ = ((q : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ ∈ goodSet, ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2 := by rw [hF_eq]
      _ = goodEnergy q N Y H B := hgoodE.symm
      _ ≤ V := hgood_B
  have hErr_bound_pt : ∀ t : ℝ, ‖Err t‖ ≤ 2 * (q : ℝ) * Real.log N := by
    intro t
    dsimp [Err]
    have h := nonCoprime_error_norm489b (q := q) hq (N := N) (Y := Y)
      (by linarith) (by simpa [Y] using hYleN) a t
    simpa [Y] using h
  have hIntErr_le : ∫ t in Eset, ‖Err t‖ ^ 2 ≤
      8 * localization N η / Real.log N ^ (2 * A + 3) := by
    have hqQ : 2 ≤ (q : ℝ) * Q := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := hq1
      have h2 : (2 : ℝ) ≤ Q := hQ2
      simpa using mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 2) (by linarith)
    have hqQpos : 0 < (q : ℝ) * Q := by positivity
    let c0 : ℝ := (2 * (q : ℝ) * Real.log N) ^ 2
    have hpt : ∀ t : ℝ, ‖Err t‖ ^ 2 ≤ c0 := by
      intro t
      have h := hErr_bound_pt t
      have h0 := norm_nonneg (Err t)
      dsimp [c0]
      nlinarith
    have hconst_Iq : IntegrableOn (fun _ : ℝ => c0) Iq volume :=
      intIq continuous_const
    have h1 : ∫ t in Eset, ‖Err t‖ ^ 2 ≤ ∫ t in Eset, c0 :=
      setIntegral_mono_on hIntErr (hconst_Iq.mono_set hEset_sub_Iq) hEset_meas
        (fun t _ => hpt t)
    have h2 : ∫ t in Eset, c0 ≤ ∫ t in Iq, c0 :=
      setIntegral_mono_set hconst_Iq
        (Filter.Eventually.of_forall (fun _ => by dsimp [c0]; positivity))
        (Filter.Eventually.of_forall hEset_sub_Iq)
    have hIq_val : ∫ t in Iq, c0 = c0 * (2 / ((q : ℝ) * Q)) := by
      dsimp [Iq]
      have hle : -(1 / ((q : ℝ) * Q)) ≤ 1 / ((q : ℝ) * Q) := by
        have : 0 < 1 / ((q : ℝ) * Q) := one_div_pos.mpr hqQpos
        linarith
      rw [setIntegral_Icc_eq489b (fun _ : ℝ => c0) hle, intervalIntegral.integral_const,
        interval_const_alg489b c0 ((q : ℝ) * Q) (ne_of_gt hqQpos)]
    have hc0_bound : c0 * (2 / ((q : ℝ) * Q)) ≤ 8 * (Real.log N)^2 := by
      dsimp [c0]
      have hQpos' : 0 < Q := by linarith
      calc
        (2 * (q : ℝ) * Real.log N) ^ 2 * (2 / ((q : ℝ) * Q))
            = 8 * ((q : ℝ) / Q) * (Real.log N) ^ 2 :=
              err_const_algebra489b (q : ℝ) Q (Real.log N) (ne_of_gt hq0) (ne_of_gt hQpos')
        _ ≤ 8 * (Real.log N) ^ 2 := by
            have hqdiv : (q : ℝ) / Q ≤ 1 := (div_le_one hQpos').mpr hq_le_Q
            have hsq : 0 ≤ (Real.log N) ^ 2 := sq_nonneg _
            nlinarith
    have hL2_le : (Real.log N)^2 ≤ localization N η / Real.log N ^ (2*A+3) := by
      have hLApos : 0 < Real.log N ^ (2*A+3) := Real.rpow_pos_of_pos hLpos _
      have hLadd : Real.log N ^ (2*A+5) = (Real.log N ^ (2*A+3)) * (Real.log N)^2 := by
        rw [show (2*A+5 : ℝ) = (2*A+3) + 2 by ring,
            Real.rpow_add hLpos, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      have hYge : N ^ (7/12 : ℝ) ≤ localization N η := by
        unfold localization
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hpow_le : Real.log N ^ (2*A+5) ≤ localization N η := herr.trans hYge
      rw [hLadd] at hpow_le
      rw [le_div_iff₀ hLApos]
      simpa [mul_comm] using hpow_le
    calc
      ∫ t in Eset, ‖Err t‖ ^ 2 ≤ c0 * (2 / ((q : ℝ) * Q)) :=
        (h1.trans h2).trans_eq hIq_val
      _ ≤ 8 * (Real.log N)^2 := hc0_bound
      _ ≤ 8 * (localization N η / Real.log N ^ (2*A+3)) := by
          have := mul_le_mul_of_nonneg_left hL2_le (by norm_num : (0:ℝ) ≤ 8)
          linarith
      _ = 8 * localization N η / Real.log N ^ (2*A+3) := by ring
  have hIntBd_le : ∫ t in Eset, ‖Bd t‖ ^ 2 ≤
      4 * Real.exp 48 * C_d ^ 2 * localization N η / Real.log N ^ (2 * A + 3) := by
    by_cases hbad_empty : badSet = ∅
    · have hBd_zero : ∀ t, Bd t = 0 := by
        intro t; dsimp [Bd]; rw [hbad_empty]; simp
      have hzero : ∫ t in Eset, ‖Bd t‖ ^ 2 = 0 := by simp [hBd_zero]
      rw [hzero]
      apply div_nonneg
      · positivity
      · exact le_of_lt (Real.rpow_pos_of_pos hLpos _)
    · have hbad_nonempty : badSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
      have hpt_bad : ∀ t : ℝ, ‖Bd t‖ ^ 2 ≤
          ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) *
            ∑ χ ∈ badSet, ‖characterSum χ Y t‖ ^ 2 := by
        intro t
        dsimp [Bd]
        exact bad_sum_norm_sq_le489b (q := q) badSet a hunit_a Y t
      let Fb : ℝ → ℝ := fun t => ∑ χ ∈ badSet, ‖characterSum χ Y t‖ ^ 2
      have hFbcont : Continuous Fb := by
        dsimp [Fb]
        exact continuous_finsetSum _ (fun χ _ =>
          (characterSum_continuous489b χ Y).norm.pow 2)
      have hFbintIq : IntegrableOn Fb Iq volume := intIq hFbcont
      have hFbintE : IntegrableOn Fb Eset volume := intEset hFbcont
      have hFb_nonneg : ∀ t : ℝ, 0 ≤ Fb t := fun t =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hBd_bound1 : ∫ t in Eset, ‖Bd t‖ ^ 2 ≤
          ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) * ∫ t in Eset, Fb t := by
        have h := setIntegral_mono_on hIntBd
          (hFbintE.const_mul (((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ)))
          hEset_meas (fun t _ => hpt_bad t)
        rw [integral_const_mul] at h
        exact h
      have hFb_le : ∫ t in Eset, Fb t ≤ ∫ t in Iq, Fb t :=
        setIntegral_mono_set hFbintIq (Filter.Eventually.of_forall hFb_nonneg)
          (Filter.Eventually.of_forall hEset_sub_Iq)
      have hFb_eq : ∫ t in Iq, Fb t = ∑ χ ∈ badSet,
          ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2 := by
        dsimp [Fb]
        rw [integral_finsetSum badSet (fun χ _ =>
          intIq (f := fun t => ‖characterSum χ Y t‖ ^ 2)
            ((characterSum_continuous489b χ Y).norm.pow 2))]
      have hIq_bound : ∀ χ : DirichletCharacter ℂ q,
          ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2 ≤ 4 * Y * (Real.log N) ^ 2 := by
        intro χ
        have hY0 : 0 ≤ Y := by linarith
        have hYle : Y ≤ N := by simpa [Y] using hYleN
        exact characterSum_Iq_bound489b (q := q) χ hq hY0 hYle hN1 hL1 hQ2
      have hFb_bound : ∫ t in Iq, Fb t ≤ 4 * (badSet.card : ℝ) * Y * (Real.log N)^2 := by
        rw [hFb_eq]
        calc
          ∑ χ ∈ badSet, ∫ t in Iq, ‖characterSum χ Y t‖ ^ 2
              ≤ ∑ _χ ∈ badSet, (4 * Y * (Real.log N) ^ 2) :=
                Finset.sum_le_sum (fun χ _ => hIq_bound χ)
          _ = (badSet.card : ℝ) * (4 * Y * (Real.log N) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * (badSet.card : ℝ) * Y * (Real.log N) ^ 2 := by ring
      have hBd_bound2 : ∫ t in Eset, ‖Bd t‖ ^ 2 ≤
          4 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) ^ 2 * Y *
            (Real.log N) ^ 2 := by
        calc
          ∫ t in Eset, ‖Bd t‖ ^ 2
              ≤ ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) *
                  ∫ t in Eset, Fb t := hBd_bound1
          _ ≤ ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) *
                  ∫ t in Iq, Fb t := by
                apply mul_le_mul_of_nonneg_left hFb_le
                positivity
          _ ≤ ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) *
                  (4 * (badSet.card : ℝ) * Y * (Real.log N) ^ 2) := by
                apply mul_le_mul_of_nonneg_left hFb_bound
                positivity
          _ = 4 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) ^ 2 *
                  Y * (Real.log N) ^ 2 := by ring
      -- density bound for number of bad characters
      have hdens_q : (∑ χ : DirichletCharacter ℂ q,
          Density279.zeroCount χ (1 - 2 * B * Real.log (Real.log N) / Real.log N) Y) ≤
          ENNReal.ofReal (C_d * ((q : ℝ) * Y) ^ ((12 / 5 + 1) *
            (1 - (1 - 2 * B * Real.log (Real.log N) / Real.log N))) *
            Real.log ((q : ℝ) * Y) ^ (14 : ℕ)) := by
        have h := hdens0 q (inferInstance : NeZero q) Y
          (1 - 2 * B * Real.log (Real.log N) / Real.log N) ?_ ?_ ?_
        · simpa [Y] using h
        · simpa [Y] using hY2
        · have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL1
          have hdiv : 0 ≤ 2 * B * Real.log (Real.log N) / Real.log N := by positivity
          linarith
        · have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL1
          have hdiv : 0 ≤ 2 * B * Real.log (Real.log N) / Real.log N := by positivity
          linarith
      have hcard_bad : (badSet.card : ℝ) ≤ C_d * Real.log N ^ M := by
        have h := badCharacters_card_le489b (q := q) hq (N := N) (Y := Y) (B := B)
          (C_d := C_d) hL1 hY2 (le_of_lt hBpos) (by simpa [Y] using hqY) hCd hdens_q
        have h' : (((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            goodCharacters q N Y B).card : ℝ) ≤ C_d * Real.log N ^ M := by
          simpa [hMdef] using h
        simpa [badSet, goodSet] using h'
      -- zero from the nonempty bad set and modulus lower bound
      obtain ⟨χ0, hχ0⟩ := hbad_nonempty
      have hχ0_mem : χ0 ∈ (Finset.univ \ goodCharacters q N Y B) := by
        simpa [badSet, goodSet] using hχ0
      obtain ⟨ρ0, hzρ, hσρ, hreρ, himρ, hexρ⟩ := badCharacters_exists_zero489b hχ0_mem
      have hzf_q : ∀ χ : DirichletCharacter ℂ q, ∀ s : ℂ,
          (χ ≠ 1 ∨ s ≠ 1) →
          1 - c / max ((q : ℝ) ^ (1 / K)) (Real.log (|s.im| + 2) ^ (4 / 5 : ℝ)) < s.re →
          DirichletCharacter.LFunction χ s ≠ 0 := by
        intro χ s hne hlt
        exact hzf0 q (inferInstance : NeZero q) χ s hne hlt
      have hqpow_lower : (c * Real.log N / (2 * B * Real.log (Real.log N))) ^ K ≤ (q : ℝ) := by
        apply bad_modulus_ge489b (q := q) (by exact_mod_cast hq) hKpos hc hBpos (by rfl) hL3
          (by simpa [Y] using hYadd2) hzf_q hCbig hzρ ?_ himρ hexρ
        exact hσρ
      have hq_ge_pow : (Real.log N) ^ ((3 / 4 : ℝ) * K) ≤ (q : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (Real.log N) ^ (3 / 4 : ℝ))
          hCge (le_of_lt hKpos)
        have heq : ((Real.log N) ^ (3 / 4 : ℝ)) ^ K = (Real.log N) ^ ((3 / 4 : ℝ) * K) := by
          rw [Real.rpow_mul hLpos.le]
        rw [heq] at hpow
        exact hpow.trans hqpow_lower
      have hq_lower : (Real.log N) ^ (2 * M + 2 * A + 10) ≤ (q : ℝ) := by
        have hexpK : (3 / 4 : ℝ) * K = 2 * M + 2 * A + 10 := by
          rw [hKdef]; ring
        rwa [hexpK] at hq_ge_pow
      have hq_ge3R : (3 : ℝ) ≤ (q : ℝ) := by
        have hLexp : (3 : ℝ) ≤ (Real.log N) ^ (2 * M + 2 * A + 10) := by
          have h1 : (Real.log N) ^ (1 : ℝ) ≤ (Real.log N) ^ (2 * M + 2 * A + 10) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hMpos, hA])
          rw [Real.rpow_one] at h1
          linarith [hL3]
        linarith
      have hq3 : 3 ≤ q := by exact_mod_cast hq_ge3R
      have htot := totient_lower_bound489b hq3
      have hlogq_le : Real.log (q : ℝ) ≤ Real.log N :=
        Real.log_le_log hq0 hq_le_N
      have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
      have hdenpos : 0 < Real.exp 24 * (Real.log (q : ℝ)) ^ 2 :=
        mul_pos (Real.exp_pos 24) (pow_pos hlogqpos 2)
      have hφ_lower : (q : ℝ) / (Real.exp 24 * (Real.log (q : ℝ)) ^ 2) ≤ (q.totient : ℝ) := by
        rw [div_le_iff₀ hdenpos, mul_comm]
        exact htot
      have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      have hratio : (q : ℝ) / (q.totient : ℝ) ^ 2 ≤ Real.exp 48 * (Real.log N) ^ 4 / (q : ℝ) := by
        have hφsq : (q : ℝ) ^ 2 ≤ Real.exp 48 * (Real.log (q : ℝ)) ^ 4 * (q.totient : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) htot 2
          have he : (Real.exp 24 * (Real.log (q : ℝ)) ^ 2 * (q.totient : ℝ)) ^ 2 =
              Real.exp 48 * (Real.log (q : ℝ)) ^ 4 * (q.totient : ℝ) ^ 2 := by
            rw [show Real.exp 48 = Real.exp 24 * Real.exp 24 by rw [← Real.exp_add]; norm_num]
            ring
          simpa [he] using hsq
        have hlog4_le : (Real.log (q : ℝ)) ^ 4 ≤ (Real.log N) ^ 4 :=
          pow_le_pow_left₀ hlogq_nonneg hlogq_le 4
        have hφsq' : (q : ℝ) ^ 2 ≤ Real.exp 48 * (Real.log N) ^ 4 * (q.totient : ℝ) ^ 2 := by
          have hE : 0 ≤ Real.exp 48 := by positivity
          exact hφsq.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog4_le hE) (sq_nonneg _))
        have hφsq_pos : 0 < (q.totient : ℝ) ^ 2 := sq_pos_of_pos hφposR
        have hstep : (q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 ≤ Real.exp 48 * (Real.log N) ^ 4 := by
          rw [div_le_iff₀ hφsq_pos]
          linarith [hφsq']
        calc
          (q : ℝ) / (q.totient : ℝ) ^ 2 = ((q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) / (q : ℝ) := by
            field_simp [ne_of_gt hq0]
          _ ≤ (Real.exp 48 * (Real.log N) ^ 4) / (q : ℝ) :=
            div_le_div_of_nonneg_right hstep hq0.le
      have hcard_bad_sq : (badSet.card : ℝ) ^ 2 ≤ C_d ^ 2 * (Real.log N) ^ (2 * M) := by
        calc
          (badSet.card : ℝ) ^ 2 ≤ (C_d * Real.log N ^ M) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_bad 2
          _ = C_d ^ 2 * (Real.log N) ^ (2 * M) := by
            rw [mul_pow]
            congr 1
            rw [sq, ← Real.rpow_add hLpos]
            ring_nf
      have hbound_bad :
          4 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) ^ 2 *
              Y * (Real.log N) ^ 2 ≤
            4 * Real.exp 48 * C_d ^ 2 * Y / (Real.log N) ^ (2 * A + 3) := by
        have h1 : 4 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) ^ 2 *
              Y * (Real.log N) ^ 2 ≤
            4 * (Real.exp 48 * (Real.log N) ^ 4 / (q : ℝ)) *
              (C_d ^ 2 * (Real.log N) ^ (2 * M)) * Y * (Real.log N) ^ 2 := by
          gcongr
        have hqinv : (1 : ℝ) / (q : ℝ) ≤ 1 / (Real.log N) ^ (2 * M + 2 * A + 9) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hpow_le : (Real.log N) ^ (2 * M + 2 * A + 9) ≤
              (Real.log N) ^ (2 * M + 2 * A + 10) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          exact hpow_le.trans hq_lower
        have hL4 : (Real.log N) ^ 4 = (Real.log N) ^ (4 : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
        have hL2 : (Real.log N) ^ 2 = (Real.log N) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast]; norm_num
        have hmulpow : (Real.log N) ^ (4 : ℝ) * (Real.log N) ^ (2 * M) *
              (Real.log N) ^ (2 : ℝ) = (Real.log N) ^ (2 * M + 6) := by
          rw [← Real.rpow_add hLpos (4 : ℝ) (2 * M),
            ← Real.rpow_add hLpos (4 + 2 * M) (2 : ℝ)]
          congr 1
          ring
        have hstep : 4 * (Real.exp 48 * (Real.log N) ^ 4 / (q : ℝ)) *
              (C_d ^ 2 * (Real.log N) ^ (2 * M)) * Y * (Real.log N) ^ 2 =
            (4 * Real.exp 48 * C_d ^ 2 * Y) * ((Real.log N) ^ (2 * M + 6) / (q : ℝ)) := by
          rw [hL4, hL2]
          have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
          have hm := hmulpow
          calc
            4 * (Real.exp 48 * (Real.log N) ^ (4 : ℝ) / (q : ℝ)) *
                  (C_d ^ 2 * (Real.log N) ^ (2 * M)) * Y * (Real.log N) ^ (2 : ℝ)
                = (4 * Real.exp 48 * C_d ^ 2 * Y) *
                    (((Real.log N) ^ (4 : ℝ) * (Real.log N) ^ (2 * M) *
                      (Real.log N) ^ (2 : ℝ)) / (q : ℝ)) := by
                  field_simp [hqne]
            _ = (4 * Real.exp 48 * C_d ^ 2 * Y) *
                    ((Real.log N) ^ (2 * M + 6) / (q : ℝ)) := by rw [hm]
        have hlast : (Real.log N) ^ (2 * M + 6) / (q : ℝ) ≤
            1 / (Real.log N) ^ (2 * A + 3) := by
          have hmul := mul_le_mul_of_nonneg_left hqinv
            (by positivity : 0 ≤ (Real.log N) ^ (2 * M + 6))
          have heq1 : (Real.log N) ^ (2 * M + 6) / (q : ℝ) =
              (Real.log N) ^ (2 * M + 6) * (1 / (q : ℝ)) := by ring
          have heq2 : (Real.log N) ^ (2 * M + 6) * (1 / (Real.log N) ^ (2 * M + 2 * A + 9)) =
              1 / (Real.log N) ^ (2 * A + 3) := by
            rw [mul_one_div, ← Real.rpow_sub hLpos]
            have hexp : 2 * M + 6 - (2 * M + 2 * A + 9) = -(2 * A + 3) := by ring
            rw [hexp, Real.rpow_neg hLpos.le, one_div]
          rw [heq1]
          exact hmul.trans_eq heq2
        calc
          4 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 2) * (badSet.card : ℝ) ^ 2 *
                Y * (Real.log N) ^ 2
              ≤ 4 * (Real.exp 48 * (Real.log N) ^ 4 / (q : ℝ)) *
                  (C_d ^ 2 * (Real.log N) ^ (2 * M)) * Y * (Real.log N) ^ 2 := h1
          _ = (4 * Real.exp 48 * C_d ^ 2 * Y) * ((Real.log N) ^ (2 * M + 6) / (q : ℝ)) := hstep
          _ ≤ (4 * Real.exp 48 * C_d ^ 2 * Y) * (1 / (Real.log N) ^ (2 * A + 3)) :=
              mul_le_mul_of_nonneg_left hlast (by positivity)
          _ = 4 * Real.exp 48 * C_d ^ 2 * Y / (Real.log N) ^ (2 * A + 3) := by ring
      exact hBd_bound2.trans hbound_bad
  have hcombine :
      remainderArcMass N Y H B q a ≤
        3 * (V + (4 * Real.exp 48 * C_d ^ 2 + 8) *
          (localization N η / Real.log N ^ (2 * A + 3))) := by
    have ht_nonneg : 0 ≤ localization N η / Real.log N ^ (2 * A + 3) := by positivity
    have hBd2 : ∫ t in Eset, ‖Bd t‖ ^ 2 ≤
        (4 * Real.exp 48 * C_d ^ 2) *
          (localization N η / Real.log N ^ (2 * A + 3)) := by
      calc
        ∫ t in Eset, ‖Bd t‖ ^ 2
            ≤ 4 * Real.exp 48 * C_d ^ 2 * localization N η / Real.log N ^ (2 * A + 3) := hIntBd_le
        _ = (4 * Real.exp 48 * C_d ^ 2) *
              (localization N η / Real.log N ^ (2 * A + 3)) := by ring
    have hErr2 : ∫ t in Eset, ‖Err t‖ ^ 2 ≤
        8 * (localization N η / Real.log N ^ (2 * A + 3)) := by
      calc
        ∫ t in Eset, ‖Err t‖ ^ 2 ≤ 8 * localization N η / Real.log N ^ (2 * A + 3) := hIntErr_le
        _ = 8 * (localization N η / Real.log N ^ (2 * A + 3)) := by ring
    have hsum_le : (∫ t in Eset, ‖G t‖ ^ 2) + (∫ t in Eset, ‖Bd t‖ ^ 2) +
        (∫ t in Eset, ‖Err t‖ ^ 2) ≤
        V + (4 * Real.exp 48 * C_d ^ 2 + 8) *
          (localization N η / Real.log N ^ (2 * A + 3)) := by
      nlinarith [hIntG_le, hBd2, hErr2]
    calc
      remainderArcMass N Y H B q a
          ≤ 3 * ((∫ t in Eset, ‖G t‖ ^ 2) + (∫ t in Eset, ‖Bd t‖ ^ 2) +
              (∫ t in Eset, ‖Err t‖ ^ 2)) := hdecomp
      _ ≤ 3 * (V + (4 * Real.exp 48 * C_d ^ 2 + 8) *
            (localization N η / Real.log N ^ (2 * A + 3))) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  have htarget : 3 * (V + (4 * Real.exp 48 * C_d ^ 2 + 8) *
        (localization N η / Real.log N ^ (2 * A + 3))) ≤
      C * (V + localization N η / Real.log N ^ (2 * A + 3)) := by
    have ht_nonneg : 0 ≤ localization N η / Real.log N ^ (2 * A + 3) := by positivity
    have hE_nonneg : 0 ≤ Real.exp 48 := by positivity
    rw [hCdef]
    nlinarith [hV, ht_nonneg, mul_nonneg hV (by positivity : 0 ≤ 4 * Real.exp 48 * C_d ^ 2 + 8)]
  have hfinal := hcombine.trans htarget
  simpa [Y, H, ← hBdef] using hfinal



private lemma mem_goodCharacters489b {q : ℕ} [NeZero q] {N Y B : ℝ}
    {χ : DirichletCharacter ℂ q} :
    χ ∈ goodCharacters q N Y B ↔ ∀ ρ : ℂ,
      (χ ≠ 1 ∨ ρ ≠ 1) → 1 - 2 * B * Real.log (Real.log N) / Real.log N ≤ ρ.re →
      ρ.re ≤ 1 → |ρ.im| ≤ Y → DirichletCharacter.LFunction χ ρ ≠ 0 := by
  classical
  unfold goodCharacters
  rw [dif_neg (NeZero.ne q)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma goodCharacters_inv489b {q : ℕ} [NeZero q] {N Y B : ℝ}
    (χ : DirichletCharacter ℂ q) :
    χ⁻¹ ∈ goodCharacters q N Y B ↔ χ ∈ goodCharacters q N Y B := by
  classical
  have aux (ψ : DirichletCharacter ℂ q)
      (hψ : ψ ∈ goodCharacters q N Y B) : ψ⁻¹ ∈ goodCharacters q N Y B := by
    rw [mem_goodCharacters489b] at hψ ⊢
    intro ρ hne hlo hhi him hz
    by_cases hρ1 : ρ = 1
    · subst hρ1
      have hψinv : ψ⁻¹ ≠ 1 := by
        rcases hne with h | h
        · exact h
        · exact absurd rfl h
      exact DirichletCharacter.LFunction_apply_one_ne_zero hψinv hz
    · have hne' : (ψ ≠ 1 ∨ (starRingEnd ℂ) ρ ≠ 1) := by
        by_cases hψ1 : ψ = 1
        · right
          intro hc
          apply hρ1
          have := congrArg (starRingEnd ℂ) hc
          simpa using this
        · left; exact hψ1
      have hconj : DirichletCharacter.LFunction ψ ((starRingEnd ℂ) ρ) = 0 := by
        have hc := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj ψ⁻¹
          (s := ρ) hρ1
        rw [inv_inv] at hc
        simpa [hz] using hc
      have hlo' : 1 - 2 * B * Real.log (Real.log N) / Real.log N ≤
          ((starRingEnd ℂ) ρ).re := by simpa using hlo
      have hhi' : ((starRingEnd ℂ) ρ).re ≤ 1 := by simpa using hhi
      have him' : |((starRingEnd ℂ) ρ).im| ≤ Y := by simpa using him
      exact hψ ((starRingEnd ℂ) ρ) hne' hlo' hhi' him' hconj
  constructor
  · intro h
    have h' := aux χ⁻¹ h
    simpa using h'
  · exact aux χ

private lemma density_sum_real489b (hdensity : FixedModulusDensity)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ {q : ℕ} [NeZero q] (V σ : ℝ),
      2 ≤ V → 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ χ : DirichletCharacter ℂ q, (Density279.zeroCount χ σ V).toReal) ≤
        C_d * ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * V) ^ (14 : ℕ) := by
  obtain ⟨C, hC, hdens⟩ := hdensity ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ V σ hV hσ hσ1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hRpos : 0 < ((q : ℝ) * V) := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((q : ℝ) * V) :=
    Real.log_nonneg (by nlinarith)
  let R : ℝ := C * ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) *
      Real.log ((q : ℝ) * V) ^ (14 : ℕ)
  have hRnn : 0 ≤ R := by
    dsimp [R]
    have h1 : 0 ≤ ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) :=
      Real.rpow_nonneg hRpos.le _
    have h2 : 0 ≤ Real.log ((q : ℝ) * V) ^ (14 : ℕ) := pow_nonneg hlog_nonneg 14
    positivity
  have hineq := hdens q inferInstance V σ hV hσ hσ1
  have hle : (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ V) ≤ ENNReal.ofReal R := by
    simpa [R] using hineq
  have hsum_ne : (∑ ψ : DirichletCharacter ℂ q, Density279.zeroCount ψ σ V) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hfinite : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      Density279.zeroCount χ σ V ≠ ⊤ := by
    intro χ _
    exact ne_top_of_le_ne_top hsum_ne
      (Finset.single_le_sum (f := fun ψ => Density279.zeroCount ψ σ V)
        (fun _ _ => bot_le) (Finset.mem_univ χ))
  calc
    (∑ χ : DirichletCharacter ℂ q, (Density279.zeroCount χ σ V).toReal)
        = (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ V).toReal := by
          rw [ENNReal.toReal_sum hfinite]
    _ ≤ R := ENNReal.toReal_le_of_le_ofReal hRnn hle
    _ = C * ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * V) ^ (14 : ℕ) := rfl

private lemma zeroCount_eq_F_filter489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (F : Finset ℂ) {Y σ V : ℝ}
    (hF : ∀ ρ : ℂ, ρ ∈ F ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y)
    (hVY : V ≤ Y) (hσpos : 0 < σ) :
    (Density279.zeroCount χ σ V).toReal =
      ∑ ρ ∈ F.filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
  classical
  let S := F.filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V)
  have hzero : Density279.zeroCount χ σ V =
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ENNReal) := by
    unfold Density279.zeroCount
    rw [tsum_eq_sum (s := S) ?_]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      have hmem := (Finset.mem_filter.mp hρ).2
      have hFmem := (Finset.mem_filter.mp hρ).1
      have hz := ((hF ρ).mp hFmem).1
      have hβ := ((hF ρ).mp hFmem).2.2.1
      have hρ1 : ρ ≠ 1 := by intro he; rw [he, Complex.one_re] at hβ; linarith
      have hdisj : (χ ≠ 1 ∨ ρ ≠ 1) := by
        by_cases hχ : χ = 1
        · right; exact hρ1
        · left; exact hχ
      have hcond : DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ V ∧
          (χ ≠ 1 ∨ ρ ≠ 1) := ⟨hz, hmem.1, hmem.2, hdisj⟩
      rw [if_pos hcond]
      simp only [LeanLab.LanguascoPerelli1996.mult]
    · intro ρ hρ
      by_cases hcond : DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ V ∧
          (χ ≠ 1 ∨ ρ ≠ 1)
      · exfalso
        apply hρ
        have hβ0 : 0 < ρ.re := lt_of_lt_of_le hσpos hcond.2.1
        have hβ1 : ρ.re < 1 := by
          by_contra hge
          exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hcond.2.2.2
            (le_of_not_gt hge)) hcond.1
        have hγY : |ρ.im| ≤ Y := le_trans hcond.2.2.1 hVY
        exact Finset.mem_filter.mpr ⟨(hF ρ).mpr ⟨hcond.1, hβ0, hβ1, hγY⟩,
          hcond.2.1, hcond.2.2.1⟩
      · simp [hcond]
  rw [hzero, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    simp [LeanLab.LanguascoPerelli1996.mult]
  · intro ρ hρ
    exact ENNReal.natCast_ne_top _


private lemma explicit_short_sum_bound489b {q : ℕ} [NeZero q]
    {N Y Cx : ℝ} (χ : DirichletCharacter ℂ q) (F : Finset ℂ)
    (hExp : ∀ z : ℝ, 4 ≤ z → z ≤ 2 * Y →
      ‖(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
          (if χ = 1 then (z : ℂ) else 0) +
          ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (z : ℂ) ^ ρ / ρ‖ ≤ Cx * (Real.log N) ^ 2)
    {x h : ℝ} (hx4 : 4 ≤ x) (hh0 : 0 ≤ h) (hx2Y : x + h ≤ 2 * Y) :
    ‖untruncatedShortSum χ x h +
      ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ≤
      2 * Cx * (Real.log N) ^ 2 + 2 := by
  classical
  let δ : ℂ := if χ = 1 then 1 else 0
  let B : ℝ → ℂ := fun z => ∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  let S : ℝ → ℂ := fun z => ∑ ρ ∈ F,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (z : ℂ) ^ ρ / ρ
  let E : ℝ → ℂ := fun z => (B z - (if χ = 1 then (z : ℂ) else 0)) + S z
  have hE (z : ℝ) (hz4 : 4 ≤ z) (hz2 : z ≤ 2 * Y) : ‖E z‖ ≤ Cx * (Real.log N) ^ 2 := by
    dsimp [E, B, S]
    exact hExp z hz4 hz2
  have hx4' : (4 : ℝ) ≤ x := hx4
  have hxh4 : 4 ≤ x + h := by linarith
  have hm_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_le : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
  have hn_lt : x + h < (⌊x + h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x + h)
  have hmn : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsum (f : ℕ → ℂ) :
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, f k =
        (∑ k ∈ Finset.Icc 1 ⌊x + h⌋₊, f k) - ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k := by
    have hh := Finset.sum_Ioc_consecutive f (Nat.zero_le ⌊x⌋₊) hmn
    simpa only [← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add] using
      (eq_sub_iff_add_eq.mpr (by
        simpa only [← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add, add_comm] using hh))
  let itC : ℂ := @ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) (1 : ℂ) 0
  have hsumIcc (z : ℝ) :
      (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
        itC)) = B z - δ * (⌊z⌋₊ : ℂ) := by
    rw [Finset.sum_sub_distrib]
    dsimp [B, δ, itC]
    congr 1
    by_cases hχ : χ = 1
    · simp [hχ, Finset.sum_const, Nat.card_Icc]
    · simp [hχ]
  have hu : untruncatedShortSum χ x h =
      B (x + h) - B x - δ * ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ)) := by
    unfold untruncatedShortSum
    calc
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
          itC))
          = (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊, ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
              itC)) -
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
              itC)) := hsum _
      _ = (B (x + h) - δ * (⌊x + h⌋₊ : ℂ)) - (B x - δ * (⌊x⌋₊ : ℂ)) := by
            rw [hsumIcc (x + h), hsumIcc x]
      _ = _ := by ring
  have hSsub : S (x + h) - S x =
      ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ := by
    dsimp [S]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  have hident : untruncatedShortSum χ x h +
      ∑ ρ ∈ F, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ =
      E (x + h) - E x + δ * ((h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ))) := by
    rw [← hSsub, hu]
    dsimp [E, δ]
    by_cases hχ : χ = 1 <;> simp [hχ] <;> push_cast <;> ring
  have hfloor : ‖(h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ))‖ ≤ 2 := by
    have h1 : ‖((x + h : ℝ) : ℂ) - (⌊x + h⌋₊ : ℂ)‖ ≤ 1 := by
      rw [show ((x + h : ℝ) : ℂ) - (⌊x + h⌋₊ : ℂ) =
        (((x + h) - (⌊x + h⌋₊ : ℝ) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have h2 : ‖(x : ℂ) - (⌊x⌋₊ : ℂ)‖ ≤ 1 := by
      rw [show (x : ℂ) - (⌊x⌋₊ : ℂ) = ((x - (⌊x⌋₊ : ℝ) : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have heq : (h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ)) =
        (((x + h : ℝ) : ℂ) - (⌊x + h⌋₊ : ℂ)) - ((x : ℂ) - (⌊x⌋₊ : ℂ)) := by
      push_cast; ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hδnorm : ‖δ‖ ≤ 1 := by
    dsimp [δ]
    split_ifs <;> simp
  rw [hident]
  have htri : ‖E (x + h) - E x + δ * ((h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ)))‖ ≤
      ‖E (x + h) - E x‖ + ‖δ * ((h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ)))‖ :=
    norm_add_le _ _
  have htri2 : ‖E (x + h) - E x‖ ≤ ‖E (x + h)‖ + ‖E x‖ := norm_sub_le _ _
  have hprod : ‖δ * ((h : ℂ) - ((⌊x + h⌋₊ : ℂ) - (⌊x⌋₊ : ℂ)))‖ ≤ 1 * 2 := by
    rw [norm_mul]
    exact mul_le_mul hδnorm hfloor (norm_nonneg _) zero_le_one
  calc
    _ ≤ ‖E (x + h)‖ + ‖E x‖ + 1 * 2 := by
      linarith [htri, htri2, hprod]
    _ ≤ Cx * (Real.log N) ^ 2 + Cx * (Real.log N) ^ 2 + 2 := by
      have h1 := hE (x + h) hxh4 hx2Y
      have h2 := hE x hx4 (by linarith)
      linarith
    _ = 2 * Cx * (Real.log N) ^ 2 + 2 := by ring

private lemma relative_zero_window_mean489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) {T X θ : ℝ}
    (hT : 0 ≤ T) (hX : 0 < X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (B : ℝ) (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im-τ| ≤ 1/2),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ B) :
    (1 / X) * (∫ x : ℝ in X / 2..3 * X, ‖∑ ρ ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
      40 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * X ^ (2 * ρ.re - 2) := by
  classical
  let m := fun ρ : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
  let u := fun ρ : ℂ => ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let a := fun ρ : ℂ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * u ρ
  let w := fun ρ : ℂ => min θ (3 / ‖ρ‖) * X ^ (ρ.re - 1)
  let K := ⌈2 * T⌉₊
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hw (ρ : ℂ) : 0 ≤ w ρ := by dsimp [w]; exact mul_nonneg (le_min hθ (by positivity)) (by positivity)
  have hu (ρ : ℂ) (ha : ρ ∈ Z) : ‖u ρ‖ ≤ min θ (3 / ‖ρ‖) := by
    have hb := (hZ ρ ha).1
    exact LeanLab.PerelliPintz1992.Section6.zero_increment_min_bound hθ hθ' (hZ ρ ha).2.1.le
      (by intro he; rw [he, Complex.zero_re] at hb; linarith)
  have hB := (Finset.sum_nonneg (fun ρ _ => hm ρ)).trans (hunit 0)
  have hrow (ρ : ℂ) (ha : ρ ∈ Z) : (∑ z ∈ Z, m z / max 1 |ρ.im - z.im|) ≤
      4 * B * (1 + Real.log (K + 1 : ℝ)) := by
    simp_rw [abs_sub_comm ρ.im]
    apply LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound Z m (fun z => z.im) ρ.im B K
      (fun z _ => hm z) hB _ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ ha).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hpair := LeanLab.PerelliPintz1992.Section6.weighted_zero_pair_schur Z m w (fun z => z.im) _
    (fun z _ => hm z) hrow
  have hp := LeanLab.PerelliPintz1992.Section6.finite_zero_mean_square_bound Z a hX (by
    intro ρ ha
    obtain ⟨hl, hu', _⟩ := hZ ρ ha
    exact ⟨by linarith, hu'.le⟩)
  have hterm (ρ : ℂ) (ha : ρ ∈ Z) : ‖a ρ‖ * X ^ (ρ.re - 1) ≤ m ρ * w ρ := by
    dsimp only [a, w, m]
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ ha) (hm _)) (by positivity)
  have hpair' : (∑ ρ ∈ Z, ∑ z ∈ Z, ‖a ρ‖ * ‖a z‖ * X ^ (ρ.re + z.re - 2) /
      max 1 |ρ.im - z.im|) ≤ 4 * B * (1 + Real.log (K + 1 : ℝ)) * ∑ ρ ∈ Z, m ρ * w ρ ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun ρ hρ => Finset.sum_le_sum (fun z hz => ?_))) hpair
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul (hterm ρ hρ) (hterm z hz) (by positivity) (mul_nonneg (hm _) (hw _))
    rw [show ρ.re + z.re - 2 = (ρ.re - 1) + (z.re - 1) by ring, Real.rpow_add hX]
    linarith only [h]
  have hid (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ) =
        a ρ * (x : ℂ) ^ (ρ - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith) hx.le,
      Complex.cpow_sub _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one]
    dsimp [a, u]
    ring
  have hint : (∫ x : ℝ in X / 2..3 * X, ‖∑ ρ ∈ Z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) =
      ∫ x : ℝ in X / 2..3 * X, ‖∑ ρ ∈ Z, a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp_rw [hid x (by linarith [hx.1])]
  have hw2 (ρ : ℂ) : m ρ * w ρ ^ 2 =
      m ρ * min θ (3 / ‖ρ‖) ^ 2 * X ^ (2 * ρ.re - 2) := by
    dsimp only [w]
    rw [mul_pow, ← Real.rpow_mul_natCast hX.le,
      show (ρ.re - 1) * (2 : ℕ) = 2 * ρ.re - 2 by push_cast; ring]
    ring
  rw [hint]
  refine hp.trans ((mul_le_mul_of_nonneg_left hpair' (by norm_num : (0 : ℝ) ≤ 10)).trans_eq ?_)
  simp_rw [hw2]
  dsimp only [K, m]
  ring

private lemma relative_window_le_zero_sum489b :
    ∃ H : ℝ, 0 < H ∧ ∀ {q : ℕ} [NeZero q] {X T Nb : ℝ}
      (hX : Real.exp 1 ≤ X) (hNb1 : Real.exp 1 ≤ Nb) (hq1 : 1 ≤ (q : ℝ))
      (hqNb : (q : ℝ) ≤ Nb) (hT0 : 0 ≤ T) (hTNb : T ≤ Nb)
      (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
      (Z : DirichletCharacter ℂ q → Finset ℂ),
      (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∫ x : ℝ in X / 2..3 * X, ‖∑ ρ ∈ Z χ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
        H * (Real.log Nb) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min θ (3 / ‖ρ‖)) ^ 2 * X ^ (2 * ρ.re - 1) := by
  classical
  obtain ⟨A, hA0, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let D := 4 * (A + 1)
  let E : ℝ := 5
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; norm_num
  refine ⟨40 * D * E, by positivity, ?_⟩
  intro q _ X T Nb hX hNb1exp hq1 hqNb hT0 hTNb θ hθ0 hθ1 Z hZ
  have hNb1 : 1 ≤ Nb := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hNb1exp
  have hNb0 : 0 < Nb := by linarith
  let Lb := Real.log Nb
  have hLb1 : 1 ≤ Lb := by
    have h := Real.log_le_log (Real.exp_pos 1) hNb1exp
    simpa [Lb] using h
  have hLb0 : 0 < Lb := zero_lt_one.trans_le hLb1
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hunit (χ : DirichletCharacter ℂ q) (τ : ℝ) :
      (∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1/2),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ D * Lb := by
    let S := (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1/2)
    change ∑ ρ ∈ S, _ ≤ D * Lb
    rcases S.eq_empty_or_nonempty with hs | ⟨z, hz⟩
    · rw [hs, Finset.sum_empty]; positivity
    obtain ⟨hzmem, hzτ⟩ := Finset.mem_filter.mp hz
    have ht : |τ| ≤ T + 1/2 := by
      have htri := abs_add_le (τ - z.im) z.im
      rw [sub_add_cancel, abs_sub_comm τ z.im] at htri
      linarith [(hZ χ z hzmem).2.2.2]
    have hkc := hcount q χ τ S (by
      intro ρ hρ
      obtain ⟨hz', ht'⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hzero, hb, hb', _⟩ := hZ χ ρ hz'
      exact ⟨hzero, hb, hb', by linarith⟩)
    change ∑ ρ ∈ S, (LeanLab.BhowmikGrimmelt2026.mult χ ρ : ℝ) ≤ _ at hkc
    have hNb2' : (2 : ℝ) ≤ Nb := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have harg : (q : ℝ) * (|τ| + 2) ≤ 3 * Nb ^ 2 := by
      calc
        _ ≤ Nb * (Nb + 5 / 2) := by
          apply mul_le_mul hqNb (by linarith) (by positivity) hNb0.le
        _ ≤ 3 * Nb ^ 2 := by nlinarith [hNb2']
    have hpos : 0 < (q : ℝ) * (|τ| + 2) := by positivity
    have hlog := Real.log_le_log hpos harg
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hlog' : Real.log ((q : ℝ) * (|τ| + 2)) ≤ 4 * Lb := by
      have hsq : Real.log (3 * Nb ^ 2) = Real.log 3 + 2 * Lb := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        simp [Lb]
      linarith
    calc
      _ ≤ A * Real.log ((q : ℝ) * (|τ| + 2)) := hkc
      _ ≤ A * (4 * Lb) := mul_le_mul_of_nonneg_left hlog' hA0
      _ ≤ D * Lb := by dsimp [D]; nlinarith
  have hsecond : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ E * Lb := by
    have hNb2' : (2 : ℝ) ≤ Nb := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hh : (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * Nb := by
      have hT' : (⌈2 * T⌉₊ : ℝ) ≤ 2 * Nb + 1 := by
        have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)
        linarith
      linarith
    have hpos : 0 < (⌈2 * T⌉₊ + 1 : ℝ) := by positivity
    have hl := Real.log_le_log hpos hh
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hlogm : Real.log ((⌈2 * T⌉₊ + 1 : ℝ)) ≤ 2 + Lb := by
      calc
        _ ≤ Real.log (3 * Nb) := hl
        _ = Real.log 3 + Lb := by rw [Real.log_mul (by norm_num) hNb0.ne']
        _ ≤ 2 + Lb := by linarith
    dsimp [E]
    nlinarith
  let Iχ := fun χ : DirichletCharacter ℂ q => ∫ x : ℝ in X/2..3*X, ‖∑ ρ ∈ Z χ,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2
  let W := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) =>
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
      (min θ (3 / ‖ρ‖)) ^ 2 * X ^ (2 * ρ.re - 1)
  have hper (χ : DirichletCharacter ℂ q) :
      Iχ χ ≤ (40 * D * E * Lb ^ 2) * ∑ ρ ∈ Z χ, W χ ρ := by
    have hr := relative_zero_window_mean489b χ (Z χ) hT0 hX0 hθ0 hθ1 (D * Lb)
      (fun ρ hρ => (hZ χ ρ hρ).2) (hunit χ)
    have hfac := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 40 * (D * Lb) by positivity)
    change 1 / X * Iχ χ ≤ _ at hr
    have hstep := hr.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
    rw [one_div, ← div_eq_inv_mul] at hstep
    have hh := (div_le_iff₀ hX0).mp hstep
    have hsumW : (∑ ρ ∈ Z χ, W χ ρ) = X * (∑ ρ ∈ Z χ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * X ^ (2 * ρ.re - 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      dsimp [W]
      have hpow : X ^ (2 * ρ.re - 1) = X * X ^ (2 * ρ.re - 2) := by
        rw [show 2 * ρ.re - 1 = (2 * ρ.re - 2) + 1 by ring, Real.rpow_add hX0,
          Real.rpow_one, mul_comm]
      rw [hpow]
      ring
    rw [hsumW]
    have hh' : Iχ χ ≤ X * (40 * (D * Lb) * (E * Lb) *
        (∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * X ^ (2 * ρ.re - 2))) := by
      simpa [mul_comm] using hh
    rw [mul_assoc]
    exact hh'.trans_eq (by ring)
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, (40 * D * E * Lb ^ 2) * ∑ ρ ∈ Z χ, W χ ρ :=
      Finset.sum_le_sum (fun χ _ => hper χ)
    _ = (40 * D * E * Lb ^ 2) * ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, W χ ρ := by
      rw [Finset.mul_sum]
    _ = _ := rfl



private lemma geom_range_le_inv489b (J : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ j ∈ Finset.range J, x ^ j ≤ (1 - x)⁻¹ := by
  have hxne : x ≠ 1 := hx1.ne
  rw [geom_sum_eq hxne]
  have hfrac : (x ^ J - 1) / (x - 1) = (1 - x ^ J) / (1 - x) := by
    field_simp
    ring
  rw [hfrac]
  have hxJ : 0 ≤ x ^ J := pow_nonneg hx0 J
  have hden : 0 < 1 - x := by linarith
  have h1 : (1 - x ^ J) / (1 - x) ≤ 1 / (1 - x) := by
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  simpa [one_div] using h1

private lemma geom_Icc_le489b {a b : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ k ∈ Finset.Icc a b, x ^ k ≤ x ^ a * (1 - x)⁻¹ := by
  have hden : 0 < 1 - x := by linarith
  by_cases hab : a ≤ b
  · have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext k
      simp [Nat.lt_succ_iff]
    rw [hIcc, geom_sum_Ico' hx1.ne (by omega : a ≤ b + 1)]
    have hxn : 0 ≤ x ^ (b + 1) := pow_nonneg hx0 _
    have hnum : x ^ a - x ^ (b + 1) ≤ x ^ a := by linarith
    have h1 := div_le_div_of_nonneg_right hnum hden.le
    have hxa : 0 ≤ x ^ a := pow_nonneg hx0 a
    have h2 : x ^ a / (1 - x) = x ^ a * (1 - x)⁻¹ := by ring
    rw [h2] at h1
    simpa [div_eq_mul_inv] using h1
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hempty, Finset.sum_empty]
    have hxa : 0 ≤ x ^ a := pow_nonneg hx0 a
    positivity

private lemma sum_grid_le489b
    {q : ℕ} [NeZero q] {a L0 Lb C_d Umax δe : ℝ} {kmin K J : ℕ}
    (hL0 : 0 < L0) (hLb : 0 ≤ Lb) (hCd : 0 ≤ C_d) (ha : 0 < a)
    (hqpos : 0 < (q : ℝ)) (hU2 : 2 ≤ Umax) (hδe : 0 < δe)
    (he_le : ∀ k ∈ Finset.Icc kmin K, a * (k : ℝ) / L0 ≤ 2 - δe)
    (hR0 : 0 ≤ Real.exp (-2) * ((q : ℝ) * Umax) ^ (a / L0))
    (hR1 : Real.exp (-2) * ((q : ℝ) * Umax) ^ (a / L0) < 1)
    (V : ℕ → ℝ) (hV2 : ∀ j ∈ Finset.range (J + 1), 2 ≤ V j)
    (hVle : ∀ j ∈ Finset.range (J + 1), V j ≤ Umax * (2 : ℝ) ^ j)
    (hVlog : ∀ j ∈ Finset.range (J + 1),
      Real.log ((q : ℝ) * V j) ≤ Lb)
    (Fam : DirichletCharacter ℂ q → Finset ℂ)
    (hcnt : ∀ Vv σ : ℝ, 2 ≤ Vv → 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (Fam χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ Vv),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C_d * ((q : ℝ) * Vv) ^ (a * (1 - σ)) * Lb ^ (14 : ℕ)) :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
        16 * (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k *
          ∑ ρ ∈ (Fam χ).filter (fun ρ =>
            max (1 / 2 : ℝ) (1 - (k : ℝ) / L0) ≤ ρ.re ∧ |ρ.im| ≤ V j),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
    ≤ 16 * C_d * Lb ^ (14 : ℕ) * (1 - (2 : ℝ) ^ (-δe))⁻¹ *
        (((Real.exp (-2) * ((q : ℝ) * Umax) ^ (a / L0)) ^ kmin) *
          (1 - Real.exp (-2) * ((q : ℝ) * Umax) ^ (a / L0))⁻¹) := by
  classical
  let R := Real.exp (-2) * ((q : ℝ) * Umax) ^ (a / L0)
  let rJ := (2 : ℝ) ^ (-δe)
  have hrJ0 : 0 ≤ rJ := Real.rpow_nonneg (by norm_num) _
  have hrJ1 : rJ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let S : ℕ → ℕ → ℝ := fun k j =>
    ∑ χ : DirichletCharacter ℂ q,
      ∑ ρ ∈ (Fam χ).filter (fun ρ =>
        max (1 / 2 : ℝ) (1 - (k : ℝ) / L0) ≤ ρ.re ∧ |ρ.im| ≤ V j),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
  have hreorder :
      (∑ χ : DirichletCharacter ℂ q,
        ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
          16 * (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k *
            ∑ ρ ∈ (Fam χ).filter (fun ρ =>
              max (1 / 2 : ℝ) (1 - (k : ℝ) / L0) ≤ ρ.re ∧ |ρ.im| ≤ V j),
                (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
      = 16 * ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
          (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j := by
    calc
      _ = ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
            ∑ χ : DirichletCharacter ℂ q,
              16 * (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k *
                ∑ ρ ∈ (Fam χ).filter (fun ρ =>
                  max (1 / 2 : ℝ) (1 - (k : ℝ) / L0) ≤ ρ.re ∧ |ρ.im| ≤ V j),
                    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k hk
          exact Finset.sum_comm
      _ = 16 * ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
            (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [S]
          rw [← Finset.mul_sum]
          ring
  have hpow3_eq (k : ℕ) : ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) =
      (((q : ℝ) * Umax) ^ (a / L0)) ^ k := by
    rw [show a * (k : ℝ) / L0 = (a / L0) * (k : ℝ) by ring]
    rw [Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (q : ℝ) * Umax)]
  have hS_bound (k j : ℕ) (hk : k ∈ Finset.Icc kmin K)
      (hj : j ∈ Finset.range (J + 1)) :
      S k j ≤ C_d * ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) *
        ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j * Lb ^ (14 : ℕ) := by
    let σ := max (1 / 2 : ℝ) (1 - (k : ℝ) / L0)
    have hσ0 : 1 / 2 ≤ σ := le_max_left _ _
    have hσ1 : σ ≤ 1 := by
      apply max_le (by norm_num)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 0 ≤ (k : ℝ) / L0 := div_nonneg hk0 hL0.le
      linarith
    have hc := hcnt (V j) σ (hV2 j hj) hσ0 hσ1
    refine hc.trans ?_
    have hlogVj := hVlog j hj
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hVj2 := hV2 j hj
    have hVj1 : 1 ≤ (q : ℝ) * V j := by nlinarith
    have hqVpos : 0 < (q : ℝ) * V j := by linarith
    have hexp_le : a * (1 - σ) ≤ a * (k : ℝ) / L0 := by
      have hmin : 1 - σ = min (1 / 2 : ℝ) ((k : ℝ) / L0) := by
        dsimp [σ]
        rcases le_total (1 / 2 : ℝ) ((k : ℝ) / L0) with h | h
        · rw [max_eq_left (by linarith : 1 - (k : ℝ) / L0 ≤ 1 / 2), min_eq_left h]; ring
        · rw [max_eq_right (by linarith : 1 / 2 ≤ 1 - (k : ℝ) / L0), min_eq_right h]; ring
      rw [hmin]
      have hle : min (1 / 2 : ℝ) ((k : ℝ) / L0) ≤ (k : ℝ) / L0 := min_le_right _ _
      calc
        a * min (1 / 2 : ℝ) ((k : ℝ) / L0) ≤ a * ((k : ℝ) / L0) :=
          mul_le_mul_of_nonneg_left hle ha.le
        _ = a * (k : ℝ) / L0 := by ring
    have hpow1 : ((q : ℝ) * V j) ^ (a * (1 - σ)) ≤ ((q : ℝ) * V j) ^ (a * (k : ℝ) / L0) :=
      Real.rpow_le_rpow_of_exponent_le hVj1 hexp_le
    have hbase_le : (q : ℝ) * V j ≤ ((q : ℝ) * Umax) * (2 : ℝ) ^ j := by
      have := mul_le_mul_of_nonneg_left (hVle j hj) hqpos.le
      nlinarith
    have hpow2 : ((q : ℝ) * V j) ^ (a * (k : ℝ) / L0) ≤
        ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) *
          ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j := by
      have h0 : ((q : ℝ) * V j) ^ (a * (k : ℝ) / L0) ≤
          (((q : ℝ) * Umax) * (2 : ℝ) ^ j) ^ (a * (k : ℝ) / L0) :=
        Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
      have hpowj : ((2 : ℝ) ^ j) ^ (a * (k : ℝ) / L0) =
          ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j := by
        rw [← Real.rpow_natCast (2 : ℝ) j]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (a * (k : ℝ) / L0) j]
        congr 1
        ring
      refine h0.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), hpowj]
    have hcombine1 : C_d * ((q : ℝ) * V j) ^ (a * (1 - σ)) ≤
        C_d * (((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) *
          ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j) :=
      mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hCd
    have hcombine1' : C_d * ((q : ℝ) * V j) ^ (a * (1 - σ)) ≤
        C_d * ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) *
          ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j := by
      simpa [mul_assoc] using hcombine1
    exact mul_le_mul_of_nonneg_right hcombine1' (pow_nonneg hLb 14)
  have hbound_j (k : ℕ) (hk : k ∈ Finset.Icc kmin K) :
      (∑ j ∈ Finset.range (J + 1),
        (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j)
      ≤ (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
          C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
        (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j ≤
          (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
            C_d * Lb ^ (14 : ℕ) * rJ ^ j := by
      have hS := hS_bound k j hk hj
      have he := he_le k hk
      have hpowj : ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j ≤
          (4 * rJ) ^ j := by
        have hbase : (2 : ℝ) ^ (a * (k : ℝ) / L0) ≤ 4 * rJ := by
          have h1 : (2 : ℝ) ^ (a * (k : ℝ) / L0) ≤ (2 : ℝ) ^ (2 - δe) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
          have h2 : (2 : ℝ) ^ (2 - δe) = 4 * rJ := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
            dsimp [rJ]
            rw [h3]
            rw [div_eq_mul_inv]
            congr 1
            exact (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) δe).symm
          linarith
        exact pow_le_pow_left₀ (by positivity) hbase j
      have hpow3 := hpow3_eq k
      have hdiv : (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j ≤ rJ ^ j := by
        have h1 : (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j =
            (((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j) / 4 ^ j := by
          rw [div_pow]; norm_num; ring
        rw [h1]
        calc
          (((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j) / 4 ^ j
              ≤ (4 * rJ) ^ j / 4 ^ j := by
                apply div_le_div_of_nonneg_right hpowj (by positivity)
          _ = rJ ^ j := by
                rw [mul_pow]
                field_simp
      calc
        (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j
            ≤ (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k *
                (C_d * ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) *
                  ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j * Lb ^ (14 : ℕ)) := by
              apply mul_le_mul_of_nonneg_left hS
              positivity
        _ = (Real.exp (-2)) ^ k * C_d * Lb ^ (14 : ℕ) *
              ((1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (a * (k : ℝ) / L0)) ^ j) *
              ((q : ℝ) * Umax) ^ (a * (k : ℝ) / L0) := by ring
        _ ≤ (Real.exp (-2)) ^ k * C_d * Lb ^ (14 : ℕ) * rJ ^ j *
              (((q : ℝ) * Umax) ^ (a / L0)) ^ k := by
              rw [hpow3]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) le_rfl
                (by positivity) (by positivity)
        _ = (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
              C_d * Lb ^ (14 : ℕ) * rJ ^ j := by ring
    calc
      ∑ j ∈ Finset.range (J + 1),
          (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j
          ≤ ∑ j ∈ Finset.range (J + 1),
              (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
                C_d * Lb ^ (14 : ℕ) * rJ ^ j :=
            Finset.sum_le_sum (fun j hj => hterm j hj)
      _ = (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
            C_d * Lb ^ (14 : ℕ) * (∑ j ∈ Finset.range (J + 1), rJ ^ j) := by
            rw [Finset.mul_sum]
      _ ≤ (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
            C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ := by
            gcongr
            exact geom_range_le_inv489b (J + 1) hrJ0 hrJ1
  have hsum_j :
      (∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
        (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j)
      ≤ C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ *
          ∑ k ∈ Finset.Icc kmin K, R ^ k := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc kmin K,
            (Real.exp (-2)) ^ k * (((q : ℝ) * Umax) ^ (a / L0)) ^ k *
              C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ :=
            Finset.sum_le_sum (fun k hk => hbound_j k hk)
      _ = C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ *
            ∑ k ∈ Finset.Icc kmin K, R ^ k := by
            simp only [R, mul_pow]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
  have hsum_k : (∑ k ∈ Finset.Icc kmin K, R ^ k) ≤ R ^ kmin * (1 - R)⁻¹ :=
    geom_Icc_le489b hR0 hR1
  calc
    _ = 16 * ∑ k ∈ Finset.Icc kmin K, ∑ j ∈ Finset.range (J + 1),
          (1 / 4 : ℝ) ^ j * (Real.exp (-2)) ^ k * S k j := hreorder
    _ ≤ 16 * (C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ *
          ∑ k ∈ Finset.Icc kmin K, R ^ k) := by gcongr
    _ ≤ 16 * (C_d * Lb ^ (14 : ℕ) * (1 - rJ)⁻¹ *
          (R ^ kmin * (1 - R)⁻¹)) := by gcongr
    _ = _ := by dsimp [R, rJ]; ring


private lemma zeroCount_ne_top489b (hdensity : FixedModulusDensity) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ),
      2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 → ∀ χ : DirichletCharacter ℂ q,
        Density279.zeroCount χ σ T ≠ ⊤ := by
  obtain ⟨C, hC, hdens⟩ := hdensity ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ T σ hT hσ hσ1 χ
  have hle := hdens q inferInstance T σ hT hσ hσ1
  have hsum_ne : (∑ ψ : DirichletCharacter ℂ q, Density279.zeroCount ψ σ T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact ne_top_of_le_ne_top hsum_ne
    (Finset.single_le_sum (f := fun ψ => Density279.zeroCount ψ σ T)
      (fun _ _ => bot_le) (Finset.mem_univ χ))

private lemma zeroCount_ge_filter489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℂ) {σ V Y : ℝ}
    (hS : ∀ ρ ∈ S, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y)
    (hVY : V ≤ Y) (hσpos : 0 < σ)
    (hfin : Density279.zeroCount χ σ V ≠ ⊤) :
    (∑ ρ ∈ S.filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
      (Density279.zeroCount χ σ V).toReal := by
  classical
  let T := S.filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V)
  let f : ℂ → ENNReal := fun ρ =>
    if DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ V ∧
        (χ ≠ 1 ∨ ρ ≠ 1) then
      (LeanLab.LanguascoPerelli1996.mult χ ρ : ENNReal)
    else 0
  have hcond (ρ : ℂ) (hρ : ρ ∈ T) :
      DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ V ∧
        (χ ≠ 1 ∨ ρ ≠ 1) := by
    obtain ⟨hSρ, hmem⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, hre0, hre1, himY⟩ := hS ρ hSρ
    have hρne : ρ ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hre1
      norm_num at hre1
    refine ⟨hz, hmem.1, hmem.2, ?_⟩
    by_cases hχ : χ = 1
    · right; exact hρne
    · left; exact hχ
  have hsumf : (∑ ρ ∈ T, f ρ) =
      ∑ ρ ∈ T, (LeanLab.LanguascoPerelli1996.mult χ ρ : ENNReal) := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    dsimp only [f]
    rw [if_pos (hcond ρ hρ)]
  have hENN : (∑ ρ ∈ T, (LeanLab.LanguascoPerelli1996.mult χ ρ : ENNReal)) ≤
      Density279.zeroCount χ σ V := by
    calc
      (∑ ρ ∈ T, (LeanLab.LanguascoPerelli1996.mult χ ρ : ENNReal))
          = ∑ ρ ∈ T, f ρ := hsumf.symm
      _ ≤ ∑' ρ : ℂ, f ρ := ENNReal.sum_le_tsum T
      _ = Density279.zeroCount χ σ V := by
          unfold Density279.zeroCount
          apply tsum_congr
          intro ρ
          by_cases h : DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ V ∧
              (χ ≠ 1 ∨ ρ ≠ 1)
          · simp [f, h]
          · simp [f, h]
  have hreal : (∑ ρ ∈ T,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ENNReal)).toReal =
      ∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    rw [ENNReal.toReal_sum (fun ρ _ => ENNReal.natCast_ne_top _)]
    apply Finset.sum_congr rfl
    intro ρ _
    simp
  calc
    (∑ ρ ∈ S.filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        = (∑ ρ ∈ T,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ENNReal)).toReal := by
          rw [hreal]
    _ ≤ (Density279.zeroCount χ σ V).toReal := ENNReal.toReal_mono hfin hENN

private lemma family_density489b (hdensity : FixedModulusDensity) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (q : ℕ) [NeZero q] (Z : DirichletCharacter ℂ q → Finset ℂ)
      (Y V σ : ℝ), 2 ≤ V → V ≤ Y → 1 / 2 ≤ σ → σ ≤ 1 →
      (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ |ρ.im| ≤ Y) →
      (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        C_d * ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * V) ^ (14 : ℕ) := by
  obtain ⟨C_d, hCd, hbound⟩ := density_sum_real489b hdensity hε
  obtain ⟨_, _, hfin⟩ := zeroCount_ne_top489b hdensity hε
  refine ⟨C_d, hCd, ?_⟩
  intro q _ Z Y V σ hV hVY hσ hσ1 hZ
  have hσpos : 0 < σ := by linarith
  calc
    (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        ≤ ∑ χ : DirichletCharacter ℂ q,
            (Density279.zeroCount χ σ V).toReal := by
          apply Finset.sum_le_sum
          intro χ _
          exact zeroCount_ge_filter489b χ (Z χ) (fun ρ hρ => hZ χ ρ hρ) hVY hσpos
            (hfin q V σ hV hσ hσ1 χ)
    _ ≤ C_d * ((q : ℝ) * V) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * V) ^ (14 : ℕ) :=
        hbound (q := q) V σ hV hσ hσ1

private lemma short_eq_untruncated489b {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y x h : ℝ} (hx0 : 0 ≤ x) (hh : 0 ≤ h) (hxh : x + h ≤ Y) :
    shortCharacterSum χ Y x h = untruncatedShortSum χ x h := by
  unfold shortCharacterSum untruncatedShortSum
  have hsets : (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h) =
      Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnY⟩, hxn, hnxh⟩
      constructor
      · exact (Nat.floor_lt hx0).mpr hxn
      · exact Nat.le_floor hnxh
    · rintro ⟨hfloor, hnfloor⟩
      have hxn : x < (n : ℝ) := by
        have hsucc : ⌊x⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hfloor
        have hsuccR : ((⌊x⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hsucc
        have := Nat.lt_floor_add_one x
        linarith
      have hnxh : (n : ℝ) ≤ x + h := by
        have : (n : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hnfloor
        exact this.trans (Nat.floor_le (by linarith))
      have hn1 : 1 ≤ n := by
        have hxnonneg : 0 ≤ x := hx0
        have hfloor0 : 0 ≤ ⌊x⌋₊ := Nat.zero_le _
        omega
      have hnY : n ≤ ⌊Y⌋₊ := by
        apply Nat.le_floor
        have hfloor_mono : ⌊x + h⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hxh
        have hnfloorY : (n : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
          exact_mod_cast (hnfloor.trans hfloor_mono)
        have hY0 : 0 ≤ Y := by linarith
        exact hnfloorY.trans (Nat.floor_le hY0)
      exact ⟨⟨hn1, hnY⟩, hxn, hnxh⟩
  rw [hsets]


private lemma intervalIntegrable_zero_incr489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ =>
      ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ))‖ ^ 2) volume a b := by
  classical
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  apply continuousOn_finset_sum
  intro ρ hρ
  have hρpos : 0 < ρ.re := (hZ ρ hρ).1
  have hρne : ρ ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hρpos
    linarith
  apply ContinuousOn.mul continuousOn_const
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hx1pos : 0 < (1 + δ) * x := mul_pos (by linarith) hxpos
  have hcont1 : ContinuousAt (fun x : ℝ => ((((1 + δ) * x : ℝ) : ℂ) ^ ρ)) x := by
    have hbase : ContinuousAt (fun x : ℝ => (((1 + δ) * x : ℝ) : ℂ)) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (((1 + δ) * y : ℝ) : ℂ)) (x := x)
      (continuousAt_cpow_const (a := (((1 + δ) * x : ℝ) : ℂ)) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hx1pos)) hbase
    simpa [Function.comp_def] using hcomp
  have hcont2 : ContinuousAt (fun x : ℝ => ((x : ℂ) ^ ρ)) x := by
    have hbase : ContinuousAt (fun x : ℝ => ((x : ℝ) : ℂ)) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => ((y : ℝ) : ℂ)) (x := x)
      (continuousAt_cpow_const (a := ((x : ℂ))) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hxpos)) hbase
    simpa [Function.comp_def] using hcomp
  have hnum : ContinuousAt (fun x : ℝ => ((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ)) x :=
    hcont1.sub hcont2
  have hden : ContinuousAt (fun x : ℝ => ((x : ℂ) * ρ)) x := by
    exact Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  have hdenne : ((x : ℂ) * ρ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)) hρne
  exact (hnum.div hden hdenne).continuousWithinAt

private lemma block_zero_increment489b :
    ∃ H0 : ℝ, 0 < H0 ∧ ∀ {q : ℕ} [NeZero q] {Nbig Y d h M U : ℝ}
      (hNbig : Real.exp 1 ≤ Nbig) (hYleN : Y ≤ Nbig) (hqN : (q : ℝ) ≤ Nbig)
      (hd1 : 1 ≤ d) (hdpos : 0 < d) (hh : h = d / 2)
      (hM100 : 100 * d ≤ M) (hMY : M < Y) (hMU : M ≤ U) (hU2M : U ≤ 2 * M)
      (Z : DirichletCharacter ℂ q → Finset ℂ)
      (hZ : ∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y)
      (hmirror : ∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹),
    (∫ x in Set.Icc M U, ∑ χ : DirichletCharacter ℂ q,
      ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) ≤
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
        (H0 * (Real.log Nbig) ^ 2 * d ^ 2) := by
  classical
  obtain ⟨Hrel, hHrelpos, hrel⟩ := relative_window_le_zero_sum489b
  refine ⟨10000 * Hrel, by positivity, ?_⟩
  intro q _ Nbig Y d h M U hNbig hYleN hqN hd1 hdpos hh hM100 hMY hMU hU2M Z hZ hmirror
  have hMpos : 0 < M := by nlinarith
  have hhpos : 0 < h := by rw [hh]; positivity
  have hMhalf : 0 < M / 2 := by linarith
  have hM100ge : (100 : ℝ) ≤ M := by nlinarith
  have hhM : h ≤ M / 200 := by rw [hh]; nlinarith
  have hUh3M : U + h ≤ 3 * M := by nlinarith
  let C0 : ℝ := U + 10 * h + 1
  have hC0ge1 : 1 ≤ C0 := by dsimp [C0]; linarith [hMU, hMpos, hhpos]
  have hC0geMhalf : M / 2 ≤ C0 := by dsimp [C0]; linarith [hMU, hMpos, hhpos]
  let s : ℝ → ℝ := fun t => max (M / 2) (min t C0)
  have hs_cont : Continuous s := by dsimp [s]; fun_prop
  have hs_pos : ∀ t, 0 < s t := fun t => lt_of_lt_of_le hMhalf (le_max_left _ _)
  have hs_le : ∀ t, s t ≤ C0 := fun t => max_le hC0geMhalf (min_le_right _ _)
  have hs_eq : ∀ {t : ℝ}, M / 2 ≤ t → t ≤ C0 → s t = t := by
    intro t ht1 ht2
    dsimp [s]
    rw [min_eq_left ht2, max_eq_right ht1]
  let F : DirichletCharacter ℂ q → ℝ → ℂ := fun χ t =>
    ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      ((s t : ℂ) ^ ρ / ρ)
  have hFcont (χ : DirichletCharacter ℂ q) : Continuous (F χ) := by
    dsimp only [F]
    apply continuous_finsetSum
    intro ρ hρ
    apply Continuous.mul continuous_const
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro x
    have hbase : ContinuousAt (fun y : ℝ => ((s y : ℝ) : ℂ)) x := by
      apply ContinuousAt.comp (g := Complex.ofReal) (f := fun y : ℝ => s y)
      · exact Complex.continuous_ofReal.continuousAt
      · exact hs_cont.continuousAt
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => ((s y : ℝ) : ℂ)) (x := x)
      (continuousAt_cpow_const (a := ((s x : ℝ) : ℂ)) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr (hs_pos x))) hbase
    simpa [Function.comp_def] using hcomp
  let K : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (C0 / ‖ρ‖)
  have hFK : ∀ χ t, ‖F χ t‖ ≤ K χ := by
    intro χ t
    dsimp only [F, K]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro ρ hρ
    obtain ⟨-, hre0, hre1, -⟩ := hZ χ ρ hρ
    have hρne : ρ ≠ 0 := by
      intro he; rw [he, Complex.zero_re] at hre0; linarith
    have hρnormpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
    rw [norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (hs_pos t)]
    have hst1 : 1 ≤ s t := by
      have : (1 : ℝ) ≤ M / 2 := by nlinarith
      exact this.trans (le_max_left _ _)
    have hpowle : (s t) ^ ρ.re ≤ C0 := by
      calc
        (s t) ^ ρ.re ≤ (s t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hst1 hre1.le
        _ = s t := Real.rpow_one (s t)
        _ ≤ C0 := hs_le t
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpowle hρnormpos.le) (Nat.cast_nonneg _)
  have hfw := LeanLab.Perelli1996.Decomp289a.fixed_window_energy_le_average_gcv
    (ι := DirichletCharacter ℂ q) (a := M) (b := U) (h := h)
    hMpos hMU hhpos F (fun χ => (hFcont χ).measurable) K hFK
  have hFdiff (χ : DirichletCharacter ℂ q) {t : ℝ} (ht1 : M ≤ t) (ht2 : t ≤ U) :
      F χ (t + h) - F χ t =
        ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          ((((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ) := by
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hs1 : s t = t := hs_eq (by linarith) (by dsimp [C0]; linarith [ht2, hMU, hhpos])
    have hs2 : s (t + h) = t + h := hs_eq (by linarith) (by dsimp [C0]; linarith [ht2, hMU, hhpos])
    rw [hs1, hs2]
    ring
  have hIcc : (∫ x in Set.Icc M U, ∑ χ : DirichletCharacter ℂ q,
      ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) =
      ∫ t in M..U, ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + h) - F χ t‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMU]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hMU] at ht
    apply Finset.sum_congr rfl
    intro χ _
    rw [hFdiff χ ht.1 ht.2]
  rw [hIcc]
  let l : ℝ := h / (2 * (U + h))
  let rd : ℝ := 3 * h / M
  have hlpos : 0 < l := by
    dsimp [l]
    exact div_pos hhpos (by nlinarith [hhpos, hMU, hMpos])
  have hrdpos : 0 < rd := by
    dsimp [rd]
    exact div_pos (by positivity) hMpos
  have hrd1 : rd ≤ 1 := by
    dsimp [rd]
    rw [div_le_one hMpos]
    nlinarith [hhM]
  have hlr : l ≤ rd := by
    dsimp [l, rd]
    rw [div_le_div_iff₀ (by nlinarith [hhpos, hMU, hMpos]) hMpos]
    nlinarith [hhpos, hMU, hMpos]
  have hFinc_eq (χ : DirichletCharacter ℂ q) {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδrd : δ ≤ rd)
      (ht1 : M ≤ t) (ht2 : t ≤ U + h) :
      F χ (t + δ * t) - F χ t =
        (t : ℂ) * ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (((((1 + δ) * t : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ((t : ℂ) * ρ)) := by
    have ht_le : t + δ * t ≤ C0 := by
      have h1 : δ * t ≤ rd * (U + h) :=
        mul_le_mul hδrd ht2 (by linarith) (le_of_lt hrdpos)
      have h2 : rd * (U + h) ≤ 9 * h := by
        dsimp [rd]
        rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
        nlinarith [hUh3M]
      dsimp [C0]; linarith
    have hs1 : s t = t := hs_eq (by linarith) (by dsimp [C0]; linarith [ht2, hMU, hhpos])
    have hs2 : s (t + δ * t) = t + δ * t := hs_eq (by nlinarith [ht1, hδ0, hMpos]) (by dsimp [C0]; linarith)
    dsimp only [F]
    rw [hs1, hs2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨-, hre0, hre1, -⟩ := hZ χ ρ hρ
    have hρne : ρ ≠ 0 := by intro he; rw [he, Complex.zero_re] at hre0; linarith
    have htne : (t : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (lt_of_lt_of_le hMpos ht1))
    have harg : ((t + δ * t : ℝ) : ℂ) = (((1 + δ) * t : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    field_simp [htne, hρne]
  let UM : ℝ := 2 * M / d
  have hUMpos : 0 < UM := by dsimp [UM]; positivity
  let SWM : ℝ := ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        (min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)
  have hmin_rd (x : ℝ) (hx : 0 < x) :
      min rd (3 / x) = 3 * (d / (2 * M)) * min 1 (UM / x) := by
    let A : ℝ := d / (2 * M)
    have hA : 0 < A := by dsimp [A]; positivity
    have hUM : UM = A⁻¹ := by
      dsimp [A, UM]; field_simp [hdpos.ne', hMpos.ne']
    have hrd_eq : rd = 3 * A := by
      dsimp [A, rd]; rw [hh]; field_simp [hMpos.ne']
    have h1 : min rd (3 / x) = 3 * min A (1 / x) := by
      rw [hrd_eq]
      have := mul_min_of_nonneg (a := (3 : ℝ)) A (1 / x) (by norm_num)
      rw [show 3 * (1 / x) = 3 / x by ring] at this
      exact this.symm
    have hAmul : A * (UM / x) = 1 / x := by
      rw [hUM]; field_simp [hA.ne', hx.ne']
    have h2 : A * min 1 (UM / x) = min A (1 / x) := by
      have := mul_min_of_nonneg (a := A) 1 (UM / x) hA.le
      rw [mul_one, hAmul] at this
      exact this
    rw [h1, ← h2]
    ring
  have hinner_bound (δ : ℝ) (hδ0 : 0 ≤ δ) (hδrd : δ ≤ rd) :
      (∫ t in M..(U + h), ∑ χ : DirichletCharacter ℂ q,
        ‖F χ (t + δ * t) - F χ t‖ ^ 2) ≤
      81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * SWM := by
    let G : DirichletCharacter ℂ q → ℝ → ℂ := fun χ x =>
      ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (((((1 + δ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ))
    have hGint_big : IntervalIntegrable (fun x : ℝ => ∑ χ : DirichletCharacter ℂ q, ‖G χ x‖ ^ 2)
        volume (M / 2) (3 * M) := by
      have h := IntervalIntegrable.sum Finset.univ
        (f := fun χ : DirichletCharacter ℂ q => fun x : ℝ => ‖G χ x‖ ^ 2)
        (fun χ _ => intervalIntegrable_zero_incr489b (a := M / 2) (b := 3 * M) χ (Z χ) hδ0
          (fun ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.1⟩)
          (by positivity) (by linarith))
      convert h using 1
      ext x
      simp [Finset.sum_apply]
    have hGint_ab : IntervalIntegrable (fun x : ℝ => ∑ χ : DirichletCharacter ℂ q, ‖G χ x‖ ^ 2)
        volume M (U + h) := by
      have h := IntervalIntegrable.sum Finset.univ
        (f := fun χ : DirichletCharacter ℂ q => fun x : ℝ => ‖G χ x‖ ^ 2)
        (fun χ _ => intervalIntegrable_zero_incr489b (a := M) (b := U + h) χ (Z χ) hδ0
          (fun ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.1⟩)
          hMpos (by linarith))
      convert h using 1
      ext x
      simp [Finset.sum_apply]
    have hFint : IntervalIntegrable (fun t : ℝ =>
        ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + δ * t) - F χ t‖ ^ 2) volume M (U + h) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : M ≤ U + h)
      apply continuousOn_finset_sum
      intro χ _
      apply ContinuousOn.pow
      apply ContinuousOn.norm
      have hc1 : Continuous (fun t : ℝ => F χ (t + δ * t)) :=
        (hFcont χ).comp (by fun_prop)
      exact (hc1.sub (hFcont χ)).continuousOn
    have hpt : ∀ t ∈ Set.Icc M (U + h),
        ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + δ * t) - F χ t‖ ^ 2 ≤
          (3 * M) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2 := by
      intro t ht
      have ht1 : M ≤ t := ht.1
      have ht2 : t ≤ U + h := ht.2
      have ht0 : 0 ≤ t := le_trans hMpos.le ht1
      have hle_t : t ≤ 3 * M := by linarith
      calc
        ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + δ * t) - F χ t‖ ^ 2
            ≤ ∑ χ : DirichletCharacter ℂ q, ‖(t : ℂ) * G χ t‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro χ _
              rw [hFinc_eq χ hδ0 hδrd ht1 ht2]
        _ = ∑ χ : DirichletCharacter ℂ q, t ^ 2 * ‖G χ t‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro χ _
              rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
        _ = t ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2 := by
              rw [Finset.mul_sum]
        _ ≤ (3 * M) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
              nlinarith [ht0, hle_t]
    have hstep1 : (∫ t in M..(U + h), ∑ χ : DirichletCharacter ℂ q,
        ‖F χ (t + δ * t) - F χ t‖ ^ 2) ≤
        (3 * M) ^ 2 * ∫ t in M..(U + h),
          ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : M ≤ U + h) hFint
        (hGint_ab.const_mul ((3 * M) ^ 2)) hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hstep2 : (∫ t in M..(U + h), ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2) ≤
        ∫ t in M / 2..3 * M, ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) hUh3M
        (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        hGint_big
    have hswap : (∫ x in M / 2..3 * M, ∑ χ : DirichletCharacter ℂ q, ‖G χ x‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ q, ∫ x in M / 2..3 * M, ‖G χ x‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum (fun χ _ =>
        intervalIntegrable_zero_incr489b χ (Z χ) hδ0
          (fun ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.1⟩) (by linarith) (by linarith))]
    have hrelapp := hrel (X := M) (T := Y) (Nb := Nbig)
      (by linarith [Real.exp_one_lt_three, hM100ge]) hNbig
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hqN (by linarith) hYleN
      δ hδ0 (le_trans hδrd hrd1) Z hZ
    have hsum_weight : (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)))
        = (9 * (d / (2 * M)) ^ 2) * SWM := by
      dsimp only [SWM]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      ring
    calc
      (∫ t in M..(U + h), ∑ χ : DirichletCharacter ℂ q,
          ‖F χ (t + δ * t) - F χ t‖ ^ 2)
          ≤ (3 * M) ^ 2 * (∫ t in M / 2..3 * M,
              ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖ ^ 2) :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ = (3 * M) ^ 2 * (∑ χ : DirichletCharacter ℂ q,
              ∫ x in M / 2..3 * M, ‖G χ x‖ ^ 2) := by rw [hswap]
      _ ≤ (3 * M) ^ 2 * (Hrel * (Real.log Nbig) ^ 2 *
            (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (min δ (3 / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1))) :=
            mul_le_mul_of_nonneg_left (by simpa [G, mul_div_assoc] using hrelapp) (by positivity)
      _ ≤ (3 * M) ^ 2 * (Hrel * (Real.log Nbig) ^ 2 *
            (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro χ hχ
            apply Finset.sum_le_sum
            intro ρ hρ
            have hRpos : 0 < ‖ρ‖ := by
              have hre0 := (hZ χ ρ hρ).2.1
              apply norm_pos_iff.mpr
              intro he; rw [he, Complex.zero_re] at hre0; linarith
            have hminle : min δ (3 / ‖ρ‖) ≤ min rd (3 / ‖ρ‖) := by
              rcases le_total δ (3 / ‖ρ‖) with h | h
              · rw [min_eq_left h]; exact le_min hδrd h
              · have hrd3 : 3 / ‖ρ‖ ≤ rd := le_trans h hδrd
                rw [min_eq_right h, min_eq_right hrd3]
            have hmin_sq : (min δ (3 / ‖ρ‖)) ^ 2 ≤
                9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2 := by
              have hp := pow_le_pow_left₀ (le_min hδ0 (by positivity)) hminle 2
              have hrd_eq : (min rd (3 / ‖ρ‖)) ^ 2 =
                  9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2 := by
                rw [hmin_rd (‖ρ‖) hRpos]; ring
              linarith
            calc
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                    (min δ (3 / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)
                  = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                      ((min δ (3 / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)) := by ring
              _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                      ((9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2) *
                        M ^ (2 * ρ.re - 1)) := by
                    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
                    exact mul_le_mul_of_nonneg_right hmin_sq (Real.rpow_nonneg hMpos.le _)
              _ = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                      (9 * (d / (2 * M)) ^ 2 * (min 1 (UM / ‖ρ‖)) ^ 2 *
                        M ^ (2 * ρ.re - 1)) := by ring
      _ = 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * SWM := by
            rw [hsum_weight]
            field_simp [hMpos.ne']
            ring
  have hBδ0 : 0 ≤ 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * SWM := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · apply mul_nonneg
          · positivity
          · exact hHrelpos.le
        · exact sq_nonneg _
      · positivity
    · dsimp only [SWM]
      apply Finset.sum_nonneg
      intro χ _
      apply Finset.sum_nonneg
      intro ρ _
      apply mul_nonneg
      · apply mul_nonneg
        · exact Nat.cast_nonneg _
        · exact sq_nonneg _
      · exact Real.rpow_nonneg hMpos.le _
  let Bδ : ℝ := 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * SWM
  have hδint : (∫ δ in l..rd, ∫ t in M..(U + h), ∑ χ : DirichletCharacter ℂ q,
        ‖F χ (t + δ * t) - F χ t‖ ^ 2) ≤ Bδ * (rd - l) := by
    apply (Real.le_norm_self _).trans
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := rd)
      (C := Bδ) (f := fun δ => ∫ t in M..(U + h),
        ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + δ * t) - F χ t‖ ^ 2) (by
        intro δ hδ
        rw [Set.uIoc_of_le hlr] at hδ
        have hδ0 : 0 ≤ δ := le_trans hlpos.le hδ.1.le
        have hδrd : δ ≤ rd := hδ.2
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith)
          (fun t _ => Finset.sum_nonneg (fun χ _ => sq_nonneg _)))]
        exact hinner_bound δ hδ0 hδrd)
    simpa [abs_of_nonneg (sub_nonneg.mpr hlr), mul_comm] using hnorm
  have hfw' : h * (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + h) - F χ t‖ ^ 2) ≤
      4 * (U + h) * (∫ δ in l..rd, ∫ t in M..(U + h),
        ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + δ * t) - F χ t‖ ^ 2) := by
    simpa [l, rd] using hfw
  have hcoef : (4 * (U + h) / h) * rd ≤ 36 := by
    dsimp [rd]
    have h1 : 4 * (U + h) / h * (3 * h / M) = 12 * (U + h) / M := by
      field_simp [hhpos.ne', hMpos.ne']; ring
    rw [h1, div_le_iff₀ hMpos]
    nlinarith [hUh3M]
  have hInt_le : (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q,
      ‖F χ (t + h) - F χ t‖ ^ 2) ≤ Bδ * 36 := by
    have hmain2 : h * (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q,
        ‖F χ (t + h) - F χ t‖ ^ 2) ≤ 4 * (U + h) * (Bδ * (rd - l)) :=
      hfw'.trans (mul_le_mul_of_nonneg_left hδint (by nlinarith [hMU, hMpos, hhpos] : 0 ≤ 4 * (U + h)))
    have hdl : rd - l ≤ rd := by linarith
    have hBδ0' := hBδ0
    have h1 : (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q,
        ‖F χ (t + h) - F χ t‖ ^ 2) ≤ (4 * (U + h) / h) * (Bδ * rd) := by
      have hle1 : (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q,
          ‖F χ (t + h) - F χ t‖ ^ 2) ≤ (4 * (U + h) * (Bδ * (rd - l))) / h := by
        rw [le_div_iff₀ hhpos]
        linarith
      have hle2 : (4 * (U + h) * (Bδ * (rd - l))) / h ≤ (4 * (U + h) / h) * (Bδ * rd) := by
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdl hBδ0') (by nlinarith [hMU, hMpos, hhpos] : 0 ≤ 4 * (U + h))
        calc
          (4 * (U + h) * (Bδ * (rd - l))) / h
              ≤ (4 * (U + h) * (Bδ * rd)) / h := div_le_div_of_nonneg_right h2 hhpos.le
          _ = (4 * (U + h) / h) * (Bδ * rd) := by field_simp [hhpos.ne']
      exact hle1.trans hle2
    calc
      (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + h) - F χ t‖ ^ 2)
          ≤ (4 * (U + h) / h) * (Bδ * rd) := h1
      _ = ((4 * (U + h) / h) * rd) * Bδ := by ring
      _ ≤ 36 * Bδ := mul_le_mul_of_nonneg_right hcoef hBδ0
      _ = Bδ * 36 := by ring
  have hUMleUY : UM ≤ 2 * Y / d := by
    dsimp [UM]; gcongr
  let UY : ℝ := 2 * Y / d
  let SWMr : ℝ := ∑ χ : DirichletCharacter ℂ q,
      ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)
  let SWYr : ℝ := ∑ χ : DirichletCharacter ℂ q,
      ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min 1 (UY / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)
  have hsym := LeanLab.Perelli1996.Decomp289a.weighted_zero_sum_le_right_half_gcv
    (q := q) (N := M) (U := UM) (by linarith)
    (by dsimp [UM]; rw [le_div_iff₀ hdpos]; nlinarith)
    Z (fun χ ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.1⟩) hmirror
  have hsym' : SWM ≤ 5 * SWMr := by
    simpa [SWM, SWMr, UM] using hsym
  have hMr_le : SWMr ≤ SWYr := by
    dsimp only [SWMr, SWYr]
    apply Finset.sum_le_sum
    intro χ _
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨hρmem, hρre⟩ := Finset.mem_filter.mp hρ
    have hRpos : 0 < ‖ρ‖ := by
      have hre0 := (hZ χ ρ hρmem).2.1
      apply norm_pos_iff.mpr
      intro he; rw [he, Complex.zero_re] at hre0; linarith
    have hminle : min 1 (UM / ‖ρ‖) ≤ min 1 (UY / ‖ρ‖) := by
      apply min_le_min_left
      gcongr
    have hmin_sq := pow_le_pow_left₀ (le_min zero_le_one (by positivity)) hminle 2
    have hpowle : M ^ (2 * ρ.re - 1) ≤ Y ^ (2 * ρ.re - 1) := by
      apply Real.rpow_le_rpow hMpos.le hMY.le
      linarith [hρre]
    have hmul := mul_le_mul hmin_sq hpowle (Real.rpow_nonneg hMpos.le _) (sq_nonneg _)
    calc
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)
          = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              ((min 1 (UM / ‖ρ‖)) ^ 2 * M ^ (2 * ρ.re - 1)) := by ring
      _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              ((min 1 (UY / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) :=
            mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min 1 (UY / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1) := by ring
  have hSWM_le : SWM ≤ 5 * SWYr := by
    calc
      SWM ≤ 5 * SWMr := hsym'
      _ ≤ 5 * SWYr := by gcongr
  have hSWYr0 : 0 ≤ SWYr := by
    dsimp only [SWYr]
    apply Finset.sum_nonneg
    intro χ _
    apply Finset.sum_nonneg
    intro ρ _
    apply mul_nonneg
    · apply mul_nonneg
      · exact Nat.cast_nonneg _
      · exact sq_nonneg _
    · exact Real.rpow_nonneg (by nlinarith [hMY, hMpos]) _
  have hfinal : (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + h) - F χ t‖ ^ 2) ≤
      SWYr * ((10000 * Hrel) * (Real.log Nbig) ^ 2 * d ^ 2) := by
    have h1 : (∫ t in M..U, ∑ χ : DirichletCharacter ℂ q, ‖F χ (t + h) - F χ t‖ ^ 2) ≤
        Bδ * 36 := hInt_le
    have h2 : Bδ * 36 = 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * (36 * SWM) := by
      dsimp [Bδ]; ring
    have hpos : 0 ≤ 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) := by positivity
    have h4 : Bδ * 36 ≤ 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) *
        (36 * (5 * SWYr)) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSWM_le (by norm_num)) hpos
    have h5 : 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * (36 * (5 * SWYr)) ≤
        SWYr * ((10000 * Hrel) * (Real.log Nbig) ^ 2 * d ^ 2) := by
      have hcoef2 : (81 : ℝ) * 36 * 5 / 4 ≤ 10000 := by norm_num
      have hx0 : 0 ≤ Hrel * (Real.log Nbig) ^ 2 * d ^ 2 * SWYr :=
        mul_nonneg (mul_nonneg (mul_nonneg hHrelpos.le (sq_nonneg _)) (sq_nonneg _)) hSWYr0
      have hh := mul_le_mul_of_nonneg_right hcoef2 hx0
      have heq1 : 81 * Hrel * (Real.log Nbig) ^ 2 * (d ^ 2 / 4) * (36 * (5 * SWYr)) =
          ((81 * 36 * 5 / 4) * (Hrel * (Real.log Nbig) ^ 2 * d ^ 2 * SWYr)) := by ring
      have heq2 : SWYr * ((10000 * Hrel) * (Real.log Nbig) ^ 2 * d ^ 2) =
          (10000 : ℝ) * (Hrel * (Real.log Nbig) ^ 2 * d ^ 2 * SWYr) := by ring
      rw [heq1, heq2]
      exact hh
    linarith [h1, h4, h5]
  exact hfinal

private lemma intervalIntegrable_zero_incr_fixed_sum489b {q : ℕ} [NeZero q]
    (Z : DirichletCharacter ℂ q → Finset ℂ) {h : ℝ} (hh : 0 ≤ h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => ∑ χ : DirichletCharacter ℂ q,
      ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) volume a b := by
  classical
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply continuousOn_finset_sum
  intro χ _
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  apply continuousOn_finset_sum
  intro ρ hρ
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div_const
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hx1pos : 0 < x + h := by linarith
  have hc1 : ContinuousAt (fun x : ℝ => ((((x + h : ℝ) : ℂ) ^ ρ))) x := by
    have hbase : ContinuousAt (fun y : ℝ => (((y + h : ℝ) : ℂ))) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (((y + h : ℝ) : ℂ))) (x := x)
      (continuousAt_cpow_const (a := (((x + h : ℝ) : ℂ))) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hx1pos)) hbase
    simpa [Function.comp_def] using hcomp
  have hc2 : ContinuousAt (fun x : ℝ => (((x : ℝ) : ℂ) ^ ρ)) x := by
    have hbase : ContinuousAt (fun y : ℝ => ((y : ℝ) : ℂ)) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (((y : ℝ) : ℂ))) (x := x)
      (continuousAt_cpow_const (a := (((x : ℝ) : ℂ))) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hxpos)) hbase
    simpa [Function.comp_def] using hcomp
  exact (hc1.sub hc2).continuousWithinAt

private lemma zero_increment_global489b :
    ∃ H1 : ℝ, 0 < H1 ∧ ∀ {q : ℕ} [NeZero q] {Nbig Y d h : ℝ}
      (hNbig : Real.exp 1 ≤ Nbig) (hYleN : Y ≤ Nbig) (hqN : (q : ℝ) ≤ Nbig)
      (hd1 : 1 ≤ d) (hdpos : 0 < d) (hh : h = d / 2)
      (h100d : 100 * d < Y)
      (Z : DirichletCharacter ℂ q → Finset ℂ)
      (hZ : ∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y)
      (hmirror : ∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹),
    (∫ x in Set.Icc (100 * d) Y, ∑ χ : DirichletCharacter ℂ q,
      ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) ≤
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
        (H1 * (Real.log Nbig) ^ 3 * d ^ 2) := by
  obtain ⟨H0, hH0pos, hblock⟩ := block_zero_increment489b
  refine ⟨3 * H0, by positivity, ?_⟩
  intro q _ Nbig Y d h hNbig hYleN hqN hd1 hdpos hh h100d Z hZ hmirror
  have hL1 : 1 ≤ Real.log Nbig := by
    have := Real.log_le_log (Real.exp_pos 1) hNbig
    simpa using this
  have hApos : 0 < 100 * d := by positivity
  have hratio : 1 ≤ Y / (100 * d) := by
    rw [le_div_iff₀ hApos]
    linarith
  obtain ⟨K, hKle, hKlt⟩ := exists_nat_pow_near (y := (2 : ℝ)) hratio (by norm_num)
  have hKbound : (K : ℝ) + 1 ≤ 3 * Real.log Nbig := by
    have hpow : (2 : ℝ) ^ K ≤ Nbig := by
      have h1 : (2 : ℝ) ^ K * (100 * d) ≤ Y := by
        have := (le_div_iff₀ hApos).mp hKle
        linarith [mul_comm ((2 : ℝ) ^ K) (100 * d)]
      have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ K * (100 * d) := by
        have : 1 ≤ 100 * d := by nlinarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ K) hpow
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hKnonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : (K : ℝ) * (1 / 2) ≤ Real.log Nbig := by
      calc
        (K : ℝ) * (1 / 2) ≤ (K : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hKnonneg
        _ = Real.log ((2 : ℝ) ^ K) := by rw [Real.log_pow]
        _ ≤ Real.log Nbig := hlog
    nlinarith
  let f : ℝ → ℝ := fun x => ∑ χ : DirichletCharacter ℂ q,
      ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2
  have hfnn : ∀ x, 0 ≤ f x := fun x =>
    Finset.sum_nonneg (fun χ _ => sq_nonneg _)
  have hfint (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    intervalIntegrable_zero_incr_fixed_sum489b Z (by rw [hh]; positivity) ha hab
  have hblock_bound (k : ℕ) (hk : k < K ∨ (k = K ∧ 100 * d * (2 : ℝ) ^ K < Y)) :
      (∫ x in Set.Icc (100 * d * (2 : ℝ) ^ k) (100 * d * (2 : ℝ) ^ (k + 1)), f x) ≤
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
          (H0 * (Real.log Nbig) ^ 2 * d ^ 2) := by
    have hk_le : k ≤ K := by
      rcases hk with h | ⟨heq, -⟩
      · exact Nat.le_of_lt h
      · rw [heq]
    have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk_le
    have hMlt : 100 * d * (2 : ℝ) ^ k < Y := by
      rcases hk with h | ⟨rfl, hlt⟩
      · have hkltK : k + 1 ≤ K := Nat.succ_le_of_lt h
        have hpow_succ : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hkltK
        have h2 : 100 * d * (2 : ℝ) ^ (k + 1) ≤ Y := by
          have h1 : (2 : ℝ) ^ K * (100 * d) ≤ Y := by
            have := (le_div_iff₀ hApos).mp hKle
            linarith [mul_comm ((2 : ℝ) ^ K) (100 * d)]
          have h2' : (2 : ℝ) ^ (k + 1) * (100 * d) ≤ (2 : ℝ) ^ K * (100 * d) :=
            mul_le_mul_of_nonneg_right hpow_succ hApos.le
          nlinarith
        have hpos : 0 < 100 * d * (2 : ℝ) ^ k := by positivity
        have hM2 : 100 * d * (2 : ℝ) ^ (k + 1) = 2 * (100 * d * (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        nlinarith
      · exact hlt
    have hM100 : 100 * d ≤ 100 * d * (2 : ℝ) ^ k := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hApos]
    have hMpos : 0 < 100 * d * (2 : ℝ) ^ k := by positivity
    have hbl := hblock (q := q) (Nbig := Nbig) (Y := Y) (d := d) (h := h)
      (M := 100 * d * (2 : ℝ) ^ k) (U := 100 * d * (2 : ℝ) ^ (k + 1))
      hNbig hYleN hqN hd1 hdpos hh hM100 hMlt (by
        have : 100 * d * (2 : ℝ) ^ (k + 1) = 2 * (100 * d * (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        linarith) (by
        have : 100 * d * (2 : ℝ) ^ (k + 1) = 2 * (100 * d * (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        linarith) Z hZ hmirror
    simpa only [f] using hbl
  let Csum : ℝ :=
    (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
      (H0 * (Real.log Nbig) ^ 2 * d ^ 2)
  have hCsum0 : 0 ≤ Csum := by
    dsimp only [Csum]
    apply mul_nonneg
    · apply Finset.sum_nonneg
      intro χ _
      apply Finset.sum_nonneg
      intro ρ _
      apply mul_nonneg
      · apply mul_nonneg
        · exact Nat.cast_nonneg _
        · exact sq_nonneg _
      · exact Real.rpow_nonneg (by linarith) _
    · positivity
  -- partition
  by_cases hEq : 100 * d * (2 : ℝ) ^ K = Y
  · -- K blocks 0..K-1 cover [100d,Y]
    have hKpos : 0 < K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      subst hK0
      norm_num at hEq
      linarith
    let nb : ℕ := K
    have hnb1 : 1 ≤ nb := hKpos
    have hsum_eq : (∫ x in (100 * d * (2 : ℝ) ^ 0)..(100 * d * (2 : ℝ) ^ nb), f x) =
        ∑ k ∈ Finset.range nb,
          ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
      have hpts : (fun k : ℕ => 100 * d * (2 : ℝ) ^ k) 0 = 100 * d := by norm_num
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := f) (a := fun k : ℕ => 100 * d * (2 : ℝ) ^ k) (n := nb)
        (fun k _ => hfint _ _ (by positivity) (by
          have : 100 * d * (2 : ℝ) ^ k ≤ 100 * d * (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) k, hApos]
          exact this))
      simpa using h.symm
    have hInt_le : (∫ x in Set.Icc (100 * d) Y, f x) ≤
        ∑ k ∈ Finset.range nb,
          ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
      have hset1 : (∫ x in Set.Icc (100 * d) Y, f x) =
          ∫ x in (100 * d)..Y, f x := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [hset1]
      have hYeq : Y = 100 * d * (2 : ℝ) ^ nb := by dsimp [nb]; rw [hEq]
      rw [hYeq]
      have hsum_eq' : (∫ x in (100 * d)..(100 * d * (2 : ℝ) ^ nb), f x) =
          ∑ k ∈ Finset.range nb,
            ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
        simpa using hsum_eq
      exact le_of_eq hsum_eq'
    calc
      (∫ x in Set.Icc (100 * d) Y, f x)
          ≤ ∑ k ∈ Finset.range nb,
              ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := hInt_le
      _ ≤ ∑ k ∈ Finset.range nb, Csum := by
            apply Finset.sum_le_sum
            intro k hk
            have hklt : k < K := Finset.mem_range.mp hk
            have hle : (∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x) =
                ∫ x in Set.Icc (100 * d * (2 : ℝ) ^ k) (100 * d * (2 : ℝ) ^ (k + 1)), f x := by
              have hle0 : 100 * d * (2 : ℝ) ^ k ≤ 100 * d * (2 : ℝ) ^ (k + 1) := by
                rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) k, hApos]
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle0]
            rw [hle]
            exact hblock_bound k (Or.inl hklt)
      _ = (nb : ℝ) * Csum := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log Nbig) * Csum := by
            apply mul_le_mul_of_nonneg_right _ hCsum0
            dsimp [nb]; linarith [hKbound]
      _ = (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
          ((3 * H0) * (Real.log Nbig) ^ 3 * d ^ 2) := by
            dsimp only [Csum]; ring
  · -- K+1 blocks 0..K
    have hMltK : 100 * d * (2 : ℝ) ^ K < Y := by
      have h2Kle : (2 : ℝ) ^ K * (100 * d) ≤ Y := by
        have := (le_div_iff₀ hApos).mp hKle
        linarith [mul_comm ((2 : ℝ) ^ K) (100 * d)]
      have : 100 * d * (2 : ℝ) ^ K ≤ Y := by
        linarith [h2Kle, mul_comm ((2 : ℝ) ^ K) (100 * d)]
      exact lt_of_le_of_ne this hEq
    let nb : ℕ := K + 1
    have hsum_eq : (∫ x in (100 * d * (2 : ℝ) ^ 0)..(100 * d * (2 : ℝ) ^ nb), f x) =
        ∑ k ∈ Finset.range nb,
          ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := f) (a := fun k : ℕ => 100 * d * (2 : ℝ) ^ k) (n := nb)
        (fun k _ => hfint _ _ (by positivity) (by
          have : 100 * d * (2 : ℝ) ^ k ≤ 100 * d * (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) k, hApos]
          exact this))
      simpa using h.symm
    have hYleTop : Y ≤ 100 * d * (2 : ℝ) ^ nb := by
      dsimp [nb]
      rw [pow_succ]
      have h2 : Y < (2 : ℝ) ^ K * 2 * (100 * d) := by
        have h1 := (div_lt_iff₀ hApos).mp hKlt
        rw [pow_succ] at h1
        linarith [mul_comm (((2 : ℝ) ^ K * 2)) (100 * d)]
      nlinarith
    have hInt_le : (∫ x in Set.Icc (100 * d) Y, f x) ≤
        ∑ k ∈ Finset.range nb,
          ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
      have hset1 : (∫ x in Set.Icc (100 * d) Y, f x) =
          ∫ x in (100 * d)..Y, f x := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [hset1]
      have hsum_eq' : (∫ x in (100 * d)..(100 * d * (2 : ℝ) ^ nb), f x) =
          ∑ k ∈ Finset.range nb,
            ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := by
        simpa using hsum_eq
      have h := intervalIntegral.integral_mono_interval (a := 100 * d) (b := Y)
        (c := 100 * d) (d := 100 * d * (2 : ℝ) ^ nb)
        (by linarith) h100d.le hYleTop
        (Filter.Eventually.of_forall hfnn)
        (hfint (100 * d) (100 * d * (2 : ℝ) ^ nb) (by positivity) (by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ nb := one_le_pow₀ (by norm_num)
          nlinarith [hApos, hpow1]))
      calc (∫ x in (100 * d)..Y, f x) ≤ ∫ x in (100 * d)..(100 * d * (2 : ℝ) ^ nb), f x := h
        _ = _ := hsum_eq'
    calc
      (∫ x in Set.Icc (100 * d) Y, f x)
          ≤ ∑ k ∈ Finset.range nb,
              ∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x := hInt_le
      _ ≤ ∑ k ∈ Finset.range nb, Csum := by
            apply Finset.sum_le_sum
            intro k hk
            have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hle : (∫ x in (100 * d * (2 : ℝ) ^ k)..(100 * d * (2 : ℝ) ^ (k + 1)), f x) =
                ∫ x in Set.Icc (100 * d * (2 : ℝ) ^ k) (100 * d * (2 : ℝ) ^ (k + 1)), f x := by
              have hle0 : 100 * d * (2 : ℝ) ^ k ≤ 100 * d * (2 : ℝ) ^ (k + 1) := by
                rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) k, hApos]
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle0]
            rw [hle]
            rcases lt_or_eq_of_le hkK with hklt | heq
            · exact hblock_bound k (Or.inl hklt)
            · exact hblock_bound k (Or.inr ⟨heq, by simpa [heq] using hMltK⟩)
      _ = (nb : ℝ) * Csum := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log Nbig) * Csum := by
            apply mul_le_mul_of_nonneg_right _ hCsum0
            dsimp [nb]; push_cast; linarith [hKbound]
      _ = (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
              (min 1 ((2 * Y / d) / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) *
          ((3 * H0) * (Real.log Nbig) ^ 3 * d ^ 2) := by
            dsimp only [Csum]; ring


private lemma q_div_totient_le489b {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (hqN : (q : ℝ) ≤ N)
    (hL : 1 ≤ Real.log N) :
    (q : ℝ) / Nat.totient q ≤ 2 * Real.exp 24 * (Real.log N) ^ 2 := by
  have hL0 : 0 < Real.log N := zero_lt_one.trans_le hL
  have hφpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hφR : 0 < (Nat.totient q : ℝ) := by exact_mod_cast hφpos
  have hexp24 : 0 < Real.exp 24 := Real.exp_pos 24
  have hexp24ge1 : (1 : ℝ) ≤ Real.exp 24 := Real.one_le_exp (by norm_num)
  rw [div_le_iff₀ hφR]
  rcases lt_or_ge q 3 with h | h
  · have hcases : q = 1 ∨ q = 2 := by omega
    have hq2 : (q : ℝ) ≤ 2 := by rcases hcases with rfl | rfl <;> norm_num
    have htot1 : (Nat.totient q : ℝ) = 1 := by
      rcases hcases with rfl | rfl
      · simp
      · simp [Nat.totient_two]
    rw [htot1, mul_one]
    have hL2 : (1 : ℝ) ≤ (Real.log N) ^ 2 := by nlinarith
    have hmul : (1 : ℝ) ≤ Real.exp 24 * (Real.log N) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hexp24ge1 hL2
    nlinarith [hq2, hmul]
  · have h1 := totient_lower_bound489b h
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlogq : Real.log q ≤ Real.log N := Real.log_le_log hqR hqN
    have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
    have hsq : (Real.log q) ^ 2 ≤ (Real.log N) ^ 2 :=
      pow_le_pow_left₀ hlogq0 hlogq 2
    have hmul : (q : ℝ) ≤ (Real.exp 24 * (Real.log N) ^ 2) * Nat.totient q := by
      calc (q : ℝ) ≤ Real.exp 24 * (Real.log q) ^ 2 * Nat.totient q := h1
        _ ≤ Real.exp 24 * (Real.log N) ^ 2 * Nat.totient q := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hsq hexp24.le
    have hL2 : 0 ≤ Real.exp 24 * (Real.log N) ^ 2 := by positivity
    calc (q : ℝ) ≤ (Real.exp 24 * (Real.log N) ^ 2) * Nat.totient q := hmul
      _ ≤ (2 * Real.exp 24 * (Real.log N) ^ 2) * Nat.totient q := by
          apply mul_le_mul_of_nonneg_right _ hφR.le
          nlinarith

private lemma card_good_le_totient489b {q : ℕ} [NeZero q] {N Y B : ℝ} :
    ((goodCharacters q N Y B).card : ℝ) ≤ (Nat.totient q : ℝ) := by
  classical
  have h1 : (goodCharacters q N Y B).card ≤ Fintype.card (DirichletCharacter ℂ q) :=
    Finset.card_le_univ _
  have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  exact_mod_cast (h1.trans_eq h2)

private lemma log_pow15_mul_rpow_neg_le489b {L c A : ℝ} (hL : 1 ≤ L)
    (hc : 2 * A + 23 ≤ c) :
    L ^ (15 : ℕ) * L ^ (-c) ≤ L ^ (-(2 * A + 8)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h1 : L ^ (15 : ℕ) = L ^ (15 : ℝ) := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1, ← Real.rpow_add hL0]
  apply Real.rpow_le_rpow_of_exponent_le hL
  linarith

private lemma intervalIntegrable_zeroInc489b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) {h : ℝ} (hh : 0 ≤ h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ =>
      ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) volume a b := by
  classical
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  apply continuousOn_finset_sum
  intro ρ hρ
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div_const
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  have hx1pos : 0 < x + h := by linarith
  have hc1 : ContinuousAt (fun x : ℝ => ((((x + h : ℝ) : ℂ) ^ ρ))) x := by
    have hbase : ContinuousAt (fun y : ℝ => (((y + h : ℝ) : ℂ))) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (((y + h : ℝ) : ℂ))) (x := x)
      (continuousAt_cpow_const (a := (((x + h : ℝ) : ℂ))) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hx1pos)) hbase
    simpa [Function.comp_def] using hcomp
  have hc2 : ContinuousAt (fun x : ℝ => (((x : ℝ) : ℂ) ^ ρ)) x := by
    have hbase : ContinuousAt (fun y : ℝ => (((y : ℝ) : ℂ))) x := by fun_prop
    have hcomp := ContinuousAt.comp (f := fun y : ℝ => (((y : ℝ) : ℂ))) (x := x)
      (continuousAt_cpow_const (a := (((x : ℝ) : ℂ))) (b := ρ)
        (Complex.ofReal_mem_slitPlane.mpr hxpos)) hbase
    simpa [Function.comp_def] using hcomp
  exact (hc1.sub hc2).continuousWithinAt


private lemma shortSum_norm_bound489b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N Y x h : ℝ} (hN1 : 1 ≤ N) (hY0 : 0 ≤ Y) (hYleN : Y ≤ N) (hh0 : 0 ≤ h) :
    ‖shortCharacterSum χ Y x h‖ ≤ (h + 1) * (Real.log N + 1) := by
  classical
  have hNpos : 0 < N := by linarith
  have hLnonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  let T : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)
  let itC : ℂ := @ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) (1 : ℂ) 0
  have hterm (n : ℕ) (hn : n ∈ T) :
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - itC‖ ≤ Real.log N + 1 := by
    dsimp only [T] at hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1.1
    have hnY : (n : ℝ) ≤ Y := by
      have h1 : (n : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hn.1.2
      exact h1.trans (Nat.floor_le hY0)
    have hnN : (n : ℝ) ≤ N := hnY.trans hYleN
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log N := by
      have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h2 := Real.log_le_log hnpos hnN
      linarith
    have hΛnonneg : 0 ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hχle : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one (n : ZMod q)
    have hite : ‖itC‖ ≤ 1 := by
      dsimp only [itC]
      split_ifs <;> simp
    calc
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - itC‖
          ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ + ‖itC‖ := norm_sub_le _ _
      _ ≤ (ArithmeticFunction.vonMangoldt n) * 1 + 1 := by
            apply add_le_add
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛnonneg]
              exact mul_le_mul_of_nonneg_left hχle hΛnonneg
            · exact hite
      _ ≤ Real.log N + 1 := by nlinarith [hΛle]
  have hcard : (T.card : ℝ) ≤ h + 1 := by
    by_cases hx : 0 ≤ x
    · have hsub : T ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
        intro n hn
        dsimp only [T] at hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_Ioc]
        exact ⟨(Nat.floor_lt hx).mpr hn.2.1, Nat.le_floor hn.2.2⟩
      have hcardle := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at hcardle
      have hmn : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
      have hf : ((⌊x + h⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ h + 1 := by
        rw [Nat.cast_sub hmn]
        have h1 := Nat.floor_le (by linarith : 0 ≤ x + h)
        have h2 := Nat.lt_floor_add_one x
        linarith
      have hcardR : (T.card : ℝ) ≤ ((⌊x + h⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcardle
      exact hcardR.trans hf
    · have hxneg : x < 0 := lt_of_not_ge hx
      have hsub : T ⊆ Finset.Icc 1 ⌊h⌋₊ := by
        intro n hn
        dsimp only [T] at hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        refine Finset.mem_Icc.mpr ⟨hn.1.1, Nat.le_floor ?_⟩
        linarith [hn.2.2]
      have hcardle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcardle
      have hf : ((⌊h⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ h + 1 := by
        simp
        have := Nat.floor_le hh0
        linarith
      have hcardR : (T.card : ℝ) ≤ ((⌊h⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast hcardle
      exact hcardR.trans hf
  calc
    ‖shortCharacterSum χ Y x h‖
        ≤ ∑ n ∈ T, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - itC‖ := by
          have hshort : shortCharacterSum χ Y x h =
              ∑ n ∈ T, ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - itC) := by
            unfold shortCharacterSum
            rfl
          rw [hshort]
          exact norm_sum_le T (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) - itC)
    _ ≤ ∑ n ∈ T, (Real.log N + 1) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (Real.log N + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (Real.log N + 1) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)

private lemma intervalIntegrable_shortSum_sq489b {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y h a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ‖shortCharacterSum χ Y x h‖ ^ 2) volume a b := by
  classical
  set g : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) -
    @ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) (1 : ℂ) 0) with hg
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖g n‖ with hS
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := S ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun x : ℝ => ‖shortCharacterSum χ Y x h‖ ^ 2) =
        fun x : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then g n else 0)‖ ^ 2 := by
      funext x
      unfold shortCharacterSum
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then g n else 0)) := by
      refine Finset.measurable_sum _ (fun n _ => ?_)
      have hset : MeasurableSet {x : ℝ | x < (n : ℝ) ∧ (n : ℝ) ≤ x + h} := by
        have h1 : MeasurableSet {x : ℝ | x < (n : ℝ)} :=
          measurableSet_lt measurable_id measurable_const
        have h2 : MeasurableSet {x : ℝ | (n : ℝ) ≤ x + h} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (hinner.norm).pow_const 2
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    have hnn : 0 ≤ ‖shortCharacterSum χ Y x h‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hsum : ‖shortCharacterSum χ Y x h‖ ≤ S := by
      have hshort : shortCharacterSum χ Y x h =
          ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), g n := by
        unfold shortCharacterSum
        rfl
      rw [hshort]
      calc ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), g n‖
          ≤ ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), ‖g n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖g n‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hsum 2


private lemma main_threshold489b {η A : ℝ} (hη : 0 < η) (hη10 : η < 1 / 10) (hA : 0 < A) :
    ∀ᶠ N : ℝ in Filter.atTop,
      Real.exp 100 ≤ N ∧ 3 ≤ Real.log N ∧
      2 ≤ localization N η ∧ localization N η + 2 ≤ N ∧ localization N η ≤ N ∧
      2 ≤ fareyOrder (windowLength N η) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        (q : ℝ) * localization N η ≤ N) ∧
      1000 ≤ Real.log N ∧
      Real.exp 1 ≤ localization N η ∧
      1000 * (fareyOrder (windowLength N η)) ^ 2 < localization N η ∧
      fareyOrder (windowLength N η) ≤ localization N η ∧
      Real.log N ^ (2 * A + 5) ≤ N ^ (1 / 10 : ℝ) ∧
      Real.log N ^ (2 * A + 7) ≤ (fareyOrder (windowLength N η)) ^ 2 ∧
      2 * localization N η / fareyOrder (windowLength N η) ≤
        N ^ ((7 / 12 + η) * (5 / 6 - η / 4)) ∧
      (10 : ℝ) ^ 6 * (fareyOrder (windowLength N η)) ^ 3 *
        Real.log N ^ (2 * A + 5) ≤ localization N η := by
  let cY : ℝ := 7 / 12 + η
  let len : ℝ := lengthExponent η
  let K0 : ℝ := max 1000 (Real.log 4 / (cY * η / 4))
  have hcY : 0 < cY := by dsimp [cY]; linarith
  have hlenpos : 0 < len := by
    dsimp [len]; unfold lengthExponent; nlinarith
  have hcYlen : 1 / 5 ≤ cY - len := by
    dsimp [cY, len]; unfold lengthExponent; nlinarith [hη, hη10]
  have hlog1 : ∀ᶠ N : ℝ in Filter.atTop, Real.log N ^ (2 * A + 5) ≤ N ^ (1 / 10 : ℝ) :=
    eventually_log_rpow_le_rpow489b (2 * A + 5) (1 / 10) (by norm_num)
  have hlog2 : ∀ᶠ N : ℝ in Filter.atTop,
      Real.log N ^ (2 * A + 7) ≤ N ^ (len / 2) :=
    eventually_log_rpow_le_rpow489b (2 * A + 7) (len / 2) (by positivity)
  filter_upwards [basic_eventually489b hη hη10,
    Filter.eventually_ge_atTop (Real.exp K0), hlog1, hlog2] with N hbasic hNK hlog1N hlog2N
  rcases hbasic with ⟨hExp100, hL3, hY2, hYadd2, hYleN, hQ2, hqY⟩
  have hNpos : 0 < N := (Real.exp_pos 100).trans_le hExp100
  have hN1 : 1 ≤ N := by linarith [Real.exp_one_lt_three, Real.exp_pos 100,
    (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 100) : (1:ℝ) ≤ Real.exp 100)]
  have hK0L : K0 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos K0) hNK
    rwa [Real.log_exp] at h
  have hL1000 : 1000 ≤ Real.log N :=
    le_trans (le_max_left _ _) hK0L
  have hLposT : 0 < Real.log N := by linarith
  have hYeq : localization N η = N ^ cY := rfl
  have hQeq : fareyOrder (windowLength N η) = N ^ (len / 2) / 2 := by
    unfold fareyOrder windowLength
    change Real.sqrt (N ^ len) / 2 = N ^ (len / 2) / 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 2 <;> try ring
  have hQ2eq : (fareyOrder (windowLength N η)) ^ 2 = N ^ len / 4 := by
    rw [hQeq, div_pow]
    have hsq : (N ^ (len / 2)) ^ (2 : ℕ) = N ^ len := by
      rw [← Real.rpow_mul_natCast hNpos.le (len / 2) (2 : ℕ)]
      congr 1; push_cast <;> try ring
    rw [hsq]; norm_num
  have hYexp : Real.exp 1 ≤ localization N η := by
    rw [hYeq]
    calc Real.exp 1 ≤ Real.exp (100 * cY) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp 100) ^ cY := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
      _ ≤ N ^ cY := Real.rpow_le_rpow (Real.exp_pos 100).le hExp100 hcY.le
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_big : (250 : ℝ) < N ^ (cY - len) := by
    have hexp : Real.exp 200 ≤ N ^ (cY - len) := by
      rw [Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      nlinarith [hcYlen, hL1000]
    have h200 : (250 : ℝ) < Real.exp 200 := by
      have h2 : (2 : ℝ) ^ (200 : ℕ) ≤ (Real.exp 1) ^ (200 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hexp2 200
      have h3 : (250 : ℝ) < (2 : ℝ) ^ (200 : ℕ) := by norm_num
      have h4 : (Real.exp 1) ^ (200 : ℕ) = Real.exp 200 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    exact h200.trans_le hexp
  have h1000Q2 : 1000 * (fareyOrder (windowLength N η)) ^ 2 < localization N η := by
    rw [hQ2eq, hYeq]
    have hsplit : N ^ cY = N ^ len * N ^ (cY - len) := by
      rw [← Real.rpow_add hNpos] <;> try ring_nf
    rw [hsplit]
    have hlenpos' : 0 < N ^ len := Real.rpow_pos_of_pos hNpos _
    have hmul := mul_lt_mul_of_pos_left hexp_big hlenpos'
    calc 1000 * (N ^ len / 4) = N ^ len * 250 := by ring
      _ < N ^ len * N ^ (cY - len) := hmul
  have hQleY : fareyOrder (windowLength N η) ≤ localization N η := by
    have hQ0 : 0 < fareyOrder (windowLength N η) := by linarith
    have hle : fareyOrder (windowLength N η) ≤ (fareyOrder (windowLength N η)) ^ 2 := by
      nlinarith
    nlinarith [h1000Q2]
  have hqY2 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
      (q : ℝ) * localization N η ≤ N ^ 2 := by
    intro q hq hqQ
    have h := hqY q hq hqQ
    have hN2 : N ≤ N ^ 2 := by nlinarith
    linarith
  have hQ2ge : (fareyOrder (windowLength N η)) ^ 2 ≤ N ^ len := by
    rw [hQ2eq]
    have hpos := Real.rpow_pos_of_pos hNpos len
    nlinarith
  have hlog2Q : Real.log N ^ (2 * A + 7) ≤ (fareyOrder (windowLength N η)) ^ 2 := by
    refine hlog2N.trans ?_
    have h4 : (4 : ℝ) ≤ N ^ (len / 2) := by
      have hexp : Real.exp (len / 2 * 1000) ≤ N ^ (len / 2) := by
        rw [Real.rpow_def_of_pos hNpos]
        apply Real.exp_le_exp.mpr
        nlinarith [hlenpos, hL1000]
      have hlen_ge : (7 / 36 : ℝ) ≤ len := by
        dsimp [len]; unfold lengthExponent; nlinarith [hη, hη10]
      have hexp4 : Real.log 4 ≤ len / 2 * 1000 := by
        have hl4 : Real.log 4 ≤ 4 := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
          linarith
        nlinarith [hlen_ge]
      have hfour : (4 : ℝ) ≤ Real.exp (len / 2 * 1000) := by
        rw [← Real.exp_log (by norm_num : (0:ℝ) < 4)]
        exact Real.exp_le_exp.mpr hexp4
      exact hfour.trans hexp
    have hsq : (N ^ (len / 2)) ^ (2 : ℕ) = N ^ len := by
      rw [← Real.rpow_mul_natCast hNpos.le (len / 2) (2 : ℕ)]
      congr 1; push_cast <;> try ring
    have : N ^ (len / 2) ≤ N ^ len / 4 := by
      have hpos := Real.rpow_pos_of_pos hNpos (len / 2)
      rw [← hsq]
      nlinarith
    rw [hQ2eq]
    exact this
  have h2YQ : 2 * localization N η / fareyOrder (windowLength N η) ≤
      N ^ ((7 / 12 + η) * (5 / 6 - η / 4)) := by
    have hμ : 0 < cY * η / 4 := by positivity
    have h4le : (4 : ℝ) ≤ N ^ (cY * η / 4) := by
      have hlog4 : Real.log 4 ≤ (cY * η / 4) * Real.log N := by
        have hK0ge : Real.log 4 / (cY * η / 4) ≤ K0 := le_max_right _ _
        have := mul_le_mul_of_nonneg_left hK0L hμ.le
        have hdiv : (cY * η / 4) * (Real.log 4 / (cY * η / 4)) = Real.log 4 := by
          field_simp [hμ.ne']
        nlinarith [this]
      rw [Real.rpow_def_of_pos hNpos]
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((cY * η / 4) * Real.log N) := Real.exp_le_exp.mpr hlog4
        _ = Real.exp (Real.log N * (cY * η / 4)) := by congr 1; ring
    have hQpos : 0 < fareyOrder (windowLength N η) := by linarith
    have heq : 2 * localization N η / fareyOrder (windowLength N η) =
        4 * N ^ (cY - len / 2) := by
      rw [hYeq, hQeq]
      have hpos : 0 < N ^ (len / 2) := Real.rpow_pos_of_pos hNpos _
      have hQ : 2 * N ^ cY / (N ^ (len / 2) / 2) = 4 * (N ^ cY / N ^ (len / 2)) := by
        field_simp [hNpos.ne', hpos.ne'] <;> try ring
      rw [hQ, ← Real.rpow_sub hNpos]
    rw [heq]
    have hsplit : 4 * N ^ (cY - len / 2) ≤
        N ^ (cY - len / 2) * N ^ (cY * η / 4) := by
      have := mul_le_mul_of_nonneg_left h4le (Real.rpow_nonneg hNpos.le (cY - len / 2))
      nlinarith
    refine hsplit.trans ?_
    rw [← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    dsimp [cY, len]; unfold lengthExponent
    nlinarith [hη]
  have hQ3 : (10 : ℝ) ^ 6 * (fareyOrder (windowLength N η)) ^ 3 *
      Real.log N ^ (2 * A + 5) ≤ localization N η := by
    have hcY3 : (1 / 5 : ℝ) ≤ cY - 3 * len / 2 := by
      dsimp only [cY, len]
      unfold lengthExponent
      nlinarith [hη, hη10]
    have hN19 : Real.exp 100 ≤ N ^ (1 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      nlinarith [hL1000]
    have hbig : (10 : ℝ) ^ 6 ≤ N ^ (1 / 10 : ℝ) := by
      have h100 : (10 : ℝ) ^ 6 ≤ Real.exp 100 := by
        have h2 : (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hexp2 100
        have h3 : (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
        have h4 : (Real.exp 1) ^ (100 : ℕ) = Real.exp 100 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      exact h100.trans hN19
    have hQeq3 : (fareyOrder (windowLength N η)) ^ 3 = N ^ (3 * len / 2) / 8 := by
      rw [hQeq, div_pow]
      have hcube : (N ^ (len / 2)) ^ (3 : ℕ) = N ^ (3 * len / 2) := by
        rw [← Real.rpow_mul_natCast hNpos.le (len / 2) (3 : ℕ)]
        congr 1; push_cast <;> try ring
      rw [hcube]; norm_num
    have hL3 : Real.log N ^ (2 * A + 5) ≤ N ^ (1 / 10 : ℝ) := hlog1N
    rw [hQeq3]
    have hstep : (10 : ℝ) ^ 6 * (N ^ (3 * len / 2) / 8) * Real.log N ^ (2 * A + 5)
        ≤ N ^ (1 / 10 : ℝ) * N ^ (3 * len / 2) * N ^ (1 / 10 : ℝ) := by
      have h1 : Real.log N ^ (2 * A + 5) ≤ N ^ (1 / 10 : ℝ) := hL3
      have h2 : (10 : ℝ) ^ 6 ≤ N ^ (1 / 10 : ℝ) := hbig
      have hN3 : 0 ≤ N ^ (3 * len / 2) := Real.rpow_nonneg hNpos.le _
      have hL3nn : 0 ≤ Real.log N ^ (2 * A + 5 : ℝ) := Real.rpow_nonneg hLposT.le _
      have h8 : (N ^ (3 * len / 2) / 8) ≤ N ^ (3 * len / 2) := by
        have := Real.rpow_pos_of_pos hNpos (3 * len / 2)
        nlinarith
      calc
        (10 : ℝ) ^ 6 * (N ^ (3 * len / 2) / 8) * Real.log N ^ (2 * A + 5)
            ≤ (10 : ℝ) ^ 6 * N ^ (3 * len / 2) * Real.log N ^ (2 * A + 5) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLposT.le _)
              exact mul_le_mul_of_nonneg_left h8 (by norm_num)
        _ ≤ N ^ (1 / 10 : ℝ) * N ^ (3 * len / 2) * Real.log N ^ (2 * A + 5) := by
              apply mul_le_mul_of_nonneg_right _ hL3nn
              exact mul_le_mul_of_nonneg_right h2 hN3
        _ ≤ N ^ (1 / 10 : ℝ) * N ^ (3 * len / 2) * N ^ (1 / 10 : ℝ) := by
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine hstep.trans ?_
    have hsplit : N ^ (1 / 10 : ℝ) * N ^ (3 * len / 2) * N ^ (1 / 10 : ℝ)
        = N ^ (3 * len / 2) * N ^ (1 / 5 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
      congr 1 <;> try ring
    rw [hsplit]
    have hle : N ^ (3 * len / 2) * N ^ (1 / 5 : ℝ) ≤ N ^ (3 * len / 2) * N ^ (cY - 3 * len / 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNpos.le _)
      exact Real.rpow_le_rpow_of_exponent_le hN1 hcY3
    refine hle.trans ?_
    rw [← Real.rpow_add hNpos]
    rw [show 3 * len / 2 + (cY - 3 * len / 2) = cY by ring]
    simp [localization, cY]
  exact ⟨hExp100, hL3, hY2, hYadd2, hYleN, hQ2, hqY, hL1000, hYexp, h1000Q2, hQleY,
    hlog1N, hlog2Q, h2YQ, hQ3⟩


private lemma height_weighted_count489b {ι : Type*} (S : Finset ι) (m w t : ι → ℝ)
    (U C e eMax : ℝ) (hU : 0 < U) (hC : 0 ≤ C) (he : e ≤ eMax) (heMax : eMax < 2)
    (hm : ∀ i ∈ S, 0 ≤ m i)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1 ∧ |t i| * w i ≤ U)
    (hcount : ∀ j : ℕ, (∑ i ∈ S.filter (fun i => |t i| ≤ U * 2 ^ j), m i) ≤
      C * ((2 : ℝ) ^ j) ^ e) :
    (∑ i ∈ S, m i * w i ^ 2) ≤ 4 * C * (1 - (2 : ℝ) ^ (eMax - 2))⁻¹ := by
  classical
  let x := fun i => max 1 (|t i| / U)
  have hx (i : ι) := exists_nat_pow_near (le_max_left 1 (|t i| / U)) (by norm_num : (1 : ℝ) < 2)
  choose k hk using hx
  let r := (2 : ℝ) ^ (eMax - 2)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbin (j : ℕ) : (∑ i ∈ S.filter (fun i => k i = j), m i * w i ^ 2) ≤ (4 * C) * r ^ j := by
    let F := S.filter (fun i => k i = j)
    have hinfo (i : ι) (hi : i ∈ F) : i ∈ S ∧ (2:ℝ) ^ j ≤ x i ∧ x i < 2 ^ (j + 1) := by
      obtain ⟨hS, hj⟩ := Finset.mem_filter.mp hi
      exact ⟨hS, hj ▸ hk i⟩
    have hsub : F ⊆ S.filter (fun i => |t i| ≤ U * 2 ^ (j+1)) := by
      intro i hi
      obtain ⟨hS, _, hu⟩ := hinfo i hi
      refine Finset.mem_filter.mpr ⟨hS, ?_⟩
      have hh := (div_le_iff₀ hU).mp ((le_max_right _ _).trans hu.le)
      linarith
    have hpt (i : ι) (hi : i ∈ F) : w i ≤ ((2:ℝ) ^ j)⁻¹ := by
      obtain ⟨hS, hl, _⟩ := hinfo i hi
      obtain ⟨hw0, hw1, hwt⟩ := hw i hS
      have hmax : x i * w i ≤ 1 := by
        dsimp only [x]
        rw [max_mul_of_nonneg _ _ hw0]
        apply max_le
        · simpa using hw1
        · rw [div_mul_eq_mul_div, div_le_one hU]; exact hwt
      rw [← one_div, le_div_iff₀ (by positivity)]
      simpa only [mul_comm (w i)] using (mul_le_mul_of_nonneg_right hl hw0).trans hmax
    have hscale : ((2 : ℝ) ^ j) ^ e * (((2 : ℝ) ^ j)⁻¹) ^ 2 ≤ r ^ j := by
      have hApos : 0 < (2 : ℝ) ^ j := by positivity
      have hAeq : ((2 : ℝ) ^ j) = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast (2:ℝ) j).symm
      have hLHS : ((2 : ℝ) ^ j) ^ e * (((2 : ℝ) ^ j)⁻¹) ^ 2
          = (2 : ℝ) ^ ((j : ℝ) * (e - 2)) := by
        rw [inv_pow, ← div_eq_mul_inv,
          show ((2 : ℝ) ^ j) ^ (2 : ℕ) = ((2 : ℝ) ^ j) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_sub hApos, hAeq, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      have hrj : r ^ j = (2 : ℝ) ^ ((j : ℝ) * (eMax - 2)) := by
        have h1 : r ^ j = r ^ (j : ℝ) := (Real.rpow_natCast r j).symm
        rw [h1]
        dsimp only [r]
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1 <;> try ring
      rw [hLHS, hrj]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      nlinarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right he 2) hj0]
    have h2 : (2:ℝ) ^ e ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (le_of_lt (lt_of_le_of_lt he heMax))
      have h4 : (2:ℝ) ^ (2:ℝ) = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith
    calc
      _ ≤ ∑ i ∈ F, m i * (((2:ℝ) ^ j)⁻¹) ^ 2 := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw i (hinfo i hi).1).1 (hpt i hi) 2) (hm i (hinfo i hi).1))
      _ = (∑ i ∈ F, m i) * (((2:ℝ) ^ j)⁻¹) ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ (C * ((2:ℝ) ^ (j + 1)) ^ e) * (((2:ℝ) ^ j)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hm i (Finset.mem_filter.mp hi).1)).trans
          (hcount (j+1))) (sq_nonneg _)
      _ = (C * (2:ℝ)^e) * (((2:ℝ)^j)^e * (((2:ℝ)^j)⁻¹)^2) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2)] <;> try ring
      _ ≤ _ := by
        apply mul_le_mul _ hscale
          (mul_nonneg (Real.rpow_nonneg (pow_nonneg (by norm_num) j) _) (sq_nonneg _))
          (mul_nonneg (by norm_num) hC)
        simpa only [mul_comm 4 C] using mul_le_mul_of_nonneg_left h2 hC
  calc
    _ = ∑ j ∈ S.image k, ∑ i ∈ S.filter (fun i => k i = j), m i * w i ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) _).symm
    _ ≤ ∑ j ∈ S.image k, (4 * C) * r ^ j := Finset.sum_le_sum (fun j _ => hbin j)
    _ = 4 * C * ∑ j ∈ S.image k, r ^ j := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hC)
      rw [← tsum_geometric_of_lt_one hr.le hr1]
      exact (summable_geometric_of_lt_one hr.le hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr.le j)

private lemma zero_sum_all_bands489b
    (aDen cY κ Gap K p : ℝ) (haDen : 0 < aDen) (haDen4 : aDen < 4)
    (hcY : 0 < cY) (hcY1 : cY < 1) (hκ : 0 < κ)
    (hGap : 0 < Gap) (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1)
    (hpdef : p = 1 - aDen * κ / (2 * cY)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), Real.exp 1 ≤ N → ∀ (q : ℕ) [NeZero q] (Y U T : ℝ),
      2 ≤ U → U ≤ T → Y = N ^ cY → (q : ℝ) * U ≤ N ^ κ → (q : ℝ) * T ≤ N ^ 2 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ T ∧
          ρ.re ≤ 1 - Gap * Real.log (Real.log N) / Real.log N) →
        (∀ V : ℝ, U ≤ V → V ≤ T → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
            K * ((q : ℝ) * V) ^ (aDen * (1 - σ)) * Real.log ((q : ℝ) * V) ^ (14 : ℕ)) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
            (min 1 (U / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) ≤
          C * Y * (Real.log N) ^ (15 : ℕ) * (Real.log N) ^ (-(2 * p * cY * Gap)) := by
  classical
  let r := (2 : ℝ) ^ (aDen / 2 - 2)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let P := 4 * K * (2 : ℝ) ^ (14 : ℕ) * (1 - r)⁻¹
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (by norm_num : (0:ℝ) ≤ 2 ^ 14))
      (inv_nonneg.mpr (by linarith only [hr1]))
  refine ⟨2 * P * Real.exp 1 + 1, by positivity, ?_⟩
  intro N hN q _ Y U T hU hUT hYeq hqU hqT Z hZ hcount
  let L := Real.log N
  have hN0 := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hN
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL1])
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 := zero_lt_one.trans_le hq1
  have hU0 : 0 < U := by linarith only [hU]
  have hY0 : 0 < Y := by rw [hYeq]; exact Real.rpow_pos_of_pos hN0 _
  have hYlog : Real.log Y = cY * L := by
    rw [hYeq, Real.log_rpow hN0]
  let g := 2 * cY * Gap * Real.log L
  have hg : 0 ≤ g := by
    dsimp [g]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcY.le) hGap.le) hlog
  let I := (χ : DirichletCharacter ℂ q) × ℂ
  let S : Finset I := Finset.univ.sigma Z
  let m := fun i : I => (analyticOrderNatAt i.1.LFunction i.2 : ℝ)
  let v := fun i : I => min 1 (U / ‖i.2‖)
  let x := fun i : I => 2 * cY * (1 - i.2.re) * L
  have hmem {i : I} (hi : i ∈ S) := (Finset.mem_sigma.mp hi).2
  have hx (i : I) (hi : i ∈ S) : g ≤ x i ∧ x i ≤ L := by
    obtain ⟨hb, hT, hgap⟩ := hZ _ _ (hmem hi)
    have h1 : Gap * Real.log L / L ≤ 1 - i.2.re := by
      have hgap' : i.2.re ≤ 1 - Gap * Real.log L / L := by simpa [L] using hgap
      linarith only [hgap']
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * cY * L)
    have hxge : g ≤ 2 * cY * L * (1 - i.2.re) := by
      calc
        g = 2 * cY * L * (Gap * Real.log L / L) := by
              dsimp [g]; field_simp [hL.ne'] <;> try ring
        _ ≤ 2 * cY * L * (1 - i.2.re) := hmul
    refine ⟨?_, ?_⟩
    · dsimp only [x]; linarith only [hxge]
    · dsimp [x]
      have h12 : 1 - i.2.re ≤ 1 / 2 := by linarith only [hb]
      have := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 2 * cY * L)
      nlinarith only [this, mul_nonneg hcY.le hL.le, hcY1, hL]
  have hD (t : ℝ) (ht : 0 ≤ t) :
      (∑ i ∈ S.filter (fun i => x i ≤ t), m i * v i ^ 2) ≤
        (P * L ^ (14 : ℕ)) * Real.exp ((1 - p) * t) := by
    let σ := max (1 / 2) (1 - t / (2 * cY * L))
    let e := aDen * (1 - σ)
    have hσ0 : 1 / 2 ≤ σ := le_max_left _ _
    have hσ1 : σ ≤ 1 := max_le (by norm_num) (by
      have hnn : 0 ≤ t / (2 * cY * L) := div_nonneg ht (by positivity)
      linarith only [hnn])
    have he0 : 0 ≤ e := by
      dsimp only [e]
      exact mul_nonneg haDen.le (by linarith only [hσ1])
    have hem : e ≤ aDen / 2 := by
      dsimp only [e]
      nlinarith only [hσ0, haDen]
    have hτ : (1 - σ) * (2 * cY * L) ≤ t := by
      have hle : 1 - σ ≤ t / (2 * cY * L) := by
        have h' : 1 - t / (2 * cY * L) ≤ σ := le_max_right _ _
        linarith only [h']
      rwa [le_div_iff₀ (by positivity : 0 < 2 * cY * L)] at hle
    have hcritical : ((q : ℝ) * U) ^ e ≤ Real.exp ((1 - p) * t) := by
      refine (Real.rpow_le_rpow (mul_nonneg hq0.le hU0.le) hqU he0).trans ?_
      rw [← Real.rpow_mul hN0.le, Real.rpow_def_of_pos hN0, Real.exp_le_exp]
      have hrel : κ * e = (1 - p) * (1 - σ) * (2 * cY) := by
        have h1p : 1 - p = aDen * κ / (2 * cY) := by linarith only [hpdef]
        have hcYne : (2 * cY) ≠ 0 := (mul_pos (by norm_num) hcY).ne'
        dsimp only [e]
        rw [h1p]
        field_simp [hcYne]
      have h := mul_le_mul_of_nonneg_left hτ (by linarith only [hp1] : 0 ≤ 1 - p)
      have : L * (κ * e) ≤ (1 - p) * ((1 - σ) * (2 * cY * L)) := by
        rw [hrel]
        exact le_of_eq (by ring)
      nlinarith only [this, h]
    let R := S.filter (fun i => x i ≤ t)
    have hb (i : I) (hi : i ∈ R) : σ ≤ i.2.re := by
      obtain ⟨his, hxt⟩ := Finset.mem_filter.mp hi
      refine max_le (hZ _ _ (hmem his)).1 ?_
      have hle : 1 - i.2.re ≤ t / (2 * cY * L) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * cY * L)]
        dsimp only [x] at hxt
        nlinarith only [hxt]
      linarith only [hσ0, hle]
    have hw (i : I) (_hi : i ∈ R) : 0 ≤ v i ∧ v i ≤ 1 ∧ |i.2.im| * v i ≤ U := by
      have hn : 0 ≤ v i := le_min zero_le_one (div_nonneg hU0.le (norm_nonneg _))
      refine ⟨hn, min_le_left _ _, ?_⟩
      by_cases hz : i.2 = 0
      · simp [hz, hU0.le]
      · have hnn := norm_pos_iff.mpr hz
        have h := (le_div_iff₀ hnn).mp (min_le_right (1:ℝ) (U / ‖i.2‖))
        exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) hn).trans (by simpa [v, mul_comm] using h)
    let D := K * 2 ^ 14 * L ^ (14 : ℕ) * Real.exp ((1 - p) * t)
    have hg' := height_weighted_count489b R m v (fun i => i.2.im) U D e (aDen / 2)
      hU0 (by dsimp [D]; positivity) hem (by linarith only [haDen4]) (fun i _ => Nat.cast_nonneg _) hw (by
      intro j
      let V := min T (U * 2 ^ j)
      have hV : U ≤ V := le_min hUT (le_mul_of_one_le_right hU0.le (one_le_pow₀ (by norm_num)))
      have hVT : V ≤ T := min_le_left _ _
      have hV0 := hU0.trans_le hV
      let Bχ := fun χ : DirichletCharacter ℂ q => (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V)
      have hsub : R.filter (fun i => |i.2.im| ≤ U * 2 ^ j) ⊆ Finset.univ.sigma Bχ := by
        intro i hi
        obtain ⟨hiR, htj⟩ := Finset.mem_filter.mp hi
        have hiS := (Finset.mem_filter.mp hiR).1
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨hmem hiS, hb i hiR, le_min (hZ _ _ (hmem hiS)).2.1 htj⟩⟩
      have hcnt := hcount V hV hVT σ hσ0 hσ1
      have hqV1 := one_le_mul_of_one_le_of_one_le hq1 (by linarith only [hV, hU] : 1 ≤ V)
      have hlogV : Real.log ((q : ℝ) * V) ≤ 2 * L := by
        have hqv := (mul_le_mul_of_nonneg_left hVT hq0.le).trans hqT
        have h1 : Real.log ((q : ℝ) * V) ≤ Real.log (N ^ (2 : ℕ)) :=
          Real.log_le_log (zero_lt_one.trans_le hqV1) (by simpa using hqv)
        have h2 : Real.log (N ^ (2 : ℕ)) = 2 * L := by
          rw [Real.log_pow]
          dsimp only [L]
          norm_num
        linarith only [h1, h2]
      have hlogpow : Real.log ((q : ℝ) * V) ^ (14 : ℕ) ≤ (2 * L) ^ (14 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg hqV1) hlogV 14
      have hpow := Real.rpow_le_rpow (zero_le_one.trans hqV1)
        (mul_le_mul_of_nonneg_left (min_le_right T (U * 2 ^ j)) hq0.le) he0
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hq0.le hU0.le) (by positivity : 0 ≤ (2:ℝ)^j)] at hpow
      have hcrit2 : ((q : ℝ) * U) ^ e * ((2 : ℝ) ^ j) ^ e ≤
          Real.exp ((1 - p) * t) * ((2 : ℝ) ^ j) ^ e :=
        mul_le_mul_of_nonneg_right hcritical (Real.rpow_nonneg (pow_nonneg (by norm_num) j) _)
      calc
        _ ≤ ∑ i ∈ Finset.univ.sigma Bχ, m i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ K * ((q : ℝ)*V)^e * Real.log ((q : ℝ)*V)^(14:ℕ) := by
              rw [Finset.sum_sigma]; exact hcnt
        _ ≤ K * (Real.exp ((1 - p) * t) * ((2 : ℝ) ^ j) ^ e) * (2 * L) ^ (14 : ℕ) := by
              apply mul_le_mul _ hlogpow
                (pow_nonneg (Real.log_nonneg hqV1) 14)
                (mul_nonneg hK (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (pow_nonneg (by norm_num) j) _)))
              apply mul_le_mul_of_nonneg_left _ hK
              exact hpow.trans hcrit2
        _ = D * ((2:ℝ)^j)^e := by dsimp only [D] <;> try ring)
    refine hg'.trans_eq ?_
    dsimp only [P, D, r] <;> try ring
  have htotal := LeanLab.KumchevLiu2007.Split1122A12Corr.weighted_zero_density_sum S x
    (fun i => m i * v i^2) hg hL.le (mul_nonneg hP (pow_nonneg hL.le 14)) hp0.le
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hx hD
  have hexp : Real.exp (1 - p * g) = Real.exp 1 * L ^ (-(2 * p * cY * Gap)) := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
    congr 1
    dsimp only [g]
    field_simp [hL.ne'] <;> try ring
  rw [hexp] at htotal
  have hpow (i : I) : Y ^ (2 * i.2.re - 1) = Y * Real.exp (-x i) := by
    have h1 : Y = Real.exp (cY * L) := by
      rw [← hYlog, Real.exp_log hY0]
    rw [h1, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1
    dsimp only [x]
    field_simp [hL.ne'] <;> try ring
  calc
    _ = ∑ i ∈ S, m i * v i ^ 2 * Y ^ (2 * i.2.re - 1) :=
      (Finset.sum_sigma Finset.univ Z (fun i => m i * v i^2 * Y ^ (2*i.2.re-1))).symm
    _ = Y * ∑ i ∈ S, m i * v i ^ 2 * Real.exp (-x i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hpow] <;> try ring
    _ ≤ Y * ((L + 1) * (P * L ^ (14 : ℕ)) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))) :=
      mul_le_mul_of_nonneg_left htotal hY0.le
    _ ≤ Y * ((2 * L) * (P * L ^ (14 : ℕ)) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))) := by
      apply mul_le_mul_of_nonneg_left _ hY0.le
      have hPexp0 : 0 ≤ P * L ^ (14 : ℕ) := mul_nonneg hP (pow_nonneg hL.le 14)
      have hexp0 : 0 ≤ Real.exp 1 * L ^ (-(2 * p * cY * Gap)) :=
        mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hL.le _)
      have hL12 : L + 1 ≤ 2 * L := by linarith only [hL1]
      calc (L + 1) * (P * L ^ 14) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))
          = (L + 1) * ((P * L ^ 14) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))) := by ring
        _ ≤ (2 * L) * ((P * L ^ 14) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))) :=
            mul_le_mul_of_nonneg_right hL12 (mul_nonneg hPexp0 hexp0)
        _ = (2 * L) * (P * L ^ 14) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap))) := by ring
    _ ≤ Y * ((Real.log N) ^ (15 : ℕ) * ((2 * P * Real.exp 1 + 1) *
          Real.log N ^ (-(2 * p * cY * Gap)))) := by
      have hL' : Real.log N = L := rfl
      have hL15 : L ^ (15 : ℕ) = L * L ^ (14 : ℕ) := by
        rw [show (15 : ℕ) = 14 + 1 by norm_num, pow_succ] <;> try ring
      have hPexp : 0 ≤ P * L ^ (14 : ℕ) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap))) := by
        exact mul_nonneg (mul_nonneg hP (pow_nonneg hL.le 14))
          (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hL.le _))
      rw [hL', hL15]
      have hdiff : 0 ≤ Y * ((L * L ^ 14) * L ^ (-(2 * p * cY * Gap))) := by
        apply mul_nonneg hY0.le
        exact mul_nonneg (mul_nonneg hL.le (pow_nonneg hL.le 14))
          (Real.rpow_nonneg hL.le _)
      have heq : Y * ((L * L ^ 14) * ((2 * P * Real.exp 1 + 1) * L ^ (-(2 * p * cY * Gap))))
          = Y * ((2 * L) * (P * L ^ 14) * (Real.exp 1 * L ^ (-(2 * p * cY * Gap)))) +
            Y * ((L * L ^ 14) * L ^ (-(2 * p * cY * Gap))) := by ring
      rw [heq]
      exact le_add_of_nonneg_right hdiff
    _ = (2 * P * Real.exp 1 + 1) * Y * (Real.log N) ^ (15 : ℕ) *
          (Real.log N) ^ (-(2 * p * cY * Gap)) := by ring


private lemma hpformula_alg489b (η : ℝ) (hη : 0 < η) :
    1 - (12 / 5 + η / 100) * ((7 / 12 + η) * (5 / 6 - η / 4)) / (2 * (7 / 12 + η))
      = 71 / 240 * η + η ^ 2 / 800 := by
  field_simp [show (2 * (7 / 12 + η)) ≠ 0 by linarith] <;> try ring

private lemma hGv_alg489b (η A : ℝ) (hη : η ≠ 0) :
    2 * (3 / η * (2 * A + 25)) = 6 / η * (2 * A + 25) := by
  field_simp [hη] <;> try ring

private lemma h2_alg489b (η A : ℝ) (hη : η ≠ 0) :
    η / 4 * (6 / η * (2 * A + 25)) = (3 / 2) * (2 * A + 25) := by
  field_simp [hη] <;> try ring

private lemma hqUY_alg489b (q Q Y : ℝ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    q * (2 * Y / (q * Q)) = 2 * Y / Q := by
  field_simp [hq, hQ] <;> try ring

private lemma P1_alg489b (q : ℕ) [NeZero q] (CG d L gc : ℝ)
    (hd : d ≠ 0) (hφ : (Nat.totient q : ℝ) ≠ 0) :
    (q : ℝ) / Nat.totient q * (CG / d ^ 2) * (gc * (500 * d ^ 3 * L ^ 2))
      = 500 * CG * ((q : ℝ) / Nat.totient q * gc) * d * L ^ 2 := by
  field_simp [hd, hφ] <;> try ring

private lemma P1last_alg489b (CG Y L A : ℝ) (hL : L ^ (2 * A + 3) ≠ 0) :
    500 * CG * (Y / (10 ^ 6 * L ^ (2 * A + 3)))
      = (CG / 2000) * (Y / L ^ (2 * A + 3)) := by
  field_simp [hL] <;> try ring

private lemma P2_alg489b (q : ℕ) [NeZero q] (CG Y K2 d gc : ℝ)
    (hd : d ≠ 0) (hφ : (Nat.totient q : ℝ) ≠ 0) :
    (q : ℝ) / Nat.totient q * (CG / d ^ 2) * (gc * (2 * Y * K2))
      = 2 * CG * Y * K2 * ((q : ℝ) / Nat.totient q * gc) / d ^ 2 := by
  field_simp [hd, hφ] <;> try ring

private lemma P2d_alg489b (q Q CG Y K2 : ℝ) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    2 * CG * Y * K2 * q / (q * Q) ^ 2 = 2 * CG * Y * K2 / (q * Q ^ 2) := by
  field_simp [hq, hQ] <;> try ring

private lemma P3_alg489b (q : ℕ) [NeZero q] (CG Cz H1 Y L d : ℝ) (A : ℝ)
    (hd : d ≠ 0) (hφ : (Nat.totient q : ℝ) ≠ 0) :
    (q : ℝ) / Nat.totient q * (CG / d ^ 2) *
        (2 * (Cz * Y * L ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2)))
      = 2 * CG * Cz * H1 * ((q : ℝ) / Nat.totient q) * Y *
          (L ^ (-(2 * A + 8)) * L ^ 3) := by
  field_simp [hd, hφ] <;> try ring

set_option maxHeartbeats 1000000 in
private theorem good_character_envelope_core489b
    (hdensity : FixedModulusDensity) (hgallagher : CharacterGallagher)
    (hexplicit : CharacterExplicitFormula) (hdyadic : DyadicCharacterReduction) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ U : ℝ, 0 ≤ U →
      (∀ σ : ℝ, 1 / 2 ≤ σ →
        σ ≤ 1 - 2 * arcExponent η A * Real.log (Real.log N) / Real.log N →
        localization N η ^ (1 - η / 3 * (1 - σ)) ≤ U) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        goodEnergy q N (localization N η) (windowLength N η) (arcExponent η A) ≤
          C * (Real.log N ^ (20 : ℕ) * U +
            localization N η / Real.log N ^ (2 * A + 3)) := by
  classical
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro η A hη hη10 hA
  set cY : ℝ := 7 / 12 + η
  set aDen : ℝ := 12 / 5 + η / 100
  set κ : ℝ := cY * (5 / 6 - η / 4)
  set B : ℝ := arcExponent η A
  set Gap : ℝ := 2 * B
  have hBpos : 0 < B := by
    dsimp only [B]
    unfold arcExponent
    exact mul_pos (div_pos (by norm_num) hη) (by linarith)
  have hGappos : 0 < Gap := by dsimp only [Gap]; linarith [hBpos]
  have hcYpos : 0 < cY := by dsimp only [cY]; linarith
  have hcY1 : cY < 1 := by dsimp only [cY]; linarith
  have hkpos : 0 < κ := by dsimp only [κ]; nlinarith [hη, hη10]
  have haDenpos : 0 < aDen := by dsimp only [aDen]; linarith only [hη]
  have haDen4 : aDen < 4 := by dsimp only [aDen]; nlinarith [hη10]
  set p : ℝ := 1 - aDen * κ / (2 * cY)
  have hpdef : p = 1 - aDen * κ / (2 * cY) := rfl
  have hpformula : p = 71 / 240 * η + η ^ 2 / 800 := by
    rw [hpdef]
    dsimp only [aDen, κ, cY]
    exact hpformula_alg489b η hη
  have hp0 : 0 < p := by rw [hpformula]; nlinarith [hη]
  have hp1 : p < 1 := by rw [hpformula]; nlinarith [hη10]
  have hp_ge : η / 4 ≤ p := by rw [hpformula]; nlinarith [hη]
  have hpGap : 2 * A + 25 ≤ p * Gap := by
    have hGv : Gap = (6 / η) * (2 * A + 25) := by
      dsimp only [Gap, B]; unfold arcExponent; exact hGv_alg489b η A hη.ne' 
    have h1 := mul_le_mul_of_nonneg_right hp_ge hGappos.le
    rw [hGv] at h1 ⊢
    have h2 : η / 4 * (6 / η * (2 * A + 25)) = (3 / 2) * (2 * A + 25) := by
      exact h2_alg489b η A hη.ne' 
    nlinarith [h1, h2, hη, hA]
  have hExpGe : 2 * A + 23 ≤ 2 * p * cY * Gap := by
    have hcYb : (7 / 12 : ℝ) ≤ cY := by dsimp only [cY]; linarith
    have h1 : 2 * (7 / 12) * (2 * A + 25) ≤ 2 * cY * (p * Gap) := by
      apply mul_le_mul
      · linarith
      · exact hpGap
      · linarith
      · linarith
    nlinarith [h1]
  obtain ⟨CG, hCGpos, hgall⟩ := hgallagher
  obtain ⟨Cx, Nx, hCxpos, hexp⟩ := hexplicit B hBpos
  obtain ⟨Cd, hCdpos, hfamdens⟩ := family_density489b hdensity (by linarith only [hη] : 0 < η / 100)
  obtain ⟨Cz, hCzpos, hzs⟩ := zero_sum_all_bands489b aDen cY κ Gap Cd p
    haDenpos haDen4 hcYpos hcY1 hkpos hGappos hCdpos.le hp0 hp1 hpdef
  obtain ⟨H1, hH1pos, hglobal⟩ := zero_increment_global489b
  obtain ⟨N₀T, hN₀T⟩ := Filter.eventually_atTop.mp (main_threshold489b hη hη10 hA)
  let Cf : ℝ := CG / 2000 + 8 * CG * (Cx + 2) ^ 2 + 4 * CG * Cz * H1 * Real.exp 24 + 1
  have hCfpos : 0 < Cf := by
    dsimp only [Cf]
    have h1 : 0 < CG / 2000 := div_pos hCGpos (by norm_num)
    have h2 : 0 ≤ 8 * CG * (Cx + 2) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCGpos.le) (sq_nonneg _)
    have h3 : 0 ≤ 4 * CG * Cz * H1 * Real.exp 24 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCGpos.le) hCzpos.le) hH1pos.le) (Real.exp_pos 24).le
    linarith only [h1, h2, h3]
  refine ⟨Cf, max N₀T Nx, hCfpos, ?_⟩
  intro N hN U hU0 hUbound q hq1 hqQ
  haveI : NeZero q := ⟨by omega⟩
  have hN₀Tle : N₀T ≤ N := le_trans (le_max_left _ _) hN
  have hNxle : Nx ≤ N := le_trans (le_max_right _ _) hN
  rcases hN₀T N hN₀Tle with
    ⟨hExp100, hL3, hY2, hYadd2, hYleN, hQtwo, hqY, hL1000, hYexp1, h1000Q2, hQleY,
      hlog1, hlog2Q, h2YQ, hQ3⟩
  set Y : ℝ := localization N η
  set Hw : ℝ := windowLength N η
  set Q : ℝ := fareyOrder Hw
  set d : ℝ := (q : ℝ) * Q
  set h : ℝ := d / 2
  set L : ℝ := Real.log N
  have hYpos : 0 < Y := by dsimp only [Y]; linarith only [hY2]
  have hQpos : 0 < Q := by
    dsimp only [Q, Hw]
    linarith only [hQtwo]
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith only [hq1R]
  have hdpos : 0 < d := by dsimp only [d]; exact mul_pos hqpos hQpos
  have hd2 : 2 ≤ d := by
    dsimp only [d]
    have hQ2' : 2 ≤ Q := hQtwo
    have := mul_le_mul hq1R hQ2' (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hq1R] : (0 : ℝ) ≤ q)
    simpa only [one_mul] using this
  have hd1 : 1 ≤ d := by linarith only [hd2]
  have hNpos : 0 < N := (Real.exp_pos 100).trans_le hExp100
  have hN1 : 1 ≤ N := by
    have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 100)
    linarith only [h, hExp100]
  have hLpos : 0 < L := by dsimp only [L]; linarith
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  have hYeq : Y = N ^ cY := by dsimp only [Y, localization, cY]
  have hQleY' : Q ≤ Y := hQleY
  have h1000Q2' : 1000 * Q ^ 2 < Y := h1000Q2
  have hqQ' : (q : ℝ) ≤ Q := hqQ
  have hq_le_Y : (q : ℝ) ≤ Y := le_trans hqQ' hQleY'
  have hd_le_Q2 : d ≤ Q ^ 2 := by
    dsimp only [d]; nlinarith only [hq1R, hqQ', hQpos]
  have h100d : 100 * d < Y := by nlinarith only [hd_le_Q2, h1000Q2']
  have hdhY : 100 * d + h < Y := by
    have hh_eq : h = d / 2 := rfl
    nlinarith only [hd_le_Q2, h1000Q2', hh_eq]
  have hqN : (q : ℝ) ≤ N := by
    have := le_trans hqQ' hQleY'
    exact this.trans hYleN
  have hqY2 : (q : ℝ) * Y ≤ N ^ 2 := by
    have h1 := hqY q hq1 hqQ'
    have h2 : N ≤ N ^ 2 := by nlinarith only [hNpos, hN1]
    have h3 : (q : ℝ) * Y ≤ N := h1
    exact h3.trans h2
  have hHw : Hw = windowLength N η := rfl
  have hLdef : L = Real.log N := rfl
  let good := goodCharacters q N Y B
  obtain ⟨Fgood, hFgooddef⟩ : ∃ Fgood : (χ : DirichletCharacter ℂ q) → χ ∈ good → Finset ℂ,
      ∀ (χ : DirichletCharacter ℂ q) (hχ : χ ∈ good),
        Fgood χ hχ = Classical.choose (hexp N Y hNxle hY2 hYleN q inferInstance hq_le_Y χ
          ((mem_goodCharacters489b).mp hχ) 4 (by norm_num) (by dsimp only [Y]; linarith only [hY2])) :=
    ⟨fun χ hχ => Classical.choose (hexp N Y hNxle hY2 hYleN q inferInstance hq_le_Y χ
      ((mem_goodCharacters489b).mp hχ) 4 (by norm_num) (by dsimp only [Y]; linarith only [hY2])),
     fun χ hχ => rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : DirichletCharacter ℂ q → Finset ℂ,
      Z = fun χ => if hχ : χ ∈ good then Fgood χ hχ else ∅ := ⟨_, rfl⟩
  have hZmem : ∀ χ, χ ∈ good → ∀ ρ : ℂ, ρ ∈ Z χ ↔
      DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    intro χ hχ ρ
    have hZeq : Z χ = Classical.choose (hexp N Y hNxle hY2 hYleN q inferInstance hq_le_Y χ
        ((mem_goodCharacters489b).mp hχ) 4 (by norm_num) (by dsimp only [Y]; linarith only [hY2])) := by
      rw [hZdef]
      simp only [dif_pos hχ]
      exact hFgooddef χ hχ
    rw [hZeq]
    exact (Classical.choose_spec (hexp N Y hNxle hY2 hYleN q inferInstance hq_le_Y χ
      ((mem_goodCharacters489b).mp hχ) 4 (by norm_num) (by dsimp only [Y]; linarith only [hY2]))).1 ρ
  have hZstrip : ∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    intro χ ρ hρ
    by_cases hχ : χ ∈ good
    · exact (hZmem χ hχ ρ).mp hρ
    · rw [hZdef] at hρ
      simp only [dif_neg hχ] at hρ
      exact absurd hρ (by simp)
  have hFormula : ∀ χ, χ ∈ good → ∀ z : ℝ, 4 ≤ z → z ≤ 2 * Y →
      ‖(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
          (if χ = 1 then (z : ℂ) else 0) +
          ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
            (z : ℂ) ^ ρ / ρ‖ ≤ Cx * (Real.log N) ^ 2 := by
    intro χ hχ z hz4 hz2Y
    obtain ⟨Fz, hFzmem, hFz⟩ := hexp N Y hNxle hY2 hYleN q inferInstance hq_le_Y χ
      ((mem_goodCharacters489b).mp hχ) z hz4 hz2Y
    have hFzeq : Fz = Z χ := by
      ext ρ
      rw [hFzmem ρ, hZmem χ hχ ρ]
    rw [hFzeq] at hFz
    have hif : (@ite ℂ (χ = 1) (Classical.propDecidable (χ = 1)) (z : ℂ) 0) =
        (if χ = 1 then (z : ℂ) else 0) := by
      by_cases h : χ = 1 <;> simp [h]
    rw [hif] at hFz
    exact hFz
  have hmirror : ∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹ := by
    intro χ ρ hρ hre
    by_cases hχ : χ ∈ good
    · have hχinv : χ⁻¹ ∈ good := by
        have h := goodCharacters_inv489b (q := q) (N := N) (Y := Y) (B := B) χ
        exact h.mpr hχ
      have hzs := (hZmem χ hχ ρ).mp hρ
      have hzero := LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ
        hzs.1 hzs.2.1 hzs.2.2.1
      have hmem1 : 1 - ρ ∈ Z χ⁻¹ := (hZmem χ⁻¹ hχinv (1 - ρ)).mpr
        ⟨hzero, by simp [Complex.sub_re]; linarith only [hzs.2.2.1],
          by simp [Complex.sub_re]; linarith only [hzs.2.1],
          by simp [Complex.sub_im, abs_neg]; exact hzs.2.2.2⟩
      exact hmem1
    · rw [hZdef] at hρ
      simp only [dif_neg hχ] at hρ
      exact absurd hρ (by simp)
  let UY : ℝ := 2 * Y / d
  have hUY2 : 2 ≤ UY := by
    dsimp [UY]
    rw [le_div_iff₀ hdpos]
    nlinarith only [hd_le_Q2, h1000Q2']
  have hUYleY : UY ≤ Y := by
    dsimp [UY]
    rw [div_le_iff₀ hdpos]
    nlinarith only [hYpos, hd2]
  have hqUY : (q : ℝ) * UY ≤ N ^ κ := by
    have heq : (q : ℝ) * UY = 2 * Y / Q := by
      dsimp [UY, d]
      exact hqUY_alg489b (q : ℝ) Q Y hqpos.ne' hQpos.ne' 
    rw [heq]
    have h2' : 2 * Y / Q ≤ N ^ κ := by
      exact h2YQ
    exact h2'
  let ZR : DirichletCharacter ℂ q → Finset ℂ := fun χ => (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re)
  have hZRcond : ∀ χ ρ, ρ ∈ ZR χ → 1 / 2 ≤ ρ.re ∧ |ρ.im| ≤ Y ∧
      ρ.re ≤ 1 - Gap * Real.log (Real.log N) / Real.log N := by
    intro χ ρ hρ
    obtain ⟨hρZ, hρre⟩ := Finset.mem_filter.mp hρ
    have hzs := hZstrip χ ρ hρZ
    by_cases hχ : χ ∈ good
    · have hρne1 : ρ ≠ 1 := by
        intro he
        have hlt := hzs.2.2.1
        rw [he, Complex.one_re] at hlt
        norm_num at hlt
      have hdisj : χ ≠ 1 ∨ ρ ≠ 1 := by
        by_cases h1 : χ = 1
        · right; exact hρne1
        · left; exact h1
      have hgood := (mem_goodCharacters489b (q := q) (N := N) (Y := Y) (B := B)).mp hχ
      have hgap : ρ.re ≤ 1 - 2 * B * Real.log (Real.log N) / Real.log N := by
        by_contra hlt
        push_neg at hlt
        exact hgood ρ hdisj hlt.le hzs.2.2.1.le hzs.2.2.2 hzs.1
      refine ⟨hρre, hzs.2.2.2, ?_⟩
      exact hgap
    · rw [hZdef] at hρZ
      simp only [dif_neg hχ] at hρZ
      exact absurd hρZ (by simp)
  have hfilterEq : ∀ χ : DirichletCharacter ℂ q, ∀ V σ : ℝ, 1 / 2 ≤ σ →
      (ZR χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V) =
        (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V) := by
    intro χ V σ hσ
    ext ρ
    simp only [ZR, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith only [hσ, h2]⟩, h2, h3⟩
  have hCnt : ∀ V : ℝ, UY ≤ V → V ≤ Y → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (ZR χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        Cd * ((q : ℝ) * V) ^ (aDen * (1 - σ)) * Real.log ((q : ℝ) * V) ^ (14 : ℕ) := by
    intro V hUV hVY σ hσ hσ1
    have hV2 : 2 ≤ V := le_trans hUY2 hUV
    have hsum_eq : (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (ZR χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        = ∑ χ : DirichletCharacter ℂ q,
            ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [hfilterEq χ V σ hσ]
    rw [hsum_eq]
    have hfam := hfamdens q Z Y V σ hV2 hVY hσ hσ1 hZstrip
    exact hfam
  have hExp1N : Real.exp 1 ≤ N :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hExp100
  have hS0 := hzs N hExp1N q Y UY Y hUY2 hUYleY hYeq hqUY hqY2 ZR hZRcond hCnt
  have hS0_bound : (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ ZR χ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
        (min 1 (UY / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) ≤
      Cz * Y * (Real.log N) ^ (-(2 * A + 8)) := by
    refine hS0.trans ?_
    have hlogpow := log_pow15_mul_rpow_neg_le489b (L := Real.log N) hL1 hExpGe
    calc Cz * Y * (Real.log N) ^ (15 : ℕ) * (Real.log N) ^ (-(2 * p * cY * Gap))
        = Cz * Y * ((Real.log N) ^ (15 : ℕ) * (Real.log N) ^ (-(2 * p * cY * Gap))) := by ring
      _ ≤ Cz * Y * (Real.log N) ^ (-(2 * A + 8)) := by
          apply mul_le_mul_of_nonneg_left hlogpow (mul_nonneg hCzpos.le hYpos.le)
  let ZI : DirichletCharacter ℂ q → ℝ → ℂ := fun χ x =>
    ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ)
  have hglob := hglobal (q := q) (Nbig := N) (Y := Y) (d := d) (h := h)
    hExp1N hYleN hqN hd1 hdpos (by rfl : h = d / 2) h100d Z hZstrip hmirror
  have hglob' : (∫ x in Set.Icc (100 * d) Y, ∑ χ : DirichletCharacter ℂ q, ‖ZI χ x‖ ^ 2)
      ≤ (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ ZR χ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
          (min 1 (UY / ‖ρ‖)) ^ 2 * Y ^ (2 * ρ.re - 1)) * (H1 * L ^ 3 * d ^ 2) := by
    exact hglob
  have hglob_bound : (∫ x in Set.Icc (100 * d) Y, ∑ χ : DirichletCharacter ℂ q, ‖ZI χ x‖ ^ 2)
      ≤ Cz * Y * (Real.log N) ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2) := by
    refine hglob'.trans ?_
    apply mul_le_mul_of_nonneg_right hS0_bound ?_
    exact mul_nonneg (mul_nonneg hH1pos.le (pow_nonneg hLpos.le 3)) (sq_nonneg d)
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hdpos]
  have hIχ_bound : ∀ χ ∈ good,
      (∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2) ≤
        500 * d ^ 3 * L ^ 2 +
        2 * (∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2) +
        2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2 := by
    intro χ hχ
    let Fχ : ℝ → ℝ := fun x => ‖shortCharacterSum χ Y x h‖ ^ 2
    have hFbound : ∀ x, Fχ x ≤ 4 * d ^ 2 * L ^ 2 := by
      intro x
      have hle := shortSum_norm_bound489b (N := N) (Y := Y) (x := x) (h := h) χ
        hN1 hYpos.le hYleN hh0
      have hh1 : h + 1 ≤ d := by dsimp [h]; nlinarith only [hd2]
      have hL2 : L + 1 ≤ 2 * L := by linarith only [hL1]
      have hmul : (h + 1) * (L + 1) ≤ d * (2 * L) :=
        mul_le_mul hh1 hL2 (by linarith only [hL1]) hdpos.le
      have h1 : ‖shortCharacterSum χ Y x h‖ ≤ 2 * d * L := by
        calc ‖shortCharacterSum χ Y x h‖ ≤ (h + 1) * (L + 1) := hle
          _ ≤ d * (2 * L) := hmul
          _ = 2 * d * L := by ring
      dsimp only [Fχ]
      calc ‖shortCharacterSum χ Y x h‖ ^ 2 ≤ (2 * d * L) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * d ^ 2 * L ^ 2 := by ring
    have hsplit : (∫ x in Set.Icc (-h) Y, Fχ x) =
        (∫ x in (-h)..(100 * d), Fχ x) + (∫ x in (100 * d)..(Y - h), Fχ x) +
          (∫ x in (Y - h)..Y, Fχ x) := by
      have hAll : (∫ x in Set.Icc (-h) Y, Fχ x) = ∫ x in (-h)..Y, Fχ x :=
        setIntegral_Icc_eq489b Fχ (by linarith only [hYpos, hh0])
      have h1 : (∫ x in (-h)..(100 * d), Fχ x) + (∫ x in (100 * d)..(Y - h), Fχ x)
          = ∫ x in (-h)..(Y - h), Fχ x :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_shortSum_sq489b χ Y h (-h) (100 * d))
          (intervalIntegrable_shortSum_sq489b χ Y h (100 * d) (Y - h))
      have h2 : (∫ x in (-h)..(Y - h), Fχ x) + (∫ x in (Y - h)..Y, Fχ x)
          = ∫ x in (-h)..Y, Fχ x :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_shortSum_sq489b χ Y h (-h) (Y - h))
          (intervalIntegrable_shortSum_sq489b χ Y h (Y - h) Y)
      rw [hAll, ← h2, ← h1]
    have hlow : (∫ x in (-h)..(100 * d), Fχ x) ≤ 404 * d ^ 3 * L ^ 2 := by
      have hfn : (∫ x in (-h)..(100 * d), Fχ x) ≤ 4 * d ^ 2 * L ^ 2 * (100 * d + h) := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := 100 * d)
          (C := 4 * d ^ 2 * L ^ 2) (f := Fχ) (fun x _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [Fχ]; exact sq_nonneg _)]
            exact hFbound x)
        have hlen : |(100 * d) - (-h)| = 100 * d + h := by
          rw [abs_of_nonneg (by linarith only [hdpos, hh0])] <;> try ring
        rw [hlen] at hnorm
        have hnn : 0 ≤ ∫ x in (-h)..(100 * d), Fχ x :=
          intervalIntegral.integral_nonneg (by linarith only [hdpos, hh0]) (fun x _ => by dsimp [Fχ]; exact sq_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hnorm
      have hlenle : 100 * d + h ≤ 101 * d := by dsimp [h]; linarith only [hdpos]
      have hposC : 0 ≤ 4 * d ^ 2 * L ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg d)) (sq_nonneg L)
      calc (∫ x in (-h)..(100 * d), Fχ x) ≤ 4 * d ^ 2 * L ^ 2 * (100 * d + h) := hfn
        _ ≤ 4 * d ^ 2 * L ^ 2 * (101 * d) := mul_le_mul_of_nonneg_left hlenle hposC
        _ = 404 * d ^ 3 * L ^ 2 := by ring
    have hnear : (∫ x in (Y - h)..Y, Fχ x) ≤ 4 * d ^ 3 * L ^ 2 := by
      have hfn : (∫ x in (Y - h)..Y, Fχ x) ≤ 4 * d ^ 2 * L ^ 2 * h := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y - h) (b := Y)
          (C := 4 * d ^ 2 * L ^ 2) (f := Fχ) (fun x _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [Fχ]; exact sq_nonneg _)]
            exact hFbound x)
        have hlen : |Y - (Y - h)| = h := by
          rw [abs_of_nonneg (by linarith only [hh0])] <;> try ring
        rw [hlen] at hnorm
        have hnn : 0 ≤ ∫ x in (Y - h)..Y, Fχ x :=
          intervalIntegral.integral_nonneg (by linarith only [hh0]) (fun x _ => by dsimp [Fχ]; exact sq_nonneg _)
        rwa [Real.norm_of_nonneg hnn] at hnorm
      have hhle : h ≤ d := by dsimp [h]; linarith only [hdpos]
      calc (∫ x in (Y - h)..Y, Fχ x) ≤ 4 * d ^ 2 * L ^ 2 * h := hfn
        _ ≤ 4 * d ^ 2 * L ^ 2 * d := mul_le_mul_of_nonneg_left hhle (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg d)) (sq_nonneg L))
        _ = 4 * d ^ 3 * L ^ 2 := by ring
    have hmid : (∫ x in (100 * d)..(Y - h), Fχ x) ≤
        2 * (∫ x in (100 * d)..Y, ‖ZI χ x‖ ^ 2) + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2 := by
      have hpt : ∀ x ∈ Set.Icc (100 * d) (Y - h),
          Fχ x ≤ 2 * ‖ZI χ x‖ ^ 2 + 2 * (2 * Cx * L ^ 2 + 2) ^ 2 := by
        intro x hx
        have hx4 : (4 : ℝ) ≤ x := by linarith only [hx.1, hd1]
        have hxhY : x + h ≤ Y := by linarith only [hx.2]
        have hx2Y : x + h ≤ 2 * Y := by linarith only [hYpos, hxhY]
        have hx0 : 0 ≤ x := by linarith only [hx4]
        have hshort := short_eq_untruncated489b (χ := χ) (Y := Y) (x := x) (h := h) hx0 hh0 hxhY
        have hbound := explicit_short_sum_bound489b (N := N) (Y := Y) (Cx := Cx) χ (Z χ)
          (hFormula χ hχ) hx4 hh0 hx2Y
        have hnorm : ‖shortCharacterSum χ Y x h‖ ≤ ‖ZI χ x‖ + (2 * Cx * L ^ 2 + 2) := by
          rw [hshort]
          have h2 : ‖untruncatedShortSum χ x h + ZI χ x‖ ≤ 2 * Cx * L ^ 2 + 2 := by
            have hZI : ZI χ x = ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
                ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ)) / ρ := by
              dsimp only [ZI]
              apply Finset.sum_congr rfl
              intro ρ _
              rw [← mul_div_assoc]
            rw [hZI]
            exact hbound
          have h1 : ‖untruncatedShortSum χ x h‖ ≤
              ‖untruncatedShortSum χ x h + ZI χ x‖ + ‖ZI χ x‖ := by
            calc ‖untruncatedShortSum χ x h‖
                = ‖(untruncatedShortSum χ x h + ZI χ x) - ZI χ x‖ := by congr 1 <;> try ring
              _ ≤ _ := norm_sub_le _ _
          linarith only [h1, h2]
        have hsq : ‖shortCharacterSum χ Y x h‖ ^ 2 ≤
            (‖ZI χ x‖ + (2 * Cx * L ^ 2 + 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hsq2 : (‖ZI χ x‖ + (2 * Cx * L ^ 2 + 2)) ^ 2 ≤
            2 * ‖ZI χ x‖ ^ 2 + 2 * (2 * Cx * L ^ 2 + 2) ^ 2 := by
          nlinarith only [sq_nonneg (‖ZI χ x‖ - (2 * Cx * L ^ 2 + 2))]
        dsimp only [Fχ]
        exact hsq.trans hsq2
      have hintF : IntervalIntegrable Fχ volume (100 * d) (Y - h) := by
        exact intervalIntegrable_shortSum_sq489b χ Y h (100 * d) (Y - h)
      have hintZI : IntervalIntegrable (fun x : ℝ => ‖ZI χ x‖ ^ 2) volume (100 * d) (Y - h) :=
        intervalIntegrable_zeroInc489b χ (Z χ) hh0 (by linarith only [hdpos] : (0 : ℝ) < 100 * d) (by linarith only [hdhY])
      have hintG : IntervalIntegrable (fun x : ℝ => 2 * ‖ZI χ x‖ ^ 2 + 2 * (2 * Cx * L ^ 2 + 2) ^ 2)
          volume (100 * d) (Y - h) := (hintZI.const_mul 2).add intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hdhY] : 100 * d ≤ Y - h)
        hintF hintG hpt
      have hGint : (∫ x in (100 * d)..(Y - h), (2 * ‖ZI χ x‖ ^ 2 + 2 * (2 * Cx * L ^ 2 + 2) ^ 2))
          = 2 * (∫ x in (100 * d)..(Y - h), ‖ZI χ x‖ ^ 2) +
            (2 * (2 * Cx * L ^ 2 + 2) ^ 2) * ((Y - h) - 100 * d) := by
        rw [intervalIntegral.integral_add (hintZI.const_mul 2) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hIntsub : (∫ x in (100 * d)..(Y - h), ‖ZI χ x‖ ^ 2) ≤
          ∫ x in (100 * d)..Y, ‖ZI χ x‖ ^ 2 := by
        have h1 : IntervalIntegrable (fun x : ℝ => ‖ZI χ x‖ ^ 2) volume (100 * d) Y :=
          intervalIntegrable_zeroInc489b χ (Z χ) hh0 (by linarith only [hdpos] : (0 : ℝ) < 100 * d) (by linarith only [h100d.le])
        exact intervalIntegral.integral_mono_interval (a := 100 * d) (b := Y - h)
          (c := 100 * d) (d := Y) le_rfl (by linarith only [hdhY]) (by linarith only [hh0])
          (Filter.Eventually.of_forall (fun x => sq_nonneg _)) h1
      have hlen : (Y - h) - 100 * d ≤ Y := by linarith only [hdpos, hh0]
      have hcoef : 0 ≤ 2 * (2 * Cx * L ^ 2 + 2) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hIntsub (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_left hlen hcoef
      have h2' : (2 * (2 * Cx * L ^ 2 + 2) ^ 2) * ((Y - h) - 100 * d) ≤
          2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2 := by
        nlinarith only [h2]
      calc (∫ x in (100 * d)..(Y - h), Fχ x)
          ≤ ∫ x in (100 * d)..(Y - h), (2 * ‖ZI χ x‖ ^ 2 + 2 * (2 * Cx * L ^ 2 + 2) ^ 2) := hmono
        _ = 2 * (∫ x in (100 * d)..(Y - h), ‖ZI χ x‖ ^ 2) +
              (2 * (2 * Cx * L ^ 2 + 2) ^ 2) * ((Y - h) - 100 * d) := hGint
        _ ≤ 2 * (∫ x in (100 * d)..Y, ‖ZI χ x‖ ^ 2) +
              2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2 := by
            linarith only [h1, h2']
    have hmidIcc : (∫ x in (100 * d)..Y, ‖ZI χ x‖ ^ 2) =
        ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2 :=
      (setIntegral_Icc_eq489b (fun x => ‖ZI χ x‖ ^ 2) h100d.le).symm
    have hcalc := hsplit
    rw [hcalc]
    calc (∫ x in (-h)..(100 * d), Fχ x) + (∫ x in (100 * d)..(Y - h), Fχ x) +
          (∫ x in (Y - h)..Y, Fχ x)
        ≤ 404 * d ^ 3 * L ^ 2 +
            (2 * (∫ x in (100 * d)..Y, ‖ZI χ x‖ ^ 2) + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
            4 * d ^ 3 * L ^ 2 := by linarith only [hlow, hmid, hnear]
      _ ≤ 500 * d ^ 3 * L ^ 2 + 2 * (∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2) +
            2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2 := by
          rw [hmidIcc]
          have hx0 : 0 ≤ d ^ 3 * L ^ 2 := mul_nonneg (pow_nonneg hdpos.le 3) (sq_nonneg L)
          nlinarith only [hx0]
  have hsum_good : (∑ χ ∈ good, (∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2))
      ≤ good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
        2 * (∑ χ ∈ good, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2) := by
    calc (∑ χ ∈ good, (∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2))
        ≤ ∑ χ ∈ good, (500 * d ^ 3 * L ^ 2 + 2 * (∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2) +
            2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) :=
          Finset.sum_le_sum (fun χ hχ => hIχ_bound χ hχ)
      _ = good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
            2 * (∑ χ ∈ good, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
          try ring
  have hZI_sum_eq : (∑ χ ∈ good, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2)
      = ∑ χ : DirichletCharacter ℂ q, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ good) ?_
    intro χ _ hχ
    have hZempty : Z χ = ∅ := by
      rw [hZdef]
      simp only [dif_neg hχ]
    have hzero : ∀ x, ‖ZI χ x‖ ^ 2 = 0 := by
      intro x
      dsimp only [ZI]
      rw [hZempty]
      simp
    have hfun : (fun x : ℝ => ‖ZI χ x‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext x; exact hzero x
    rw [hfun]
    simp only [integral_zero]
  have hZI_eq : (∑ χ : DirichletCharacter ℂ q, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2)
      = ∫ x in Set.Icc (100 * d) Y, ∑ χ : DirichletCharacter ℂ q, ‖ZI χ x‖ ^ 2 := by
    have hint : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        Integrable (fun x : ℝ => ‖ZI χ x‖ ^ 2) (volume.restrict (Set.Icc (100 * d) Y)) := by
      intro χ _
      have hI : IntegrableOn (fun x : ℝ => ‖ZI χ x‖ ^ 2) (Set.Icc (100 * d) Y) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume)
          (f := fun x : ℝ => ‖ZI χ x‖ ^ 2) h100d.le).mp
          (intervalIntegrable_zeroInc489b χ (Z χ) hh0 (by linarith only [hdpos] : (0 : ℝ) < 100 * d)
            (by linarith only [h100d.le]))
      exact hI
    have h := MeasureTheory.integral_finsetSum (μ := volume.restrict (Set.Icc (100 * d) Y))
      (Finset.univ : Finset (DirichletCharacter ℂ q))
      (fun χ _ => hint χ (Finset.mem_univ χ))
    exact h.symm
  have hZI_le : (∑ χ ∈ good, ∫ x in Set.Icc (100 * d) Y, ‖ZI χ x‖ ^ 2)
      ≤ Cz * Y * (Real.log N) ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2) := by
    rw [hZI_sum_eq, hZI_eq]
    exact hglob_bound
  have hsum_bound : (∑ χ ∈ good, ∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2)
      ≤ good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
        2 * (Cz * Y * (Real.log N) ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2)) := by
    refine hsum_good.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hZI_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h2]
  have hGE_eq : goodEnergy q N Y Hw B = (q : ℝ) / Nat.totient q *
      ∑ χ ∈ good, ∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖characterSum χ Y t‖ ^ 2 := rfl
  have hqphi_nonneg : 0 ≤ (q : ℝ) / Nat.totient q := div_nonneg hqpos.le (Nat.cast_nonneg (Nat.totient q))
  have hEχ : ∀ χ ∈ good,
      (∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)), ‖characterSum χ Y t‖ ^ 2) ≤
        CG / d ^ 2 * (∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2) := by
    intro χ hχ
    have hg := hgall q (by omega : 0 < q) χ Y Q hYpos hQpos
    exact hg
  have hsumE_le : (∑ χ ∈ good, ∫ t in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖characterSum χ Y t‖ ^ 2)
      ≤ CG / d ^ 2 * (∑ χ ∈ good, ∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun χ hχ => hEχ χ hχ)
  have hGE_le : goodEnergy q N Y Hw B ≤ (q : ℝ) / Nat.totient q *
      (CG / d ^ 2 * (∑ χ ∈ good, ∫ x in Set.Icc (-h) Y, ‖shortCharacterSum χ Y x h‖ ^ 2)) := by
    rw [hGE_eq]
    exact mul_le_mul_of_nonneg_left hsumE_le hqphi_nonneg
  have hGE_le2 : goodEnergy q N Y Hw B ≤
      (q : ℝ) / Nat.totient q * (CG / d ^ 2 *
        (good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
          2 * (Cz * Y * (Real.log N) ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2)))) := by
    refine hGE_le.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ hqphi_nonneg
    apply mul_le_mul_of_nonneg_left hsum_bound (div_nonneg hCGpos.le (sq_nonneg d))
  let R : ℝ := Y / L ^ (2 * A + 3)
  let K2 : ℝ := (2 * Cx * L ^ 2 + 2) ^ 2
  let P1 : ℝ := (q : ℝ) / Nat.totient q * (CG / d ^ 2) *
    (good.card * (500 * d ^ 3 * L ^ 2))
  let P2 : ℝ := (q : ℝ) / Nat.totient q * (CG / d ^ 2) *
    (good.card * (2 * Y * K2))
  let P3 : ℝ := (q : ℝ) / Nat.totient q * (CG / d ^ 2) *
    (2 * (Cz * Y * L ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2)))
  have hφpos : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcard := card_good_le_totient489b (q := q) (N := N) (Y := Y) (B := B)
  have hcomb : (q : ℝ) / Nat.totient q * (good.card : ℝ) ≤ (q : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hφpos]
    exact mul_le_mul_of_nonneg_left hcard hqpos.le
  have hLrw : L = Real.log N := rfl
  have hP1 : P1 ≤ (CG / 2000) * R := by
    have hqd : (q : ℝ) * d ≤ Q ^ 3 := by
      dsimp only [d]
      have : (q : ℝ) * ((q : ℝ) * Q) = (q : ℝ) ^ 2 * Q := by ring
      rw [this]
      have hq2 : (q : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hqpos.le hqQ' 2
      exact mul_le_mul_of_nonneg_right hq2 hQpos.le
    have hQ3bound : Q ^ 3 * L ^ 2 ≤ Y / (10 ^ 6 * L ^ (2 * A + 3)) := by
      have hLpow : L ^ (2 : ℝ) * L ^ (2 * A + 3) = L ^ (2 * A + 5) := by
        rw [← Real.rpow_add hLpos]; congr 1 <;> try ring
      have hL2eq : L ^ (2 : ℝ) = L ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hQ3' : (10 : ℝ) ^ 6 * Q ^ 3 * L ^ (2 * A + 5) ≤ Y := by
        exact hQ3
      have hdenpos : 0 < 10 ^ 6 * L ^ (2 * A + 3) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _)
      rw [le_div_iff₀ hdenpos]
      calc Q ^ 3 * L ^ 2 * (10 ^ 6 * L ^ (2 * A + 3))
          = 10 ^ 6 * Q ^ 3 * (L ^ (2 : ℝ) * L ^ (2 * A + 3)) := by rw [← hL2eq] <;> try ring
        _ = 10 ^ 6 * Q ^ 3 * L ^ (2 * A + 5) := by rw [hLpow]
        _ ≤ Y := hQ3'
    calc P1 = 500 * CG * ((q : ℝ) / Nat.totient q * (good.card : ℝ)) * d * L ^ 2 := by
          dsimp only [P1]; exact P1_alg489b q CG d L (good.card : ℝ) hdpos.ne' hφpos.ne' 
      _ ≤ 500 * CG * (q : ℝ) * d * L ^ 2 := by
          have hprod : 500 * CG * ((q : ℝ) / Nat.totient q * (good.card : ℝ)) ≤
              500 * CG * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 500) hCGpos.le)
          have h1 : 500 * CG * ((q : ℝ) / Nat.totient q * (good.card : ℝ)) * d ≤
              500 * CG * (q : ℝ) * d := mul_le_mul_of_nonneg_right hprod hdpos.le
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      _ ≤ 500 * CG * Q ^ 3 * L ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hqd (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 500) hCGpos.le) (sq_nonneg L))
          nlinarith only [h1]
      _ ≤ 500 * CG * (Y / (10 ^ 6 * L ^ (2 * A + 3))) := by
          have h1 := mul_le_mul_of_nonneg_left hQ3bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 500) hCGpos.le)
          nlinarith only [h1]
      _ = (CG / 2000) * R := by
          dsimp [R]
          exact P1last_alg489b CG Y L A (Real.rpow_pos_of_pos hLpos _).ne' 
  have hratio : L ^ 4 / Q ^ 2 ≤ 1 / L ^ (2 * A + 3) := by
    have hQ2geL : L ^ (2 * A + 7) ≤ Q ^ 2 := hlog2Q
    have hQ2pos : 0 < Q ^ 2 := pow_pos hQpos 2
    have hLpowpos : 0 < L ^ (2 * A + 7) := Real.rpow_pos_of_pos hLpos _
    have h1 : 1 / Q ^ 2 ≤ 1 / L ^ (2 * A + 7) :=
      one_div_le_one_div_of_le hLpowpos hQ2geL
    have h2 : L ^ 4 * (1 / L ^ (2 * A + 7)) = 1 / L ^ (2 * A + 3) := by
      have h4 : L ^ 4 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h4, one_div, ← Real.rpow_neg hLpos.le (2 * A + 7),
        one_div, ← Real.rpow_neg hLpos.le (2 * A + 3), ← Real.rpow_add hLpos]
      congr 1; ring
    calc L ^ 4 / Q ^ 2 = L ^ 4 * (1 / Q ^ 2) := by ring
      _ ≤ L ^ 4 * (1 / L ^ (2 * A + 7)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hLpos.le 4)
      _ = 1 / L ^ (2 * A + 3) := h2
  have hK2le : K2 ≤ 4 * (Cx + 2) ^ 2 * L ^ 4 := by
    dsimp only [K2]
    have hL2ge1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    have h1 : 2 * Cx * L ^ 2 + 2 ≤ 2 * (Cx + 2) * L ^ 2 := by
      nlinarith only [hCxpos, hL2ge1]
    calc (2 * Cx * L ^ 2 + 2) ^ 2 ≤ (2 * (Cx + 2) * L ^ 2) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCxpos.le) (sq_nonneg L)) (by norm_num : (0 : ℝ) ≤ 2)) h1 2
      _ = 4 * (Cx + 2) ^ 2 * L ^ 4 := by ring
  have hP2 : P2 ≤ (8 * CG * (Cx + 2) ^ 2) * R := by
    calc P2 = 2 * CG * Y * K2 * ((q : ℝ) / Nat.totient q * (good.card : ℝ)) / d ^ 2 := by
          dsimp only [P2]; exact P2_alg489b q CG Y K2 d (good.card : ℝ) hdpos.ne' hφpos.ne' 
      _ ≤ 2 * CG * Y * K2 * (q : ℝ) / d ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg d)
          exact mul_le_mul_of_nonneg_left hcomb (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCGpos.le) hYpos.le) (sq_nonneg _))
      _ = 2 * CG * Y * K2 / ((q : ℝ) * Q ^ 2) := by
          dsimp only [d]; exact P2d_alg489b (q : ℝ) Q CG Y K2 hqpos.ne' hQpos.ne' 
      _ ≤ 2 * CG * Y * K2 / Q ^ 2 := by
          have hq1Q2 : Q ^ 2 ≤ (q : ℝ) * Q ^ 2 := by
            have := mul_le_mul_of_nonneg_right hq1R (sq_nonneg Q)
            simpa only [one_mul] using this
          exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCGpos.le) hYpos.le) (sq_nonneg _))
            (pow_pos hQpos 2) hq1Q2
      _ ≤ 2 * CG * Y * (4 * (Cx + 2) ^ 2 * L ^ 4) / Q ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg Q)
          exact mul_le_mul_of_nonneg_left hK2le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCGpos.le) hYpos.le)
      _ = (8 * CG * (Cx + 2) ^ 2) * (Y * (L ^ 4 / Q ^ 2)) := by ring
      _ ≤ (8 * CG * (Cx + 2) ^ 2) * (Y * (1 / L ^ (2 * A + 3))) := by
          have h1 : Y * (L ^ 4 / Q ^ 2) ≤ Y * (1 / L ^ (2 * A + 3)) :=
            mul_le_mul_of_nonneg_left hratio hYpos.le
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCGpos.le) (sq_nonneg (Cx + 2)))
      _ = (8 * CG * (Cx + 2) ^ 2) * R := by
          dsimp [R] <;> try ring
  have hP3 : P3 ≤ (4 * CG * Cz * H1 * Real.exp 24) * R := by
    have hqphi : (q : ℝ) / Nat.totient q ≤ 2 * Real.exp 24 * L ^ 2 := by
      have := q_div_totient_le489b hq1 hqN hL1
      exact this
    calc P3 = 2 * CG * Cz * H1 * ((q : ℝ) / Nat.totient q) * Y *
          (L ^ (-(2 * A + 8)) * L ^ 3) := by
          dsimp only [P3]; exact P3_alg489b q CG Cz H1 Y L d A hdpos.ne' hφpos.ne' 
      _ ≤ 2 * CG * Cz * H1 * (2 * Real.exp 24 * L ^ 2) * Y *
          (L ^ (-(2 * A + 8)) * L ^ 3) := by
          have hcoefpos : 0 ≤ 2 * CG * Cz * H1 * Y * (L ^ (-(2 * A + 8)) * L ^ 3) := by
            have hA : 0 ≤ 2 * CG * Cz * H1 * Y :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCGpos.le) hCzpos.le) hH1pos.le) hYpos.le
            have hB : 0 ≤ L ^ (-(2 * A + 8)) * L ^ 3 :=
              mul_nonneg (Real.rpow_nonneg hLpos.le _) (pow_nonneg hLpos.le 3)
            exact mul_nonneg hA hB
          calc 2 * CG * Cz * H1 * ((q : ℝ) / Nat.totient q) * Y *
                (L ^ (-(2 * A + 8)) * L ^ 3)
              = (2 * CG * Cz * H1 * Y * (L ^ (-(2 * A + 8)) * L ^ 3)) *
                  ((q : ℝ) / Nat.totient q) := by ring
            _ ≤ (2 * CG * Cz * H1 * Y * (L ^ (-(2 * A + 8)) * L ^ 3)) *
                  (2 * Real.exp 24 * L ^ 2) :=
                  mul_le_mul_of_nonneg_left hqphi hcoefpos
            _ = 2 * CG * Cz * H1 * (2 * Real.exp 24 * L ^ 2) * Y *
                  (L ^ (-(2 * A + 8)) * L ^ 3) := by ring
      _ = 4 * CG * Cz * H1 * Real.exp 24 * (Y * (L ^ 2 * (L ^ (-(2 * A + 8)) * L ^ 3))) := by
          try ring
      _ = 4 * CG * Cz * H1 * Real.exp 24 * (Y * L ^ (-(2 * A + 3))) := by
          congr 1
          have h2 : L ^ 2 = L ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h3 : L ^ 3 = L ^ (3 : ℝ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h2, h3]
          rw [show L ^ (2 : ℝ) * (L ^ (-(2 * A + 8)) * L ^ (3 : ℝ))
              = L ^ (2 : ℝ) * L ^ (-(2 * A + 8)) * L ^ (3 : ℝ) by ring]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
          congr 1 <;> try ring
      _ = (4 * CG * Cz * H1 * Real.exp 24) * R := by
          dsimp [R]
          have hLp : L ^ (-(2 * A + 3)) = 1 / L ^ (2 * A + 3) := by
            rw [one_div, ← Real.rpow_neg hLpos.le]
          rw [hLp] <;> try ring
  have hbound_terms : (q : ℝ) / Nat.totient q * (CG / d ^ 2 *
        (good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * K2) +
          2 * (Cz * Y * L ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2))))
      = P1 + P2 + P3 := by
    dsimp only [P1, P2, P3] <;> try ring
  have hCfdef : Cf = CG / 2000 + 8 * CG * (Cx + 2) ^ 2 +
      4 * CG * Cz * H1 * Real.exp 24 + 1 := rfl
  have hPsum : P1 + P2 + P3 ≤ Cf * R := by
    have hsum := add_le_add (add_le_add hP1 hP2) hP3
    have hcoef : CG / 2000 + 8 * CG * (Cx + 2) ^ 2 + 4 * CG * Cz * H1 * Real.exp 24 ≤ Cf := by
      rw [hCfdef]; linarith only []
    have hR0 : 0 ≤ R := by
      dsimp only [R]
      exact div_nonneg hYpos.le (Real.rpow_nonneg hLpos.le _)
    calc P1 + P2 + P3 ≤ (CG / 2000 + 8 * CG * (Cx + 2) ^ 2 +
          4 * CG * Cz * H1 * Real.exp 24) * R := by
          refine hsum.trans (le_of_eq ?_)
          ring
      _ ≤ Cf * R := mul_le_mul_of_nonneg_right hcoef hR0
  have hL20U : 0 ≤ L ^ (20 : ℕ) * U := mul_nonneg (pow_nonneg hLpos.le 20) hU0
  have hRle : R ≤ L ^ (20 : ℕ) * U + R := by linarith only [hL20U]
  calc goodEnergy q N Y Hw B
      ≤ (q : ℝ) / Nat.totient q * (CG / d ^ 2 *
          (good.card * (500 * d ^ 3 * L ^ 2 + 2 * Y * (2 * Cx * L ^ 2 + 2) ^ 2) +
            2 * (Cz * Y * (Real.log N) ^ (-(2 * A + 8)) * (H1 * L ^ 3 * d ^ 2)))) := hGE_le2
    _ = P1 + P2 + P3 := by
        exact hbound_terms
    _ ≤ Cf * R := hPsum
    _ ≤ Cf * (L ^ (20 : ℕ) * U + R) := mul_le_mul_of_nonneg_left hRle hCfpos.le
    _ = Cf * (Real.log N ^ (20 : ℕ) * U +
          localization N η / Real.log N ^ (2 * A + 3)) := by
        dsimp only [R, Y, L]

/-- LEAF. Pages 47 and 48 displays 21 to 26: the short character energy
reduction before the final logarithmic parameter choice. U bounds each
value of the last supremum in display 26. CONDITIONAL ON the cited inputs.
The explicit formula to zero sum step remains inside this leaf. The
variable window reduction is a separate input from display 24. -/
theorem good_character_envelope
    (hdensity : FixedModulusDensity) (hgallagher : CharacterGallagher)
    (hexplicit : CharacterExplicitFormula) (hdyadic : DyadicCharacterReduction) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η A : ℝ, 0 < η → η < η₀ → 0 < A →
    ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ U : ℝ, 0 ≤ U →
      (∀ σ : ℝ, 1 / 2 ≤ σ →
        σ ≤ 1 - 2 * arcExponent η A * Real.log (Real.log N) / Real.log N →
        localization N η ^ (1 - η / 3 * (1 - σ)) ≤ U) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ fareyOrder (windowLength N η) →
        goodEnergy q N (localization N η) (windowLength N η) (arcExponent η A) ≤
          C * (Real.log N ^ (20 : ℕ) * U +
            localization N η / Real.log N ^ (2 * A + 3)) := by
  exact good_character_envelope_core489b hdensity hgallagher hexplicit hdyadic

#print axioms fareyOrder
#print axioms puncturedEnvelope
#print axioms principalArcMass
#print axioms remainderArcMass
#print axioms goodCharacters
#print axioms goodEnergy
#print axioms farey_local_reduction
#print axioms principal_arc_bound
#print axioms remainder_to_good
#print axioms good_character_envelope
end
end LeanLab.Languasco2004.Decomp489b

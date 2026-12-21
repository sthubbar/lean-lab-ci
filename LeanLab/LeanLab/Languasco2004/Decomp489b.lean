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
            localization N η / Real.log N ^ (2 * A + 3)) := by sorry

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

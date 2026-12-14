/-
Fourth level split, part two, closing the INTEGRAL kernel of the partial summation of J. Wu, Quart. J. Math. Oxford 44
(1993), 109 to 128, page 111, passage from display 1.5 to display 1.7. ROUTE BURST burst-20261210, session S2, target
Cai2002, branch claude/Cai2002-S2-b1210-p2, stacked on claude/Cai2002-S2-b1210, which is stacked on
claude/Cai2002-S4-01-p5.

`wuSumBound_integral_of_triv` proves `leaf_split118_wu_theta_integral_kernel` from `WuSumBound wuThetaH`, the trivial
bound `wu_theta_trivial_sum` of `Split118WuWeight.lean`, and two integrability facts, both proved here:
`wu_theta_integrand_integrable` from the Abel summation of `Split118WuPartial.lean`, and `wu_theta_integrable_t` from
the monotonicity of the prime weighted sum in z. The proof expands the weight 1 / ((z + t) log^2 ((z + t) / l)) by
`wu_weight_expand_sq_abs`, bounds the integral of the absolute value by the choice lemma
`wu_sum_integral_le_of_choice`, and pays the t range of length at most x^theta against the weight at most 2 / x.
With the log weight kernel of the previous file, `wu_theta_imp_thm2_bdd_proved` is the exact statement of
`leaf_split118_wu_theta_imp_thm2_bdd`, proved outright: both MEDIUM LEAFs of `Split118WuPartial.lean` are closed.

Definition added, for the reviewer: `wuFint`. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuWeight

open Filter Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002

/-- The prime weighted sum `wuWSum` is monotone in z for a nonnegative weight. -/
theorem wuWSum_mono_of_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (q a l : ℕ) {z z' : ℝ}
    (hzz : z ≤ z') : wuWSum w z q a l ≤ wuWSum w z' q a l := by
  unfold wuWSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hw n)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨lt_of_lt_of_le hn.1 (Nat.succ_le_succ (Nat.floor_le_floor hzz)),
    le_trans hn.2.1 hzz, hn.2.2⟩

/-- `t` goes to `wuThetaH z t q a l` is interval integrable: a monotone step function minus a linear one. -/
theorem wu_theta_integrable_t (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => wuThetaH z t q a l) MeasureTheory.volume 0 h := by
  have hw : ∀ n : ℕ, 0 ≤ (if n.Prime then Real.log n else 0) := fun n => by
    split_ifs
    · exact Real.log_natCast_nonneg n
    · exact le_rfl
  have hmono : Monotone (fun t : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l) :=
    fun s t hst => wuWSum_mono_of_nonneg _ hw q a l (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) (z + t) q a l)
      MeasureTheory.volume 0 h := hmono.intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ => (t / l) / (q.totient : ℝ)) MeasureTheory.volume 0 h :=
    (by fun_prop : Continuous (fun t : ℝ => (t / l) / (q.totient : ℝ))).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ =>
      wuWSum (fun n => if n.Prime then Real.log n else 0) z q a l) MeasureTheory.volume 0 h :=
    intervalIntegrable_const
  have h3 := (h1.sub h0).sub h2
  exact h3

/-- The integrand of the integral term of the partial summation is interval integrable, from the Abel summation
`wu_prime_abel_sum` and the main term weight `wu_main_integrable`. -/
theorem wu_theta_integrand_integrable (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l)
    (hlz : (l : ℝ) < z) :
    IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
      MeasureTheory.volume 0 h := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hint, -⟩ := wu_prime_abel_sum z h q a l hh hl hlz
  have hmint := wu_main_integrable z h l hl0 hlz hh
  have h3 := hint.sub (hmint.const_mul (1 / (q.totient : ℝ)))
  refine h3.congr ?_
  intro t _
  simp only []
  unfold wuThetaH
  ring

/-- Integral-term helper: the continuous weight expansion at a fixed point, for the weight
`1 / (z0 log^2 (z0 / l))` with `z0` within a factor 2 of `x`. -/
theorem wu_int_pointwise (S : Finset ℕ) (g F : ℕ → ℝ) (G : ℕ → ℕ → ℝ) (x z0 u : ℝ) (m : ℕ)
    (hx : 0 < x) (hu : 2 * Real.log 2 ≤ u)
    (hg : ∀ l ∈ S, |g l| ≤ 1)
    (hG : ∀ k, ∀ l ∈ S, G k l = g l * (u / Real.log (x / l)) ^ (k + 2))
    (hS : ∀ l ∈ S, 1 ≤ l ∧ u ≤ Real.log (x / l))
    (hz0 : x / 2 ≤ z0 ∧ z0 ≤ 2 * x) :
    |∑ l ∈ S, g l * (F l / (z0 * Real.log (z0 / l) ^ 2))| ≤
      (2 / x) * (∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
          |∑ l ∈ S, G k l * F l| +
        (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) * ∑ l ∈ S, |F l|) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : 0 < u := by linarith
  have hz0pos : 0 < z0 := by linarith [hz0.1]
  set c := Real.log (z0 / x) with hc
  have hcabs : |c| ≤ Real.log 2 := by
    rw [abs_le]; constructor
    · have : Real.log (1/2) ≤ Real.log (z0 / x) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hx]; linarith [hz0.1])
      rw [one_div, Real.log_inv] at this; linarith
    · exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hx]; linarith [hz0.2])
  have hLpos : ∀ l ∈ S, 0 < Real.log (x / l) := fun l hl => lt_of_lt_of_le hu0 (hS l hl).2
  have hlogeq : ∀ l ∈ S, Real.log (z0 / l) = Real.log (x / l) + c := by
    intro l hl
    have hl1 : (0:ℝ) < l := by exact_mod_cast (hS l hl).1
    rw [hc, Real.log_div hz0pos.ne' hl1.ne', Real.log_div hz0pos.ne' hx.ne',
      Real.log_div hx.ne' hl1.ne']; ring
  have hrew : ∑ l ∈ S, g l * (F l / (z0 * Real.log (z0 / l) ^ 2)) =
      (1 / z0) * ∑ l ∈ S, g l * (F l / (Real.log (x / l) + c) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [hlogeq l hl]
    generalize Real.log (x / l) + c = D
    ring
  have hexp := wu_weight_expand_sq_abs S g F (fun l => Real.log (x / l)) c m hLpos
    (fun l hl => lt_of_le_of_lt hcabs (lt_of_lt_of_le (by linarith) (hS l hl).2))
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / z0)]
  have h1z : 1 / z0 ≤ 2 / x := by rw [div_le_div_iff₀ hz0pos hx]; linarith [hz0.1]
  refine mul_le_mul h1z (hexp.trans ?_) (abs_nonneg _) (by positivity)
  refine add_le_add (Finset.sum_le_sum (fun k hk => ?_)) ?_
  · have hsum : ∑ l ∈ S, (g l / Real.log (x / l) ^ (k + 2)) * F l =
        (1 / u ^ (k + 2)) * ∑ l ∈ S, G k l * F l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [hG k l hl, div_pow]
      have := (hLpos l hl).ne'
      field_simp
    rw [hsum, abs_mul, abs_of_pos (by positivity : 0 < 1 / u ^ (k + 2))]
    have hck : |c| ^ k ≤ (Real.log 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) hcabs k
    have e : ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) * |∑ l ∈ S, G k l * F l| =
        ((k : ℝ) + 1) * (Real.log 2) ^ k * (1 / u ^ (k + 2) * |∑ l ∈ S, G k l * F l|) := by ring
    rw [e]
    gcongr
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hL := (hS l hl).2
    have hLp := hLpos l hl
    have h_d : u / 2 ≤ Real.log (x / l) - |c| := by linarith
    have hP : 2 * ((m : ℝ) + 1) * (|c| / Real.log (x / l)) ^ m / (Real.log (x / l) - |c|) ^ 2 ≤
        2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2 := by
      gcongr
    calc |g l| * |F l| * (2 * ((m : ℝ) + 1) * (|c| / Real.log (x / l)) ^ m / (Real.log (x / l) - |c|) ^ 2)
        ≤ 1 * |F l| * (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) := by
          have := hg l hl
          gcongr
      _ = _ := by ring

theorem wu_int_logbound (x ε θ : ℝ) (l : ℕ) (hx : 1 ≤ x) (hθ : θ ≤ 1)
    (hl : l ∈ Finset.Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊) (hε : 0 < ε) :
    ε * Real.log x ≤ Real.log (x / l) := by
  rw [Finset.mem_Icc] at hl
  have hx0 : 0 < x := by linarith
  have hl1 : (0:ℝ) < l := by exact_mod_cast hl.1
  have hlx : (l:ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    (Nat.le_floor_iff (by positivity)).1 hl.2
  have h1 : Real.log l ≤ ((5 * θ - 3) / 2 - ε) * Real.log x := by
    have := Real.log_le_log hl1 hlx
    rwa [Real.log_rpow hx0] at this
  rw [Real.log_div hx0.ne' hl1.ne']
  have h2 : 0 ≤ (1 - (5 * θ - 3) / 2) * Real.log x :=
    mul_nonneg (by linarith) (Real.log_nonneg hx)
  nlinarith

/-- Integrand of the dominating function in the integral term. -/
def wuFint (N : ℕ) (G : ℕ → ℕ → ℝ) (u : ℝ) (m : ℕ) (z : ℝ) (q a : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
      |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), G k l * wuThetaH z t q a l| +
    (2 * ((m : ℝ) + 1) * (Real.log 2 / u) ^ m / (u / 2) ^ 2) *
      ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), |wuThetaH z t q a l|

theorem wu_int_Fint_nonneg (N : ℕ) (G : ℕ → ℕ → ℝ) (u : ℝ) (m : ℕ) (z : ℝ) (q a : ℕ) (t : ℝ)
    (hu : 0 < u) : 0 ≤ wuFint N G u m z q a t := by
  unfold wuFint
  positivity

theorem wu_int_isum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext t
  simp [Finset.sum_apply]

theorem wu_int_Fint_integrable
    (hI4 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h)
    (N : ℕ) (G : ℕ → ℕ → ℝ) (u : ℝ) (m : ℕ) (z h : ℝ) (q a : ℕ) (hh : 0 ≤ h) :
    IntervalIntegrable (fun t => wuFint N G u m z q a t) volume 0 h := by
  have hθ : ∀ l, IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h :=
    fun l => hI4 z h q a l hh
  unfold wuFint
  refine IntervalIntegrable.add ?_ ?_
  · refine wu_int_isum (range m) _ _ _ (fun k hk => ?_)
    refine IntervalIntegrable.const_mul ?_ _
    refine IntervalIntegrable.abs ?_
    exact wu_int_isum _ _ _ _ (fun l hl => (hθ l).const_mul _)
  · refine IntervalIntegrable.const_mul ?_ _
    exact wu_int_isum _ _ _ _ (fun l hl => (hθ l).abs)

/-- Per-`q` bound: the sum over `l` of the integrals is bounded by `2 / x` times the integral of
the dominating function. -/
theorem wu_int_perq
    (hI3 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
      IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
        volume 0 h)
    (hI4 : ∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h)
    (N : ℕ) (G : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (x u : ℝ) (m : ℕ) (z h : ℝ) (q a : ℕ)
    (hx : 0 < x) (hu : 2 * Real.log 2 ≤ u)
    (hg : ∀ l, |g l| ≤ 1)
    (hG : ∀ k, ∀ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
      G k l = g l * (u / Real.log (x / l)) ^ (k + 2))
    (hS : ∀ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), 1 ≤ l ∧ u ≤ Real.log (x / l))
    (hz : x / 2 < z ∧ z ≤ x) (hh : 0 ≤ h ∧ h ≤ x) :
    |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        g l * ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)| ≤
      (2 / x) * ∫ t in (0 : ℝ)..h, wuFint N G u m z q a t := by
  set S := (Icc 1 N).filter (fun l => l.Coprime q) with hSdef
  have hu0 : 0 < u := by linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hlz : ∀ l ∈ S, (l : ℝ) < z := by
    intro l hl
    have h1 := (hS l hl).2
    have hl1 : (0 : ℝ) < l := by exact_mod_cast (hS l hl).1
    have h4 : Real.log 4 ≤ Real.log (x / l) := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have h5 : (4 : ℝ) ≤ x / l := (Real.log_le_log_iff (by norm_num) (by positivity)).1 h4
    rw [le_div_iff₀ hl1] at h5
    linarith [hz.1]
  have hint1 : ∀ l ∈ S, IntervalIntegrable
      (fun t => g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))) volume 0 h :=
    fun l hl => (hI3 z h q a l hh.1 (hS l hl).1 (hlz l hl)).const_mul (g l)
  have hsumint : IntervalIntegrable (fun t => ∑ l ∈ S,
      g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))) volume 0 h :=
    wu_int_isum S _ _ _ hint1
  have step1 : ∑ l ∈ S, g l * ∫ t in (0 : ℝ)..h,
        wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2) =
      ∫ t in (0 : ℝ)..h, ∑ l ∈ S,
        g l * (wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
    rw [intervalIntegral.integral_finset_sum hint1]
    exact Finset.sum_congr rfl fun l hl => (intervalIntegral.integral_const_mul _ _).symm
  rw [step1]
  refine (intervalIntegral.abs_integral_le_integral_abs hh.1).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hh.1 hsumint.abs
    ((wu_int_Fint_integrable hI4 N G u m z h q a hh.1).const_mul _) ?_
  intro t ht
  have := wu_int_pointwise S g (fun l => wuThetaH z t q a l) G x (z + t) u m hx hu
    (fun l _ => hg l) hG hS ⟨by linarith [hz.1, ht.1], by linarith [hz.2, ht.2, hh.2]⟩
  exact this

theorem wu_int_beta_le (ε L A : ℝ) (n : ℕ) (hε : 0 < ε) (hL : 1 ≤ L) (hA : A ≤ n) :
    (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / (ε * L)) ^ (n + 4) / ((ε * L) / 2) ^ 2) * L ^ 3
      ≤ (8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2) / L ^ A := by
  have hL0 : 0 < L := by linarith
  have key : (2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / (ε * L)) ^ (n + 4) / ((ε * L) / 2) ^ 2) * L ^ 3
      = (8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2) / L ^ (n + 3) := by
    rw [div_pow, div_pow, mul_pow, div_pow, mul_pow]
    field_simp
    ring
  rw [key]
  have hC : 0 ≤ 8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2 := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  refine div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hL0 A) ?_
  have : L ^ A ≤ L ^ (((n + 3 : ℕ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  rwa [Real.rpow_natCast] at this

theorem wu_int_alpha_le (ε L : ℝ) (m : ℕ) (hε : 0 < ε) (hL : 1 ≤ L) :
    ∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / (ε * L) ^ (k + 2) ≤
      ∑ k ∈ range m, ((k : ℝ) + 1) * (Real.log 2) ^ k / ε ^ (k + 2) := by
  refine Finset.sum_le_sum (fun k hk => ?_)
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : ε ^ (k + 2) ≤ (ε * L) ^ (k + 2) :=
    pow_le_pow_left₀ hε.le (by nlinarith) _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- Final arithmetic of the integral term: constants collected. -/
theorem wu_int_final (x P D L sα β C1 C2 K K1 : ℝ) (hx : 0 < x) (hP : 0 ≤ P) (hPx : P ≤ x)
    (hD : 0 < D) (hsα : sα ≤ C1) (hβL : β * L ^ 3 ≤ C2 / D) (hK : 0 ≤ K) (hK1 : 0 ≤ K1)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    (2 / x) * (P * (sα * (K * P / D) + β * (K1 * P * L ^ 3))) ≤
      (2 * (C1 * K + C2 * K1) + 1) * P / D := by
  have h1 : sα * (K * P / D) ≤ C1 * (K * P / D) :=
    mul_le_mul_of_nonneg_right hsα (by positivity)
  have h2 : β * (K1 * P * L ^ 3) ≤ C2 / D * (K1 * P) := by
    calc β * (K1 * P * L ^ 3) = (β * L ^ 3) * (K1 * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβL (by positivity)
  have hE : 0 ≤ C1 * K + C2 * K1 := by positivity
  have h3 : sα * (K * P / D) + β * (K1 * P * L ^ 3) ≤ (C1 * K + C2 * K1) * P / D := by
    have : C1 * (K * P / D) + C2 / D * (K1 * P) = (C1 * K + C2 * K1) * P / D := by ring
    linarith
  have h5 : P / x ≤ 1 := (div_le_one hx).2 hPx
  calc (2 / x) * (P * (sα * (K * P / D) + β * (K1 * P * L ^ 3)))
      ≤ (2 / x) * (P * ((C1 * K + C2 * K1) * P / D)) := by gcongr
    _ = 2 * (C1 * K + C2 * K1) * (P / x) * (P / D) := by field_simp
    _ ≤ 2 * (C1 * K + C2 * K1) * 1 * (P / D) := by gcongr
    _ ≤ (2 * (C1 * K + C2 * K1) + 1) * P / D := by
      have : 0 ≤ P / D := by positivity
      have e : (2 * (C1 * K + C2 * K1) + 1) * P / D = 2 * (C1 * K + C2 * K1) * (P / D) + P / D := by ring
      rw [e]; linarith

/-- Wu 1993 page 111, the integral term of the partial summation: the weight 1 / ((z + t) log^2 ((z + t) / l)) is expanded as in the log weight case, the supremum over t at each q is replaced by a nearly maximising t_q (an admissible choice of h at q for the theta bound) via the choice lemma, and the t range of length at most x^theta is paid against the weight 1 / (z + t) at most 2 / x. -/
theorem wuSumBound_integral_of_triv :
    WuSumBound wuThetaH → type_of% wu_theta_trivial_sum →
      (∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → 1 ≤ l → (l : ℝ) < z →
        IntervalIntegrable (fun t => wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2))
          volume 0 h) →
      (∀ (z h : ℝ) (q a l : ℕ), 0 ≤ h → IntervalIntegrable (fun t => wuThetaH z t q a l) volume 0 h) →
      WuSumBound (fun z h q a l =>
        ∫ t in (0 : ℝ)..h, wuThetaH z t q a l / ((z + t) * Real.log ((z + t) / l) ^ 2)) := by
  intro hWu hTriv hI3 hI4 θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, K, hK, x0, hx0⟩ := hWu θ ε A hε hθ1 hθ2 hA
  obtain ⟨K1, x1, hK1, hx1⟩ := hTriv θ ε hε hθ1 hθ2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈A⌉₊ := ⟨_, rfl⟩
  have hAn : A ≤ n := by rw [hn]; exact Nat.le_ceil A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / ε ^ (k + 2) :=
    ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ,
      C2 = 8 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / ε) ^ (n + 4) / ε ^ 2 := ⟨_, rfl⟩
  have hC1nn : 0 ≤ C1 := by rw [hC1]; positivity
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨B, hB, 2 * (C1 * K + C2 * K1) + 1, by have := mul_nonneg hC1nn hK.le; have := mul_nonneg hC2nn hK1.le; linarith,
    max (max x0 x1) (Real.exp (1 + 2 / ε)), ?_⟩
  intro x hx g hg a h z ha hh hz
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxx1 : x1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hL : 1 + 2 / ε ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := by
    have : 0 ≤ 2 / ε := by positivity
    linarith
  have hx1' : 1 < x := by
    have h0 : 0 < 2 / ε := by positivity
    have h1 := Real.add_one_lt_exp (show 1 + 2 / ε ≠ 0 by positivity)
    exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hxθ : x ^ θ ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1'.le hθ2
    rwa [Real.rpow_one] at this
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = ε * Real.log x := ⟨_, rfl⟩
  have hu : 2 * Real.log 2 ≤ u := by
    have h1 : ε * (1 + 2 / ε) ≤ u := by rw [hudef]; exact mul_le_mul_of_nonneg_left hL hε.le
    have h2 : ε * (1 + 2 / ε) = ε + 2 := by field_simp
    linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ := ⟨_, rfl⟩
  obtain ⟨Gk, hGk⟩ : ∃ Gk : ℕ → ℕ → ℝ, Gk = fun k l =>
      if l ∈ Icc 1 N then g l * (u / Real.log (x / l)) ^ (k + 2) else 0 := ⟨_, rfl⟩
  have hlb : ∀ l ∈ Icc 1 N, u ≤ Real.log (x / l) := by
    intro l hl
    rw [hudef]
    exact wu_int_logbound x ε θ l hx1'.le hθ2 (by rw [← hN]; exact hl) hε
  have hGb : ∀ k l, |Gk k l| ≤ 1 := by
    intro k l
    rw [hGk]
    dsimp only
    split_ifs with hl
    · have hLl := hlb l hl
      have h0 : 0 ≤ u / Real.log (x / l) := div_nonneg hu0.le (by linarith)
      have h1 : u / Real.log (x / l) ≤ 1 := (div_le_one (by linarith)).2 hLl
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      calc |g l| * (u / Real.log (x / l)) ^ (k + 2) ≤ 1 * 1 :=
            mul_le_mul (hg l) (pow_le_one₀ h0 h1) (pow_nonneg h0 _) zero_le_one
        _ = 1 := by norm_num
    · simp
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = Icc 1 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊ := ⟨_, rfl⟩
  have hperq : ∀ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        g l * ∫ t in (0 : ℝ)..h q, wuThetaH (z q) t q (a q) l /
          ((z q + t) * Real.log ((z q + t) / l) ^ 2)| ≤
      (2 / x) * ∫ t in (0 : ℝ)..h q, wuFint N Gk u (n + 4) (z q) q (a q) t := by
    intro q hq
    refine wu_int_perq hI3 hI4 N Gk g x u (n + 4) (z q) (h q) q (a q) hxpos hu hg ?_ ?_
      ⟨(hz q).1, (hz q).2⟩ ⟨(hh q).1, (hh q).2.trans hxθ⟩
    · intro k l hl
      rw [hGk]
      dsimp only
      rw [if_pos (Finset.mem_filter.1 hl).1]
    · intro l hl
      exact ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1, hlb l (Finset.mem_filter.1 hl).1⟩
  have hQsub : Q ⊆ Icc 1 ⌊x ^ (θ - 1 / 2)⌋₊ := by
    rw [hQ]
    refine Finset.Icc_subset_Icc_right (Nat.floor_le_floor ?_)
    have h1 : (1 : ℝ) ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
    exact div_le_self (by positivity) h1
  have hxθpos : 0 ≤ x ^ θ := by positivity
  have hD : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
  obtain ⟨sα, hsα⟩ : ∃ sα : ℝ, sα = ∑ k ∈ range (n + 4),
      ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β = 2 * (((n + 4 : ℕ) : ℝ) + 1) * (Real.log 2 / u) ^ (n + 4) / (u / 2) ^ 2 := ⟨_, rfl⟩
  have hβnn : 0 ≤ β := by rw [hβ]; positivity
  have hα_le : sα ≤ C1 := by
    rw [hsα, hC1, hudef]; exact wu_int_alpha_le ε (Real.log x) (n + 4) hε hL1
  have hβL : β * Real.log x ^ 3 ≤ C2 / Real.log x ^ A := by
    rw [hβ, hC2, hudef]; exact wu_int_beta_le ε (Real.log x) A n hε hL1 hAn
  have hR : ∀ t : ℕ → ℝ, (∀ q ∈ Q, t q ∈ Set.Icc (0 : ℝ) (h q)) →
      ∑ q ∈ Q, wuFint N Gk u (n + 4) (z q) q (a q) (t q) ≤
        sα * (K * x ^ θ / Real.log x ^ A) + β * (K1 * x ^ θ * Real.log x ^ 3) := by
    intro t ht
    obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ, t' = fun q => if q ∈ Q then t q else 0 := ⟨_, rfl⟩
    have ht'b : ∀ q, 0 ≤ t' q ∧ t' q ≤ x ^ θ := by
      intro q; rw [ht']; dsimp only
      split_ifs with hq
      · exact ⟨(ht q hq).1, (ht q hq).2.trans (hh q).2⟩
      · exact ⟨le_refl _, hxθpos⟩
    have hsum_eq : ∑ q ∈ Q, wuFint N Gk u (n + 4) (z q) q (a q) (t q) =
        ∑ q ∈ Q, wuFint N Gk u (n + 4) (z q) q (a q) (t' q) :=
      Finset.sum_congr rfl (fun q hq => by rw [ht']; dsimp only; rw [if_pos hq])
    rw [hsum_eq]
    have hmain : ∀ k, ∑ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        Gk k l * wuThetaH (z q) (t' q) q (a q) l| ≤ K * x ^ θ / Real.log x ^ A := by
      intro k
      have := hx0 x hxx0 (Gk k) (hGb k) a t' z ha ht'b hz
      rw [← hN] at this
      rw [hQ]; exact this
    have htail : ∑ q ∈ Q, ∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
        |wuThetaH (z q) (t' q) q (a q) l| ≤ K1 * x ^ θ * Real.log x ^ 3 := by
      have := hx1 x hxx1 a t' z ha ht'b hz
      rw [← hN] at this
      refine le_trans ?_ this
      exact Finset.sum_le_sum_of_subset_of_nonneg hQsub
        (fun q _ _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
    simp only [wuFint]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm]
      calc ∑ k ∈ range (n + 4), ∑ q ∈ Q, ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), Gk k l * wuThetaH (z q) (t' q) q (a q) l|
          = ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            ∑ q ∈ Q, |∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q),
              Gk k l * wuThetaH (z q) (t' q) q (a q) l| :=
            Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
        _ ≤ ∑ k ∈ range (n + 4), ((k : ℝ) + 1) * (Real.log 2) ^ k / u ^ (k + 2) *
            (K * x ^ θ / Real.log x ^ A) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hmain k) (by positivity))
        _ = sα * (K * x ^ θ / Real.log x ^ A) := by rw [hsα, Finset.sum_mul]
    · rw [← Finset.mul_sum, ← hβ]
      exact mul_le_mul_of_nonneg_left htail hβnn
  have hchoice := wu_sum_integral_le_of_choice Q
    (fun q t => wuFint N Gk u (n + 4) (z q) q (a q) t) h
    (sα * (K * x ^ θ / Real.log x ^ A) + β * (K1 * x ^ θ * Real.log x ^ 3)) (x ^ θ) hxθpos
    (fun q _ => hh q)
    (fun q _ t _ => wu_int_Fint_nonneg _ _ _ _ _ _ _ _ hu0)
    (fun q _ => wu_int_Fint_integrable hI4 N Gk u (n + 4) (z q) (h q) q (a q) (hh q).1) hR
  beta_reduce
  rw [← hQ, ← hN]
  refine (Finset.sum_le_sum hperq).trans ?_
  rw [← Finset.mul_sum]
  calc (2 / x) * ∑ q ∈ Q, ∫ t in (0 : ℝ)..h q, wuFint N Gk u (n + 4) (z q) q (a q) t
      ≤ (2 / x) * (x ^ θ * (sα * (K * x ^ θ / Real.log x ^ A) +
          β * (K1 * x ^ θ * Real.log x ^ 3))) :=
        mul_le_mul_of_nonneg_left hchoice (by positivity)
    _ ≤ (2 * (C1 * K + C2 * K1) + 1) * x ^ θ / Real.log x ^ A :=
        wu_int_final x (x ^ θ) (Real.log x ^ A) (Real.log x) sα β C1 C2 K K1 hxpos hxθpos hxθ hD
          hα_le hβL hK.le hK1.le hC1nn hC2nn

/-- The exact statement of `leaf_split118_wu_theta_integral_kernel`, with no LEAF left. -/
theorem wu_integral_kernel_of_split : type_of% leaf_split118_wu_theta_integral_kernel :=
  fun hθ => wuSumBound_integral_of_triv hθ wu_theta_trivial_sum
    (fun z h q a l hh hl hlz => wu_theta_integrand_integrable z h q a l hh hl hlz)
    (fun z h q a l hh => wu_theta_integrable_t z h q a l hh)

/-- The exact statement of `leaf_split118_wu_theta_imp_thm2_bdd`, proved outright: Wu 1993
display 1.7 in the bounded coefficient form from display 1.5 for theta. -/
theorem wu_theta_imp_thm2_bdd_proved : type_of% leaf_split118_wu_theta_imp_thm2_bdd := fun hθ =>
  wuSumBound_congr _ _
    (wuSumBound_add _ _ (wu_log_weight_of_split hθ) (wu_integral_kernel_of_split hθ))
    (fun z h q a l hh hl hlz => wu_partial_sum_identity z h q a l hh hl hlz)

/-- Wu 1993 display 1.7, bounded coefficient form, from the two remaining inputs: display 1.5 for psi, the HARD
cited wall `leaf_split118_wu_thm1_psi_bdd`, and the prime power bound `leaf_split118_wu_prime_power_negligible`.
The third LEAF of `Split118WuPsi.lean`, `leaf_split118_wu_theta_imp_thm2_bdd`, is no longer an input. -/
theorem wuThm2Bdd_of_psi_pp (h1 : WuSumBound wuPsiH)
    (h2 : type_of% leaf_split118_wu_prime_power_negligible) : WuSumBound wuH1 :=
  wu_theta_imp_thm2_bdd_proved (wuThm1Theta_of_psi_pp h1 h2)

/-- The exact statement of `leaf_split118_wu_theorem2_bdd` from `leaf_split118_wu_thm1_psi_bdd` and
`leaf_split118_wu_prime_power_negligible` alone. -/
theorem wu_theorem2_bdd_of_psi_pp : type_of% leaf_split118_wu_theorem2_bdd :=
  wuThm2Bdd_of_psi_pp leaf_split118_wu_thm1_psi_bdd leaf_split118_wu_prime_power_negligible

#print axioms wuThm2Bdd_of_psi_pp

#print axioms wu_theta_integrable_t
#print axioms wu_theta_integrand_integrable
#print axioms wuSumBound_integral_of_triv
#print axioms wu_integral_kernel_of_split
#print axioms wu_theta_imp_thm2_bdd_proved

end LeanLab.Cai2002

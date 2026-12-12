import LeanLab.ChenDoubleSieve.Decomp349a

/-!
Split of `Task349.basic_finite_upper`, Wu 2004 page 39, the sieve step before 10.3
and the same step for 10.4. Source: https://arxiv.org/pdf/0705.1652.
The count to prime sum comparison is reduced to three analytic inputs:
the linear sieve upper bound of Jurkat and Richert applied to each A_p, the
Bombieri and Vinogradov remainder sum, and a Mertens type mass bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- The sieve remainder of Wu 2004 page 38, display for R(D) with the prime sequence:
the sum over squarefree d below D whose prime factors are sifting primes below z,
of the absolute discrepancy between the number of N minus p' divisible by m d and
the expected value pi N over phi of m d. -/
def sieveRemainder (N m : ℕ) (z D : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range ⌈D⌉₊).filter
      (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N),
    |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) -
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / ((m * d).totient : ℝ)|

/-! ### The abstract linear sieve function is Wu's closed form

`IsLinearSieve` fixes `F` and `f` by a delay-differential recursion. That recursion is a
staircase: on each unit interval the derivative only sees the previous interval, so `F`
agrees with the closed form `Fsieve` on `(0,5]` and `f` with `fsieve` on `(0,4]`, which is
exactly the range the sieve bound below evaluates them on. -/

/-- Two functions with the same derivative on an interval and the same value at the left
endpoint agree there; mean value theorem applied to the difference. -/
private theorem b349_eq_of_deriv_eq {g k : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hk : ContinuousOn k (Set.Icc a b))
    (hgd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x)
    (hkd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ k x)
    (hd : ∀ x ∈ Set.Ioo a b, deriv g x = deriv k x) (ha : g a = k a) :
    ∀ x ∈ Set.Icc a b, g x = k x := by
  have hkey : ∀ x, a < x → x ≤ b → g x = k x := by
    intro x hax hxb
    have hsub : Set.Ioo a x ⊆ Set.Ioo a b := fun v hv => ⟨hv.1, lt_of_lt_of_le hv.2 hxb⟩
    have hcont : ContinuousOn (g - k) (Set.Icc a x) :=
      (hg.mono (fun v hv => ⟨hv.1, le_trans hv.2 hxb⟩)).sub
        (hk.mono (fun v hv => ⟨hv.1, le_trans hv.2 hxb⟩))
    have hdiff : DifferentiableOn ℝ (g - k) (Set.Ioo a x) := fun v hv =>
      ((hgd v (hsub hv)).sub (hkd v (hsub hv))).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f := g - k) hax hcont hdiff
    have hcv : c ∈ Set.Ioo a b := hsub hc
    have hzero : deriv (g - k) c = 0 := by
      rw [deriv_sub (hgd c hcv) (hkd c hcv), hd c hcv, sub_self]
    rw [hzero] at hslope
    have hza : (g - k) a = 0 := by
      change g a - k a = 0
      rw [ha, sub_self]
    have hx0 : (g - k) x = 0 := by
      rcases div_eq_zero_iff.mp hslope.symm with h | h
      · linarith
      · exact absurd h (by linarith : x - a ≠ 0)
    show g x = k x
    have hxx : (g - k) x = g x - k x := rfl
    linarith
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; exact ha
  · exact hkey x h hx.2

private theorem b349_cont_mul_F (F f : ℝ → ℝ) (h : IsLinearSieve F f) {a b : ℝ}
    (ha : 0 < a) : ContinuousOn (fun v : ℝ => v * F v) (Set.Icc a b) :=
  (continuousOn_id (s := Set.Icc a b)).mul
    (h.1.mono fun v hv => show (0:ℝ) < v from lt_of_lt_of_le ha hv.1)

private theorem b349_cont_mul_f (F f : ℝ → ℝ) (h : IsLinearSieve F f) {a b : ℝ}
    (ha : 0 < a) : ContinuousOn (fun v : ℝ => v * f v) (Set.Icc a b) :=
  (continuousOn_id (s := Set.Icc a b)).mul
    (h.2.1.mono fun v hv => show (0:ℝ) < v from lt_of_lt_of_le ha hv.1)

private theorem b349_cont_mul_Fsieve {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
      (Set.Icc a b) :=
  (continuousOn_id (s := Set.Icc a b)).mul
    (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_continuousOn.mono fun v hv =>
      show (0:ℝ) < v from lt_of_lt_of_le ha hv.1)

private theorem b349_cont_mul_fsieve {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.fsieve v)
      (Set.Icc a b) :=
  (continuousOn_id (s := Set.Icc a b)).mul
    (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_continuousOn.mono fun v hv =>
      show (0:ℝ) < v from lt_of_lt_of_le ha hv.1)

/-- On `(0,2]` the abstract `F` is `2e^γ/s`, which is `Fsieve`. -/
private theorem b349_F_eq_Fsieve_le_two (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h0 : 0 < u) (h2 : u ≤ 2) :
    F u = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve, if_pos (by linarith)]
  exact (h.2.2.1 u h0 h2).1

/-- On `(2,3]` the abstract `f` is `fsieve`; both sides solve `(s g s)' = 2e^γ/(s-1)`. -/
private theorem b349_f_eq_fsieve_two_three (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h2 : 2 ≤ u) (h3 : u ≤ 3) :
    f u = LeanLab.AlmostPrimeSums.Decomp1527a.fsieve u := by
  have hmain := b349_eq_of_deriv_eq (g := fun v : ℝ => v * f v)
    (k := fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.fsieve v)
    (a := 2) (b := 3) (by norm_num) (b349_cont_mul_f F f h (by norm_num))
    (b349_cont_mul_fsieve (by norm_num))
    (fun x hx => ((h.2.2.2 x hx.1).2).differentiableAt)
    (fun x hx => (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_hasDerivAt x hx.1
      (by linarith [hx.2])).differentiableAt)
    (fun x hx => by
      rw [((h.2.2.2 x hx.1).2).deriv,
        (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_hasDerivAt x hx.1
          (by linarith [hx.2])).deriv]
      exact b349_F_eq_Fsieve_le_two F f h (by linarith [hx.1]) (by linarith [hx.2]))
    (by rw [(h.2.2.1 2 (by norm_num) le_rfl).2,
      LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_two])
  have hu : (0 : ℝ) < u := by linarith
  exact mul_left_cancel₀ (ne_of_gt hu) (hmain u ⟨h2, h3⟩)

/-- Below three, `s ↦ s * Fsieve s` is the constant `2e^γ`. -/
private theorem b349_hasDerivAt_mul_Fsieve_lt_three {x : ℝ} (hx0 : 0 < x) (hx3 : x < 3) :
    HasDerivAt (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v) 0 x := by
  have heq : (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
      =ᶠ[nhds x] (fun _ => 2 * exp eulerMascheroniConstant) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (0 : ℝ) 3 from ⟨hx0, hx3⟩)]
      with v hv
    rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve, if_pos (le_of_lt hv.2)]
    have hv0 : v ≠ 0 := ne_of_gt hv.1
    field_simp
  exact (hasDerivAt_const (x := x) (c := 2 * exp eulerMascheroniConstant)).congr_of_eventuallyEq
    heq

/-- On `(2,3]` the abstract `F` is `Fsieve`: both sides are `2e^γ/s` there. -/
private theorem b349_F_eq_Fsieve_two_three (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h2 : 2 ≤ u) (h3 : u ≤ 3) :
    F u = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  have hmain := b349_eq_of_deriv_eq (g := fun v : ℝ => v * F v)
    (k := fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
    (a := 2) (b := 3) (by norm_num) (b349_cont_mul_F F f h (by norm_num))
    (b349_cont_mul_Fsieve (by norm_num))
    (fun x hx => ((h.2.2.2 x hx.1).1).differentiableAt)
    (fun x hx => (b349_hasDerivAt_mul_Fsieve_lt_three (by linarith [hx.1]) hx.2).differentiableAt)
    (fun x hx => by
      rw [((h.2.2.2 x hx.1).1).deriv, (b349_hasDerivAt_mul_Fsieve_lt_three
        (by linarith [hx.1]) hx.2).deriv,
        (h.2.2.1 (x - 1) (by linarith [hx.1]) (by linarith [hx.2])).2])
    (by rw [b349_F_eq_Fsieve_le_two F f h (by norm_num) (by norm_num)])
  have hu : (0 : ℝ) < u := by linarith
  exact mul_left_cancel₀ (ne_of_gt hu) (hmain u ⟨h2, h3⟩)

/-- Above three, `s ↦ s * Fsieve s` has derivative `fsieve (s-1)`. -/
private theorem b349_hasDerivAt_mul_Fsieve_gt_three {x : ℝ} (h3 : 3 < x) (h5 : x < 5) :
    HasDerivAt (fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
      (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve (x - 1)) x :=
  LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_hasDerivAt x h3 h5

/-- On `(3,4]` the abstract `f` is `fsieve`. -/
private theorem b349_f_eq_fsieve_three_four (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h3 : 3 ≤ u) (h4 : u ≤ 4) :
    f u = LeanLab.AlmostPrimeSums.Decomp1527a.fsieve u := by
  have hmain := b349_eq_of_deriv_eq (g := fun v : ℝ => v * f v)
    (k := fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.fsieve v)
    (a := 3) (b := 4) (by norm_num) (b349_cont_mul_f F f h (by norm_num))
    (b349_cont_mul_fsieve (by norm_num))
    (fun x hx => ((h.2.2.2 x (by linarith [hx.1])).2).differentiableAt)
    (fun x hx => (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_hasDerivAt x
      (by linarith [hx.1]) hx.2).differentiableAt)
    (fun x hx => by
      rw [((h.2.2.2 x (by linarith [hx.1])).2).deriv,
        (LeanLab.AlmostPrimeSums.Decomp1527a.fsieve_hasDerivAt x (by linarith [hx.1])
          hx.2).deriv]
      exact b349_F_eq_Fsieve_two_three F f h (by linarith [hx.1]) (by linarith [hx.2]))
    (by rw [b349_f_eq_fsieve_two_three F f h (by norm_num) (by norm_num)])
  have hu : (0 : ℝ) < u := by linarith
  exact mul_left_cancel₀ (ne_of_gt hu) (hmain u ⟨h3, h4⟩)

/-- On `(3,4]` the abstract `F` is `Fsieve`. -/
private theorem b349_F_eq_Fsieve_three_four (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h3 : 3 ≤ u) (h4 : u ≤ 4) :
    F u = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  have hmain := b349_eq_of_deriv_eq (g := fun v : ℝ => v * F v)
    (k := fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
    (a := 3) (b := 4) (by norm_num) (b349_cont_mul_F F f h (by norm_num))
    (b349_cont_mul_Fsieve (by norm_num))
    (fun x hx => ((h.2.2.2 x (by linarith [hx.1])).1).differentiableAt)
    (fun x hx => (b349_hasDerivAt_mul_Fsieve_gt_three (by linarith [hx.1])
      (by linarith [hx.2])).differentiableAt)
    (fun x hx => by
      rw [((h.2.2.2 x (by linarith [hx.1])).1).deriv,
        (b349_hasDerivAt_mul_Fsieve_gt_three (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      exact b349_f_eq_fsieve_two_three F f h (by linarith [hx.1]) (by linarith [hx.2]))
    (by rw [b349_F_eq_Fsieve_two_three F f h (by norm_num) (by norm_num)])
  have hu : (0 : ℝ) < u := by linarith
  exact mul_left_cancel₀ (ne_of_gt hu) (hmain u ⟨h3, h4⟩)

/-- On `(4,5]` the abstract `F` is `Fsieve`. -/
private theorem b349_F_eq_Fsieve_four_five (F f : ℝ → ℝ) (h : IsLinearSieve F f)
    {u : ℝ} (h4 : 4 ≤ u) (h5 : u ≤ 5) :
    F u = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  have hmain := b349_eq_of_deriv_eq (g := fun v : ℝ => v * F v)
    (k := fun v : ℝ => v * LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve v)
    (a := 4) (b := 5) (by norm_num) (b349_cont_mul_F F f h (by norm_num))
    (b349_cont_mul_Fsieve (by norm_num))
    (fun x hx => ((h.2.2.2 x (by linarith [hx.1])).1).differentiableAt)
    (fun x hx => (b349_hasDerivAt_mul_Fsieve_gt_three (by linarith [hx.1])
      (by linarith [hx.2])).differentiableAt)
    (fun x hx => by
      rw [((h.2.2.2 x (by linarith [hx.1])).1).deriv,
        (b349_hasDerivAt_mul_Fsieve_gt_three (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      exact b349_f_eq_fsieve_three_four F f h (by linarith [hx.1]) (by linarith [hx.2]))
    (by rw [b349_F_eq_Fsieve_three_four F f h (by norm_num) (by norm_num)])
  have hu : (0 : ℝ) < u := by linarith
  exact mul_left_cancel₀ (ne_of_gt hu) (hmain u ⟨h4, h5⟩)

/-- `IsLinearSieve` pins `F` to the closed form `Fsieve` on the whole range `(0,5]`. -/
private theorem b349_F_eq_Fsieve (F f : ℝ → ℝ) (h : IsLinearSieve F f) {u : ℝ}
    (h0 : 0 < u) (h5 : u ≤ 5) :
    F u = LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  by_cases hA : u ≤ 2
  · exact b349_F_eq_Fsieve_le_two F f h h0 hA
  rw [not_le] at hA
  by_cases hB : u ≤ 3
  · exact b349_F_eq_Fsieve_two_three F f h hA.le hB
  rw [not_le] at hB
  by_cases hC : u ≤ 4
  · exact b349_F_eq_Fsieve_three_four F f h hB.le hC
  rw [not_le] at hC
  exact b349_F_eq_Fsieve_four_five F f h hC.le h5

/-- `IsLinearSieve` pins `f` to the closed form `fsieve` on `(0,4]`. -/
private theorem b349_f_eq_fsieve (F f : ℝ → ℝ) (h : IsLinearSieve F f) {u : ℝ}
    (h0 : 0 < u) (h4 : u ≤ 4) :
    f u = LeanLab.AlmostPrimeSums.Decomp1527a.fsieve u := by
  by_cases hA : u ≤ 2
  · rw [LeanLab.AlmostPrimeSums.Decomp1527a.fsieve, if_pos hA, (h.2.2.1 u h0 hA).2]
  rw [not_le] at hA
  by_cases hB : u ≤ 3
  · exact b349_f_eq_fsieve_two_three F f h hA.le hB
  rw [not_le] at hB
  exact b349_f_eq_fsieve_three_four F f h hB.le h4

/-! ### Prime number theorem with a logarithmic error

Transplanted, statements unchanged, from `ChenDoubleSieve/Feed1122_Decomp348a_main0_lower.lean`,
which is in this module's import closure but states these lemmas `private` and so cannot be
named from here: `Chebyshev.theta` against `x` from the imported Bombieri-Vinogradov bound
`PNTPort.BVMax.bvTheta` at modulus one, then the count of primes against `N / log N`. -/

private lemma b349_eventually_sqrt_div_log_rpow_ge_one (B : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ Real.sqrt x / Real.log x ^ B := by
  have hlit : (fun x : ℝ => Real.log x ^ B) =o[Filter.atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop B (by norm_num)
  have hdiv : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ (1 / 2 : ℝ)) Filter.atTop (𝓝 0) :=
    hlit.tendsto_div_nhds_zero
  have hlt : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ B / x ^ (1 / 2 : ℝ) < 1 / 2 :=
    hdiv.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hlogB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlog B
  have hxpos : 0 < x := by linarith
  have hspos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  rw [hsq, le_div_iff₀ hlogB]
  have := (div_lt_iff₀ hspos).mp hx
  linarith

private lemma b349_theta_finset (N : ℕ) :
    (Finset.Icc 1 N).filter (fun n : ℕ => n % 1 = 1 % 1 ∧ n.Prime)
      = (Finset.Ioc 0 N).filter Nat.Prime := by
  have h1 : (Finset.Icc 1 N : Finset ℕ) = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h1]
  refine Finset.filter_congr ?_
  intro n _
  simp [Nat.mod_one]

private lemma b349_thetaAP_one_one (N : ℕ) :
    LeanLab.PNTPort.BVMax.thetaAP (N : ℝ) 1 1 = Chebyshev.theta (N : ℝ) := by
  unfold LeanLab.PNTPort.BVMax.thetaAP LeanLab.PNTPort.BVMax.thetaN Chebyshev.theta
  rw [Nat.floor_natCast]
  rw [b349_theta_finset N]

private lemma b349_theta_sub_x (A : ℝ) (hA : 0 < A) : ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ,
    ∀ x : ℝ, 2 ≤ x → 1 ≤ Real.sqrt x / Real.log x ^ B → ∀ y : ℝ, 0 ≤ y → y ≤ x →
      |LeanLab.PNTPort.BVMax.thetaAP y 1 1 - y| ≤ K * x / Real.log x ^ A := by
  obtain ⟨B, hB, K, hK⟩ := LeanLab.PNTPort.BVMax.bvTheta A hA
  refine ⟨B, hB, K, fun x hx hQ y hy hyx => ?_⟩
  have h := hK x hx (fun _ => 1) (fun q => Nat.coprime_one_left q) (fun _ => y)
    (fun _ => ⟨hy, hyx⟩)
  have h1 : 1 ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊ := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩
  have := Finset.single_le_sum
    (f := fun q => |LeanLab.PNTPort.BVMax.thetaAP y q 1 - y / q.totient|)
    (fun _ _ => abs_nonneg _) h1
  simp only [Nat.totient_one, Nat.cast_one, div_one] at this
  exact this.trans h

private lemma b349_pi_error_bound :
    ∃ M : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| ≤ M / Real.log N := by
  obtain ⟨B, hB, K, hK⟩ := b349_theta_sub_x 2 (by norm_num)
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hall : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ ≤
          c * ‖x / Real.log x ^ 2‖ ∧
        1 ≤ Real.sqrt x / Real.log x ^ B ∧ 2 ≤ x :=
    hc.and ((b349_eventually_sqrt_div_log_rpow_ge_one B).and (eventually_ge_atTop 2))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hall
  refine ⟨|c| + |K| + 1, ⌈X⌉₊ + 3, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := by omega
  have hXN : X ≤ (N : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by
      have h3 : ⌈X⌉₊ ≤ N := by omega
      exact_mod_cast h3
    linarith
  obtain ⟨h1, h2, h3⟩ := hX (N : ℝ) hXN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    have h5 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    linarith
  have hSnn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ 2 := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hlogne : Real.log (N : ℝ) ≠ 0 := hlogpos.ne'
  have hb1 : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| ≤
      |c| * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
    rw [Nat.floor_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSnn] at h1
    have hc2 : c ≤ |c| := le_abs_self c
    nlinarith
  have hb2 : |Chebyshev.theta (N : ℝ) - (N : ℝ)| ≤
      K * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    have h := hK (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega)) h2 (N : ℝ)
      hNpos.le (le_refl _)
    rw [b349_thetaAP_one_one N] at h
    have h2' : K * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℝ) = K * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2'] at h
  have hb2N : |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) ≤ |K| / Real.log (N : ℝ) := by
    have hstep : |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) ≤
        K * (N : ℝ) / Real.log (N : ℝ) ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right hb2 hNpos.le
    have e1 : K * (N : ℝ) / Real.log (N : ℝ) ^ 2 / (N : ℝ) =
        K / Real.log (N : ℝ) ^ 2 := by
      field_simp
      try ring
    have e2 : K / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) := by
      have h2' : K / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
      have h3 : |K| / Real.log (N : ℝ) ^ 2 ≤ |K| / Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.log (N : ℝ) ^ 2)]
        have e3 : |K| / Real.log (N : ℝ) * Real.log (N : ℝ) ^ 2 =
            |K| * Real.log (N : ℝ) := by
          field_simp
          try ring
        rw [e3]
        nlinarith [abs_nonneg K]
      linarith
    rw [e1] at hstep
    linarith
  have hp1 : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤ |c| / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hb1 (by positivity : (0 : ℝ) ≤ Real.log (N : ℝ) / (N : ℝ))
    have e : |c| * ((N : ℝ) / Real.log (N : ℝ) ^ 2) * (Real.log (N : ℝ) / (N : ℝ)) =
        |c| / Real.log (N : ℝ) := by
      field_simp
      try ring
    rw [e] at h
    exact h
  have hp2 : |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤ |K| / Real.log (N : ℝ) := by
    have e : |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
        (Real.log (N : ℝ) / (N : ℝ)) = |Chebyshev.theta (N : ℝ) - (N : ℝ)| / (N : ℝ) := by
      rw [abs_div, abs_of_pos hlogpos]
      field_simp
    rw [e]
    exact hb2N
  have hid : 1 - (Nat.primeCounting N : ℝ) * Real.log N / N =
      -(((Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)) +
        (Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)) *
        (Real.log (N : ℝ) / (N : ℝ)) := by
    field_simp
    try ring
  have hfinal : |c| / Real.log (N : ℝ) + |K| / Real.log (N : ℝ) ≤
      (|c| + |K| + 1) / Real.log (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hlogpos.le
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.log (N : ℝ) / (N : ℝ))]
  have hstep : |(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ) +
      (Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)| *
      (Real.log (N : ℝ) / (N : ℝ)) ≤
      (|(Nat.primeCounting N : ℝ) - Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)| +
        |(Chebyshev.theta (N : ℝ) - (N : ℝ)) / Real.log (N : ℝ)|) *
        (Real.log (N : ℝ) / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  nlinarith [hstep, hp1, hp2, hfinal]

/-- One-sided prime number theorem: eventually `pi N / (N / log N) <= 1 + eps`. -/
private lemma b349_pi_le_of_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (Nat.primeCounting N : ℝ) ≤ (N : ℝ) / Real.log N * (1 + ε) := by
  obtain ⟨M, N0, hM⟩ := b349_pi_error_bound
  refine ⟨max N0 (max 2 ⌈Real.exp (2 * |M| / ε)⌉₊), fun N hN => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h := hM N hN0
  have hMle : M / Real.log (N : ℝ) ≤ |M| / Real.log (N : ℝ) :=
    div_le_div_of_nonneg_right (le_abs_self M) hlogpos.le
  have hupper : (Nat.primeCounting N : ℝ) * Real.log N / N ≤ 1 + |M| / Real.log (N : ℝ) := by
    have h1 : -(M / Real.log (N : ℝ)) ≤
        1 - (Nat.primeCounting N : ℝ) * Real.log N / N := (abs_le.mp h).1
    linarith
  have hexp : Real.exp (2 * |M| / ε) ≤ (N : ℝ) := by
    have hle : ⌈Real.exp (2 * |M| / ε)⌉₊ ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  have hlog2 : 2 * |M| / ε ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (2 * |M| / ε)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hhalf : |M| / Real.log (N : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hlogpos (by norm_num : (0 : ℝ) < 2)]
    have h2 := (div_le_iff₀ hε).mp hlog2
    nlinarith
  have hmain : (Nat.primeCounting N : ℝ) * Real.log N / N ≤ 1 + ε := by
    have : ε / 2 ≤ ε := by linarith
    linarith
  calc (Nat.primeCounting N : ℝ)
      = ((Nat.primeCounting N : ℝ) * Real.log N / N) * ((N : ℝ) / Real.log N) := by
        field_simp
    _ ≤ (1 + ε) * ((N : ℝ) / Real.log N) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = (N : ℝ) / Real.log N * (1 + ε) := by ring

/-- For every positive `B` and `δ` a large `N` has `log N ^ B <= N ^ δ`. -/
private lemma b349_eventually_log_rpow_le (B δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Real.log (N : ℝ) ^ B ≤ (N : ℝ) ^ δ := by
  have hlit : (fun x : ℝ => Real.log x ^ B) =o[Filter.atTop] (fun x : ℝ => x ^ δ) :=
    isLittleO_log_rpow_rpow_atTop B hδ
  have hdiv : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ δ) Filter.atTop (𝓝 0) :=
    hlit.tendsto_div_nhds_zero
  have hlt : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ B / x ^ δ < 1 :=
    hdiv.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hlt.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨⌈X⌉₊ + 2, fun N hN => ?_⟩
  have hN2 : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hXN : X ≤ (N : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (N : ℝ) := by
      have h3 : ⌈X⌉₊ ≤ N := by omega
      exact_mod_cast h3
    linarith
  obtain ⟨h1, h2⟩ := hX (N : ℝ) hXN
  have hpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN2 δ
  rw [div_lt_iff₀ hpos] at h1
  linarith

/-! ### The totient-weighted linear sieve density condition, transplanted

`LinearDensity s K` for `s.nu = (d.totient)⁻¹` is the `Ω₁(1)` hypothesis of the Jurkat-Richert
bound `Decomp1527b.jr_upper`; the closure contains no instance for it. The lemmas below are
transplanted, statements unchanged and only renamed `_f` → `_f` kept, from
`ChenDoubleSieve/Feed1122_Decomp348b_main4_lower.lean`, where they are `private` and so cannot be
named from here: `mertensConst_nn_f`, `primeBlock_le_f` (Mertens' second theorem on a block,
from `BS2022GRH.PortedMertens.Mertens.E₂p.abs_le`), and the whole block bound
`mertens_block_inv_f` with its product bound `linearDensity_prod_f`.
-/

private theorem mertensConst_nn_f :
    0 ≤ Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ := by
  have h1 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (0 : ℝ) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ :=
    tsum_nonneg LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.summand_nonneg
  linarith

private theorem primeBlock_le_f {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) +
        (Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁) / Real.log (X : ℝ) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCre : 0 ≤ C := by rw [hC]; exact mertensConst_nn_f
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Y : ℝ) by exact_mod_cast (le_trans hX hXY)])
  have hE : ∀ z : ℕ, 2 ≤ z →
      |LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (z : ℝ)| ≤ C / Real.log (z : ℝ) := by
    intro z hz
    rw [hC]
    exact LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p.abs_le (by exact_mod_cast hz)
  have hSY : (∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hSX : (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (X : ℝ)) + LeanLab.BS2022GRH.PortedMertens.Mertens.M +
        LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) := by
    unfold LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hun : (Finset.Ioc 0 Y).filter Nat.Prime
      = (Finset.Ioc 0 X).filter Nat.Prime ∪ (Finset.Ioc X Y).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) hXY]
  have hdisj : Disjoint ((Finset.Ioc 0 X).filter Nat.Prime)
      ((Finset.Ioc X Y).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
    omega
  have hsplit : (∑ p ∈ (Finset.Ioc X Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      = Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ)) +
        (LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
          LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)) := by
    rw [hun, Finset.sum_union hdisj] at hSY
    linarith [hSY, hSX]
  have hlogdiv : Real.log (Real.log (Y : ℝ)) - Real.log (Real.log (X : ℝ))
      = Real.log (Real.log (Y : ℝ) / Real.log (X : ℝ)) := by
    rw [Real.log_div hlogY.ne' hlogX.ne']
  have hEY : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) ≤ C / Real.log (Y : ℝ) :=
    (abs_le.mp (hE Y (le_trans hX hXY))).2
  have hEX : -(C / Real.log (X : ℝ)) ≤ LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ) :=
    (abs_le.mp (hE X hX)).1
  have hCY : C / Real.log (Y : ℝ) ≤ C / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_left hCre hlogX
      (Real.log_le_log (by linarith) (by exact_mod_cast hXY))
  have hstep1 : LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (Y : ℝ) -
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₂p (X : ℝ)
      ≤ C / Real.log (Y : ℝ) + C / Real.log (X : ℝ) := by linarith [hEY, hEX]
  have hstep2 : C / Real.log (Y : ℝ) + C / Real.log (X : ℝ)
      ≤ C / Real.log (X : ℝ) + C / Real.log (X : ℝ) := by linarith [hCY]
  rw [hsplit, hlogdiv, hC]
  linarith [hstep1, hstep2]

private theorem local_factor_split_f {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

private theorem extra_factor_tail_f :
    ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + 6 / log w := by
  intro S w hw hS
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have h2T : 2 * T ≤ 6 / log w := by
    have hT3 : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith

private theorem exp_le_one_add_two_mul_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (abs_le.mpr ⟨by linarith, h1⟩)
  rw [abs_of_nonneg h0] at h
  linarith [le_abs_self (exp x - 1)]

private theorem neg_log_one_sub_le_f {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h1' : -log (1 - x) = log (1 / (1 - x)) := by
    rw [log_div (one_ne_zero : (1:ℝ) ≠ 0) hpos.ne', log_one, zero_sub]
  have h2 : log (1 / (1 - x)) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - x) by positivity)
    have h3 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
    linarith
  have h4 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith [h1', h2]

set_option maxHeartbeats 800000 in
/- The log-ratio estimate behind the Mertens block bound. -/

private theorem log_ratio_le_f {X Y L L' : ℝ} (hX2 : 2 ≤ X) (hY3 : 3 ≤ Y)
    (hlogX1 : Real.log 2 ≤ Real.log X) (hlogX2 : L - 2 / L ≤ Real.log X)
    (hlogY : Real.log Y ≤ L' + Real.log 2) (hL : Real.log 2 ≤ L) (hLL' : L < L') :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (L' / L) + 8 / L := by
  have hL0 : 0 < L := lt_of_lt_of_le (log_pos (by norm_num)) hL
  have hL'0 : 0 < L' := by linarith
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (log_pos (by norm_num)) hlogX1
  have hlogY : 0 < Real.log Y :=
    lt_of_lt_of_le (log_pos (by norm_num : (1:ℝ) < 3)) (Real.log_le_log (by norm_num) hY3)
  have hlog2lt : Real.log 2 < 6931471808 / 10000000000 := by
    have h := Real.log_two_lt_d9
    rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
  have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
  have hmain : Real.log Y / Real.log X ≤ (L' / L) * (1 + 8 / L) := by
    rw [div_le_iff₀ hlogX]
    have hcoeff : 0 ≤ (L' / L) * (1 + 8 / L) := by positivity
    rcases le_total L 2 with hcase | hcase
    · -- L ≤ 2: log X ≥ log 2
      have hR : (L' / L) * (1 + 8 / L) * Real.log 2 ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX1 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * Real.log 2 := by
        have hcalc : (L' / L) * (1 + 8 / L) * Real.log 2 =
            L' * (L + 8) * Real.log 2 / L ^ 2 := by field_simp
        rw [hcalc, le_div_iff₀ (by positivity : (0:ℝ) < L ^ 2)]
        have h2 : (L' + Real.log 2) * L ^ 2 ≤ L' * (L + 8) * Real.log 2 := by
          have e1 : L ^ 2 * L' ≤ 2 * L * L' := by
            have hsq : L ^ 2 ≤ 2 * L := by nlinarith
            exact mul_le_mul_of_nonneg_right hsq (by linarith)
          have e2 : L ^ 2 * Real.log 2 ≤ L * L' * Real.log 2 := by
            have h1 : L ^ 2 ≤ L * L' := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (by linarith [hlog2gt])
          have e3 : 2 * L * L' + L * L' * Real.log 2 ≤ L' * (L + 8) * Real.log 2 := by
            have hLle : L ≤ 4 * Real.log 2 := by linarith [hlog2gt]
            nlinarith
          nlinarith
        nlinarith
      exact le_trans hgoal hR
    · -- 2 ≤ L: log X ≥ L - 2/L
      have hpos : 0 < L - 2 / L := by
        rw [sub_pos, div_lt_iff₀ hL0]; nlinarith
      have hR : (L' / L) * (1 + 8 / L) * (L - 2 / L) ≤ (L' / L) * (1 + 8 / L) * Real.log X :=
        mul_le_mul_of_nonneg_left hlogX2 hcoeff
      have hgoal : Real.log Y ≤ (L' / L) * (1 + 8 / L) * (L - 2 / L) := by
        have hcalc : (L' / L) * (1 + 8 / L) * (L - 2 / L) =
            L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by field_simp; ring
        rw [hcalc]
        have e1 : 2 / L ≤ 1 := (div_le_one hL0).mpr hcase
        have e2 : 16 / L ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < L ^ 2)]; nlinarith
        have h3 : Real.log 2 ≤ 8 - 2 / L - 16 / L ^ 2 := by linarith [hlog2lt, e1, e2]
        have hEq : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) = 8 - 2 / L - 16 / L ^ 2 := by
          field_simp
        have hfactor : 0 ≤ 8 / L - 2 / L ^ 2 - 16 / L ^ 3 := by
          have : L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ Real.log 2 := by rw [hEq]; exact h3
          nlinarith [hL0, hlog2gt]
        have h2 : L' + Real.log 2 ≤ L' * (1 + 8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
          have h4 : Real.log 2 ≤ L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) := by
            have : L' * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) ≥ L * (8 / L - 2 / L ^ 2 - 16 / L ^ 3) :=
              mul_le_mul_of_nonneg_right (le_of_lt hLL') hfactor
            linarith [h3, hEq]
          nlinarith
        nlinarith
      exact le_trans hgoal hR
  have h1 : Real.log (Real.log Y / Real.log X) ≤ Real.log ((L' / L) * (1 + 8 / L)) :=
    Real.log_le_log (by positivity) hmain
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hL'0.ne' hL0.ne'] at h1
  rw [Real.log_div hL'0.ne' hL0.ne']
  have h2 : Real.log (1 + 8 / L) ≤ 8 / L := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 8 / L by positivity)
    linarith
  linarith

private theorem one_le_prod_f {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith

private theorem one_add_sum_le_prod_f {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1 + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∏ i ∈ s, (1 + g i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h2 : 1 ≤ ∏ i ∈ s, (1 + g i) := one_le_prod_f s (fun i => 1 + g i)
      (fun i hi => by linarith [hg i (Finset.mem_insert_of_mem hi)])
    have h3 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    nlinarith


set_option maxHeartbeats 1000000 in
/- Mertens block bound: product over primes in a block, explicit `K`. -/

private theorem mertens_block_inv_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  set C : ℝ := Real.log 4 + 6 + LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ with hC
  have hCnn : 0 ≤ C := mertensConst_nn_f
  have hC10 : C ≤ 10 := by
    rw [hC]
    have hE : LeanLab.BS2022GRH.PortedMertens.Mertens.E₁ ≤ (5 * Real.log 2 + 3) / 4 :=
      LeanLab.BS2022GRH.PortedMertens.Mertens.E₁.le
    have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
      have h := Real.log_two_lt_d9
      rw [show (6931471808 / 10000000000 : ℝ) = 0.6931471808 by norm_num]; exact h
    have hl1 : Real.log 2 < 1 := by linarith
    have hl4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    linarith
  set K4 : ℝ := 32 + 4 * C with hK4
  have hK4nn : 0 ≤ K4 := by rw [hK4]; linarith
  set C6 : ℝ := Real.exp (K4 / Real.log 2) with hC6
  have hC6pos : 0 < C6 := by rw [hC6]; exact Real.exp_pos _
  refine ⟨(C6 + 2) * K4, mul_nonneg (by linarith [hC6pos]) hK4nn, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hceilw : ⌈w⌉₊ ≤ ⌈w'⌉₊ := Nat.ceil_le_ceil (le_of_lt hww')
  have hY3 : 3 ≤ ⌈w'⌉₊ := by
    have h1 : (2 : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le (by linarith : (2:ℝ) < w') (Nat.le_ceil w')
    have h1n : 2 < ⌈w'⌉₊ := by exact_mod_cast h1
    omega
  have hX2 : 2 ≤ max 2 (⌈w⌉₊ - 1) := le_max_left _ _
  have hXY : max 2 (⌈w⌉₊ - 1) ≤ ⌈w'⌉₊ := by
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]
      exact le_trans (by norm_num : (2:ℕ) ≤ 3) hY3
    · have hsub1 : ⌈w⌉₊ - 1 ≤ ⌈w'⌉₊ := (by omega : ⌈w⌉₊ - 1 ≤ ⌈w⌉₊).trans hceilw
      calc max 2 (⌈w⌉₊ - 1) = ⌈w⌉₊ - 1 := max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)
        _ ≤ ⌈w'⌉₊ := hsub1
  have hsub : S ⊆ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hp3, hwp, hpw'⟩ := hS p hp
    have hqp : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr hwp
    have hpY : p ≤ ⌈w'⌉₊ := by
      have h1 : (p : ℝ) < (⌈w'⌉₊ : ℝ) := lt_of_lt_of_le hpw' (Nat.le_ceil w')
      exact_mod_cast h1.le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hpY⟩, hpp⟩
    rcases le_total ⌈w⌉₊ 3 with h | h
    · rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; omega
    · rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1)]; omega

  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc (max 2 (⌈w⌉₊ - 1)) ⌈w'⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hblock := primeBlock_le_f hX2 hXY
  rw [← hC] at hblock
  have hsum : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (⌈w'⌉₊ : ℝ) / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) +
        C / Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    hsum1.trans hblock
  have hXw : (w - 1 : ℝ) ≤ ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) := by
    have h1 : (w : ℝ) ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
    rcases le_total ⌈w⌉₊ 3 with h | h
    · have hw3 : w ≤ (3 : ℝ) := Nat.ceil_le.mp h
      have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = 2 := by
        rw [max_eq_left (by omega : ⌈w⌉₊ - 1 ≤ 2)]; norm_num
      rw [hcast]; linarith
    · have hcast : ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
        rw [max_eq_right (by omega : 2 ≤ ⌈w⌉₊ - 1), Nat.cast_sub (by omega : 1 ≤ ⌈w⌉₊), Nat.cast_one]
      rw [hcast]; linarith
  have hYle : (⌈w'⌉₊ : ℝ) ≤ w' + 1 := by
    have h0 : (0 : ℝ) ≤ w' := by linarith
    exact (Nat.ceil_lt_add_one h0).le
  have hlogX_lo1 : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  set X' : ℝ := Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) with hX'def
  have hlogX_lo2 : log w - 2 / log w ≤ X' := by
    rw [hX'def]
    have h1 : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have h4 : Real.log (w - 1) = log w + Real.log (1 - 1 / w) := by
      have heq : (w - 1 : ℝ) = w * (1 - 1 / w) := by field_simp [hw0.ne']
      have hne2 : (1 : ℝ) - 1 / w ≠ 0 := by
        rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp [hw0.ne']]
        exact div_ne_zero (by linarith) hw0.ne'
      rw [heq, Real.log_mul hw0.ne' hne2]
    have h2 : -2 / w ≤ Real.log (1 - 1 / w) := by
      have hx : 1 / w ≤ 1 / 2 := by rw [div_le_iff₀ hw0]; linarith
      have h := neg_log_one_sub_le_f (x := 1 / w) (by positivity) hx
      rw [show (1 : ℝ) - 1 / w = (w - 1) / w by field_simp] at h
      rw [Real.log_div (show (w - 1 : ℝ) ≠ 0 by linarith) hw0.ne'] at h
      rw [show 2 * (1 / w) ^ 2 = 2 / w ^ 2 by ring] at h
      have h3 : 2 / w ^ 2 ≤ 1 / w :=
        (div_le_div_iff₀ (by positivity : (0:ℝ) < w ^ 2) hw0).mpr (by nlinarith)
      have h7 : 1 / w + 2 / w ^ 2 ≤ 2 / w := by
        have h8 : 1 / w + 2 / w ^ 2 ≤ 1 / w + 1 / w := add_le_add_right h3 (1 / w)
        have h9 : 1 / w + 1 / w = 2 / w := by ring
        rw [h9] at h8; exact h8
      have h6 : -(Real.log (w - 1) - Real.log w) ≤ 2 / w := le_trans h h7
      simp only [div_eq_mul_inv] at h6 h4 ⊢
      linarith [h6, h4]
    have h5 : 2 / w ≤ 2 / log w := by
      rw [div_le_div_iff₀ hw0 hL]
      have h6 : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
      linarith
    simp only [div_eq_mul_inv] at h1 h2 h4 h5 ⊢
    linarith [h1, h2, h4, h5]
  have hlogY : Real.log (⌈w'⌉₊ : ℝ) ≤ log w' + Real.log 2 := by
    calc Real.log (⌈w'⌉₊ : ℝ) ≤ Real.log (w' + 1) := Real.log_le_log (by positivity) hYle
      _ ≤ Real.log (2 * w') := Real.log_le_log (by linarith) (by linarith)
      _ = log w' + Real.log 2 := by rw [Real.log_mul (by norm_num) (by linarith), add_comm]
  have hratio := log_ratio_le_f (X := ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ)) (Y := (⌈w'⌉₊ : ℝ))
    (L := log w) (L' := log w')
    (by exact_mod_cast hX2) (by exact_mod_cast hY3) hlogX_lo1 hlogX_lo2 hlogY
    (log_le_log (by norm_num) hw) (log_lt_log (by linarith) hww')
  have hlogX_half : log w / 2 ≤ X' := by
    rw [hX'def]
    have hA : Real.log (w - 1) ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hXw
    have hB : log w - Real.log 2 ≤ Real.log (w - 1) := by
      have h0 : Real.log (w / 2) ≤ Real.log (w - 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div hw0.ne' (by norm_num)] at h0
      linarith
    rcases le_total (log w) (2 * Real.log 2) with h | h
    · have hC : Real.log 2 ≤ Real.log ((max 2 (⌈w⌉₊ - 1) : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      linarith
    · linarith
  have hC1 : C / X' ≤ 2 * C / log w := by
    have h := div_le_div_of_nonneg_left hCnn (by positivity : (0:ℝ) < log w / 2) hlogX_half
    have h2 : C / (log w / 2) = 2 * C / log w := by ring
    rw [h2] at h; exact h
  have hsum2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (log w' / log w) + (8 + 4 * C) / log w := by
    have h8 : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') ≤ Real.log (log w' / log w) + 8 / log w := hratio
    have h9 : 2 * C / log w + 2 * C / log w = 4 * C / log w := by ring
    have hstep : Real.log (Real.log (⌈w'⌉₊ : ℝ) / X') + C / X' + C / X' ≤
        Real.log (log w' / log w) + (8 + 4 * C) / log w := by
      rw [add_div]
      simp only [div_eq_mul_inv] at h8 hC1 h9 ⊢
      linarith [h8, hC1, h9]
    exact hsum.trans hstep
  have hT : (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 6 / log w := by
    have hprod := extra_factor_tail_f S w hw
      (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
    have hbern := one_add_sum_le_prod_f S (fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      (fun p hp => by
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
        apply div_nonneg zero_le_one
        nlinarith)
    have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos hw0) (by linarith)
    linarith
  have hsumsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 12 / log w := by
    have hle : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      rw [div_le_div_iff₀ (by nlinarith [h3]) (by nlinarith [h3])]
      nlinarith
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ S, 2 / ((p : ℝ) * ((p : ℝ) - 2)) :=
          Finset.sum_le_sum hle
      _ = 2 * (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ 12 / log w := by
          simp only [div_eq_mul_inv] at hT ⊢
          linarith
  have hfin : (8 + 4 * C) / log w + 2 * (12 / log w) ≤ K4 / log w := by
    have h24 : 2 * (12 / log w) = 24 / log w := by ring
    rw [h24, ← add_div, hK4]
    have hEq : (8 + 4 * C) + 24 = 32 + 4 * C := by ring
    rw [hEq]
  have hlogprod : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (log w' / log w) + K4 / log w := by
    have hne : ∀ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      exact inv_ne_zero (by
        intro h
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0] at h
        linarith)
    rw [Real.log_prod hne]
    have hterm : ∀ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
      intro p hp
      rw [Real.log_inv]
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
      have hx : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith [h3])]
        linarith
      have h := neg_log_one_sub_le_f (x := 1 / (p : ℝ))
        (div_nonneg zero_le_one (by linarith [h3])) hx
      have h3' : 2 * (1 / (p : ℝ)) ^ 2 = 2 / (p : ℝ) ^ 2 := by ring
      rw [h3'] at h
      exact h
    have h1 := mul_le_mul_of_nonneg_left hsumsq (by norm_num : (0:ℝ) ≤ 2)
    calc (∑ p ∈ S, Real.log ((1 - 1 / (p : ℝ))⁻¹))
        ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, 1 / (p : ℝ)) + 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ (Real.log (log w' / log w) + (8 + 4 * C) / log w) + 2 * (12 / log w) := by
          simp only [div_eq_mul_inv] at hsum2 h1 ⊢
          linarith [hsum2, h1]
      _ ≤ Real.log (log w' / log w) + K4 / log w := by
          simp only [div_eq_mul_inv] at hfin ⊢
          linarith [hfin]
  have hpos' : ∀ p ∈ S, (0 : ℝ) < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_pos, sub_pos, div_lt_one hp0]
    linarith
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := Finset.prod_pos hpos'
  have hld : Real.log (log w' / log w) = Real.log (log w') - Real.log (log w) :=
    Real.log_div hL'.ne' hL.ne'
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (log w' / log w) * Real.exp (K4 / log w) := by
    have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ =
        Real.exp (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹)) := (Real.exp_log hprodpos).symm
    rw [h1, ← Real.exp_log (div_pos hL' hL), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact hlogprod
  rcases le_total K4 (log w) with hcase | hcase
  · have hexp : Real.exp (K4 / log w) ≤ 1 + 2 * (K4 / log w) :=
      exp_le_one_add_two_mul_f (div_nonneg hK4nn hL.le) ((div_le_one hL).mpr hcase)
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : 2 * (K4 / log w) ≤ ((C6 + 2) * K4) / log w := by
        rw [show 2 * (K4 / log w) = (2 * K4) / log w by ring, div_le_div_iff₀ hL hL]
        have h0 : 0 ≤ K4 * log w := mul_nonneg hK4nn hL.le
        nlinarith [hC6pos, h0]
      linarith [hexp, hK]
    exact hprod_le.trans hgoal
  · have hlog2gt : 6931471803 / 10000000000 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      rw [show (6931471803 / 10000000000 : ℝ) = 0.6931471803 by norm_num]; exact h
    have hC6' : Real.exp (K4 / log w) ≤ C6 := by
      rw [hC6]
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ hL (log_pos (by norm_num))]
      have hlog2w : Real.log 2 ≤ log w := log_le_log (by norm_num) hw
      nlinarith [hK4nn, hlog2w]
    have hgoal : (log w' / log w) * Real.exp (K4 / log w) ≤
        (log w' / log w) * (1 + ((C6 + 2) * K4) / log w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : C6 ≤ 1 + ((C6 + 2) * K4) / log w := by
        have h1 : C6 * log w ≤ (C6 + 2) * K4 := by
          have h0 : 0 ≤ C6 * (K4 - log w) := mul_nonneg hC6pos.le (by linarith)
          nlinarith
        have h2 : C6 ≤ ((C6 + 2) * K4) / log w := (le_div_iff₀ hL).mpr h1
        linarith
      linarith [hC6', hK]
    exact hprod_le.trans hgoal

set_option maxHeartbeats 800000 in
/- The totient-weighted LinearDensity product bound, combining the block bound and the
convergent tail. -/

private theorem linearDensity_prod_f :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := mertens_block_inv_f
  refine ⟨K1 + 6 + K1 * 6 / log 2, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hL : 0 < log w := log_pos (by linarith)
  have hL' : 0 < log w' := log_pos (by linarith)
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp =>
      local_factor_split_f (by exact_mod_cast (hS p hp).2.1))
  have hA := hM S w w' hw hww'
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, (hS p hp).2.2.2⟩)
  have hB := extra_factor_tail_f S w hw
    (fun p hp => ⟨(hS p hp).1, by have h3 := (hS p hp).2.1; omega, (hS p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + 6 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + 6 + K1 * 6 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * 6 / log w / log w ≤ K1 * 6 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
            (log_le_log (by norm_num) hw)
        have e1 : (1 + K1 / log w) * (1 + 6 / log w) =
            1 + (K1 + 6) / log w + K1 * 6 / log w / log w := by
          field_simp; ring
        have e2 : 1 + (K1 + 6 + K1 * 6 / log 2) / log w =
            1 + (K1 + 6) / log w + K1 * 6 / log 2 / log w := by
          field_simp; ring
        rw [e1, e2]; linarith

/-! ### Jurkat--Richert upper bound for one prime coordinate

Each summand of `sieveTerms N i`, `i ∈ {1,2,3}`, is a Mathlib `BoundingSieve`: the difference
sequence `primeSequence N` restricted to multiples of the prime `p`, with `nu d = 1/φ(d)`, total
mass `π N / (p-1)` and Rosser weights at level `D = N^{1/2}/(log N)^B/p`.  The Jurkat--Richert
upper bound `jr_upper` of `LeanLab.AlmostPrimeSums.Decomp1527b` (sorry free in this file's
closure) then bounds the count by its main term plus the divisor weighted remainder. -/

private theorem b349_PS_squarefree_p (N : ℕ) (z : ℝ) :
    Squarefree (∏ p ∈ Wu41.PS N 0 z, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Wu41.mem_PS.mp hp).1 (Wu41.mem_PS.mp hq).1).mpr hpq)
  · intro p hp
    exact (Wu41.mem_PS.mp hp).1.squarefree

private theorem b349_PS_primeFactors_p (N : ℕ) (z : ℝ) :
    (∏ p ∈ Wu41.PS N 0 z, p).primeFactors = Wu41.PS N 0 z :=
  Nat.primeFactors_prod (fun p hp => (Wu41.mem_PS.mp hp).1)

private theorem b349_PS_ge_three_p (N : ℕ) (z : ℝ) (hN : Even N) {p : ℕ}
    (hp : p ∈ (∏ p ∈ Wu41.PS N 0 z, p).primeFactors) : 3 ≤ p := by
  rw [b349_PS_primeFactors_p N z] at hp
  have hcop := (Wu41.mem_PS.mp hp).2.2.2
  have hpP := (Wu41.mem_PS.mp hp).1
  by_contra hlt
  have hp2 : 2 ≤ p := hpP.two_le
  have h2 : p = 2 := by omega
  subst h2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (even_iff_two_dvd.mp hN)

private theorem b349_PS_three_le_p (N : ℕ) (z : ℝ) (hN : Even N) {p : ℕ}
    (hp : p ∈ Wu41.PS N 0 z) : 3 ≤ p := by
  have hpP := (Wu41.mem_PS.mp hp).1
  have hcop := (Wu41.mem_PS.mp hp).2.2.2
  by_contra hlt
  have h2 : p = 2 := by have := hpP.two_le; omega
  subst h2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop (even_iff_two_dvd.mp hN)

private theorem b349_sifted_primorial_p {N n : ℕ} {z : ℝ}
    (h : Wu41.Sifted N z n) : Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 := by
  by_contra hne
  obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := Nat.dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  obtain ⟨r, hrPS, hqr⟩ := (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mp hqP
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hqprime (Wu41.mem_PS.mp hrPS).1).mp hqr
  have hrq : q ∈ Wu41.PS N 0 z := by rw [hqeq]; exact hrPS
  have hr := Wu41.mem_PS.mp hrq
  have hqn : ¬ q ∣ n := h q hqprime hr.2.2.1 ((Nat.Prime.coprime_iff_not_dvd hqprime).mp hr.2.2.2)
  exact hqn (Nat.dvd_trans hqdvd (Nat.gcd_dvd_left _ _))

private theorem b349_gcd_one_iff_sifted_p {N n : ℕ} {z : ℝ} :
    Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) = 1 ↔ Wu41.Sifted N z n := by
  constructor
  · intro hgcd q hqprime hqz hqN
    by_contra hqdvd
    have hqP : q ∣ ∏ p ∈ Wu41.PS N 0 z, p := by
      apply (Prime.dvd_finsetProd_iff hqprime.prime (fun p => p)).mpr
      refine ⟨q, ?_, dvd_refl q⟩
      rw [Wu41.mem_PS]
      exact ⟨hqprime, Nat.cast_nonneg q, hqz, (Nat.Prime.coprime_iff_not_dvd hqprime).mpr hqN⟩
    have hqgcd : q ∣ Nat.gcd n (∏ p ∈ Wu41.PS N 0 z, p) := Nat.dvd_gcd hqdvd hqP
    rw [hgcd] at hqgcd
    exact Nat.Prime.ne_one hqprime (Nat.eq_one_of_dvd_one hqgcd)
  · intro hS
    exact b349_sifted_primorial_p hS

private theorem b349_gcd_one_iff_sifted_p' {N n : ℕ} {z : ℝ} :
    Nat.gcd (∏ p ∈ Wu41.PS N 0 z, p) n = 1 ↔ Wu41.Sifted N z n := by
  rw [Nat.gcd_comm]
  exact b349_gcd_one_iff_sifted_p

/-- The sieve problem of one prime coordinate: support the multiples of `m` among the
difference sequence, primorial of the primes below `z`, density `nu d = 1/φ(d)`, and total
mass `π N / (m-1)` so that `rem d` is exactly the Bombieri--Vinogradov discrepancy. -/
private theorem b349_sieve_instance_p (N m : ℕ) (z : ℝ) (hE : Even N) :
    ∃ s : BoundingSieve,
      s.support = (primeSequence N).filter (fun a => m ∣ a) ∧
      s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p ∧
      s.weights = (fun _ => 1) ∧
      s.totalMass = (Nat.primeCounting N : ℝ) / ((m : ℝ) - 1) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      (∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) ∧
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = Task363.localDensity N z := by
  classical
  set P : ℕ := ∏ p ∈ Wu41.PS N 0 z, p with hP
  have hsq : Squarefree P := by rw [hP]; exact b349_PS_squarefree_p N z
  have hpf : P.primeFactors = Wu41.PS N 0 z := by rw [hP]; exact b349_PS_primeFactors_p N z
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by simp [nu], fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]
    push_cast
    rw [one_div_mul_one_div]
  refine ⟨BoundingSieve.mk ((primeSequence N).filter (fun a => m ∣ a)) P hsq (fun _ => 1)
    (fun _ => zero_le_one) ((Nat.primeCounting N : ℝ) / ((m : ℝ) - 1)) nu hnu_mult ?_ ?_,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp hpd
    have hp3 : 3 ≤ p :=
      b349_PS_ge_three_p N z hE (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  · intro p hp hpd
    have hp3 : 3 ≤ p :=
      b349_PS_ge_three_p N z hE (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)
    rw [hnu, Nat.totient_prime hp]
    have h2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]
    linarith
  · intro p hp
    have hpp : p.Prime := by
      have hmem : p ∈ P.primeFactors := hp
      rw [hpf] at hmem
      exact (Wu41.mem_PS.mp hmem).1
    show nu p = 1 / ((p : ℝ) - 1)
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  · intro d _
    show nu d = 1 / (d.totient : ℝ)
    rw [hnu]
  · show (∏ p ∈ P.primeFactors, (1 - nu p)) = Task363.localDensity N z
    rw [Task363.localDensity, hpf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := (Wu41.mem_PS.mp hp).1
    rw [hnu, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]

/-- The sifted sum of the sieve problem of one prime coordinate is the sifted count `Wu41.S`. -/
private theorem b349_siftedSum_p (N m : ℕ) (z : ℝ) (s : BoundingSieve)
    (hsupp : s.support = (primeSequence N).filter (fun a => m ∣ a))
    (hsP : s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p)
    (hwt : s.weights = (fun _ => 1)) :
    s.siftedSum = ((Wu41.S (primeSequence N) m N z : ℕ) : ℝ) := by
  rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite, hsupp, hsP]
  rw [Finset.sum_filter]
  have hcongr : ∀ a ∈ primeSequence N,
      (if m ∣ a then s.weights a * (if Nat.gcd (∏ p ∈ Wu41.PS N 0 z, p) a = 1 then 1 else 0)
        else 0) =
      (if m ∣ a ∧ Wu41.Sifted N z a then (1 : ℝ) else 0) := by
    intro a _
    simp only [hwt]
    by_cases hm : m ∣ a
    · by_cases hs : Wu41.Sifted N z a
      · rw [if_pos hm, if_pos (b349_gcd_one_iff_sifted_p'.mpr hs), if_pos ⟨hm, hs⟩]
        norm_num
      · rw [if_pos hm, if_neg (fun h => hs (b349_gcd_one_iff_sifted_p'.mp h)),
          if_neg (fun h => hs h.2)]
        norm_num
    · rw [if_neg hm, if_neg (fun h => hm h.1)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
  rfl


/-- The `d`-th remainder of the one-coordinate sieve problem is the discrepancy of the count of
the difference sequence in the progression `0 mod m d` against `π N / φ(m d)`. -/
private theorem b349_rem_le_p (N m : ℕ) (z : ℝ) (s : BoundingSieve) (hm : m.Prime)
    (hmz : z ≤ (m : ℝ))
    (hsupp : s.support = (primeSequence N).filter (fun a => m ∣ a))
    (hsP : s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p)
    (hwt : s.weights = (fun _ => 1))
    (hX : s.totalMass = (Nat.primeCounting N : ℝ) / ((m : ℝ) - 1))
    (hnu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ))
    {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) :
    |s.rem d| ≤ |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) -
      ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| := by
  have hdvd : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hd).1
  have hP0 : s.prodPrimes ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hP0 (Nat.zero_dvd.mp hdvd)
  have hmnd : ¬ m ∣ d := by
    intro hmd
    have hdP : m ∣ s.prodPrimes := Nat.dvd_trans hmd hdvd
    have hmem : m ∈ s.prodPrimes.primeFactors := Nat.mem_primeFactors.mpr ⟨hm, hdP, hP0⟩
    rw [hsP, b349_PS_primeFactors_p] at hmem
    have hlt := (Wu41.mem_PS.mp hmem).2.2.1
    linarith
  have hcop : m.Coprime d := (Nat.Prime.coprime_iff_not_dvd hm).mpr hmnd
  have hmult : s.multSum d = (((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) := by
    simp only [BoundingSieve.multSum, hsupp, hwt]
    rw [Finset.sum_filter]
    have key : ∀ a ∈ primeSequence N,
        (if m ∣ a then (if d ∣ a then (1 : ℝ) else 0) else 0) =
          (if m * d ∣ a then (1 : ℝ) else 0) := by
      intro a _
      by_cases h1 : m ∣ a
      · by_cases h2 : d ∣ a
        · have h3 : m * d ∣ a := by
            obtain ⟨k, rfl⟩ := h1
            have hdm : d ∣ k * m := by rw [mul_comm]; exact h2
            have hdk : d ∣ k := hcop.symm.dvd_of_dvd_mul_right hdm
            obtain ⟨j, rfl⟩ := hdk
            exact ⟨j, by ring⟩
          rw [if_pos h1, if_pos h2, if_pos h3]
        · have h3 : ¬ m * d ∣ a := fun h =>
            h2 (Nat.dvd_trans (Nat.dvd_mul_left d m) h)
          rw [if_pos h1, if_neg h2, if_neg h3]
      · have h3 : ¬ m * d ∣ a := fun h => h1 (Nat.dvd_trans (Nat.dvd_mul_right m d) h)
        rw [if_neg h1, if_neg h3]
    rw [Finset.sum_congr rfl key, Finset.sum_boole]
  have hphi : ((m * d).totient : ℝ) = ((m : ℝ) - 1) * (d.totient : ℝ) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hm, Nat.cast_mul, Nat.cast_sub hm.one_lt.le,
      Nat.cast_one]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm.one_lt
  have hphi0 : (0 : ℝ) < (d.totient : ℝ) := by
    have := Nat.totient_pos.mpr (by omega : 0 < d)
    exact_mod_cast this
  simp only [BoundingSieve.rem, hmult, hnu d hd, hX, hphi]
  have : (1 / (d.totient : ℝ)) * ((Nat.primeCounting N : ℝ) / ((m : ℝ) - 1)) =
      (Nat.primeCounting N : ℝ) / (((m : ℝ) - 1) * (d.totient : ℝ)) := by
    field_simp
  rw [this]

/-- The Rosser remainder sum of one prime coordinate is bounded by the full squarefree
progression discrepancy below the sieve level. -/
private theorem b349_rem_sum_le_p (N m : ℕ) (z D : ℝ) (s : BoundingSieve) (hm : m.Prime)
    (hmz : z ≤ (m : ℝ))
    (hsupp : s.support = (primeSequence N).filter (fun a => m ∣ a))
    (hsP : s.prodPrimes = ∏ p ∈ Wu41.PS N 0 z, p)
    (hwt : s.weights = (fun _ => 1))
    (hX : s.totalMass = (Nat.primeCounting N : ℝ) / ((m : ℝ) - 1))
    (hnu : ∀ d ∈ s.prodPrimes.divisors, s.nu d = 1 / (d.totient : ℝ)) :
    ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| ≤
      ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| := by
  have h1 : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) -
          ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| :=
    Finset.sum_le_sum (fun d hd =>
      b349_rem_le_p N m z s hm hmz hsupp hsP hwt hX hnu (Finset.mem_filter.mp hd).1)
  have h2 : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D),
        |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) -
          ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| ≤
      ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hdvdF, hdD⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdvd, hdne⟩ := Nat.mem_divisors.mp hdvdF
      have hP0 : s.prodPrimes ≠ 0 := hdne
      have hsq : Squarefree d := BoundingSieve.squarefree_of_mem_divisors_prodPrimes (d := d)
        (by simp only [Nat.mem_divisors]; exact ⟨hdvd, hP0⟩)
      have hlt : d < ⌈D⌉₊ := Nat.lt_ceil.mpr hdD
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, hsq, ?_⟩
      intro q hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
      have hqP : q ∈ s.prodPrimes.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqprime, Nat.dvd_trans hqd hdvd, hP0⟩
      rw [hsP, b349_PS_primeFactors_p] at hqP
      exact ⟨(Wu41.mem_PS.mp hqP).2.2.1, (Wu41.mem_PS.mp hqP).2.2.2⟩
    · intro d _ _
      exact abs_nonneg _
  linarith

/-- `F` is bounded on the sieve range `[2,5]`. -/
private theorem b349_F_compact_bound (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 2 ≤ u → u ≤ 5 → |F u| ≤ M := by
  have hc : ContinuousOn F (Set.Icc (2 : ℝ) 5) :=
    h.1.mono (by intro u hu; exact lt_of_lt_of_le (by norm_num) hu.1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u h2 h5 => ?_⟩
  have hb := hC u (Set.mem_Icc.mpr ⟨h2, h5⟩)
  rw [Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left C 1)

/-- The linear sieve upper function is positive on the positive axis. -/
private theorem b349_Fsieve_pos {u : ℝ} (hu0 : 0 < u) :
    0 < LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve u := by
  rw [LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve]
  by_cases h3 : u ≤ 3
  · rw [if_pos h3]
    positivity
  · rw [if_neg h3]
    have hu3 : 3 < u := lt_of_not_ge h3
    have hfac : (0 : ℝ) < 2 * exp eulerMascheroniConstant / u := by positivity
    have hint : 0 ≤ ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      have hlog : 0 ≤ log (t - 1) := Real.log_nonneg (by linarith [ht.1])
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      positivity
    have h1 : 0 < 1 + ∫ t in (2 : ℝ)..(u - 1), log (t - 1) / t := by linarith
    exact mul_pos hfac h1


/-- A small power saving is absorbed by an arbitrary positive budget at a large level. -/
private theorem b349_rpow_neg_third_le {t C δ : ℝ} (ht : 0 < t) (hC : 0 < C) (hδ : 0 < δ)
    (h : (C / δ) ^ 3 ≤ t) : C * t ^ (-(1 / 3 : ℝ)) ≤ δ := by
  have hcd : 0 < C / δ := div_pos hC hδ
  rw [Real.rpow_neg_eq_inv_rpow]
  have h1 : t⁻¹ ^ (1 / 3 : ℝ) ≤ ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.mpr ht.le) (by rwa [inv_le_inv₀ ht (pow_pos hcd 3)]) (by norm_num)
  have h2 : ((C / δ) ^ 3)⁻¹ ^ (1 / 3 : ℝ) = δ / C := by
    rw [Real.inv_rpow (pow_nonneg hcd.le 3), ← Real.rpow_natCast, ← Real.rpow_mul hcd.le]
    norm_num
  have h3 : C * (t⁻¹ ^ (1 / 3 : ℝ)) ≤ C * (δ / C) :=
    mul_le_mul_of_nonneg_left (by rw [h2] at h1; exact h1) hC.le
  have h4 : C * (δ / C) = δ := by rw [mul_comm, div_mul_cancel₀ δ hC.ne']
  linarith

/-- The pure arithmetic of replacing `π N` by `N / log N` inside the main term. -/
private theorem b349_absorb (X Y Fs CL M η : ℝ) (hη : 0 < η) (hM0 : 0 ≤ M)
    (hY0 : 0 ≤ Y) (hCL0 : 0 ≤ CL) (hFsCL : 0 ≤ Fs + CL) (hFs0 : 0 ≤ Fs)
    (hFle : Fs ≤ M) (hCL : CL ≤ η / 4)
    (hpi : X ≤ Y * (1 + min (η / (4 * (M + 1))) 1)) :
    X * (Fs + CL) ≤ Y * (Fs + η) := by
  have hε1 : min (η / (4 * (M + 1))) 1 ≤ η / (4 * (M + 1)) := min_le_left _ _
  have hε2 : min (η / (4 * (M + 1))) 1 ≤ 1 := min_le_right _ _
  have hden : (0 : ℝ) < 4 * (M + 1) := by positivity
  have hA : min (η / (4 * (M + 1))) 1 * Fs ≤ η / 4 := by
    have h1 : min (η / (4 * (M + 1))) 1 * Fs ≤ η / (4 * (M + 1)) * M :=
      mul_le_mul hε1 hFle hFs0 (by positivity)
    have h2 : η / (4 * (M + 1)) * M ≤ η / 4 := by
      calc η / (4 * (M + 1)) * M = η * M / (4 * (M + 1)) := by ring
        _ ≤ η * (M + 1) / (4 * (M + 1)) := by
            apply div_le_div_of_nonneg_right _ hden.le
            nlinarith
        _ = η / 4 := by field_simp
    linarith
  have hB : min (η / (4 * (M + 1))) 1 * CL ≤ η / 4 := by
    have h1 : min (η / (4 * (M + 1))) 1 * CL ≤ 1 * CL := mul_le_mul_of_nonneg_right hε2 hCL0
    linarith
  have hcore : (1 + min (η / (4 * (M + 1))) 1) * (Fs + CL) ≤ Fs + η := by
    have hdist : min (η / (4 * (M + 1))) 1 * (Fs + CL) =
        min (η / (4 * (M + 1))) 1 * Fs + min (η / (4 * (M + 1))) 1 * CL := by ring
    rw [add_mul, one_mul, hdist]
    linarith
  calc X * (Fs + CL) ≤ Y * (1 + min (η / (4 * (M + 1))) 1) * (Fs + CL) :=
        mul_le_mul_of_nonneg_right hpi hFsCL
    _ = Y * ((1 + min (η / (4 * (M + 1))) 1) * (Fs + CL)) := by ring
    _ ≤ Y * (Fs + η) := mul_le_mul_of_nonneg_left hcore hY0

/-- The sieve level of a prime coordinate is beyond every fixed bound. -/
private theorem b349_log_level_large {B c A : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p : ℕ, 1 ≤ p → ((p : ℝ) ≤ (N : ℝ) ^ (1 / 2 - c)) →
      A ≤ log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) := by
  have hsmall := b349_loss_tendsto B
  have hlt : ∀ᶠ N : ℕ in atTop, B * (log (log (N : ℝ)) / log (N : ℝ)) ≤ c / 2 :=
    hsmall.eventually (eventually_le_nhds (by linarith))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hlt
  have hlog : Tendsto (fun N : ℕ => (c / 2) * log (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < c / 2)
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (hlog.eventually_ge_atTop A)
  refine ⟨max 2 (max N1 N2), fun N hN p hp1 hp2 => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN2' : N2 ≤ N := le_trans (le_max_right N1 N2) (le_trans (le_max_right 2 _) hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsplit : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) =
      (1 / 2) * log (N : ℝ) - B * log (log (N : ℝ)) - log (p : ℝ) := by
    rw [Real.log_div (by positivity) hp0.ne',
      Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hlN B).ne',
      Real.log_rpow hNpos, Real.log_rpow hlN]
  have hlp : log (p : ℝ) ≤ (1 / 2 - c) * log (N : ℝ) := by
    have h := Real.log_le_log hp0 hp2
    rwa [Real.log_rpow hNpos] at h
  have hBc : B * log (log (N : ℝ)) ≤ c / 2 * log (N : ℝ) := by
    have h1 := hN1 N hN1'
    have heq : B * (log (log (N : ℝ)) / log (N : ℝ)) * log (N : ℝ) = B * log (log (N : ℝ)) := by
      field_simp
    rw [← heq]
    exact mul_le_mul_of_nonneg_right h1 hlN.le
  have hA := hN2 N hN2'
  rw [hsplit]
  linarith

/-- The logarithmic sieve level loss is eventually below any fixed multiple of `log N`. -/
private theorem b349_shift_small {B d : ℝ} (hB : 0 < B) (hd : 0 < d) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → B * log (log (N : ℝ)) ≤ d * log (N : ℝ) := by
  have hsmall := b349_loss_tendsto B
  have hlt : ∀ᶠ N : ℕ in atTop, B * (log (log (N : ℝ)) / log (N : ℝ)) ≤ d :=
    hsmall.eventually (eventually_le_nhds hd)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hlt
  refine ⟨max 2 N0, fun N hN => ?_⟩
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h1 := hN0 N (le_trans (le_max_right _ _) hN)
  have heq : B * (log (log (N : ℝ)) / log (N : ℝ)) * log (N : ℝ) = B * log (log (N : ℝ)) := by
    field_simp
  rw [← heq]
  exact mul_le_mul_of_nonneg_right h1 hlog.le


/-- One prime coordinate: the sifted count is bounded by the finite main term plus the
divisor weighted remainder sum. -/
private theorem b349_sieve_bound_p (F : ℝ → ℝ) (K C M η : ℝ) (hC : 0 < C) (hη : 0 < η)
    (hM0 : 0 ≤ M)
    (hjr : ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) →
      LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K → 0 ≤ s.totalMass →
      s.siftedSum ≤ s.totalMass * ((∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) +
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|)
    (N m : ℕ) (z D : ℝ) (s : BoundingSieve) (hE : Even N)
    (hz2 : 2 ≤ z) (hzD : z ≤ D) (hDz5 : D ≤ z ^ 5) (hDpos : 0 < D)
    (hu2 : 2 ≤ log D / log z)
    (hPsmall : ∀ q ∈ s.prodPrimes.primeFactors, (q : ℝ) < z)
    (hLDs : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K)
    (hX0 : 0 ≤ s.totalMass)
    (hsV : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = Task363.localDensity N z)
    (hsS : s.siftedSum = ((Wu41.S (primeSequence N) m N z : ℕ) : ℝ))
    (hsX : s.totalMass = (Nat.primeCounting N : ℝ) / ((m : ℝ) - 1))
    (hsR : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| ≤
      ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))|)
    (hm1 : 0 < (m : ℝ) - 1)
    (hFs : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (log D / log z) = F (log D / log z))
    (hFabs : |F (log D / log z)| ≤ M)
    (hpi : (Nat.primeCounting N : ℝ) ≤
      (N : ℝ) / log N * (1 + min (η / (4 * (M + 1))) 1))
    (hCL : C * log D ^ (-(1 / 3 : ℝ)) ≤ η / 4) :
    ((Wu41.S (primeSequence N) m N z : ℕ) : ℝ) ≤
      (N : ℝ) / log N * (Task363.localDensity N z / ((m : ℝ) - 1) *
        (F (log D / log z) + η)) + ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| := by
  have hVpos : 0 < Task363.localDensity N z := Task363.localDensity_pos hE z
  have hY0 : 0 ≤ (N : ℝ) / log N := by
    rcases Nat.lt_or_ge 1 N with h | h
    · have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast h)
      positivity
    · have hN01 : N = 0 ∨ N = 1 := by omega
      rcases hN01 with rfl | rfl <;> simp
  have hD1 : 1 < D := lt_of_lt_of_le (by linarith : (1 : ℝ) < z) hzD
  have hCL0 : 0 ≤ C * log D ^ (-(1 / 3 : ℝ)) := by
    have : 0 < log D ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (log_pos hD1) _
    positivity
  have hFpos : 0 ≤ F (log D / log z) := by
    have h1 : 0 < LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve (log D / log z) :=
      b349_Fsieve_pos (u := log D / log z) (by linarith)
    rw [hFs] at h1
    exact h1.le
  have hFle : F (log D / log z) ≤ M := (abs_le.mp hFabs).2
  have hFsCL : 0 ≤ F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)) := by linarith
  have h1 := hjr s z D hz2 hzD hDz5 hPsmall hLDs hX0
  rw [hsS, hsV, hFs] at h1
  have h2 : s.totalMass * (Task363.localDensity N z *
      (F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d| ≤
      s.totalMass * (Task363.localDensity N z *
        (F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) + ∑ d ∈ (Finset.range ⌈D⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => m * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((m * d).totient : ℝ))| := by
    linarith
  have h3 : s.totalMass * (Task363.localDensity N z *
      (F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) =
      (Task363.localDensity N z / ((m : ℝ) - 1)) *
        ((Nat.primeCounting N : ℝ) *
          (F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) := by
    rw [hsX]
    field_simp
  have h4 : (Task363.localDensity N z / ((m : ℝ) - 1)) *
      ((Nat.primeCounting N : ℝ) *
        (F (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) ≤
      (Task363.localDensity N z / ((m : ℝ) - 1)) *
        ((N : ℝ) / log N * (F (log D / log z) + η)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact b349_absorb (Nat.primeCounting N : ℝ) ((N : ℝ) / log N)
      (F (log D / log z)) (C * log D ^ (-(1 / 3 : ℝ))) M η hη hM0 hY0 hCL0 hFsCL hFpos hFle hCL hpi
  have h5 : (Task363.localDensity N z / ((m : ℝ) - 1)) *
      ((N : ℝ) / log N * (F (log D / log z) + η)) =
      (N : ℝ) / log N * (Task363.localDensity N z / ((m : ℝ) - 1) *
        (F (log D / log z) + η)) := by ring
  linarith


/-- The per-prime Jurkat--Richert step for the first ordinary coordinate, sifting level `p`. -/
private theorem b349_sieve_p_one (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ p : ℕ, p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2) →
        ((Wu41.S (primeSequence N) p N (p : ℝ) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (p : ℝ) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) + ε)) +
          ∑ d ∈ (Finset.range ⌈((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < p ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((p * d).totient : ℝ))| := by
  intro ε hε B hB
  obtain ⟨K, hK, hLD⟩ := linearDensity_prod_f
  obtain ⟨C, hC, hjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hK
  obtain ⟨M, hMpos, hM⟩ := b349_F_compact_bound F f h
  obtain ⟨Npi, hNpi⟩ := b349_pi_le_of_eps (min (ε / (4 * (M + 1))) 1) (lt_min (by positivity) one_pos)
  obtain ⟨Nlev, hNlev⟩ := b349_log_level_large (B := B) hB (c := 1 / 8) (A := (4 * C / ε) ^ 3) (by norm_num)
  obtain ⟨Nsh, hNsh⟩ := b349_shift_small (B := B) hB (d := 1 / 500) (by norm_num)
  refine ⟨4096 + Npi + Nlev + Nsh, fun N hE hN p hp => ?_⟩
  have h4096 : 4096 ≤ N := by omega
  have hNpi' : Npi ≤ N := by omega
  have hNlev' : Nlev ≤ N := by omega
  have hNsh' : Nsh ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlN1 : (1 : ℝ) ≤ log (N : ℝ) := by
    have h3 : (1 : ℝ) ≤ log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have h4 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h4]
  have hllN : 0 ≤ log (log (N : ℝ)) := Real.log_nonneg hlN1
  obtain ⟨hpprime, hpge, hplt, hpcop⟩ := Wu41.mem_PS.mp hp
  have hp1 : 1 ≤ p := hpprime.one_le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hband := b349_band_log_mem hN2 hp
  have hlpκ : kappa1 * log (N : ℝ) ≤ log (p : ℝ) := by
    have := hband.1; rw [le_div_iff₀ hlN] at this; linarith
  have hlps : log (p : ℝ) ≤ kappa2 * log (N : ℝ) := by
    have := hband.2; rw [div_le_iff₀ hlN] at this; linarith
  have hBll := hNsh N hNsh'
  have hsplit : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) =
      (1 / 2) * log (N : ℝ) - B * log (log (N : ℝ)) - log (p : ℝ) := by
    rw [Real.log_div (by positivity) (by linarith : (p : ℝ) ≠ 0),
      Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hlN B).ne',
      Real.log_rpow hNpos, Real.log_rpow hlN]
  have hDpos : (0 : ℝ) < ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) :=
    div_pos (div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlN B))
      (by exact_mod_cast (show 0 < p by omega))
  have hu_low : 2 ≤ log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ) := by
    rw [hsplit, le_div_iff₀ hlp]
    have hk : 3 * kappa2 + 1 / 500 ≤ 1 / 2 := by norm_num [kappa2]
    nlinarith [hlps, hBll, hk, hlN]
  have hu_high : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ) ≤ 5 := by
    rw [hsplit, div_le_iff₀ hlp]
    have hk : 6 * kappa1 = 1 / 2 := by norm_num [kappa1]
    have h1 : (1 / 2) * log (N : ℝ) - log (p : ℝ) ≤ 5 * log (p : ℝ) := by nlinarith [hlpκ, hk]
    nlinarith [h1, mul_nonneg hB.le hllN]
  obtain ⟨s, hsupp, hsP, hwt, hsX, hsp, hsd, hsV⟩ := b349_sieve_instance_p N p (p : ℝ) hE
  have hsS := b349_siftedSum_p N p (p : ℝ) s hsupp hsP hwt
  have hsR := b349_rem_sum_le_p N p (p : ℝ) (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) s
    hpprime (le_refl _) hsupp hsP hwt hsX hsd
  have hLDs : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    rw [hsP, b349_PS_primeFactors_p]
    have hnu_eq : (∏ q ∈ (Wu41.PS N 0 (p : ℝ)).filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < w'),
        (1 - s.nu q)⁻¹) =
        ∏ q ∈ (Wu41.PS N 0 (p : ℝ)).filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < w'),
          (1 - 1 / ((q : ℝ) - 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [hsp q (by rw [hsP, b349_PS_primeFactors_p]; exact (Finset.mem_filter.mp hq).1)]
    rw [hnu_eq]
    apply hLD _ _ _ hw hww'
    intro q hq
    have hqPS : q ∈ Wu41.PS N 0 (p : ℝ) := (Finset.mem_filter.mp hq).1
    have hm := Wu41.mem_PS.mp hqPS
    have hqP : q ∈ (∏ r ∈ Wu41.PS N 0 (p : ℝ), r).primeFactors := by
      rw [b349_PS_primeFactors_p]; exact hqPS
    exact ⟨hm.1, b349_PS_ge_three_p N (p : ℝ) hE hqP,
      (Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2⟩
  have hPsmall : ∀ q ∈ s.prodPrimes.primeFactors, (q : ℝ) < (p : ℝ) := by
    intro q hq
    rw [hsP, b349_PS_primeFactors_p] at hq
    exact (Wu41.mem_PS.mp hq).2.2.1
  have hzD : (p : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) := by
    have h1 : 2 * log (p : ℝ) ≤ log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) := by
      rw [le_div_iff₀ hlp] at hu_low; linarith
    have h2 : ((p : ℝ)) ^ 2 = Real.exp (2 * log (p : ℝ)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (p : ℝ) ^ 2 by positivity), Real.log_pow]
      norm_num
    calc (p : ℝ) ≤ ((p : ℝ)) ^ 2 := by nlinarith
      _ = Real.exp (2 * log (p : ℝ)) := h2
      _ ≤ Real.exp (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ))) := Real.exp_le_exp.mpr h1
      _ = ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) := Real.exp_log hDpos
  have hDz5 : ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) ≤ ((p : ℝ)) ^ 5 := by
    have h1 : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) ≤ 5 * log (p : ℝ) := by
      rw [div_le_iff₀ hlp] at hu_high; linarith
    have h2 : ((p : ℝ)) ^ 5 = Real.exp (5 * log (p : ℝ)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (p : ℝ) ^ 5 by positivity), Real.log_pow]
      norm_num
    rw [← Real.exp_log hDpos, h2]
    exact Real.exp_le_exp.mpr h1
  have hFs : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve
      (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) =
      F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (p : ℝ)) :=
    (b349_F_eq_Fsieve F f h (by linarith) hu_high).symm
  have hCL : C * log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ ε / 4 := by
    have hlogD : 0 < log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) :=
      Real.log_pos (by linarith)
    apply b349_rpow_neg_third_le (t := log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)))
      hlogD hC (by positivity)
    have heq : C / (ε / 4) = 4 * C / ε := by field_simp
    rw [heq]
    exact hNlev N hNlev' p hp1
      (le_trans hplt.le (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [kappa2])))
  exact b349_sieve_bound_p F K C M ε hC hε hMpos.le hjr N p (p : ℝ)
    (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) s hE hp2 hzD hDz5 hDpos hu_low hPsmall
    hLDs (by rw [hsX]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)) hsV hsS hsX hsR
    (by linarith) hFs
    (hM _ hu_low hu_high) (hNpi N hNpi') hCL


/-- The per-prime Jurkat--Richert step for the second and third ordinary coordinates, where the
sifting level is the fixed `N^{1/12}`. -/
private theorem b349_sieve_p_two_three (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      ∀ p : ℕ, p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i) →
        ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
              log (basicSifting N p i)) + ε)) +
          ∑ d ∈ (Finset.range ⌈((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)⌉₊).filter (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < basicSifting N p i ∧ Nat.Coprime q N), |(((primeSequence N).filter (fun a => p * d ∣ a)).card : ℝ) - ((Nat.primeCounting N : ℝ) / ((p * d).totient : ℝ))| := by
  intro ε hε B hB
  obtain ⟨K, hK, hLD⟩ := linearDensity_prod_f
  obtain ⟨C, hC, hjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hK
  obtain ⟨M, hMpos, hM⟩ := b349_F_compact_bound F f h
  obtain ⟨Npi, hNpi⟩ := b349_pi_le_of_eps (min (ε / (4 * (M + 1))) 1) (lt_min (by positivity) one_pos)
  obtain ⟨Nlev, hNlev⟩ := b349_log_level_large (B := B) hB (c := 1 / 8) (A := (4 * C / ε) ^ 3) (by norm_num)
  obtain ⟨Nsh, hNsh⟩ := b349_shift_small (B := B) hB (d := 1 / 500) (by norm_num)
  refine ⟨4096 + Npi + Nlev + Nsh, fun N hE hN i hi p hp => ?_⟩
  have h4096 : 4096 ≤ N := by omega
  have hNpi' : Npi ≤ N := by omega
  have hNlev' : Nlev ≤ N := by omega
  have hNsh' : Nsh ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlN1 : (1 : ℝ) ≤ log (N : ℝ) := by
    have h3 : (1 : ℝ) ≤ log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have h4 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h4]
  have hllN : 0 ≤ log (log (N : ℝ)) := Real.log_nonneg hlN1
  obtain ⟨hpprime, hpge, hplt, hpcop⟩ := Wu41.mem_PS.mp hp
  have hp1 : 1 ≤ p := hpprime.one_le
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have hlp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hband := b349_band_log_mem hN2 hp
  have hlpκ : kappa1 * log (N : ℝ) ≤ log (p : ℝ) := by
    have := hband.1; rw [le_div_iff₀ hlN] at this; linarith
  have hlend : log (p : ℝ) ≤ basicEndpoint i * log (N : ℝ) := by
    have := hband.2; rw [div_le_iff₀ hlN] at this; linarith
  have hBll := hNsh N hNsh'
  have hi' : i = 2 ∨ i = 3 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hi
  have hsift : basicSifting N p i = (N : ℝ) ^ kappa1 := by
    rcases hi' with rfl | rfl <;> simp [basicSifting]
  have hend : basicEndpoint i ≤ 1 / 2 - 2 * kappa1 - 1 / 500 := by
    rcases hi' with rfl | rfl <;> norm_num [basicEndpoint, kappa1, sigma1, sigma2]
  have hsplit : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) =
      (1 / 2) * log (N : ℝ) - B * log (log (N : ℝ)) - log (p : ℝ) := by
    rw [Real.log_div (by positivity) (by linarith : (p : ℝ) ≠ 0),
      Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hlN B).ne',
      Real.log_rpow hNpos, Real.log_rpow hlN]
  have hDpos : (0 : ℝ) < ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) :=
    div_pos (div_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hlN B))
      (by exact_mod_cast (show 0 < p by omega))
  have hzpos : (0 : ℝ) < basicSifting N p i := by
    rw [hsift]; exact Real.rpow_pos_of_pos hNpos _
  have hlogz : log (basicSifting N p i) = kappa1 * log (N : ℝ) := by
    rw [hsift, Real.log_rpow hNpos]
  have hu_low : 2 ≤ log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
      log (basicSifting N p i) := by
    rw [hlogz, hsplit, le_div_iff₀ (mul_pos (by norm_num [kappa1] : (0 : ℝ) < kappa1) hlN)]
    have h1 : log (p : ℝ) + B * log (log (N : ℝ)) ≤ (1 / 2 - 2 * kappa1) * log (N : ℝ) := by
      nlinarith [hlend, hBll, hend, hlN]
    nlinarith [h1]
  have hu_high : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) /
      log (basicSifting N p i) ≤ 5 := by
    rw [hlogz, hsplit, div_le_iff₀ (mul_pos (by norm_num [kappa1] : (0 : ℝ) < kappa1) hlN)]
    have hk : 5 * kappa1 = 1 / 2 - kappa1 := by norm_num [kappa1]
    have h1 : (1 / 2) * log (N : ℝ) - log (p : ℝ) ≤ 5 * (kappa1 * log (N : ℝ)) := by
      nlinarith [hlpκ, hk]
    nlinarith [h1, mul_nonneg hB.le hllN]
  have hz2 : (2 : ℝ) ≤ basicSifting N p i := by
    rw [hsift]
    have h1 : (4096 : ℝ) ^ kappa1 = 2 := by
      rw [show kappa1 = (1 : ℝ) / 12 by norm_num [kappa1],
        show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h4096) (by norm_num [kappa1])
  obtain ⟨s, hsupp, hsP, hwt, hsX, hsp, hsd, hsV⟩ := b349_sieve_instance_p N p (basicSifting N p i) hE
  have hsS := b349_siftedSum_p N p (basicSifting N p i) s hsupp hsP hwt
  have hsR := b349_rem_sum_le_p N p (basicSifting N p i)
    (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) s
    hpprime (by rw [hsift]; linarith [hlpκ]) hsupp hsP hwt hsX hsd
  have hLDs : LeanLab.AlmostPrimeSums.Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    rw [hsP, b349_PS_primeFactors_p]
    have hnu_eq : (∏ q ∈ (Wu41.PS N 0 (basicSifting N p i)).filter
        (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < w'), (1 - s.nu q)⁻¹) =
        ∏ q ∈ (Wu41.PS N 0 (basicSifting N p i)).filter
          (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < w'), (1 - 1 / ((q : ℝ) - 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [hsp q (by rw [hsP, b349_PS_primeFactors_p]; exact (Finset.mem_filter.mp hq).1)]
    rw [hnu_eq]
    apply hLD _ _ _ hw hww'
    intro q hq
    have hqPS : q ∈ Wu41.PS N 0 (basicSifting N p i) := (Finset.mem_filter.mp hq).1
    have hm := Wu41.mem_PS.mp hqPS
    have hqP : q ∈ (∏ r ∈ Wu41.PS N 0 (basicSifting N p i), r).primeFactors := by
      rw [b349_PS_primeFactors_p]; exact hqPS
    exact ⟨hm.1, b349_PS_ge_three_p N (basicSifting N p i) hE hqP,
      (Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2⟩
  have hPsmall : ∀ q ∈ s.prodPrimes.primeFactors, (q : ℝ) < basicSifting N p i := by
    intro q hq
    rw [hsP, b349_PS_primeFactors_p] at hq
    exact (Wu41.mem_PS.mp hq).2.2.1
  have hzD : basicSifting N p i ≤ ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) := by
    have h1 : 2 * log (basicSifting N p i) ≤
        log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) := by
      rw [le_div_iff₀ (log_pos (by linarith : (1 : ℝ) < basicSifting N p i))] at hu_low
      linarith
    have h2 : (basicSifting N p i) ^ 2 = Real.exp (2 * log (basicSifting N p i)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (basicSifting N p i) ^ 2 by positivity), Real.log_pow]
      norm_num
    calc basicSifting N p i ≤ (basicSifting N p i) ^ 2 := by
          have h3 : (1 : ℝ) ≤ basicSifting N p i := by linarith
          nlinarith
      _ = Real.exp (2 * log (basicSifting N p i)) := h2
      _ ≤ Real.exp (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ))) := Real.exp_le_exp.mpr h1
      _ = ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) := Real.exp_log hDpos
  have hDz5 : ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ) ≤ (basicSifting N p i) ^ 5 := by
    have h1 : log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) ≤
        5 * log (basicSifting N p i) := by
      rw [div_le_iff₀ (log_pos (by linarith : (1 : ℝ) < basicSifting N p i))] at hu_high
      linarith
    have h2 : (basicSifting N p i) ^ 5 = Real.exp (5 * log (basicSifting N p i)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (basicSifting N p i) ^ 5 by positivity), Real.log_pow]
      norm_num
    rw [← Real.exp_log hDpos, h2]
    exact Real.exp_le_exp.mpr h1
  have hFs : LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve
      (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (basicSifting N p i)) =
      F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) / log (basicSifting N p i)) :=
    (b349_F_eq_Fsieve F f h (by linarith) hu_high).symm
  have hCL : C * log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ ε / 4 := by
    have hlogD : 0 < log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) :=
      Real.log_pos (by linarith)
    apply b349_rpow_neg_third_le (t := log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)))
      hlogD hC (by positivity)
    have heq : C / (ε / 4) = 4 * C / ε := by field_simp
    rw [heq]
    exact hNlev N hNlev' p hp1 (le_trans hplt.le (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by have := hend; norm_num [kappa1] at this ⊢; linarith)))
  exact b349_sieve_bound_p F K C M ε hC hε hMpos.le hjr N p (basicSifting N p i)
    (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (p : ℝ)) s hE hz2 hzD hDz5 hDpos hu_low hPsmall
    hLDs (by rw [hsX]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)) hsV hsS hsX hsR
    (by linarith) hFs
    (hM _ hu_low hu_high) (hNpi N hNpi') hCL
/-- LEAF: Wu 2004 page 39, the linear sieve upper bound before 10.3, applied to
A_p with sifting level p and level of distribution D over p, D equal square root N
over log N to B; Iwaniec and Jurkat Richert linear sieve, Wu Lemma 2.1 type input,
with pi N replaced by N over log N inside the uniform error eta. Class HARD. -/
theorem leaf_sieve_one (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
        ((Wu41.S (primeSequence N) p N (basicSifting N p 1) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p 1)) + η)) +
          sieveRemainder N p (basicSifting N p 1)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  intro η hη B hB
  obtain ⟨N0, hN0⟩ := b349_sieve_p_one F f h η hη B hB
  refine ⟨N0, fun N hE hN p hp => ?_⟩
  have hpc : Nat.primeCounting N = ((Finset.range (N + 1)).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting N, Nat.primesLE_eq_filter_range]
  simpa only [sieveRemainder, basicSifting, basicEndpoint, ↓reduceIte, hpc] using hN0 N hE hN p hp

/-- LEAF: Wu 2004 page 39, the same linear sieve upper bound used for 10.4, applied
to A_p with fixed sifting level N to kappa one, p below N to sigma one or sigma two,
level D over p; linear sieve with pi N replaced by N over log N inside eta.
Class HARD. -/
theorem leaf_sieve_two_three (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p i)) + η)) +
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  intro η hη B hB
  obtain ⟨N0, hN0⟩ := b349_sieve_p_two_three F f h η hη B hB
  refine ⟨N0, fun N hE hN i hi p hp => ?_⟩
  have hpc : Nat.primeCounting N = ((Finset.range (N + 1)).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting N, Nat.primesLE_eq_filter_range]
  simpa only [sieveRemainder, hpc] using hN0 N hE hN i hi p hp

/-! ### Divisor weighted Bombieri–Vinogradov remainder, proved from the cited inputs

`leaf_remainder_bv` below is reduced to the two cited inputs that the file's import
closure already states — the unweighted Bombieri–Vinogradov sum for the difference
sequence `primeSequence` (`PNTPort.BVMax.bvPi`) and the prime number theorem with a
log power saving read off it (`pi_sub_liD`) — plus the divisor moment
`Σ_{q ≤ Q} τ(q)²/φ(q) ≪ (log Q)^8`, proved here from `HeathBrown1985.DivMoments`.
The reductions are transplanted, statements unchanged, from
`ChenDoubleSieve/Decomp349RemainderBV.lean` and
`ChenDoubleSieve/Feed1122_S148_bv_weighted.lean`, which import this module and so
cannot be imported here.
-/

section RemainderBVProved

open LeanLab.PNTPort.BV (sqfTot inv_totient_eq sum_divisors_le_mul sqfTot_nonneg sqfTot_le)
open LeanLab.HeathBrown1985 (Hn Hn_le Hn_nonneg sum_sq_divisors_div_le card_divisors_mul_le)
open LeanLab.PNTPort.BVMax (liD piN piAP bvPi)

private theorem b349_tau_sq_div_totient_moment (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
      (1 + Real.log Q) ^ 8 := by
  have hstep : ∀ m ∈ Finset.Icc 1 Q,
      ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) ≤
        ∑ d ∈ m.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hinv := inv_totient_eq hm0
    have hEq : ((m.divisors.card : ℝ) ^ 2 / (m.totient : ℝ)) =
        ∑ d ∈ m.divisors, ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) := by
      have hinv' : ((m.totient : ℝ))⁻¹ = (m : ℝ)⁻¹ * ∑ d ∈ m.divisors, (sqfTot d : ℝ) := by
        rw [inv_eq_one_div, hinv, one_div]
      rw [div_eq_mul_inv, hinv', ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_eq_mul_inv]
    rw [hEq]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
    have hjeq : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
    have hcard : (m.divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ) := by
      have h := card_divisors_mul_le d (m / d)
      rw [← hjeq] at h
      exact_mod_cast h
    have hsq : (m.divisors.card : ℝ) ^ 2 ≤
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 := by
      have hd0' : (0 : ℝ) ≤ (d.divisors.card : ℝ) := Nat.cast_nonneg _
      have hj0' : (0 : ℝ) ≤ (((m / d)).divisors.card : ℝ) := Nat.cast_nonneg _
      have := mul_nonneg hd0' hj0'
      nlinarith [hcard, this, Nat.cast_nonneg (α := ℝ) m.divisors.card]
    have hmcast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
      conv_lhs => rw [hjeq]
      push_cast
      ring
    have hL : ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) * (sqfTot d : ℝ) =
        (m.divisors.card : ℝ) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [hmcast, div_eq_mul_inv, mul_inv]
      ring
    have hR : ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
        (((m / d).divisors.card : ℝ) ^ 2 / ((m / d : ℕ) : ℝ)) =
        ((d.divisors.card : ℝ) * (((m / d)).divisors.card : ℝ)) ^ 2 *
          ((sqfTot d : ℝ) * ((d : ℝ)⁻¹ * ((m / d : ℕ) : ℝ)⁻¹)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (sqfTot_nonneg d) (by positivity))
  have ha : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 * (sqfTot n : ℝ) / (n : ℝ) := by
    intro n
    have h := sqfTot_nonneg n
    positivity
  have hb : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by
    intro n; positivity
  have hmom : ∀ d ∈ Finset.Icc 1 Q,
      (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ) ≤
        (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have h1 : (sqfTot d : ℝ) ≤ 1 := by
      refine (sqfTot_le d).trans ?_
      have h2 : (1 : ℝ) ≤ (d.totient : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simp; omega)
      exact div_le_one_of_le₀ h2 (by positivity)
    have h4 : (0 : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) := by positivity
    calc (d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)
        = (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * (sqfTot d : ℝ) := by ring
      _ ≤ (d.divisors.card : ℝ) ^ 2 / (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 h4
      _ = _ := mul_one _
  calc ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors,
          ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ)) *
            (((q / d).divisors.card : ℝ) ^ 2 / ((q / d : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ ≤ (∑ d ∈ Finset.Icc 1 Q,
            ((d.divisors.card : ℝ) ^ 2 * (sqfTot d : ℝ) / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) :=
        sum_divisors_le_mul Q _ _ ha hb
    _ ≤ (∑ d ∈ Finset.Icc 1 Q, ((d.divisors.card : ℝ) ^ 2 / (d : ℝ))) *
          ∑ j ∈ Finset.Icc 1 Q, ((j.divisors.card : ℝ) ^ 2 / (j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum hmom) ?_
        exact Finset.sum_nonneg fun _ _ => hb _
    _ ≤ Hn Q ^ 4 * Hn Q ^ 4 := by
        have h1 := sum_sq_divisors_div_le Q
        exact mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => hb _) (by positivity)
    _ = Hn Q ^ 8 := by ring
    _ ≤ (1 + Real.log Q) ^ 8 :=
        pow_le_pow_left₀ (Hn_nonneg Q) (Hn_le Q) 8


/-- Number of elements of `primeSequence N` divisible by `q` is at most `N / q + 1`. -/
private theorem b349_card_filter_dvd_le (N q : ℕ) (hq : 1 ≤ q) :
    (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hsub : (primeSequence N).filter (fun a => q ∣ a) ⊆
      insert 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a)) := by
    intro a ha
    simp only [primeSequence, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨⟨p, ⟨hp, _⟩, rfl⟩, hd⟩ := ha
    rcases Nat.eq_zero_or_pos (N - p) with h0 | h0
    · rw [h0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨h0, by omega⟩, hd⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le 0 ((Finset.Ioc 0 N).filter (fun a => q ∣ a))
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h2
  have h3 : (((N / q : ℕ)) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have h4 : (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1.trans h2
  linarith

/-- The count of `primeSequence N` is the prime count. -/
private theorem b349_card_primeSequence (N : ℕ) :
    (primeSequence N).card = ((Finset.range (N + 1)).filter Nat.Prime).card := by
  unfold primeSequence
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
  simp only at h
  omega

/-- Final arithmetic: from Cauchy Schwarz. -/
private theorem b349_final_arith (X a b α β n L : ℝ) (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hn : 0 ≤ n) (hL : 1 ≤ L)
    (hXab : X ^ 2 ≤ a * b) (haα : a ≤ α * n / L ^ 14) (hbβ : b ≤ β * n * L ^ 8) :
    X ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := by positivity
  have hab : a * b ≤ (α * n / L ^ 14) * (β * n * L ^ 8) :=
    mul_le_mul haα hbβ hb (by positivity)
  have heq : (α * n / L ^ 14) * (β * n * L ^ 8) = (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα hβ)]
    field_simp
  have hsq : X ^ 2 ≤ (Real.sqrt (α * β) * n / L ^ 3) ^ 2 := by linarith
  have hX' : X ≤ Real.sqrt (α * β) * n / L ^ 3 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have : Real.sqrt (α * β) * n / L ^ 3 ≤ (Real.sqrt (α * β) + 1) * n / L ^ 3 := by
    apply div_le_div_of_nonneg_right _ hL3.le
    nlinarith
  linarith

/-- Assembly: Cauchy Schwarz from an unweighted Bombieri Vinogradov bound with main term `Lf N`.
Wu 2004 page 38, display before 10.3. -/
private theorem b349_weighted_of_bv (Lf : ℕ → ℝ)
    (hbv : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          Lf N / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
        ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
            (fun q => q.Coprime N),
          (q.divisors.card : ℝ) *
            |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
              (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
          K * N / (log N) ^ 3 := by
  obtain ⟨B, hB, K, hK⟩ := hbv 22 (by norm_num)
  obtain ⟨Km, hKm0, hKm⟩ : ∃ Km : ℝ, 0 ≤ Km ∧ ∀ Q : ℕ,
      ∑ q ∈ Finset.Icc 1 Q, ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) ≤
        Km * (1 + Real.log Q) ^ 8 :=
    ⟨1, zero_le_one, fun Q => by simpa using b349_tau_sq_div_totient_moment Q⟩
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set G := 256 * Km with hG
  set α := K' * (1 + G) with hα
  set β := 4 * G with hβ
  refine ⟨B, hB, Real.sqrt (α * β) + 1, by positivity, 3, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hLdef
  set P : ℝ := (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) with hP
  set M := ⌊Real.sqrt N / L ^ B⌋₊ with hM
  set S := (Finset.Icc 1 M).filter (fun d => Nat.Coprime N d) with hS
  set c : ℕ → ℝ := fun q => (((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) with hc
  -- step 1: the target range is inside S
  have hsub : (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / L ^ B⌉₊).filter
      (fun q => q.Coprime N) ⊆ S := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hq2
      omega
    have hlt : (q : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) / L ^ B := Nat.lt_ceil.mp hq1
    rw [← Real.sqrt_eq_rpow] at hlt
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hq0, Nat.le_floor hlt.le⟩, hq2.symm⟩
  have hstep1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun q => (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|)
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  refine le_trans hstep1 ?_
  have hL3 : 0 < L ^ 3 := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hM0
  · have : S = ∅ := by
      rw [hS, hM0]; rfl
    rw [this, Finset.sum_empty]
    positivity
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL hB.le
  have hMN : (M : ℝ) ≤ N := by
    have h1 : (M : ℝ) ≤ Real.sqrt N / L ^ B := Nat.floor_le (by positivity)
    have h2 : Real.sqrt N / L ^ B ≤ Real.sqrt N := div_le_self (Real.sqrt_nonneg _) hLB
    have h3 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    linarith
  have hqS : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ N := by
    intro q hq
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨hq.1.1, ?_⟩
    have : (q : ℝ) ≤ M := by exact_mod_cast hq.1.2
    linarith
  have hphi : ∀ q ∈ S, 0 < (q.totient : ℝ) := by
    intro q hq
    exact_mod_cast Nat.totient_pos.mpr (hqS q hq).1
  have hbvN := hK N hN2
  have h14 : L ^ (22 : ℝ) = L ^ (22 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  set T := K' * N / L ^ (22 : ℕ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hD : ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| ≤ T := by
    have : K * N / L ^ (22 : ℝ) ≤ T := by
      rw [h14, hT]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_trans hbvN this
  have h1S : 1 ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM0⟩, Nat.coprime_one_right _⟩
  have herr : |P - Lf N| ≤ T := by
    have h1 := Finset.single_le_sum (f := fun q => |c q - Lf N / (q.totient : ℝ)|)
      (fun q _ => abs_nonneg _) h1S
    have hc1 : c 1 = P := by
      simp only [hc, Nat.one_dvd, Finset.filter_true]
      rw [b349_card_primeSequence]
    simp only [hc1, Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hmomS : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun q _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have h2 := hKm M
    have hlogM : Real.log M ≤ L := Real.log_le_log (by exact_mod_cast hM0) hMN
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
    have h3 : (1 + Real.log M) ^ 8 ≤ (2 * L) ^ 8 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    have h4 : Km * (1 + Real.log M) ^ 8 ≤ G * L ^ 8 := by
      rw [hG]
      have hh : Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 :=
        mul_le_mul_of_nonneg_left h3 hKm0
      calc Km * (1 + Real.log M) ^ 8 ≤ Km * (2 * L) ^ 8 := hh
        _ = 256 * Km * L ^ 8 := by ring
    linarith
  have hinv : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ G * L ^ 8 := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) hmomS
    apply div_le_div_of_nonneg_right _ (hphi q hq).le
    have : (1 : ℝ) ≤ q.divisors.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (hqS q hq).1; omega)⟩
    nlinarith
  have hE1 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
      |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    have : c q - P / (q.totient : ℝ) = (c q - Lf N / (q.totient : ℝ)) - (P - Lf N) / (q.totient : ℝ) := by
      field_simp; ring
    rw [this]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hp]; ring
  have hE2 : ∀ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ 4 * N * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hp := hphi q hq
    obtain ⟨hq1, hqN⟩ := hqS q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hc1 : c q ≤ N / q + 1 := b349_card_filter_dvd_le N q hq1
    have hc0 : 0 ≤ c q := Nat.cast_nonneg _
    have hPle : P ≤ N + 1 := by
      have : ((Finset.range (N + 1)).filter Nat.Prime).card ≤ N + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simp only [hP]; exact_mod_cast this
    have hP0 : 0 ≤ P := Nat.cast_nonneg _
    have hNq : (N : ℝ) / q ≤ N / q.totient := div_le_div_of_nonneg_left (by positivity) hp htq
    have h1q : (1 : ℝ) ≤ N / q.totient := by rw [le_div_iff₀ hp]; linarith
    have hPq : P / q.totient ≤ 2 * (N / q.totient) := by
      rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hp.le; linarith
    have hPq0 : 0 ≤ P / q.totient := div_nonneg hP0 hp.le
    rw [abs_le]
    constructor
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
    · have : 4 * (N : ℝ) * (1 / q.totient) = 4 * (N / q.totient) := by ring
      rw [this]; linarith
  -- sums
  have hsumE : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤ α * N / L ^ 14 := by
    have h1 : ∑ q ∈ S, |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, |c q - Lf N / (q.totient : ℝ)| + |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hE1
    have h2 : |P - Lf N| * ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ T * (G * L ^ 8) :=
      mul_le_mul herr hinv (Finset.sum_nonneg fun q hq => (one_div_pos.mpr (hphi q hq)).le) hT0
    have h3 : T + T * (G * L ^ 8) ≤ α * N / L ^ 14 := by
      have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
      have e1 : T = K' * N / L ^ 14 * (1 / L ^ 8) := by
        rw [hT]; field_simp
      rw [e1, hα]
      have hprod : K' * N / L ^ 14 * (1 / L ^ 8) * (G * L ^ 8) = K' * N / L ^ 14 * G := by
        field_simp
      rw [hprod]
      have e2 : K' * (1 + G) * N / L ^ 14 = K' * N / L ^ 14 + K' * N / L ^ 14 * G := by
        ring
      rw [e2]
      have hX : 0 ≤ K' * N / L ^ 14 := by positivity
      have hinvL : 1 / L ^ 8 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL8
      nlinarith [mul_le_mul_of_nonneg_left hinvL hX]
    linarith
  have hsumE2 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤ β * N * L ^ 8 := by
    have h1 : ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| ≤
        ∑ q ∈ S, 4 * N * ((q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have := mul_le_mul_of_nonneg_left (hE2 q hq) (sq_nonneg (q.divisors.card : ℝ))
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hmomS (by positivity : (0 : ℝ) ≤ 4 * N)
    rw [hβ]; nlinarith
  have hCS : (∑ q ∈ S, (q.divisors.card : ℝ) * |c q - P / (q.totient : ℝ)|) ^ 2 ≤
      (∑ q ∈ S, |c q - P / (q.totient : ℝ)|) *
        ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 * |c q - P / (q.totient : ℝ)| := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _; exact abs_nonneg _
    · intro q _; exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · intro q _; exact le_of_eq (by ring)
  exact b349_final_arith _ _ _ α β N L
    (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun q _ => abs_nonneg _)
    (Finset.sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (by positivity) (by positivity) (Nat.cast_nonneg _) hL hCS hsumE hsumE2

section BVCopy
open LeanLab.PNTPort.BVMax

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
the sieve remainder of `primeSequence N` at modulus `d` is `pi(N; d, N)`. -/
private theorem b349_card_dvd_primeSequence (N d : ℕ) (hd : 1 ≤ d) :
    (((primeSequence N).filter (fun m => d ∣ m)).card : ℝ) = piN N d N := by
  unfold primeSequence piN
  rw [filter_image, card_image_of_injOn]
  · congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Function.comp]
    constructor
    · rintro ⟨⟨hp, hpr⟩, hdvd⟩
      exact ⟨⟨hpr.one_lt.le, by omega⟩, ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd), hpr⟩
    · rintro ⟨⟨h1, h2⟩, hmod, hpr⟩
      exact ⟨⟨by omega, hpr⟩, (Nat.modEq_iff_dvd' (by omega)).mp hmod⟩
  · intro a ha b hb he
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    simp only at he
    omega

/-- Copied from `LeanLab/ChenDoubleSieve/Decomp363b.lean`, where it is private:
Bombieri Vinogradov for the difference sequence `{N - p : p <= N prime}`,
unconditional through `bvPi`. -/
private theorem b349_bvPrimeSequence (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)| ≤ K * N / Real.log N ^ A := by
  obtain ⟨B, hB, K, hK⟩ := bvPi A hA
  refine ⟨B, hB, K, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℕ → ℕ := fun d => if Nat.Coprime N d then N else 1 with ha
  have hacop : ∀ d, Nat.Coprime (a d) d := by
    intro d; simp only [ha]; split_ifs with h
    · exact h
    · exact Nat.coprime_one_left d
  have hbv := hK N hN2 a hacop (fun _ => (N : ℝ)) (fun _ => ⟨by positivity, le_rfl⟩)
  refine le_trans ?_ hbv
  have hEq : ∀ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
        (fun d => Nat.Coprime N d),
      |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
          liD (N : ℝ) / (d.totient : ℝ)|
        = |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| := by
    intro d hd
    rw [mem_filter] at hd
    have had : a d = N := by simp only [ha]; rw [if_pos hd.2]
    rw [had, b349_card_dvd_primeSequence N d (by rw [Finset.mem_Icc] at hd; omega)]
    simp only [piAP, Nat.floor_natCast]
  calc ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |((((primeSequence N).filter (fun m => d ∣ m)).card : ℕ) : ℝ) -
            liD (N : ℝ) / (d.totient : ℝ)|
      = ∑ d ∈ (Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
          (fun d => Nat.Coprime N d),
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_congr rfl hEq
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊,
        |piAP (N : ℝ) d (a d) - liD (N : ℝ) / (d.totient : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

end BVCopy

/-- Wu 2004 page 38, display before 10.3, from Lemma 2.3: the tau weighted
Bombieri Vinogradov remainder with main term pi(N) / phi(q). -/
theorem b349_leaf_bv_weighted_pi :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        K * N / (log N) ^ 3 :=
  b349_weighted_of_bv (fun N => LeanLab.PNTPort.BVMax.liD (N : ℝ)) b349_bvPrimeSequence



/-- The weighted remainder is at most eta times Theta N for large N, from
`b349_leaf_bv_weighted_pi` and C_N at least the twin prime constant, Wu 2004 page 39. -/
theorem b349_leaf_bv_divisor_weighted :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B⌉₊).filter
          (fun q => q.Coprime N),
        (q.divisors.card : ℝ) *
          |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
            (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤
        η * Θ N := by
  obtain ⟨B, hB, K, hK, N0, h⟩ := b349_leaf_bv_weighted_pi
  refine ⟨B, hB, fun η hη => ?_⟩
  have hc : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  set M : ℝ := K / (η * LeanLab.ChenExplicit.twinC)
  refine ⟨max N0 (max 3 ⌈Real.exp M⌉₊), fun N _ hN => le_trans (h N (le_of_max_le_left hN)) ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by
    have : 3 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
    exact_mod_cast this
  have hNe : Real.exp M ≤ N := by
    have : ⌈Real.exp M⌉₊ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogM : M ≤ log N := by
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos M) hNe
  have hlog1 : 1 < log N := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < log N := by linarith
  have hCN : LeanLab.ChenExplicit.twinC ≤ CN N := by
    unfold CN
    have := oddFactor_one_le N
    nlinarith
  have hKle : K ≤ η * LeanLab.ChenExplicit.twinC * log N := by
    have hpos : 0 < η * LeanLab.ChenExplicit.twinC := by positivity
    have : K = η * LeanLab.ChenExplicit.twinC * M := by
      simp only [M]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogM hpos.le
  unfold Θ
  rw [div_le_iff₀ (by positivity)]
  have e2 : η * (CN N * N / log N ^ 2) * log N ^ 3 = η * CN N * log N * N := by
    field_simp
  rw [e2]
  have : η * LeanLab.ChenExplicit.twinC * log N ≤ η * CN N * log N := by
    have := mul_le_mul_of_nonneg_left hCN hη.le
    exact mul_le_mul_of_nonneg_right this hlogpos.le
  nlinarith

/-- Grouping of Wu 2004 page 39: the double sum over primes p and squarefree d below
D over p with prime factors coprime to N is at most the sum over moduli q below D
coprime to N of tau q times the summand at q. -/
private theorem b349_remainder_group_le (N : ℕ) (D : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p.Coprime N) (z : ℕ → ℝ) (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q) :
    ∑ p ∈ P, ∑ d ∈ (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N),
      g (p * d) ≤
    ∑ q ∈ (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N), (q.divisors.card : ℝ) * g q := by
  set Q := (Finset.range ⌈D⌉₊).filter (fun q => q.Coprime N)
  set S : ℕ → Finset ℕ := fun p => (Finset.range ⌈D / p⌉₊).filter
        (fun d : ℕ => Squarefree d ∧ ∀ q ∈ d.primeFactors, ((q : ℕ) : ℝ) < z p ∧ Nat.Coprime q N)
  -- maps to
  have hmaps : ∀ p ∈ P, ∀ d ∈ S p, p * d ∈ Q := by
    intro p hp d hd
    obtain ⟨hp0, hpN⟩ := hP p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdD, hsq, hfac⟩ := hd
    have hd0 : d ≠ 0 := hsq.ne_zero
    have hdlt : (d : ℝ) < D / p := Nat.lt_ceil.mp hdD
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hpd : ((p * d : ℕ) : ℝ) < D := by
      push_cast
      have := (lt_div_iff₀ hpR).mp hdlt
      linarith
    simp only [Q, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_ceil.mpr hpd, Nat.coprime_mul_iff_left.mpr ⟨hpN, ?_⟩⟩
    apply Nat.coprime_of_dvd
    intro k hk hkd hkN
    have hkmem : k ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkd, hd0⟩
    have hc := (hfac k hkmem).2
    have : k ∣ Nat.gcd k N := Nat.dvd_gcd (dvd_refl k) hkN
    rw [hc] at this
    exact hk.one_lt.ne' (Nat.dvd_one.mp this)
  have hinner : ∀ p ∈ P, ∑ d ∈ S p, g (p * d) =
      ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q := by
    intro p hp
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => p * d) (hmaps p hp)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => g q)]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · intro d hd
      rw [(Finset.mem_filter.mp hd).2]
  have hcard : ∀ p ∈ P, ∀ q : ℕ,
      ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) ≤ if p ∈ q.divisors then 1 else 0 := by
    intro p hp q
    obtain ⟨hp0, -⟩ := hP p hp
    have hsub : (S p).filter (fun d => p * d = q) ⊆ {q / p} := by
      intro d hd
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp hd).2
      rw [← h, Nat.mul_div_cancel_left d hp0]
    split_ifs with hdiv
    · have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    · have hempty : (S p).filter (fun d => p * d = q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        apply hdiv
        obtain ⟨hd1, h⟩ := Finset.mem_filter.mp hd
        simp only [S, Finset.mem_filter] at hd1
        have hd0 : d ≠ 0 := hd1.2.1.ne_zero
        rw [Nat.mem_divisors]
        refine ⟨⟨d, h.symm⟩, ?_⟩
        rw [← h]
        exact Nat.mul_ne_zero hp0.ne' hd0
      rw [hempty]
      simp
  calc ∑ p ∈ P, ∑ d ∈ S p, g (p * d)
      = ∑ p ∈ P, ∑ q ∈ Q, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_congr rfl hinner
    _ = ∑ q ∈ Q, ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ) * g q :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ Q, (q.divisors.card : ℝ) * g q := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg q)
      calc ∑ p ∈ P, ((((S p).filter (fun d => p * d = q)).card : ℕ) : ℝ)
          ≤ ∑ p ∈ P, (if p ∈ q.divisors then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun p hp => hcard p hp q)
        _ = ((P.filter (fun p => p ∈ q.divisors)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (q.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)

end RemainderBVProved

/-- LEAF: Wu 2004 page 39 with page 38, the remainder terms summed over p are
negligible by the Bombieri and Vinogradov theorem at level square root N over
log N to B, after grouping m equal p d with the divisor function and Cauchy Schwarz.
Class HARD. -/
theorem leaf_remainder_bv :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) ≤ η * Θ N := by
  obtain ⟨B, hB, h⟩ := b349_leaf_bv_divisor_weighted
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨N0, hN0⟩ := h η hη
  refine ⟨N0, fun N hE hN i _ => le_trans ?_ (hN0 N hE hN)⟩
  unfold sieveRemainder
  refine b349_remainder_group_le N ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) _ ?_
    (fun p => basicSifting N p i)
    (fun q => |(((primeSequence N).filter (fun a => q ∣ a)).card : ℝ) -
      (((Finset.range (N + 1)).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)|)
    (fun q => abs_nonneg _)
  intro p hp
  simp only [Wu41.PS, Finset.mem_filter] at hp
  exact ⟨hp.2.1.pos, hp.2.2.2.2⟩

/-- LEAF: Wu 2004 page 39, size of the main term of 10.3: by Mertens' product for
the local density V p of page 5 and the prime reciprocal sum over the band from
N to kappa one to N to kappa two, the mass is O of Theta N. Class MEDIUM. -/
theorem leaf_mass_one :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
        Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨D, hD, MD, hMD⟩ := Task363.density_scale_bounded
  obtain ⟨K, hK, MK, hMK⟩ := b349v_mass_bounded
  refine ⟨D * K, mul_pos hD hK, max 2 (max MD MK), ?_⟩
  intro N hEven hN
  have hN2 : 2 ≤ N := by omega
  have hΘ := Θ_pos hN2
  have hV : 0 ≤ Task348.lowerDensity N :=
    (Task363.localDensity_pos hEven ((N : ℝ) ^ kappa1)).le
  have hscale := hMD N hEven (by omega)
  have hmass := hMK N (by omega)
  have hsum : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint 1),
      Task363.localDensity N (basicSifting N p 1) / ((p : ℝ) - 1)) ≤
      Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1) := by
    simp only [basicEndpoint, basicSifting, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hprop := Wu41.mem_PS.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprop.1.two_le
    have hden : 0 ≤ (p : ℝ) - 1 := by linarith
    have hcut : Task363.localDensity N p ≤ Task348.lowerDensity N := by
      rw [Task363.localDensity_split N (by positivity : 0 ≤ (N : ℝ) ^ kappa1) hprop.2.1]
      change Task348.lowerDensity N * _ ≤ Task348.lowerDensity N
      apply mul_le_of_le_one_right hV
      apply Finset.prod_le_one₀
      · intro r hr
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Wu41.mem_PS.mp hr).1.two_le
        have hrden : 0 < (r : ℝ) - 1 := by linarith
        have := (div_le_one₀ hrden).mpr (show (1 : ℝ) ≤ (r : ℝ) - 1 by linarith)
        linarith
      · intro r hr
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Wu41.mem_PS.mp hr).1.two_le
        have : 0 ≤ 1 / ((r : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
        linarith
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hcut hden
  have hmass0 : 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
      (1 : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  calc
    _ ≤ (N : ℝ) / log N * (Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg N))
    _ = ((N : ℝ) / log N * Task348.lowerDensity N) *
        (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ kappa2),
          (1 : ℝ) / ((p : ℝ) - 1)) := by ring
    _ ≤ (D * Θ N) * K := mul_le_mul hscale hmass hmass0 (by positivity)
    _ = (D * K) * Θ N := by ring

/-- LEAF: Wu 2004 page 39, size of the main terms of 10.4: the local density at
N to kappa one is O of C_N over log N by Mertens, and the prime reciprocal sum
over the band up to N to sigma one or sigma two is bounded. Class MEDIUM. -/
theorem leaf_mass_two_three :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({2, 3} : Finset (Fin 12)) →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨D, hD, MD, hMD⟩ := Task363.density_scale_bounded
  let K : ℝ := max (log (sigma1 / kappa1) + 1) 1
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlim := b349_ps_mass_recip_tendsto (a := kappa1) (b := sigma1)
    (by norm_num [kappa1]) (by norm_num [kappa1]) (by norm_num [kappa1, sigma1])
  have he : ∀ᶠ N : ℕ in atTop,
      (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma1),
        (1 : ℝ) / ((p : ℝ) - 1)) ≤ log (sigma1 / kappa1) + 1 :=
    hlim.eventually (eventually_le_nhds (by linarith))
  obtain ⟨MK, hMK⟩ := eventually_atTop.1 he
  refine ⟨D * K, mul_pos hD hK, max 2 (max MD MK), ?_⟩
  intro N hEven hN i hi
  have hN2 : 2 ≤ N := by omega
  have hΘ := Θ_pos hN2
  have hscale := hMD N hEven (by omega)
  have hi1 : i ≠ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  have hEnd : basicEndpoint i ≤ sigma1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [basicEndpoint, sigma1, sigma2]
  have hsub : Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i) ⊆
      Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ sigma1) := by
    intro p hp
    obtain ⟨hpp, hlow, hupp, hcop⟩ := Wu41.mem_PS.mp hp
    exact Wu41.mem_PS.mpr ⟨hpp, hlow, hupp.trans_le
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hEnd), hcop⟩
  have hmass : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      (1 : ℝ) / ((p : ℝ) - 1)) ≤ K := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      ((hMK N (by omega)).trans (le_max_left _ _))
    intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hmass0 : 0 ≤ ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      (1 : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Wu41.mem_PS.mp hp).1.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hsum : (∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1)) =
      Task348.lowerDensity N *
        ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
          (1 : ℝ) / ((p : ℝ) - 1) := by
    simp only [basicSifting, if_neg hi1, b349_localDensity_fixed, Finset.mul_sum, mul_one_div]
  rw [hsum, ← mul_assoc]
  calc
    _ ≤ (D * Θ N) * K := mul_le_mul hscale hmass hmass0 (by positivity)
    _ = (D * K) * Θ N := by ring

/-! ### Glue, proved -/

/-- The three ordinary sieve counts are the sums over p of S at the basic sifting level. -/
theorem sieveTerms_basic_eq (N : ℕ) (i : Fin 12) (hi : i ∈ ({1, 2, 3} : Finset (Fin 12))) :
    sieveTerms N i = ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
      ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;>
    simp [sieveTerms, basicEndpoint, basicSifting]

/-- The sieve leaves for coordinates one, two and three together. -/
theorem leaf_sieve_all (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
      ∀ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
          (N : ℝ) / log N * (Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) *
            (F (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) /
              log (basicSifting N p i)) + η)) +
          sieveRemainder N p (basicSifting N p i)
            (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / p) := by
  intro η hη B hB
  obtain ⟨N1, h1⟩ := leaf_sieve_one F f h η hη B hB
  obtain ⟨N2, h2⟩ := leaf_sieve_two_three F f h η hη B hB
  refine ⟨max N1 N2, fun N hEven hN i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | hi
  · exact h1 N hEven (le_of_max_le_left hN)
  · exact h2 N hEven (le_of_max_le_right hN) i (by simpa using hi)

/-- The mass leaves for coordinates one, two and three together. -/
theorem leaf_mass_all :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
      (N : ℝ) / log N * ∑ p ∈ Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i),
        Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1) ≤ K * Θ N := by
  obtain ⟨K1, hK1, M1, hM1⟩ := leaf_mass_one
  obtain ⟨K2, hK2, M2, hM2⟩ := leaf_mass_two_three
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, max 2 (max M1 M2), fun N hEven hN i hi => ?_⟩
  have hΘ : 0 ≤ Θ N := (Θ_pos (show 2 ≤ N by omega)).le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | hi
  · exact (hM1 N hEven (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hΘ)
  · exact (hM2 N hEven (by omega) i (by simpa using hi)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΘ)

/-- `basic_finite_upper`, exactly as stated in `Decomp349a`, proved from the five
leaves above. CONDITIONAL ON the LEAFs. -/
theorem basic_finite_upper_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({1, 2, 3} : Finset (Fin 12)) →
          sieveTerms N i ≤ basicMain F B N i + η * Θ N := by
  intro η hη
  obtain ⟨B, hB, hR⟩ := leaf_remainder_bv
  obtain ⟨K, hK, M, hM⟩ := leaf_mass_all
  obtain ⟨N1, hS⟩ := leaf_sieve_all F f h (η / (2 * K)) (by positivity) B hB
  obtain ⟨N2, hR2⟩ := hR (η / 2) (by positivity)
  refine ⟨B, hB, max M (max N1 N2), fun N hEven hN i hi => ?_⟩
  have hM' := hM N hEven (le_of_max_le_left hN) i hi
  have hR' := hR2 N hEven (le_of_max_le_right (le_of_max_le_right hN)) i hi
  have hS' := hS N hEven (le_of_max_le_left (le_of_max_le_right hN)) i hi
  rw [sieveTerms_basic_eq N i hi]
  set P := Wu41.PS N ((N : ℝ) ^ kappa1) ((N : ℝ) ^ basicEndpoint i)
  set X := (N : ℝ) / log N
  set D := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B
  set a : ℕ → ℝ := fun p => Task363.localDensity N (basicSifting N p i) / ((p : ℝ) - 1)
  set G : ℕ → ℝ := fun p => F (log (D / p) / log (basicSifting N p i))
  set r : ℕ → ℝ := fun p => sieveRemainder N p (basicSifting N p i) (D / p)
  have hsum : ∑ p ∈ P, ((Wu41.S (primeSequence N) p N (basicSifting N p i) : ℕ) : ℝ) ≤
      ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) :=
    Finset.sum_le_sum hS'
  have hsplit : ∑ p ∈ P, (X * (a p * (G p + η / (2 * K))) + r p) =
      X * ∑ p ∈ P, a p * G p + η / (2 * K) * (X * ∑ p ∈ P, a p) + ∑ p ∈ P, r p := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hmain : basicMain F B N i = X * ∑ p ∈ P, a p * G p := rfl
  have hmass : η / (2 * K) * (X * ∑ p ∈ P, a p) ≤ η / (2 * K) * (K * Θ N) :=
    mul_le_mul_of_nonneg_left hM' (by positivity)
  have hcalc : η / (2 * K) * (K * Θ N) = η / 2 * Θ N := by
    field_simp
  rw [hmain]
  linarith

end LeanLab.ChenDoubleSieve.Task349

/-!
## Roadmap for the two remaining leaves of this file (session 20261205T1516Z)

Both `leaf_sieve_one` and `leaf_sieve_two_three` are TRUE (they are the Jurkat–Richert /
Iwaniec linear-sieve upper bound, Iwaniec–Kowalski Thm 11.13, at the parametrisation
`z = basicSifting N p i`, `D = (N^(1/2)/log^B N)/p`, `s = log D / log z`). They are NOT
missing an input: every ingredient is already in this file's import closure.

`LeanLab.AlmostPrimeSums.Decomp1527c` (imported by `Decomp349a`) imports
`LeanLab.AlmostPrimeSums.Decomp1527b`, whose `jr_mainSum_upper` is sorry-free (its chain
`RosserComparison759` → `RosserStopping759` → `RosserProfile759` has no `sorry`), so a
sorry-free Iwaniec upper main-term bound is reachable. `Decomp1527c` also carries explicit
two-sided Mertens machinery (`Port1527c.Mertens.E₂p.abs_le : |E₂p x| ≤ (log 4 + 6 + E₁)/log x`
for `x ≥ 2`), which is exactly what `LinearDensity` needs.

What is proved here (compiles, axiom-clean, no `sorryAx`): `IsLinearSieve F f` pins `F` to the
closed form `Fsieve` on `(0,5]` and `f` to `fsieve` on `(0,4]` (`b349_F_eq_Fsieve`,
`b349_f_eq_fsieve`). That discharges the leaf's abstract `F` against the in-tree `Fsieve`.

Remaining work, in dependency order:

1. `LinearDensity` for `nu d = (d.totient : ℝ)⁻¹`.  Need, for all `2 ≤ w < w'`,
   `∏_{p ∈ P ∩ [w,w')} (1 - 1/(p-1))⁻¹ ≤ (log w'/log w) * (1 + K/log w)`.
   Route: `(1-1/(p-1))⁻¹ = 1 + 1/(p-2) ≤ exp(1/(p-2))`; then
   `Σ_{p∈[w,w')} 1/(p-2) = Σ 1/p + Σ 2/(p(p-2)) ≤ log(log w'/log w) + 2C/log w + 1/w + c/w`
   from `E₂p.abs_le` at `w` and `w'` (the `1/w` term is the `⌊w⌋` cutoff, only when `w` is a
   prime), and `Σ_{p ≥ w} 2/(p(p-2)) ≤ c/w`. Then `exp(t) ≤ 1 + e^K t`.
2. The `BoundingSieve` value (a structure term, not a `def`): `support = (primeSequence N).filter
   (p ∣ ·)`, `weights = 1`, `totalMass = π(N)/(p-1)`, `nu d = (d.totient : ℝ)⁻¹`,
   `prodPrimes = ∏ q ∈ Wu41.PS N 0 z, q`. Needs `prodPrimes_squarefree` and
   `(∏ q ∈ PS N 0 z, q).primeFactors = PS N 0 z`. With this `totalMass`,
   `rem d = #{a : p*d ∣ a} - π(N)/φ(p*d)`, exactly the leaf's `sieveRemainder` summand.
3. `Wu41.S (primeSequence N) p N z = siftedSum` for that sieve (`gcd(a, prodPrimes) = 1 ↔
   Wu41.Sifted N z a`, plus `a = 0` handled on both sides).
4. `errSum ≤ sieveRemainder`: `|rosserWeight D true d| ≤ 1` (`abs_rosserWeight_le_one`) and
   `rosserWeight_support` (`d < D`), so the divisor set is inside the leaf's `range ⌈D⌉₊` filter.
5. `siftedSum_le_mainSum_errSum_of_upperMoebius` + `rosser_upper_isUpperMoebius` +
   `jr_mainSum_upper` for the main term.
6. Assembly: `z ≤ D ≤ z^5` and `1 ≤ log D/log z` hold for `N ≥ N0` because for `i = 1`
   `s = 5 - 12*B*log log N/log N + o(1) ∈ (3.3, 5)` and for `i = 2,3`
   `s ∈ (2.06, 5)`; `F s = Fsieve s` on that range by `b349_F_eq_Fsieve`. Finally
   `π(N)/(p-1) ≤ (N/log N)/(p-1)` absorbs the leaf's `N/log N` factor.
-/

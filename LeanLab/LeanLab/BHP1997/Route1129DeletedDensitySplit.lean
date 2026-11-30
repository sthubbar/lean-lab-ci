/-
P0069 Baker Harman Pintz 1997, Section 5, page 53, with 5.17 on page 51.
Burst burst-20261129, session S2, unit S2-23: a split of the LEAF `upslack_deleted_density` of
SPLIT_upslack_raw_local_density along the two steps behind the second summand of the page 53
constant v1, the integral over the deleted set E.

The deleted part of k_m, the terms p1 p2 p3 n4 = m with psi(n4, p3) whose exponents fail the
Lemma 33 test, has at an integer m of J the density F(log m / log Y) / log Y, where F(u) is the
page 53 integral over E with the total exponent u in place of 1:
  F(u) = integral over E of w((u - a - b - c)/c) / (a b c^2) da db dc.
At u = 1 this is the lab's conservative deleted integral upperDeletedIntegral. The split is
1. upslack_deleted_profile_lipschitz, MEDIUM: F is Lipschitz on [1, 2]. Pure real analysis, no
   primes: the Buchstab function is Lipschitz on [1, infinity) and the cut a + b + 2c = u moves
   through a set of measure O(|u - u'|) on which the integrand is bounded.
2. upslack_deleted_profile_prefix, HARD: the prefix sums of the deleted part minus
   F(log m / log Y) / log Y over J are O(Y L^-A) for every A. The prime number theorem with error
   term for the three primes and 5.17 for psi(n4, p3).
upslack_deleted_density_of_leaves has the exact statement of upslack_deleted_density and is PROVED
from the two LEAFs: nonnegativity of F, the transfer of the Lipschitz bound through
u = log m / log Y to a bound K |m - m'| / Y on J, the cap F(u) <= F(1) + K log 2 / log Y, and the
handling of small and negative x are done here.

New file. Two new definitions, upperDeletedProfileIntegrand and upperDeletedProfile, both the
page 53 integral over E with the exponent u. No existing statement changed. AI wrote the Lean
code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 page 53, the integrand of the integral over the deleted set E in the display for v1,
with the total exponent `u = log m / log Y` in place of 1: the Buchstab density of the terms
p1 p2 p3 n4 = m with p_i = Y^a, Y^b, Y^c and psi(n4, p3). At `u = 1` it is
`upperDeletedIntegrand`. -/
noncomputable def upperDeletedProfileIntegrand (ω : ℝ → ℝ) (ε u a b c : ℝ) : ℝ :=
  if (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      a ≤ 1/4+(2*(1/16-1/10^5))/8-ε ∧ ¬upperPrimeCovered ε a b c then
    if (u-a-b-c)/c < 1 then 0 else ω ((u-a-b-c)/c)/(a*b*c^2)
  else 0

/-- P0069 page 53, the integral over the deleted set E in the display for v1, with the total
exponent `u = log m / log Y` in place of 1, on the same rational box as `upperDeletedIntegral`.
It is the local density profile of the deleted part of k_m at an integer m of J. -/
noncomputable def upperDeletedProfile (ω : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  ∫ a in upperGridReal 0..upperGridReal 64,
    ∫ b in upperGridReal 0..upperGridReal 64,
      ∫ c in upperGridReal 0..upperGridReal 64, upperDeletedProfileIntegrand ω ε u a b c

/-- P0069 page 53. At the exponent 1 the profile integrand is the conservative deleted
integrand. PROVED. -/
theorem upperDeletedProfileIntegrand_one (ω : ℝ → ℝ) (ε a b c : ℝ) :
    upperDeletedProfileIntegrand ω ε 1 a b c = upperDeletedIntegrand ω ε a b c := rfl

/-- P0069 page 53. At the exponent 1 the profile is the conservative deleted integral, the second
summand of v1. PROVED. -/
theorem upperDeletedProfile_one (ω : ℝ → ℝ) (ε : ℝ) :
    upperDeletedProfile ω ε 1 = upperDeletedIntegral ω ε := rfl

/-- P0069 page 53. The profile integrand is nonnegative everywhere. PROVED. -/
theorem upperDeletedProfileIntegrand_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1/10^8) (u a b c : ℝ) :
    0 ≤ upperDeletedProfileIntegrand ω ε u a b c := by
  unfold upperDeletedProfileIntegrand
  split_ifs with hdom hu
  · exact le_rfl
  · obtain ⟨hcc, hcb, hba, hac4, hnot⟩ := hdom
    have hp := upper_grid_parameters hε hε'
    have hc0 : 0 < c := by linarith [hp.1]
    have hb0 : 0 < b := lt_of_lt_of_le hc0 hcb
    have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
    exact div_nonneg (buchstab_nonneg hω (le_of_not_gt hu)) (by positivity)
  · exact le_rfl

/-- P0069 page 53. The profile is nonnegative at every exponent. PROVED. -/
theorem upperDeletedProfile_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (u : ℝ) :
    0 ≤ upperDeletedProfile ω ε u := by
  have hle : upperGridReal 0 ≤ upperGridReal 64 := by
    norm_num [upperGridReal, upperGridPoint]
  unfold upperDeletedProfile
  refine intervalIntegral.integral_nonneg_of_forall hle (fun a => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun b => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun c => ?_)
  exact upperDeletedProfileIntegrand_nonneg hω hε hε8 u a b c

/-- LEAF: P0069 page 53, the integral over the deleted set E in the display for v1, as a function
of the total exponent: the profile `upperDeletedProfile` is Lipschitz on `[1, 2]`. The Buchstab
function is Lipschitz on `[1, infinity)`, the weight `1 / (a b c^2)` is bounded on the box, and
the cut `(u - a - b - c) / c = 1` moves through a set of measure `O(|u - u'|)`. Real analysis
only, no primes. MEDIUM. -/
theorem upslack_deleted_profile_lipschitz {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u → u ≤ 2 → ∀ u' : ℝ, 1 ≤ u' → u' ≤ 2 →
      |upperDeletedProfile ω ε u - upperDeletedProfile ω ε u'| ≤ K * |u - u'| := by
  sorry

/-- LEAF: P0069 page 53, the display for v1 "from the prime number theorem", its second summand,
with 5.17 on page 51: the prefix sums over J of the deleted part k_m minus the kept part of k_m,
minus the profile `upperDeletedProfile` at `log m / log Y` over `log Y`, are `O(Y L^-A)` for
every `A`. The prime number theorem with error term for the three primes p1, p2, p3 and 5.17,
Buchstab's theorem, for psi(n4, p3), then the substitution p_i = Y^a, Y^b, Y^c. HARD. -/
theorem upslack_deleted_profile_prefix {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
          upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
            Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- An integer of J lies in `(Y, 2Y]`, and `1/2 <= Y`. -/
theorem upslack_del_mem_bounds {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x) :
    x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) ∧
      (1 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
  rw [rightInterval] at hm
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
  have hpos : 0 < ⌊2 * x ^ (11 / 20 + ε)⌋₊ := by omega
  have h2Y : (1 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := Nat.floor_pos.mp hpos
  refine ⟨Nat.lt_of_floor_lt h1, ?_, by linarith⟩
  exact (Nat.le_floor_iff (by linarith)).mp h2

/-- The logarithm varies by at most `(b - a) / Y` between `Y <= a <= b`. -/
theorem upslack_del_log_sub_le {Y a b : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / Y := by
  have ha0 : 0 < a := lt_of_lt_of_le hY ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb0.ne' ha0.ne'
  have h3 : b / a - 1 = (b - a) / a := by field_simp
  have h4 : (b - a) / a ≤ (b - a) / Y := div_le_div_of_nonneg_left (by linarith) hY ha
  linarith

/-- The absolute form of `upslack_del_log_sub_le`. -/
theorem upslack_del_abs_log_sub_le {Y a b : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / Y := by
  rcases le_total a b with hle | hle
  · have h := upslack_del_log_sub_le hY ha hle
    have hlog : Real.log a ≤ Real.log b := Real.log_le_log (lt_of_lt_of_le hY ha) hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    simpa using h
  · have h := upslack_del_log_sub_le hY hb hle
    have hlog : Real.log b ≤ Real.log a := Real.log_le_log (lt_of_lt_of_le hY hb) hle
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h

/-- For `x >= exp 2` the length `Y = x^(11/20+eps)` has `log Y >= 1` and `log Y >= log x / 2`. -/
theorem upslack_logY_bounds {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : Real.exp 2 ≤ x) :
    0 < x ∧ 1 ≤ Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log x / 2 ≤ Real.log (x ^ (11 / 20 + ε)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hlogY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
  refine ⟨hx0, ?_, ?_⟩
  · rw [hlogY]; nlinarith
  · rw [hlogY]; nlinarith

/-- The exponent `u = log m / log Y` of an integer of J lies in `[1, 1 + 1 / log Y]`, inside
`[1, 2]`, as soon as `log Y >= 1`. -/
theorem upslack_exponent_bounds {ε x : ℝ} {m : ℕ} (hm : m ∈ rightInterval ε x)
    (hL : 1 ≤ Real.log (x ^ (11 / 20 + ε))) :
    1 ≤ Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤
        1 + 1 / Real.log (x ^ (11 / 20 + ε)) ∧
      Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) ≤ 2 := by
  obtain ⟨hlo, hhi, hhalf⟩ := upslack_del_mem_bounds hm
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log Y := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h1 : Real.log Y ≤ Real.log (m : ℝ) := Real.log_le_log hY0 hlo.le
  have h2 : Real.log (m : ℝ) ≤ Real.log 2 + Real.log Y := by
    calc Real.log (m : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) hhi
      _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) hY0.ne'
  have hupper : Real.log (m : ℝ) / Real.log Y ≤ 1 + 1 / Real.log Y := by
    rw [div_le_iff₀ hL0]
    have : (1 + 1 / Real.log Y) * Real.log Y = Real.log Y + 1 := by field_simp
    rw [this]; linarith
  refine ⟨?_, hupper, ?_⟩
  · rw [le_div_iff₀ hL0]; linarith
  · have : 1 / Real.log Y ≤ 1 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith

/-- P0069 page 53: the exact statement of the LEAF `upslack_deleted_density` of
SPLIT_upslack_raw_local_density, from the two LEAFs of this file. The density profile is
`upperDeletedProfile` at `log m / log Y` for `x >= exp 2` and zero below. PROVED from those
LEAFs. -/
theorem upslack_deleted_density_of_leaves {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ), (∀ x m, 0 ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨K, hK0, hLip⟩ := upslack_deleted_profile_lipschitz hω hz hε hε8
  have hpre := upslack_deleted_profile_prefix hω hz hε hε8
  let Df : ℝ → ℕ → ℝ := fun x m =>
    if Real.exp 2 ≤ x then
      upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)))
    else 0
  have hDpos : ∀ x : ℝ, Real.exp 2 ≤ x → ∀ m : ℕ, Df x m =
      upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) :=
    fun x hx m => if_pos hx
  have hDneg : ∀ x : ℝ, ¬ Real.exp 2 ≤ x → ∀ m : ℕ, Df x m = 0 :=
    fun x hx m => if_neg hx
  refine ⟨Df, K, ?_, ?_, ?_, ?_⟩
  · -- nonnegativity
    intro x m
    by_cases hx : Real.exp 2 ≤ x
    · rw [hDpos x hx m]; exact upperDeletedProfile_nonneg hω hε.le hε8 _
    · rw [hDneg x hx m]
  · -- local constancy in `m`
    intro x m hm m' hm'
    obtain ⟨hlo, hhi, hhalf⟩ := upslack_del_mem_bounds hm
    obtain ⟨hlo', hhi', -⟩ := upslack_del_mem_bounds hm'
    have hY0 : 0 < x ^ (11 / 20 + ε) := by linarith
    have hrhs : 0 ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) :=
      div_nonneg (mul_nonneg hK0 (abs_nonneg _)) hY0.le
    by_cases hx : Real.exp 2 ≤ x
    · rw [hDpos x hx m, hDpos x hx m']
      obtain ⟨-, hL1, -⟩ := upslack_logY_bounds hε hx
      obtain ⟨hu1, -, hu2⟩ := upslack_exponent_bounds hm hL1
      obtain ⟨hu1', -, hu2'⟩ := upslack_exponent_bounds hm' hL1
      have hL0 : 0 < Real.log (x ^ (11 / 20 + ε)) := by linarith
      have h1 := hLip _ hu1 hu2 _ hu1' hu2'
      have hdiff : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) -
          Real.log (m' : ℝ) / Real.log (x ^ (11 / 20 + ε))| ≤
          |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
        rw [div_sub_div_same, abs_div, abs_of_pos hL0]
        have h2 := upslack_del_abs_log_sub_le hY0 hlo.le hlo'.le
        have h3 : |Real.log (m : ℝ) - Real.log (m' : ℝ)| / Real.log (x ^ (11 / 20 + ε)) ≤
            |Real.log (m : ℝ) - Real.log (m' : ℝ)| := by
          rw [div_le_iff₀ hL0]
          nlinarith [abs_nonneg (Real.log (m : ℝ) - Real.log (m' : ℝ))]
        linarith
      calc _ ≤ K * |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) -
              Real.log (m' : ℝ) / Real.log (x ^ (11 / 20 + ε))| := h1
        _ ≤ K * (|(m : ℝ) - m'| / x ^ (11 / 20 + ε)) := mul_le_mul_of_nonneg_left hdiff hK0
        _ = K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by ring
    · rw [hDneg x hx m, hDneg x hx m', sub_zero, abs_zero]
      exact hrhs
  · -- the cap by the deleted integral
    intro η hη
    refine ⟨max (Real.exp 2) (Real.exp (2 * K / η)), fun x hx m hm => ?_⟩
    have hx2 : Real.exp 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxK : Real.exp (2 * K / η) ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨hx0, hL1, hLhalf⟩ := upslack_logY_bounds hε hx2
    obtain ⟨hu1, hu1L, hu2⟩ := upslack_exponent_bounds hm hL1
    have hL0 : 0 < Real.log (x ^ (11 / 20 + ε)) := by linarith
    have hlogx : 2 * K / η ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxK
    have hKL : K / Real.log (x ^ (11 / 20 + ε)) ≤ η := by
      rw [div_le_iff₀ hL0]
      have h1 : 2 * K ≤ Real.log x * η := (div_le_iff₀ hη).mp hlogx
      nlinarith
    rw [hDpos x hx2 m]
    have h1 := hLip _ hu1 hu2 1 le_rfl (by norm_num)
    rw [upperDeletedProfile_one] at h1
    have h2 : |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) - 1| ≤
        1 / Real.log (x ^ (11 / 20 + ε)) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : K * |Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) - 1| ≤
        K * (1 / Real.log (x ^ (11 / 20 + ε))) := mul_le_mul_of_nonneg_left h2 hK0
    have h4 : K * (1 / Real.log (x ^ (11 / 20 + ε))) = K / Real.log (x ^ (11 / 20 + ε)) := by
      ring
    have h5 := (abs_le.mp h1).2
    linarith
  · -- the prefix sums
    intro A hA
    obtain ⟨C, hC⟩ := hpre A hA
    refine ⟨max C (Real.exp 2), fun x hx t ht => ?_⟩
    have hx2 : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
    have hxC : C ≤ x := le_trans (le_max_left _ _) hx
    obtain ⟨hx0, -, -⟩ := upslack_logY_bounds hε hx2
    have hlogx : 0 ≤ Real.log x := by
      have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      exact Real.log_nonneg (by linarith)
    have hb := hC x hxC t ht
    have hsum : ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            Df x m / Real.log (x ^ (11 / 20 + ε))) =
        ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            upperDeletedProfile ω ε (Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε))) /
              Real.log (x ^ (11 / 20 + ε))) :=
      Finset.sum_congr rfl (fun m _ => by rw [hDpos x hx2 m])
    rw [hsum]
    refine hb.trans ?_
    have hZ : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hlogx _)
    calc C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
      _ ≤ max C (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hZ
      _ = max C (Real.exp 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

/-- Statement check: `upslack_deleted_density_of_leaves` has exactly the type of the LEAF
`upslack_deleted_density`. -/
example : @upslack_deleted_density = @upslack_deleted_density_of_leaves := rfl

end LeanLab.BHP1997.DecompC165d

/-
Split of leaf_divisor_prime_sum into five leaves: the pointwise norm bound,
the prime divisor count bound, the range bound on the modulus, the lower
power bound on P, and the eventual logarithmic absorption estimate.
No existing statement is changed and no new definition is introduced.
-/
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.S208PrimeBlockCoprime
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Bound each summand over a prime p at or above u by u to the power minus one half when t is real. -/
theorem leaf_divisor_prime_norm_bound {p : ℕ} (hp : p.Prime) {u t : ℝ} (hu : 0 < u)
    (hup : u ≤ (p : ℝ)) :
    ‖(1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤ u ^ (-1 / 2 : ℝ) := by
  have hre : (Thm4.half t).re = (1 / 2 : ℝ) := by simp [Thm4.half]
  rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hp.pos, hre,
    one_div, ← Real.rpow_neg (Nat.cast_nonneg p), neg_div]
  exact Real.rpow_le_rpow_of_nonpos hu hup (by norm_num)

/-- LEAF: Bound the number of distinct prime divisors of q that lie in a finite set S by log x over log 2 when 1 at most q at most x. -/
theorem leaf_divisor_card_le_log {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 1 ≤ x)
    (hqx : (q : ℝ) ≤ x) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ q) :
    (S.card : ℝ) ≤ Real.log x / Real.log 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hsub : S ⊆ q.primeFactors :=
    fun p hp => (hS p hp).1.mem_primeFactors (hS p hp).2 hq0.ne'
  exact ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (s208_primeFactors_card_le_log hq0)).trans
    (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq0) hqx)
      (Real.log_nonneg (by norm_num)))

/-- LEAF: Bound a modulus q at most sieveQ eps x by x when x is at least one. -/
theorem leaf_sieveQ_le_x {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x) :
    (q : ℝ) ≤ x := by
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hQ := S64LowExcCharNP.sieveQ_le_sixteenth hY
  rw [← Real.rpow_mul (zero_le_one.trans hx)] at hQ
  have hpow : x ^ ((11 / 20 + ε) * (1 / 16)) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx
        (show (11 / 20 + ε) * (1 / 16) ≤ (1 : ℝ) by linarith))
  exact (Nat.cast_le.mpr hqQ).trans (hQ.trans hpow)

/-- LEAF: Bound the lower power x to the one thirty-second over two by P from the lower bound on P in terms of x and eps. -/
theorem leaf_P_lower_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x P : ℝ} (hx : 1 ≤ x)
    (hP : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P) :
    x ^ (1 / 32 : ℝ) / 2 ≤ P := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hc : (1 / 9 : ℝ) ≤ upperC1 ε := by unfold upperC1; linarith
  have he : (1 / 32 : ℝ) ≤ (11 / 20 + ε) * upperC1 ε := by
    nlinarith [mul_nonneg hε.le (show 0 ≤ upperC1 ε by linarith)]
  have hxP : x ^ (1 / 32 : ℝ) ≤ P := by
    rw [← Real.rpow_mul hx0] at hP
    exact (Real.rpow_le_rpow_of_exponent_le hx he).trans hP
  exact (half_le_self (Real.rpow_nonneg hx0 _)).trans hxP

/-- LEAF: Eventually absorb the logarithmic factor with P to the minus one half into P to the one half times log x to the minus A', for P at least x to the one thirty-second over two. -/
theorem leaf_divisor_sum_tail_absorption {A' : ℝ} (hA' : 0 < A') :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ P : ℝ, x ^ (1 / 32 : ℝ) / 2 ≤ P →
        (Real.log x / Real.log 2) * P ^ (-1 / 2 : ℝ) ≤
          P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (A' + 1)
    (show (0 : ℝ) < 1 / 32 by norm_num)).bound
      (show 0 < Real.log 2 / 2 by positivity)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hgrowth] with x hx hpow
  intro P hP
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hP0 : 0 < P := (div_pos (Real.rpow_pos_of_pos hx0 _) two_pos).trans_le hP
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogx.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hpow
  have hlogbound : Real.log x / Real.log 2 ≤ P * Real.log x ^ (-A') := by
    apply (div_le_iff₀ hlog2).2
    calc
      Real.log x = Real.log x ^ (A' + 1) * Real.log x ^ (-A') := by
        rw [← Real.rpow_add hlogx, show A' + 1 + -A' = 1 by ring, Real.rpow_one]
      _ ≤ (Real.log 2 / 2 * x ^ (1 / 32 : ℝ)) * Real.log x ^ (-A') :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlogx.le _)
      _ = (x ^ (1 / 32 : ℝ) / 2 * Real.log x ^ (-A')) * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hlogx.le _)) hlog2.le
  have hPpow : P * P ^ (-1 / 2 : ℝ) = P ^ (1 / 2 : ℝ) := by
    calc
      _ = P ^ (1 : ℝ) * P ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hP0]; norm_num
  calc
    _ ≤ (P * Real.log x ^ (-A')) * P ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hlogbound (Real.rpow_nonneg hP0.le _)
    _ = _ := by rw [mul_right_comm, hPpow]

/-- The exact statement of leaf_divisor_prime_sum, proved from the five leaves. -/
theorem leaf_divisor_prime_sum_split {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) → P ≤ u → u ≤ v → v ≤ 2 * P → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ p ∈ ((Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).filter (fun p : ℕ => p ∣ q), (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤ C * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  have hev := leaf_divisor_sum_tail_absorption hA'
  rw [Filter.eventually_atTop] at hev
  obtain ⟨C0, hC0⟩ := hev
  refine ⟨max C0 1, ?_⟩
  intro x hx q hq hqQ P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hxC0 : C0 ≤ x := le_trans (le_max_left C0 1) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right C0 1) hx
  set S : Finset ℕ := ((Finset.range (⌊v⌋₊ + 1)).filter
    (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).filter (fun p : ℕ => p ∣ q)
  have hPlow : x ^ (1 / 32 : ℝ) / 2 ≤ P := leaf_P_lower_bound hε hε8 hx1 hPlo
  have hPpos : 0 < P := by
    have hxpow : 0 < x ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hPpos hPu
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hSdvd : ∀ p ∈ S, p ∣ q := fun p hp => (Finset.mem_filter.mp hp).2
  have hSpu : ∀ p ∈ S, u ≤ (p : ℝ) := by
    intro p hp
    exact le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
  have hq_x : (q : ℝ) ≤ x := leaf_sieveQ_le_x hε hε8 hx1 hq hqQ
  have hcard : (S.card : ℝ) ≤ Real.log x / Real.log 2 :=
    leaf_divisor_card_le_log hq hx1 hq_x S (fun p hp => ⟨hSprime p hp, hSdvd p hp⟩)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnorm : ‖∑ p ∈ S, (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
      (S.card : ℝ) * u ^ (-1 / 2 : ℝ) := by
    calc
      ‖∑ p ∈ S, (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖
          ≤ ∑ p ∈ S, ‖(1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S, u ^ (-1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact leaf_divisor_prime_norm_bound (hSprime p hp) hu_pos (hSpu p hp)
      _ = (S.card : ℝ) * u ^ (-1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcompare : (S.card : ℝ) * u ^ (-1 / 2 : ℝ) ≤
      (Real.log x / Real.log 2) * P ^ (-1 / 2 : ℝ) := by
    refine mul_le_mul hcard ?_ (Real.rpow_nonneg hu_pos.le _)
      (div_nonneg (Real.log_nonneg hx1) hlog2.le)
    exact Real.rpow_le_rpow_of_nonpos hPpos hPu (by norm_num)
  have htail : (Real.log x / Real.log 2) * P ^ (-1 / 2 : ℝ) ≤
      P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') :=
    hC0 x hxC0 P hPlow
  have hsum : ‖∑ p ∈ S, (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
      P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') :=
    le_trans (le_trans hnorm hcompare) htail
  have hnonneg : 0 ≤ P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') :=
    mul_nonneg (Real.rpow_nonneg hPpos.le _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hconst : (1 : ℝ) ≤ max C0 1 := le_max_right C0 1
  calc
    ‖∑ p ∈ S, (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖
        ≤ 1 * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by
          rw [one_mul]
          exact hsum
    _ ≤ max C0 1 * (P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :=
      mul_le_mul_of_nonneg_right hconst hnonneg
    _ = max C0 1 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d

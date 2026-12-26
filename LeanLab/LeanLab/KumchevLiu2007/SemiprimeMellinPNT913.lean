import LeanLab.BHP1997.T131PrimeWindow866
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.Abel514
import LeanLab.PNTPort.BVMax.Primes

/-!
An integer interval form of the ordinary prime number theorem for the
principal semiprime estimate of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Filter Finset
open LeanLab.PNTPort.BVMax
open LeanLab.BHP1997.Decomp132 (primeWeight)
open scoped BigOperators Topology

/-- P0088 page 15 and P0069 page 51 display 5.17. The ordinary prime number
theorem gives an error with any prescribed power of log X in the denominator
for prime counting relative to the discrete log density on integer intervals. -/
theorem primeDensity_interval_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, C ≤ X → ∀ L U : ℕ, L ≤ U → (U : ℝ) ≤ X →
      |∑ n ∈ Finset.Ioc L U, (primeWeight n - 1 / Real.log (n : ℝ))| ≤
        C * X * Real.log X ^ (-A) := by
  obtain ⟨D, Xd, hD, hθ⟩ := LeanLab.BHP1997.T131PrimeWindow866.theta_error_scaled
    (a := 1 / 2) (N := 1) (by norm_num) (by norm_num)
  let E := max D (Real.log 4 + 1) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left D (Real.log 4 + 1)]
  let C0 := max 1 (2 * E / Real.log 2)
  have hC0 : 1 ≤ C0 := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun X : ℝ => Real.log X ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp Real.tendsto_log_atTop
  have he := hlim.eventually ((isLittleO_exp_neg_mul_rpow_atTop one_pos (-(3 * A))).bound one_pos)
  have hg := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (he.and (hg.and
    ((eventually_gt_atTop (1 : ℝ)).and (eventually_ge_atTop Xd))))
  refine ⟨max X0 C0, hC0.trans (le_max_right _ _), fun X hX L U hLU hUX => ?_⟩
  obtain ⟨hexp, hgrowth, hX1, hXd⟩ := hX0 X ((le_max_left _ _).trans hX)
  have hX0' : 0 < X := by linarith
  have hℓ : 0 < Real.log X := Real.log_pos hX1
  let R := X * Real.log X ^ (-A)
  have hR : 0 < R := by dsimp [R]; positivity
  have hExp : Real.exp (-(Real.log X ^ (1 / 3 : ℝ))) ≤ Real.log X ^ (-A) := by
    change ‖Real.exp (-1 * Real.log X ^ (1 / 3 : ℝ))‖ ≤
      1 * ‖(Real.log X ^ (1 / 3 : ℝ)) ^ (-(3 * A))‖ at hexp
    rw [neg_mul, one_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul hℓ.le, show (1 / 3 : ℝ) * -(3 * A) = -A by ring] at hexp
    simpa only [one_mul] using hexp
  have hS : Real.sqrt X ≤ R := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hℓ.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0'.le _), one_mul,
      ← Real.sqrt_eq_rpow] at hgrowth
    dsimp [R]
    rw [Real.rpow_neg hℓ.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ Real.sqrt X * Real.sqrt X :=
        mul_le_mul_of_nonneg_left hgrowth (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hX0'.le
  have hR1 : 1 ≤ R := (by simpa using Real.sqrt_le_sqrt hX1.le : 1 ≤ Real.sqrt X).trans hS
  have hTheta {n : ℕ} (hnX : (n : ℝ) ≤ X) :
      |Chebyshev.theta (n : ℝ) - n| ≤ max D (Real.log 4 + 1) * R := by
    by_cases hSqrt : Real.sqrt X ≤ (n : ℝ)
    · have hθ' := hθ X hXd n (by rwa [← Real.sqrt_eq_rpow])
      calc
        _ ≤ D * n * Real.exp (-1 * Real.log X ^ (1 / 3 : ℝ)) := hθ'
        _ ≤ D * X * Real.log X ^ (-A) := by
          rw [neg_mul, one_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hnX hD) hExp (by positivity) (by positivity)
        _ = D * R := by dsimp [R]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le
    · have hnR : (n : ℝ) ≤ R := (le_of_not_ge hSqrt).trans hS
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc
        _ ≤ Chebyshev.theta (n : ℝ) + n := by
          have := abs_sub (Chebyshev.theta (n : ℝ)) (n : ℝ)
          simpa only [abs_of_nonneg (Chebyshev.theta_nonneg _),
            abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using this
        _ ≤ Real.log 4 * n + n := add_le_add
          (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)) le_rfl
        _ = (Real.log 4 + 1) * n := by ring
        _ ≤ (Real.log 4 + 1) * R := mul_le_mul_of_nonneg_left hnR (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
  have hnTheta (n : ℕ) : thetaN n 1 1 = Chebyshev.theta (n : ℝ) := by
    unfold thetaN Chebyshev.theta
    have hset : Finset.Icc 1 n = Finset.Ioc 0 n := by
      ext m
      simp [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [Nat.floor_natCast, hset]
    simp only [Nat.mod_one, true_and]
  have hEE {n : ℕ} (hnX : (n : ℝ) ≤ X) : |EE 1 1 n| ≤ E * R / Real.log 2 := by
    by_cases hn : 2 ≤ n
    · apply abel_bound 1 1 n hn
      intro j hj
      obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
      rw [CC_eq 1 1 j (by omega), hnTheta, Nat.totient_one, Nat.cast_one, div_one]
      rw [show Chebyshev.theta (j : ℝ) - ((j : ℝ) - 1) =
        (Chebyshev.theta (j : ℝ) - j) + 1 by ring]
      refine (abs_add_le _ _).trans ?_
      have h := hTheta ((Nat.cast_le.mpr hjn).trans hnX)
      rw [abs_one]
      dsimp only [E]
      rw [add_mul, one_mul]
      exact add_le_add h hR1
    · rw [EE_small 1 1 n (by omega), abs_zero]
      positivity
  have hprefix (n : ℕ) :
      ∑ k ∈ Finset.Icc 1 n, (primeWeight k - 1 / Real.log (k : ℝ)) = EE 1 1 n := by
    rw [Finset.sum_sub_distrib, EE_eq, Nat.totient_one, Nat.cast_one, div_one]
    unfold primeWeight piN liN
    congr 1
    simp only [Nat.mod_one, true_and]
    simp
  have hsplit := Finset.sum_Ioc_consecutive
    (fun n => primeWeight n - 1 / Real.log (n : ℝ)) (Nat.zero_le L) hLU
  have hzero (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simp_rw [hzero, hprefix] at hsplit
  rw [show (∑ n ∈ Finset.Ioc L U, (primeWeight n - 1 / Real.log (n : ℝ))) =
    EE 1 1 U - EE 1 1 L by linarith]
  calc
    _ ≤ |EE 1 1 U| + |EE 1 1 L| := abs_sub _ _
    _ ≤ E * R / Real.log 2 + E * R / Real.log 2 := add_le_add
      (hEE hUX) (hEE ((Nat.cast_le.mpr hLU).trans hUX))
    _ = (2 * E / Real.log 2) * R := by ring
    _ ≤ _ := by
      have hC : 2 * E / Real.log 2 ≤ max X0 C0 :=
        (le_max_right _ _).trans (le_max_right X0 C0)
      simpa only [R, mul_assoc] using mul_le_mul_of_nonneg_right hC hR.le

/-- P0069 page 51, display 5.17, the partial summation step. If every initial segment of the
interval from L to U carries an unweighted sum of size at most R, then a weight bounded by M with
total variation at most V along the interval changes the sum by at most M plus V times R. -/
theorem primeDensity_weighted_interval_abs_le (a F : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) {M V R : ℝ}
    (hM0 : 0 ≤ M) (hF : ∀ n ∈ Finset.Ioc L U, |F n| ≤ M)
    (hV : ∑ i ∈ Finset.Ico (L + 1) U, |F (i + 1) - F i| ≤ V)
    (hR : ∀ i : ℕ, L ≤ i → i ≤ U → |∑ m ∈ Finset.Ioc L i, a m| ≤ R) :
    |∑ n ∈ Finset.Ioc L U, a n * F n| ≤ (M + V) * R := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hV
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR L le_rfl hLU)
  rcases hLU.eq_or_lt with rfl | hlt
  · rw [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    positivity
  have hs : ∀ m ∈ Finset.Ioc L U, L + 1 ≤ m ∧ m ≤ U := fun m hm => by
    have := Finset.mem_Ioc.mp hm
    omega
  have h1 : ‖∑ m ∈ Finset.Ioc L U, ((a m : ℝ) : ℂ)‖ ≤ R := by
    have h := hR U hlt.le le_rfl
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum] at h
    exact h
  have h2 : ∀ i ∈ Finset.Ico (L + 1) U,
      ‖∑ m ∈ (Finset.Ioc L U).filter (fun m => m ≤ i), ((a m : ℝ) : ℂ)‖ ≤ R := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hf : (Finset.Ioc L U).filter (fun m => m ≤ i) = Finset.Ioc L i := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    have h := hR i (by omega) (by omega)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum] at h
    rw [hf]
    exact h
  have key := LeanLab.BHP1997.Decomp514Abel.weighted_sum_norm_le (Finset.Ioc L U) hs
    (fun m => ((F m : ℝ) : ℂ)) (fun m => ((a m : ℝ) : ℂ)) h1 h2
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] at key
  have he : ∑ n ∈ Finset.Ioc L U, a n * F n = ∑ n ∈ Finset.Ioc L U, F n * a n :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [he]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hR0)
  exact add_le_add (hF U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)) hV

/-- P0069 page 51, display 5.17, the weighted prime number theorem. For every positive A there
is C such that for X at least C and every integer interval from L to U below X, a weight F
bounded by M with total variation at most V satisfies the following bound. The sum of F over the
primes of the interval differs from the sum of F over all integers with density one over log by
at most C times M plus V times X over the power A of log X. -/
theorem primeDensity_weighted_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ X : ℝ, C ≤ X → ∀ L U : ℕ, L ≤ U → (U : ℝ) ≤ X →
      ∀ (F : ℕ → ℝ) (M V : ℝ), 0 ≤ M → (∀ n ∈ Finset.Ioc L U, |F n| ≤ M) →
        ∑ i ∈ Finset.Ico (L + 1) U, |F (i + 1) - F i| ≤ V →
        |∑ n ∈ Finset.Ioc L U, (primeWeight n - 1 / Real.log (n : ℝ)) * F n| ≤
          C * (M + V) * X * Real.log X ^ (-A) := by
  obtain ⟨C, -, hC⟩ := primeDensity_interval_log_saving A hA
  refine ⟨C, fun X hX L U hLU hUX F M V hM0 hF hV => ?_⟩
  have h := primeDensity_weighted_interval_abs_le (fun m => primeWeight m - 1 / Real.log (m : ℝ)) F hLU hM0
    hF hV (R := C * X * Real.log X ^ (-A))
    (fun i hLi hiU => hC X hX L i hLi ((Nat.cast_le.mpr hiU).trans hUX))
  calc _ ≤ (M + V) * (C * X * Real.log X ^ (-A)) := h
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task913

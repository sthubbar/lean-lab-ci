/-
AI wrote the Lean code. Codex task324, 2026-11-09.
Yamada arXiv 1511.03409v2, printed pages 22 to 24, Lemma 7.2 eqs 99 to 104.
The two analytic leaves split the nonprincipal characters at conductor log to the tenth Y.
Their budgets record the allocations needed for the exact final assembly.
Budget324 records a QUESTION about the numerical conversion after eq 104.
The final assembly has no sorry of its own. It remains CONDITIONAL ON the two leaves.
The sealed lemma72 in Decomp1552b is unchanged. Binary Goldbach is OPEN.
-/
import LeanLab.ChenExplicit.Decomp1552bL72Small
import LeanLab.ChenExplicit.Decomp1552bL72PrimeSum

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.Decomp324
open D1552

/-- Yamada arXiv 1511.03409v2 page 23 eqs 101 and 102, with the outer s sum
on page 24 after eq 104. Choose the exceptional prime and bound only characters whose
conductor is below log to the tenth Y. The displayed budget is a derived allowance for
this sector of eq 99. CONDITIONAL on the cited inputs to the repaired prime sum. -/
theorem small_conductor_sector (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N) :
    ∃ q₁ : ℕ, D1552.Adm N q₁ ∧
      ∀ (c : ℕ → ℝ) (X Y Z : ℝ), (∀ n, |c n| ≤ 1) →
        log Y ^ 10 < X → X ≤ N / D1552.z8 N → X * Y < 2 * N →
        D1552.z8 N < Y → D1552.z8 N ≤ Z →
        sectorMass true q₁ c X Y Z ≤ exp (-146) * X * Y / log Y ^ 4 := by
  obtain ⟨q₁, hq, hP⟩ := L72PrimeSum.repaired_small_prime_sum (N : ℝ) hN
  exact ⟨q₁, hq, fun c X Y Z hc hX hXu hXY hY hZ =>
    Small1552b.small_sector_of_leaves N hN q₁ hP c X Y Z hc hX hXu hXY hY hZ⟩

/-- LEAF. Yamada arXiv 1511.03409v2 page 24 eqs 103 and 104 and the outer s sum.
Bound only nonprincipal characters whose conductor is at least log to the tenth Y.
This bound is uniform in the omitted exceptional prime and has no residue choice. -/
theorem large_conductor_sector (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N)
    (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXupper : X ≤ N / D1552.z8 N)
    (hXY : X * Y < 2 * N) (hY : D1552.z8 N < Y) (hZ : D1552.z8 N ≤ Z) :
    sectorMass false q₁ c X Y Z ≤ 2 * exp (-145) * X * Y / log Y ^ 4 := by
  sorry

/-- The two sector allowances fit the Lemma 7.2 budget of Yamada page 23 eq 99. -/
theorem sector_budget (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    exp (-146) * X * Y / log Y ^ 4 + 2 * exp (-145) * X * Y / log Y ^ 4 ≤
      exp (-144) * X * Y / log Y ^ 4 := by
  have hcoef : exp (-146 : ℝ) + 2 * exp (-145 : ℝ) ≤ exp (-144 : ℝ) := by
    have he : (5 / 2 : ℝ) ≤ exp 1 := by
      have h2 := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      norm_num at h2
      exact h2
    have he1 : exp (-145 : ℝ) = exp (-146 : ℝ) * exp 1 := by rw [← exp_add]; norm_num
    have he2 : exp (-144 : ℝ) = exp (-146 : ℝ) * exp 1 ^ 2 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    rw [he1, he2]
    have ht : 1 + 2 * exp (1 : ℝ) ≤ exp 1 ^ 2 := by
      nlinarith [sq_nonneg (exp (1 : ℝ) - 5 / 2)]
    nlinarith only [mul_le_mul_of_nonneg_left ht (exp_nonneg (-146 : ℝ))]
  have hscale : 0 ≤ X * Y / log Y ^ 4 := by positivity
  have h := mul_le_mul_of_nonneg_right hcoef hscale
  convert h using 1 <;> ring

/-- The common size range is nonempty at X and Y equal to square root N. -/
theorem size_window (N : ℕ) (hN : exp (exp 36) < N) :
    log (sqrt (N : ℝ)) ^ 10 < sqrt (N : ℝ) ∧
      sqrt (N : ℝ) ≤ N / (N : ℝ) ^ ((1 : ℝ) / 8) ∧
      sqrt (N : ℝ) * sqrt (N : ℝ) < 2 * N ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) < sqrt (N : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 8) ≤ sqrt (N : ℝ) := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hL : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have h36 : (2 * (Nat.factorial 11 : ℝ)) < exp 36 := by
    have h := pow_div_factorial_le_exp 36 (by norm_num : (0 : ℝ) ≤ 36) 11
    norm_num at h ⊢
    linarith
  have hN1 : (1 : ℝ) < N := by
    have he : 1 < exp (exp (36 : ℝ)) := one_lt_exp_iff.mpr (exp_pos _)
    exact he.trans hN
  have hzpos : 0 < (N : ℝ) ^ ((1 : ℝ) / 8) := rpow_pos_of_pos hNp _
  have hspos : 0 < sqrt (N : ℝ) := sqrt_pos_of_pos hNp
  have ht : (Nat.factorial 11 : ℝ) < log (sqrt (N : ℝ)) := by
    rw [log_sqrt hNp.le]
    norm_num at h36 ⊢
    linarith only [h36, hL]
  have htpos : 0 < log (sqrt (N : ℝ)) := by
    exact (by positivity : (0 : ℝ) < Nat.factorial 11).trans ht
  have hpower : log (sqrt (N : ℝ)) ^ 10 < sqrt (N : ℝ) := by
    have he := pow_div_factorial_le_exp (log (sqrt (N : ℝ))) htpos.le 11
    rw [exp_log hspos] at he
    apply lt_of_lt_of_le _ he
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 11)).mpr
    calc
      _ < log (sqrt (N : ℝ)) ^ 10 * log (sqrt (N : ℝ)) :=
        mul_lt_mul_of_pos_left ht (pow_pos htpos 10)
      _ = _ := by ring
  have hupper : sqrt (N : ℝ) ≤ N / (N : ℝ) ^ ((1 : ℝ) / 8) := by
    apply (le_div_iff₀ hzpos).mpr
    rw [sqrt_eq_rpow, ← rpow_add hNp]
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      _ = _ := rpow_one _
  have hlow : (N : ℝ) ^ ((1 : ℝ) / 8) < sqrt (N : ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
  refine ⟨hpower, hupper, ?_, hlow, hlow.le⟩
  rw [mul_self_sqrt hNp.le]
  linarith

/-- Exact statement of the sealed lemma72, assembled from the strictly smaller sectors.
CONDITIONAL ON small_conductor_sector and large_conductor_sector. -/
theorem lemma72_from_sectors (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N) :
    ∃ q₁ : ℕ, Adm N q₁ ∧ ∀ (c : ℕ → ℝ) (res : ℕ → ℕ) (X Y Z : ℝ), (∀ n, |c n| ≤ 1) →
      (∀ d, 0 < d → Nat.Coprime (res d) d) → log Y ^ 10 < X → X ≤ N / z8 N →
      X * Y < 2 * N → z8 N < Y → z8 N ≤ Z → Lemma72At q₁ c res X Y Z := by
  obtain ⟨q₁, hq, hs⟩ := small_conductor_sector N hE hN
  refine ⟨q₁, hq, ?_⟩
  intro c res X Y Z hc hres hX hXupper hXY hY hZ
  have hXp : 0 ≤ X := (by positivity : 0 ≤ log Y ^ 10).trans hX.le
  have hYp : 0 ≤ Y := (rpow_nonneg (Nat.cast_nonneg N) _).trans hY.le
  unfold Lemma72At
  calc
    _ ≤ sectorMass true q₁ c X Y Z + sectorMass false q₁ c X Y Z :=
      discrepancy_le_sectors q₁ c res X Y Z hres
    _ ≤ exp (-146) * X * Y / log Y ^ 4 + 2 * exp (-145) * X * Y / log Y ^ 4 :=
      add_le_add (hs c X Y Z hc hX hXupper hXY hY hZ)
        (large_conductor_sector N hE hN q₁ c X Y Z hc hX hXupper hXY hY hZ)
    _ ≤ _ := sector_budget X Y hXp hYp

end LeanLab.ChenExplicit.Decomp324

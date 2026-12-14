/- Section 4. The Selberg weight and its basic estimates. AI wrote the Lean code. -/
import LeanLab.Teravainen2016.Restriction
import LeanLab.Teravainen2016.TernaryBridge

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Page 14, the number of excluded residues at a prime above w. -/
def envelopingOmega (w p : ℕ) : ℕ :=
  if p ≤ w then 0 else if p % 4 = 1 then 1 else 2

/-- Page 15, the squarefree multiplicative weight h.
The natural subtraction agrees with the printed denominator at primes above w. -/
noncomputable def envelopingH (w d : ℕ) : ℝ :=
  if Squarefree d then
    ∏ p ∈ d.primeFactors, (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ)
  else 0

/-- Page 15, the sum G_d of z. -/
noncomputable def envelopingG (w d : ℕ) (z : ℝ) : ℝ :=
  ∑ δ ∈ (Icc 1 ⌊z⌋₊).filter (fun δ => (Nat.lcm d δ : ℝ) ≤ z), envelopingH w δ

/-- Page 15, the Selberg coefficients rho_d. -/
noncomputable def envelopingRho (w d : ℕ) (z : ℝ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * envelopingG w d z / envelopingG w 1 z

/-- Page 15, the prime product with an inclusive upper endpoint to match G.
The printed strict endpoint is recorded as a QUESTION in PROGRESS.md. -/
noncomputable def envelopingPrimeProduct (w : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z), p

/-- Pages 14 to 15, membership in A_d, written on integer representatives. -/
def EnvelopingSifted (w d : ℕ) (m : ℤ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors,
    w < p ∧ ((p : ℤ) ∣ m ∨ (p % 4 = 3 ∧ (p : ℤ) ∣ m - 1))

/-- Display 4.3 at z equal to M to the power one tenth.
Residue zero is transported from the endpoint M, as in Restriction.lean. -/
noncomputable def envelopingBeta (w : ℕ) (W b : ℤ) (M n : ℕ) : ℝ :=
  let z := (M : ℝ) ^ ((1 : ℝ) / 10)
  let t := if n = 0 then M else n
  envelopingG w 1 z *
    (∑ d ∈ (envelopingPrimeProduct w z).divisors.filter
      (fun d => EnvelopingSifted w d (W * t + b)), envelopingRho w d z) ^ 2

/-- Display 4.3 is nonnegative because G_1 and the square are nonnegative. -/
theorem envelopingBeta_nonneg (w : ℕ) (W b : ℤ) (M n : ℕ) :
    0 ≤ envelopingBeta w W b M n := by
  unfold envelopingBeta
  apply mul_nonneg _ (sq_nonneg _)
  unfold envelopingG
  apply sum_nonneg
  intro δ hδ
  unfold envelopingH
  split_ifs
  · apply prod_nonneg
    intro p hp
    positivity
  · exact le_rfl

/-- A logarithmic cap above every prime weight used at a smaller scale. -/
noncomputable def envelopingCap (M : ℕ) : ℝ := (1 + Real.log M) ^ ((3 : ℝ) / 2)

/-- The original sieve capped only to remove large values away from the prime support. -/
noncomputable def restrictionBeta (w : ℕ) (W b : ℤ) (M n : ℕ) : ℝ :=
  min (envelopingBeta w W b M n) (envelopingCap M)

/-- Uniform constants for the subpower growth of the cap. -/
noncomputable def envelopingGrowthConstant (ε : ℝ) : ℝ :=
  (1 + 1 / (ε * 2 / 3)) ^ ((3 : ℝ) / 2)

/-- The cap is nonnegative at every natural scale. -/
theorem envelopingCap_nonneg (M : ℕ) : 0 ≤ envelopingCap M :=
  Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg M]) _

/-- The cap gives a nonnegative weight dominated by the original sieve. -/
theorem restrictionBeta_nonneg (w : ℕ) (W b : ℤ) (M n : ℕ) :
    0 ≤ restrictionBeta w W b M n :=
  le_min (envelopingBeta_nonneg w W b M n) (envelopingCap_nonneg M)

/-- The growth constant is positive for every positive exponent. -/
theorem envelopingGrowthConstant_pos {ε : ℝ} (hε : 0 < ε) :
    0 < envelopingGrowthConstant ε := by
  apply Real.rpow_pos_of_pos
  positivity

/-- The logarithmic cap has a uniform subpower bound at every positive scale. -/
theorem envelopingCap_le_rpow {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M) :
    envelopingCap M ≤ envelopingGrowthConstant ε * (M : ℝ) ^ ε := by
  let t := ε * 2 / 3
  have ht : 0 < t := by dsimp [t]; positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) hM1
  have hx : 1 ≤ (M : ℝ) ^ t := Real.one_le_rpow hM1 ht.le
  have hlog := Real.log_le_rpow_div hMp.le ht
  have hbase : 1 + Real.log M ≤ (1 + 1 / t) * (M : ℝ) ^ t := by
    calc 1 + Real.log M ≤ 1 + (M : ℝ) ^ t / t := by linarith
      _ ≤ (M : ℝ) ^ t + (M : ℝ) ^ t / t := by linarith
      _ = (1 + 1 / t) * (M : ℝ) ^ t := by ring
  calc envelopingCap M ≤ ((1 + 1 / t) * (M : ℝ) ^ t) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg M]) hbase (by norm_num)
    _ = envelopingGrowthConstant ε * (M : ℝ) ^ ε := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hMp.le _), ← Real.rpow_mul hMp.le]
      have he : t * ((3 : ℝ) / 2) = ε := by dsimp [t]; ring
      rw [he]
      rfl

/-- Every prime weight at L below M lies below the cap at M. -/
theorem fW_le_envelopingCap {W b : ℤ} (hW : 0 < W) {L M : ℕ}
    (hL : 1 ≤ L) (hLM : L ≤ M) (n : ℕ) : fW W b L n ≤ envelopingCap M := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hφ : (Nat.totient W.toNat : ℝ) ≤ W := by
    calc (Nat.totient W.toNat : ℝ) ≤ (W.toNat : ℝ) := by exact_mod_cast Nat.totient_le W.toNat
      _ = (W : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hW.le
  have hratio0 : 0 ≤ (Nat.totient W.toNat : ℝ) / W := div_nonneg (Nat.cast_nonneg _) hWr.le
  have hratio : (Nat.totient W.toNat : ℝ) / W ≤ 1 := (div_le_one hWr).mpr hφ
  have hratio' : ((Nat.totient W.toNat : ℝ) / W) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hratio0 hratio (by norm_num)
  have hlog : Real.log L ≤ 1 + Real.log M := by
    have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h := Real.log_le_log hLr (show (L : ℝ) ≤ M by exact_mod_cast hLM)
    linarith
  unfold fW
  split_ifs
  · calc _ ≤ Real.log L ^ ((3 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hratio' (Real.rpow_nonneg (Real.log_natCast_nonneg L) _)
      _ ≤ envelopingCap M := by
        simpa only [mul_one, envelopingCap] using Real.rpow_le_rpow (Real.log_natCast_nonneg L) hlog (by norm_num : (0 : ℝ) ≤ 3 / 2)
  · exact envelopingCap_nonneg M

/-- Proposition 4.1 iv and v for the uncapped sieve, on transported representatives. -/
def EnvelopingFourierExpansion (w : ℕ) (W b : ℤ) (M : ℕ) (D : ℝ → ℝ) : Prop :=
  ∃ v : ℕ → ℕ → ℂ,
    v 1 0 = 1 ∧
    (∀ q a : ℕ, (¬ Squarefree q ∨ (q : ℤ) ∣ W) → q ≠ 1 → v q a = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 1 ≤ q → ∀ a < q, Nat.Coprime a q →
      ‖v q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1)) ∧
    ∀ n < M, (envelopingBeta w W b M n : ℂ) =
      ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          v q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q))

/-- The capped weight has uniform growth and the original sieve has Fourier decay.
This is the bounded majorant version of Proposition 4.1 used in the restriction leaf. -/
def EnvelopingFourierBounds (w : ℕ) (W b : ℤ) (M : ℕ)
    (A D : ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ n < M,
    restrictionBeta w W b M n ≤ A ε * (M : ℝ) ^ ε) ∧
  EnvelopingFourierExpansion w W b M D

/-- Page 15, the local factors and their product are nonnegative. -/
theorem envelopingH_nonneg (w d : ℕ) : 0 ≤ envelopingH w d := by
  unfold envelopingH
  split_ifs
  · exact prod_nonneg (fun p _ => by positivity)
  · exact le_rfl

/-- Page 15, the sum G_d is nonnegative. -/
theorem envelopingG_nonneg (w d : ℕ) (z : ℝ) : 0 ≤ envelopingG w d z :=
  sum_nonneg (fun δ _ => envelopingH_nonneg w δ)

/-- Page 15, G_d is bounded by G_1 because its summation set is smaller. -/
theorem envelopingG_le (w d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    envelopingG w d z ≤ envelopingG w 1 z := by
  unfold envelopingG
  apply sum_le_sum_of_subset_of_nonneg
  · intro δ hδ
    obtain ⟨hδ, _⟩ := mem_filter.mp hδ
    refine mem_filter.mpr ⟨hδ, ?_⟩
    simp only [Nat.lcm_one_left]
    exact (Nat.cast_le.mpr (mem_Icc.mp hδ).2).trans (Nat.floor_le hz)
  · intro δ _ _
    exact envelopingH_nonneg w δ

/-- Page 15, the term delta equal to one gives G_1 at least one. -/
theorem envelopingG_one_le (w : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    1 ≤ envelopingG w 1 z := by
  have hmem : 1 ∈ (Icc 1 ⌊z⌋₊).filter (fun δ => (Nat.lcm 1 δ : ℝ) ≤ z) := by
    simp only [mem_filter, mem_Icc, le_refl, Nat.lcm_one_left, Nat.cast_one, true_and]
    exact ⟨Nat.le_floor (by simpa only [Nat.cast_one] using hz), hz⟩
  have h := single_le_sum (fun δ _ => envelopingH_nonneg w δ) hmem
  change envelopingH w 1 ≤ envelopingG w 1 z at h
  simpa only [envelopingH, squarefree_one, ite_true, Nat.primeFactors_one, prod_empty] using h

end LeanLab.Teravainen2016

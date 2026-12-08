/-
P0069, Baker Harman Pintz 1997, pages 25 to 27 and 42. ROUTE BURST S3 burst-20261208, KEEP
GOING after S3-01.

Proof of the statement of the EASY LEAF `T131SixPrimeSifted1208.leaf_sixPrime_sifted_eq_on_I1`,
on branch claude/BHP1997-S3-01-sifted: the basic sieve weight is 1 on the six prime count, for
large x. Every prime factor of a counted k is one of n1 to n6, each at least x to the power
0.10 by the page 42 region, and for log x at least 10 to the 10 that is above the sieve cutoff
exp of log x to the 9/10. The file imports no split file, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeSiftedEq1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-- For log x at least 10 to the 10, the sieve cutoff exp of log x to the 9/10 is at most
exp of log x over 10. PROVED. -/
theorem cutoff_le_exp_tenth {L : ℝ} (hL : (10 : ℝ) ^ (10 : ℕ) ≤ L) :
    Real.exp (L ^ (9 / 10 : ℝ)) ≤ Real.exp (L / 10) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h10 : (10 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have h1 : ((10 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)) hL
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
    linarith
  have hsplit : L = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have h9 : 0 ≤ L ^ (9 / 10 : ℝ) := Real.rpow_nonneg hL0.le _
  apply Real.exp_le_exp.mpr
  have : L ^ (9 / 10 : ℝ) * 10 ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
    mul_le_mul_of_nonneg_left h10 h9
  linarith

/-- The statement of the EASY LEAF `T131SixPrimeSifted1208.leaf_sixPrime_sifted_eq_on_I1`.
PROVED. -/
theorem sixPrime_sifted_eq_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (sixPrime D) x k = (sixPrime D) x k := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℕ))]
    with x hL
  intro k _
  unfold section4SiftedFamily
  simp only []
  set L := Real.log x with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  by_cases h0 : (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / L) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) = 0
  · rw [h0, zero_mul]
  obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hmemf := Finset.mem_filter.mp hn
  obtain ⟨hprod, hR, hp, h45⟩ := hmemf.2
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, _⟩ := hreg
  -- every exponent alpha j is at least 1/10
  have ha0 : 1 / 10 ≤ Real.log (n (Fin.castSucc 0) : ℝ) / L := by linarith
  have hbig : ∀ j : Fin 5, 1 / 10 ≤ Real.log (n j.castSucc : ℝ) / L := by
    intro j
    match j with
    | 0 => exact ha0
    | 1 => exact ha0.trans h01
    | 2 => exact ha0.trans (h01.trans h12)
    | 3 => exact ha0.trans (h01.trans (h12.trans h23))
    | 4 => exact ha0.trans (h01.trans (h12.trans (h23.trans h34)))
  have hcut : ∀ j : Fin 5, Real.exp (L ^ (9 / 10 : ℝ)) ≤ (n j.castSucc : ℝ) := by
    intro j
    have h1 := hbig j
    rw [le_div_iff₀ hL0] at h1
    have hpos : (0 : ℝ) < (n j.castSucc : ℝ) := by exact_mod_cast (hp j.castSucc).pos
    calc Real.exp (L ^ (9 / 10 : ℝ)) ≤ Real.exp (L / 10) := cutoff_le_exp_tenth hL
      _ ≤ Real.exp (Real.log (n j.castSucc : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n j.castSucc : ℝ) := Real.exp_log hpos
  have hcutall : ∀ i : Fin 6, ⌈Real.exp (L ^ (9 / 10 : ℝ))⌉₊ ≤ n i := by
    intro i
    refine Fin.lastCases ?_ (fun j => Nat.ceil_le.mpr (hcut j)) i
    have h4 := Nat.ceil_le.mpr (hcut 4)
    have hc4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
    rw [hc4] at h4
    exact h4.trans h45
  -- the least prime factor of k is one of the n i
  have hk1 : k ≠ 1 := by
    intro h1
    have hd : n 0 ∣ k := by
      rw [← hprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)
    rw [h1] at hd
    exact (hp 0).one_lt.ne' (Nat.dvd_one.mp hd)
  have hmin : ∃ i, k.minFac = n i := by
    have hmp : k.minFac.Prime := Nat.minFac_prime hk1
    have hdv : k.minFac ∣ ∏ i, n i := by rw [hprod]; exact Nat.minFac_dvd k
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hmp.prime _).mp hdv
    exact ⟨i, (Nat.prime_dvd_prime_iff_eq hmp (hp i)).mp hi⟩
  obtain ⟨i, hi⟩ := hmin
  have hsw : siftedWeight k ⌈Real.exp (L ^ (9 / 10 : ℝ))⌉₊ = 1 := by
    unfold siftedWeight
    rw [if_pos (Or.inr (by rw [hi]; exact hcutall i))]
  rw [hsw, mul_one]

end LeanLab.BHP1997.T131SixPrimeSiftedEq1208

#print axioms LeanLab.BHP1997.T131SixPrimeSiftedEq1208.cutoff_le_exp_tenth
#print axioms LeanLab.BHP1997.T131SixPrimeSiftedEq1208.sixPrime_sifted_eq_on_I1

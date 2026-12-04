/-
Split of the LEAF `premise_of_range` of SPLIT_lifted_bound_of_allLevels into one leaf, the explicit
Mertens bound on all primes of a range, with an assembly that has the leaf's statement verbatim
and uses no sorry.

The assembly does the reductions of step 7 of the hand proof of `fixedKappa_of_allLevels`: levels u
below y₀ are raised to y₀, a level w ≤ y₀ gives the empty product, each factor (1 - g' n p)⁻¹ is
at most (1 - (1 + η)/p)⁻¹, and the primes of P' outside Q' in [u, w) are a subset of all primes in
[max u y₀, w). What is left is Mertens on all primes of a range, the leaf `mertens_range_product`.

This file adds no definition, changes no existing file, and leaves the sealed statements untouched.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BS2022GRH.SPLIT_lifted_bound_of_allLevels

set_option maxHeartbeats 1000000

namespace LeanLab.BS2022GRH.SieveAllLevels1611
open Real Finset Classical

private lemma factor_eq (η : ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (1 - (1 + η) / p) = (1 - 1 / p) * (1 - η / (p - 1)) := by
  have h1 : p ≠ 0 := by linarith
  have h2 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma neg_log_one_sub_eta_le {η : ℝ} (hη0 : 0 < η) (hηh : η ≤ 1 / 2) {p : ℝ}
    (hp : 2 ≤ p) : -Real.log (1 - η / (p - 1)) ≤ 2 * (η / (p - 1)) := by
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  set t := η / (p - 1) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have hts : t ≤ η := by
    rw [ht]
    exact div_le_self hη0.le (by linarith)
  have hth : t ≤ 1 / 2 := le_trans hts hηh
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hlog
  have hkey : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp
    ring
  rw [hkey] at hlog
  have hfin : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ hpos]
    nlinarith [ht0, hth]
  linarith

private lemma one_le_prod_of_one_le {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : (1 : ℝ) * 1 ≤ f a * ∏ i ∈ s, f i :=
      mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
    simpa using h3

private lemma prod_le_prod_of_subset_one_le {s t : Finset ℕ} {f : ℕ → ℝ} (h : s ⊆ t)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hsd := Finset.prod_sdiff (f := f) h
  have hnonneg : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (h1 i (h hi)))
  have hge : (1 : ℝ) ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_of_one_le (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hge hnonneg
    _ = ∏ i ∈ t, f i := hsd

private lemma prod_eta_inv_le {η : ℝ} (hη0 : 0 < η) (hηh : η ≤ 1 / 2) (s : Finset ℕ)
    (hp2 : ∀ p ∈ s, (2 : ℝ) ≤ (p : ℝ)) :
    ∏ p ∈ s, (1 - η / ((p : ℝ) - 1))⁻¹ ≤ Real.exp (2 * η * ∑ p ∈ s, 1 / ((p : ℝ) - 1)) := by
  have hpos : ∀ p ∈ s, 0 < 1 - η / ((p : ℝ) - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by have := hp2 p hp; linarith
    have hle : η / ((p : ℝ) - 1) ≤ 1 / 2 := le_trans (div_le_self hη0.le hp1) hηh
    linarith
  have hQ : 0 < ∏ p ∈ s, (1 - η / ((p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos (fun p hp => inv_pos.2 (hpos p hp))
  rw [← Real.exp_log hQ, Real.exp_le_exp]
  rw [Real.log_prod (fun p hp => (inv_pos.2 (hpos p hp)).ne')]
  calc ∑ p ∈ s, Real.log ((1 - η / ((p : ℝ) - 1))⁻¹)
      = ∑ p ∈ s, -Real.log (1 - η / ((p : ℝ) - 1)) := by
        exact Finset.sum_congr rfl (fun p _ => Real.log_inv _)
    _ ≤ ∑ p ∈ s, 2 * (η / ((p : ℝ) - 1)) :=
        Finset.sum_le_sum (fun p hp => neg_log_one_sub_eta_le hη0 hηh (hp2 p hp))
    _ = 2 * η * ∑ p ∈ s, 1 / ((p : ℝ) - 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring

private lemma prod_one_sub_inv_le {u w : ℝ} (hu3 : 3 ≤ u) (huw : u < w) :
    (∏ p ∈ (Ioc ⌊u - 1⌋₊ ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))⁻¹ ≤
      (Real.log w / Real.log (u - 1)) *
        Real.exp (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) := by
  have hy : 2 ≤ u - 1 := by linarith
  have hyx : u - 1 ≤ w := by linarith
  have hlu : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  set P := ∏ p ∈ (Ioc ⌊u - 1⌋₊ ⌊w⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) with hP
  have hM : |Real.log P + (Real.log (Real.log w) - Real.log (Real.log (u - 1)))| ≤
      4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ)) :=
    LeanLab.AlmostPrimes.Decomp1528b.mertens3_block (y := u - 1) (x := w) hy hyx
  have hPpos : 0 < P := by
    rw [hP]
    apply Finset.prod_pos
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hlow : -(Real.log (Real.log w) - Real.log (Real.log (u - 1))) -
      (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) ≤ Real.log P := by
    have := (abs_le.mp hM).1
    linarith
  have hratio : 0 < Real.log w / Real.log (u - 1) := div_pos hlw hlu
  have key : Real.log P⁻¹ ≤ Real.log (Real.log w / Real.log (u - 1)) +
      (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) := by
    rw [Real.log_inv, Real.log_div hlw.ne' hlu.ne']
    linarith
  calc P⁻¹ = Real.exp (Real.log P⁻¹) := (Real.exp_log (inv_pos.2 hPpos)).symm
    _ ≤ Real.exp (Real.log (Real.log w / Real.log (u - 1)) +
          (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ)))) := Real.exp_le_exp.mpr key
    _ = (Real.log w / Real.log (u - 1)) *
          Real.exp (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hratio]

private lemma sum_inv_primes_block_le {u w K : ℝ} (hu3 : 3 ≤ u) (huw : u < w) (hK : 1 < K)
    (hKw : Real.log w ≤ K * Real.log u) :
    ∑ p ∈ (Ioc ⌊u - 1⌋₊ ⌊w⌋₊).filter Nat.Prime, 1 / (p : ℝ) ≤
      Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) + 4 / Real.log (u - 1) := by
  have hy : 2 ≤ u - 1 := by linarith
  have hyx : u - 1 ≤ w := by linarith
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (y := u - 1) (x := w) hy hyx
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlu1 : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogu : Real.log (u / (u - 1)) = Real.log u - Real.log (u - 1) :=
    Real.log_div (by linarith) (by linarith)
  have h1 : ∑ p ∈ (Ioc ⌊u - 1⌋₊ ⌊w⌋₊).filter Nat.Prime, 1 / (p : ℝ)
      ≤ Real.log (Real.log w / Real.log (u - 1)) + 4 / Real.log (u - 1) := by
    have h2 := (abs_le.mp hM).2
    have e : Real.log (Real.log w) - Real.log (Real.log (u - 1)) =
        Real.log (Real.log w / Real.log (u - 1)) :=
      (Real.log_div hlw.ne' hlu1.ne').symm
    linarith
  have h2 : Real.log (Real.log w / Real.log (u - 1)) ≤
      Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) := by
    have hquot : Real.log w / Real.log (u - 1) ≤ K * (Real.log u / Real.log (u - 1)) := by
      have h0 := div_le_div_of_nonneg_right hKw hlu1.le
      calc Real.log w / Real.log (u - 1) ≤ (K * Real.log u) / Real.log (u - 1) := h0
        _ = K * (Real.log u / Real.log (u - 1)) := by ring
    have hposquot : 0 < Real.log w / Real.log (u - 1) := div_pos hlw hlu1
    have hposK : 0 < K * (Real.log u / Real.log (u - 1)) :=
      mul_pos (by linarith) (div_pos hlu hlu1)
    have h3 : Real.log (Real.log w / Real.log (u - 1)) ≤
        Real.log (K * (Real.log u / Real.log (u - 1))) := Real.log_le_log hposquot hquot
    have h4 : Real.log (K * (Real.log u / Real.log (u - 1))) =
        Real.log K + Real.log (Real.log u / Real.log (u - 1)) :=
      Real.log_mul (by linarith) (div_pos hlu hlu1).ne'
    have h5 : Real.log (Real.log u / Real.log (u - 1)) ≤
        Real.log (u / (u - 1)) / Real.log (u - 1) := by
      have e : Real.log u / Real.log (u - 1) = 1 + Real.log (u / (u - 1)) / Real.log (u - 1) := by
        rw [hlogu]
        field_simp
        ring
      rw [e]
      have ht0 : 0 < Real.log (u / (u - 1)) / Real.log (u - 1) := by
        apply div_pos _ hlu1
        apply Real.log_pos
        rw [lt_div_iff₀ (by linarith)]
        linarith
      have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.log (u / (u - 1)) / Real.log (u - 1)
        by linarith)
      linarith
    linarith
  linarith

private lemma one_div_pp1_le_two (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [show (2 : ℝ) * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
  rw [div_le_div_iff₀ (by linarith : (0:ℝ) < (p:ℝ) - 1) (by linarith : (0:ℝ) < (p:ℝ))]
  linarith

/-- LEAF: step 7 of the hand proof of `fixedKappa_of_allLevels`, the analytic core: for all primes p
of a range [u, w) with u ≥ Y and log w ≤ K log u, ∏ (1 - (1 + η)/p)⁻¹ ≤ (1 + ε) log w / log u once
η is small and Y large. By Mertens' second theorem with explicit error, Rosser and Schoenfeld 1962
Theorem 5, ∑_{u ≤ p < w} 1/p ≤ log (log w / log u) + O(1/log² u), the product is at most
(log w / log u)^{1+η} (1 + O(1/u) + O(1/log² u)) ≤ K^η (1 + o(1)) log w / log u.
HARD: explicit Mertens is not in Mathlib. Strictly easier than the parent: no sieve system, no
density function, no excluded set. Non-vacuity: for K ≤ 1 the range condition forces w ≤ u, and
for K > 1 it is the classical Mertens statement. -/
theorem mertens_range_product {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ Y : ℝ, 2 ≤ Y ∧ ∀ u w : ℝ, Y ≤ u → u < w → log w ≤ K * log u →
      ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 - (1 + η) / (p : ℝ))⁻¹ ≤ (1 + ε) * (log w / log u) := by
  set L := Real.log (1 + ε) with hLdef
  have hL : 0 < L := Real.log_pos (by linarith)
  set A := |Real.log K| + 1 with hAdef
  have hA1 : 1 ≤ A := by
    have := abs_nonneg (Real.log K)
    linarith
  have hA : 0 < A := by linarith
  set η := min (1 / 2 : ℝ) (L / (64 * A)) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hL (by positivity))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηle : 4 * η ≤ 2 := by linarith
  have hηA : 4 * η * A ≤ L / 16 := by
    have hle : η ≤ L / (64 * A) := min_le_right _ _
    have hAA : η * A ≤ L / 64 := by
      calc η * A ≤ (L / (64 * A)) * A := mul_le_mul_of_nonneg_right hle hA.le
        _ = L / 64 := by field_simp
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (64 / L) + 3 + 16 / L + Real.exp 1)
  have hexp1 : 0 < Real.exp (64 / L) := Real.exp_pos _
  have hexp2 : 0 < Real.exp 1 := Real.exp_pos 1
  have h16L : (0 : ℝ) < 16 / L := by positivity
  have hN3 : (3 : ℝ) < (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨η, hη0, hη1, (N : ℝ), ?_, ?_⟩
  · have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  intro u w hYu huw hKw
  have hu3 : 3 ≤ u := by
    have : (3 : ℝ) ≤ u := by linarith
    exact_mod_cast this
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlu1 : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
  have hNm1 : Real.exp (64 / L) + 2 + 16 / L ≤ u - 1 := by linarith
  have hlogN : 64 / L ≤ Real.log (u - 1) := by
    have h1 : Real.log (Real.exp (64 / L)) ≤ Real.log (u - 1) :=
      Real.log_le_log hexp1 (by linarith)
    rwa [Real.log_exp] at h1
  have hlogN1 : (1 : ℝ) ≤ Real.log (u - 1) := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (u - 1) := Real.log_le_log hexp2 (by linarith)
    rwa [Real.log_exp] at h1
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    push_cast [hN1]
    ring
  have hfloor : (16 / L : ℝ) ≤ ((⌊u - 1⌋₊ : ℕ) : ℝ) := by
    have hge : (16 / L : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hmono : ⌊(N : ℝ) - 1⌋₊ ≤ ⌊u - 1⌋₊ := Nat.floor_mono (by linarith)
    have hfl : ⌊(N : ℝ) - 1⌋₊ = N - 1 := by
      rw [← hcast, Nat.floor_natCast]
    calc (16 / L : ℝ) ≤ (N : ℝ) - 1 := hge
      _ = ((N - 1 : ℕ) : ℝ) := hcast.symm
      _ = ((⌊(N : ℝ) - 1⌋₊ : ℕ) : ℝ) := by rw [hfl]
      _ ≤ ((⌊u - 1⌋₊ : ℕ) : ℝ) := by exact_mod_cast hmono
  by_cases hK : K ≤ 1
  · exfalso
    have h1 : K * Real.log u ≤ Real.log u := by
      have := mul_le_of_le_one_left hlu.le hK
      linarith
    have h2 : Real.log u < Real.log w := Real.log_lt_log (by linarith) huw
    linarith
  · have hK1 : 1 < K := not_le.mp hK
    set S := (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) with hS
    set S' := (Ioc ⌊u - 1⌋₊ ⌊w⌋₊).filter Nat.Prime with hSP
    have hp2 : ∀ p ∈ S, (2 : ℝ) ≤ (p : ℝ) := by
      intro p hp
      rw [hS, mem_filter, mem_range] at hp
      exact_mod_cast hp.2.1.two_le
    have hp2' : ∀ p ∈ S', (2 : ℝ) ≤ (p : ℝ) := by
      intro p hp
      rw [hSP, mem_filter] at hp
      exact_mod_cast hp.2.two_le
    have hsub : S ⊆ S' := by
      intro p hp
      rw [hS, mem_filter, mem_range] at hp
      obtain ⟨-, hpp, hup, hpw⟩ := hp
      rw [hSP, mem_filter, mem_Ioc]
      refine ⟨⟨?_, ?_⟩, hpp⟩
      · have h1 : ((⌊u - 1⌋₊ : ℕ) : ℝ) ≤ u - 1 := Nat.floor_le (by linarith)
        have h2 : (u - 1 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast lt_of_le_of_lt h1 h2
      · exact Nat.le_floor (le_of_lt hpw)
    have hone1 : ∀ p ∈ S', 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      intro p hp
      have h2 := hp2' p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one hp0]
        linarith
      have hrec : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      have hpos : 0 < 1 - 1 / (p : ℝ) := by linarith
      have hle : (1 : ℝ) - 1 / (p : ℝ) ≤ 1 := by linarith
      exact (one_le_inv₀ hpos).2 hle
    have hone2 : ∀ p ∈ S', 1 ≤ (1 - η / ((p : ℝ) - 1))⁻¹ := by
      intro p hp
      have h2 := hp2' p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hle : η / ((p : ℝ) - 1) ≤ 1 / 2 := le_trans (div_le_self hη0.le hp1) hηhalf
      have hrec : (0 : ℝ) < η / ((p : ℝ) - 1) := by positivity
      have hpos : 0 < 1 - η / ((p : ℝ) - 1) := by linarith
      have hle2 : (1 : ℝ) - η / ((p : ℝ) - 1) ≤ 1 := by linarith
      exact (one_le_inv₀ hpos).2 hle2
    have hstep : ∏ p ∈ S, (1 - (1 + η) / (p : ℝ))⁻¹ =
        (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ S, (1 - η / ((p : ℝ) - 1))⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hp => by
        rw [factor_eq η (hp2 p hp), mul_inv])
    have hle1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ S', (1 - 1 / (p : ℝ))⁻¹ :=
      prod_le_prod_of_subset_one_le hsub (fun p hp => hone1 p hp)
    have hle2 : ∏ p ∈ S, (1 - η / ((p : ℝ) - 1))⁻¹ ≤
        ∏ p ∈ S', (1 - η / ((p : ℝ) - 1))⁻¹ :=
      prod_le_prod_of_subset_one_le hsub (fun p hp => hone2 p hp)
    have hP : ∏ p ∈ S', (1 - 1 / (p : ℝ))⁻¹ ≤
        (Real.log w / Real.log (u - 1)) *
          Real.exp (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) := by
      rw [hSP, Finset.prod_inv_distrib]
      exact prod_one_sub_inv_le hu3 huw
    have hsum2 : ∑ p ∈ S', 1 / ((p : ℝ) - 1) ≤ 2 * ∑ p ∈ S', 1 / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [hSP, mem_filter] at hp
      exact one_div_pp1_le_two p hp.2.two_le
    have hsum3 : ∑ p ∈ S', 1 / (p : ℝ) ≤
        Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) + 4 / Real.log (u - 1) :=
      sum_inv_primes_block_le hu3 huw hK1 hKw
    have hQ : ∏ p ∈ S', (1 - η / ((p : ℝ) - 1))⁻¹ ≤
        Real.exp (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
          4 / Real.log (u - 1))) := by
      have h1 := prod_eta_inv_le hη0 hηhalf S' hp2'
      have hEta : ∑ p ∈ S', 1 / ((p : ℝ) - 1) ≤
          2 * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) + 4 / Real.log (u - 1)) := by
        nlinarith [hsum2, hsum3]
      have h2 : 2 * η * ∑ p ∈ S', 1 / ((p : ℝ) - 1) ≤
          4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) + 4 / Real.log (u - 1)) := by
        nlinarith [hη0.le, hEta]
      calc ∏ p ∈ S', (1 - η / ((p : ℝ) - 1))⁻¹
          ≤ Real.exp (2 * η * ∑ p ∈ S', 1 / ((p : ℝ) - 1)) := h1
        _ ≤ Real.exp (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
            4 / Real.log (u - 1))) := Real.exp_le_exp.mpr h2
    have hδ1 : Real.log (u / (u - 1)) ≤ 1 / (u - 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < u) (by linarith : (0:ℝ) < u - 1))
      have e : u / (u - 1) - 1 = 1 / (u - 1) := by
        rw [div_sub_one (by linarith)]
        norm_num
      linarith
    have hL16 : L * (16 / L) = 16 := by field_simp
    have hL64 : L * (64 / L) = 64 := by field_simp
    have hδ2 : (1 : ℝ) / (u - 1) ≤ L / 16 := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < u - 1) (by norm_num : (0:ℝ) < 16)]
      nlinarith [hNm1, hL, hL16]
    have hδ3 : Real.log (u / (u - 1)) / Real.log (u - 1) ≤ L / 16 := by
      have h1 : Real.log (u / (u - 1)) / Real.log (u - 1) ≤ (1 / (u - 1)) / Real.log (u - 1) :=
        div_le_div_of_nonneg_right hδ1 hlu1.le
      have h2 : (1 / (u - 1)) / Real.log (u - 1) ≤ (L / 16) / Real.log (u - 1) :=
        div_le_div_of_nonneg_right hδ2 hlu1.le
      have h3 : (L / 16) / Real.log (u - 1) ≤ L / 16 := by
        rw [div_le_iff₀ hlu1]
        nlinarith [hlogN1, hL]
      linarith
    have hg1 : 4 / Real.log (u - 1) ≤ L / 8 := by
      rw [div_le_iff₀ hlu1]
      nlinarith [hlogN, hL, hL64]
    have hg2 : (1 : ℝ) / (2 * (⌊u - 1⌋₊ : ℝ)) ≤ L / 32 := by
      have hfl0 : (0 : ℝ) < (⌊u - 1⌋₊ : ℝ) := by linarith [hfloor, hL]
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * (⌊u - 1⌋₊ : ℝ))]
      nlinarith [hfloor, hL, hL16]
    have hg3 : 4 * η * Real.log K ≤ L / 16 := by
      have h1 : 4 * η * Real.log K ≤ 4 * η * |Real.log K| := by
        have := hη0.le
        nlinarith [le_abs_self (Real.log K)]
      have h2 : 4 * η * |Real.log K| ≤ 4 * η * A := by
        have := hη0.le
        nlinarith [abs_nonneg (Real.log K)]
      linarith
    have hg4 : 4 * η * (Real.log (u / (u - 1)) / Real.log (u - 1)) ≤ L / 8 := by
      have h1 : 4 * η * (Real.log (u / (u - 1)) / Real.log (u - 1)) ≤
          4 * η * (L / 16) := mul_le_mul_of_nonneg_left hδ3 (by linarith : (0:ℝ) ≤ 4 * η)
      have h2 : 4 * η * (L / 16) ≤ 2 * (L / 16) :=
        mul_le_mul_of_nonneg_right hηle (by linarith)
      linarith
    have hg5 : 4 * η * (4 / Real.log (u - 1)) ≤ L / 4 := by
      have h0 : 0 ≤ 4 / Real.log (u - 1) := div_nonneg (by norm_num) hlu1.le
      have h1 : 4 * η * (4 / Real.log (u - 1)) ≤ 2 * (4 / Real.log (u - 1)) := by
        have := mul_le_mul_of_nonneg_right hηle h0
        linarith
      have h2 : 2 * (4 / Real.log (u - 1)) ≤ 2 * (L / 8) := by linarith
      linarith
    have hg6 : Real.log (u / (u - 1)) / Real.log (u - 1) ≤ L / 16 := hδ3
    have hexpand : 4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
        4 / Real.log (u - 1)) =
        4 * η * Real.log K + 4 * η * (Real.log (u / (u - 1)) / Real.log (u - 1)) +
          4 * η * (4 / Real.log (u - 1)) := by ring
    have herr : 4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ)) +
        4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) + 4 / Real.log (u - 1)) +
        Real.log (u / (u - 1)) / Real.log (u - 1) ≤ L := by
      rw [hexpand]
      linarith [hg1, hg2, hg3, hg4, hg5, hg6]
    have hlogu_split : Real.log u / Real.log (u - 1) ≤
        Real.exp (Real.log (u / (u - 1)) / Real.log (u - 1)) := by
      have hsplit2 : Real.log u / Real.log (u - 1) =
          1 + Real.log (u / (u - 1)) / Real.log (u - 1) := by
        rw [Real.log_div (by linarith : u ≠ 0) (by linarith : u - 1 ≠ 0)]
        field_simp
        ring
      rw [hsplit2]
      have := Real.add_one_le_exp (Real.log (u / (u - 1)) / Real.log (u - 1))
      linarith
    have hratio : Real.log w / Real.log (u - 1) =
        (Real.log w / Real.log u) * (Real.log u / Real.log (u - 1)) := by
      have hw := hlw.ne'
      have hu := hlu.ne'
      have hu1 := hlu1.ne'
      rw [div_mul_div_comm]
      rw [show Real.log w * Real.log u = Real.log u * Real.log w by ring]
      rw [mul_div_mul_left _ _ hlu.ne']
    have hexpL : Real.exp L = 1 + ε := by
      rw [hLdef, Real.exp_log (by linarith)]
    have hPnonneg : (0 : ℝ) ≤ ∏ p ∈ S', (1 - 1 / (p : ℝ))⁻¹ :=
      Finset.prod_nonneg (fun p hp => (inv_pos.2 (by
        have h2 := hp2' p hp
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
          rw [div_lt_one hp0]
          linarith
        linarith)).le)
    calc ∏ p ∈ S, (1 - (1 + η) / (p : ℝ))⁻¹
        = (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ S, (1 - η / ((p : ℝ) - 1))⁻¹) := hstep
      _ ≤ (∏ p ∈ S', (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ S', (1 - η / ((p : ℝ) - 1))⁻¹) := by
          have hc : (0 : ℝ) ≤ ∏ p ∈ S, (1 - η / ((p : ℝ) - 1))⁻¹ :=
            Finset.prod_nonneg (fun p hp => (inv_pos.2 (by
              
              have h2 := hp2 p hp
              have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
              have hle : η / ((p : ℝ) - 1) ≤ 1 / 2 := le_trans (div_le_self hη0.le hp1) hηhalf
              linarith)).le)
          exact mul_le_mul hle1 hle2 hc hPnonneg
      _ ≤ ((Real.log w / Real.log (u - 1)) *
            Real.exp (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ)))) *
          Real.exp (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
            4 / Real.log (u - 1))) := by
          have hc0 : (0 : ℝ) ≤ ∏ p ∈ S', (1 - η / ((p : ℝ) - 1))⁻¹ :=
            Finset.prod_nonneg (fun p hp => (inv_pos.2 (by
              have h2 := hp2' p hp
              have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
              have hle : η / ((p : ℝ) - 1) ≤ 1 / 2 := le_trans (div_le_self hη0.le hp1) hηhalf
              linarith)).le)
          have hb0 : (0 : ℝ) ≤ (Real.log w / Real.log (u - 1)) *
              Real.exp (4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) :=
            mul_nonneg (div_pos hlw hlu1).le (Real.exp_pos _).le
          exact mul_le_mul hP hQ hc0 hb0
      _ = (Real.log w / Real.log (u - 1)) *
          Real.exp ((4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) +
            (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
              4 / Real.log (u - 1)))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = (Real.log w / Real.log u) * (Real.log u / Real.log (u - 1)) *
          Real.exp ((4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) +
            (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
              4 / Real.log (u - 1)))) := by
          rw [hratio]
      _ ≤ (Real.log w / Real.log u) * (Real.exp (Real.log (u / (u - 1)) / Real.log (u - 1)) *
          Real.exp ((4 / Real.log (u - 1) + 1 / (2 * (⌊u - 1⌋₊ : ℝ))) +
            (4 * η * (Real.log K + Real.log (u / (u - 1)) / Real.log (u - 1) +
              4 / Real.log (u - 1))))) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (div_pos hlw hlu).le
          exact mul_le_mul_of_nonneg_right hlogu_split (Real.exp_pos _).le
      _ ≤ (Real.log w / Real.log u) * Real.exp L := by
          apply mul_le_mul_of_nonneg_left _ (div_pos hlw hlu).le
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [herr]
      _ = (1 + ε) * (Real.log w / Real.log u) := by
          rw [hexpL]
          ring


/-- **Assembly**, CONDITIONAL ON `mertens_range_product`: the statement of `premise_of_range`
verbatim. -/
theorem premise_of_range_split {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ Y : ℝ, ∀ (P' : Set ℕ) (Q' : Finset ℕ) (g' : ℕ → ℕ → ℝ) (z' y₀ : ℝ),
      (∀ p ∈ P', p.Prime) → (∀ n, ∀ p ∈ P', 0 ≤ g' n p ∧ g' n p < 1) →
      Y ≤ y₀ → log z' ≤ K * log y₀ →
      (∀ p ∈ P', p ∉ Q' → y₀ ≤ (p : ℝ)) →
      (∀ n, ∀ p ∈ P', p ∉ Q' → g' n p ≤ (1 + η) / (p : ℝ)) →
      AllLevelsPremise P' Q' g' ε z' := by
  obtain ⟨η, hη0, hη1, Y, hY2, hM⟩ := mertens_range_product hε K
  refine ⟨η, hη0, Y, ?_⟩
  intro P' Q' g' z' y₀ hP hg hY hK hlarge hgη n u w hu huw hwz
  have hy₀2 : (2 : ℝ) ≤ y₀ := le_trans hY2 hY
  have hlogu : 0 < log u := log_pos hu
  have hlogw : log u < log w := log_lt_log (by linarith) huw
  have hratio : 1 < log w / log u := (one_lt_div hlogu).2 hlogw
  set u₁ := max u y₀ with hu₁
  have hFsub : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w ∧ p ∈ P' ∧ p ∉ Q' := by
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨_, hpP, hpQ, hup, hpw⟩ := hp
    exact ⟨hP p hpP, max_le hup (hlarge p hpP hpQ), hpw, hpP, hpQ⟩
  -- each factor
  have hfac : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      0 ≤ (1 - g' n p)⁻¹ ∧ (1 - g' n p)⁻¹ ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
    intro p hp
    obtain ⟨_, hpu, _, hpP, hpQ⟩ := hFsub p hp
    have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hpu)
    have hlt : (1 + η) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hg1 := hg n p hpP
    have hgle := hgη n p hpP hpQ
    refine ⟨inv_nonneg.2 (by linarith [hg1.2]), ?_⟩
    exact inv_anti₀ (by linarith) (by linarith)
  by_cases hcase : w ≤ u₁
  · have hempty : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w)
        = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨_, hpu, hpw, _⟩ := hFsub p hp
      linarith
    rw [hempty, prod_empty]
    nlinarith
  · replace hcase := not_le.1 hcase
    have hYu₁ : Y ≤ u₁ := le_trans hY (le_max_right u y₀)
    have hlogy₀ : 0 < log y₀ := log_pos (by linarith)
    have hlogwz : log w ≤ log z' := log_le_log (by linarith) hwz
    have hKpos : 0 < K := by
      by_contra hn
      replace hn := not_lt.1 hn
      have : K * log y₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hlogy₀.le
      linarith
    have hlogu₁ : log y₀ ≤ log u₁ := log_le_log (by linarith) (le_max_right u y₀)
    have hrange : log w ≤ K * log u₁ := by
      have := mul_le_mul_of_nonneg_left hlogu₁ hKpos.le
      linarith
    have hMer := hM u₁ w hYu₁ hcase hrange
    have hsub : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) ⊆
        (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
      intro p hp
      have h1 := hFsub p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, h1.1, h1.2.1, h1.2.2.1⟩
    have hone : ∀ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
        1 ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
      intro p hp
      simp only [mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hp.2.2.1)
      have hpos : 0 < (1 + η) / (p : ℝ) := div_pos (by linarith) (by linarith)
      have hlt : (1 + η) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      exact one_le_inv₀ (by linarith) |>.2 (by linarith)
    calc ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - g' n p)⁻¹
        ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
      _ ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod_of_subset_of_one_le₀ hsub
            (fun p hp => le_trans zero_le_one (hone p (hsub hp)))
            (fun p hp _ => hone p hp)
      _ ≤ (1 + ε) * (log w / log u₁) := hMer
      _ ≤ (1 + ε) * (log w / log u) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_left (by linarith) hlogu
            (log_le_log (by linarith) (le_max_left u y₀))

end LeanLab.BS2022GRH.SieveAllLevels1611

#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.mertens_range_product
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.premise_of_range_split

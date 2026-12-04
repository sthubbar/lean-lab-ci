import LeanLab.ChenDoubleSieve.Decomp275b
import LeanLab.ChenDoubleSieve.Feed1122_S120_main0Pi_split
import LeanLab.ChenDoubleSieve.Section3
import LeanLab.BS2022GRH.PortedMertens

/-!
Feed split of `main0_lower` in Decomp348a, Wu 2004 page 38 before equation 10.2.
Source: https://arxiv.org/pdf/0705.1652, pages 6, 38 and 39, Lemmas 2.2 and 2.3.
The parent's main term uses N over log N. The paper applies the linear sieve,
Lemma 2.2, with the Bombieri Vinogradov input, Lemma 2.3, to the sequence of
N minus p with total size pi of N, and only then replaces pi of N.
This file splits the parent into the sieve step at size pi of N and the
prime number theorem replacement.
This file cannot import Decomp348a, so `main0`, `lowerDensity` and `lowerLevel`
are written out verbatim.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Feed1122.Decomp348a
open LeanLab.ChenDoubleSieve.Task275
open Wu04Functional (IsLinearSieve IsBuchstab)

/-- Generic assembly: a lower bound with a comparison main term and a
uniform comparison of the two main terms give the lower bound for the first. -/
theorem lower_of_compare (u : ℕ → ℝ) (main mainPi : ℝ → ℕ → ℝ)
    (hsieve : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → mainPi B N - η * Θ N ≤ u N)
    (hcmp : ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → |main B N - mainPi B N| ≤ η * Θ N) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N → main B N - η * Θ N ≤ u N := by
  intro η hη
  obtain ⟨B, hB, N0, hN0⟩ := hsieve (η / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := hcmp (η / 2) (by positivity) B hB
  refine ⟨B, hB, max N0 N1, fun N hE hN => ?_⟩
  have h1 := hN0 N hE (le_trans (le_max_left _ _) hN)
  have h2 := (abs_le.1 (hN1 N hE (le_trans (le_max_right _ _) hN))).2
  linarith

/-- LEAF: Wu 2004 page 38, application of Lemma 2.2, the linear sieve lower bound
with sifting function f at level N to the half over log N to the B, together with
Lemma 2.3, the Bombieri Vinogradov bound for the remainder sum, to the sequence of
N minus p of size pi of N. Main term written with `Nat.primeCounting N`. HARD. -/
theorem main0Pi_lower (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N ≤ sieveTerms N 0 :=
  LeanLab.ChenDoubleSieve.Feed1122.S120.main0Pi_lower_of_leaves F f h

/-! ### Private copy of the Euler product normalisation and the prime number theorem

The lemmas below restate, inside this file and as `private` definitions, the
complete private development of the Euler product normalisation in
`LeanLab.ChenDoubleSieve.Decomp348a` (its lemmas are `private` and its module
imports this file, so it cannot be imported here) together with a prime number
theorem drawn from the Bombieri Vinogradov input already imported through
`Feed1122_S120_main0Pi_split`. Since a new `def` is not allowed, the local
density, the normalised density, the filter of large even numbers and the
residual level are all written out inline. -/

/-- `N.primesLE` is the set of primes below `N + 1`. -/
private lemma primesLE_eq_filter_range (N : ℕ) :
    N.primesLE = (range (N + 1)).filter Nat.Prime := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hN, hp⟩; exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩

/-- The two-sided bound `|log (1 - t) + t| ≤ 2 t²` for `0 ≤ t ≤ 1/2`. -/
private lemma log_one_sub_add_abs_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have ht1 : 0 < 1 - t := by linarith
  have hinv : 0 < (1 - t)⁻¹ := by positivity
  have hle : Real.log (1 - t) + t ≤ 0 := by
    have h := Real.one_sub_inv_le_log_of_pos hinv
    rw [Real.log_inv] at h
    simp only [inv_inv] at h
    linarith
  have hge : -(2 * t ^ 2) ≤ Real.log (1 - t) + t := by
    have h := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h
    have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp
      try ring
    rw [h2] at h
    have h5 : t * t / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ ht1]
      nlinarith
    have h6 : t - t / (1 - t) = -(t * t / (1 - t)) := by
      field_simp [ht1.ne']
      try ring
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The summed error `log (1 - 1/p) + 1/p` is summable over the primes. -/
private lemma summable_log_one_sub_inv :
    Summable (fun n : ℕ => if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 / (n : ℝ) ^ 2) ?_ ?_
  · have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa only [mul_one_div] using h.mul_left 2
  · intro n
    by_cases hn : n.Prime
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      rw [ite_eq_left hn, Real.norm_eq_abs]
      have ht := log_one_sub_add_abs_le (1 / (n : ℝ)) (by positivity)
        (by
          have hp : (0 : ℝ) < n := by linarith
          rw [div_le_iff₀ hp]
          linarith)
      have he : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by
        rw [div_pow, one_pow]
      rw [he] at ht
      calc |Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ)| ≤ 2 * (1 / (n : ℝ) ^ 2) := ht
        _ = 2 / (n : ℝ) ^ 2 := by ring
    · rw [ite_eq_right hn, norm_zero]
      positivity

/-- The partial sums of the error over `N.primesLE` converge to the total. -/
private lemma tendsto_sum_log_one_sub_inv :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE,
        (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) atTop
      (𝓝 (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))) := by
  have hts : (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      = ∑' (b : ℕ), if b.Prime then Real.log (1 - 1 / (b : ℝ)) + 1 / (b : ℝ) else 0 :=
    LeanLab.BS2022GRH.PortedMertens.Mertens.tsum_primes_eq_tsum_ite
      (fun n : ℕ => Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ))
  rw [hts]
  have h := (summable_log_one_sub_inv.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [← Finset.sum_filter, ← primesLE_eq_filter_range]


/-- Mertens' third theorem, product form, along the naturals. -/
private lemma tendsto_prod_primesLE_mul_log :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  set T : ℝ := ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) with hT
  have hu : Tendsto (fun N : ℕ => (∑ p ∈ N.primesLE, 1 / (p : ℝ)) - Real.log (Real.log N))
      atTop (𝓝 (Real.eulerMascheroniConstant + T)) := by
    have h := LeanLab.BS2022GRH.PortedMertens.solution.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.floor_natCast, hT] using h
  have hS : Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE,
      (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) atTop (𝓝 T) := by
    simpa only [hT] using tendsto_sum_log_one_sub_inv
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ p ∈ N.primesLE, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      - ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) - Real.log (Real.log N))) atTop
      (𝓝 (T - (Real.eulerMascheroniConstant + T))) := hS.sub hu
  have hlim : Tendsto (fun N : ℕ =>
      (∑ p ∈ N.primesLE, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      - ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) - Real.log (Real.log N))) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have he : T - (Real.eulerMascheroniConstant + T) = -Real.eulerMascheroniConstant := by ring
    rwa [he] at hdiff
  have harg : Tendsto (fun N : ℕ =>
      (∑ p ∈ N.primesLE, Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log N))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    refine hlim.congr' (Filter.Eventually.of_forall fun N => ?_)
    rw [Finset.sum_add_distrib]
    ring
  have hexp : Tendsto (fun N : ℕ =>
      Real.exp ((∑ p ∈ N.primesLE, Real.log (1 - 1 / (p : ℝ))) + Real.log (Real.log N)))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    (Real.continuous_exp.tendsto _).comp harg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hprod : (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ)))
      = Real.exp (∑ p ∈ N.primesLE, Real.log (1 - 1 / (p : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp1 : 0 < 1 - 1 / (p : ℝ) := by
      have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact (Real.exp_log hp1).symm
  rw [hprod, Real.exp_add, Real.exp_log hlogpos]

/-- Splitting the prime below `N` off the primes up to `N`. -/
private lemma primesLE_split (N : ℕ) :
    N.primesLE = if N.Prime then insert N ((range N).filter Nat.Prime)
      else (range N).filter Nat.Prime := by
  by_cases hN : N.Prime
  · rw [if_pos hN]
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hp⟩
      by_cases h : p = N
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hp⟩
    · rintro (rfl | ⟨hlt, hp⟩)
      · exact ⟨le_rfl, hN⟩
      · exact ⟨by omega, hp⟩
  · rw [if_neg hN]
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hp⟩
      have hne : p ≠ N := fun h => hN (h ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨by omega, hp⟩

/-- The product over `N.primesLE` against the product over primes below `N`. -/
private lemma prod_primesLE_eq (N : ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ N.primesLE, f p)
      = (∏ p ∈ (range N).filter Nat.Prime, f p) * (if N.Prime then f N else 1) := by
  rw [primesLE_split]
  by_cases hN : N.Prime
  · rw [if_pos hN, if_pos hN, Finset.prod_insert]
    · ring
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega
  · rw [if_neg hN, if_neg hN, mul_one]

/-- The boundary factor `1 - 1/N` (or one) tends to one. -/
private lemma tendsto_boundary_factor :
    Tendsto (fun N : ℕ => if N.Prime then 1 - 1 / (N : ℝ) else 1) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle : ∀ N : ℕ, ‖(if N.Prime then 1 - 1 / (N : ℝ) else 1) - 1‖ ≤ 1 / (N : ℝ) := by
    intro N
    by_cases hN : N.Prime
    · rw [if_pos hN]
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have := hN.two_le
        exact_mod_cast (show 0 < N by omega)
      have hrew : 1 - 1 / (N : ℝ) - 1 = -(1 / (N : ℝ)) := by ring
      rw [hrew, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
    · rw [if_neg hN, sub_self, norm_zero]
      exact div_nonneg zero_le_one (Nat.cast_nonneg N)
  exact squeeze_zero (fun N => norm_nonneg _) hle hb

/-- The boundary factor is never zero. -/
private lemma boundary_factor_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    (if N.Prime then 1 - 1 / (N : ℝ) else 1) ≠ 0 := by
  by_cases h : N.Prime
  · rw [if_pos h]
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast h.two_le
    have : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    intro hc
    linarith
  · rw [if_neg h]
    norm_num

/-- Mertens' third theorem with the strict cutoff over `range N`. -/
private lemma tendsto_prod_range_mul_log :
    Tendsto (fun N : ℕ => (∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hA := tendsto_prod_primesLE_mul_log
  have hc := tendsto_boundary_factor
  have hdiv := hA.div hc (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsplit := prod_primesLE_eq N (fun p : ℕ => 1 - 1 / (p : ℝ))
  have hne := boundary_factor_ne_zero N hN
  dsimp only [Pi.div_apply]
  rw [hsplit, div_eq_iff hne]
  ring


/-- `log ⌈z⌉₊ - log z` tends to zero. -/
private lemma tendsto_log_ceil_sub_log :
    Tendsto (fun z : ℝ => Real.log ⌈z⌉₊ - Real.log z) atTop (𝓝 0) := by
  have hb : Tendsto (fun z : ℝ => 1 / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have h1 : (0 : ℝ) < z := by linarith
    have h2 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have h3 : (0 : ℝ) < (⌈z⌉₊ : ℝ) := by linarith
    linarith [Real.log_le_log h1 h2]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have h1 : (0 : ℝ) < z := by linarith
    have h2 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : (0 : ℝ) < z + 1 := by linarith
    have h2' : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have h3' : (0 : ℝ) < (⌈z⌉₊ : ℝ) := by linarith
    have h4 : Real.log (⌈z⌉₊ : ℝ) ≤ Real.log (z + 1) := Real.log_le_log h3' (le_of_lt h2)
    have h5 : Real.log (z + 1) - Real.log z = Real.log ((z + 1) / z) := by
      rw [Real.log_div (by linarith) (ne_of_gt h1)]
    have h6 : Real.log ((z + 1) / z) ≤ (z + 1) / z - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h7 : (z + 1) / z - 1 = 1 / z := by
      field_simp
      try ring
    linarith

/-- `log z / log ⌈z⌉₊` tends to one. -/
private lemma tendsto_log_div_log_ceil :
    Tendsto (fun z : ℝ => Real.log z / Real.log ⌈z⌉₊) atTop (𝓝 1) := by
  have hd := tendsto_log_ceil_sub_log
  have hceil : Tendsto (fun z : ℝ => (⌈z⌉₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_ceil_atTop
  have hinv : Tendsto (fun z : ℝ => (Real.log ⌈z⌉₊)⁻¹) atTop (𝓝 0) :=
    (tendsto_log_atTop.comp hceil).inv_tendsto_atTop
  have hprod := hd.mul hinv
  rw [zero_mul] at hprod
  have h1 : Tendsto (fun z : ℝ => 1 - (Real.log ⌈z⌉₊ - Real.log z) * (Real.log ⌈z⌉₊)⁻¹)
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hprod
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have h1 : (0 : ℝ) < z := by linarith
  have hlogz : Real.log z ≠ 0 := by
    have : 0 < Real.log z := Real.log_pos hz
    linarith
  have hlogc : Real.log (⌈z⌉₊ : ℝ) ≠ 0 := by
    have h2 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have : 0 < Real.log (⌈z⌉₊ : ℝ) := Real.log_pos (by linarith)
    linarith
  rw [div_eq_mul_inv]
  field_simp
  try ring

/-- Mertens' third theorem with the strict real cutoff `p < z`. -/
private lemma tendsto_prod_strict_mul_log :
    Tendsto (fun z : ℝ => (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hcomp : Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log ⌈z⌉₊)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    tendsto_prod_range_mul_log.comp tendsto_nat_ceil_atTop
  have hmain := hcomp.mul tendsto_log_div_log_ceil
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlogc : Real.log (⌈z⌉₊ : ℝ) ≠ 0 := by
    have h2 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have : 0 < Real.log (⌈z⌉₊ : ℝ) := Real.log_pos (by linarith)
    linarith
  field_simp


/-- The truncated twin constant product tends to `twinC`. -/
private lemma tendsto_twin_truncation :
    Tendsto (fun z : ℝ => ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 LeanLab.ChenExplicit.twinC) := by
  let s : Set ℕ := {p | p.Prime ∧ 2 < p}
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  have hh : HasProd (s.mulIndicator f) LeanLab.ChenExplicit.twinC :=
    hasProd_subtype_iff_mulIndicator.mp LeanLab.ChenExplicit.twinC_multipliable.hasProd
  have ht := hh.tendsto_prod_nat.comp (tendsto_nat_ceil_atTop (α := ℝ))
  simpa only [s, f, Set.mulIndicator, prod_filter, Function.comp_def, Set.mem_ofPred_eq] using ht

/-- The odd-prime product factors through the ordinary and the twin products. -/
private lemma odd_product_factorization (z : ℝ) (hz : 2 < z) :
    (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) =
    2 * (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  let P := (range ⌈z⌉₊).filter Nat.Prime
  let O := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have htwo : 2 ∈ P := mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hz), by decide⟩
  have herase : P.erase 2 = O := by
    ext p
    simp only [P, O, mem_erase, mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hne, hpz, hp⟩
      exact ⟨hpz, hp, by have := hp.two_le; omega⟩
    · rintro ⟨hpz, hp, hp2⟩
      exact ⟨by omega, hpz, hp⟩
  have hsplit : (∏ p ∈ O, (1 - 1 / (p : ℝ))) =
      2 * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have hh := prod_erase_mul (s := P) (f := fun p : ℕ => 1 - 1 / (p : ℝ)) htwo
    rw [herase] at hh
    norm_num at hh
    simpa only [one_div] using
      (show (∏ p ∈ O, (1 - (p : ℝ)⁻¹)) = 2 * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) by linarith)
  calc (∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1)))
      = ∏ p ∈ O, (1 - 1 / (p : ℝ)) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        refine Finset.prod_congr rfl ?_
        intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
        have h1 : (p : ℝ) ≠ 0 := by linarith
        have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h3 : ((p : ℝ) - 1) ^ 2 ≠ 0 := by positivity
        field_simp
        try ring
    _ = (∏ p ∈ O, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
        Finset.prod_mul_distrib
    _ = (2 * ∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        rw [hsplit]
    _ = 2 * (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        ring

/-- `∏_{2<p<z}(1 - 1/(p-1)) · log z` tends to `2 e^{-γ} twinC`. -/
private lemma tendsto_base_prod_mul_log :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC)) := by
  have hA := tendsto_prod_strict_mul_log
  have hT := tendsto_twin_truncation
  have h := (hA.const_mul 2).mul hT
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  rw [odd_product_factorization z hz]
  ring

/-- The normalized base product tends to one. -/
private lemma tendsto_base_prod_normalized :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log z /
        (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC)) atTop
      (𝓝 1) := by
  have hc : 2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC ≠ 0 := by
    have := LeanLab.ChenExplicit.twinC_pos
    positivity
  have h := (tendsto_base_prod_mul_log).div_const (2 * Real.exp (-Real.eulerMascheroniConstant)
    * LeanLab.ChenExplicit.twinC)
  rw [div_self hc] at h
  exact h


/-- Monotonicity of a product of naturals. -/
private lemma prod_le_prod_nat {s : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of a product of nonnegative reals. -/
private lemma prod_le_prod_real {s : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hga : 0 ≤ g a :=
        le_trans hfa (h a (Finset.mem_insert_self a s))
      exact mul_le_mul (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi))) hfs hga

/-- At most twelve prime divisors of `N` reach the lower cutoff `N ^ kappa1`. -/
private lemma tail_card_le (N : ℕ) (hN : 2 ≤ N) :
    #(N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ))) ≤ 12 := by
  classical
  set T := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)) with hT
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmem : ∀ p ∈ T, p.Prime ∧ p ∣ N ∧ (2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp1).1, (Nat.mem_primeFactors.mp hp1).2.1, hp2, hp3⟩
  have hsub : T ⊆ N.primeFactors := Finset.filter_subset _ _
  have hdvd : ∏ p ∈ T, p ∣ N :=
    (Finset.prod_dvd_prod_of_subset T N.primeFactors (fun p : ℕ => p) hsub).trans
      N.prod_primeFactors_dvd
  have hle : ∏ p ∈ T, p ≤ N := Nat.le_of_dvd (by omega) hdvd
  have h12 : ∀ p ∈ T, N ≤ p ^ 12 := by
    intro p hp
    obtain ⟨-, -, -, hpz⟩ := hmem p hp
    have h1 : ((N : ℝ) ^ kappa1) ^ 12 ≤ ((p : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by positivity) hpz 12
    have h2 : ((N : ℝ) ^ kappa1) ^ 12 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
      norm_num [kappa1]
    rw [h2] at h1
    have h3 : ((p ^ 12 : ℕ) : ℝ) = ((p : ℝ)) ^ 12 := by push_cast; ring
    rw [← h3] at h1
    exact_mod_cast h1
  have hkey : N ^ #T ≤ (∏ p ∈ T, p) ^ 12 := by
    calc N ^ #T = ∏ _p ∈ T, N := (Finset.prod_const N).symm
      _ ≤ ∏ p ∈ T, p ^ 12 := prod_le_prod_nat fun p hp => h12 p hp
      _ = (∏ p ∈ T, p) ^ 12 := Finset.prod_pow ..
  have hfin : N ^ #T ≤ N ^ 12 :=
    hkey.trans (Nat.pow_le_pow_left hle 12)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < N)).mp hfin

/-- Every value of the tail correction is at least one. -/
private lemma tailCorrection_ge_one (N : ℕ) :
    1 ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  refine Finset.one_le_prod₀ fun p hp => ?_
  have h2 : (3 : ℝ) ≤ p := by
    have := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast (show 3 ≤ p by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The tail correction tends to one. -/
private lemma tendsto_tailCorrection :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primeFactors.filter
        (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) atTop (𝓝 1) := by
  classical
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [kappa1])).comp tendsto_natCast_atTop_atTop
  have hz2 : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1 - 2) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-2) hz
    simpa only [sub_eq_add_neg] using h
  have hinv0 : Tendsto (fun N : ℕ => ((N : ℝ) ^ kappa1 - 2)⁻¹) atTop (𝓝 0) :=
    hz2.inv_tendsto_atTop
  have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℝ) ^ kappa1 - 2)) atTop (𝓝 0) := by
    simpa only [one_div] using hinv0
  have hupper : Tendsto (fun N : ℕ => (1 + 1 / ((N : ℝ) ^ kappa1 - 2)) ^ 12) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 12
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with N
    exact tailCorrection_ge_one N
  · filter_upwards [hz.eventually (eventually_ge_atTop (4 : ℝ)), eventually_ge_atTop 2] with N hz4 hN
    have hpos : (0 : ℝ) < (N : ℝ) ^ kappa1 - 2 := by linarith
    have hterm : ∀ p ∈ N.primeFactors.filter
        (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + 1 / ((N : ℝ) ^ kappa1 - 2) := by
      intro p hp
      obtain ⟨-, hp2, hpz⟩ := Finset.mem_filter.mp hp
      have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
      have hpz' : (N : ℝ) ^ kappa1 ≤ (p : ℝ) := by exact_mod_cast hpz
      have hle : 1 / ((p : ℝ) - 2) ≤ 1 / ((N : ℝ) ^ kappa1 - 2) :=
        one_div_le_one_div_of_le hpos (by linarith)
      have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        field_simp
        try ring
      rw [heq]
      linarith
    have hcard := tail_card_le N hN
    have hnonneg : ∀ p ∈ N.primeFactors.filter
        (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
        0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro p hp
      have hp2 : (2 : ℝ) < p := by
        have := (Finset.mem_filter.mp hp).2.1
        exact_mod_cast this
      have : 0 < ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        apply div_pos <;> linarith
      linarith
    calc ∏ p ∈ N.primeFactors.filter
          (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ ∏ _p ∈ N.primeFactors.filter
            (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
            (1 + 1 / ((N : ℝ) ^ kappa1 - 2)) :=
          prod_le_prod_real hnonneg hterm
      _ = (1 + 1 / ((N : ℝ) ^ kappa1 - 2)) ^ #(N.primeFactors.filter
            (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ))) := Finset.prod_const _
      _ ≤ (1 + 1 / ((N : ℝ) ^ kappa1 - 2)) ^ 12 :=
          pow_le_pow_right₀ (by
            have h : (0 : ℝ) ≤ 1 / ((N : ℝ) ^ kappa1 - 2) := by positivity
            linarith) hcard


/-- The sieve primes below the cutoff are the odd primes below it not dividing `N`. -/
private lemma PS_eq_filter (N : ℕ) (hEven : Even N) :
    Wu41.PS N 0 ((N : ℝ) ^ kappa1)
      = (range ⌈(N : ℝ) ^ kappa1⌉₊).filter
          (fun p : ℕ => p.Prime ∧ 2 < p ∧ ¬ p ∣ N) := by
  ext p
  rw [Wu41.mem_PS]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, -, hpz, hcop⟩
    refine ⟨Nat.lt_ceil.mpr hpz, hp, ?_, (hp.coprime_iff_not_dvd.mp hcop)⟩
    have hne : p ≠ 2 := by
      rintro rfl
      exact (hp.coprime_iff_not_dvd.mp hcop) hEven.two_dvd
    have := hp.two_le
    omega
  · rintro ⟨hpz, hp, hp2, hndvd⟩
    exact ⟨hp, by positivity, Nat.lt_ceil.mp hpz, hp.coprime_iff_not_dvd.mpr hndvd⟩

/-- The prime divisors inside the cutoff. -/
private lemma filter_dvd_eq_small (N : ℕ) (hN : 2 ≤ N) (hEven : Even N) :
    ((range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)).filter (fun p => p ∣ N)
      = N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpz, hp, hp2⟩, hdvd⟩
    exact ⟨⟨hp, hdvd, by omega⟩, hp2, Nat.lt_ceil.mp hpz⟩
  · rintro ⟨⟨hp, hdvd, -⟩, hp2, hpz⟩
    exact ⟨⟨Nat.lt_ceil.mpr hpz, hp, hp2⟩, hdvd⟩

/-- `(1 - 1/(p-1)) (p-1)/(p-2) = 1` for `p > 2`. -/
private lemma local_factor_mul (p : ℕ) (hp : 2 < p) :
    (1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
  have h2 : (2 : ℝ) < p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  try ring

/-- The local product over the sifting primes is the whole odd product times the small
singular correction. -/
private lemma prod_PS_eq_base_mul_small (N : ℕ) (hN : 2 ≤ N) (hEven : Even N) :
    (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)))
      = (∏ p ∈ (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
            (1 - 1 / ((p : ℝ) - 1))) *
        ∏ p ∈ N.primeFactors.filter
            (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  classical
  set S := (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p) with hS
  set Ss := N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1) with hSs
  have hV : (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)))
      = ∏ p ∈ (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => (p.Prime ∧ 2 < p) ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1)) := by
    rw [PS_eq_filter N hEven]
    refine Finset.prod_congr ?_ (fun p _ => rfl)
    exact Finset.filter_congr fun p _ => by tauto
  have hnot : S.filter (fun p => ¬ p ∣ N)
      = (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => (p.Prime ∧ 2 < p) ∧ ¬ p ∣ N) := by
    rw [hS, Finset.filter_filter]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := S) (p := fun p : ℕ => p ∣ N)
    (f := fun p : ℕ => 1 - 1 / ((p : ℝ) - 1))
  have hsmall : S.filter (fun p => p ∣ N) = Ss := filter_dvd_eq_small N hN hEven
  rw [hsmall] at hsplit
  have hgh : (∏ p ∈ Ss, (1 - 1 / ((p : ℝ) - 1))) *
      (∏ p ∈ Ss, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => local_factor_mul p (Finset.mem_filter.mp hp).2.1
  have hP1 : (∏ p ∈ Ss, (1 - 1 / ((p : ℝ) - 1)))
      = (∏ p ∈ Ss, (((p : ℝ) - 1) / ((p : ℝ) - 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hgh
  have hP1ne : (∏ p ∈ Ss, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    have hpos : ∀ p ∈ Ss, (0 : ℝ) < (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      intro p hp
      have hp2 : (2 : ℝ) < p := by
        have := (Finset.mem_filter.mp hp).2.1
        exact_mod_cast this
      apply div_pos <;> linarith
    exact ne_of_gt (Finset.prod_pos hpos)
  have hmain : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)))
      = (∏ p ∈ Ss, (((p : ℝ) - 1) / ((p : ℝ) - 2)))⁻¹ *
        (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) := by
    rw [← hsplit, hP1, hnot, ← hV]
  rw [hmain]
  field_simp


/-- The singular factor splits into the small correction and the tail. -/
private lemma oddFactor_eq_small_mul_tail (N : ℕ) :
    oddFactor N
      = (∏ p ∈ N.primeFactors.filter
            (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1),
          (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        ∏ p ∈ N.primeFactors.filter
            (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := N.primeFactors.filter (fun p : ℕ => 2 < p))
    (p := fun p : ℕ => (p : ℝ) < (N : ℝ) ^ kappa1)
    (f := fun p : ℕ => (((p : ℝ) - 1) / ((p : ℝ) - 2)))
  have e1 : (N.primeFactors.filter (fun p : ℕ => 2 < p)).filter
      (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ kappa1)
      = N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1) := by
    rw [Finset.filter_filter]
  have e2 : (N.primeFactors.filter (fun p : ℕ => 2 < p)).filter
      (fun p : ℕ => ¬ (p : ℝ) < (N : ℝ) ^ kappa1)
      = N.primeFactors.filter (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, not_lt.mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, not_lt.mpr h2⟩
  unfold oddFactor
  rw [e1, e2] at hsplit
  exact hsplit.symm

/-- The exact factorization of the normalized local density. -/
private lemma prod_PS_mul_tail (N : ℕ) (hN : 2 ≤ N) (hEven : Even N) :
    Real.log N * (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) / CN N *
        (∏ p ∈ N.primeFactors.filter
        (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)))
      = Real.log N * (∏ p ∈ (range ⌈(N : ℝ) ^ kappa1⌉₊).filter
            (fun p : ℕ => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1))) /
          LeanLab.ChenExplicit.twinC := by
  classical
  have hV := prod_PS_eq_base_mul_small N hN hEven
  have hO := oddFactor_eq_small_mul_tail N
  have hsmall_pos : ∀ p ∈ N.primeFactors.filter
      (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1),
      (0 : ℝ) < (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro p hp
    have hp2 : (2 : ℝ) < p := by
      have := (Finset.mem_filter.mp hp).2.1
      exact_mod_cast this
    apply div_pos <;> linarith
  have hP1ne : (∏ p ∈ N.primeFactors.filter
      (fun p : ℕ => 2 < p ∧ (p : ℝ) < (N : ℝ) ^ kappa1),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos hsmall_pos)
  have hP2ne : (∏ p ∈ N.primeFactors.filter
      (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    have := tailCorrection_ge_one N
    linarith
  have hTne : LeanLab.ChenExplicit.twinC ≠ 0 := LeanLab.ChenExplicit.twinC_pos.ne'
  unfold CN
  rw [hV, hO]
  field_simp

set_option maxHeartbeats 1000000 in
/-- Wu 2004 page 38, the Euler product asymptotic before equation 10.2, with the
normalised local density written out. No sieve count occurs here. -/
private lemma prod_PS_tendsto :
    Tendsto (fun N : ℕ => Real.log N *
        (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) / CN N)
      (atTop ⊓ principal {N : ℕ | Even N})
      (𝓝 (2 / (kappa1 * exp eulerMascheroniConstant))) := by
  classical
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ kappa1) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [kappa1])).comp tendsto_natCast_atTop_atTop
  have htail := tendsto_tailCorrection
  have hbase := tendsto_base_prod_mul_log.comp hz
  have hlogrpow : ∀ᶠ N : ℕ in atTop, Real.log ((N : ℝ) ^ kappa1) = kappa1 * Real.log N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Real.log_rpow hpos]
  have hA : Tendsto (fun N : ℕ =>
      (∏ p ∈ (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log N) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
        kappa1)) := by
    have h2 := hbase.div_const kappa1
    refine h2.congr' ?_
    filter_upwards [hlogrpow] with N hN
    simp only [Function.comp_apply]
    rw [hN]
    have hk : kappa1 ≠ 0 := by norm_num [kappa1]
    field_simp
  have hf : Tendsto (fun N : ℕ =>
      (∏ p ∈ (range ⌈(N : ℝ) ^ kappa1⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log N / LeanLab.ChenExplicit.twinC) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) / kappa1)) := by
    have h2 := hA.div_const LeanLab.ChenExplicit.twinC
    have hlim : 2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC /
        kappa1 / LeanLab.ChenExplicit.twinC
        = 2 * Real.exp (-Real.eulerMascheroniConstant) / kappa1 := by
      have hk : kappa1 ≠ 0 := by norm_num [kappa1]
      have hT : LeanLab.ChenExplicit.twinC ≠ 0 := LeanLab.ChenExplicit.twinC_pos.ne'
      field_simp
    rw [hlim] at h2
    exact h2
  have hquot := hf.div htail (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hquot
  have hquot' := tendsto_inf_left (x₂ := principal {N : ℕ | Even N}) hquot
  have hL : 2 * Real.exp (-Real.eulerMascheroniConstant) / kappa1
      = 2 / (kappa1 * Real.exp Real.eulerMascheroniConstant) := by
    rw [Real.exp_neg]
    field_simp
  rw [hL] at hquot'
  refine hquot'.congr' ?_
  have hevEven : ∀ᶠ N : ℕ in (atTop ⊓ principal {N : ℕ | Even N}), Even N :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hevEven, (eventually_ge_atTop 2).filter_mono inf_le_left] with N hEven hN
  have h := prod_PS_mul_tail N hN hEven
  have htailne : (∏ p ∈ N.primeFactors.filter
      (fun p : ℕ => 2 < p ∧ (N : ℝ) ^ kappa1 ≤ (p : ℝ)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    have := tailCorrection_ge_one N
    linarith
  refine (div_eq_iff htailne).mpr ?_
  beta_reduce
  rw [h]
  ring

/-- The residual level at divisor one, written out. -/
private lemma level_one (B : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
        Real.log ((N : ℝ) ^ kappa1) =
      6 - 12 * B * (Real.log (Real.log N) / Real.log N) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  simp only [Nat.cast_one, div_one]
  rw [log_div (rpow_pos_of_pos hpos _).ne' (rpow_pos_of_pos hlog _).ne',
    log_rpow hpos, log_rpow hlog, log_rpow hpos]
  norm_num [kappa1]
  field_simp
  <;> ring

/-- The residual level at divisor one tends to six for each fixed loss `B`. -/
private lemma level_one_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ => Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
      Real.log ((N : ℝ) ^ kappa1)) atTop (𝓝 6) := by
  have hsmall : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun N : ℕ => 6 - 12 * B * (log (log N) / log N))
      atTop (𝓝 6) := by
    simpa using (tendsto_const_nhds (x := (6 : ℝ))).sub
      ((hsmall.comp hlog).const_mul (12 * B))
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (level_one B hN).symm

/-- The sifting function stays bounded at the residual level of divisor one. -/
private lemma f_level_bounded (F f : ℝ → ℝ) (h : IsLinearSieve F f) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      |f (Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
        Real.log ((N : ℝ) ^ kappa1))| ≤ |f 6| + 1 := by
  have hf : ContinuousOn f (Ioi 0) := h.2.1
  have hc : ContinuousAt f 6 := hf.continuousAt (Ioi_mem_nhds (by norm_num))
  have ht := hc.tendsto.comp (level_one_tendsto B)
  have := ht (Metric.ball_mem_nhds (f 6) one_pos)
  filter_upwards [this] with N hN
  simp only [Set.mem_preimage, Function.comp_apply, Metric.mem_ball, Real.dist_eq] at hN
  have h2 := abs_sub_abs_le_abs_sub
    (f (Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
      Real.log ((N : ℝ) ^ kappa1))) (f 6)
  linarith

/-- The primes counted below `x` at modulus one, natural argument. -/
private lemma theta_finset (N : ℕ) :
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

/-- `thetaAP` at modulus one is Chebyshev's theta. -/
private lemma thetaAP_one_one (N : ℕ) :
    LeanLab.PNTPort.BVMax.thetaAP (N : ℝ) 1 1 = Chebyshev.theta (N : ℝ) := by
  unfold LeanLab.PNTPort.BVMax.thetaAP LeanLab.PNTPort.BVMax.thetaN Chebyshev.theta
  rw [Nat.floor_natCast]
  rw [theta_finset N]

/-- `piAP` at modulus one is the prime counting function. -/
private lemma piAP_one_one (N : ℕ) :
    LeanLab.PNTPort.BVMax.piAP (N : ℝ) 1 1 = (Nat.primeCounting N : ℝ) := by
  unfold LeanLab.PNTPort.BVMax.piAP LeanLab.PNTPort.BVMax.piN
  rw [Nat.floor_natCast]
  have h1 : (Finset.Icc 1 N).filter (fun n : ℕ => n % 1 = 1 % 1 ∧ n.Prime)
      = (Finset.Icc 1 N).filter Nat.Prime := by
    refine Finset.filter_congr ?_
    intro n _
    simp [Nat.mod_one]
  rw [h1, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- The level of distribution of the imported Bombieri Vinogradov bound is reached. -/
private lemma eventually_sqrt_div_log_rpow_ge_one (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.sqrt x / Real.log x ^ B := by
  have hlit : (fun x : ℝ => Real.log x ^ B) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop B (by norm_num)
  have hdiv : Tendsto (fun x : ℝ => Real.log x ^ B / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hlit.tendsto_div_nhds_zero
  have hlt : ∀ᶠ x : ℝ in atTop, Real.log x ^ B / x ^ (1 / 2 : ℝ) < 1 / 2 :=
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

/-- The prime number theorem with a `theta` error, from the imported Bombieri
Vinogradov bound at modulus one. -/
private lemma theta_sub_x (A : ℝ) (hA : 0 < A) : ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ,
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

/-- The prime number theorem error for `Nat.primeCounting` at scale `log N`. -/
private lemma pi_error_bound :
    ∃ M : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| ≤ M / Real.log N := by
  obtain ⟨B, hB, K, hK⟩ := theta_sub_x 2 (by norm_num)
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hall : ∀ᶠ x : ℝ in atTop,
      ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ ≤
          c * ‖x / Real.log x ^ 2‖ ∧
        1 ≤ Real.sqrt x / Real.log x ^ B ∧ 2 ≤ x :=
    hc.and ((eventually_sqrt_div_log_rpow_ge_one B).and (eventually_ge_atTop 2))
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
    rw [thetaAP_one_one N] at h
    have h2 : K * (N : ℝ) / Real.log (N : ℝ) ^ (2 : ℝ) = K * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2] at h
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

/-- The prime number theorem, `Nat.primeCounting N` times `log N` over `N`. -/
private lemma primeCounting_log_div_tendsto :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  obtain ⟨M, N0, hM⟩ := pi_error_bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun N : ℕ => M / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop N0] with N hN
  simpa only [Real.norm_eq_abs, abs_abs, abs_sub_comm] using hM N hN

/-- LEAF: Wu 2004 page 38, the replacement of pi of N by N over log N in the main
term, by the prime number theorem together with the Mertens bound on the Euler
product of order one over log N, so the difference is little o of Theta N. MEDIUM. -/
theorem main0_compare (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        |(N : ℝ) / log N *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - (Nat.primeCounting N : ℝ) *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))| ≤ η * Θ N := by
  intro η hη B hB
  set Cf : ℝ := |f 6| + 1 with hCfdef
  have hCf : 0 < Cf := by
    have := abs_nonneg (f 6)
    rw [hCfdef]
    linarith
  have hε : 0 < η / (24 * Cf) := by positivity
  have hk0 : kappa1 = 1 / 12 := rfl
  have hlim0 : 0 < 2 / (kappa1 * Real.exp Real.eulerMascheroniConstant) := by
    rw [hk0]
    positivity
  have hlim24 : 2 / (kappa1 * Real.exp Real.eulerMascheroniConstant) < 24 := by
    have hk : kappa1 = 1 / 12 := rfl
    have he : (1 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
      Real.one_lt_exp_iff.mpr
        (lt_trans (by norm_num : (0:ℝ) < 1 / 2) Real.one_half_lt_eulerMascheroniConstant)
    rw [hk]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos Real.eulerMascheroniConstant]
  have hdens : ∀ᶠ N : ℕ in (atTop ⊓ principal {N : ℕ | Even N}),
      0 < Real.log N * (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1),
        (1 - 1 / ((p : ℝ) - 1))) / CN N ∧
      Real.log N * (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1),
        (1 - 1 / ((p : ℝ) - 1))) / CN N < 24 :=
    (prod_PS_tendsto.eventually (eventually_gt_nhds hlim0)).and
      (prod_PS_tendsto.eventually (eventually_lt_nhds hlim24))
  have hpi : ∀ᶠ N : ℕ in atTop,
      |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| ≤ η / (24 * Cf) := by
    have h := primeCounting_log_div_tendsto.eventually (Metric.ball_mem_nhds (1 : ℝ) hε)
    filter_upwards [h] with N hN
    simp only [Metric.mem_ball, Real.dist_eq] at hN
    rw [abs_sub_comm]
    exact le_of_lt hN
  have hfb := f_level_bounded F f h B
  have hall : ∀ᶠ N : ℕ in (atTop ⊓ principal {N : ℕ | Even N}),
      2 ≤ N ∧
      (0 < Real.log N * (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1),
          (1 - 1 / ((p : ℝ) - 1))) / CN N ∧
        Real.log N * (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1),
          (1 - 1 / ((p : ℝ) - 1))) / CN N < 24) ∧
      |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| ≤ η / (24 * Cf) ∧
      |f (Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
        Real.log ((N : ℝ) ^ kappa1))| ≤ |f 6| + 1 :=
    ((eventually_ge_atTop 2).filter_mono inf_le_left).and
      (hdens.and ((hpi.filter_mono inf_le_left).and (hfb.filter_mono inf_le_left)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_inf_principal.1 hall)
  refine ⟨N0, fun N hE hN => ?_⟩
  obtain ⟨h2, hdensN, hpiN, hfN⟩ := hN0 N hN hE
  have hlogpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hCNpos : 0 < CN N := CN_pos N
  set P : ℝ := ∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1)) with hP
  set L : ℝ := Real.log (((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B) / (1 : ℕ)) /
    Real.log ((N : ℝ) ^ kappa1) with hL
  obtain ⟨hval0, hval24⟩ := hdensN
  have hval0' : 0 < Real.log (N : ℝ) * P / CN N := by
    rw [hP]
    exact hval0
  have hval24' : Real.log (N : ℝ) * P / CN N < 24 := by
    rw [hP]
    exact hval24
  have hfN' : |f L| ≤ Cf := by
    rw [hCfdef, hL]
    exact hfN
  have hPpos : 0 < P := by
    have h : 0 < Real.log (N : ℝ) * P := by
      have h1 : 0 < Real.log (N : ℝ) * P / CN N * CN N := mul_pos hval0' hCNpos
      have e : Real.log (N : ℝ) * P / CN N * CN N = Real.log (N : ℝ) * P := by
        field_simp
      rwa [e] at h1
    rcases lt_trichotomy P 0 with hneg | hzero | hpos
    · exact absurd h (not_lt.mpr (mul_neg_of_pos_of_neg hlogpos hneg).le)
    · rw [hzero, mul_zero] at h
      exact absurd h (lt_irrefl 0)
    · exact hpos
  have hPle : |P| ≤ 24 * CN N / Real.log (N : ℝ) := by
    rw [abs_of_pos hPpos, le_div_iff₀ hlogpos]
    rw [div_lt_iff₀ hCNpos] at hval24'
    linarith
  have hkey : (N : ℝ) / Real.log (N : ℝ) * |P| ≤ 24 * Θ N := by
    have h1 : (N : ℝ) / Real.log (N : ℝ) * |P| ≤
        (N : ℝ) / Real.log (N : ℝ) * (24 * CN N / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hPle (by positivity)
    have e : (N : ℝ) / Real.log (N : ℝ) * (24 * CN N / Real.log (N : ℝ)) = 24 * Θ N := by
      unfold Θ
      field_simp
      try ring
    rw [e] at h1
    exact h1
  have hΘnn : 0 ≤ Θ N := Θ_nonneg N
  have habs : |(N : ℝ) / Real.log N * P| ≤ 24 * Θ N := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / Real.log (N : ℝ))]
    exact hkey
  have hdiff : (N : ℝ) / Real.log N * P * f L - (Nat.primeCounting N : ℝ) * P * f L =
      (1 - (Nat.primeCounting N : ℝ) * Real.log N / N) *
        ((N : ℝ) / Real.log N * P) * f L := by
    field_simp
    try ring
  have hstep1 : |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| *
      |(N : ℝ) / Real.log N * P| ≤ (η / (24 * Cf)) * (24 * Θ N) :=
    mul_le_mul hpiN habs (abs_nonneg _) hε.le
  have hstep2 : |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| *
      |(N : ℝ) / Real.log N * P| * |f L| ≤ (η / (24 * Cf)) * (24 * Θ N) * Cf :=
    mul_le_mul hstep1 hfN' (abs_nonneg _)
      (mul_nonneg hε.le (mul_nonneg (by norm_num) hΘnn))
  have hstep3 : (η / (24 * Cf)) * (24 * Θ N) * Cf = η * Θ N := by
    have h24 : (24 : ℝ) * Cf ≠ 0 := by positivity
    have hCne : Cf ≠ 0 := hCf.ne'
    field_simp
    try ring
  calc |(N : ℝ) / Real.log N * P * f L - (Nat.primeCounting N : ℝ) * P * f L|
      = |1 - (Nat.primeCounting N : ℝ) * Real.log N / N| *
          |(N : ℝ) / Real.log N * P| * |f L| := by
        rw [hdiff, abs_mul, abs_mul]
    _ ≤ (η / (24 * Cf)) * (24 * Θ N) * Cf := hstep2
    _ = η * Θ N := hstep3

/-- The parent statement of `main0_lower`, with `main0` unfolded, from the leaves. -/
theorem main0_lower_of_leaves (F f : ℝ → ℝ) (h : IsLinearSieve F f) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        (N : ℝ) / log N *
            (∏ p ∈ Wu41.PS N 0 ((N : ℝ) ^ kappa1), (1 - 1 / ((p : ℝ) - 1))) *
            f (log (((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ B) / (1 : ℕ)) /
              log ((N : ℝ) ^ kappa1))
          - η * Θ N ≤ sieveTerms N 0 :=
  lower_of_compare (fun N => sieveTerms N 0) _ _ (main0Pi_lower F f h) (main0_compare F f h)

end LeanLab.ChenDoubleSieve.Feed1122.Decomp348a

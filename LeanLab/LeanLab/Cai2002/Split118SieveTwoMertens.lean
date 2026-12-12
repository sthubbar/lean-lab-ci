/-
P0044, Cai 2002, page 598, Lemma 1, the formula for V(z), and page 597, C(ω) = 2 C(N): the proof of
leaf118TwoL_mertens in Split118SieveTwoLinear.lean. Mertens' third theorem with the strict cutoff
p < z and the limit of the product over 2 < p < z of 1 - 1/(p - 1), times log z, equal to
2 e^{-γ} twinC, are ported from the private chain of ChenDoubleSieve/Decomp348a.lean, which rests on
the fully proved BS2022GRH/PortedMertens.lean. Dropping the primes p ∣ N, p > 2, multiplies that
product by the product of (p - 1)/(p - 2) over those p below z, at most the odd factor of C(N).
The level z = D^{1/2} tends to infinity with N and stays below N + 1.
AI wrote the Lean code, Claude, burst-20261210, session S5. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.BS2022GRH.PortedMertens
import LeanLab.ChenExplicit.Reductions

open Finset Real Filter
open scoped Topology

noncomputable section
namespace LeanLab.Cai2002

theorem primesLE_eq_filter_range_split118TwoM (N : ℕ) :
    N.primesLE = (range (N + 1)).filter Nat.Prime := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hN, hp⟩; exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩

/-- The two-sided bound `|log (1 - t) + t| ≤ 2 t²` for `0 ≤ t ≤ 1/2`. -/
theorem log_one_sub_add_abs_le_split118TwoM (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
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
      ring
    rw [h2] at h
    have h5 : t * t / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ ht1]
      nlinarith
    have h6 : t - t / (1 - t) = -(t * t / (1 - t)) := by
      field_simp [ht1.ne']
      ring
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The summed error `log (1 - 1/p) + 1/p` is summable over the primes. -/
theorem summable_log_one_sub_inv_split118TwoM :
    Summable (fun n : ℕ => if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 / (n : ℝ) ^ 2) ?_ ?_
  · have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa only [mul_one_div] using h.mul_left 2
  · intro n
    by_cases hn : n.Prime
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      rw [ite_eq_left hn, Real.norm_eq_abs]
      have ht := log_one_sub_add_abs_le_split118TwoM (1 / (n : ℝ)) (by positivity)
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
theorem tendsto_sum_log_one_sub_inv_split118TwoM :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE,
        (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) atTop
      (𝓝 (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))) := by
  have hts : (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
      = ∑' (b : ℕ), if b.Prime then Real.log (1 - 1 / (b : ℝ)) + 1 / (b : ℝ) else 0 :=
    LeanLab.BS2022GRH.PortedMertens.Mertens.tsum_primes_eq_tsum_ite
      (fun n : ℕ => Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ))
  rw [hts]
  have h := (summable_log_one_sub_inv_split118TwoM.hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [← Finset.sum_filter, ← primesLE_eq_filter_range_split118TwoM]


/-- Mertens' third theorem, product form, along the naturals. -/
theorem tendsto_prod_primesLE_mul_log_split118TwoM :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  set T : ℝ := ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) with hT
  have hu : Tendsto (fun N : ℕ => (∑ p ∈ N.primesLE, 1 / (p : ℝ)) - Real.log (Real.log N))
      atTop (𝓝 (Real.eulerMascheroniConstant + T)) := by
    have h := LeanLab.BS2022GRH.PortedMertens.solution.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.floor_natCast, hT] using h
  have hS : Tendsto (fun N : ℕ => ∑ p ∈ N.primesLE,
      (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) atTop (𝓝 T) := by
    simpa only [hT] using tendsto_sum_log_one_sub_inv_split118TwoM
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
theorem primesLE_split_split118TwoM (N : ℕ) :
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
theorem prod_primesLE_eq_split118TwoM (N : ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ N.primesLE, f p)
      = (∏ p ∈ (range N).filter Nat.Prime, f p) * (if N.Prime then f N else 1) := by
  rw [primesLE_split_split118TwoM]
  by_cases hN : N.Prime
  · rw [if_pos hN, if_pos hN, Finset.prod_insert]
    · ring
    · simp only [Finset.mem_filter, Finset.mem_range]
      omega
  · rw [if_neg hN, if_neg hN, mul_one]

/-- The boundary factor `1 - 1/N` (or one) tends to one. -/
theorem tendsto_boundary_factor_split118TwoM :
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
theorem boundary_factor_ne_zero_split118TwoM (N : ℕ) (hN : 2 ≤ N) :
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
theorem tendsto_prod_range_mul_log_split118TwoM :
    Tendsto (fun N : ℕ => (∏ p ∈ (range N).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hA := tendsto_prod_primesLE_mul_log_split118TwoM
  have hc := tendsto_boundary_factor_split118TwoM
  have hdiv := hA.div hc (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsplit := prod_primesLE_eq_split118TwoM N (fun p : ℕ => 1 - 1 / (p : ℝ))
  have hne := boundary_factor_ne_zero_split118TwoM N hN
  dsimp only [Pi.div_apply]
  rw [hsplit, div_eq_iff hne]
  ring


/-- `log ⌈z⌉₊ - log z` tends to zero. -/
theorem tendsto_log_ceil_sub_log_split118TwoM :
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
      ring
    linarith

/-- `log z / log ⌈z⌉₊` tends to one. -/
theorem tendsto_log_div_log_ceil_split118TwoM :
    Tendsto (fun z : ℝ => Real.log z / Real.log ⌈z⌉₊) atTop (𝓝 1) := by
  have hd := tendsto_log_ceil_sub_log_split118TwoM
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
  ring

/-- Mertens' third theorem with the strict real cutoff `p < z`. -/
theorem tendsto_prod_strict_mul_log_split118TwoM :
    Tendsto (fun z : ℝ => (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log z)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hcomp : Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log ⌈z⌉₊)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    tendsto_prod_range_mul_log_split118TwoM.comp tendsto_nat_ceil_atTop
  have hmain := hcomp.mul tendsto_log_div_log_ceil_split118TwoM
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlogc : Real.log (⌈z⌉₊ : ℝ) ≠ 0 := by
    have h2 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
    have : 0 < Real.log (⌈z⌉₊ : ℝ) := Real.log_pos (by linarith)
    linarith
  field_simp


/-- The truncated twin constant product tends to `twinC`. -/
theorem tendsto_twin_truncation_split118TwoM :
    Tendsto (fun z : ℝ => ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) atTop (𝓝 LeanLab.ChenExplicit.twinC) := by
  let s : Set ℕ := {p | p.Prime ∧ 2 < p}
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2
  have hh : HasProd (s.mulIndicator f) LeanLab.ChenExplicit.twinC :=
    hasProd_subtype_iff_mulIndicator.mp LeanLab.ChenExplicit.twinC_multipliable.hasProd
  have ht := hh.tendsto_prod_nat.comp (tendsto_nat_ceil_atTop (α := ℝ))
  simpa only [s, f, Set.mulIndicator, prod_filter, Function.comp_def, Set.mem_ofPred_eq] using ht

/-- The odd-prime product factors through the ordinary and the twin products. -/
theorem odd_product_factorization_split118TwoM (z : ℝ) (hz : 2 < z) :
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
        ring
    _ = (∏ p ∈ O, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
        Finset.prod_mul_distrib
    _ = (2 * ∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        rw [hsplit]
    _ = 2 * (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
        ring

/-- `∏_{2<p<z}(1 - 1/(p-1)) · log z` tends to `2 e^{-γ} twinC`. -/
theorem tendsto_base_prod_mul_log_split118TwoM :
    Tendsto (fun z : ℝ =>
      (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1))) * Real.log z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC)) := by
  have hA := tendsto_prod_strict_mul_log_split118TwoM
  have hT := tendsto_twin_truncation_split118TwoM
  have h := (hA.const_mul 2).mul hT
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  rw [odd_product_factorization_split118TwoM z hz]
  ring

/-- Page 603: the product V over primes p < z, p ∤ N, below N + 1, as a product over the odd primes
below z with the factor 1 at the primes dividing N. -/
theorem V_eq_odd_prod_split118TwoM (z : ℝ) (N : ℕ) (hN : Even N) (hzN : z ≤ (N : ℝ) + 1) :
    (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ Nat.Coprime p N),
        (1 - 1 / ((p : ℝ) - 1))) =
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (if ¬ p ∣ N then (1 - 1 / ((p : ℝ) - 1)) else 1) := by
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hpz, hcop⟩
    have hnd : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop
    have h2 : p ≠ 2 := by
      rintro rfl
      exact hnd (even_iff_two_dvd.mp hN)
    exact ⟨⟨Nat.lt_ceil.mpr hpz, hp, by have := hp.two_le; omega⟩, hnd⟩
  · rintro ⟨⟨hpz, hp, _⟩, hnd⟩
    have hpz' : (p : ℝ) < z := Nat.lt_ceil.mp hpz
    have hpN : (p : ℝ) < (N : ℝ) + 1 := lt_of_lt_of_le hpz' hzN
    refine ⟨by exact_mod_cast hpN, hp, hpz', (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd⟩

/-- Page 597: the factor at an odd prime p ∣ N, 1 = (1 - 1/(p - 1)) (p - 1)/(p - 2). -/
theorem local_factor_split118TwoM (p : ℕ) (hp : 2 < p) (N : ℕ) :
    (if ¬ p ∣ N then (1 - 1 / ((p : ℝ) - 1)) else 1) =
      (1 - 1 / ((p : ℝ) - 1)) * (if p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  by_cases h : p ∣ N
  · simp only [h, not_true_eq_false, if_false, if_true]
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  · simp [h]

/-- Page 597: the product of (p - 1)/(p - 2) over the odd primes p < z dividing N is at most the odd
factor of C(N), the same product over all odd p ∣ N, since each factor is at least 1. -/
theorem odd_part_le_split118TwoM (z : ℝ) (N : ℕ) (hN0 : N ≠ 0) :
    (∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p),
        (if p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) ≤
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  rw [← Finset.prod_filter]
  set s := ((range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)).filter (fun p => p ∣ N)
  set t := N.primeFactors.filter (2 < ·)
  have hst : s ⊆ t := by
    intro p hp
    simp only [s, t, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.2, hN0⟩, hp.1.2.2⟩
  have hge : ∀ p ∈ t, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    simp only [t, Finset.mem_filter] at hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    apply Finset.prod_nonneg
    intro p hp
    exact le_trans zero_le_one (hge p (hst hp))
  have hd : (1 : ℝ) ≤ ∏ p ∈ t \ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.one_le_prod₀ (fun p hp => hge p (Finset.mem_sdiff.mp hp).1)
  nlinarith

/-- Page 598, Lemma 1, the V(z) formula as an upper bound, uniform in the even N with z ≤ N + 1:
V(z) ≤ (2 e^{-γ} + δ) C(N)/log z for all z large in terms of δ only. -/
theorem mertens_uniform_split118TwoM (δ : ℝ) (hδ : 0 < δ) :
    ∃ Z : ℝ, 2 < Z ∧ ∀ z : ℝ, Z ≤ z → ∀ N : ℕ, Even N → z ≤ (N : ℝ) + 1 →
      (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ Nat.Coprime p N),
        (1 - 1 / ((p : ℝ) - 1))) ≤
        (2 * Real.exp (-Real.eulerMascheroniConstant) + δ) * C N / Real.log z := by
  have htw := LeanLab.ChenExplicit.twinC_pos
  set c : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC
  have hlt : c < c + δ * LeanLab.ChenExplicit.twinC := lt_add_of_pos_right _ (mul_pos hδ htw)
  have hev := (tendsto_order.1 tendsto_base_prod_mul_log_split118TwoM).2 _ hlt
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max a 3, by have := le_max_right a 3; linarith, fun z hz N hN hzN => ?_⟩
  have hza : a ≤ z := le_trans (le_max_left _ _) hz
  have hz3 : (3 : ℝ) ≤ z := le_trans (le_max_right _ _) hz
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hN0 : N ≠ 0 := by
    rintro rfl
    push_cast at hzN
    linarith
  set O := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  set A := ∏ p ∈ O, (1 - 1 / ((p : ℝ) - 1))
  set H := ∏ p ∈ O, (if p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  set F := ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hV : (∏ p ∈ (range (N + 1)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ Nat.Coprime p N), (1 - 1 / ((p : ℝ) - 1))) = A * H := by
    rw [V_eq_odd_prod_split118TwoM z N hN hzN, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    exact local_factor_split118TwoM p (Finset.mem_filter.mp hp).2.2 N
  have hA0 : 0 ≤ A := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
    have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hHF : H ≤ F := odd_part_le_split118TwoM z N hN0
  have hF1 : 1 ≤ F := by
    apply Finset.one_le_prod₀
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hAz : A * Real.log z < c + δ * LeanLab.ChenExplicit.twinC := ha z hza
  have hA : A ≤ (c + δ * LeanLab.ChenExplicit.twinC) / Real.log z := by
    rw [le_div_iff₀ hlogz]
    exact hAz.le
  have hC : C N = LeanLab.ChenExplicit.twinC * F := rfl
  rw [hV, hC]
  have hrhs : (2 * Real.exp (-Real.eulerMascheroniConstant) + δ) *
      (LeanLab.ChenExplicit.twinC * F) / Real.log z =
      (c + δ * LeanLab.ChenExplicit.twinC) / Real.log z * F := by
    simp only [c]
    ring
  rw [hrhs]
  calc A * H ≤ A * F := mul_le_mul_of_nonneg_left hHF hA0
    _ ≤ (c + δ * LeanLab.ChenExplicit.twinC) / Real.log z * F :=
        mul_le_mul_of_nonneg_right hA (by linarith)

/-- Page 603: z = D^{1/2} with D = N^{θ - 1/2}/log^B N and θ = 0.95 stays below N + 1 for N ≥ 3. -/
theorem sqrt_level_le_split118TwoM (B : ℝ) (hB : 0 < B) (N : ℕ) (hN : 3 ≤ N) :
    Real.sqrt (caiD118Two N 0.95 B) ≤ (N : ℝ) + 1 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_d9]
  have hLB : 1 ≤ Real.log N ^ B := Real.one_le_rpow hL1 hB.le
  have hpow : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ N := by
    calc (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hD : caiD118Two N 0.95 B ≤ N := by
    have hD' : caiD118Two N 0.95 B = (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) / Real.log N ^ B := rfl
    rw [hD', div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) := Real.rpow_nonneg hNpos.le _
    nlinarith
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- Page 603: z = D^{1/2} tends to infinity with N, since log z ≥ (2θ - 1)/8 · log N eventually;
the bound on log z is the argument of log_sqrt_level_ge_split118TwoL with η = 1/2. -/
theorem sqrt_level_ge_split118TwoM (B : ℝ) (hB : 0 < B) (Z : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Z ≤ Real.sqrt (caiD118Two N 0.95 B) := by
  set η : ℝ := 1 / 2
  have hη : 0 < η := by norm_num
  set c : ℝ := η * 0.45 / B with hc
  have hcpos : 0 < c := by positivity
  set K : ℝ := max (max 1 (4 / c ^ 2)) (Real.log (max Z 1) / ((1 - η) * ((2 * 0.95 - 1) / 4)))
    with hK
  refine ⟨⌈Real.exp K⌉₊ + 1, fun N hN => ?_⟩
  have hNr : Real.exp K < (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp K)
    have h2 : ((⌈Real.exp K⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hNpos : (0 : ℝ) < N := lt_trans (Real.exp_pos K) hNr
  set L := Real.log N with hLdef
  have hLK : K < L := by
    rw [hLdef, ← Real.log_exp K]
    exact Real.log_lt_log (Real.exp_pos K) hNr
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : 4 / c ^ 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : Real.log (max Z 1) / ((1 - η) * ((2 * 0.95 - 1) / 4)) ≤ K := le_max_right _ _
  have hLpos : 0 < L := by linarith
  have hD : caiD118Two N 0.95 B = (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) / L ^ B := rfl
  have hpow1 : 0 < (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hNpos _
  have hpow2 : 0 < L ^ B := Real.rpow_pos_of_pos hLpos _
  have hDpos : 0 < caiD118Two N 0.95 B := by rw [hD]; positivity
  have hlogD : Real.log (caiD118Two N 0.95 B) = ((0.95 : ℝ) - 1 / 2) * L - B * Real.log L := by
    rw [hD, Real.log_div hpow1.ne' hpow2.ne', Real.log_rpow hNpos, Real.log_rpow hLpos]
  have hlogL : Real.log L ≤ L ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hLpos.le (by norm_num)
  have hsq : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
  rw [hsq] at hlogL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hs2 : 2 / c ≤ Real.sqrt L := by
    rw [show 2 / c = Real.sqrt ((2 / c) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : (2 / c) ^ 2 = 4 / c ^ 2 := by ring
    linarith
  have hcL : Real.log L ≤ c * L := by
    have h1 : 2 * Real.sqrt L ≤ c * L := by
      have := mul_le_mul_of_nonneg_right hs2 hsL.le
      rw [hss] at this
      have h3 : 2 / c * Real.sqrt L * c = 2 * Real.sqrt L := by field_simp
      nlinarith
    linarith
  have hBl : B * Real.log L ≤ B * (c * L) := mul_le_mul_of_nonneg_left hcL hB.le
  have hBc : B * c = η * 0.45 := by rw [hc]; field_simp
  have hBcL : B * (c * L) = η * 0.45 * L := by rw [← hBc]; ring
  rw [hBcL] at hBl
  have hlz : (1 - η) * ((2 * 0.95 - 1) / 4 * L) ≤ Real.log (Real.sqrt (caiD118Two N 0.95 B)) := by
    rw [Real.log_sqrt hDpos.le, hlogD]
    nlinarith
  have hm : 0 < (1 - η) * ((2 * 0.95 - 1) / 4) := by norm_num [η]
  have hZ1 : Real.log (max Z 1) ≤ (1 - η) * ((2 * 0.95 - 1) / 4 * L) := by
    have := (div_le_iff₀ hm).mp (le_trans hK3 hLK.le)
    linarith
  have hsD : 0 < Real.sqrt (caiD118Two N 0.95 B) := Real.sqrt_pos.mpr hDpos
  have hmax : max Z 1 ≤ Real.sqrt (caiD118Two N 0.95 B) :=
    (Real.log_le_log_iff (by positivity) hsD).mp (le_trans hZ1 hlz)
  exact le_trans (le_max_left _ _) hmax

/-- Page 598, Lemma 1, the V(z) formula, with C(ω) = 2 C(N), page 597, at z = D^{1/2}, page 603:
the exact statement of leaf118TwoL_mertens in Split118SieveTwoLinear.lean. -/
theorem leaf118TwoL_mertens_split118TwoM (B : ℝ) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∏ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧
          (p : ℝ) < Real.sqrt (caiD118Two N 0.95 B) ∧ Nat.Coprime p N),
        (1 - 1 / ((p : ℝ) - 1))) ≤
        (2 * Real.exp (-Real.eulerMascheroniConstant) + δ) * C N /
          Real.log (Real.sqrt (caiD118Two N 0.95 B)) := by
  obtain ⟨Z, _, hZ⟩ := mertens_uniform_split118TwoM δ hδ
  obtain ⟨N1, hN1⟩ := sqrt_level_ge_split118TwoM B hB Z
  refine ⟨max N1 3, fun N hev hN => ?_⟩
  exact hZ _ (hN1 N (le_trans (le_max_left _ _) hN)) N hev
    (sqrt_level_le_split118TwoM B hB N (le_trans (le_max_right _ _) hN))

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf118TwoL_mertens_split118TwoM

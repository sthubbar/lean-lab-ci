/-
Teräväinen, arXiv:1611.08585v2, Theorem 6.5, pages 22 to 29.
Split leaves and proved elementary helpers for the lower and upper sieve bounds in P06Theorem65.lean.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.DecompF10414
import LeanLab.Teravainen2016.SieveSupportIdentity
import LeanLab.Teravainen2016.SieveIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- Indices of the sifted sum in displays 6.2 and 6.3, matching `sieve65Sifted`. -/
noncomputable def sieve65Sifted_t358 (K b : ℤ) (X : ℕ) (z : ℝ) : Finset ℕ :=
  (win X).filter (fun n : ℕ =>
    0 < K * n + b ∧ (K * n + b).toNat.Prime ∧
      ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (p : ℝ) < z → ¬ (p : ℤ) ∣ K * n + b - 1)

/-- The Landau-Ramanujan style constant `A` on page 25. -/
noncomputable def sieve65A_t358 : ℝ :=
  Real.sqrt (∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / (p : ℝ) ^ 2 else 1) /
    (2 * Real.sqrt 2)

/-- The twin-prime style constant `C_{4,-1}` on page 25. -/
noncomputable def sieve65C4m1_t358 : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin-prime style constant `C_{4,1}` on page 25. -/
noncomputable def sieve65C41_t358 : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ p % 4 = 1 then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The common local factor on the left of display 6.12, matching `sieve65Local`. -/
noncomputable def sieve65Local_t358 (K : ℤ) : ℝ :=
  (K : ℝ) / (K.natAbs.totient : ℝ) *
    ∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3),
      (1 - 1 / ((p : ℝ) - 1))⁻¹

/-- The semilinear sieve Euler product `V_K^{SEM}(z)` in display 6.4 on page 24. -/
noncomputable def sieve65VSem_t358 (K : ℤ) (z : ℝ) : ℝ :=
  ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K),
    (1 - 1 / ((p : ℝ) - 1))

/-- The full `p ≡ 3 (mod 4)` sieve Euler product below `z` on page 25. -/
noncomputable def sieve65VSemFull_t358 (z : ℝ) : ℝ :=
  ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
    (1 - 1 / ((p : ℝ) - 1))

/-- The multiplicative factor `f(d) = ∏_{p ∣ d, p > 2} (1 - 1 / (p - 1))⁻¹` in display 6.7. -/
noncomputable def sieve65F_t358 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p : ℕ => 2 < p), (1 - 1 / ((p : ℝ) - 1))⁻¹

/-- The set `ℒ` of factored moduli `ℓ = δ p₂ m` in the switching upper bound on page 24. -/
noncomputable def sieve65UpperL_t358 (K b : ℤ) (X : ℕ) (σ : ℝ) : Finset ℕ :=
  let δ := Int.gcd (b - 1) K
  (Icc 1 (3 * K.natAbs ^ 2 * X)).filter (fun ℓ : ℕ =>
    ∃ p₂ m : ℕ, ℓ = δ * p₂ * m ∧
      p₂.Prime ∧ p₂ % 4 = 3 ∧
      (X : ℝ) ^ (1 / σ) ≤ (p₂ : ℝ) ∧
      (p₂ : ℝ) ≤ Real.sqrt (3 * (K : ℝ) * X / (m : ℝ)) ∧
      0 < m ∧ (∀ q ∈ m.primeFactors, q % 4 = 1) ∧
      Nat.Coprime m (K.natAbs / δ))

/-- The sifted sum `S(ℳ(ℓ), 𝒫(ℓ), z)` on page 24, weighted by `ω`. -/
noncomputable def sieve65UpperSifted_t358 (K b : ℤ) (X ℓ : ℕ) (z : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (win X).filter (fun n : ℕ =>
    (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
    (∀ q : ℕ, q.Prime → Nat.Coprime q (2 * ℓ) → (q : ℝ) < z →
      ¬ (q : ℤ) ∣ K * (n : ℤ) + b)), ω n

/-- The local factor in display 6.11 on page 28 before applying display 6.12. -/
noncomputable def sieve65UpperLocal_t358 (K b : ℤ) : ℝ :=
  let δ := Int.gcd (b - 1) K
  ((K : ℝ) / ((δ : ℝ) * ((K.natAbs / δ).totient : ℝ))) *
    sieve65F_t358 K.natAbs *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p : ℕ => p % 4 = 1),
      (1 + 1 / ((p : ℝ) - 2))⁻¹) *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p : ℕ => ¬ p ∣ (K.natAbs / δ) ∧ p % 4 = 1),
      (1 - 1 / (p : ℝ))⁻¹)

/-! ### Proved elementary helpers for the glue in `P06Theorem65.lean` -/

private theorem sieve65_tprod_pos_t358 (m : ℕ) (hm : m = 1 ∨ m = 3) (r : ℝ) (hr : r ≤ 1) :
    0 < ∏' p : ℕ, if p.Prime ∧ p % 4 = m then 1 - 1 / ((p : ℝ) - r) ^ 2 else 1 := by
  let u (p : ℕ) : ℝ := if p.Prime ∧ p % 4 = m then 1 / ((p : ℝ) - r) ^ 2 else 0
  have hPrimeLower {p : ℕ} (hp : p.Prime ∧ p % 4 = m) : (3 : ℝ) ≤ p := by
    have hp2 := hp.1.two_le
    have hp4 := hp.2
    exact_mod_cast (show 3 ≤ p by omega)
  have hDenom {p : ℕ} (hp : p.Prime ∧ p % 4 = m) : 1 < (p : ℝ) - r := by
    linarith [hPrimeLower hp]
  have hu0 (p : ℕ) : 0 ≤ u p := by
    dsimp only [u]; split_ifs <;> positivity
  have hu1 (p : ℕ) : u p < 1 := by
    dsimp only [u]
    split_ifs with hp
    · rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans (hDenom hp)) _), one_mul]
      nlinarith only [hDenom hp, sq_nonneg ((p : ℝ) - r - 1)]
    · norm_num
  have hBound (p : ℕ) : u p ≤ 4 * (1 / (p : ℝ) ^ 2) := by
    dsimp only [u]
    split_ifs with hp
    · have hp0 : (0 : ℝ) < p := by linarith [hPrimeLower hp]
      have hHalf : (p : ℝ) ≤ 2 * ((p : ℝ) - r) := by linarith [hPrimeLower hp]
      have hsq := pow_le_pow_left₀ hp0.le hHalf 2
      rw [mul_one_div, div_le_div_iff₀ (pow_pos (zero_lt_one.trans (hDenom hp)) _)
        (pow_pos hp0 _)]
      nlinarith only [hsq]
    · positivity
  have hSumBase : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hSum : Summable u := Summable.of_nonneg_of_le hu0 hBound (hSumBase.mul_left 4)
  have hLog : Summable (fun p => Real.log (1 - u p)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hSum.neg
  have hEq : (fun p : ℕ => if p.Prime ∧ p % 4 = m then 1 - 1 / ((p : ℝ) - r) ^ 2 else 1) =
      (fun p : ℕ => 1 - u p) := by
    funext p
    by_cases hp : p.Prime ∧ p % 4 = m <;> simp [u, hp]
  rw [hEq, ← Real.rexp_tsum_eq_tprod (fun p => sub_pos.mpr (hu1 p)) hLog]
  exact Real.exp_pos _

/-- Positivity of `sieve65A_t358`. -/
theorem sieve65_A_pos_t358 : 0 < sieve65A_t358 := by
  have h := sieve65_tprod_pos_t358 3 (Or.inr rfl) 0 zero_le_one
  simp only [sub_zero] at h
  unfold sieve65A_t358
  positivity

/-- Positivity of `sieve65C4m1_t358`. -/
theorem sieve65_C4m1_pos_t358 : 0 < sieve65C4m1_t358 :=
  sieve65_tprod_pos_t358 3 (Or.inr rfl) 1 le_rfl

/-- Positivity of `sieve65C41_t358`. -/
theorem sieve65_C41_pos_t358 : 0 < sieve65C41_t358 :=
  sieve65_tprod_pos_t358 1 (Or.inl rfl) 1 le_rfl

/-- The local factor `sieve65Local_t358 K` is at least `1` for every `1 ≤ K`. -/
theorem sieve65Local_ge_one_t358 {K : ℤ} (hK : 1 ≤ K) : 1 ≤ sieve65Local_t358 K := by
  unfold sieve65Local_t358
  have hKpos : 0 < K.natAbs := Int.natAbs_pos.mpr (by omega)
  have hTotPos : (0 : ℝ) < (K.natAbs.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hKpos
  have hKcast : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg (by omega)
  have hKeq : (K.natAbs : ℝ) = (K : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKcast
  have hRatio : 1 ≤ (K : ℝ) / (K.natAbs.totient : ℝ) := by
    rw [← hKeq, one_le_div hTotPos]
    exact_mod_cast Nat.totient_le K.natAbs
  have hProd : 1 ≤ ∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3),
      (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Finset.one_le_prod'
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hp4 := (mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hle1 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      linarith
    rw [← one_div, one_le_div hpos]
    exact hle1
  nlinarith

/-- For `1 ≤ K < z`, the `K`-dependent factors of `sieve65VSem_t358 K z` separate out into
`sieve65Local_t358 K` times the full product `sieve65VSemFull_t358 z`. -/
theorem sieve65VSem_factor_t358 {K : ℤ} {z : ℝ} (hK : 1 ≤ K) (hKz : (K : ℝ) < z) :
    ((K : ℝ) / (K.natAbs.totient : ℝ)) * sieve65VSem_t358 K z =
      sieve65Local_t358 K * sieve65VSemFull_t358 z := by
  let Sfull := (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  let SK := K.natAbs.primeFactors.filter (fun p : ℕ => p % 4 = 3)
  let f (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  have hKpos : 0 < K.natAbs := Int.natAbs_pos.mpr (by omega)
  have hKcast : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg (by omega)
  have hSub : SK ⊆ Sfull := by
    intro p hp
    obtain ⟨hpF, hp4⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpF
    have hpd := Nat.dvd_of_mem_primeFactors hpF
    have hpLeK : p ≤ K.natAbs := Nat.le_of_dvd hKpos hpd
    have hpLtZ : (p : ℝ) < z := by
      have h1 : (p : ℝ) ≤ (K.natAbs : ℝ) := by exact_mod_cast hpLeK
      have h2 : (K.natAbs : ℝ) = (K : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKcast
      linarith
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpLtZ), hpp, hp4⟩
  have hSdiff : Sfull \ SK =
      (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K) := by
    ext p
    simp only [Sfull, SK, mem_sdiff, mem_filter, mem_range, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hpR, hpp, hp4⟩, hnot⟩
      refine ⟨hpR, hpp, hp4, ?_⟩
      intro hd
      apply hnot
      refine ⟨⟨hpp, ?_, hKpos.ne'⟩, hp4⟩
      rw [← hKcast] at hd
      exact_mod_cast hd
    · rintro ⟨hpR, hpp, hp4, hnd⟩
      refine ⟨⟨hpR, hpp, hp4⟩, ?_⟩
      rintro ⟨⟨_, hpd, _⟩, _⟩
      apply hnd
      rw [← hKcast]
      exact_mod_cast hpd
  have hProdSplit : (∏ p ∈ Sfull \ SK, f p) * (∏ p ∈ SK, f p) = ∏ p ∈ Sfull, f p :=
    Finset.prod_sdiff hSub
  have hSKne : (∏ p ∈ SK, f p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hp4 := (mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    exact hpos.ne'
  have hVSem : sieve65VSem_t358 K z =
      sieve65VSemFull_t358 z * (∏ p ∈ SK, (f p)⁻¹) := by
    change ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K), f p =
      (∏ p ∈ Sfull, f p) * (∏ p ∈ SK, (f p)⁻¹)
    rw [← hSdiff, Finset.prod_inv_distrib, ← hProdSplit, mul_inv_cancel_right₀ hSKne]
  unfold sieve65Local_t358
  rw [hVSem]
  ring

/-- The raw lower-sieve integral is strictly positive for `1 < x`. -/
theorem sieve65_I1_raw_pos_t358 {x : ℝ} (hx : 1 < x) :
    0 < ∫ t in (1 : ℝ)..x, 1 / Real.sqrt (t * (t - 1)) := by
  rw [integral_inv_sqrt_mul_sub hx]
  have h1 : 1 < Real.sqrt x := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    linarith
  have h2 : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr (by linarith)
  have hlog : 0 < Real.log (Real.sqrt x + Real.sqrt (x - 1)) :=
    Real.log_pos (by linarith)
  linarith

/-- The raw upper-sieve integral is nonnegative for `2 ≤ σ`. -/
theorem sieve65_I2_raw_nonneg_t358 {σ : ℝ} (hσ : 2 ≤ σ) :
    0 ≤ ∫ t in (2 : ℝ)..σ, Real.log (t - 1) / (t * Real.sqrt (1 - t / σ)) := by
  apply intervalIntegral.integral_nonneg hσ
  intro t ht
  have hlog : 0 ≤ Real.log (t - 1) := Real.log_nonneg (by linarith [ht.1])
  have hden : 0 ≤ t * Real.sqrt (1 - t / σ) := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    exact mul_nonneg ht0 (Real.sqrt_nonneg _)
  exact div_nonneg hlog hden

/-- Eventually `(log X)^A < X^α` for any fixed `A : ℕ` and `α > 0`. -/
theorem eventually_log_pow_lt_rpow_t358 (A : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → Real.log X ^ A < (X : ℝ) ^ α := by
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x ^ A / x ^ α) Filter.atTop (nhds 0) := by
    have h := isLittleO_log_rpow_rpow_atTop (A : ℝ) hα
    have h' := h.tendsto_div_nhds_zero
    refine h'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast]
  have hev := (hlim.eventually (gt_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop (3 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max 3 ⌈R⌉₊, le_max_left _ _, fun X hX => ?_⟩
  have hXR : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 3 _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 3 ≤ X := (le_max_left 3 _).trans hX
    exact_mod_cast (show 0 < X by omega)
  have h1 := (hR (X : ℝ) hXR).1
  rwa [div_lt_one (Real.rpow_pos_of_pos hXpos α)] at h1

/-- Eventually `c ≤ (log X)^98` for any real `c`. -/
theorem eventually_const_le_log_pow_t358 (c : ℝ) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → c ≤ Real.log X ^ (98 : ℕ) := by
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hev := hlim.eventually_ge_atTop (max 1 c)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max 3 ⌈R⌉₊, le_max_left _ _, fun X hX => ?_⟩
  have hXR : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 3 _).trans hX)
  have hlog := hR (X : ℝ) hXR
  have h1 : 1 ≤ Real.log (X : ℝ) := (le_max_left 1 c).trans hlog
  have hc : c ≤ Real.log (X : ℝ) := (le_max_right 1 c).trans hlog
  exact hc.trans (le_self_pow₀ h1 (by decide))

/-! ### Split leaves for `leaf_P06_theorem65_lower` (pages 24 to 25) -/

/-- LEAF. MEDIUM. Semilinear sieve lower bound of display 6.4 on page 24 of Teräväinen 2016:
with sifting parameter `z = X^(1/σ)` and level `D = X^ρ₂ = z^(ρ₂ * σ)`, the sifted sum is
bounded below by the main term times `f_SEM(ρ₂ * σ) - ε` minus the discrepancy sum over the
lower semilinear support. -/
theorem leaf_P06_theorem65_lower_sieve_t358 (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      ((K : ℝ) / (K.natAbs.totient : ℝ)) *
        (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) *
        sieve65VSem_t358 K ((X : ℝ) ^ (1 / σ)) *
        (Real.sqrt (Real.exp Real.eulerMascheroniConstant / (Real.pi * (ρ₂ * σ))) *
          (∫ t in (1 : ℝ)..(ρ₂ * σ), 1 / Real.sqrt (t * (t - 1))) - ε) -
        (∑ d ∈ (range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
            SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K),
          ‖discSem K b X (fun n => (ω n : ℂ)) d‖) ≤
        ∑ n ∈ sieve65Sifted_t358 K b X ((X : ℝ) ^ (1 / σ)), ω n := by
  sorry

/-- LEAF. MEDIUM. Mertens-type asymptotic on page 25 of Teräväinen 2016 for the product of
`1 - 1 / (p - 1)` over primes `p < z` with `p ≡ 3 (mod 4)`. -/
theorem leaf_P06_theorem65_lower_vsem_t358 (ε : ℝ) (hε : 0 < ε) :
    ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z →
      (2 * sieve65A_t358 * sieve65C4m1_t358 - ε) *
        Real.sqrt (Real.pi * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) ≤
        sieve65VSemFull_t358 z := by
  sorry

/-- LEAF. EASY. Replacing `log (K * n)` by `log X` in the weighted sum on `win X` when
`1 ≤ K ≤ (log X)^A`, as in the final step of display 6.5 on page 25 of Teräväinen 2016. -/
theorem leaf_P06_theorem65_lower_log_weight_t358 (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ K : ℤ, 1 ≤ K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (1 - ε) / Real.log X * (∑ n ∈ win X, ω n) ≤
        ∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n) := by
  sorry

/-! ### Split leaves for `leaf_P06_theorem65_upper` (pages 24 to 29) -/

/-- LEAF. EASY. Switching upper bound on page 24 of Teräväinen 2016: every `n ∈ win X` in the
difference between the two sifted sets has `K n + b - 1 = δ p₁ p₂ m` with
`ℓ = δ p₂ m ∈ sieve65UpperL_t358`, bounding the loss by the sum of `S(ℳ(ℓ), 𝒫(ℓ), X^(1/5))`. -/
theorem leaf_P06_theorem65_upper_switch_t358 (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (∑ n ∈ sieve65Sifted_t358 K b X ((X : ℝ) ^ (1 / σ)) \
          sieve65Sifted_t358 K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        ∑ ℓ ∈ sieve65UpperL_t358 K b X σ,
          sieve65UpperSifted_t358 K b X ℓ ((X : ℝ) ^ ((1 : ℝ) / 5)) ω := by
  sorry

/-- LEAF. MEDIUM. Upper linear sieve with Perron separation and Hypothesis 6.4 (displays 6.6
to 6.8 on pages 25 to 27 of Teräväinen 2016): the summed sifted count over `sieve65UpperL_t358`
is bounded by the main term using `sieve65F_t358` plus an arbitrarily small error relative to
`sieve65Local_t358 K * (∑ n ∈ win X, ω n) / (log X)^(3/2)`. -/
theorem leaf_P06_theorem65_upper_sieve_t358 (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε η₁ : ℝ) (hε : 0 < ε) (hη₁ : 0 < η₁) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g → HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      let δ := Int.gcd (b - 1) K
      (∑ ℓ ∈ sieve65UpperL_t358 K b X σ,
        sieve65UpperSifted_t358 K b X ℓ ((X : ℝ) ^ ((1 : ℝ) / 5)) ω) ≤
        ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 / Real.log X) *
          ((K : ℝ) / ((K.natAbs / δ).totient : ℝ)) *
          (∑ ℓ ∈ sieve65UpperL_t358 K b X σ,
            sieve65F_t358 (K.natAbs * ℓ) / ((ℓ : ℝ) * Real.log ((K : ℝ) * X / (ℓ : ℝ)))) *
          (∑ n ∈ win X, ω n) +
        η₁ * sieve65Local_t358 K * (∑ n ∈ win X, ω n) / Real.log X ^ ((3 : ℝ) / 2) := by
  sorry

/-- LEAF. MEDIUM. Wirsing and partial-summation upper bound on the `ℒ` sum (displays 6.9 to
6.11 on pages 27 to 28 of Teräväinen 2016). -/
theorem leaf_P06_theorem65_upper_lsum_t358 (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4)
    (A : ℕ) (η₂ : ℝ) (hη₂ : 0 < η₂) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      let δ := Int.gcd (b - 1) K
      ((K : ℝ) / ((K.natAbs / δ).totient : ℝ)) *
        (∑ ℓ ∈ sieve65UpperL_t358 K b X σ,
          sieve65F_t358 (K.natAbs * ℓ) / ((ℓ : ℝ) * Real.log ((K : ℝ) * X / (ℓ : ℝ)))) ≤
        ((sieve65A_t358 / sieve65C41_t358 + η₂) / Real.sqrt (Real.log X)) *
          ((1 / 2 : ℝ) * ∫ t in (2 : ℝ)..σ, Real.log (t - 1) / (t * Real.sqrt (1 - t / σ))) *
          sieve65UpperLocal_t358 K b := by
  sorry

/-- LEAF. EASY. Local factor identity of display 6.12 on page 28 of Teräväinen 2016: for any
amenable progression `K n + b`, the upper-sieve local factor equals `sieve65Local_t358 K`. -/
theorem leaf_P06_theorem65_upper_local_t358 {K b : ℤ} (hAmen : Amenable K b) :
    sieve65UpperLocal_t358 K b = sieve65Local_t358 K := by
  sorry

end P06
end LeanLab.Teravainen2016

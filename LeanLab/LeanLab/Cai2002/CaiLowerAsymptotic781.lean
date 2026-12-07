/-
Cai 2002 page 601 display 4.4. The lower estimate follows from
the uniform Jurkat Richert comparison and the existing remainder limit.
Source https://doi.org/10.1007/s101140200168
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.CaiFiniteSieve781

open Filter Real
open scoped Topology
noncomputable section
namespace LeanLab.Cai2002

/-- Cai page 601 display 4.4 with its printed constant. The lower branch
of the global Rosser comparison and the reciprocal totient dimension
supply the lower sieve input. -/
theorem cai_lower_asymptotic_jr781 :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ (Ssift N 0.95 : ℝ) := by
  classical
  obtain ⟨ε, hε, _, hcε⟩ := explicit_lower_epsilon306
  obtain ⟨_, E, _, hE, hfinite⟩ := cai_finite_jr781
  let c : ℝ := 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
    sieveLower306 5.225
  have hc : 12.9897 < c := by
    have hcor : 0 ≤ 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (ε * 107 * exp 2 * LeanLab.ChenExplicit.hSieve 5.225) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hSieve_nonneg306 _ (by norm_num)))
    dsimp only [c]
    linarith only [hcε, hcor]
  have hcpos : 0 < c := by linarith
  let η : ℝ := (c - 12.9897) / 8
  have hη : 0 < η := by dsimp [η]; linarith
  have hηc : η < c := by dsimp [η]; linarith
  let δ : ℝ := η / c
  have hδ : 0 < δ := div_pos hη hcpos
  have hδ1 : δ < 1 := (div_lt_one hcpos).mpr hηc
  have hδc : δ * c = η := by dsimp [δ]; field_simp
  have hreserve : 12.9897 + 2 * η ≤ (1 - δ) * (c - η) := by
    have hh := mul_nonneg hδ.le hη.le
    dsimp [η] at *
    nlinarith
  let q : ℝ := 1 + ∏ p ∈ oddSievePrimes306 2, (p : ℝ)
  have hq : 0 < q := by
    have hh : 0 ≤ ∏ p ∈ oddSievePrimes306 2, (p : ℝ) :=
      Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
    dsimp [q]
    linarith
  obtain ⟨B, _, nR, hR⟩ := cai_remainder_small306 2 η hη
  obtain ⟨nP, hP⟩ := cai_primeFactors_small306 η hη
  let level (N : ℕ) : ℝ := sqrt ((N : ℝ) ^ (0.95 : ℝ)) /
    (q * log ((N : ℝ) ^ (0.95 : ℝ)) ^ B)
  have hlevel := cai_level_admissible306 B q hq
  have hzTop : Tendsto z1 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp
      tendsto_natCast_atTop_atTop
  have hz := hzTop.eventually (eventually_ge_atTop (2 : ℝ))
  have hlog : Tendsto (fun N : ℕ => log (level N)) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_
      ((tendsto_log_atTop.comp hzTop).const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [hlevel, hz] with N hD hzN
    change 2 * log (z1 N) ≤ log (level N)
    rw [← show log (z1 N ^ 2) = 2 * log (z1 N) by simp [log_pow]]
    exact log_le_log (sq_pos_of_pos (by linarith)) hD
  have herr := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hlog
  have hnormErr := (herr.const_mul E).mul cai_product_norm_limit306
  have hcoef0 := cai_corrected_limit306 0 B q hq
  simp only [zero_mul, sub_zero] at hcoef0
  have hcoef : Tendsto (fun N : ℕ =>
      22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) *
        (sieveLower306 (log (level N) / log (z1 N)) -
          E * log (level N) ^ (-(1 / 3 : ℝ))) * caiProductNorm306 N)
        atTop (𝓝 c) := by
    have hs := hcoef0.sub (hnormErr.const_mul (22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant)))
    simp only [zero_mul, mul_zero, sub_zero] at hs
    refine hs.congr (fun N => ?_)
    dsimp [Function.comp_def, level]
    ring
  have hcoef' := hcoef.eventually (eventually_gt_nhds (show c - η < c by linarith))
  have hmass := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.95)).comp
    tendsto_natCast_atTop_atTop).eventually (primeCount_lower306 δ hδ)
  have hall : ∀ᶠ N : ℕ in atTop, Even N →
      12.9897 * (C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2) ≤ (Ssift N 0.95 : ℝ) := by
    filter_upwards [hcoef', hlevel, hz, hmass, eventually_ge_atTop nR,
      eventually_ge_atTop nP, eventually_ge_atTop (2 : ℕ)] with N hcoefN hlevelN hzN hmN hnR hnP hN
    intro he
    let D := level N
    let s : ℝ := log D / log (z1 N)
    let φ : ℝ := sieveLower306 s - E * log D ^ (-(1 / 3 : ℝ))
    let V : ℝ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), (1 - caiDensity118 p)
    let K0 : ℝ := C N * (N : ℝ) ^ (0.95 : ℝ) / log N ^ 2
    let A : ℝ := 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) * φ * caiProductNorm306 N
    let PP : ℕ := ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn
      {p : ℕ | p.Prime ∧ p.Coprime N} (z1 N), p
    let R : ℝ := ∑ d ∈ PP.divisors.filter (fun d : ℕ => (d : ℝ) < D),
      |(((caiSequence118 N).filter (fun n : ℕ => d ∣ n)).card : ℝ) -
        ((caiSequence118 N).card : ℝ) * caiDensity118 d|
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have hC : 0 < C N := by
      unfold C
      exact mul_pos LeanLab.ChenExplicit.twinC_pos
        (lt_of_lt_of_le zero_lt_one (LeanLab.ChenExplicit.one_le_oddFactor N))
    have hlogz : 0 < log (z1 N) := by rw [z1, log_rpow hNp]; positivity
    have hV : 0 < V := cai_product_pos306 N he
    have hK : 0 < K0 := leaf118_scale_pos N hN
    have hnorm : 0 < caiProductNorm306 N := by
      unfold caiProductNorm306
      rw [← cai_product_eq306 N he hN]
      exact div_pos (mul_pos hV hlogz) (mul_pos (by positivity) hC)
    change c - η < A at hcoefN
    have hA : 0 < A := (show 0 < c - η by linarith).trans hcoefN
    have hφ : 0 < φ := pos_of_mul_pos_right (pos_of_mul_pos_left hA hnorm.le)
      (show 0 ≤ 22 / (0.95 : ℝ) * exp (-eulerMascheroniConstant) by positivity)
    have hm : (1 - δ) * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N)) ≤
        ((caiSequence118 N).card : ℝ) := by
      rw [card_caiSequence118 N hN]
      simpa only [Function.comp_def, log_rpow hNp, mul_div_assoc] using hmN
    have hid : A * K0 = φ * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N)) * V :=
      cai_mainTerm_identity306 N he hN φ
    have hmain : (1 - δ) * (A * K0) ≤ φ * ((caiSequence118 N).card : ℝ) * V := by
      rw [hid]
      calc
        _ = φ * ((1 - δ) * ((N : ℝ) ^ (0.95 : ℝ) / (0.95 * log N))) * V := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hφ.le) hV.le
    have hmain' : (12.9897 + 2 * η) * K0 ≤ φ * ((caiSequence118 N).card : ℝ) * V := by
      calc
        _ ≤ ((1 - δ) * (c - η)) * K0 := mul_le_mul_of_nonneg_right hreserve hK.le
        _ = (1 - δ) * ((c - η) * K0) := by ring
        _ ≤ (1 - δ) * (A * K0) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoefN.le hK.le) (by linarith)
        _ ≤ _ := hmain
    have hQ : LeanLab.ChenExplicit.primesBelowIn
        {p : ℕ | p.Prime ∧ p.Coprime N} (2 : ℝ) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpp, hpt⟩ := mem_primesBelowIn306 (fun _ h => h.1) hp
      exact (not_lt_of_ge (Nat.cast_le.mpr hpp.two_le)) hpt
    have hrem : R ≤ η * K0 := by
      simpa only [R, K0, PP, D, level, q, hQ, Finset.prod_empty, one_mul, div_div, mul_comm]
        using hR N he hnR
    have hpf : (N.primeFactors.card : ℝ) ≤ η * K0 := hP N hnP
    have hl := (hfinite N he hzN 1 D).2 hlevelN
    have has := asift_one_card_le118 N 0.95 (by omega)
    have has' : ((Asift N 0.95 1).card : ℝ) ≤ (Ssift N 0.95 : ℝ) +
        (N.primeFactors.card : ℝ) := by exact_mod_cast has
    have hl' : φ * ((caiSequence118 N).card : ℝ) * V - R ≤ ((Asift N 0.95 1).card : ℝ) := by
      simpa only [one_dvd, Finset.filter_true] using hl
    change 12.9897 * K0 ≤ (Ssift N 0.95 : ℝ)
    nlinarith only [hmain', hrem, hpf, hl', has']
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hall
  exact ⟨N0, fun N he hN => hN0 N hN he⟩

end LeanLab.Cai2002

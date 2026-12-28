import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import LeanLab.KumchevLiu2007.LiuZhanDensity904

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF EASY. The total count envelope fits a density envelope whenever
its power factor is at least the height. -/
theorem leaf_total_density_budget {q T R : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T)
    (hR : T ≤ R) :
    9 * T * Real.log (q * (T + 2) * T) ≤ 27 * (Real.log (q * T) ^ (1 : ℝ) * R) := by
  have h₀q : 0 < q := by linarith
  have h₀T : 0 < T := by linarith
  have h₀qT : 0 < q * T := by positivity
  have hLogPos : 0 < Real.log (q * T) :=
    Real.log_pos (by nlinarith [hq, hT])
  have hLogBound : Real.log (q * (T + 2) * T) ≤ 3 * Real.log (q * T) := by
    have hT2pos : 0 < T + 2 := by linarith
    have hLogSplit : Real.log (q * (T + 2) * T) = Real.log (q * T) + Real.log (T + 2) := by
      calc
        Real.log (q * (T + 2) * T) = Real.log ((q * T) * (T + 2)) := by ring
        _ = Real.log (q * T) + Real.log (T + 2) := by
          rw [Real.log_mul] <;> positivity
    rw [hLogSplit]
    have hLogT2 : Real.log (T + 2) ≤ 2 * Real.log T := by
      have hT2leTsq : T + 2 ≤ T ^ 2 := by
        nlinarith [sq_nonneg (T - 1)]
      have hLogT2leLogTsq : Real.log (T + 2) ≤ Real.log (T ^ 2) := by
        apply Real.log_le_log
        · linarith
        · nlinarith
      have hLogTsq : Real.log (T ^ 2) = 2 * Real.log T := by
        rw [Real.log_pow]
        <;> norm_num
        <;> linarith
      linarith
    have hLogTleLogqT : Real.log T ≤ Real.log (q * T) := by
      apply Real.log_le_log
      · positivity
      · nlinarith [hq, hT]
    have hTwoLogTleTwoLogqT : 2 * Real.log T ≤ 2 * Real.log (q * T) := by linarith
    nlinarith [hLogPos]
  calc
    9 * T * Real.log (q * (T + 2) * T) ≤ 9 * T * (3 * Real.log (q * T)) := by
      have h₁ : 0 ≤ 9 * T := by positivity
      have h₂ : Real.log (q * (T + 2) * T) ≤ 3 * Real.log (q * T) := hLogBound
      nlinarith
    _ = 27 * T * Real.log (q * T) := by ring
    _ ≤ 27 * R * Real.log (q * T) := by
      have h₁ : 0 ≤ Real.log (q * T) := by linarith
      have h₂ : T ≤ R := hR
      nlinarith
    _ = 27 * (Real.log (q * T) ^ (1 : ℝ) * R) := by
      have hRpowOne : Real.log (q * T) ^ (1 : ℝ) = Real.log (q * T) := by
        simp [Real.rpow_one]
      rw [hRpowOne]
      <;> ring

/-- LEAF CITED. Ramachandra 1973 page 170 Remark 1 gives the fixed-modulus
sum with a logarithm power of twenty-two for q at most T to a power below
four. Use q at most T squared. A single primitive character contributes
at most the full count. Endpoints follow by a limit in the real-part
threshold and conjugation supplies the negative ordinates. -/
theorem leaf_ramachandra_moderate_conductor_density :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  classical
  obtain ⟨C, hCpos, hdens⟩ :=
    LeanLab.Perelli1996.Decomp582a.leaf_zero_density (2 : ℝ) (by norm_num)
  refine ⟨C, hCpos.le, ?_⟩
  intro q _ χ hχ T hT hqT Z hZ σ hσ
  have hqTpow : (q : ℝ) ≤ T ^ (4 - (2 : ℝ)) := by
    rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_ofNat]
    exact hqT
  let W : DirichletCharacter ℂ q → Finset ℂ :=
    fun ψ => if ψ = χ then Z.filter (fun ρ => σ ≤ ρ.re) else ∅
  have hW : ∀ ψ ρ, ρ ∈ W ψ →
      ψ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ψ ρ hρ
    by_cases hψ : ψ = χ
    · subst hψ
      have hρ' : ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re) := by
        simpa [W] using hρ
      obtain ⟨hρZ, hρσ⟩ := Finset.mem_filter.mp hρ'
      have hz := (hZ ρ).mp hρZ
      exact ⟨hz.1, hρσ, hz.2.2.1, hz.2.2.2⟩
    · simp [W, hψ] at hρ
  have hbound := hdens q T σ hT hqTpow hσ.1 hσ.2 W hW
  have hsum :
      (∑ ψ : DirichletCharacter ℂ q, ∑ ρ ∈ W ψ,
          (analyticOrderNatAt ψ.LFunction ρ : ℝ)) =
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
    dsimp [W]
    rw [Finset.sum_eq_single χ]
    · simp [mult]
    · intro ψ _ hψ
      simp [hψ]
    · intro h
      simp at h
  rw [hsum] at hbound
  refine hbound.trans ?_
  have hrewrite :
      C * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ 22 =
        C * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
          ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
    have h22 : Real.log ((q : ℝ) * T) ^ (22 : ℝ) =
        Real.log ((q : ℝ) * T) ^ 22 := Real.rpow_ofNat _ 22
    have hexp : 12 * (1 - σ) / 5 = (12 / 5) * (1 - σ) := by ring
    rw [h22, hexp]
    ring
  rw [hrewrite]

/-- LEAF CITED. Montgomery 1971 page 98 Theorem 12.1 display 12.10.
Use the nonnegative contribution of one primitive character in the sum
over characters. Conjugation supplies the negative ordinates. -/
theorem leaf_montgomery_high_density :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (14 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- Increasing the logarithm exponent is uniform even when the base
logarithm is less than one. This combines absolute constants from separate
density ranges. -/
theorem log_power_le_with_constant {L a b : ℝ} (hL : Real.log 2 ≤ L) (hab : a ≤ b) :
    L ^ a ≤ Real.log 2 ^ (a - b) * L ^ b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLp : 0 < L := h2.trans_le hL
  have hd := Real.rpow_le_rpow_of_nonpos h2 hL (sub_nonpos.mpr hab)
  calc
    L ^ a = L ^ (a - b) * L ^ b := by
      rw [← Real.rpow_add hLp]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hLp.le _)

/-- CONDITIONAL on the cited Ramachandra and Montgomery estimates and
the total-count budget. Use Ramachandra for moderate conductors and
Montgomery near real part one. In the remaining range the density
power dominates the height. -/
theorem huxley_density_from_leaves :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  obtain ⟨D, hD, hModerate⟩ := leaf_ramachandra_moderate_conductor_density
  obtain ⟨M, hM, hHigh⟩ := leaf_montgomery_high_density
  obtain ⟨K, hK, hUnit⟩ := leaf_P10_unit_height_count
  let C := max D (max (M * Real.log 2 ^ (14 - 22 : ℝ)) (27 * K * Real.log 2 ^ (1 - 22 : ℝ)))
  refine ⟨C, 22, hD.trans (le_max_left _ _), by norm_num, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : 0 ≤ T := by linarith
  let L := Real.log ((q : ℝ) * T)
  let R := ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hTqT : T ≤ (q : ℝ) * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hT0
  have hqT : 2 ≤ (q : ℝ) * T := hT.trans hTqT
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqT
  have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have finish {A p : ℝ} (hA : 0 ≤ A) (hp : p ≤ 22)
      (hAC : A * Real.log 2 ^ (p - 22) ≤ C)
      (hBound : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
        A * (L ^ p * R)) :
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤ C * L ^ (22 : ℝ) * R := by
    refine hBound.trans ?_
    calc
      A * (L ^ p * R) ≤ A * ((Real.log 2 ^ (p - 22) * L ^ (22 : ℝ)) * R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (log_power_le_with_constant hL hp) hR) hA
      _ = (A * Real.log 2 ^ (p - 22)) * (L ^ (22 : ℝ) * R) := by ring
      _ ≤ C * (L ^ (22 : ℝ) * R) :=
        mul_le_mul_of_nonneg_right hAC (mul_nonneg (Real.rpow_nonneg hL0 _) hR)
      _ = C * L ^ (22 : ℝ) * R := by ring
  by_cases hσHigh : 5 / 6 ≤ σ
  · have hs : 0 < σ := by linarith
    have hExp : 2 * (1 - σ) / σ ≤ (12 / 5) * (1 - σ) := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_nonneg (sub_nonneg.mpr hσ.2)
        (show 0 ≤ (12 / 5) * σ - 2 by linarith)]
    refine finish (A := M) (p := 14) hM (by norm_num)
      ((le_max_left _ _).trans (le_max_right _ _)) ((hHigh q χ hχ T hT Z hZ σ ⟨hσHigh, hσ.2⟩).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hExp) (Real.rpow_nonneg hL0 _)) hM
  by_cases hModerateRange : 1 / 2 ≤ σ ∧ (q : ℝ) ≤ T ^ 2
  · have hBound := hModerate q χ hχ T hT hModerateRange.2 Z hZ σ ⟨hModerateRange.1, hσ.2⟩
    exact hBound.trans (by
      calc
        D * (L ^ (22 : ℝ) * R) ≤ C * (L ^ (22 : ℝ) * R) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Real.rpow_nonneg hL0 _) hR)
        _ = _ := by ring)
  have hTR : T ≤ R := by
    by_cases hσLow : σ < 1 / 2
    · exact hTqT.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by linarith : 1 ≤ (q : ℝ) * T) (by linarith : (1 : ℝ) ≤ (12 / 5) * (1 - σ)))
    · have hqLarge : T ^ 2 ≤ (q : ℝ) :=
        (lt_of_not_ge fun hqSmall => hModerateRange ⟨le_of_not_gt hσLow, hqSmall⟩).le
      have hCube : T ^ 3 ≤ (q : ℝ) * T := by
        simpa only [pow_succ] using mul_le_mul_of_nonneg_right hqLarge hT0
      calc
        T = (T ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
          norm_num
        _ ≤ ((q : ℝ) * T) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hCube (by norm_num)
        _ ≤ R := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let Q := (q : ℝ) * (T + 2)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have hLocal (τ : ℝ) :
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (mult χ ρ : ℝ)) ≤
        K * Real.log (Q * (|τ| + 2)) := by
    apply (hUnit q χ hχ T hT Z hZ τ).trans
    apply mul_le_mul_of_nonneg_left _ hK
    change Real.log Q ≤ Real.log (Q * (|τ| + 2))
    have hτ : 1 ≤ |τ| + 2 := by linarith [abs_nonneg τ]
    exact Real.log_le_log (zero_lt_one.trans_le hQ)
      (le_mul_of_one_le_right (zero_le_one.trans hQ) hτ)
  have hTotal := (liu_zhan_local_and_total_count hQ hT hK Z (mult χ)
    (fun ρ hρ => ((hZ ρ).1 hρ).2.2.2) hLocal).2
  have hSubset : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  refine finish (A := 27 * K) (p := 1) (by positivity) (by norm_num)
    ((le_max_right _ _).trans (le_max_right _ _)) (hSubset.trans (hTotal.trans ?_))
  calc
    9 * K * T * Real.log (Q * T) = K * (9 * T * Real.log (Q * T)) := by ring
    _ ≤ K * (27 * (L ^ (1 : ℝ) * R)) :=
      mul_le_mul_of_nonneg_left (leaf_total_density_budget hq hT hTR) hK
    _ = _ := by ring

/-- A fixed positive power loss is too large to absorb into a fixed
logarithmic factor. Huxley 1975 page 435 display 1.1. -/
theorem power_loss_exceeds_log_power (ε D d : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, D * Real.log X ^ d < X ^ ε := by
  filter_upwards [eventually_logpow_le (ε / 2) d D (by linarith),
    eventually_gt_atTop (1 : ℝ)] with X hX h1
  exact hX.trans_lt (Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith))

/-- Even estimates with every fixed positive power loss do not imply a fixed
logarithmic factor. An intermediate growth rate separates the two bounds. -/
theorem all_power_losses_without_log_bound :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, Real.exp (Real.sqrt (Real.log X)) ≤ X ^ ε) ∧
    (∀ d D : ℝ, 0 < D →
      ∀ᶠ X : ℝ in atTop, D * Real.log X ^ d < Real.exp (Real.sqrt (Real.log X))) := by
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    Real.tendsto_log_atTop
  have hLog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  constructor
  · intro ε hε
    filter_upwards [eventually_gt_atTop (1 : ℝ), hLog,
      hRoot.eventually_ge_atTop (1 / ε)] with X hX hL hs
    have hL0 : 0 ≤ Real.log X := by linarith
    change 1 / ε ≤ Real.log X ^ (1 / 2 : ℝ) at hs
    rw [← Real.sqrt_eq_rpow] at hs
    have hProd := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hs)
      (Real.sqrt_nonneg (Real.log X))
    rw [show Real.sqrt (Real.log X) * ε * Real.sqrt (Real.log X) =
      ε * (Real.sqrt (Real.log X)) ^ 2 by ring, Real.sq_sqrt hL0, one_mul] at hProd
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    exact Real.exp_le_exp.mpr (by linarith)
  · intro d D hD
    have hSmall := eventually_logpow_le (1 / 2) 1 (2 * (|d| + 1)) (by norm_num)
    filter_upwards [hLog, Real.tendsto_log_atTop.eventually hSmall,
      hRoot.eventually_ge_atTop (4 * Real.log D)] with X hL hSmall hDlog
    have hL0 : 0 < Real.log X := by linarith
    have hL₂ : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hSmall
    change 4 * Real.log D ≤ Real.log X ^ (1 / 2 : ℝ) at hDlog
    rw [← Real.sqrt_eq_rpow] at hDlog
    have hdl := mul_le_mul_of_nonneg_right (le_abs_self d) hL₂
    have hS : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos_of_pos hL0
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_log hD, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith only [hSmall, hDlog, hdl, hL₂, hS])

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

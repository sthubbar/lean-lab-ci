import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_blocks_lemma7_1129
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
Iwaniec 1974 pages 97 and 101 to 103. Concrete inputs for the block comparisons.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Real

/-- A primitive character modulo three and a block at the lower cutoff satisfy
the residual hypotheses in both circles, with exponent above one. The displayed
refined upper bound also exceeds the target. -/
theorem iwaniec_large_z_witness856 (κ : ℝ) (hκ1 : 1 ≤ κ) (hκ2 : κ ≤ 2) :
    ∃ (ψ : DirichletCharacter ℂ 3) (γ l η θ : ℝ) (s : ℂ) (N : ℕ),
      ψ.conductor = 3 ∧ ψ ≠ 1 ∧ l = Real.log (3 * (|γ| + 3)) ∧
      η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ ∧
      θ = 1 / (4 * 10 ^ 4 * (Real.log 3 + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) ∧
      s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((κ * γ : ℝ) : ℂ) * Complex.I) (η / κ) ∧
      ⌈iwY1122 l⌉₊ ≤ N ∧ 3 ^ 100 < N ∧ N ≤ ⌊iwZ1122 l⌋₊ ∧
      1 < iwZexp1129 3 s.im N ∧
      2 / (3 * l) < iwGammaK1129 (200 * iwZexp1129 3 s.im N) *
        (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * iwZexp1129 3 s.im N)) ∧ s.re < 1 ∧
      2 / (3 * l) < (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) *
        (2 * (1 + 1 / (2 * s.re))) := by
  obtain ⟨ψ, hconductor, hnonprincipal⟩ : ∃ χ : DirichletCharacter ℂ 3, χ.conductor = 3 ∧ χ ≠ 1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let χ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    have hval : χ 2 = -1 := by
      have ht : quadraticChar (ZMod 3) 2 = -1 := by
        apply quadraticChar_neg_one_iff_not_isSquare.mpr
        change ¬ ∃ a : Fin 3, (2 : Fin 3) = a * a
        decide
      change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = -1
      norm_num [ht]
    have hχ : χ ≠ 1 := by
      intro heq
      rw [heq, MulChar.one_apply (show IsUnit (2 : ZMod 3) by
        exact (ZMod.isUnit_iff_coprime 2 3).2 (by decide))] at hval
      norm_num at hval
    have hcd : χ.conductor = 1 ∨ χ.conductor = 3 :=
      (Nat.dvd_prime (by decide : Nat.Prime 3)).mp χ.conductor_dvd_level
    exact ⟨χ, hcd.resolve_left (fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)), hχ⟩
  let l : ℝ := 10 ^ 12
  let L := Real.log (2 * l)
  let a := (l * L) ^ (3 / 4 : ℝ)
  let Y := iwY1122 l
  let N := ⌈Y⌉₊
  let γ := Real.exp l / 3 - 3
  let η := (Real.sqrt l * L ^ (3 / 4 : ℝ))⁻¹
  let θ := 1 / (4 * 10 ^ 4 * (Real.log 3 + a))
  let s : ℂ := ⟨1 + 5 * θ - η / 3, κ * γ⟩
  let z := iwZexp1129 3 s.im N
  have hL : 28 < L ∧ L < 29 := by
    change 28 < Real.log (2 * 10 ^ 12) ∧ Real.log (2 * 10 ^ 12) < 29
    have hleft : Real.exp 28 < (2 : ℝ) * 10 ^ 12 := by
      rw [show (28 : ℝ) = (28 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ (show Real.exp 1 < (272 : ℝ) / 100 by
        linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)).trans (by norm_num)
    have hright : (2 : ℝ) * 10 ^ 12 < Real.exp 29 := by
      rw [show (29 : ℝ) = (29 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (2 : ℝ) * 10 ^ 12 < ((271 : ℝ) / 100) ^ 29).trans
        (pow_lt_pow_left₀ (show (271 : ℝ) / 100 < Real.exp 1 by
          linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))
    exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).2 hleft, (Real.log_lt_iff_lt_exp (by norm_num)).2 hright⟩
  have hLpos : 0 < L := by linarith [hL.1]
  have hl1 : (l : ℝ) ^ (3 / 4 : ℝ) = 10 ^ 9 := by
    rw [show l = (1000 : ℝ) ^ (4 : ℕ) by norm_num [l], ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  have ha_eq : a = 10 ^ 9 * L ^ (3 / 4 : ℝ) := by
    dsimp [a]
    rw [Real.mul_rpow (by norm_num [l]) hLpos.le, hl1]
  have ha_min : 10 ^ 9 ≤ a := by
    rw [ha_eq]
    have h := Real.one_le_rpow (show 1 ≤ L by linarith [hL.1]) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  have hLpowmax : L ^ (3 / 4 : ℝ) ≤ 25 / 2 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hLpos.le _) (by norm_num) (show (4 : ℕ) ≠ 0 by decide)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
    exact (pow_le_pow_left₀ hLpos.le hL.2.le 3).trans (by norm_num)
  have ha_max : a ≤ 12500000000 := by rw [ha_eq]; linarith
  have hLpowpos : 0 < L ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hsqrt : Real.sqrt l = 1000000 := by
    rw [show l = (1000000 : ℝ) ^ 2 by norm_num [l], Real.sqrt_sq (by norm_num)]
  have hηmin : (8 / 10 ^ 8 : ℝ) ≤ η := by
    dsimp only [η]
    rw [hsqrt]
    have h := inv_anti₀ (show 0 < (1000000 : ℝ) * L ^ (3 / 4 : ℝ) by positivity)
      (show (1000000 : ℝ) * L ^ (3 / 4 : ℝ) ≤ (12500000 : ℝ) by linarith)
    convert h using 1
    norm_num
  have hηpos : 0 < η := by linarith
  have hθmax : 5 * θ ≤ 1 / (8 * 10 ^ 12) := by
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hden : (4 * 10 ^ 13 : ℝ) ≤ 4 * 10 ^ 4 * (Real.log 3 + a) := by linarith
    have hθ' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 * 10 ^ 13) hden
    dsimp [θ]
    linarith
  have hY1 : 1 ≤ Y := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 60 * a)
  have hN_ge : Y ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < 2 * Y := (Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)).trans_le (by linarith)
  have hN_large : 3 ^ 100 < N := by
    have hthree : (3 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_gt_d9]
    have hpower := pow_lt_pow_left₀ hthree (by norm_num : (0 : ℝ) ≤ 3)
      (show (100 : ℕ) ≠ 0 by decide)
    rw [← Real.exp_nat_mul] at hpower
    have hexp : Real.exp (100 * 2) ≤ Y := Real.exp_le_exp.mpr
      (show (100 * 2 : ℝ) ≤ 60 * a by norm_num; linarith)
    exact_mod_cast (hpower.trans_le (hexp.trans hN_ge))
  have hN_floor : N ≤ ⌊iwZ1122 l⌋₊ := by
    apply Nat.le_floor
    refine hN_lt.le.trans ?_
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      _ ≤ Real.exp 1 * Y := mul_le_mul_of_nonneg_right htwo (by linarith)
      _ = Real.exp (1 + 60 * a) := by change _ * Real.exp _ = _; rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num [l]; linarith)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogNmax : Real.log (N : ℝ) ≤ 750000000001 := by
    have hlog := Real.log_le_log (show (0 : ℝ) < N by linarith) hN_lt.le
    rw [Real.log_mul (by norm_num) (by linarith : Y ≠ 0)] at hlog
    change Real.log (N : ℝ) ≤ Real.log 2 + Real.log (Real.exp (60 * a)) at hlog
    rw [Real.log_exp] at hlog
    linarith [Real.log_two_lt_d9]
  have hγ : 0 ≤ γ := by
    have h := Real.add_one_le_exp l
    dsimp [γ]
    norm_num [l] at h
    linarith
  have hl_eq : l = Real.log (3 * (|γ| + 3)) := by
    rw [abs_of_nonneg hγ, show 3 * (γ + 3) = Real.exp l by dsimp [γ]; ring, Real.log_exp]
  have hz : 13 / 10 ≤ z := by
    unfold z iwZexp1129
    rw [le_div_iff₀ hlogNpos]
    have hh : l ≤ Real.log (3 * (|s.im| + 3)) := by
      rw [hl_eq, show s.im = κ * γ by rfl, abs_of_nonneg hγ, abs_of_nonneg (by positivity : 0 ≤ κ * γ)]
      exact Real.log_le_log (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hκ1) hγ])
    have hbound : (13 / 10 : ℝ) * Real.log (N : ℝ) ≤ l := by norm_num [l]; linarith
    exact hbound.trans hh
  have hlogz : 8 ≤ Real.log (6 * (600 * z)) := by
    apply (Real.le_log_iff_exp_le (by linarith)).2
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ (272 : ℝ) / 100 by linarith [Real.exp_one_lt_d9]) 8
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
    linarith [(show ((272 : ℝ) / 100) ^ 8 < 4680 by norm_num)]
  have heps : iwEpsK1129 (600 * z) ≤ ((2340 : ℝ) ^ 2)⁻¹ * (8 : ℝ)⁻¹ := by
    have hpow : (2340 : ℝ) ^ 2 ≤ (3 * (600 * z)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    unfold iwEpsK1129
    exact mul_le_mul (inv_anti₀ (by norm_num) hpow) (inv_anti₀ (by norm_num) hlogz)
      (by positivity) (by positivity)
  have hre : s.re = 1 + 5 * θ - η / 3 := rfl
  have hexponent : 0 ≤ 1 - s.re - iwEpsK1129 (600 * z) := by rw [hre]; linarith
  have hball : s ∈ Metric.ball (((1 + 5 * θ : ℝ) : ℂ) + ((κ * γ : ℝ) : ℂ) * Complex.I) (η / κ) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : s - (((1 + 5 * θ : ℝ) : ℂ) + ((κ * γ : ℝ) : ℂ) * Complex.I) =
        ((-η / 3 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [s, Complex.add_re, Complex.mul_re]; ring
      · simp [s, Complex.add_im, Complex.mul_im]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith),
      lt_div_iff₀ (by linarith : 0 < κ)]
    nlinarith [mul_le_mul_of_nonneg_left hκ2 (show 0 ≤ η / 3 by positivity)]
  have hres : 2 / (3 * l) < iwGammaK1129 (200 * z) *
      (N : ℝ) ^ (1 - s.re - iwEpsK1129 (600 * z)) := by
    have hg : 1 ≤ iwGammaK1129 (200 * z) := Real.one_le_exp (by
      have : 0 ≤ z := by linarith
      positivity)
    have hp := Real.one_le_rpow hN1.le hexponent
    exact (by norm_num [l] : 2 / (3 * l) < 1).trans_le (one_le_mul_of_one_le_of_one_le hg hp)
  have hslt : s.re < 1 := by rw [hre]; linarith
  have hηle : η ≤ 1 := by
    dsimp only [η]
    rw [hsqrt]
    have hpow := Real.one_le_rpow (show 1 ≤ L by linarith [hL.1])
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    exact inv_le_one_of_one_le₀ (by linarith)
  have hspos : 0 < s.re := by
    have hθpos : 0 ≤ θ := by dsimp [θ]; positivity
    rw [hre]
    linarith
  have hrefined : 2 / (3 * l) < (ψ.conductor : ℝ) * (N : ℝ) ^ (1 - s.re) *
      (2 * (1 + 1 / (2 * s.re))) := by
    have hNpow := Real.one_le_rpow hN1.le (show 0 ≤ 1 - s.re by linarith)
    have hfac : (1 : ℝ) ≤ 2 * (1 + 1 / (2 * s.re)) := by
      linarith [show 0 ≤ 1 / (2 * s.re) by positivity]
    have hc : (1 : ℝ) ≤ ψ.conductor := by rw [hconductor]; norm_num
    exact (by norm_num [l] : 2 / (3 * l) < 1).trans_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hNpow) hfac)
  exact ⟨ψ, γ, l, η, θ, s, N, hconductor, hnonprincipal, hl_eq, rfl, rfl, hball, le_rfl,
    hN_large, hN_floor, by linarith, hres, hslt, hrefined⟩

/-- The radius comparison used in the first block decomposition fails at two. -/
theorem iwaniec_eta_at_two856 : (1 / 3 : ℝ) <
    (Real.sqrt 2 * Real.log (2 * 2) ^ (3 / 4 : ℝ))⁻¹ := by
  have hlog : Real.log (2 * 2) = Real.log 2 + Real.log 2 := Real.log_mul (by norm_num) (by norm_num)
  have hpos : 0 < Real.log (2 * 2) := by linarith [Real.log_two_gt_d9]
  have hle : Real.log (2 * 2) ≤ 2 := by linarith [Real.log_two_lt_d9]
  have hpow : Real.log (2 * 2) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hpos.le hle (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hsqrt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hproduct : Real.sqrt 2 * Real.log (2 * 2) ^ (3 / 4 : ℝ) < 3 := by
    linarith [mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 2)]
  simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity) hproduct

/-- A block at the lower cutoff need not satisfy the stronger exponential bound. -/
theorem iwaniec_lower_cutoff_counterexample856 :
    (⌈iwY1122 4096⌉₊ : ℝ) <
      Real.exp (15 * 4096 * Real.log (2 * 4096) ^ (3 / 4 : ℝ)) := by
  let L := Real.log (2 * (4096 : ℝ))
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    linarith [Real.exp_one_lt_d9]
  have hLp : 1 ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h4096 : (4096 : ℝ) ^ (3 / 4 : ℝ) = 512 := by
    rw [show (4096 : ℝ) = 8 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hY : iwY1122 4096 = Real.exp (30720 * L ^ (3 / 4 : ℝ)) := by
    change Real.exp (60 * (4096 * L) ^ (3 / 4 : ℝ)) =
      Real.exp (30720 * L ^ (3 / 4 : ℝ))
    rw [Real.mul_rpow (by norm_num) (by linarith), h4096]
    ring_nf
  have hY1 : 1 ≤ iwY1122 4096 := by
    rw [hY]
    exact Real.one_le_exp (by linarith)
  calc
    _ < iwY1122 4096 + 1 := Nat.ceil_lt_add_one (by linarith)
    _ ≤ 2 * iwY1122 4096 := by linarith
    _ < Real.exp 1 * iwY1122 4096 := by
      exact mul_lt_mul_of_pos_right (by linarith [Real.exp_one_gt_d9]) (by linarith)
    _ = Real.exp (1 + 30720 * L ^ (3 / 4 : ℝ)) := by rw [hY, Real.exp_add]
    _ < _ := Real.exp_lt_exp.mpr (by change _ < 15 * 4096 * L ^ (3 / 4 : ℝ); linarith)

end LeanLab.LPZ2007

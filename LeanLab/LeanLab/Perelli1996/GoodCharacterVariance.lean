import LeanLab.Perelli1996.Decomp582a
import LeanLab.BhowmikGrimmelt2026.SPLIT_davenport_integer_formula592
import LeanLab.PerelliPintz1992.Decomp97a
import LeanLab.KumchevLiu2007.ThetaZeroDensity749
import LeanLab.Perelli1996.Character632
import LeanLab.Linnik.ExplicitFormula.Page
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel
import LeanLab.Perelli1996.CharacterDerivative784
import LeanLab.Perelli1996.CharacterWindow784
import LeanLab.Perelli1996.CharacterDyadicAssembly
import LeanLab.Perelli1996.CharacterGood784
import LeanLab.Perelli1996.CharacterWindowSummation

/-!
Perelli 1996 page 485 equation 25, assembly for Good1122.leaf_good_short_variance.
The zero-window declarations are copied from Decomp289a to avoid the import cycle
Decomp289a -> Good1122 -> helper; their names carry the _gcv suffix so that importing
both this module and Decomp289a does not redeclare them. AI wrote the Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.Decomp289a
open Finset Real Polynomial MeasureTheory
open LeanLab.Perelli1996.Decomp88
noncomputable section

/-- Pages 484 and 487, the rectangle in equation 18 at the logarithmic
moduli of equation 31. At logarithmic heights the classical zero free
region and Siegel's theorem suffice for every character. -/
theorem no_zero_at_log_height_gcv (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
      ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ≠ 1 →
      1 - A * Real.log (Real.log N) / Real.log N ≤ ρ.re →
      |ρ.im| ≤ Real.log N ^ B → χ.LFunction ρ ≠ 0 := by
  let e := 1 / (4 * B)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨c, hc, hz⟩ := LeanLab.PNTPort.DirichletZF.zero_free_siegel e he
  obtain ⟨K, hK, hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  obtain ⟨b, hb, hζ⟩ := LeanLab.Linnik.ExplicitFormula.page_zeta_box
  let U := 1 + 4 * B
  have hU : 0 < U := by dsimp [U]; linarith
  let a := min (1 / 2) (min c (min (c / (K * U)) (b / U)))
  have ha : 0 < a := lt_min (by norm_num) (lt_min hc (lt_min (by positivity) (by positivity)))
  have hac : a ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have haKU : a ≤ c / (K * U) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hab : a ≤ b / U :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨N₁, hN₁, hgap⟩ := Decomp582a.small_modulus_region_gap a A B ha hA hB
  refine ⟨max N₁ (Real.exp 1), hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN q _ hq χ ρ hρ hβ ht hzero
  let L := Real.log N
  let P := L ^ B
  let v := L ^ (1 / 4 : ℝ)
  have hN1 := (le_max_left _ _).trans hN
  have hN3 := hN₁.trans hN1
  have hL : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hN)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := Real.one_le_rpow hL hB.le
  have hP0 := zero_lt_one.trans_le hP
  have hv : 1 ≤ v := Real.one_le_rpow hL (by norm_num)
  have hv0 := zero_lt_one.trans_le hv
  have hPe : P ^ e = v := by
    dsimp [P, e, v]
    rw [← Real.rpow_mul hL0.le]
    congr 1
    field_simp
  have hwidth : A * Real.log L / L < a / v := by
    have hh := hgap N P 0 hN1 hP0 le_rfl (by simp; linarith)
    refine hh.trans_le ?_
    rw [← hPe]
    exact div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos hP0 e) (le_max_left _ _)
  have hβ' : 1 - a / v < ρ.re := by linarith
  let T := 2 * P
  have hT : 2 ≤ T := by dsimp [T]; linarith
  have hPT : P ≤ T := by dsimp [T]; linarith
  have hlogT : Real.log T ≤ U * v := by
    have hl := Real.log_le_rpow_div hL0.le (by norm_num : 0 < (1 / 4 : ℝ))
    change Real.log L ≤ v / (1 / 4) at hl
    rw [show Real.log T = Real.log 2 + B * Real.log L by
      dsimp [T, P]; rw [Real.log_mul (by norm_num) hP0.ne', Real.log_rpow hL0]]
    dsimp [U]
    nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left hl hB.le]
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  by_cases hχ : χ = 1
  · subst χ
    have ha1 : a / v ≤ 1 / 2 := (div_le_self ha.le hv).trans (min_le_left _ _)
    have hzeta := (Decomp582a.principal_zero_transfer q ρ (by linarith) hρ).1.mp hzero
    have hcmp : a / v ≤ b / Real.log T := by
      apply (div_le_div_iff₀ hv0 hlogT0).2
      calc a * Real.log T ≤ a * (U * v) := mul_le_mul_of_nonneg_left hlogT ha.le
        _ ≤ b * v := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
                          ((le_div_iff₀ hU).mp hab) hv0.le
    exact hζ hT ρ (by linarith) (ht.trans hPT) hzeta
  · have hz' := hz q χ hχ ρ hzero
    have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hqv : (q : ℝ) ^ e ≤ v := (Real.rpow_le_rpow hq0.le hq he.le).trans_eq hPe
    have hsiegel : a / v ≤ c * (q : ℝ) ^ (-e) := by
      rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos hq0 e) hqv).trans
        (div_le_div_of_nonneg_right hac (Real.rpow_nonneg hq0.le _))
    have hlog := hBt (q := q) hT (hq.trans hPT) (ht.trans hPT)
    have hpos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im) :=
      zero_lt_one.trans_le (LeanLab.PNTPort.DirichletZF.one_le_log_Bt _)
    have hclassic : a / v ≤ c / Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im) := by
      apply (div_le_div_iff₀ hv0 hpos).2
      calc
        _ ≤ a * (K * (U * v)) := mul_le_mul_of_nonneg_left
          (hlog.trans (mul_le_mul_of_nonneg_left hlogT hK.le)) ha.le
        _ = (a * (K * U)) * v := by ring
        _ ≤ c * v := mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos hK hU)).mp haKU) hv0.le
    linarith [le_min hclassic hsiegel]

/-- Page 485 equation 25 and its use after equation 31 on page 487.
At logarithmic heights the sum of the weights N to the power two beta
minus one has every logarithmic saving, counting zeros with multiplicity. -/
theorem log_height_zero_sum_gcv (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧
          1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log N ^ B) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * ρ.re - 1)) ≤
            C * N * Real.log N ^ (-A) := by
  let D := A + 4 * B
  obtain ⟨NG, hNG, hg⟩ := no_zero_at_log_height_gcv (D / 2) B (by dsimp [D]; positivity) hB
  obtain ⟨K, hK, hcount⟩ := Decomp582a.zero_order_total_bound
  refine ⟨4 * K, max NG (Real.exp 1), by positivity, hNG.trans (le_max_left _ _), ?_⟩
  intro N hN q _ hq Z hZ
  let L := Real.log N
  let P := L ^ B
  have hNG' := (le_max_left _ _).trans hN
  have hN1 : 1 < N := by linarith [hNG.trans hNG']
  have hN0 := zero_lt_one.trans hN1
  have hL : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hN)
  have hL0 := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := Real.one_le_rpow hL hB.le
  have hP0 := zero_lt_one.trans_le hP
  have hsingle (χ : DirichletCharacter ℂ q) (ρ : ℂ) (ha : ρ ∈ Z χ) :
      N ^ (2 * ρ.re - 1) ≤ N * L ^ (-D) := by
    obtain ⟨hz, _, hu, ht⟩ := hZ χ ρ ha
    have hne : ρ ≠ 1 := by intro hh; simp [hh] at hu
    have hβ : ρ.re < 1 - (D / 2) * Real.log L / L := by
      exact lt_of_not_ge (fun hh => hg N hNG' q hq χ ρ hne hh ht hz)
    have hpow := Decomp88.density_exponent_decay N 1 (5/3) D ρ.re hN1
      (by norm_num) (by norm_num) (by convert hβ.le using 1 <;> ring)
    norm_num at hpow
    exact hpow
  have hcnt := hcount q (2 * P) (by linarith) Z (by
    intro χ ρ ha
    obtain ⟨hz, hl, hu, ht⟩ := hZ χ ρ ha
    exact ⟨hz, hl, hu, ht.trans (by linarith)⟩)
  have ht : (q : ℝ) * (2 * P) ≤ 2 * P ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq hP0.le]
  have hcnt' : (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ 4 * K * P ^ 4 := by
    have hlog : Real.log ((q : ℝ) * (2 * P)) ≤ 2 * P ^ 2 :=
      (Real.log_le_self (by positivity)).trans ht
    refine hcnt.trans ?_
    calc
      _ = K * (((q : ℝ) * (2 * P)) * Real.log ((q : ℝ) * (2 * P))) := by ring
      _ ≤ K * ((2 * P ^ 2) * (2 * P ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul ht hlog (Real.log_nonneg (by
          have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
          nlinarith [mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) q)])) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * (N * L ^ (-D)) := by
      exact Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum fun ρ ha =>
        mul_le_mul_of_nonneg_left (hsingle χ ρ ha) (Nat.cast_nonneg _))
    _ = _ * (N * L ^ (-D)) := by simp_rw [← Finset.sum_mul]
    _ ≤ (4 * K * P ^ 4) * (N * L ^ (-D)) :=
      mul_le_mul_of_nonneg_right hcnt' (mul_nonneg hN0.le (Real.rpow_nonneg hL0.le _))
    _ = _ := by
      have hid : P ^ 4 * L ^ (-D) = L ^ (-A) := by
        dsimp [P]
        rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
        congr 1
        dsimp [D]
        ring
      change _ = 4 * K * N * L ^ (-A)
      rw [← hid]
      ring

/-- The density term in Perelli page 485 equation 25, used below equation
31 on page 487. At logarithmic moduli a bound restricted to q at most T
cubed suffices for this term. This is the range in Ramachandra page 170
Remark 1 with delta one. CONDITIONAL ON the stated count in that range. -/
theorem density_term_of_restricted_count_gcv (A B d η K : ℝ) (hA : 0 < A)
    (hB : 0 < B) (hd : 0 ≤ d) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
      ∀ T σ : ℝ, 2 ≤ T → (q : ℝ) * T ≤ N ^ (5 / 6 - η) →
      1 / 2 ≤ σ → σ ≤ 1 →
      σ ≤ 1 - 5 * (A + d) / (12 * η) * (Real.log (Real.log N) / Real.log N) →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        ((q : ℝ) ≤ T ^ 3 →
          (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ d) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) *
            N ^ (2 * σ - 1) ≤ C * N * Real.log N ^ (-A) := by
  obtain ⟨C₁, N₁, hC₁, hN₁, hsmall⟩ := log_height_zero_sum_gcv A B hA hB
  refine ⟨max C₁ K, N₁, hC₁.trans_le (le_max_left _ _), hN₁, ?_⟩
  intro N hN q _ hq T σ hT hqT hlo hhi hstrip Z hZ hcount
  have hN1 : 1 < N := by linarith [hN₁.trans hN]
  have hN0 := zero_lt_one.trans hN1
  have hL := Real.log_pos hN1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT1 : 1 ≤ T := by linarith
  by_cases hrange : (q : ℝ) ≤ T ^ 3
  · have hprod : 1 ≤ (q : ℝ) * T := one_le_mul_of_one_le_of_one_le hq1 hT1
    have hlog : Real.log ((q : ℝ) * T) ≤ Real.log N := by
      apply Real.log_le_log (zero_lt_one.trans_le hprod)
      exact hqT.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
        (show 5 / 6 - η ≤ (1 : ℝ) by linarith)).trans_eq (Real.rpow_one _))
    have hE : 0 ≤ 12 * (1 - σ) / 5 := by linarith
    have hpow := Real.rpow_le_rpow (zero_le_one.trans hprod) hqT hE
    have hdec := Decomp88.density_exponent_decay N 1 (2 * η) (A + d) σ hN1
      one_pos (by positivity) (by convert hstrip using 1 <;> ring)
    have hdec' : N ^ (2 * σ - 1 + (5 / 6 - η) * (12 * (1 - σ) / 5)) ≤
        N * Real.log N ^ (-(A + d)) := by convert hdec using 2 <;> ring
    calc
      _ ≤ (K * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ d) *
          N ^ (2 * σ - 1) := mul_le_mul_of_nonneg_right (hcount hrange) (by positivity)
      _ ≤ (K * (N ^ (5 / 6 - η)) ^ (12 * (1 - σ) / 5) * Real.log N ^ d) *
          N ^ (2 * σ - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hK)
            (Real.rpow_le_rpow (Real.log_nonneg hprod) hlog hd)
            (Real.rpow_nonneg (Real.log_nonneg hprod) d) (by positivity)
      _ = (K * Real.log N ^ d) *
          N ^ (2 * σ - 1 + (5 / 6 - η) * (12 * (1 - σ) / 5)) := by
          rw [Real.rpow_add hN0, Real.rpow_mul hN0.le]; ring
      _ ≤ (K * Real.log N ^ d) * (N * Real.log N ^ (-(A + d))) :=
          mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ = K * N * Real.log N ^ (-A) := by
          have hh : Real.log N ^ d * Real.log N ^ (-(A + d)) = Real.log N ^ (-A) := by
            rw [← Real.rpow_add hL]; congr 1; ring
          rw [← hh]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hTP : T ≤ Real.log N ^ B :=
      (le_self_pow₀ hT1 (by norm_num : (3 : ℕ) ≠ 0)).trans ((le_of_not_ge hrange).trans hq)
    have hs := hsmall N hN q hq Z (by
      intro χ ρ hρ
      obtain ⟨hz, hl, hu, ht⟩ := hZ χ ρ hρ
      exact ⟨hz, hlo.trans hl, hu, ht.trans hTP⟩)
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * σ - 1) := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * ρ.re - 1) := by
          apply Finset.sum_le_sum
          intro χ _
          apply Finset.sum_le_sum
          intro ρ ha
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith [(hZ χ ρ ha).2.1]))
            (Nat.cast_nonneg _)
      _ ≤ C₁ * N * Real.log N ^ (-A) := hs
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- Page 485 equation 25 and page 487 after equation 31. At all heights
in the density argument, Jensen's count alone saves every logarithmic
power on the part of the zero sum with real part at most seven twelfths. -/
theorem left_strip_zero_sum_gcv (A η : ℝ) (hη : 0 < η) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q] (T : ℝ), 2 ≤ T → (q : ℝ) * T ≤ N ^ (5 / 6 - η) →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧
          1 / 2 ≤ ρ.re ∧ ρ.re ≤ 7 / 12 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * ρ.re - 1)) ≤
            C * N * Real.log N ^ (-A) := by
  obtain ⟨C, hC, hcount⟩ := Decomp582a.zero_order_total_bound
  obtain ⟨N₀, hN₀, hlog⟩ := Decomp582a.power_loss_exceeds_log_loss
    1 (1 - η) (A + 1) 1 (by linarith) zero_le_one
  refine ⟨C, N₀, hC, hN₀, ?_⟩
  intro N hN q _ T hT hqT Z hZ
  have hN1 : 1 < N := by linarith [hN₀.trans hN]
  have hN0 := zero_lt_one.trans hN1
  have hL := Real.log_pos hN1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hx : 1 ≤ (q : ℝ) * T := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
  have hlogT : Real.log ((q : ℝ) * T) ≤ Real.log N := by
    apply Real.log_le_log (zero_lt_one.trans_le hx)
    exact hqT.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
      (show 5 / 6 - η ≤ (1 : ℝ) by linarith)).trans_eq (Real.rpow_one _))
  have hc := hcount q T hT Z (by
    intro χ ρ hρ
    obtain ⟨hz, hl, hu, ht⟩ := hZ χ ρ hρ
    exact ⟨hz, hl, by linarith, ht⟩)
  have hbudget : N ^ (1 - η) * Real.log N ≤ N * Real.log N ^ (-A) := by
    have h := mul_le_mul_of_nonneg_right (hlog N hN).le (Real.rpow_nonneg hL.le (-A))
    rw [one_mul, Real.rpow_one, mul_assoc, ← Real.rpow_add hL,
      show A + 1 + -A = 1 by ring, Real.rpow_one] at h
    exact h
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (1 / 6 : ℝ) := by
      apply Finset.sum_le_sum
      intro χ _
      apply Finset.sum_le_sum
      intro ρ hρ
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1.le
        (by linarith [(hZ χ ρ hρ).2.2.1])) (Nat.cast_nonneg _)
    _ = (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) * N ^ (1 / 6 : ℝ) := by simp_rw [Finset.sum_mul]
    _ ≤ (C * (q : ℝ) * T * Real.log ((q : ℝ) * T)) * N ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (C * N ^ (5 / 6 - η) * Real.log N) * N ^ (1 / 6 : ℝ) := by
      rw [mul_assoc C (q : ℝ) T]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hqT hC.le) hlogT
        (Real.log_nonneg hx) (by positivity)
    _ = C * (N ^ (1 - η) * Real.log N) := by
      rw [show 1 - η = (5 / 6 - η) + 1 / 6 by ring, Real.rpow_add hN0]
      ring
    _ ≤ C * N * Real.log N ^ (-A) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbudget hC.le

/-- Perelli and Pintz 1993 page 48, equations 21 and 22. In every truncated
Gallagher window the error from inducing a character to level q is at most
the total von Mangoldt weight at the primes dividing q and their powers. -/
theorem window_changeLevel_bound_gcv {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (M L m : ℕ) (hM : 1 ≤ M) :
    ‖LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        DirichletCharacter.changeLevel hd χ (n : ZMod q)) (M + 1) L m -
      LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        χ (n : ZMod d)) (M + 1) L m‖ ≤ Real.log q / Real.log 2 * Real.log M := by
  classical
  let S := (range (M + 1)).filter (fun n => n ≤ m ∧ m < n + L)
  let f := fun n : ℕ => if Nat.Coprime n q then 0 else ArithmeticFunction.vonMangoldt n
  have hf (n : ℕ) : 0 ≤ f n := by
    dsimp [f]; split <;> positivity
  have hterm (n : ℕ) : ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        DirichletCharacter.changeLevel hd χ (n : ZMod q) -
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ f n := by
    by_cases hcop : Nat.Coprime n q
    · have he := χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hcop)
      simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at he
      rw [he, sub_self, norm_zero]
      exact hf n
    · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      rw [(DirichletCharacter.changeLevel hd χ).map_nonunit hnu]
      simp only [mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, f, ite_eq_right hcop]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (χ.norm_le_one (n : ZMod d))
  unfold LeanLab.PNTPort.Gallagher.win
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, f n := Finset.sum_le_sum fun n _ => hterm n
    _ ≤ ∑ n ∈ range (M + 1), f n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun n _ _ => hf n)
    _ = LeanLab.PNTPort.BV.psiBad (M : ℝ) q := by
      unfold LeanLab.PNTPort.BV.psiBad
      rw [Nat.floor_natCast, Finset.sum_filter]
      have hr : range (M + 1) = insert 0 (Icc 1 M) := by ext n; simp; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp [f, ite_not]
    _ ≤ _ := LeanLab.PNTPort.BV.psiBad_le (by exact_mod_cast hM)
      (Nat.pos_of_ne_zero (NeZero.ne q))

/-- Perelli page 485 equation 25 and the real part bins of Perelli and
Pintz 1992 page 366. Sum all zero weights above the half line with
a good character gap. At logarithmic moduli the cumulative density
bound is needed only when q is at most T cubed. CONDITIONAL ON that count
and the stated gap for the finite family. -/
theorem good_zero_sum_of_restricted_count_gcv (A B d η K : ℝ) (hA : 0 < A)
    (hB : 0 < B) (hd : 0 ≤ d) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log N ^ B →
      ∀ T : ℝ, 2 ≤ T → (q : ℝ) * T ≤ N ^ (5 / 6 - η) →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧
          ρ.re ≤ 1 - 5 * (A + 1 + d) / (12 * η) * (Real.log (Real.log N) / Real.log N)) →
        ((q : ℝ) ≤ T ^ 3 → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ d) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * ρ.re - 1)) ≤
            C * N * Real.log N ^ (-A) := by
  classical
  obtain ⟨C, NC, hC, hNC, hb⟩ :=
    density_term_of_restricted_count_gcv (A + 1) B d η K (by linarith) hB hd hη hK
  refine ⟨2 * Real.exp 2 * C, max NC (Real.exp 1), by positivity, hNC.trans (le_max_left _ _), ?_⟩
  intro N hN q _ hq T hT hqT Z hZ hc
  have hNC' := (le_max_left _ _).trans hN
  have hN1 : 1 < N := by linarith [hNC.trans hNC']
  have hN0 := zero_lt_one.trans hN1
  let L := Real.log N
  have hL1 : 1 ≤ L := by
    simpa [L] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hN)
  have hL0 := zero_lt_one.trans_le hL1
  let b := fun ρ : ℂ => ⌊(ρ.re - 1/2) * L⌋₊
  let S := fun k (χ : DirichletCharacter ℂ q) => (Z χ).filter (fun ρ => b ρ = k)
  let R := range (⌊L⌋₊ + 1)
  let m := fun (χ : DirichletCharacter ℂ q) (ρ : ℂ) => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let Y := C * N * L ^ (-(A + 1))
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hmap (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ Z χ) : b ρ ∈ R := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    have hu := (hZ χ ρ hρ).2.2.1
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : ρ.re - 1 / 2 ≤ 1) hL0.le]
  have hbin (k : ℕ) : (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S k χ, m χ ρ * N ^ (2 * ρ.re - 1)) ≤
      Real.exp 2 * Y := by
    let σ := 1 / 2 + (k : ℝ) / L
    have hσ : 1 / 2 ≤ σ := by exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hL0.le)
    have hinfo (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S k χ) :
        ρ ∈ Z χ ∧ σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 / L := by
      obtain ⟨hz, hk⟩ := Finset.mem_filter.mp hρ
      have hl := (hZ χ ρ hz).2.1
      have h1 := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hl) hL0.le)
      have h2 := Nat.lt_floor_add_one ((ρ.re - 1 / 2) * L)
      change ⌊(ρ.re - 1 / 2) * L⌋₊ = k at hk
      rw [hk] at h1 h2
      dsimp [σ]
      refine ⟨hz, ?_, ?_⟩
      · linarith [(div_le_iff₀ hL0).mpr h1]
      · have hi : ρ.re - 1 / 2 ≤ (k + 1 : ℝ) / L := (le_div_iff₀ hL0).mpr h2.le
        rw [add_div] at hi
        linarith
    by_cases hocc : ∃ χ : DirichletCharacter ℂ q, (S k χ).Nonempty
    · obtain ⟨χ₀, ρ₀, hp⟩ := hocc
      have hi := hinfo χ₀ ρ₀ hp
      have hz := hZ χ₀ ρ₀ hi.1
      have hu := hi.2.1.trans hz.2.2.1.le
      have hs := hb N hNC' q hq T σ hT hqT hσ hu (hi.2.1.trans hz.2.2.2.2) (S k) (by
        intro χ ρ hρ
        have hh := hinfo χ ρ hρ
        have hz' := hZ χ ρ hh.1
        exact ⟨hz'.1, hh.2.1, hz'.2.2.1, hz'.2.2.2.1⟩) (by
        intro hr
        refine le_trans (Finset.sum_le_sum (fun χ _ => ?_)) (hc hr σ hσ hu)
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ =>
          Finset.mem_filter.mpr ⟨(hinfo χ ρ hρ).1, (hinfo χ ρ hρ).2.1⟩) (fun _ _ _ => Nat.cast_nonneg _))
      have hpt (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S k χ) :
          N ^ (2 * ρ.re - 1) ≤ Real.exp 2 * N ^ (2 * σ - 1) := by
        rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hN0, ← Real.exp_add, Real.exp_le_exp]
        have hh := mul_le_mul_of_nonneg_left (hinfo χ ρ hρ).2.2 hL0.le
        have he : L * (σ + 1 / L) = L * σ + 1 := by field_simp
        rw [he] at hh
        change L * _ ≤ 2 + L * _
        linarith
      calc
        _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S k χ, m χ ρ * (Real.exp 2 * N ^ (2 * σ - 1)) :=
          Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum (fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hpt χ ρ hρ) (Nat.cast_nonneg _)))
        _ = Real.exp 2 * ((∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S k χ, m χ ρ) * N ^ (2 * σ - 1)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ _
          apply Finset.sum_congr rfl
          intro ρ _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    · have hempty (χ : DirichletCharacter ℂ q) : S k χ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun hh => hocc ⟨χ, hh⟩)
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
      exact mul_nonneg (Real.exp_pos _).le hY
  calc
    _ = ∑ k ∈ R, ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S k χ, m χ ρ * N ^ (2 * ρ.re - 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun χ _ =>
        (Finset.sum_fiberwise_of_maps_to (hmap χ) (fun ρ => m χ ρ * N ^ (2 * ρ.re - 1))).symm)
    _ ≤ ∑ _k ∈ R, Real.exp 2 * Y := Finset.sum_le_sum (fun k _ => hbin k)
    _ = (⌊L⌋₊ + 1 : ℝ) * (Real.exp 2 * Y) := by simp [R]
    _ ≤ (2 * L) * (Real.exp 2 * Y) := mul_le_mul_of_nonneg_right
      (by linarith [Nat.floor_le hL0.le]) (mul_nonneg (Real.exp_pos _).le hY)
    _ = _ := by
      have he : L * L ^ (-(A + 1)) = L ^ (-A) := by
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL0]
        congr 1
        ring
      dsimp only [Y]
      change _ = 2 * Real.exp 2 * C * N * L ^ (-A)
      rw [← he]; ring

/-- Perelli and Pintz 1993 page 48, equation 25. After the inverse square
height factor, the density powers on successive dyadic height bands decay
at least geometrically with ratio two to the minus four fifths. The real
part can be chosen separately on every band as in the supremum there. -/
theorem dyadic_density_tail_gcv (N q U A η : ℝ) (hN : 1 < N) (hq : 0 < q) (hU : 0 < U)
    (hη : 0 < η) (hcritical : q * U ≤ N ^ (5/6 - η)) (J : ℕ) (σ : ℕ → ℝ)
    (hσ : ∀ j ∈ range J, 1/2 ≤ σ j ∧ σ j ≤ 1 ∧
      σ j ≤ 1 - 5 * A / (12 * η) * (Real.log (Real.log N) / Real.log N)) :
    (∑ j ∈ range J, (N ^ (2 * σ j - 1) * (q * (U * 2 ^ j)) ^ (12 * (1 - σ j) / 5)) /
      ((2 : ℝ) ^ j) ^ 2) ≤ (1 - (2 : ℝ) ^ (-(4/5 : ℝ)))⁻¹ * (N * Real.log N ^ (-A)) := by
  let r := (2 : ℝ) ^ (-(4/5 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hN0 := zero_lt_one.trans hN
  have hterm (j : ℕ) (hj : j ∈ range J) :
      (N ^ (2 * σ j - 1) * (q * (U * 2 ^ j)) ^ (12 * (1 - σ j) / 5)) / ((2 : ℝ) ^ j) ^ 2 ≤
        r ^ j * (N * Real.log N ^ (-A)) := by
    let e := 12 * (1 - σ j) / 5
    obtain ⟨hs, hu, hgap⟩ := hσ j hj
    have he : 0 ≤ e := by dsimp [e]; linarith
    have hpower := Decomp88.density_exponent_decay N 1 (2 * η) A (σ j) hN one_pos
      (by positivity) (by convert hgap using 1; ring)
    have hdec : N ^ (2 * σ j - 1) * (q * U) ^ e ≤ N * Real.log N ^ (-A) := by
      calc
        _ ≤ N ^ (2 * σ j - 1) * (N ^ (5/6 - η)) ^ e := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hq.le hU.le) hcritical he) (by positivity)
        _ = N ^ (2 * σ j - 1 + (5/6 - η) * e) := by rw [Real.rpow_add hN0, Real.rpow_mul hN0.le]
        _ ≤ _ := by convert hpower using 2; dsimp [e]; ring
    have hz : 0 < (2 : ℝ) ^ j := by positivity
    have hscale : ((2 : ℝ) ^ j) ^ e / ((2 : ℝ) ^ j) ^ 2 ≤ r ^ j := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_sub hz,
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [e]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 12 * (1 - σ j) / 5 - (2:ℝ) ≤ -(4/5:ℝ)) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    change _ * (q * (U * 2 ^ j)) ^ e / _ ≤ _
    rw [← mul_assoc q U, Real.mul_rpow (mul_nonneg hq.le hU.le) hz.le]
    calc
      _ = (((2 : ℝ) ^ j) ^ e / ((2 : ℝ) ^ j) ^ 2) * (N ^ (2 * σ j - 1) * (q * U) ^ e) := by ring
      _ ≤ _ := mul_le_mul hscale hdec (by positivity) (pow_nonneg hr.le _)
  calc
    _ ≤ ∑ j ∈ range J, r ^ j * (N * Real.log N ^ (-A)) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ range J, r ^ j) * (N * Real.log N ^ (-A)) := (Finset.sum_mul ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN0.le (Real.rpow_nonneg (Real.log_nonneg hN.le) _))
      rw [← tsum_geometric_of_lt_one hr.le hr1]
      exact (summable_geometric_of_lt_one hr.le hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr.le j)

open LeanLab.PerelliPintz1992.Section6 in
/-- Perelli and Pintz 1992 pages 365 and 366, equations 31 to 33, used in
Perelli and Pintz 1993 page 48 equation 25 and Perelli 1996 page 485.
A unit interval multiplicity count for a finite family in the full open
strip bounds its squared normalized increments by a single height sum. -/
theorem relative_zero_window_mean_of_local_count_gcv {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ))
    (Z : Finset ℂ) {T N θ : ℝ} (_hT : 0 ≤ T) (hN : 0 < N) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (B : ℝ) (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im-τ| ≤ 1/2),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ B) :
    (1 / N) * (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z,
      (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
      40 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 2) := by
  classical
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let u := fun ρ : ℂ => ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let a := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℂ) * u ρ
  let w := fun ρ : ℂ => min θ (3 / ‖ρ‖) * N ^ (ρ.re - 1)
  let K := ⌈2 * T⌉₊
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hw (ρ : ℂ) : 0 ≤ w ρ := by dsimp [w]; exact mul_nonneg (le_min hθ (by positivity)) (by positivity)
  have hu (ρ : ℂ) (ha : ρ ∈ Z) : ‖u ρ‖ ≤ min θ (3 / ‖ρ‖) := by
    have hb := (hZ ρ ha).1
    exact zero_increment_min_bound hθ hθ' (hZ ρ ha).2.1.le
      (by intro he; rw [he, Complex.zero_re] at hb; linarith)
  have hB := (Finset.sum_nonneg (fun ρ _ => hm ρ)).trans (hunit 0)
  have hrow (ρ : ℂ) (ha : ρ ∈ Z) : (∑ z ∈ Z, m z / max 1 |ρ.im - z.im|) ≤
      4 * B * (1 + Real.log (K + 1 : ℝ)) := by
    simp_rw [abs_sub_comm ρ.im]
    apply zero_kernel_row_bound Z m (fun z => z.im) ρ.im B K (fun z _ => hm z) hB _ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ ha).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hpair := weighted_zero_pair_schur Z m w (fun z => z.im) _ (fun z _ => hm z) hrow
  have hp := finite_zero_mean_square_bound Z a hN (by
    intro ρ ha
    obtain ⟨hl, hu', _⟩ := hZ ρ ha
    exact ⟨by linarith, hu'.le⟩)
  have hterm (ρ : ℂ) (ha : ρ ∈ Z) : ‖a ρ‖ * N ^ (ρ.re - 1) ≤ m ρ * w ρ := by
    dsimp only [a, w, m]
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ ha) (hm _)) (by positivity)
  have hpair' : (∑ ρ ∈ Z, ∑ z ∈ Z, ‖a ρ‖ * ‖a z‖ * N ^ (ρ.re + z.re - 2) /
      max 1 |ρ.im - z.im|) ≤ 4 * B * (1 + Real.log (K + 1 : ℝ)) * ∑ ρ ∈ Z, m ρ * w ρ ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun ρ hρ => Finset.sum_le_sum (fun z hz => ?_))) hpair
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul (hterm ρ hρ) (hterm z hz) (by positivity) (mul_nonneg (hm _) (hw _))
    rw [show ρ.re + z.re - 2 = (ρ.re - 1) + (z.re - 1) by ring, Real.rpow_add hN]
    linarith only [h]
  have hid (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
      (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ) =
        a ρ * (x : ℂ) ^ (ρ - 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith) hx.le,
      Complex.cpow_sub _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one]
    dsimp [a, u]
    ring
  have hint : (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) =
      ∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z, a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp_rw [hid x (by linarith [hx.1])]
  have hw2 (ρ : ℂ) : m ρ * w ρ ^ 2 =
      m ρ * min θ (3 / ‖ρ‖) ^ 2 * N ^ (2 * ρ.re - 2) := by
    dsimp only [w]
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le, show (ρ.re - 1) * (2 : ℕ) = 2 * ρ.re - 2 by push_cast; ring]
    ring
  rw [hint]
  refine hp.trans ((mul_le_mul_of_nonneg_left hpair' (by norm_num : (0 : ℝ) ≤ 10)).trans_eq ?_)
  simp_rw [hw2]
  dsimp only [K, m]
  ring

open LeanLab.PerelliPintz1992.Section6 in
/-- Perelli and Pintz 1992 pages 365 and 366, equations 31 to 33, used in
Perelli and Pintz 1993 page 48 equation 25 and Perelli 1996 page 485.
The mean square of the normalized increments of any finite family of
character zeros is bounded by a single sum with the squared height cutoff. -/
theorem relative_zero_window_mean_gcv {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ))
    (Z : Finset ℂ) {T N θ : ℝ} (hT : 0 ≤ T) (hN : 0 < N) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hZ : ∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) :
    (1 / N) * (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z,
      (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
      40 * (Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (q : ℝ) * (T + 5) ^ 2) /
        Real.log (7 / 6)) * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 2) := by
  classical
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  let B := Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (q : ℝ) * (T + 5) ^ 2) / Real.log (7/6)
  have hm (ρ : ℂ) : 0 ≤ m ρ := Nat.cast_nonneg _
  have hs : Z ⊆ zeroTruncation χ (1/2) T := by
    intro ρ ha
    obtain ⟨hz, hb, hb', ht⟩ := hZ ρ ha
    exact (mem_zeroTruncation χ _ _ ρ).mpr ⟨⟨hb, by linarith, hb', ht⟩, hz⟩
  have hunit (τ : ℝ) : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), m ρ) ≤ B := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs)
      (fun ρ _ _ => hm ρ)).trans ?_
    exact zeroTruncation_unit_bound χ (le_refl _) hT τ
  exact relative_zero_window_mean_of_local_count_gcv χ Z hT hN hθ hθ' B (by
    intro ρ hρ
    obtain ⟨_, hl, hu, ht⟩ := hZ ρ hρ
    exact ⟨by linarith, hu, ht⟩) hunit

/-- Perelli and Pintz 1993 page 48 equation 25. For qT at most N
squared the summed relative zero window mean square costs at most
two log powers times the sum of squared increment weights. -/
theorem relative_window_le_zero_sum_gcv :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ q : ℕ+, ∀ T θ : ℝ,
      2 ≤ T → (q : ℝ) * T ≤ N ^ 2 → 0 ≤ θ → θ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ (q : ℕ), ∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
              H * Real.log N ^ 2 * ∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ Z χ,
                (analyticOrderNatAt χ.LFunction ρ : ℝ) * (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1) := by
  classical
  obtain ⟨A, hA, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let D := (A+1)*(2+Real.log 3)
  let E := 3 + Real.log 3
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; linarith
  refine ⟨40 * D * E, by positivity, ?_⟩
  intro N hN q T θ hT hp hθ hθ' Z hZ
  have hN0 := (Real.exp_pos 1).trans_le hN
  let L := Real.log N
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hN
  have hL := zero_lt_one.trans_le hL1
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast q.property
  have hTN : T ≤ N ^ 2 := (le_mul_of_one_le_left hT0.le hq1).trans hp
  have hunit (χ : DirichletCharacter ℂ (q : ℕ)) (τ : ℝ) :
      (∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im-τ| ≤ 1/2), (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ D*L := by
    let S := (Z χ).filter (fun ρ => |ρ.im-τ| ≤ 1/2)
    change ∑ ρ ∈ S, _ ≤ D*L
    rcases S.eq_empty_or_nonempty with hs | ⟨z, hz⟩
    · rw [hs, Finset.sum_empty]; positivity
    obtain ⟨hzmem, hzτ⟩ := Finset.mem_filter.mp hz
    have ht : |τ| ≤ T+1/2 := by
      have htri := abs_add_le (τ-z.im) z.im
      rw [sub_add_cancel, abs_sub_comm τ z.im] at htri
      linarith [(hZ χ z hzmem).2.2.2]
    have hkc := hcount (q : ℕ) χ τ S (by
      intro ρ hρ
      obtain ⟨hz, ht'⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hzero, hb, hb', _⟩ := hZ χ ρ hz
      exact ⟨hzero, hb, hb', by linarith⟩)
    change ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ _ at hkc
    have harg : (q : ℝ) * (|τ|+2) ≤ 3*N^2 := by
      calc
        _ ≤ (q : ℝ)*(3*T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3*((q : ℝ)*T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
    have hlog := Real.log_le_log (show 0 < (q : ℝ)*(|τ|+2) by positivity) harg
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hlog
    have hscale := le_mul_of_one_le_right hl3 hL1
    have hlog' : Real.log ((q : ℝ) * (|τ|+2)) ≤ (2+Real.log 3)*L := by
      dsimp only [L] at *; push_cast at hlog; linarith
    exact hkc.trans ((mul_le_mul_of_nonneg_left hlog' hA).trans (by
      dsimp only [D]; nlinarith only [mul_nonneg (show 0 ≤ 2+Real.log 3 by linarith) hL.le]))
  have hsecond : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ E * L := by
    have hh : (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * N ^ 2 := by
      have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * T)
      linarith
    have hl := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (x := 3) (by norm_num) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hl
    have hscale := le_mul_of_one_le_right hl3 hL1
    dsimp [E, L] at *
    linarith
  let Iχ := fun χ : DirichletCharacter ℂ (q : ℕ) => ∫ x : ℝ in N/2..3*N, ‖∑ ρ ∈ Z χ,
    (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2
  let W := fun (χ : DirichletCharacter ℂ (q : ℕ)) (ρ : ℂ) =>
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * (min θ (3 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)
  have hper (χ : DirichletCharacter ℂ (q : ℕ)) :
      Iχ χ ≤ (40 * D * E * L ^ 2) * ∑ ρ ∈ Z χ, W χ ρ := by
    have hr := relative_zero_window_mean_of_local_count_gcv χ (Z χ) hT0.le hN0 hθ hθ' (D*L)
      (fun ρ hρ => (hZ χ ρ hρ).2) (hunit χ)
    have hfac := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 40*(D*L) by positivity)
    change 1 / N * Iχ χ ≤ _ at hr
    have hstep := hr.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
    rw [one_div, ← div_eq_inv_mul] at hstep
    have hh := (div_le_iff₀ hN0).mp hstep
    refine hh.trans ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    have hpow : N ^ (2 * ρ.re - 2) * N = N ^ (2 * ρ.re - 1) := by
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    dsimp only [W]
    rw [← hpow]
    ring_nf
    exact le_rfl
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ (q : ℕ), (40 * D * E * L ^ 2) * ∑ ρ ∈ Z χ, W χ ρ :=
      Finset.sum_le_sum (fun χ _ => hper χ)
    _ = _ := (Finset.mul_sum ..).symm

/-- Perelli page 485 and Perelli and Pintz 1993 page 48, the first zero
term in equation 25. On a dyadic interval the normalized relative zero
increments up to the critical height have an arbitrary logarithmic saving.
CONDITIONAL ON the restricted cumulative count and the good zero gap. -/
theorem good_relative_window_mean_gcv (A B d η K : ℝ) (hA : 0 < A)
    (hB : 0 < B) (hd : 0 ≤ d) (hη : 0 < η) (hK : 0 ≤ K) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ q : ℕ+, (q : ℝ) ≤ Real.log N ^ B →
      ∀ T θ : ℝ, 2 ≤ T → (q : ℝ) * T ≤ N ^ (5 / 6 - η) → 0 ≤ θ → θ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧
          ρ.re ≤ 1 - 5 * (A + 3 + d) / (12 * η) * (Real.log (Real.log N) / Real.log N)) →
        ((q : ℝ) ≤ T ^ 3 → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ d) →
        (∑ χ : DirichletCharacter ℂ (q : ℕ), ∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((1 + θ) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
              C * θ ^ 2 * N * Real.log N ^ (-A) := by
  classical
  obtain ⟨H, hH, hwindow⟩ := relative_window_le_zero_sum_gcv
  obtain ⟨C, N₀, hC, hN₀, hsum⟩ := good_zero_sum_of_restricted_count_gcv (A + 2) B d η K
    (by linarith) hB hd hη hK
  refine ⟨H*C, max N₀ (Real.exp 1), mul_pos hH hC, hN₀.trans (le_max_left _ _), ?_⟩
  intro N hN q hq T θ hT hqT hθ hθ' Z hZ hc
  have hn := (le_max_left _ _).trans hN
  have he := (le_max_right _ _).trans hN
  have hN1 : 1 < N := by linarith [hN₀.trans hn]
  have hL := Real.log_pos hN1
  have hqT' := hqT.trans (Real.rpow_le_rpow_of_exponent_le hN1.le
    (by linarith : 5/6 - η ≤ (2:ℝ)))
  rw [Real.rpow_two] at hqT'
  have hupper := hwindow N he q T θ hT hqT' hθ hθ' Z (by
    intro χ ρ hρ
    obtain ⟨hz, hl, hu, ht, _⟩ := hZ χ ρ hρ
    exact ⟨hz, by linarith, hu, ht⟩)
  have hzero := hsum N hn q hq T hT hqT Z (by
    intro χ ρ hρ
    simpa only [show A + 2 + 1 = A + 3 by ring] using hZ χ ρ hρ) hc
  refine hupper.trans ?_
  calc
    _ ≤ H * Real.log N ^ 2 * (θ ^ 2 *
        ∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℝ) * N ^ (2 * ρ.re - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro χ _
      apply Finset.sum_le_sum
      intro ρ _
      have hweight := pow_le_pow_left₀ (le_min hθ (by positivity : 0 ≤ 3 / ‖ρ‖))
        (min_le_left θ (3 / ‖ρ‖)) 2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight
          (Nat.cast_nonneg (analyticOrderNatAt χ.LFunction ρ) (α := ℝ)))
            (Real.rpow_nonneg (lt_trans zero_lt_one hN1).le (2 * ρ.re - 1))
    _ ≤ H * Real.log N ^ 2 * (θ ^ 2 * (C * N * Real.log N ^ (-(A+2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzero (sq_nonneg θ)) (by positivity)
    _ = _ := by
      have heq : Real.log N ^ 2 * Real.log N ^ (-(A+2)) = Real.log N ^ (-A) := by
        rw [← Real.rpow_natCast (Real.log N) 2, ← Real.rpow_add hL]
        norm_num
      rw [← heq]; ring

/-- Perelli and Pintz 1993 page 48, equation 22, used on Perelli 1996
page 485. Subtract the sharp integer explicit formula at both ends of
a Gallagher window. The low reciprocal terms cancel for the same height.
This form covers primitive nonprincipal characters and integer endpoints. -/
theorem primitive_window_formula_gcv :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T) ∧
      ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ‖LeanLab.PNTPort.Gallagher.win (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) *
          χ (m : ZMod q)) (b + 1) (b - a) b + ∑ ρ ∈ Z,
            (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) := by
  classical
  obtain ⟨D, hD, hformula⟩ := LeanLab.BhowmikGrimmelt2026.davenport_integer_formula592
  refine ⟨2 * D + 1, by linarith, ?_⟩
  intro q _ χ hprim hχ T hT
  have hfin : {ρ : ℂ | χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
    refine (LeanLab.PNTPort.ExplicitPsi1.CharRect1122.charZeros_rect_finite χ hχ 1 T).subset ?_
    rintro ρ ⟨hz, hl, hu, ht⟩
    refine ⟨Complex.mem_reProdIm.mpr ⟨?_, ?_⟩, hz⟩
    · show ρ.re ∈ Set.uIcc (-1 / 2 : ℝ) 1
      rw [Set.uIcc_of_le (by norm_num)]
      exact ⟨by linarith, hu.le⟩
    · show ρ.im ∈ Set.uIcc (-T) T
      rw [Set.uIcc_of_le (by linarith)]
      exact abs_le.mp ht
  let S := hfin.toFinset
  have hS (ρ : ℂ) : ρ ∈ S ↔ χ.LFunction ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := Set.Finite.mem_toFinset _
  let Z := S.filter (fun ρ => |ρ.im| < T)
  refine ⟨Z, ?_, ?_⟩
  · intro ρ
    simp only [Z, Finset.mem_filter, hS]
    constructor
    · rintro ⟨⟨hz, hl, hu, _⟩, ht⟩
      exact ⟨hz, hl, hu, ht⟩
    · rintro ⟨hz, hl, hu, ht⟩
      exact ⟨⟨hz, hl, hu, ht.le⟩, ht⟩
  intro a b ha hab
  let f := fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)
  let P := fun n : ℕ => ∑ m ∈ Finset.range (n + 1), f m
  let M := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℂ)
  let U := fun n : ℕ => ∑ ρ ∈ Z, M ρ * (n : ℂ) ^ ρ / ρ
  let V := ∑ ρ ∈ S.filter (fun ρ => |ρ.im| < 1), M ρ / ρ
  let E := fun n : ℕ => (n : ℝ) / T * Real.log ((q : ℝ) * n * T) ^ 2 + Real.log q + Real.log n
  have herr (n : ℕ) (hn : 2 ≤ n) : ‖P n + U n - V‖ ≤ D * E n :=
    hformula q χ hprim hχ T hT S hS n hn
  have hwin : LeanLab.PNTPort.Gallagher.win f (b + 1) (b - a) b = P b - P a := by
    unfold LeanLab.PNTPort.Gallagher.win
    have hset : (Finset.range (b + 1)).filter (fun n => n ≤ b ∧ b < n + (b - a)) =
        Finset.Ico (a + 1) (b + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sub f (by omega)]
  have hsum : (∑ ρ ∈ Z, M ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) = U b - U a := by
    rw [show U b - U a = ∑ ρ ∈ Z, (M ρ * (b : ℂ) ^ ρ / ρ - M ρ * (a : ℂ) ^ ρ / ρ) by
      simp only [U, Finset.sum_sub_distrib]]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hx : 1 ≤ (q : ℝ) * a * T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hq1 ha1) hT1
  have hxy : (q : ℝ) * a * T ≤ (q : ℝ) * b * T := by gcongr
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hxy
  have hE : E a ≤ E b := by
    unfold E
    have hqlog := Real.log_nonneg hx
    gcongr
  have hb0 : 0 ≤ E b := by
    unfold E
    positivity [Real.log_nonneg hq1, Real.log_nonneg (ha1.trans hab')]
  change ‖LeanLab.PNTPort.Gallagher.win f (b + 1) (b - a) b +
    ∑ ρ ∈ Z, M ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ (2 * D + 1) * E b
  rw [hwin, hsum, show P b - P a + (U b - U a) = (P b + U b - V) - (P a + U a - V) by abel]
  calc
    _ ≤ ‖P b + U b - V‖ + ‖P a + U a - V‖ := norm_sub_le _ _
    _ ≤ D * E b + D * E a := add_le_add (herr b (ha.trans hab)) (herr a ha)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE hD]

/-- Perelli and Pintz 1993 page 48, equation 22, used at Perelli page 485.
The sharp integer window formula for every nonprincipal character. Zeros
and their multiplicities belong to the character at its stated level.
The additional log product pays for the primes lost through induction. -/
theorem nonprincipal_window_formula_gcv :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T) ∧
      ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ‖LeanLab.PNTPort.Gallagher.win (fun m => (ArithmeticFunction.vonMangoldt m : ℂ) *
          χ (m : ZMod q)) (b + 1) (b - a) b + ∑ ρ ∈ Z,
            (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
          C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) +
            Real.log q / Real.log 2 * Real.log b := by
  classical
  obtain ⟨C, hC, hform⟩ := primitive_window_formula_gcv
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ T hT
  let r := χ.conductor
  let ψ := χ.primitiveCharacter
  have hq0 := NeZero.pos q
  have hr0 : 0 < r := Nat.pos_of_ne_zero χ.conductor_ne_zero
  letI : NeZero r := ⟨hr0.ne'⟩
  have hd : r ∣ q := χ.conductor_dvd_level
  have heq : DirichletCharacter.changeLevel hd ψ = χ := χ.changeLevel_primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro he
    rw [he, DirichletCharacter.changeLevel_one] at heq
    exact hχ heq.symm
  obtain ⟨Z, hZ, hwin⟩ := hform r ψ χ.primitiveCharacter_isPrimitive hψ T hT
  have hzero (ρ : ℂ) (hβ : 0 < ρ.re) : χ.LFunction ρ = 0 ↔ ψ.LFunction ρ = 0 := by
    have hfun := DirichletCharacter.LFunction_changeLevel hd ψ (s := ρ) (Or.inl hψ)
    rw [heq] at hfun
    rw [hfun, mul_eq_zero]
    have hp : (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-ρ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact LeanLab.PerelliPintz1992.Section6.euler_factor_ne_zero
        (q := ⟨r, hr0⟩) ψ (Nat.prime_of_mem_primeFactors hp) hβ
    simp [hp]
  refine ⟨Z, ?_, ?_⟩
  · intro ρ
    rw [hZ]
    constructor
    · rintro ⟨hz, hb, hu, ht⟩
      exact ⟨(hzero ρ hb).mpr hz, hb, hu, ht⟩
    · rintro ⟨hz, hb, hu, ht⟩
      exact ⟨(hzero ρ hb).mp hz, hb, hu, ht⟩
  intro a b ha hab
  have hb : 1 ≤ b := by omega
  let S := fun (d : ℕ) (ξ : DirichletCharacter ℂ d) =>
    LeanLab.PNTPort.Gallagher.win (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ξ (n : ZMod d))
      (b + 1) (b - a) b
  let V := fun (d : ℕ) [NeZero d] (ξ : DirichletCharacter ℂ d) => ∑ ρ ∈ Z,
    (analyticOrderNatAt ξ.LFunction ρ : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ
  have he : V q χ = V r ψ := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨_, hl, hu, _⟩ := (hZ ρ).mp hρ
    have ho := LeanLab.PerelliPintz1992.Section6.analyticOrderAt_changeLevel
      (r := ⟨r, hr0⟩) (q := ⟨q, hq0⟩) hd ψ hl hu
    change analyticOrderAt (DirichletCharacter.changeLevel hd ψ).LFunction ρ = _ at ho
    rw [heq] at ho
    exact congrArg (fun n : ℕ => (n : ℂ) * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) (congrArg ENat.toNat ho)
  have hdiff : ‖S q χ - S r ψ‖ ≤ Real.log q / Real.log 2 * Real.log b := by
    simpa only [S, heq] using window_changeLevel_bound_gcv hd ψ b (b-a) b hb
  have hrq : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 hd
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hT1 : 1 ≤ T := by linarith
  have hx := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr1 hb1) hT1
  have hl := Real.log_le_log (zero_lt_one.trans_le hx)
    (show (r : ℝ) * b * T ≤ (q : ℝ) * b * T by gcongr)
  have hl' := Real.log_le_log (zero_lt_one.trans_le hr1) hrq
  have hmaj : C * ((b : ℝ) / T * Real.log ((r : ℝ) * b * T) ^ 2 + Real.log r + Real.log b) ≤
      C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * T) ^ 2 + Real.log q + Real.log b) := by
    have hlog0 := Real.log_nonneg hx
    gcongr
  change ‖S q χ + V q χ‖ ≤ _
  rw [he, show S q χ + V r ψ = (S r ψ + V r ψ) + (S q χ - S r ψ) by abel]
  exact (norm_add_le _ _).trans (add_le_add ((hwin a b ha hab).trans hmaj) hdiff)

/-- Perelli and Pintz 1993 page 48 below equation 25. A cumulative density
bound on the dyadic heights above U controls the entire sum with squared
increment coefficients. The constants are uniform in the finite family. -/
theorem height_weighted_count_gcv {ι : Type*} (S : Finset ι) (m w t : ι → ℝ) (U C e : ℝ)
    (hU : 0 < U) (hC : 0 ≤ C) (he : e ≤ 6/5) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1 ∧ |t i| * w i ≤ U)
    (hcount : ∀ j : ℕ, (∑ i ∈ S.filter (fun i => |t i| ≤ U * 2 ^ j), m i) ≤
      C * ((2 : ℝ) ^ j) ^ e) :
    (∑ i ∈ S, m i * w i ^ 2) ≤ 4 * C * (1 - (2 : ℝ) ^ (-(4/5 : ℝ)))⁻¹ := by
  classical
  let x := fun i => max 1 (|t i| / U)
  have hx (i : ι) := exists_nat_pow_near (le_max_left 1 (|t i| / U)) (by norm_num : (1 : ℝ) < 2)
  choose k hk using hx
  let r := (2 : ℝ) ^ (-(4/5 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hbin (j : ℕ) : (∑ i ∈ S.filter (fun i => k i = j), m i * w i ^ 2) ≤ (4 * C) * r ^ j := by
    let F := S.filter (fun i => k i = j)
    have hinfo (i : ι) (hi : i ∈ F) : i ∈ S ∧ (2:ℝ) ^ j ≤ x i ∧ x i < 2 ^ (j + 1) := by
      obtain ⟨hS, hj⟩ := Finset.mem_filter.mp hi
      exact ⟨hS, hj ▸ hk i⟩
    have hsub : F ⊆ S.filter (fun i => |t i| ≤ U * 2 ^ (j+1)) := by
      intro i hi
      obtain ⟨hS, _, hu⟩ := hinfo i hi
      refine Finset.mem_filter.mpr ⟨hS, ?_⟩
      have hh := (div_le_iff₀ hU).mp ((le_max_right _ _).trans hu.le)
      linarith
    have hpt (i : ι) (hi : i ∈ F) : w i ≤ ((2:ℝ) ^ j)⁻¹ := by
      obtain ⟨hS, hl, _⟩ := hinfo i hi
      obtain ⟨hw0, hw1, hwt⟩ := hw i hS
      have hmax : x i * w i ≤ 1 := by
        dsimp only [x]
        rw [max_mul_of_nonneg _ _ hw0]
        apply max_le
        · simpa using hw1
        · rw [div_mul_eq_mul_div, div_le_one hU]; exact hwt
      rw [← one_div, le_div_iff₀ (by positivity)]
      simpa only [mul_comm (w i)] using (mul_le_mul_of_nonneg_right hl hw0).trans hmax
    have hscale : ((2 : ℝ) ^ j) ^ e * (((2 : ℝ) ^ j)⁻¹) ^ 2 ≤ r ^ j := by
      rw [inv_pow, ← div_eq_mul_inv, ← Real.rpow_natCast ((2:ℝ) ^ j) 2, ← Real.rpow_sub (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : e - (2:ℝ) ≤ -(4/5:ℝ)) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    have h2 : (2:ℝ) ^ e ≤ 4 := by
      convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : e ≤ 2) using 1
      norm_num
    calc
      _ ≤ ∑ i ∈ F, m i * (((2:ℝ) ^ j)⁻¹) ^ 2 := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw i (hinfo i hi).1).1 (hpt i hi) 2) (hm i (hinfo i hi).1))
      _ = (∑ i ∈ F, m i) * (((2:ℝ) ^ j)⁻¹) ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ (C * ((2:ℝ) ^ (j + 1)) ^ e) * (((2:ℝ) ^ j)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hm i (Finset.mem_filter.mp hi).1)).trans
          (hcount (j+1))) (by positivity)
      _ = (C * (2:ℝ)^e) * (((2:ℝ)^j)^e * (((2:ℝ)^j)⁻¹)^2) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ _ := by
        apply mul_le_mul _ hscale (by positivity) (by positivity)
        simpa only [mul_comm 4 C] using mul_le_mul_of_nonneg_left h2 hC
  calc
    _ = ∑ j ∈ S.image k, ∑ i ∈ S.filter (fun i => k i = j), m i * w i ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) _).symm
    _ ≤ ∑ j ∈ S.image k, (4 * C) * r ^ j := Finset.sum_le_sum (fun j _ => hbin j)
    _ = 4 * C * ∑ j ∈ S.image k, r ^ j := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one hr.le hr1]
      exact (summable_geometric_of_lt_one hr.le hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr.le j)

/-- Perelli and Pintz 1993 page 48 equation 25, used on Perelli pages
485 and 487. The full squared height weight costs only the density at
the critical height. The zero family can extend to any T with qT at
most N squared. CONDITIONAL ON the good gap and the cumulative density
estimate restricted to heights between U and T with q at most V cubed. -/
theorem zero_sum_all_bands_gcv (A d η K : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 5/6) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ) [NeZero q] (U T : ℝ),
      2 ≤ U → U ≤ T → (q : ℝ) ≤ U ^ 3 → (q : ℝ) * U ≤ N ^ (5/6 - η) →
      (q : ℝ) * T ≤ N ^ 2 → ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → 1/2 ≤ ρ.re ∧ |ρ.im| ≤ T ∧
          ρ.re ≤ 1 - 5 * (A + d + 1) / (12 * η) * (Real.log (Real.log N) / Real.log N)) →
        (∀ V : ℝ, U ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * V) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * V) ^ d) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (min 1 (U / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)) ≤ C * N * Real.log N ^ (-A) := by
  classical
  let r := (2 : ℝ) ^ (-(4/5 : ℝ))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let P := 4 * K * (2 : ℝ) ^ d * (1 - r)⁻¹
  have hP : 0 ≤ P := by dsimp only [P]; positivity [sub_pos.mpr hr1]
  refine ⟨2 * P * Real.exp 1 + 1, by positivity, ?_⟩
  intro N hN q _ U T hU hUT hqU hc hqT Z hZ hcount
  let L := Real.log N
  have hN0 := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hN
  have hL := zero_lt_one.trans_le hL1
  have hlog := Real.log_nonneg hL1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 := zero_lt_one.trans_le hq1
  have hU0 : 0 < U := by linarith
  let p := 6 * η / 5
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  let g := (A + d + 1) / p * Real.log L
  have hg : 0 ≤ g := by dsimp [g]; positivity
  let I := (χ : DirichletCharacter ℂ q) × ℂ
  let S : Finset I := Finset.univ.sigma Z
  let m := fun i : I => (analyticOrderNatAt i.1.LFunction i.2 : ℝ)
  let v := fun i : I => min 1 (U / ‖i.2‖)
  let x := fun i : I => 2 * (1 - i.2.re) * L
  have hmem {i : I} (hi : i ∈ S) := (Finset.mem_sigma.mp hi).2
  have hx (i : I) (hi : i ∈ S) : g ≤ x i ∧ x i ≤ L := by
    obtain ⟨hb, _, hgap⟩ := hZ _ _ (hmem hi)
    have he : 5 * (A + d + 1) / (12 * η) * (Real.log L / L) =
        g / (2 * L) := by dsimp only [g, p]; field_simp; ring
    change _ ≤ 1 - 5 * (A + d + 1) / (12 * η) * (Real.log L / L) at hgap
    rw [he] at hgap
    have hh : g ≤ (1 - i.2.re) * (2 * L) := (div_le_iff₀ (by positivity)).mp (by linarith)
    dsimp [x]; constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb) hL.le]
  have hD (t : ℝ) (ht : 0 ≤ t) :
      (∑ i ∈ S.filter (fun i => x i ≤ t), m i * v i ^ 2) ≤
        (P * L ^ d) * Real.exp ((1 - p) * t) := by
    let σ := max (1/2) (1 - t / (2 * L))
    let e := 12 * (1 - σ) / 5
    have hσ := le_max_left (1/2 : ℝ) (1 - t / (2 * L))
    have hσ1 : σ ≤ 1 := max_le (by norm_num) (by linarith [div_nonneg ht (by positivity : 0 ≤ 2 * L)])
    have he : 0 ≤ e := by dsimp [e]; linarith
    have hemax : e ≤ 6/5 := by dsimp [e, σ] at *; linarith
    have hτ : (1 - σ) * (2 * L) ≤ t := (le_div_iff₀ (by positivity)).mp
      (by dsimp [σ]; linarith [le_max_right (1/2 : ℝ) (1 - t / (2 * L))])
    have hcritical : ((q : ℝ) * U) ^ e ≤ Real.exp ((1-p)*t) := by
      refine (Real.rpow_le_rpow (mul_nonneg hq0.le hU0.le) hc he).trans ?_
      rw [← Real.rpow_mul hN0.le, Real.rpow_def_of_pos hN0, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hτ (sub_nonneg.mpr hp1)
      dsimp only [e, p] at *
      change L * _ ≤ _
      linarith only [h]
    let R := S.filter (fun i => x i ≤ t)
    have hb (i : I) (hi : i ∈ R) : σ ≤ i.2.re := by
      obtain ⟨his, hxt⟩ := Finset.mem_filter.mp hi
      refine max_le (hZ _ _ (hmem his)).1 ?_
      have hle : 1 - i.2.re ≤ t / (2 * L) := (le_div_iff₀ (by positivity)).mpr (by
        dsimp only [x] at hxt; linarith)
      linarith
    have hw (i : I) (_hi : i ∈ R) : 0 ≤ v i ∧ v i ≤ 1 ∧ |i.2.im| * v i ≤ U := by
      have hn : 0 ≤ v i := le_min zero_le_one (div_nonneg hU0.le (norm_nonneg _))
      refine ⟨hn, min_le_left _ _, ?_⟩
      by_cases hz : i.2 = 0
      · simp [hz, hU0.le]
      · have hnn := norm_pos_iff.mpr hz
        have h := (le_div_iff₀ hnn).mp (min_le_right (1:ℝ) (U / ‖i.2‖))
        exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) hn).trans (by simpa [v, mul_comm] using h)
    let D := K * (2*L)^d * Real.exp ((1-p)*t)
    have hg' := height_weighted_count_gcv R m v (fun i => i.2.im) U D e hU0
      (by dsimp [D]; positivity) hemax (fun i _ => Nat.cast_nonneg _) hw (by
      intro j
      let V := min T (U * 2^j)
      have hV : U ≤ V := le_min hUT (le_mul_of_one_le_right hU0.le (one_le_pow₀ (by norm_num)))
      have hVT : V ≤ T := min_le_left _ _
      have hV0 := hU0.trans_le hV
      let Bχ := fun χ : DirichletCharacter ℂ q => (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V)
      have hsub : R.filter (fun i => |i.2.im| ≤ U * 2^j) ⊆ Finset.univ.sigma Bχ := by
        intro i hi
        obtain ⟨hiR, htj⟩ := Finset.mem_filter.mp hi
        have hiS := (Finset.mem_filter.mp hiR).1
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨hmem hiS, hb i hiR, le_min (hZ _ _ (hmem hiS)).2.1 htj⟩⟩
      have hcnt := hcount V hV hVT (hqU.trans (pow_le_pow_left₀ hU0.le hV 3)) σ hσ hσ1
      have hqV1 := one_le_mul_of_one_le_of_one_le hq1 (by linarith : 1 ≤ V)
      have hlogV : Real.log ((q : ℝ) * V) ≤ 2 * L := by
        have hqv := (mul_le_mul_of_nonneg_left hVT hq0.le).trans hqT
        simpa [Real.log_pow, L] using Real.log_le_log (zero_lt_one.trans_le hqV1) hqv
      have hpow := Real.rpow_le_rpow (zero_le_one.trans hqV1)
        (mul_le_mul_of_nonneg_left (min_le_right T (U * 2^j)) hq0.le) he
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hq0.le hU0.le) (by positivity : 0 ≤ (2:ℝ)^j)] at hpow
      calc
        _ ≤ ∑ i ∈ Finset.univ.sigma Bχ, m i := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ K * ((q : ℝ)*V)^e * Real.log ((q : ℝ)*V)^d := by rw [Finset.sum_sigma]; exact hcnt
        _ ≤ K * (Real.exp ((1-p)*t) * ((2:ℝ)^j)^e) * (2*L)^d :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_right hcritical
            (by positivity))) hK) (Real.rpow_le_rpow (Real.log_nonneg hqV1) hlogV hd)
            (Real.rpow_nonneg (Real.log_nonneg hqV1) _) (by positivity)
        _ = D * ((2:ℝ)^j)^e := by dsimp only [D]; ring)
    refine hg'.trans_eq ?_
    dsimp only [P, D, r]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL.le]
    ring
  have htotal := LeanLab.KumchevLiu2007.Split1122A12Corr.weighted_zero_density_sum S x (fun i => m i * v i^2)
    hg hL.le (mul_nonneg hP (Real.rpow_nonneg hL.le _)) hp.le
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hx hD
  have hexp : Real.exp (1 - p * g) = Real.exp 1 * L ^ (-(A+d+1)) := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
    congr 1
    dsimp only [g]
    field_simp
    ring
  rw [hexp] at htotal
  have hpow (i : I) : N ^ (2 * i.2.re - 1) = N * Real.exp (-x i) := by
    nth_rw 2 [← Real.exp_log hN0]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    congr 1; dsimp [x,L]; ring
  have he : L * L ^ d * L ^ (-(A+d+1)) = L ^ (-A) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1; ring
  calc
    _ = ∑ i ∈ S, m i * v i ^ 2 * N ^ (2 * i.2.re - 1) :=
      (Finset.sum_sigma Finset.univ Z (fun i => m i * v i^2 * N ^ (2*i.2.re-1))).symm
    _ = N * ∑ i ∈ S, m i * v i ^ 2 * Real.exp (-x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hpow]; ring)
    _ ≤ N * ((L + 1) * (P * L ^ d) * (Real.exp 1 * L ^ (-(A+d+1)))) :=
      mul_le_mul_of_nonneg_left htotal hN0.le
    _ ≤ N * ((2*L) * (P * L ^ d) * (Real.exp 1 * L ^ (-(A+d+1)))) := by gcongr; linarith
    _ = (2 * P * Real.exp 1) * N * L ^ (-A) := by rw [← he]; ring
    _ ≤ _ := by gcongr; linarith

/-- Perelli and Pintz 1992 page 366, the restriction to the right half
of the strip before equation 33. Reflection sends a left zero to the
inverse character with the same order. The inverse height costs at most
two and the squared weight at most four. -/
theorem weighted_zero_sum_le_right_half_gcv {q : ℕ} [NeZero q] {N U : ℝ}
    (hN : 1 ≤ N) (hU : 2 ≤ U) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hstrip : ∀ χ ρ, ρ ∈ Z χ → 0 < ρ.re ∧ ρ.re < 1)
    (hmirror : ∀ χ ρ, ρ ∈ Z χ → ρ.re < 1/2 → 1-ρ ∈ Z χ⁻¹) :
    (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (min 1 (U/‖ρ‖))^2 * N^(2*ρ.re-1)) ≤
      5 * ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (Z χ).filter (fun ρ => 1/2 ≤ ρ.re),
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * (min 1 (U/‖ρ‖))^2 * N^(2*ρ.re-1) := by
  classical
  let W (χ : DirichletCharacter ℂ q) (ρ : ℂ) :=
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * (min 1 (U/‖ρ‖))^2 * N^(2*ρ.re-1)
  let R := fun χ : DirichletCharacter ℂ q => (Z χ).filter (fun ρ => 1/2 ≤ ρ.re)
  let L := fun χ : DirichletCharacter ℂ q => (Z χ).filter (fun ρ => ¬ 1/2 ≤ ρ.re)
  let g := fun ρ : ℂ => 1-ρ
  have hg : Function.Injective g := fun a b he => sub_right_inj.mp he
  have hU0 : 0 < U := by linarith
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hW χ ρ : 0 ≤ W χ ρ := by dsimp only [W]; positivity
  have href χ ρ (hz : ρ ∈ L χ) : g ρ ∈ R χ⁻¹ := by
    obtain ⟨hz, hβ⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hmirror χ ρ hz (lt_of_not_ge hβ), by
      change 1/2 ≤ (1-ρ).re
      rw [Complex.sub_re, Complex.one_re]
      linarith⟩
  have hterm χ ρ (hz : ρ ∈ L χ) : W χ ρ ≤ 4 * W χ⁻¹ (g ρ) := by
    obtain ⟨hmem, hβ⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0, h1⟩ := hstrip χ ρ hmem
    have hm := LeanLab.BhowmikGrimmelt2026.character_mult_reflection508 χ h0 h1
    change analyticOrderNatAt (χ⁻¹).LFunction (g ρ) = analyticOrderNatAt χ.LFunction ρ at hm
    have hgr : (g ρ).re = 1-ρ.re := by simp [g]
    have hgn : ‖g ρ‖ ≤ 1+‖ρ‖ := by simpa [g] using norm_sub_le (1:ℂ) ρ
    have hgpos : 0 < ‖g ρ‖ := norm_pos_iff.mpr (by
      intro he; rw [he, Complex.zero_re] at hgr; linarith)
    have hw : min 1 (U/‖ρ‖) ≤ 2 * min 1 (U/‖g ρ‖) := by
      rcases le_total 1 (U/‖g ρ‖) with hl | hl
      · rw [min_eq_left hl]; linarith [min_le_left (1:ℝ) (U/‖ρ‖)]
      · rw [min_eq_right hl]
        have hb := (div_le_one hgpos).mp hl
        have hr : 0 < ‖ρ‖ := by linarith
        refine (min_le_right _ _).trans ?_
        rw [← mul_div_assoc, div_le_div_iff₀ hr hgpos]
        nlinarith only [mul_le_mul_of_nonneg_left (show ‖g ρ‖ ≤ 2*‖ρ‖ by linarith) hU0.le]
    have hw2 := pow_le_pow_left₀ (le_min zero_le_one (by positivity)) hw 2
    have hp := Real.rpow_le_rpow_of_exponent_le hN (show 2*ρ.re-1 ≤ 2*(g ρ).re-1 by rw [hgr]; linarith)
    dsimp only [W]
    rw [hm]
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hw2
      (Nat.cast_nonneg (analyticOrderNatAt χ.LFunction ρ) (α := ℝ))) hp
        (Real.rpow_nonneg hn.le _) (by positivity)
    convert hprod using 1; ring
  have hper χ : ∑ ρ ∈ Z χ, W χ ρ ≤ (∑ ρ ∈ R χ, W χ ρ) +
      4 * ∑ ρ ∈ R χ⁻¹, W χ⁻¹ ρ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Z χ) (fun ρ => 1/2 ≤ ρ.re) (W χ)]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ ρ ∈ L χ, 4*W χ⁻¹ (g ρ) := Finset.sum_le_sum (fun ρ hz => hterm χ ρ hz)
      _ = 4* ∑ ρ ∈ (L χ).image g, W χ⁻¹ ρ := by
        rw [Finset.sum_image (fun a _ b _ he => hg he), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun ρ hz => href χ ρ hz)) (fun ρ _ _ => hW _ _)) (by norm_num)
  have hi : (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ⁻¹, W χ⁻¹ ρ) =
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ R χ, W χ ρ :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
  refine (Finset.sum_le_sum (fun χ _ => hper χ)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hi]
  change _ = 5 * ∑ χ, ∑ ρ ∈ R χ, W χ ρ
  ring

/-- Perelli pages 485 and 487 and Perelli and Pintz 1993 page 48,
equations 24 and 25. The relative moving interval estimate includes
every height and the full open strip for families closed under left zero reflection.
CONDITIONAL ON the stated cumulative count and the good zero gap. -/
theorem relative_window_mean_all_bands_gcv (A d η K : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 5/6) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ+) (U T : ℝ),
      2 ≤ U → U ≤ T → (q : ℝ) ≤ U ^ 3 → (q : ℝ) * U ≤ N ^ (5/6 - η) →
      (q : ℝ) * T ≤ N ^ 2 → ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T ∧ ρ.re < 1 ∧
          (1/2 ≤ ρ.re → ρ.re ≤ 1 - 5 * (A + d + 3) / (12 * η) * (Real.log (Real.log N) / Real.log N))) →
        (∀ χ ρ, ρ ∈ Z χ → ρ.re < 1/2 → 1-ρ ∈ Z χ⁻¹) →
        (∀ V : ℝ, U ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * V) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * V) ^ d) →
        (∑ χ : DirichletCharacter ℂ (q : ℕ), ∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((1 + 1/U) * x : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ((x : ℂ) * ρ)‖ ^ 2) ≤
              C * (1/U) ^ 2 * N * Real.log N ^ (-A) := by
  classical
  obtain ⟨H, hH, hwindow⟩ := relative_window_le_zero_sum_gcv
  obtain ⟨C, hC, hsum⟩ := zero_sum_all_bands_gcv (A+2) d η K (by linarith) hd hη hη' hK
  refine ⟨45*H*C, by positivity, ?_⟩
  intro N hN q U T hU hUT hqU hcrit hqT Z hZ href hc
  have hN0 := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 1) hN
  have hL : 0 < Real.log N := by linarith
  have hU0 : 0 < U := by linarith
  have hr := hwindow N hN q T (1/U) (hU.trans hUT) hqT (by positivity)
    ((div_le_one hU0).mpr (by linarith)) Z (by
      intro χ ρ hρ
      obtain ⟨hz, hb, ht, hu, _⟩ := hZ χ ρ hρ
      exact ⟨hz, hb, hu, ht⟩)
  let R := fun χ : DirichletCharacter ℂ (q : ℕ) => (Z χ).filter (fun ρ => 1/2 ≤ ρ.re)
  have hrSum := hsum N hN q U T hU hUT hqU hcrit hqT R (by
    intro χ ρ hρ
    obtain ⟨hz, hb⟩ := Finset.mem_filter.mp hρ
    obtain ⟨_, _, ht, _, hg⟩ := hZ χ ρ hz
    exact ⟨hb, ht, by simpa only [show A+2+d+1 = A+d+3 by ring] using hg hb⟩) (by
    intro V hv ht hqv σ hσ hσ'
    refine le_trans (Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun ρ _ _ => Nat.cast_nonneg _))) ?_
    exact hc V hv ht hqv σ hσ hσ')
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : 0 ≤ (1:ℝ))).trans hN
  have hsym := weighted_zero_sum_le_right_half_gcv hN1 hU Z (by
    intro χ ρ hz
    exact ⟨(hZ χ ρ hz).2.1, (hZ χ ρ hz).2.2.2.1⟩) href
  have hs := hsym.trans (mul_le_mul_of_nonneg_left hrSum (by norm_num : (0:ℝ) ≤ 5))
  have hw (ρ : ℂ) : (min (1/U) (3/‖ρ‖)) ^ 2 ≤ (3/U)^2 * (min 1 (U/‖ρ‖))^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (le_min (by positivity) (by positivity))
    rcases le_total (U / ‖ρ‖) 1 with h | h
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans_eq (by field_simp)
    · rw [min_eq_left h, mul_one]
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (by norm_num) hU0.le)
  refine hr.trans ?_
  calc
    _ ≤ H * Real.log N ^ 2 * ((3/U)^2 *
        ∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (min 1 (U / ‖ρ‖))^2 * N ^ (2 * ρ.re - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro χ _
      apply Finset.sum_le_sum
      intro ρ _
      have h := mul_le_mul_of_nonneg_left (hw ρ) (Nat.cast_nonneg (analyticOrderNatAt χ.LFunction ρ) (α := ℝ))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN0.le (2*ρ.re-1))
    _ ≤ H * Real.log N ^ 2 * ((3/U)^2 * (5 * (C * N * Real.log N ^ (-(A+2))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) (by positivity)
    _ = _ := by
      have he : Real.log N ^ 2 * Real.log N ^ (-(A+2)) = Real.log N ^ (-A) := by
        rw [← Real.rpow_natCast (Real.log N) 2, ← Real.rpow_add hL]; norm_num
      rw [← he]; ring

set_option maxHeartbeats 1200000 in
open MeasureTheory Set in
/-- Perelli and Pintz 1993 page 48 equation 24. Average over a common
relative increment for all characters. Extending the right endpoint by h
keeps the fixed interval inside the range of integration. -/
theorem fixed_window_energy_le_average_gcv {ι : Type*} [Fintype ι] {a b h : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (F : ι → ℝ → ℂ)
    (hF : ∀ i, Measurable (F i)) (K : ι → ℝ) (hFK : ∀ i t, ‖F i t‖ ≤ K i) :
    h * (∫ t in a..b, ∑ i, ‖F i (t+h) - F i t‖ ^ 2) ≤
      4 * (b+h) * (∫ δ in h/(2*(b+h))..(3*h/a),
        ∫ t in a..(b+h), ∑ i, ‖F i (t+δ*t) - F i t‖ ^ 2) := by
  classical
  let E : ℝ → ℝ → ℝ := fun t u => ∑ i, ‖F i (t + u) - F i t‖ ^ 2
  let low : ℝ := h / (2 * (b+h))
  let high : ℝ := 3 * h / a
  let J : ℝ → ℝ := fun x => ∫ δ in low..high, E x (δ * x)
  have hb : 0 < b := ha.trans_le hab
  have hlow : 0 < low := by dsimp [low]; positivity
  have hlowhigh : low ≤ high := by
    dsimp [low, high]
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_left hab hh.le]
  have hb' : 0 < b+h := by linarith
  have bounded_interval_integrable {g : ℝ → ℝ} (hg : Measurable g)
      (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (l r : ℝ) : IntervalIntegrable g volume l r :=
    intervalIntegrable_iff.mpr (IntegrableOn.of_bound (measure_Ioc_lt_top (a := min l r) (b := max l r))
      hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have hEmeas : Measurable (Function.uncurry E) := by
    dsimp [Function.uncurry, E]
    exact Finset.measurable_fun_sum _ (fun i _ => by fun_prop)
  have hE0 : ∀ x u, 0 ≤ E x u :=
    fun x u => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let W := ∑ i : ι, (2 * K i) ^ 2
  have hEbound : ∀ x u, ‖E x u‖ ≤ W := by
    intro x u
    rw [Real.norm_of_nonneg (hE0 x u)]
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hFK i (x+u), hFK i x])
  have hEint {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (u v : ℝ) :
      IntervalIntegrable (fun x => E (f x) (g x)) volume u v :=
    bounded_interval_integrable (hEmeas.comp (hf.prodMk hg)) _ (fun _ => hEbound _ _) _ _
  have hJ0 : ∀ x, 0 ≤ J x :=
    fun x => intervalIntegral.integral_nonneg hlowhigh (fun δ _ => hE0 x (δ * x))
  have hJm2 : Measurable (fun v : ℝ × ℝ => E v.1 (v.2 * v.1)) :=
    by
      dsimp only [E]
      exact Finset.measurable_fun_sum _ (fun i _ => by fun_prop)
  have hJm : Measurable J := by
    simp only [J, intervalIntegral.integral_of_le hlowhigh]
    exact (hJm2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc low high))).measurable
  have hJbd : ∀ x, ‖J x‖ ≤ (high - low) * W := by
    intro x
    rw [Real.norm_of_nonneg (hJ0 x)]
    have hm := intervalIntegral.integral_mono_on hlowhigh
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
      (intervalIntegrable_const (c := W))
      (fun δ _ => (Real.le_norm_self _).trans (hEbound x (δ * x)))
    simpa only [J, intervalIntegral.integral_const, smul_eq_mul, Pi.mul_apply, id_eq] using hm
  have hJint : ∀ u v, IntervalIntegrable J volume u v :=
    bounded_interval_integrable hJm _ hJbd
  have hchange {x l r : ℝ} (hx : 0 < x) :
      (∫ u in l..r, E x u) = x * (∫ δ in (l / x)..(r / x), E x (δ * x)) := by
    have he (u : ℝ) : E x (u * x⁻¹ * x) = E x u := by rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
    have hc := intervalIntegral.integral_comp_mul_right
      (fun δ => E x (δ * x)) (a := l) (b := r) (inv_ne_zero hx.ne')
    simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
  have hlocal {x l r : ℝ} (hx : x ∈ Icc a (b+h))
      (hl : h ≤ l) (hlr : l ≤ r) (hr : r ≤ 3 * h) :
      (∫ u in l..r, E x u) ≤ (b+h) * J x := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have h1 : low ≤ l / x :=
      div_le_div₀ (hh.le.trans hl) hl hx0 (by linarith only [hx.2, hb'])
    have h2 : r / x ≤ high :=
      div_le_div₀ (by positivity) hr ha hx.1
    rw [hchange hx0]
    have hbnd := intervalIntegral.integral_mono_interval h1
      (div_le_div_of_nonneg_right hlr hx0.le) h2
      (Filter.Eventually.of_forall (fun δ => hE0 x (δ * x)))
      (hEint (measurable_const (a := x)) (measurable_id.mul measurable_const) low high)
    exact (mul_le_mul_of_nonneg_left hbnd hx0.le).trans
      (mul_le_mul_of_nonneg_right hx.2 (hJ0 x))
  have haverage (x : ℝ) (hx : x ∈ Icc a b) :
      h * E x h ≤ 2 * (b+h) * (J x + J (x + h)) := by
    have hdiff (u : ℝ) :
        E x h ≤ 2 * (E x u + E (x + h) (u - h)) := by
      dsimp only [E]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [show x + h + (u - h) = x + u by ring]
      have hn := norm_sub_le (F i (x+u) - F i x) (F i (x+u) - F i (x+h))
      rw [show F i (x+u) - F i x - (F i (x+u) - F i (x+h)) = F i (x+h) - F i x by abel] at hn
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖F i (x+u) - F i x‖ - ‖F i (x+u) - F i (x+h)‖)]
    have hu1 := hEint (measurable_const (a := x)) measurable_id (2 * h) (3 * h)
    have hu2 := hEint (measurable_const (a := x + h))
      (measurable_id.sub (measurable_const (a := h))) (2 * h) (3 * h)
    have hi := intervalIntegral.integral_mono_on (show 2 * h ≤ 3 * h by linarith)
      (intervalIntegrable_const (c := E x h)) ((hu1.add hu2).const_mul 2)
      (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hi
    have h1 := hlocal ⟨hx.1, by linarith [hx.2]⟩ (show h ≤ 2 * h by linarith) (show 2 * h ≤ 3 * h by linarith) le_rfl
    have h2 : (∫ u in 2 * h..3 * h, E (x + h) (u - h)) ≤ (b+h) * J (x + h) := by
      rw [intervalIntegral.integral_comp_sub_right]
      rw [show (2 * h - h) = h by ring, show (3 * h - h) = 2 * h by ring]
      exact hlocal ⟨by linarith [hx.1], by linarith [hx.2]⟩ le_rfl (by linarith) (by linarith)
    change (3 * h - 2 * h) * E x h ≤
      2 * ((∫ u in 2 * h..3 * h, E x u) + ∫ u in 2 * h..3 * h, E (x + h) (u - h)) at hi
    linarith
  have hJa : (∫ t in a..b, J t) ≤ ∫ t in a..(b+h), J t :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Filter.Eventually.of_forall hJ0) (hJint a (b+h))
  have hJshift : (∫ t in a..b, J (t + h)) ≤ ∫ t in a..(b+h), J t := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval
      (by linarith) (by linarith) le_rfl (Filter.Eventually.of_forall hJ0) (hJint a (b+h))
  have hJshiftInt := bounded_interval_integrable
    (hJm.comp (measurable_id.add measurable_const)) _ (fun x => hJbd (x + h)) a b
  have hbound := intervalIntegral.integral_mono_on hab
    ((hEint measurable_id measurable_const a b).const_mul h)
    (((hJint a b).add hJshiftInt).const_mul (2 * (b+h)))
    haverage
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJint a b) hJshiftInt] at hbound
  have hJswap : (∫ t in a..(b+h), J t) = ∫ δ in low..high, ∫ t in a..(b+h), E t (δ * t) := by
    simp only [J, intervalIntegral.integral_of_le (show a ≤ b+h by linarith), intervalIntegral.integral_of_le hlowhigh]
    exact integral_integral_swap (Integrable.of_bound hJm2.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hEbound v.1 (v.2 * v.1)))
  change _ ≤ 4 * (b+h) * (∫ δ in low..high, ∫ t in a..(b+h), E t (δ * t))
  rw [← hJswap]
  change h * (∫ t in a..b, E t h) ≤
    2 * (b+h) * ((∫ t in a..b, J t) + ∫ t in a..b, J (t + h)) at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ 2 * (b+h) * ((∫ t in a..(b+h), J t) + ∫ t in a..(b+h), J t) :=
      mul_le_mul_of_nonneg_left (add_le_add hJa hJshift) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
open MeasureTheory Set in
/-- Perelli 1996 page 485 and Perelli and Pintz 1993 page 48, equations
24 and 25. The fixed interval logarithmic saving for the full finite zero
contribution on the dyadic interior. CONDITIONAL ON the count and gap. -/
theorem fixed_zero_window_mean_all_bands_gcv (A d η K : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 5/6) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ+) (h T : ℝ),
      0 < h → 6*h ≤ N → (q : ℝ) ≤ (N/(3*h)) ^ 3 →
      (q : ℝ) * (6*N/h) ≤ N ^ (5/6-η) → 6*N/h ≤ T → (q : ℝ)*T ≤ N ^ 2 →
      ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T ∧ ρ.re < 1 ∧
          (1/2 ≤ ρ.re → ρ.re ≤ 1 - 5*(A+d+3)/(12*η)*(Real.log (Real.log N)/Real.log N))) →
        (∀ χ ρ, ρ ∈ Z χ → ρ.re < 1/2 → 1-ρ ∈ Z χ⁻¹) →
        (∀ V : ℝ, N/(3*h) ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ)*V) ^ (12*(1-σ)/5) * Real.log ((q : ℝ)*V) ^ d) →
        (∫ x : ℝ in N..2*N, ∑ χ : DirichletCharacter ℂ (q : ℕ), ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            (((x+h : ℝ) : ℂ)^ρ - (x : ℂ)^ρ)/ρ‖ ^ 2) ≤ C*h^2*N*Real.log N^(-A) := by
  classical
  obtain ⟨C, hC, hrel⟩ := relative_window_mean_all_bands_gcv A d η K hA hd hη hη' hK
  refine ⟨2916*C, by positivity, ?_⟩
  intro N hN q h T hh hhN hqU hcrit hUT hqT Z hZ href hc
  have hn := (Real.exp_pos 1).trans_le hN
  have hL : 0 < Real.log N := zero_lt_one.trans_le (by simpa using Real.log_le_log (Real.exp_pos 1) hN)
  let s (x : ℝ) := max (N/2) (min x (6*N))
  have hs0 (x : ℝ) : 0 < s x := (by positivity : 0 < N/2).trans_le (le_max_left _ _)
  have hsc : Continuous s := by dsimp [s]; fun_prop
  have hsle (x : ℝ) : s x ≤ 6*N := max_le (by linarith) (min_le_right _ _)
  have hsid {x : ℝ} (hx : N/2 ≤ x) (hx' : x ≤ 6*N) : s x = x := by
    simp [s, min_eq_left hx', max_eq_right hx]
  let F := fun (χ : DirichletCharacter ℂ (q : ℕ)) (x : ℝ) => ∑ ρ ∈ Z χ,
    (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((s x : ℝ) : ℂ)^ρ / ρ
  have hF χ : Continuous (F χ) := by
    apply continuous_finsetSum
    intro ρ _
    apply Continuous.div_const
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr (fun x =>
      ((continuousAt_cpow_const (b := ρ) (Complex.ofReal_mem_slitPlane.mpr (hs0 x))).comp
        (Complex.continuous_ofReal.continuousAt (x := s x))).comp hsc.continuousAt)
  let B := fun χ : DirichletCharacter ℂ (q : ℕ) => ∑ ρ ∈ Z χ,
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * (6*N)^ρ.re / ‖ρ‖
  have hB χ x : ‖F χ x‖ ≤ B χ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (hs0 _) _]
    gcongr
    · linarith [(hZ χ ρ hρ).2.1]
    · exact hsle _
  have hincr χ {x y : ℝ} (hx : N/2 ≤ x) (hx' : x ≤ 6*N) (hy : N/2 ≤ y) (hy' : y ≤ 6*N) :
      F χ y - F χ x = ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
        ((y : ℂ)^ρ - (x : ℂ)^ρ)/ρ := by
    dsimp only [F]
    rw [hsid hx hx', hsid hy hy', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  let l := h/(2*(2*N+h))
  let r := 3*h/N
  have hl : 0 < l := by dsimp [l]; positivity
  have hr : r ≤ 1 := (div_le_one hn).mpr (by linarith)
  have hlow : h/(6*N) ≤ l := div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)
  have hlr : l ≤ r := by
    dsimp [l,r]; rw [div_le_div_iff₀ (by positivity) hn]; nlinarith [mul_pos hn hh, sq_nonneg h]
  let E := fun (x δ : ℝ) => ∑ χ : DirichletCharacter ℂ (q : ℕ), ‖F χ (x+δ*x) - F χ x‖^2
  let M := 81*C*h^2*N*Real.log N^(-A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlocal (δ : ℝ) (hδl : l ≤ δ) (hδr : δ ≤ r) :
      (∫ x in N..(2*N+h), E x δ) ≤ M := by
    have hδ := hl.trans_le hδl
    have hδ1 := hδr.trans hr
    let U := 1/δ
    have hUlow : N/(3*h) ≤ U := by
      change N/(3*h) ≤ 1/δ
      rw [div_le_div_iff₀ (by positivity) hδ]
      have hhδ : δ*N ≤ 3*h := (le_div_iff₀ hn).mp hδr
      linarith [mul_comm δ N]
    have hUhigh : U ≤ 6*N/h := by
      change 1/δ ≤ 6*N/h
      rw [div_le_div_iff₀ hδ hh]
      linarith [(div_le_iff₀ (by positivity : 0 < 6*N)).mp (hlow.trans hδl)]
    have hU : 2 ≤ U := le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith : 2*(3*h) ≤ N)) hUlow
    have hsum := hrel N hN q U T hU (hUhigh.trans hUT)
      (hqU.trans (pow_le_pow_left₀ (by positivity) hUlow 3))
      ((mul_le_mul_of_nonneg_left hUhigh (by positivity)).trans hcrit) hqT Z hZ href
      (fun V hV => hc V (hUlow.trans hV))
    have hinv : 1/U = δ := by simp [U]
    rw [hinv] at hsum
    let G := fun (χ : DirichletCharacter ℂ (q : ℕ)) (x : ℝ) =>
      (F χ (x+δ*x) - F χ x) / (max (N/2) x : ℝ)
    have hG χ : Continuous (G χ) := by
      apply Continuous.div ((hF χ |>.comp (by fun_prop)).sub (hF χ))
      · fun_prop
      · intro x
        exact_mod_cast ((by positivity : 0 < N/2).trans_le (le_max_left _ x)).ne'
    have hGid χ (x : ℝ) (hx : x ∈ Icc (N/2) (3*N)) :
        G χ x = ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          ((((1+δ)*x : ℝ) : ℂ)^ρ - (x : ℂ)^ρ) / ((x : ℂ)*ρ) := by
      have hx0 : 0 < x := by linarith [hx.1]
      have hy : N/2 ≤ x+δ*x := by nlinarith [hx.1, mul_nonneg hδ.le hx0.le]
      have hy' : x+δ*x ≤ 6*N := by nlinarith [hx.2, mul_le_mul_of_nonneg_right hδ1 hx0.le]
      simp only [G, max_eq_right hx.1, hincr χ hx.1 (by linarith [hx.2]) hy hy',
        Finset.sum_div, show (1+δ)*x = x+δ*x by ring]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hsub : (∫ x in N..(2*N+h), E x δ) ≤ ∫ x in N/2..3*N, E x δ := by
      apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun χ _ => sq_nonneg _)))
      exact (show Continuous (fun x => E x δ) by dsimp only [E]; fun_prop).intervalIntegrable ..
    have hcomp : (∫ x in N/2..3*N, E x δ) ≤ (3*N)^2 *
        (∑ χ : DirichletCharacter ℂ (q : ℕ), ∫ x in N/2..3*N, ‖G χ x‖^2) := by
      have hgi (χ : DirichletCharacter ℂ (q : ℕ)) : IntervalIntegrable (fun x => ‖G χ x‖^2) volume (N/2) (3*N) :=
        ((hG χ).norm.pow 2).intervalIntegrable ..
      rw [← intervalIntegral.integral_finsetSum (fun χ _ => hgi χ),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((show Continuous (fun x => E x δ) by dsimp only [E]; fun_prop).intervalIntegrable ..)
      · exact (show Continuous _ by fun_prop).intervalIntegrable ..
      · intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro χ _
        have hx0 : 0 < x := by linarith [hx.1]
        have he : F χ (x+δ*x)-F χ x = (x:ℂ) * G χ x := by
          have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
          simp only [G, max_eq_right hx.1]; field_simp [hxne]
        rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hx.2 2) (sq_nonneg _)
    have hGsum : (∑ χ : DirichletCharacter ℂ (q : ℕ), ∫ x in N/2..3*N, ‖G χ x‖^2) ≤
        C*δ^2*N*Real.log N^(-A) := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro χ _
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only
      rw [hGid χ x hx]
    refine hsub.trans (hcomp.trans ((mul_le_mul_of_nonneg_left hGsum (sq_nonneg _)).trans ?_))
    calc
      _ ≤ (3*N)^2 * (C*r^2*N*Real.log N^(-A)) := by gcongr
      _ = M := by dsimp [M,r]; field_simp; ring
  have hav := fixed_window_energy_le_average_gcv (ι := DirichletCharacter ℂ (q : ℕ)) hn (show N ≤ 2*N by linarith) hh F
    (fun χ => (hF χ).measurable) B hB
  have houter : (∫ δ in l..r, ∫ x in N..(2*N+h), E x δ) ≤ M*(r-l) := by
    apply (Real.le_norm_self _).trans
    have hh' := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := M)
      (f := fun δ => ∫ x in N..(2*N+h), E x δ) (by
        intro δ hδ
        rw [Set.uIoc_of_le hlr] at hδ
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) (fun x _ =>
          Finset.sum_nonneg (fun χ _ => sq_nonneg _)))]
        exact hlocal _ hδ.1.le hδ.2)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hlr), mul_comm] using hh'
  change h * _ ≤ 4*(2*N+h)*(∫ δ in l..r, ∫ x in N..(2*N+h), E x δ) at hav
  have hbound := hav.trans (mul_le_mul_of_nonneg_left houter (by positivity))
  have harea : 4*(2*N+h)*(M*(r-l)) ≤ h*(2916*C*h^2*N*Real.log N^(-A)) := by
    calc
      _ ≤ 4*(3*N)*(M*r) := by gcongr <;> linarith
      _ = _ := by dsimp [M,r]; field_simp; ring
  have hfin := le_of_mul_le_mul_left (hbound.trans harea) hh
  apply le_trans (le_of_eq ?_) hfin
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  apply Finset.sum_congr rfl
  intro χ _
  rw [hincr χ (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hx.2])]

end
end LeanLab.Perelli1996.Decomp289a

/-!
Perelli 1996 page 485 equation 25 and Perelli and Pintz 1993 page 48 equations 22 to 25.
The discrete zero variance on a complete dyadic interior block.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterDyadic784

open Finset Real MeasureTheory
open LeanLab.Perelli1996.Decomp289a
open LeanLab.Perelli1996.CharacterDerivative784

/-- Perelli and Pintz 1993 page 48 equations 22 to 25, used by Perelli on
page 485. Apply the fixed window result at every integer center of an
interior dyadic block. CONDITIONAL ON the restricted density and zero gap. -/
theorem sampled_zero_variance_all_bands_gcv (A d η K : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 5 / 6) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ (q : ℕ+) (h T : ℝ),
      1 ≤ h → 6 * h ≤ N → (q : ℝ) ≤ (N / (3 * h)) ^ 3 →
      (q : ℝ) * (6 * N / h) ≤ N ^ (5 / 6 - η) → 6 * N / h ≤ T → T ≤ N →
      (q : ℝ) * T ≤ N ^ 2 → ∀ (a b : ℕ), N ≤ (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * N →
      ∀ Z : DirichletCharacter ℂ (q : ℕ) → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T ∧ ρ.re < 1 ∧
          (1 / 2 ≤ ρ.re → ρ.re ≤ 1 - 5 * (A + d + 3) / (12 * η) *
            (Real.log (Real.log N) / Real.log N))) →
        (∀ χ ρ, ρ ∈ Z χ → ρ.re < 1 / 2 → 1 - ρ ∈ Z χ⁻¹) →
        (∀ V : ℝ, N / (3 * h) ≤ V → V ≤ T → (q : ℝ) ≤ V ^ 3 → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 →
          (∑ χ : DirichletCharacter ℂ (q : ℕ), ∑ ρ ∈ (Z χ).filter (fun ρ => σ ≤ ρ.re ∧ |ρ.im| ≤ V),
            (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
            K * ((q : ℝ) * V) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * V) ^ d) →
        (∑ n ∈ Ico a b, ∑ χ : DirichletCharacter ℂ (q : ℕ), ‖∑ ρ ∈ Z χ,
          (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ - (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
          C * h ^ 2 * N * Real.log N ^ (-A) := by
  classical
  obtain ⟨C₁, hC₁, hfixed⟩ := fixed_zero_window_mean_all_bands_gcv A d η K hA hd hη hη' hK
  obtain ⟨C₂, hC₂, hsum⟩ := zero_sum_all_bands_gcv (A + 2) d η K (by linarith) hd hη hη' hK
  obtain ⟨M, hM, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  let D := (M + 1) * (2 + Real.log 3)
  let E := 2 + Real.log 4
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨2 * C₁ + 57600 * D * E * C₂, by positivity, ?_⟩
  intro N hN q h T hh hhN hqU hcrit hUT hTN hqT a b ha hab hb Z hZ href hc
  let L := Real.log N
  let U := N / (3 * h)
  have hN0 := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hN
  have hL0 : 0 < L := by linarith
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hh0 : 0 < h := by linarith
  have hU : 2 ≤ U := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hUV : U ≤ 6 * N / h := by
    dsimp only [U]
    rw [div_le_div_iff₀ (by positivity) hh0]
    nlinarith [mul_nonneg hN0.le hh0.le]
  have hT : 2 ≤ T := hU.trans (hUV.trans hUT)
  have hcrit' : (q : ℝ) * U ≤ N ^ (5 / 6 - η) :=
    (mul_le_mul_of_nonneg_left hUV (by positivity)).trans hcrit
  have ha0 : 0 < a := by exact_mod_cast hN0.trans_le ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  let μχ (χ : DirichletCharacter ℂ (q : ℕ)) (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  have hunit (χ : DirichletCharacter ℂ (q : ℕ)) (τ : ℝ) :
      (∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (μχ χ ρ : ℝ)) ≤ D * L := by
    let S := (Z χ).filter (fun ρ => |ρ.im - τ| ≤ 1 / 2)
    change ∑ ρ ∈ S, _ ≤ _
    rcases S.eq_empty_or_nonempty with hs | ⟨ρ, hρ⟩
    · rw [hs, Finset.sum_empty]
      positivity
    obtain ⟨hρZ, hρτ⟩ := Finset.mem_filter.mp hρ
    have hτ : |τ| ≤ T + 1 / 2 := by
      have htri := abs_add_le (τ - ρ.im) ρ.im
      rw [sub_add_cancel, abs_sub_comm τ ρ.im] at htri
      linarith [(hZ χ ρ hρZ).2.2.1]
    have hJ := hcount (q : ℕ) χ τ S (by
      intro z hz
      obtain ⟨hzZ, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz0, hb0, _, hb1, _⟩ := hZ χ z hzZ
      exact ⟨hz0, hb0, hb1, by linarith⟩)
    change ∑ ρ ∈ S, (μχ χ ρ : ℝ) ≤ _ at hJ
    have harg : (q : ℝ) * (|τ| + 2) ≤ 3 * N ^ 2 := by
      calc _ ≤ (q : ℝ) * (3 * T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * ((q : ℝ) * T) := by ring
        _ ≤ _ := by gcongr
    have hlg := Real.log_le_log (show 0 < (q : ℝ) * (|τ| + 2) by positivity) harg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hN0.ne'), Real.log_pow] at hlg
    have hlg' : Real.log ((q : ℝ) * (|τ| + 2)) ≤ (2 + Real.log 3) * L := by
      dsimp only [L] at *
      push_cast at hlg
      nlinarith only [hlg, le_mul_of_one_le_right hlog3 hL1]
    exact hJ.trans ((mul_le_mul_of_nonneg_left hlg' hM).trans (by
      dsimp only [D]
      nlinarith only [mul_nonneg (show 0 ≤ 2 + Real.log 3 by linarith) hL0.le]))
  have hceil : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ E * L := by
    have harg : (⌈2 * T⌉₊ + 1 : ℝ) ≤ 4 * N := by
      have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * T)
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (⌈2 * T⌉₊ + 1 : ℝ)) harg
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hN0.ne'] at hlog
    dsimp only [E, L] at *
    nlinarith only [hlog, le_mul_of_one_le_right hlog4 hL1, hL1]
  let W (χ : DirichletCharacter ℂ (q : ℕ)) (V : ℝ) := ∑ ρ ∈ Z χ,
    (μχ χ ρ : ℝ) * min 1 (V / ‖ρ‖) ^ 2 * N ^ (2 * ρ.re - 1)
  let R (χ : DirichletCharacter ℂ (q : ℕ)) := (Z χ).filter (fun ρ => 1 / 2 ≤ ρ.re)
  have hr := hsum N hN (q : ℕ) U T hU (hUV.trans hUT) hqU hcrit' hqT R (by
    intro χ ρ hρ
    obtain ⟨hz, hb⟩ := Finset.mem_filter.mp hρ
    obtain ⟨_, _, ht, _, hg⟩ := hZ χ ρ hz
    exact ⟨hb, ht, by simpa only [show A + 2 + d + 1 = A + d + 3 by ring] using hg hb⟩) (by
    intro V hv ht hqV σ hσ hσ'
    refine le_trans (Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) (fun ρ _ _ => Nat.cast_nonneg _))) ?_
    exact hc V hv ht hqV σ hσ hσ')
  have hs := weighted_zero_sum_le_right_half_gcv hN1 hU Z
    (fun χ ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.2.1⟩) href
  have hWU : (∑ χ, W χ U) ≤ 5 * (C₂ * N * L ^ (-(A + 2))) :=
    hs.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hwindow (ρ : ℂ) : min 1 ((N / h) / ‖ρ‖) ≤ 3 * min 1 (U / ‖ρ‖) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    apply min_le_min (by norm_num)
    have heq : 3 * U = N / h := by
      dsimp only [U]
      field_simp
    rw [← mul_div_assoc, heq]
  have hW : (∑ χ, W χ (N / h)) ≤ 9 * (∑ χ, W χ U) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    dsimp only [W]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ _
    have hw := pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (hwindow ρ) 2
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg (μχ χ ρ) (α := ℝ))) (Real.rpow_nonneg hN0.le (2 * ρ.re - 1))
    convert h using 1
    ring
  let F (χ : DirichletCharacter ℂ (q : ℕ)) (x : ℝ) := ‖∑ ρ ∈ Z χ,
    (μχ χ ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2
  have hcont (χ : DirichletCharacter ℂ (q : ℕ)) : ContinuousOn (F χ) (Set.Icc N (2 * N)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    apply (continuousOn_const.mul _).div_const
    intro x hx
    have hx0 := hN0.trans_le hx.1
    have hx' : 0 < x + h := add_pos hx0 hh0
    apply ContinuousWithinAt.sub
    · have hp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ ρ) (x + h) :=
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx')).comp
          Complex.continuous_ofReal.continuousAt
      have hs : ContinuousAt (fun t : ℝ => t + h) x :=
        (continuous_id.add continuous_const).continuousAt
      exact (hp.comp' (f := fun t : ℝ => t + h) (x := x) hs).continuousWithinAt
    · exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx0)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hN2 : N ≤ 2 * N := by linarith
  have hint (χ : DirichletCharacter ℂ (q : ℕ)) : IntervalIntegrable (F χ) volume N (2 * N) :=
    (hcont χ).intervalIntegrable_of_Icc hN2
  have hI : (∑ χ, ∫ x in (a : ℝ)..(b : ℝ), F χ x) ≤ C₁ * h ^ 2 * N * L ^ (-A) := by
    calc _ ≤ ∑ χ, ∫ x in N..2 * N, F χ x := Finset.sum_le_sum fun χ _ =>
          intervalIntegral.integral_mono_interval ha habR hb (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hint χ)
      _ = ∫ x in N..2 * N, ∑ χ, F χ x :=
          (intervalIntegral.integral_finsetSum (fun χ _ => hint χ)).symm
      _ ≤ _ := hfixed N hN q h T hh0 hhN hqU hcrit hUT hqT Z hZ href hc
  have hlogprod : L ^ 2 * L ^ (-(A + 2)) = L ^ (-A) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0]
    norm_num
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ χ, (2 * (∫ x in (a : ℝ)..(b : ℝ), F χ x) +
        1280 * (D * L) * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * h ^ 2 * W χ (N / h)) :=
          Finset.sum_le_sum fun χ _ => sampled_zero_increment_le_weighted_sum (Z χ) (μχ χ)
            a b ha0 hab h hh hN1 (le_of_lt (mul_pos hD hL0)) hTN (by linarith) (by linarith)
            (fun ρ hρ => ⟨(hZ χ ρ hρ).2.1, (hZ χ ρ hρ).2.2.2.1.le, (hZ χ ρ hρ).2.2.1⟩) (hunit χ)
    _ = 2 * (∑ χ, ∫ x in (a : ℝ)..(b : ℝ), F χ x) +
        1280 * (D * L) * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * h ^ 2 * (∑ χ, W χ (N / h)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (C₁ * h ^ 2 * N * L ^ (-A)) +
        1280 * (D * L) * (E * L) * h ^ 2 * (9 * (5 * (C₂ * N * L ^ (-(A + 2))))) := by
          have hw := hW.trans (mul_le_mul_of_nonneg_left hWU (by norm_num : (0 : ℝ) ≤ 9))
          have hL' : 0 ≤ 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) := by
            have hn : 0 ≤ (⌈2 * T⌉₊ : ℝ) := Nat.cast_nonneg _
            linarith [Real.log_nonneg (show 1 ≤ (⌈2 * T⌉₊ + 1 : ℝ) by linarith)]
          have hw0 : 0 ≤ ∑ χ, W χ (N / h) := by dsimp only [W, μχ]; positivity
          gcongr
    _ = _ := by
      rw [← hlogprod]
      ring

end LeanLab.Perelli1996.CharacterDyadic784

/-!
The short interval character estimates used in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.GoodCharacterBlocks
open Finset Real
open LeanLab.PNTPort
open LeanLab.DERZ1997.Decomp1529a (LZeros LZeros_finite LMult)
open LeanLab.Perelli1996.Char1122
open scoped ArithmeticFunction.vonMangoldt

open scoped Classical

/-- Perelli and Pintz 1993 page 48 equation 22, used in Perelli 1996 page 485.
A single height controls the explicit formulas for all characters of every
modulus. The principal formula includes the height and the nonprincipal
formula uses the open height interval. -/
theorem common_window_formula :
    ∃ C T₀ : ℝ, 0 < C ∧ 5 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ U ∈ Set.Icc T (T + 1),
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ Z : Finset ℂ,
        (∀ ρ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          (if χ = 1 then |ρ.im| ≤ U else |ρ.im| < U)) ∧
        ∀ a b M : ℕ, T + 1 ≤ (a : ℝ) → a ≤ b → b < M →
          ‖Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - (if χ = 1 then 1 else 0))
              M (b - a) b +
            ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
              ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
            C * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) := by
  classical
  obtain ⟨P, T₀, hP, hT₀, hprincipal⟩ := CharacterWindow784.principal_window_formula_sharp
  obtain ⟨D, hD, hnonprincipal⟩ := Decomp289a.nonprincipal_window_formula_gcv
  refine ⟨P + D + 2, T₀, by positivity, hT₀, ?_⟩
  intro T hT
  obtain ⟨U, hU, hprincipal⟩ := hprincipal T hT
  have hT5 := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hU2 : 2 ≤ U := by linarith [hU.1]
  refine ⟨U, hU, ?_⟩
  intro q _ χ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hb1 (a b : ℕ) (ha : T + 1 ≤ (a : ℝ)) (hab : a ≤ b) : (1 : ℝ) ≤ b := by
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hlogs (b : ℕ) (hb : (1 : ℝ) ≤ b) :
      Real.log ((q : ℝ) * b) ≤ Real.log ((q : ℝ) * b * U) := by
    have hb0 : (0 : ℝ) < b := by linarith
    exact Real.log_le_log (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hlog0 (b : ℕ) (hb : (1 : ℝ) ≤ b) : 0 ≤ Real.log ((q : ℝ) * b) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hb)
  by_cases hχ : χ = 1
  · subst χ
    let hf := LZeros_finite (1 : DirichletCharacter ℂ q) U
    refine ⟨hf.toFinset, ?_, ?_⟩
    · intro ρ
      simp only [Set.Finite.mem_toFinset, LZeros, Set.mem_ofPred_eq, ite_true]
    · intro a b M ha hab hbM
      have hb := hb1 a b ha hab
      have hmain := hprincipal q a b M ha hab hbM hf
      have hlog := hlogs b hb
      have hlogpos := hlog0 b hb
      simp only [LMult, ite_true] at hmain ⊢
      refine hmain.trans ?_
      have hquot : 0 ≤ (b : ℝ) / T := by positivity
      have hmono : Real.log ((q : ℝ) * b) ^ 2 ≤ Real.log ((q : ℝ) * b * U) ^ 2 :=
        pow_le_pow_left₀ hlogpos hlog 2
      have hmono' : Real.log ((q : ℝ) * b) ^ 2 ≤ (1 + Real.log ((q : ℝ) * b * U)) ^ 2 :=
        pow_le_pow_left₀ hlogpos (by linarith) 2
      calc
        _ = P * ((b : ℝ) / T * Real.log ((q : ℝ) * b) ^ 2 + Real.log ((q : ℝ) * b) ^ 2) := by ring
        _ ≤ P * ((b : ℝ) / T * Real.log ((q : ℝ) * b * U) ^ 2 +
              (1 + Real.log ((q : ℝ) * b * U)) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmono hquot) hmono') hP.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨Z, hZ, hf⟩ := hnonprincipal q χ hχ U hU2
    refine ⟨Z, by simpa only [hχ, ite_false] using hZ, ?_⟩
    intro a b M ha hab hbM
    have ha2 : 2 ≤ a := by
      exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
    have hh := hf a b ha2 hab
    have hcut :
        Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) M (b - a) b =
        Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q)) (b + 1) (b - a) b := by
      unfold LeanLab.PNTPort.Gallagher.win
      congr 1
      ext n
      simp only [mem_filter, mem_range]
      omega
    simp only [hχ, ite_false, sub_zero, hcut]
    refine hh.trans ?_
    let x := Real.log ((q : ℝ) * b * U)
    have hb := hb1 a b ha hab
    have hb0 : (0 : ℝ) < b := by linarith
    have hx : 0 ≤ x := (hlog0 b hb).trans (hlogs b hb)
    have hlogq : Real.log q ≤ x :=
      (Real.log_le_log hq0 (le_mul_of_one_le_right hq0.le hb)).trans (hlogs b hb)
    have hlogb : Real.log b ≤ x :=
      (Real.log_le_log hb0 (le_mul_of_one_le_left hb0.le hq1)).trans (hlogs b hb)
    have hlogq0 := Real.log_nonneg hq1
    have hlogb0 := Real.log_nonneg hb
    have hr : Real.log q + Real.log b ≤ (1 + x) ^ 2 := by
      nlinarith only [hlogq, hlogb, sq_nonneg x]
    have hprod : Real.log q / Real.log 2 * Real.log b ≤ 2 * (1 + x) ^ 2 := by
      have h2 : 1 / Real.log 2 ≤ 2 :=
        (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
          (by linarith [Real.log_two_gt_d9])
      calc
        _ = (1 / Real.log 2) * (Real.log q * Real.log b) := by ring
        _ ≤ 2 * (x * x) :=
          mul_le_mul h2 (mul_le_mul hlogq hlogb hlogb0 hx) (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith only [hx]
    have hbT : (b : ℝ) / U ≤ (b : ℝ) / T :=
      div_le_div_of_nonneg_left hb0.le hT0 hU.1
    have hquot : (b : ℝ) / U * x ^ 2 ≤ (b : ℝ) / T * x ^ 2 :=
      mul_le_mul_of_nonneg_right hbT (sq_nonneg x)
    change D * ((b : ℝ) / U * x ^ 2 + Real.log q + Real.log b) +
      Real.log q / Real.log 2 * Real.log b ≤
        (P + D + 2) * ((b : ℝ) / T * x ^ 2 + (1 + x) ^ 2)
    have hterm : 0 ≤ (b : ℝ) / T * x ^ 2 := by positivity
    have hstep : (b : ℝ) / U * x ^ 2 + Real.log q + Real.log b ≤
        (b : ℝ) / T * x ^ 2 + (1 + x) ^ 2 := by linarith only [hquot, hr]
    nlinarith only [mul_le_mul_of_nonneg_left hstep hD.le, hprod,
      mul_nonneg hP.le (add_nonneg hterm (sq_nonneg (1 + x))), hterm]

/-- Page 485 equation 25. On a dyadic interval the squared good-character
windows are bounded by the zero variance and the truncation error.
CONDITIONAL ON the density estimate in equation 21. -/
theorem good_window_block_bound (C d c ε B : ℝ) (hC : 0 < C) (hd : 0 < d)
    (hc : 1 ≤ c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3) (hB : 5 * (d + 6) ≤ B)
    (hDensity : DensityInput C d) :
    ∃ K T₀ : ℝ, 0 < K ∧ 5 ≤ T₀ ∧ ∀ N : ℝ, Real.exp 2 ≤ N →
      ∀ (q : ℕ) [NeZero q] (L a b M : ℕ),
        N ^ (99 / 100 : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ c * N → (a : ℝ) ≤ N ^ 2 →
        T₀ ≤ min (a : ℝ) N / 2 → 12 * c ≤ (L : ℝ) → 6 * (L : ℝ) ≤ a →
        (q : ℝ) ≤ a → (q : ℝ) ≤ ((a : ℝ) / (3 * L)) ^ 3 →
        (q : ℝ) * (6 * (a : ℝ) / L) ≤ (a : ℝ) ^ (5 / 6 - ε / 5) →
        a ≤ b → b ≤ 2 * a → b + L ≤ M →
        (∑ n ∈ Ico a b, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q, if goodCharacter B ε N χ then
            ‖Gallagher.win (fun k => (Λ k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0))
              M L (n + L)‖ ^ 2 else 0) ≤
          K * ((L : ℝ) ^ 2 * a * Real.log N ^ (-B) + (q : ℝ) * a * Real.log N ^ (4 : ℕ)) := by
  refine CharacterDyadicAssembly.good_window_block_bound_of_zero_estimates C d c ε B
    hC hd hc hε hε' hB hDensity common_window_formula
    CharacterDyadic784.sampled_zero_variance_all_bands_gcv ?_ ?_
  · intro q _ χ N ρ hg hz hβ hβ'
    exact ⟨(CharacterGood784.goodCharacter_inv_iff χ B ε N).2 hg,
      LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hz hβ hβ'⟩
  · intro q _ χ N X
    exact CharacterGood784.good_zero_gap_on_dyadic_range

end LeanLab.Perelli1996.GoodCharacterBlocks

/-!
The discrete mean square over good characters in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.GoodCharacterVariance
open Finset Real Filter Polynomial
open LeanLab.Perelli1996.Decomp88
open LeanLab.Perelli1996.Char1122
open LeanLab.PNTPort
open scoped ArithmeticFunction.vonMangoldt

open scoped Classical

/-- Page 485 equation 25. Sum the interior dyadic estimates, account for
the ends of the truncated sum, and extend the length band by subdivision.
CONDITIONAL ON the density estimate in equation 21. -/
theorem good_variance_eventually (C d c ε B : ℝ)
    (hC : 0 < C) (hd : 0 < d) (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3)
    (hB : 5 * (d + 6) ≤ B) (hDensity : DensityInput C d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N ^ (1 / 6 + ε / 3) ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ N ^ (1 / 2 : ℝ) →
      ∀ L : ℕ, (q : ℝ) * Q / 4 ≤ L → (L : ℝ) ≤ (q : ℝ) * Q / 2 →
        (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
          (if goodCharacter B ε N χ then
            (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
              ∑ m ∈ range (⌊c * N⌋₊ + 1 + L),
                ‖Gallagher.win (fun n => (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0))
                  (⌊c * N⌋₊ + 1) L m‖ ^ 2
          else 0) ≤ K * N * Real.log N ^ (-B) := by
  have hJ : 1 ≤ c + 1 := by linarith
  exact CharacterWindowSummation.good_variance_eventually_of_dyadic_bound c ε B hc hε hε'
    (by linarith)
    (GoodCharacterBlocks.good_window_block_bound C d (c + 1) ε B hC hd hJ hε hε' hB hDensity)

end LeanLab.Perelli1996.GoodCharacterVariance

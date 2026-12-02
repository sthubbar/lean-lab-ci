import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.Linnik.ExplicitFormula.Assembly
import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
import LeanLab.ExceptionalSet.MVSealedTwins1129
import LeanLab.ExceptionalSet.PrimeProductExpansion731
import LeanLab.ExceptionalSet.PrimeProductEuler731
import LeanLab.ExceptionalSet.PrimeProductWindow731

/-!
Brüdern and Perelli 1998, page 363, case ii b.
The fixed positive margin in display 21 uses an absolute short sum saving.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

open Real Finset Filter Topology
open LeanLab.Linnik.ExplicitFormula
open LeanLab.Linnik.Decomp1532b (excSet page_real)
open Decomp559b (SelectedRealZero)

/-- Gallagher 1970 page 338, the estimate after display 30. Combine the
ordinary Page strip with the density layer to bound the absolute zero mass
with one occurrence of the selected real zero removed. -/
theorem selected_zero_mass_task750 (a : ℝ) (ha : 0 < a) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ →
        ∀ (r : ℕ) (_ : NeZero r), (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ (χ : DirichletCharacter ℂ r) (β : ℝ), χ.IsPrimitive →
            1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
            let Q := (N : ℝ) ^ θ
            ∑ k ∈ range ⌊P⌋₊,
              ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
                (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-c / θ) := by
  classical
  obtain ⟨br, hbr, hreal⟩ := page_real
  obtain ⟨bm, hbm, hmult⟩ := page_one_zero
  let b := min a (min br bm)
  have hb : 0 < b := lt_min ha (lt_min hbr hbm)
  obtain ⟨c, C, θ₁, hc, hC, hθ₁, hmass⟩ := zero_sum_density_layer b hb
  refine ⟨c, C + 2, min θ₁ (1 / 11), hc, by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hmass θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ r hr hrP hsel χ β hχ hβa hβ₁ hβz Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hY
  have hlog : c / θ ^ 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hN0).2
    have hn : ⌈Real.exp (c / θ ^ 2)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQi : Q⁻¹ ≤ Real.exp (-c / θ) := by
    dsimp [Q]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hθ.le
    have e : c / θ ^ 2 * θ = c / θ := by field_simp
    rw [e] at h
    rw [neg_div]
    linarith
  let T := Q ^ 5
  have hPT : P ≤ T := hPQ.trans (le_self_pow₀ hQ1 (by norm_num))
  have hT : 2 ≤ T := hP.trans hPT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hab : b / Real.log T ≤ a / Real.log P :=
    (div_le_div_of_nonneg_right (min_le_left _ _) hlogT.le).trans
      (div_le_div_of_nonneg_left ha.le hlogP (Real.log_le_log (by linarith) hPT))
  have hbr' : b / Real.log T ≤ br / Real.log T :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hlogT.le
  have hbm' : b / Real.log T ≤ bm / Real.log T :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hlogT.le
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr.ne
  have hselected : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ P →
      ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive → ∀ σ : ℝ,
        1 - a / Real.log P ≤ σ → σ < 1 → ψ.LFunction σ = 0 → k + 1 = r ∧ σ = β := by
    intro k hk ψ hp σ hσ hσ1 hz
    rcases hsel with ⟨_, hnone⟩ | ⟨_, ξ, γ, _, _, _, _, _, _, _, huniq⟩
    · exact (hnone r hr χ hr1 hrP hχ β hβa hβ₁ hβz).elim
    · obtain ⟨_, _, hβγ⟩ := huniq r hr χ hr1 hrP hχ β hβa hβ₁ hβz
      obtain ⟨hkr, _, hσγ⟩ := huniq (k + 1) inferInstance ψ (by omega) hk hp σ hσ hσ1 hz
      exact ⟨hkr, hσγ.trans hβγ.symm⟩
  let w (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) (ρ : ℂ) : ℝ :=
    (mult ψ ρ : ℝ) - (if k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 ∧ ρ = (β : ℂ) then 1 else 0)
  have hwm (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) (ρ : ℂ) : w k ψ ρ ≤ mult ψ ρ := by
    dsimp only [w]
    split_ifs <;> linarith
  -- A zero in the narrow Page strip is real and is removed with multiplicity one.
  have hnear (k : ℕ) (hk : ((k + 1 : ℕ) : ℝ) ≤ P) (ψ : DirichletCharacter ℂ (k + 1))
      (hp : ψ.IsPrimitive) (ρ : ℂ) (hz : ψ.LFunction ρ = 0) (hne : ρ ≠ 1)
      (hheight : |ρ.im| ≤ T) (hstrip : 1 - b / Real.log T ≤ ρ.re) : w k ψ ρ ≤ 0 := by
    have hkT := hk.trans hPT
    have hstripR : 1 - br / Real.log T ≤ ρ.re := by linarith
    have hmem : (⟨k, ψ⟩ : Σ j : ℕ, DirichletCharacter ℂ (j + 1)) ∈ excSet br T := by
      refine ⟨?_, hp, ρ, hz, hstripR, hheight⟩
      simpa using hkT
    have him := (hreal T hT ⟨k, ψ⟩ hmem).2 ρ hz hstripR hheight
    have hρreal : (ρ.re : ℂ) = ρ := by apply Complex.ext <;> simp [him]
    have hlt : ρ.re < 1 := lt_of_not_ge fun hge =>
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne) hge hz
    obtain ⟨hkr, hρβ⟩ := hselected k hk ψ hp ρ.re (by linarith) hlt (by rwa [hρreal])
    have heq : ρ = (β : ℂ) := by rw [← hρreal, hρβ]
    have hm := hmult T hT (k + 1) ψ hp hkT {ρ} (by
      intro σ hσ
      rw [mem_singleton] at hσ
      subst σ
      exact ⟨hz, by linarith, hheight, hne⟩)
    rw [sum_singleton] at hm
    have hm' : (mult ψ ρ : ℝ) ≤ 1 := by exact_mod_cast hm
    have hzβ : ψ.LFunction (β : ℂ) = 0 := by rwa [← heq]
    dsimp only [w]
    rw [ite_eq_left ⟨hkr, hzβ, heq⟩]
    exact sub_nonpos.mpr hm'
  -- Only conductors through P have the selection hypothesis.
  let S (k : ℕ) (ψ : DirichletCharacter ℂ (k + 1)) : Finset ℂ :=
    if k < ⌊P⌋₊ ∧ ψ.IsPrimitive then
      (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re ∧ 0 < w k ψ ρ)
    else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / Real.log (Q ^ 5)) := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρz, hρpos, hwpos⟩ := mem_filter.mp hρ
      obtain ⟨⟨hzero, _, hne⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hρ1 : ρ.re < 1 := lt_of_not_ge fun hge =>
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne) hge hzero
      exact ⟨hzero, hρpos, hρ1, hheight, fun ht => lt_of_not_ge fun hs =>
        (not_lt_of_ge (hnear k hq ψ hcnd.2 ρ hzero hne ht hs)) hwpos⟩
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono (Nat.floor_le_floor hPQ)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) ≤ C * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sum_nonneg fun ψ _ =>
      sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      asmZ k ψ r β N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk ψ hp
    have hS' : S k ψ = ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => 0 < w k ψ ρ) := by
      ext ρ
      simp [S, mem_range.mp hk, hp, and_assoc]
    let v (ρ : ℂ) := max (w k ψ ρ) 0
    have hv (ρ : ℂ) : v ρ ≤ mult ψ ρ := max_le (hwm k ψ ρ) (Nat.cast_nonneg _)
    have hleft := asm_zsum_split hp (Q ^ 10) Y hY0 v (fun _ => le_max_right _ _) hv
    have hstart : asmZ k ψ r β N Q ≤ ∑ ρ ∈ zerosTo ψ (Q ^ 10), v ρ * Y ^ (ρ.re - 1) :=
      sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hY0.le _)
    have hright : ∑ ρ ∈ (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re), v ρ * Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
      rw [hS', sum_filter (fun ρ => 0 < w k ψ ρ)]
      refine sum_le_sum fun ρ _ => ?_
      split_ifs with hρ
      · exact mul_le_mul_of_nonneg_right (hv ρ) (Real.rpow_nonneg hY0.le _)
      · simp [v, max_eq_right (le_of_not_gt hρ)]
    linarith only [hstart, hleft, hright, hYi]
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Real.exp (-c / θ) := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun ψ => ψ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
      _ ≤ 2 * Real.exp (-c / θ) := by linarith
  refine (sum_le_sum fun k hk => sum_le_sum fun ψ hp => hstep k hk ψ (mem_filter.mp hp).2).trans ?_
  simp only [sum_add_distrib]
  linarith only [hmassP, hcount]

open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma3MVSplit (mvWtilde)
open PrimeProduct731 (selectedShortCoefficient731 selected_remainder_sum731 gallagher_short_window731)
open ShortSumsExceptional1129 (exceptional_prime_window1129)

/-- Montgomery and Vaughan 1975 page 366 display 7.1 tilde. For case ii b,
Gallagher's short interval inequality and the absolute zero mass saving suffice.
The correction is at the selected zero and the prime cutoff is unchanged. -/
theorem selected_mvW_decay_task750 (a : ℝ) (ha : 0 < a) :
    ∃ B cW δ₀ : ℝ, 0 < B ∧ 0 < cW ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
        let P := X ^ (6 * δ)
        ∀ (r : ℕ) (_ : NeZero r), (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ (χ : DirichletCharacter ℂ r) (β : ℝ), χ.IsPrimitive → 0 < β →
            1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
            |mvWtilde β P X χ| ≤ B * Real.sqrt X * Real.exp (-cW / (6 * δ)) := by
  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hwindow⟩ := exceptional_prime_window1129
  obtain ⟨c, C₃, θ₃, hc, hC₃, hθ₃, hmass⟩ := selected_zero_mass_task750 a ha
  let B := (C₁ + 1) * C₃
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨10 * Real.pi * B, c, min (min θ₁ θ₃) (1 / 2) / 6, by positivity, hc,
    div_pos (lt_min (lt_min hθ₁ hθ₃) (by norm_num)) (by norm_num), ?_⟩
  intro δ hδ hδ₀
  have hθ : 0 < 6 * δ := by positivity
  have hθ' : 6 * δ < min (min θ₁ θ₃) (1 / 2) := by linarith
  have hθhalf : 6 * δ ≤ 1 / 2 := hθ'.le.trans (min_le_right _ _)
  obtain ⟨X₁, hX₁⟩ := hwindow (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, hN₂⟩ := hmass (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max (max X₁ (N₂ : ℝ)) (max 16 (Real.exp (Real.log 2 / (6 * δ)))), ?_⟩
  intro X hX hX1 P r hrz hrP hsel χ β hp hβ0 hβcut hβ1 hzero
  let _ : NeZero r := hrz
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrz.ne
  have hX16 : 16 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  let L : ℕ := ⌊X / (2 * P)⌋₊
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ (6 * δ)
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ (6 * δ) by rfl, Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / (6 * δ)) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    exact (div_le_iff₀ hθ).mp ((Real.le_log_iff_exp_le hX0).mpr hXexp)
  have hP0 : 0 < P := by linarith
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ r hrz hrP hsel χ β hp hβcut hβ1 hzero
  -- the selected character is the only one with a real zero in the strip
  have huniq : ∀ k : ℕ, k < ⌊P⌋₊ → ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      ((k + 1 = r ∧ HEq ψ χ) ↔ (k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0)) := by
    intro k hk ψ hψ
    rcases hsel with ⟨_, hnone⟩ | ⟨hz', χ', β', hp', -, -, -, -, -, -, huq⟩
    · exact (hnone r hrz χ hr hrP hp β hβcut hβ1 hzero).elim
    · have hχeq := huq r hrz χ hr hrP hp β hβcut hβ1 hzero
      have hkP : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)).trans (Nat.floor_le hP0.le)
      constructor
      · rintro ⟨hkr, hh⟩
        refine ⟨hkr, ?_⟩
        subst hkr
        have : ψ = χ := eq_of_heq hh
        rw [this]
        exact hzero
      · rintro ⟨hkr, hz⟩
        refine ⟨hkr, ?_⟩
        have h2 := huq (k + 1) inferInstance ψ (by omega) hkP hψ β hβcut hβ1 hz
        exact h2.2.1.trans hχeq.2.1.symm
  -- The finite short window and its correction match the explicit formula coefficients.
  let M : (q : ℕ) → DirichletCharacter ℂ q → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun ψ => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3)
  have hM : ∀ q ∈ Icc 1 ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      0 ≤ M q ψ ∧ ∀ m ∈ range (⌊X⌋₊ + 1 + L),
        ‖win (selectedShortCoefficient731 P X β χ q ψ) (⌊X⌋₊ + 1) L m‖ ≤
          M q ψ * ((L : ℝ) + X / P) := by
    intro q hq ψ hψ
    obtain ⟨hq1, hqP⟩ := mem_Icc.mp hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le hqP
    have hW : 0 ≤ asmZ k ψ r β N Q + Q⁻¹ ^ 3 := by
      have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by
        have : (0 : ℝ) < N := hX0.trans_le hXN
        positivity
      have := asmZ_nonneg k ψ r β (fun _ => ⟨hβ0, hβ1⟩) hY
      exact add_nonneg this (by positivity)
    refine ⟨mul_nonneg hC₁ hW, ?_⟩
    intro m _
    let f : ℕ → ℂ := fun n => corrCoef ψ r β n * (Real.log n : ℂ)
    let l := max ⌊P⌋₊ (m - L)
    let u := min ⌊X⌋₊ m
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hψ1 : ψ = 1 ↔ k + 1 = 1 := by
      have hcond : ψ.conductor = k + 1 := hψ
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
    have hwin : win (selectedShortCoefficient731 P X β χ (k + 1) ψ) (⌊X⌋₊ + 1) L m =
        ∑ n ∈ Ioc l u, f n := by
      unfold win
      have hsub : Ioc l u ⊆ (range (⌊X⌋₊ + 1)).filter (fun n => n ≤ m ∧ m < n + L) := by
        intro n hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro n hn
        have hn' := hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn'
        have hnS : n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ := mem_Ioc.mpr ⟨hn'.1.1, hn'.2.1⟩
        have hn1 : 1 < n := by omega
        have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
        have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
          one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
        have h3 : ((((n : ℝ) ^ (β - 1) / Real.log n : ℝ)) : ℂ) * (Real.log n : ℂ) =
            ((((n : ℝ) ^ (β - 1) : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte, f, corrCoef, hψ1, huniq k hkP ψ hψ,
          hn1, add_mul, sub_mul, ite_mul, zero_mul, hmul, h3]
        split_ifs <;> ring
      · intro n hn hnot
        simp only [mem_filter, mem_range] at hn
        have hnS : n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ := by
          intro h
          apply hnot
          simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at h ⊢
          omega
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte]
    rw [hwin]
    have hLX : (0 : ℝ) ≤ (L : ℝ) + X / P := by positivity
    by_cases hlu : l ≤ u
    · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
      have hb := hw k hkP ψ hψ r β hβ0 hβ1 l u hlu hu
      have hlen : (u : ℝ) - l ≤ L := by
        have h1 : u ≤ l + L := by
          have : u ≤ m := min_le_right _ _
          have : m - L ≤ l := le_max_right _ _
          omega
        have : (u : ℝ) ≤ (l : ℝ) + L := by exact_mod_cast h1
        linarith
      calc ‖∑ n ∈ Ioc l u, f n‖
          ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := hb
        _ ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((L : ℝ) + X / P) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hW)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg hC₁ hW) hLX
  have hsum : (∑ q ∈ Icc 1 ⌊P⌋₊,
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1) ≤
        B * Real.exp (-c / (6 * δ)) := by
    let g : ℕ → ℝ := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1
    have hreindex : (∑ q ∈ Icc 1 ⌊P⌋₊, g q) = ∑ k ∈ range ⌊P⌋₊, g (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ q ∈ Icc 1 ⌊P⌋₊, g q) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, g (k + 1) = C₁ * ∑ k ∈ range ⌊P⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
          (asmZ k ψ r β N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [g, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun ψ : DirichletCharacter ℂ (k + 1) => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    calc _ ≤ C₁ * (C₃ * Real.exp (-c / (6 * δ))) := mul_le_mul_of_nonneg_left hm hC₁
      _ ≤ B * Real.exp (-c / (6 * δ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + 1) hC₃.le)
          (Real.exp_pos _).le
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX0.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num; linarith)
      _ = X := Real.rpow_one X
  let A (q : ℕ) (ψ : DirichletCharacter ℂ q) :=
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)‖ ^ 2)
  have hW := selected_remainder_sum731 χ hp (X := X) (β := β) hP0.le hr hrP
  change (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) =
    mvWtilde β P X χ at hW
  have hW₀ : 0 ≤ mvWtilde β P X χ := by
    rw [← hW]
    exact sum_nonneg fun q _ => finsum_nonneg fun ψ => Real.sqrt_nonneg _
  rw [abs_of_nonneg hW₀, ← hW]
  let K := 10 * Real.pi * Real.sqrt X
  have hrows (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) ≤
        K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 := by
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun ψ => ?_
    obtain ⟨hM₀, hMwin⟩ := hM q hq ψ.1 ψ.2
    exact gallagher_short_window731 hX16 (by linarith) hPX q (mem_Icc.mp hq).1 _ _ hM₀ hMwin
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      sum_le_sum hrows
    _ = K * ∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      (mul_sum _ _ _).symm
    _ ≤ K * (B * Real.exp (-c / (6 * δ))) := mul_le_mul_of_nonneg_left hsum (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

open LeanLab.ExceptionalSet.U1539 (R1)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (exp_neg_le_inv)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (Itilde twistedSing)
open PrimeProduct731 (ordinary_truncation_small731 prime_product_mv_remainder_of_steps731
  excWeight_hasSum731)

/-- Brüdern and Perelli 1998 page 363 case ii b, displays 20 and 21.
An even frequency from the upper half of the scale has a positive major arc
lower bound with the two explicit divisor errors retained. -/
theorem caseIIb_major_lower_task750 (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧
        ∀ X : ℝ, X₀ ≤ X → 1 < X →
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
              (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
              c * X ≤ (R1 P X m).re + A * X * divisorError r P m := by
  obtain ⟨B, cW, δw, hB, hcW, hδw, hW⟩ := selected_mvW_decay_task750 a ha
  obtain ⟨C, hC, hA⟩ := prime_product_mv_remainder_of_steps731
    LeanLab.ExceptionalSet.MVSealedTwins1129.mv_64_tilde_remainder_twin excWeight_hasSum731 a ha
  obtain ⟨s, hs, hS⟩ := Prep1121SingSeries.singSeriesLowerHyp_split
  let H := C * (B + B ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min (min (1 / 100) δw) (s * cW / (96 * H)),
    lt_min (lt_min (by norm_num) hδw) (by positivity), ?_⟩
  intro δ hδ hd
  obtain ⟨⟨hd100, hdw⟩, hdwerr⟩ := by simpa only [lt_min_iff] using hd
  obtain ⟨XA, hA⟩ := hA δ hδ hd100
  obtain ⟨XW, hW⟩ := hW δ hδ hdw
  obtain ⟨XT, hT⟩ := ordinary_truncation_small731 hC (show 0 < s / 16 by positivity) hδ
  refine ⟨s / 8, C, max (max XA XW) XT, by positivity, hC, ?_⟩
  intro X hX₀ hX₁ P r hr hrP hsel m hmhalf hm hev hg hex
  have hX : 0 < X := by linarith
  have hXA : XA ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX₀
  have hXW : XW ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX₀
  have hXT : XT ≤ X := (le_max_right _ _).trans hX₀
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
  obtain ⟨hrz, χ, β, hpr, hsq, hne, hb0, hbcut, hb1, hz, _⟩ :=
    Or.resolve_left hsel (fun h => hrne h.1)
  let _ : NeZero r := hrz
  have hm0 : (0 : ℤ) < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm1 : 1 ≤ m := by omega
  let M := (m.toNat : ℝ) / (m.toNat.totient : ℝ)
  have hφ : 0 < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m.toNat)
  have hM : 1 ≤ M := by
    change 1 ≤ (m.toNat : ℝ) / (m.toNat.totient : ℝ)
    rw [one_le_div hφ]
    exact_mod_cast Nat.totient_le m.toNat
  have hmS : s * X * M / 2 ≤ (m : ℝ) * singSeries m := by
    have hSm := hS m hm1 hev
    change s * M ≤ singSeries m at hSm
    calc
      _ = X / 2 * (s * M) := by ring
      _ ≤ (m : ℝ) * (s * M) := mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSm (by positivity)
  have hA := hA X hXA hX₁ r hr hrne hrP hsel hrz χ β hpr hsq hne hb0 hbcut hb1 hz m hm1 hm hev hg
  have hW := hW X hXW hX₁ r hrz hrP hsel χ β hpr hb0 hbcut hb1 hz
  let W := mvWtilde β P X χ
  let e := Real.exp (-cW / (6 * δ))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcW.le) (by positivity))
  have hWterms := Lemma3MVSplit.w_terms_le W B X 1 e 1 hB.le hX.le zero_le_one le_rfl he he1
    (by simpa only [one_mul] using hW)
  have hesmall : e ≤ 6 * δ / cW := by
    simpa only [e, neg_div, one_div_div] using exp_neg_le_inv (show 0 < cW / (6 * δ) by positivity)
  have hHsmall : H * (6 * δ / cW) ≤ s / 16 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 96 * H)).mp hdwerr
    rw [← mul_div_assoc, div_le_iff₀ hcW]
    nlinarith
  -- The polynomial truncation and the short sum remainder each use the same budget.
  have hWerr : C * M * (W * Real.sqrt X + W ^ 2) ≤ X * M * s / 16 := by
    calc
      _ ≤ C * M * ((B + B ^ 2 * 1) * X * (1 * e)) :=
        mul_le_mul_of_nonneg_left hWterms (by positivity)
      _ = X * M * (H * e) := by dsimp [H]; ring
      _ ≤ X * M * (H * (6 * δ / cW)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesmall hH.le) (by positivity)
      _ ≤ X * M * (s / 16) := mul_le_mul_of_nonneg_left hHsmall (by positivity)
      _ = _ := by ring
  have hTerr : C * (X ^ (1 + δ) / P) ≤ X * M * s / 16 := by
    refine (hT X hXT hX).trans ?_
    have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ s / 16 * X by positivity)
    nlinarith
  have h21 := DQDisplay21P0082.display21_third χ m hm0.ne' hev hex
  have hI := DQDisplay21P0082.Itilde_abs_le β P hb1.le m hm0.le
  have hIprod : |Itilde β P m * twistedSing χ m| ≤ (m : ℝ) * singSeries m / 3 := by
    rw [abs_mul]
    calc
      _ ≤ (m : ℝ) * (singSeries m / 3) := mul_le_mul hI h21 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hA' : |(R1 P X m).re - ((m : ℝ) * singSeries m + Itilde β P m * twistedSing χ m)| ≤
      C * X * divisorError r P m + X * M * s / 8 :=
    hA.trans ((add_le_add (add_le_add le_rfl hTerr) hWerr).trans_eq (by ring))
  exact DQCaseIIbP0082.combine_ii_b s C X M _ _ _ _ _ hs hX.le hM hA' hIprod hmS le_rfl

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

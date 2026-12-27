/-
P0069 page 10, the comparison following display 2.16.
An alternating block gives a counterexample to the lab's three fixed shifts.
The additive moment grows with the block. The paper uses the full shift range.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561dWindowData

namespace LeanLab.BHP1997.Task915Diagonal

open Classical MeasureTheory Set
open scoped BigOperators Interval

private noncomputable def energy (B U : ℕ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ‖∑ m ∈ (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y),
    (-1 : ℂ) ^ m‖ ^ 2

private theorem alternating_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (-1 : ℂ) ^ m) =
      ((-1 : ℂ) ^ a - (-1 : ℂ) ^ b) / 2 := by
  have h := geom_sum_Ico_mul_neg (-1 : ℂ) hab
  linear_combination h / 2

private theorem energy_le_one {B U : ℕ} {g : ℝ → ℝ} {y : ℝ} (hg : 0 ≤ g y) :
    energy B U g y ≤ 1 := by
  let a := max B ⌈y⌉₊
  let b := min U ⌊g y⌋₊ + 1
  have heq : (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y) =
      Finset.Ico a b := by
    ext m
    simp only [a, b, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, max_le_iff,
      Nat.lt_succ_iff, le_min_iff, Nat.ceil_le, Nat.le_floor_iff hg]
    tauto
  unfold energy
  rw [heq]
  by_cases hab : a ≤ b
  · rw [alternating_sum a b hab]
    have hnorm : ‖(((-1 : ℂ) ^ a - (-1 : ℂ) ^ b) / 2)‖ ≤ 1 := by
      rw [norm_div]
      have h := norm_sub_le ((-1 : ℂ) ^ a) ((-1 : ℂ) ^ b)
      simp only [norm_pow, norm_neg, norm_one, one_pow] at h
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith
    nlinarith [norm_nonneg (((-1 : ℂ) ^ a - (-1 : ℂ) ^ b) / 2)]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    norm_num

private theorem energy_integrable (B U : ℕ) {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    IntervalIntegrable (energy B U g) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := ((Finset.Icc B U).card : ℝ) ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    unfold energy
    simp_rw [Finset.sum_filter]
    apply Measurable.pow_const
    apply Measurable.norm
    refine Finset.measurable_sum _ (fun m _ => ?_)
    exact Measurable.ite
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_le measurable_const hg))
      measurable_const measurable_const
  · filter_upwards with y
    unfold energy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbound :
        ‖∑ m ∈ (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y),
          (-1 : ℂ) ^ m‖ ≤ ((Finset.Icc B U).card : ℝ) := by
      apply (norm_sum_le _ _).trans
      simp only [norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le (Finset.Icc B U) _
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

private theorem energy_zero_of_outside {B U : ℕ} {g : ℝ → ℝ} {y : ℝ}
    (h : g y < (B : ℝ) ∨ (U : ℝ) < y) : energy B U g y = 0 := by
  unfold energy
  have heq : (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro m hm hwin
    obtain ⟨hBm, hmU⟩ := Finset.mem_Icc.mp hm
    rcases h with h | h
    · exact (not_le_of_gt h) ((show (B : ℝ) ≤ (m : ℝ) by exact_mod_cast hBm).trans hwin.2)
    · exact (not_le_of_gt h) (hwin.1.trans (by exact_mod_cast hmU))
  simp [heq]

private theorem energy_on_cell {B U k d : ℕ} {g : ℝ → ℝ} {y : ℝ}
    (hB : B ≤ k) (hU : k + d ≤ U) (hlo : (k : ℝ) < y) (hhi : y < (k : ℝ) + 1)
    (hendpoint : ((k + d : ℕ) : ℝ) ≤ g y) (hnext : g y < ((k + d + 1 : ℕ) : ℝ)) :
    energy B U g y =
      ‖∑ m ∈ Finset.Ico (k + 1) (k + d + 1), (-1 : ℂ) ^ m‖ ^ 2 := by
  have heq : (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y) =
      Finset.Ico (k + 1) (k + d + 1) := by
    ext m
    constructor
    · intro hm
      obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
      have h1 : k < m := by exact_mod_cast (hlo.trans_le hmlo)
      have h2 : m < k + d + 1 := by exact_mod_cast (hmhi.trans_lt hnext)
      exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
    · intro hm
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      have hmU : m ≤ U := by omega
      have hmB : B ≤ m := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmB, hmU⟩, ?_, ?_⟩
      · exact hhi.le.trans (by exact_mod_cast h1)
      · exact (show (m : ℝ) ≤ ((k + d : ℕ) : ℝ) by exact_mod_cast (by omega : m ≤ k + d)).trans
          hendpoint
  simp only [energy, heq]

private theorem integral_le_length_mul {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ y ∈ Ioo a b, f y ≤ c) :
    (∫ y in a..b, f y) ≤ (b - a) * c := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on_of_le_Ioo hab hf intervalIntegrable_const h

private theorem integral_ge_length {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ y ∈ Ioo a b, 1 ≤ f y) :
    b - a ≤ ∫ y in a..b, f y := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hf h

private theorem even_cell_zero {B U k d : ℕ} {g : ℝ → ℝ} {y : ℝ}
    (hB : B ≤ k) (hU : k + d ≤ U) (hd : Even d)
    (hlo : (k : ℝ) < y) (hhi : y < (k : ℝ) + 1)
    (he : ((k + d : ℕ) : ℝ) ≤ g y) (hn : g y < ((k + d + 1 : ℕ) : ℝ)) :
    energy B U g y = 0 := by
  rw [energy_on_cell hB hU hlo hhi he hn, alternating_sum _ _ (by omega)]
  have hp : (-1 : ℂ) ^ (k + d + 1) = (-1 : ℂ) ^ (k + 1) := by
    rw [show k + d + 1 = k + 1 + d by omega, pow_add, hd.neg_one_pow, mul_one]
  rw [hp]
  simp

private theorem odd_cell_one {B U k : ℕ} {y : ℝ}
    (hB : B ≤ k) (hU : k + 3 ≤ U) (hlo : (k : ℝ) < y) (hhi : y < (k : ℝ) + 1) :
    energy B U (fun t => t + 3) y = 1 := by
  have he : ((k + 3 : ℕ) : ℝ) ≤ y + 3 := by push_cast; linarith
  have hn : y + 3 < ((k + 3 + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [energy_on_cell hB hU hlo hhi he hn, alternating_sum _ _ (by omega)]
  have hp : (-1 : ℂ) ^ (k + 3 + 1) = -((-1 : ℂ) ^ (k + 1)) := by
    rw [show k + 3 + 1 = k + 1 + 3 by omega, pow_add]
    norm_num
  rw [hp, show ∀ a : ℂ, (a - -a) / 2 = a by intro a; ring]
  simp

private theorem fixed_energy_lower (Y U B L : ℕ)
    (hL : 10 ≤ L) (hLY : L ≤ Y) (hU : U = 2 * Y) (hB : B + L = U) :
    (L : ℝ) - 3 ≤
      ∫ y in ((Y : ℝ) - 3)..(3 * (Y : ℝ) - 3 / 2), energy B U (fun t => t + 3) y := by
  let f := energy B U (fun t => t + 3)
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    energy_integrable B U (by fun_prop) a b
  have hstop : 3 ≤ U := by omega
  have hBstop : B ≤ U - 3 := by omega
  have hBN : (B : ℝ) + (L : ℝ) = (U : ℝ) := by exact_mod_cast hB
  have hYN : (U : ℝ) = 2 * (Y : ℝ) := by exact_mod_cast hU
  have hYL : (L : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hLY
  have hL0 : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  calc
    (L : ℝ) - 3 = ∑ _ ∈ Finset.Ico B (U - 3), (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
        Nat.cast_sub hBstop, Nat.cast_sub hstop]
      push_cast
      linarith
    _ ≤ ∑ k ∈ Finset.Ico B (U - 3), ∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), f y := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hkB, hkU⟩ := Finset.mem_Ico.mp hk
      have h := integral_ge_length (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
        (hf _ _) (fun y hy => by
          change 1 ≤ energy B U (fun t => t + 3) y
          rw [odd_cell_one hkB (by omega) hy.1 (by exact_mod_cast hy.2)])
      rwa [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring] at h
    _ = ∫ y in (B : ℝ)..((U - 3 : ℕ) : ℝ), f y :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hBstop (fun _ _ => hf _ _)
    _ ≤ _ := by
      rw [Nat.cast_sub hstop]
      apply intervalIntegral.integral_mono_interval (by linarith) (by push_cast; linarith)
        (by push_cast; linarith)
      · exact ae_of_all _ fun _ => sq_nonneg _
      · exact hf _ _

private theorem multiplicative_energy_upper (Y U B L d : ℕ)
    (hL : 16 ≤ L) (hY : Y = L ^ 2) (hU : U = 2 * Y) (hB : B + L = U)
    (hd : d ≤ 8) (hde : Even d) :
    (∫ y in ((Y : ℝ) / 2)..(3 * (Y : ℝ)),
      energy B U (fun y => y + y * ((d : ℝ) / (2 * (Y : ℝ)))) y) ≤ 20 := by
  let z := (d : ℝ) / (2 * (Y : ℝ))
  let g (y : ℝ) := y + y * z
  let f := energy B U g
  let η := 4 * (L : ℝ) / (Y : ℝ)
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    energy_integrable B U (by fun_prop) a b
  have hn (y : ℝ) : 0 ≤ f y := sq_nonneg _
  have hL16 : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : 0 < (L : ℝ) := by linarith
  have hYpow : (Y : ℝ) = (L : ℝ) ^ 2 := by exact_mod_cast hY
  have hLY : (L : ℝ) ≤ (Y : ℝ) := by
    rw [hYpow, pow_two]
    exact le_mul_of_one_le_left hL0.le (by linarith)
  have hY0 : 0 < (Y : ℝ) := hL0.trans_le hLY
  have hUN : (U : ℝ) = 2 * (Y : ℝ) := by exact_mod_cast hU
  have hBN : (B : ℝ) + (L : ℝ) = (U : ℝ) := by exact_mod_cast hB
  have hB8 : (Y : ℝ) / 2 ≤ (B : ℝ) - 8 := by linarith
  have hBU : B ≤ U - 8 := by omega
  have hU8 : 8 ≤ U := by omega
  have hU8N : ((U - 8 : ℕ) : ℝ) = (U : ℝ) - 8 := by
    rw [Nat.cast_sub hU8, Nat.cast_ofNat]
  have hdN : (d : ℝ) ≤ 8 := by exact_mod_cast hd
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hηL : η * (L : ℝ) = 4 := by
    dsimp [η]
    rw [hYpow]
    field_simp [hL0.ne']
  have hη1 : η ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hL16 hη0
    linarith
  have hwUpper {y : ℝ} (hy : y ≤ U) : y * z ≤ d := calc
    y * z ≤ (U : ℝ) * z := mul_le_mul_of_nonneg_right hy hz0
    _ = d := by dsimp [z]; rw [hUN]; field_simp
  have hwLower {y : ℝ} (hy : (B : ℝ) ≤ y) : (d : ℝ) - η ≤ y * z := by
    have h1 := mul_le_mul_of_nonneg_right
      (show (U : ℝ) - (L : ℝ) ≤ y by linarith) (Nat.cast_nonneg (α := ℝ) d)
    have h2 := mul_le_mul_of_nonneg_right hdN hL0.le
    have h3 : (d : ℝ) * (U : ℝ) - 8 * (L : ℝ) ≤ y * (d : ℝ) := by nlinarith only [h1, h2]
    have h4 : (d : ℝ) - η = ((d : ℝ) * (U : ℝ) - 8 * (L : ℝ)) / (2 * (Y : ℝ)) := by
      dsimp [η]
      rw [hUN]
      field_simp
      ring
    rw [h4]
    dsimp [z]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have hbnd {y : ℝ} (hy : 0 ≤ y) : f y ≤ 1 := by
    apply energy_le_one
    dsimp [g]
    positivity
  have hLeft : (∫ y in ((Y : ℝ) / 2)..((B : ℝ) - 8), f y) ≤ 0 := by
    have h := integral_le_length_mul hB8 (hf _ _) (c := 0) (fun y hy => by
      apply le_of_eq (energy_zero_of_outside (Or.inl ?_))
      dsimp [g]
      have hw := hwUpper (show y ≤ (U : ℝ) by linarith [hy.2])
      linarith [hy.2])
    simpa only [mul_zero] using h
  have hRight : (∫ y in (U : ℝ)..(3 * (Y : ℝ)), f y) ≤ 0 := by
    have h := integral_le_length_mul (show (U : ℝ) ≤ 3 * (Y : ℝ) by linarith)
      (hf _ _) (c := 0) (fun y hy => le_of_eq (energy_zero_of_outside (Or.inr hy.1)))
    simpa only [mul_zero] using h
  have hLeftEdge : (∫ y in ((B : ℝ) - 8)..(B : ℝ), f y) ≤ 8 := by
    have h := integral_le_length_mul (show (B : ℝ) - 8 ≤ (B : ℝ) by linarith)
      (hf _ _) (c := 1) (fun y hy => hbnd (by linarith [hy.1]))
    linarith
  have hRightEdge : (∫ y in ((U - 8 : ℕ) : ℝ)..(U : ℝ), f y) ≤ 8 := by
    rw [hU8N]
    have h := integral_le_length_mul (show (U : ℝ) - 8 ≤ (U : ℝ) by linarith)
      (hf _ _) (c := 1) (fun y hy => hbnd (by linarith [hy.1]))
    linarith
  have hcell (k : ℕ) (hk : k ∈ Finset.Ico B (U - 8)) :
      (∫ y in (k : ℝ)..((k + 1 : ℕ) : ℝ), f y) ≤ η := by
    obtain ⟨hkB, hkU⟩ := Finset.mem_Ico.mp hk
    have hkBR : (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkB
    have hkUR : (k : ℝ) + 1 ≤ (U : ℝ) := by
      exact_mod_cast (by omega : k + 1 ≤ U)
    have hfirst := integral_le_length_mul (show (k : ℝ) ≤ (k : ℝ) + η by linarith)
      (hf _ _) (c := 1) (fun y hy => hbnd (by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]))
    have hsecond := integral_le_length_mul
      (show (k : ℝ) + η ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith)
      (hf _ _) (c := 0) (fun y hy => by
        have hyhi : y < (k : ℝ) + 1 := by exact_mod_cast hy.2
        have h1 := hwLower (show (B : ℝ) ≤ y by linarith [hy.1])
        have h2 := hwUpper (show y ≤ (U : ℝ) by linarith)
        change energy B U g y ≤ 0
        apply le_of_eq (even_cell_zero hkB (by omega) hde (by linarith [hy.1]) hyhi ?_ ?_)
        · dsimp [g]; push_cast; linarith [hy.1]
        · dsimp [g]; push_cast; linarith)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf (k : ℝ) ((k : ℝ) + η)) (hf ((k : ℝ) + η) (((k + 1 : ℕ) : ℝ)))
    linarith
  have hmid : (∫ y in (B : ℝ)..((U - 8 : ℕ) : ℝ), f y) ≤ 4 := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hBU (fun _ _ => hf _ _)]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hBU, hU8N]
    have bound : (U : ℝ) - 8 - (B : ℝ) ≤ (L : ℝ) := by linarith
    calc
      ((U : ℝ) - 8 - (B : ℝ)) * η ≤ (L : ℝ) * η :=
        mul_le_mul_of_nonneg_right bound hη0
      _ = 4 := by simpa only [mul_comm] using hηL
  have hadd (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b c)
  change (∫ y in ((Y : ℝ) / 2)..(3 * (Y : ℝ)), f y) ≤ 20
  linarith only [hLeft, hLeftEdge, hmid, hRightEdge, hRight,
    hadd ((Y : ℝ) / 2) ((B : ℝ) - 8) (B : ℝ),
    hadd ((Y : ℝ) / 2) (B : ℝ) ((U - 8 : ℕ) : ℝ),
    hadd ((Y : ℝ) / 2) ((U - 8 : ℕ) : ℝ) (U : ℝ),
    hadd ((Y : ℝ) / 2) (U : ℝ) (3 * (Y : ℝ))]

end LeanLab.BHP1997.Task915Diagonal

namespace LeanLab.BHP1997.Task915Diagonal

open Classical Complex MeasureTheory Set Decomp561d
open scoped BigOperators Interval

private noncomputable def coefficient (B U m : ℕ) : ℂ :=
  if m ∈ Finset.Icc B U then (-1 : ℂ) ^ m else 0

private theorem lab_window_identity (Y B U : ℕ) (hB : Y < B) (hU : U = 2 * Y)
    (g : ℝ → ℝ) (a b : ℝ) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)) \ ∅,
      ∫ y in a..b,
        ‖∑ m ∈ (support561 (Y : ℝ)).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y),
          centered561 (Y : ℝ) (coefficient B U) 0 χ m‖ ^ 2) =
      ∫ y in a..b, energy B U g y := by
  have hsingle : (Finset.univ : Finset (DirichletCharacter ℂ 1)) \ ∅ = {1} := by
    ext χ
    refine ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim χ 1), fun _ => ?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ χ, by simp⟩
  rw [hsingle, Finset.sum_singleton]
  apply intervalIntegral.integral_congr
  intro y _
  have hsupport : Finset.Icc B U ⊆ support561 (Y : ℝ) := by
    intro m hm
    obtain ⟨hmB, hmU⟩ := Finset.mem_Icc.mp hm
    unfold support561
    rw [show 2 * (Y : ℝ) = (U : ℝ) by exact_mod_cast hU.symm, Nat.floor_natCast, Nat.floor_natCast]
    exact Finset.mem_Ioc.mpr ⟨hB.trans_le hmB, hmU⟩
  have hchar (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [centered561, hchar, mul_one, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  unfold coefficient energy
  rw [← Finset.sum_filter, Finset.filter_filter]
  have heq : (support561 (Y : ℝ)).filter
      (fun m : ℕ => (y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y) ∧ m ∈ Finset.Icc B U) =
      (Finset.Icc B U).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ g y) := by
    ext m
    simp only [Finset.mem_filter]
    have hm : m ∈ Finset.Icc B U → m ∈ support561 (Y : ℝ) := fun h => hsupport h
    tauto
  rw [heq]

/-- The three fixed multiplicative window moments do not control the fixed
additive window moment in the split of the estimate following display 2.16.
Use a block of alternating signs next to the upper end of the support. -/
theorem diagonal_fixed_window_cover561_false :
    ¬ (∃ K : ℝ, 0 < K ∧ ∀ Y T : ℝ, 1 ≤ Y → 0 < T → T ≤ Y →
      ∀ (b : ℕ → ℂ) (v : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)),
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E,
            ∫ y in (Y - T / 2)..(3 * Y - T / 4),
              ‖∑ m ∈ (support561 Y).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + T / 2),
                centered561 Y b v χ m‖ ^ 2) ≤
          K * (∑ j ∈ Finset.range 3,
                multiplicativeWindowMoment561 Y (T / (6 * Y) * 2 ^ j) b v q E)) := by
  rintro ⟨K, hK, hbound⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (max (16 : ℝ) (60 * K + 3))
  have hL16R : (16 : ℝ) ≤ L := (le_max_left _ _).trans hL.le
  have hL16 : 16 ≤ L := by exact_mod_cast hL16R
  let Y : ℕ := L ^ 2
  let U : ℕ := 2 * Y
  let B : ℕ := U - L
  have hLY : L < Y := by
    dsimp [Y]
    rw [pow_two]
    exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hYB : Y < B := by dsimp [B, U]; omega
  have hBL : B + L = U := by dsimp [B, U]; omega
  have hY6 : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 6 ≤ Y by omega)
  have H := hbound (Y : ℝ) 6 (by linarith) (by norm_num) hY6 (coefficient B U) 0 1 ∅
  have hLower := fixed_energy_lower Y U B L (by omega) hLY.le rfl hBL
  have hleft := lab_window_identity Y B U hYB rfl (fun y => y + 6 / 2)
    ((Y : ℝ) - 6 / 2) (3 * (Y : ℝ) - 6 / 4)
  have hLower' : (L : ℝ) - 3 ≤ ∫ y in ((Y : ℝ) - 6 / 2)..(3 * (Y : ℝ) - 6 / 4),
      energy B U (fun y => y + 6 / 2) y := by
    simpa only [show (6 : ℝ) / 2 = 3 by norm_num, show (6 : ℝ) / 4 = 3 / 2 by norm_num]
      using hLower
  have hdom := (hLower'.trans_eq hleft.symm).trans H
  have hUpper : (∑ j ∈ Finset.range 3,
    multiplicativeWindowMoment561 (Y : ℝ) (6 / (6 * (Y : ℝ)) * 2 ^ j)
      (coefficient B U) 0 1 ∅) ≤ 60 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 3, (20 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        let d : ℕ := 2 * 2 ^ j
        have hd : d ≤ 8 := by
          have hj2 : j ≤ 2 := by
            have hj3 := Finset.mem_range.mp hj
            omega
          have hp : (2 : ℕ) ^ j ≤ 2 ^ (2 : ℕ) := Nat.pow_le_pow_right (by decide) hj2
          dsimp [d]
          norm_num at hp
          omega
        have hde : Even d := ⟨2 ^ j, by dsimp [d]; omega⟩
        have hz : (6 : ℝ) / (6 * (Y : ℝ)) * 2 ^ j = (d : ℝ) / (2 * (Y : ℝ)) := by
          dsimp [d]
          push_cast
          field_simp
        rw [hz, multiplicativeWindowMoment561]
        exact (lab_window_identity Y B U hYB rfl
          (fun y => y + y * ((d : ℝ) / (2 * (Y : ℝ)))) _ _).trans_le
            (multiplicative_energy_upper Y U B L d hL16 rfl rfl hBL hd hde)
      _ = 60 := by norm_num
  have hcomp := hdom.trans (mul_le_mul_of_nonneg_left hUpper hK.le)
  have hbig := (le_max_right (16 : ℝ) (60 * K + 3)).trans_lt hL
  linarith

end LeanLab.BHP1997.Task915Diagonal

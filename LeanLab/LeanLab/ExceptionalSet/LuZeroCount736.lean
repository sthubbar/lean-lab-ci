import LeanLab.ExceptionalSet.SPLIT_s5_S5_01d_count
import LeanLab.HardyLittlewood1923.U1482ZeroCount

/-!
Lu 2010, page 2369, display 39, the preliminary bound for the number of zeros.
https://doi.org/10.1016/j.jnt.2010.03.017
Uses the proved unit-height zero count and the multiplicity label of each exponent.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset
open LeanLab.ExceptionalSet.Lu2010Formula63 (Exponent)
open LeanLab.ExceptionalSet.SplitS5LuZerosFinite (order_ne_top)
open LeanLab.ExceptionalSet.SplitS5LuZerosCount (leaf_zero_count_modulus)
open LeanLab.HardyLittlewood1923.U1479 (mult IsNTZero)

/-- The multiplicity count for Lu's family of a fixed modulus. -/
theorem leaf_zero_count_modulus_exact : type_of% @leaf_zero_count_modulus := by
  classical
  obtain ⟨A, hA, hunit⟩ := LeanLab.HardyLittlewood1923.U1482.zeroCountUnit
  refine ⟨A, hA, fun q hq T hT s hs => ?_⟩
  let _ : NeZero q := ⟨by omega⟩
  let char : Exponent → DirichletCharacter ℂ q := fun x =>
    if h : x.modulus = q then h ▸ x.character else 1
  have hdata (x : Exponent) (hx : x ∈ s) :
      (char x).IsPrimitive ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        (x.label : ℕ∞) < analyticOrderAt (char x).LFunction x.rho := by
    obtain ⟨hmod, h0, h1, hheight, hlabel⟩ := hs x hx
    refine ⟨?_, h0, h1, hheight, ?_⟩
    · obtain ⟨l, q', hp, χ, hprim, ρ, hb0, hb1⟩ := x
      dsimp at hmod
      subst q'
      simpa [char] using hprim
    · obtain ⟨l, q', hp, χ, hprim, ρ, hb0, hb1⟩ := x
      dsimp at hmod
      subst q'
      simpa [char] using hlabel
  have hfin : (univ : Finset (DirichletCharacter ℂ q)).card ≤ q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le q
  have hbound (χ : DirichletCharacter ℂ q) :
      ((s.filter fun x => char x = χ).card : ℝ) ≤ A * ((T + 1) * Real.log (q * (T + 2))) := by
    let v := s.filter fun x => char x = χ
    by_cases hv : v.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hv
      change (v.card : ℝ) ≤ _
      rw [hv, card_empty, Nat.cast_zero]
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact mul_nonneg hA (mul_nonneg (by linarith)
        (Real.log_nonneg (by nlinarith)))
    obtain ⟨x, hx⟩ := hv
    have hχ : χ.IsPrimitive := (mem_filter.mp hx).2 ▸ (hdata x (mem_filter.mp hx).1).1
    have hvwrap (x : Exponent) (hx : x ∈ v) :
        IsNTZero χ x.rho ∧ |x.rho.im| ≤ T ∧
          x.label < analyticOrderNatAt χ.LFunction x.rho := by
      obtain ⟨_, h0, h1, hheight, hlabel⟩ := hdata x (mem_filter.mp hx).1
      rw [(mem_filter.mp hx).2] at hlabel
      have hz : χ.LFunction x.rho = 0 := by
        by_contra hn
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hn)] at hlabel
        exact (not_lt_of_ge zero_le) hlabel
      have htop := order_ne_top q χ x.rho
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      refine ⟨⟨hz, h0, h1⟩, hheight, ?_⟩
      rw [show analyticOrderNatAt χ.LFunction x.rho = n by
        change (analyticOrderAt χ.LFunction x.rho).toNat = n
        rw [← hn]
        simp]
      rw [← hn] at hlabel
      exact_mod_cast hlabel
    let w := v.image Exponent.rho
    have hw (ρ : ℂ) (hρ : ρ ∈ w) : IsNTZero χ ρ ∧ |ρ.im| ≤ T := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hρ
      exact ⟨(hvwrap x hx).1, (hvwrap x hx).2.1⟩
    have hcard (ρ : ℂ) (hρ : ρ ∈ w) :
        ((v.filter fun x => x.rho = ρ).card : ℝ) ≤ mult χ ρ := by
      let u := v.filter fun x => x.rho = ρ
      have hmaps (x : Exponent) (hx : x ∈ u) :
          x.label ∈ range (analyticOrderNatAt χ.LFunction ρ) := by
        exact mem_range.mpr ((mem_filter.mp hx).2 ▸ (hvwrap x (mem_filter.mp hx).1).2.2)
      have hinj : Set.InjOn Exponent.label ↑u := by
        intro x hx y hy he
        have hxρ := (mem_filter.mp (show x ∈ u from hx)).2
        have hyρ := (mem_filter.mp (show y ∈ u from hy)).2
        have hxc := (mem_filter.mp (mem_filter.mp (show x ∈ u from hx)).1).2
        have hyc := (mem_filter.mp (mem_filter.mp (show y ∈ u from hy)).1).2
        have hxq := (hs x (mem_filter.mp (mem_filter.mp (show x ∈ u from hx)).1).1).1
        have hyq := (hs y (mem_filter.mp (mem_filter.mp (show y ∈ u from hy)).1).1).1
        obtain ⟨lx, qx, hpx, χx, hprimx, ρx, hx0, hx1⟩ := x
        obtain ⟨ly, qy, hpy, χy, hprimy, ρy, hy0, hy1⟩ := y
        dsimp at hxq hyq hxρ hyρ he
        subst qx qy ρx ρy ly
        simp [char] at hxc hyc
        subst χx χy
        rfl
      have hc := Finset.card_le_card_of_injOn Exponent.label hmaps hinj
      simpa only [Finset.card_range, mult, Nat.cast_le] using (show (u.card : ℝ) ≤
        ((range (analyticOrderNatAt χ.LFunction ρ)).card : ℝ) by exact_mod_cast hc)
    have hcount : (v.card : ℝ) ≤ ∑ ρ ∈ w, mult χ ρ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Exponent.rho)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      push_cast
      exact sum_le_sum hcard
    have hmaps (ρ : ℂ) (hρ : ρ ∈ w) : ⌊|ρ.im|⌋₊ ∈ range (⌊T⌋₊ + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (hw ρ hρ).2))
    refine hcount.trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hwindow (j : ℕ) (hj : j ∈ range (⌊T⌋₊ + 1)) :
        (∑ ρ ∈ w.filter (fun ρ => ⌊|ρ.im|⌋₊ = j), mult χ ρ) ≤
          A * Real.log (q * (T + 2)) := by
      have hjT : (j : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))).trans
        (Nat.floor_le hT)
      have hb := (hunit q χ hχ j (Nat.cast_nonneg j)).2
        (w.filter (fun ρ => ⌊|ρ.im|⌋₊ = j)) (fun ρ hρ => by
          obtain ⟨hρw, hρj⟩ := mem_filter.mp hρ
          refine ⟨(hw ρ hρw).1, ?_, ?_⟩
          · rw [← hρj]
            exact Nat.floor_le (abs_nonneg _)
          · rw [← hρj]
            exact (Nat.lt_floor_add_one _).le)
      exact hb.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q))) hA)
    calc
      _ ≤ ∑ _j ∈ range (⌊T⌋₊ + 1), A * Real.log (q * (T + 2)) := sum_le_sum hwindow
      _ = (⌊T⌋₊ + 1 : ℕ) * (A * Real.log (q * (T + 2))) := by
        rw [sum_const, nsmul_eq_mul, card_range]
      _ ≤ _ := by
        have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hlog : 0 ≤ Real.log (q * (T + 2)) := Real.log_nonneg (by nlinarith)
        have hf : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
          push_cast
          linarith [Nat.floor_le hT]
        convert mul_le_mul_of_nonneg_right hf (mul_nonneg hA hlog) using 1
        all_goals ring
  rw [Finset.card_eq_sum_card_fiberwise (f := char) (fun _ _ => Finset.mem_univ _)]
  push_cast
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (T + 2)) := Real.log_nonneg (by nlinarith)
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, A * ((T + 1) * Real.log (q * (T + 2))) :=
      sum_le_sum (fun χ _ => hbound χ)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc := mul_le_mul_of_nonneg_right (show ((univ : Finset
        (DirichletCharacter ℂ q)).card : ℝ) ≤ q by exact_mod_cast hfin)
        (mul_nonneg hA (mul_nonneg (show 0 ≤ T + 1 by linarith) hlog))
      convert hc using 1
      all_goals ring

open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet.SplitS5LuZerosFinite
open LeanLab.ExceptionalSet.SplitS5LuZerosCount (term_le)

/-- The relevant zero family of Lu has size bounded by a constant times the square root. -/
theorem leaf_zero_count_sqrt_exact :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((luFamilyH height39 N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := leaf_zero_count_modulus_exact
  refine ⟨C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)), by positivity, 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set F := luFamilyH height39 N with hF
  have hFmem : ∀ x ∈ F, x ∈ luZeroSet (height39 N) N := by
    intro x hx
    have hfin := luZeroSet_finite (height39 N) N
    rw [hF] at hx
    unfold luFamilyH at hx
    rw [dite_eq_left_of_eq_true (eq_true hfin)] at hx
    exact hfin.mem_toFinset.mp hx
  set B := ⌊PP N⌋₊ with hB
  have hmaps : ∀ x ∈ F, x.modulus ∈ Finset.Icc 1 B := by
    intro x hx
    have h := hFmem x hx
    refine Finset.mem_Icc.mpr ⟨x.modulus_pos, ?_⟩
    exact Nat.le_floor h.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  set A := 16 * (N : ℝ) ^ (1 / 4 : ℝ) with hA
  have hterm : ∀ q ∈ Finset.Icc 1 B,
      ((F.filter (fun x => x.modulus = q)).card : ℝ) ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hq
    have hqP : (q : ℝ) ≤ PP N := by
      have h0 : 0 ≤ PP N := by unfold PP; positivity
      exact le_trans (by exact_mod_cast hqB) (Nat.floor_le h0)
    have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
    have h := hcount q hq1 (height39 N q) hT0 (F.filter (fun x => x.modulus = q)) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hm := hFmem x hx.1
      rw [← hx.2]
      exact ⟨rfl, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩)
    refine le_trans h ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← mul_assoc]
    exact term_le (by exact_mod_cast hN) hq1 hqP
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBle : (B : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h0 : 0 ≤ PP N := by unfold PP; positivity
    refine le_trans (Nat.floor_le h0) ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hA12 : A ^ (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hA, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
    norm_num
  have hprod : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hC' : 0 ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by positivity
  calc (B : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ))))
      ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hBle hC'
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [hA12, hA]; ring
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]

end LeanLab.ExceptionalSet.Task736

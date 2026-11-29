import LeanLab.ExceptionalSet.PintzAlthofer2026Model

/-!
The cut arc at nonpositive frequencies in Pintz and Althöfer page 8.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta

/-- The cut arc coefficient as an integral for every integer frequency. -/
theorem cut_arc_coeff_int (X δ : ℝ) (hδ : δ ≤ 1 / 2) (n : ℤ) :
    fourierCoeff (hArc X δ) n =
      ∫ β in Set.Ioc (-δ) δ, LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt X n β := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2))]
  have hcongr : ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1), fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)) • hArc X δ x =
      ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
        Set.indicator (Set.Ioc (-δ) δ) (LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt X n) x := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    unfold hArc
    rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
    unfold gArc
    by_cases h : x ∈ Set.Ioc (-δ) δ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, fourier_coe_apply]
      unfold prof LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) ∩ Set.Ioc (-δ) δ = Set.Ioc (-δ) δ := by
    apply Set.inter_eq_right.2
    intro x hx
    simp only [Set.mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  rw [hsub]
  simp

/-- A nonpositive coefficient of the cut profile consists entirely of the omitted tails. -/
theorem nonpositive_cut_arc_coeff {X δ : ℝ} (hX : 0 < X) (hδ : 0 < δ)
    (hhalf : δ ≤ 1 / 2) {n : ℤ} (hn : n ≤ 0) :
    ‖fourierCoeff (hArc X δ) n‖ ≤ 1 / (2 * π^2 * δ) := by
  have hvan : (∫ β, mInt X n β) = 0 := beta_integral_nonpos hX (by exact_mod_cast hn)
  have ht := tail_bound hX hδ (n : ℝ)
  rw [hvan, zero_sub, norm_neg] at ht
  rwa [cut_arc_coeff_int X δ hhalf n]


/-- Across a complete period the squared Ramanujan sum has mean φ(q). -/
theorem ramanujan_complete_second_moment {q : ℕ} (hq : 0 < q) :
    ∑ n ∈ range q, (LeanLab.HeathBrown1985.ramanujan q n)^2 =
      (q : ℝ) * q.totient := by
  classical
  let S := (range q).filter (fun a => a.Coprime q)
  let I : Finset ℤ := S.image Nat.cast
  have he (n : ℕ) : (∑ k ∈ I, (1:ℂ) * LeanLab.PNTPort.LargeSieve.e (k * n / q)) =
      (LeanLab.HeathBrown1985.ramanujan q n : ℂ) := by
    dsimp only [I]
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simpa [S, mul_comm (n : ℝ)] using LeanLab.PNTPort.Vinogradov.ramanujan_sum hq n
  have hr (b : ℕ) : LeanLab.PNTPort.LargeSieve.resSum I (fun _ => 1) q b =
      if b ∈ S then 1 else 0 := by
    unfold LeanLab.PNTPort.LargeSieve.resSum
    have hf : I.filter (fun n => n % (q : ℤ) = b) =
        if b ∈ S then {(b:ℤ)} else ∅ := by
      ext z
      by_cases hb : b ∈ S
      · simp only [hb, ite_true, mem_singleton, mem_filter]
        constructor
        · rintro ⟨hz, hm⟩
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
          have hal : a < q := mem_range.mp (mem_filter.mp ha).1
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hal)] at hm
        · rintro rfl
          exact ⟨mem_image.mpr ⟨b, hb, rfl⟩,
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp (mem_filter.mp hb).1)⟩
      · simp only [hb, ite_false, notMem_empty, iff_false, mem_filter]
        rintro ⟨hz, hm⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        have hal : a < q := mem_range.mp (mem_filter.mp ha).1
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hal)] at hm
        exact hb ((Nat.cast_inj.mp hm) ▸ ha)
    rw [hf]
    split_ifs <;> simp
  have hs : S.card = q.totient := by
    simp only [S, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hp := LeanLab.PNTPort.LargeSieve.parseval_mod I (fun _ => 1) hq
  simp_rw [he,hr] at hp
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  convert hp using 2
  rw [← hs]
  have hr' (b : ℕ) : ‖(if b ∈ S then (1:ℂ) else 0)‖^2 =
      if b ∈ S then (1:ℝ) else 0 := by split_ifs <;> simp
  simp_rw [hr']
  rw [← Finset.sum_filter]
  have heq : (range q).filter (fun b => b ∈ S) = S := by
    ext a
    simp only [S, mem_filter, mem_range]
    tauto
  simp [heq]


/-- Each complete block of negative indices contributes at most q φ(q) times the squared tail bound. -/
theorem negative_arc_energy_block {q : ℕ} (hq : 0 < q) (k : ℕ) {X δ : ℝ}
    (hX : 0 < X) (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    ∑ j ∈ range q, ‖fourierCoeff (fun z : AddCircle (1 : ℝ) =>
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          hArc X δ (z - (((a:ℝ)/q:ℝ):AddCircle (1 : ℝ)))) (-((k*q+j : ℕ):ℤ))‖^2 ≤
      (q : ℝ) * q.totient * (1 / (2*π^2*δ))^2 := by
  let S := (range q).filter (fun a => a.Coprime q)
  let F := fun (a : ℕ) (z : AddCircle (1 : ℝ)) => hArc X δ (z - (((a:ℝ)/q:ℝ):AddCircle (1 : ℝ)))
  have hA : (fun z => ∑ a ∈ S, F a z) = ∑ a ∈ S, F a := by
    funext z
    simp [Finset.sum_apply]
  have hfactor (m : ℕ) : fourierCoeff (fun z => ∑ a ∈ S, F a z) (-(m:ℤ)) =
      (LeanLab.HeathBrown1985.ramanujan q m : ℂ) * fourierCoeff (hArc X δ) (-(m:ℤ)) := by
    rw [hA, fourierCoeff.sum _ _ (fun a _ => (memLp_translate (memLp_hArc hX δ) _).integrable one_le_two),
      Finset.sum_apply]
    simp only [fourierCoeff_translate, neg_neg, ← Finset.sum_mul]
    have hc := congrArg (starRingEnd ℂ) (ramanujan_neg hq m)
    simpa only [map_sum, fourier_neg, Complex.conj_conj, Complex.conj_ofReal] using
      congrArg (fun z => z * fourierCoeff (hArc X δ) (-(m:ℤ))) hc
  have hper (j : ℕ) : LeanLab.HeathBrown1985.ramanujan q (k*q+j) =
      LeanLab.HeathBrown1985.ramanujan q j := by
    simp [LeanLab.HeathBrown1985.ramanujan, Nat.add_comm (k*q) j]
  rw [← ramanujan_complete_second_moment hq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  change ‖fourierCoeff (fun z => ∑ a ∈ S, F a z) _‖^2 ≤ _
  rw [hfactor, norm_mul, mul_pow, hper, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  gcongr
  exact nonpositive_cut_arc_coeff hX hδ hhalf (by omega)


/-- Below the inverse cutoff the negative energy has order φ(q) δ⁻³. -/
theorem negative_arc_near_energy {q : ℕ} (hq : 0 < q) (K : ℕ) {X δ : ℝ}
    (hX : 0 < X) (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (hK : (K : ℝ) * q ≤ 1/δ) :
    ∑ j ∈ range (K*q), ‖fourierCoeff (fun z : AddCircle (1 : ℝ) =>
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          hArc X δ (z - (((a:ℝ)/q:ℝ):AddCircle (1 : ℝ)))) (-(j:ℤ))‖^2 ≤
      (q.totient : ℝ) / (4*π^4*δ^3) := by
  let f := fun j : ℕ => ‖fourierCoeff (fun z : AddCircle (1 : ℝ) =>
      ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        hArc X δ (z - (((a:ℝ)/q:ℝ):AddCircle (1 : ℝ)))) (-(j:ℤ))‖^2
  let B := (q : ℝ) * q.totient * (1 / (2*π^2*δ))^2
  have hh (k : ℕ) : ∑ j ∈ range (k*q), f j ≤ (k:ℝ) * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (negative_arc_energy_block hq k hX hδ hhalf)
  apply (hh K).trans
  calc (K : ℝ) * B = ((K : ℝ)*q) * (q.totient * (1 / (2*π^2*δ))^2) := by dsimp [B]; ring
       _ ≤ (1/δ) * (q.totient * (1 / (2*π^2*δ))^2) :=
         mul_le_mul_of_nonneg_right hK (by positivity)
       _ = _ := by field_simp; ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative

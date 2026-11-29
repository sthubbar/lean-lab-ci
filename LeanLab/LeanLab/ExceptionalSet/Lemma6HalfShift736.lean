import LeanLab.ExceptionalSet.Feed1122LeafR1TrivialBound
import LeanLab.ExceptionalSet.MajorSupplyJ200
import Mathlib.Data.Int.GCD

/-!
A half period comparison for the odd major arc coefficient in Lemma 6.
Brudern and Perelli 1998, pages 357 and 366, displays 7 and 28.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open MeasureTheory Finset
open LeanLab.ExceptionalSet.U1539

/-- An odd coefficient is the weighted difference of the original and
half translated major arc indicators on one half of the period. -/
theorem R1_odd_half_shift (P X : ℝ) (hP : 2 ≤ P) (m : ℤ) (hm : Odd m) :
    R1 P X m =
      ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
        ((majorArcs P X).indicator (fun _ => (1 : ℂ)) α -
          (majorArcs P X).indicator (fun _ => (1 : ℂ)) (α + 1 / 2)) *
          (Sp P X α ^ 2 * eC (-(α * m))) := by
  classical
  have he (k : ℤ) (hk : Odd k) : eC ((k : ℝ) / 2) = -1 := by
    unfold eC
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / 2 : ℝ) : ℂ) =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk.neg_one_zpow]
  have hp (α : ℝ) : Sp P X (α + 1 / 2) = -Sp P X α := by
    unfold Sp
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hpPrime⟩
    have hp2 : 2 < p := (Nat.le_floor (n := 2) (by exact_mod_cast hP)).trans_lt
      (Finset.mem_Ioc.mp hp).1
    have hpOdd : Odd (p : ℤ) := by exact_mod_cast hpPrime.odd_of_ne_two hp2.ne'
    have hcast : ((p : ℤ) : ℝ) = (p : ℝ) := Int.cast_natCast _
    rw [show (α + 1 / 2) * (p : ℝ) = α * p + (p : ℝ) / 2 by ring,
      r1p_eC_add, ← hcast, he _ hpOdd]
    ring
  let g : ℝ → ℂ := fun α => Sp P X α ^ 2 * eC (-(α * m))
  let f : ℝ → ℂ := (majorArcs P X).indicator g
  have hg : Continuous g := by
    unfold g Sp eC
    fun_prop
  have hα (α : ℝ) : g (α + 1 / 2) = -g α := by
    dsimp [g]
    rw [hp, neg_sq, show -((α + 1 / 2) * (m : ℝ)) = -(α * m) + ((-m : ℤ) : ℝ) / 2 by
      push_cast; ring, r1p_eC_add, he _ hm.neg]
    ring
  have hmeas : MeasurableSet (majorArcs P X) := PrimeKernel264.measurableSet_majorArcs P X
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    have hga : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
    exact ⟨hga.1.indicator hmeas, hga.2.indicator hmeas⟩
  have hR : R1 P X m = ∫ α in (0 : ℝ)..1, f α := by
    rw [← MajorSupplyJ200.major_hcheck, hcheck]
    apply intervalIntegral.integral_congr
    intro α _
    change _ = (majorArcs P X).indicator g α
    by_cases ha : α ∈ majorArcs P X <;> simp [ha, g]
  have htrans : (∫ α in (0 : ℝ)..(1 / 2 : ℝ), f (α + 1 / 2)) =
      ∫ α in (1 / 2 : ℝ)..1, f α := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  have hitrans : IntervalIntegrable (fun α => f (α + 1 / 2)) volume 0 (1 / 2) := by
    convert (hi (1 / 2) 1).comp_add_right (1 / 2) using 1 <;> norm_num
  rw [hR, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1),
    ← htrans, ← intervalIntegral.integral_add (hi 0 (1 / 2)) hitrans]
  apply intervalIntegral.integral_congr
  intro α _
  change f α + f (α + 1 / 2) =
    ((majorArcs P X).indicator (fun _ => (1 : ℂ)) α -
      (majorArcs P X).indicator (fun _ => (1 : ℂ)) (α + 1 / 2)) * g α
  simp only [f, Set.indicator_apply, hα]
  split_ifs <;> ring

/-- Halving the arc parameter ensures that translation by a half period
lands in an arc for the original parameter. -/
theorem majorArcs_half_shift (P X α : ℝ) (h : α ∈ majorArcs (P / 2) X) :
    α + 1 / 2 ∈ majorArcs P X := by
  rcases h with ⟨q, a, hq, hqP, _, ha⟩
  have hqpos : (0 : ℤ) < 2 * (q : ℤ) := by omega
  obtain ⟨g, b, r, hg, hcop, hb, hr⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right (2 * a + q) hqpos.ne')
  have hgpos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  have hrpos : 0 < r := pos_of_mul_pos_left (hr ▸ hqpos) hgpos.le
  have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hrpos.le
  have hcast : (2 : ℝ) * (q : ℝ) = (r.toNat : ℝ) * (g : ℝ) := by
    exact_mod_cast (show (2 : ℤ) * (q : ℤ) = (r.toNat : ℤ) * (g : ℤ) by simpa [hrnat] using hr)
  have hbcast : (2 : ℝ) * (a : ℝ) + (q : ℝ) = (b : ℝ) * (g : ℝ) := by exact_mod_cast hb
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr1 : 1 ≤ r.toNat := by omega
  have hrg : (r.toNat : ℝ) ≤ (r.toNat : ℝ) * g :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hg1
  refine ⟨r.toNat, b, hr1, ?_, by simpa [hrnat] using hcop, ?_⟩
  · linarith
  · calc
      _ ≤ (g : ℝ) * |(r.toNat : ℝ) * (α + 1 / 2) - b| :=
        le_mul_of_one_le_left (abs_nonneg _) hg1
      _ = |2 * ((q : ℝ) * α - a)| := by
        rw [← abs_of_nonneg (show (0 : ℝ) ≤ g by positivity), ← abs_mul]
        congr 1
        linear_combination -(α + 1 / 2) * hcast + hbcast
      _ = 2 * |(q : ℝ) * α - a| := by rw [abs_mul, abs_two]
      _ ≤ P / X := by linarith [show 2 * ((P / 2) / X) = P / X by ring]

/-- A disagreement of the two indicators lies outside both major arcs
with the halved parameter. -/
theorem majorArcs_half_shift_disagreement (P X α : ℝ) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (h : ¬ (α ∈ majorArcs P X ↔ α + 1 / 2 ∈ majorArcs P X)) :
    α ∉ majorArcs (P / 2) X ∧ α + 1 / 2 ∉ majorArcs (P / 2) X := by
  have hmono {u : ℝ} (hu : u ∈ majorArcs (P / 2) X) : u ∈ majorArcs P X := by
    rcases hu with ⟨q, a, hq, hqP, hg, ha⟩
    have hPP : P / 2 ≤ P := by linarith
    exact ⟨q, a, hq, hqP.trans hPP, hg, ha.trans (div_le_div_of_nonneg_right hPP hX)⟩
  constructor
  · intro ha
    exact h ⟨fun _ => majorArcs_half_shift P X α ha, fun _ => hmono ha⟩
  · intro hb
    have hb' : α + 1 ∈ majorArcs P X := by
      convert majorArcs_half_shift P X (α + 1 / 2) hb using 1
      ring
    have ha : α ∈ majorArcs P X := Eq.mp (MajorSupplyJ200.majorArcs_periodic P X α) hb'
    exact h ⟨fun _ => hmono hb, fun _ => ha⟩

/-- The original major arcs need not be invariant under a half period shift. -/
theorem majorArcs_half_shift_counterexample :
    (3 / 200 : ℝ) ∈ majorArcs 2 100 ∧ ((3 / 200 : ℝ) + 1 / 2) ∉ majorArcs 2 100 := by
  constructor
  · refine ⟨1, 0, by decide, by norm_num, by decide, ?_⟩
    norm_num
  · rintro ⟨q, a, hq, hq2, _, hclose⟩
    have hq2' : q ≤ 2 := by exact_mod_cast hq2
    have ha := abs_le.mp hclose
    interval_cases q
    · norm_num at ha
      have hlo : (0 : ℝ) < a := by linarith [ha.2]
      have hhi : (a : ℝ) < 1 := by linarith [ha.1]
      have hlo' : (0 : ℤ) < a := by exact_mod_cast hlo
      have hhi' : a < (1 : ℤ) := by exact_mod_cast hhi
      omega
    · norm_num at ha
      have hlo : (1 : ℝ) < a := by linarith [ha.2]
      have hhi : (a : ℝ) < 2 := by linarith [ha.1]
      have hlo' : (1 : ℤ) < a := by exact_mod_cast hlo
      have hhi' : a < (2 : ℤ) := by exact_mod_cast hhi
      omega

example : R1 2 100 1 =
    ∫ α in (0 : ℝ)..(1 / 2 : ℝ),
      ((majorArcs 2 100).indicator (fun _ => (1 : ℂ)) α -
        (majorArcs 2 100).indicator (fun _ => (1 : ℂ)) (α + 1 / 2)) *
        (Sp 2 100 α ^ 2 * eC (-(α * (1 : ℤ)))) :=
  R1_odd_half_shift 2 100 le_rfl 1 (by decide)

example : (0 : ℝ) + 1 / 2 ∈ majorArcs 2 100 :=
  majorArcs_half_shift 2 100 0 (by
    refine ⟨1, 0, by decide, by norm_num, by decide, ?_⟩
    norm_num)

example : (3 / 200 : ℝ) ∉ majorArcs (2 / 2) 100 ∧
    ((3 / 200 : ℝ) + 1 / 2) ∉ majorArcs (2 / 2) 100 :=
  majorArcs_half_shift_disagreement 2 100 (3 / 200) (by norm_num) (by norm_num)
    (fun h => majorArcs_half_shift_counterexample.2 (h.mp majorArcs_half_shift_counterexample.1))

end LeanLab.ExceptionalSet.Task736

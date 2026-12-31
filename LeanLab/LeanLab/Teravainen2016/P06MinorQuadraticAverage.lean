/-
Mikawa, DOI 10.21099/tkbjm/1496164156, pages 359 to 360, displays 21 to 24.
Used in Teräväinen, arXiv:1611.08585v2, display 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorMikawa
import LeanLab.Teravainen2016.TypeIIQuadraticKernel

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e dist0 dist0_neg)

namespace LeanLab.Teravainen2016.P06

/-- Bound the Fejér weighted quadratic average by the rational kernel
after Cauchy Schwarz and differencing in the quadratic variable. -/
theorem typeII_quadratic_fejer_average_le {A B : ℤ} (hAB : A ≤ B)
    (J H : ℕ) (hH : 0 < H) (w : ℕ → ℝ) (hw : ∀ j ∈ Icc 1 J, 0 ≤ w j)
    {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let D := (B - A).toNat
    let Y := 1 + (D : ℝ)
    let T := 2 * D * J * H
    let K := Real.sqrt (((T : ℝ) * (1 + Real.log T) ^ 16) *
      (Y * ((T : ℝ) / q + 1) * (4 * Y + q * (1 + Real.log q))))
    (∑ j ∈ Icc 1 J, w j *
      ∑ d ∈ Ioc A B, ‖∑ n ∈ range H, e ((n : ℝ) * (α * j * (d : ℝ) ^ 2))‖ ^ 2 / (H : ℝ)) ≤
      D * (∑ j ∈ Icc 1 J, w j) + 2 *
        Real.sqrt (((H : ℝ) * ∑ j ∈ Icc 1 J, w j ^ 2) * ((J : ℝ) * H * Y + 2 * K)) := by
  intro D Y T K
  let P := Ioc A B
  let S := Icc 1 J
  let U := Icc 1 H
  let Z (j h : ℕ) := ∑ d ∈ P, e (α * j * h * (d : ℝ) ^ 2)
  let W (g j h : ℕ) := G Y (α * (2 * g * j * h))
  have hD : (D : ℤ) = B - A := Int.toNat_of_nonneg (sub_nonneg.mpr hAB)
  have hYr : Y = 1 + ((B : ℝ) - A) := by
    have hc : (D : ℝ) = (B : ℝ) - A := by exact_mod_cast hD
    simp [Y, hc]
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hP : P.card = D := Int.card_Ioc A B
  have hfejer (j : ℕ) : (∑ d ∈ P,
        ‖∑ n ∈ range H, e ((n : ℝ) * (α * j * (d : ℝ) ^ 2))‖ ^ 2 / (H : ℝ)) ≤
      D + 2 * ∑ h ∈ U, ‖Z j h‖ := by
    have he := typeII_fejer_sum_le P (fun d => α * j * (d : ℝ) ^ 2) H hH
    rw [hP] at he
    refine he.trans_eq ?_
    dsimp [U, Z]
    congr 2
    refine sum_congr rfl fun h _ => ?_
    congr 1
    refine sum_congr rfl fun d _ => ?_
    congr 1
    ring
  have hdiff (j h : ℕ) : ‖Z j h‖ ^ 2 ≤ Y + 2 * ∑ g ∈ Icc 1 D, W g j h := by
    let F (g : ℤ) := G Y (2 * (α * j * h) * (g : ℝ))
    have hz : F 0 = Y := by simp [F, LeanLab.PNTPort.Vinogradov.G, dist0]
    have hs (g : ℤ) : F (-g) = F g := by
      simp only [F, Int.cast_neg, mul_neg, LeanLab.PNTPort.Vinogradov.G, dist0_neg]
    have hpos : (∑ g ∈ Ioc (0 : ℤ) (D : ℤ), F g) = ∑ g ∈ Icc 1 D, W g j h := by
      symm
      refine sum_bij (fun g _ => (g : ℤ)) ?_ ?_ ?_ ?_
      · intro g hg
        have hm := mem_Icc.mp hg
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro g _ k _ he
        exact_mod_cast he
      · intro g hg
        have hm := mem_Ioc.mp hg
        exact ⟨g.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg hm.1.le⟩
      · intro g _
        dsimp [W, F]
        rw [Int.cast_natCast]
        congr 1
        ring
    have hneg : (∑ g ∈ Ioc (-(D : ℤ) - 1) (-1 : ℤ), F g) =
        ∑ g ∈ Ioc (0 : ℤ) (D : ℤ), F g := by
      refine sum_bij (fun g _ => -g) ?_ ?_ ?_ (fun g _ => (hs g).symm)
      · intro g hg
        have hm := mem_Ioc.mp hg
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro g _ k _ he
        exact neg_inj.mp he
      · intro g hg
        have hm := mem_Ioc.mp hg
        exact ⟨-g, mem_Ioc.mpr ⟨by omega, by omega⟩, neg_neg g⟩
    have hsplit : Icc (A - B) (B - A) =
        Ioc (-(D : ℤ) - 1) (0 : ℤ) ∪ Ioc 0 (D : ℤ) := by
      rw [Ioc_union_Ioc_eq_Ioc (by omega) (Int.natCast_nonneg D), hD]
      ext g
      simp only [mem_Icc, mem_Ioc]
      omega
    have hsplit' : Ioc (-(D : ℤ) - 1) (0 : ℤ) =
        Ioc (-(D : ℤ) - 1) (-1 : ℤ) ∪ Ioc (-1) (0 : ℤ) :=
      (Ioc_union_Ioc_eq_Ioc (by omega) (by decide)).symm
    have hzero : Ioc (-1 : ℤ) 0 = {0} := by
      ext z
      simp only [mem_Ioc, mem_singleton]
      omega
    have he := typeII_quadratic_phase_sq_le hAB (α * j * h)
    change ‖Z j h‖ ^ 2 ≤ _ at he
    rw [← hYr] at he
    refine he.trans_eq ?_
    change (∑ g ∈ Icc (A - B) (B - A), F g) = _
    rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), hsplit',
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl), hzero, sum_singleton, hz, hneg, hpos]
    ring
  have hkernel : (∑ g ∈ Icc 1 D, ∑ j ∈ S, ∑ h ∈ U, W g j h) ≤ K := by
    exact Real.le_sqrt_of_sq_le (typeII_mikawa_triple_rational_sq_le hq ha hα hY D J H)
  have hcauchy : (∑ j ∈ S, ∑ h ∈ U, w j * ‖Z j h‖) ≤
      Real.sqrt (((H : ℝ) * ∑ j ∈ S, w j ^ 2) * ((J : ℝ) * H * Y + 2 * K)) := by
    apply Real.le_sqrt_of_sq_le
    have he := sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun p => w p.1)
      (fun p => ‖Z p.1 p.2‖)
    simp only [sum_product] at he
    have hU : U.card = H := by simp [U, Nat.card_Icc]
    have hS : S.card = J := by simp [S, Nat.card_Icc]
    simp only [sum_const, hU, nsmul_eq_mul, ← mul_sum] at he
    conv_lhs => simp only [← mul_sum]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ ∑ j ∈ S, ∑ h ∈ U, (Y + 2 * ∑ g ∈ Icc 1 D, W g j h) :=
        sum_le_sum fun j _ => sum_le_sum fun h _ => hdiff j h
      _ = (J : ℝ) * H * Y + 2 * ∑ g ∈ Icc 1 D, ∑ j ∈ S, ∑ h ∈ U, W g j h := by
        simp only [sum_add_distrib, sum_const, hU, hS, nsmul_eq_mul, ← mul_sum]
        simp_rw [sum_comm (s := U) (t := Icc 1 D)]
        rw [sum_comm (s := S) (t := Icc 1 D)]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hkernel (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ ≤ ∑ j ∈ S, w j * (D + 2 * ∑ h ∈ U, ‖Z j h‖) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hfejer j) (hw j hj)
    _ = D * (∑ j ∈ S, w j) + 2 * ∑ j ∈ S, ∑ h ∈ U, w j * ‖Z j h‖ := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun j _ => mul_comm _ _
      · exact sum_congr rfl fun j _ => sum_congr rfl fun h _ => by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcauchy (by norm_num : (0 : ℝ) ≤ 2))

end LeanLab.Teravainen2016.P06

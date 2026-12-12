/-
P0069 page 52 display 5.21. Elementary Hilbert sum identities and concrete
counterexamples to three auxiliary statements in DecompF7577.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF7577
set_option autoImplicit false

namespace LeanLab.BHP1997.Audit7577
open Classical Complex MeasureTheory

/-- On the two point index set, the strict lower triangle has one pair. -/
private theorem ordered_pair_sum (g : ℕ → ℕ → ℂ) :
    (∑ r ∈ ({0, 1} : Finset ℕ), ∑ s ∈ ({0, 1} : Finset ℕ).filter (· < r), g r s) = g 1 0 := by
  have h0 : ({0, 1} : Finset ℕ).filter (· < 0) = ∅ := by ext k; simp
  have h1 : ({0, 1} : Finset ℕ).filter (· < 1) = {0} := by ext k; simp; omega
  rw [Finset.sum_pair (by decide : 0 ≠ (1 : ℕ)), h0, h1]
  simp

/-- The finite antisymmetrization behind the Hilbert form used for
P0069 page 52 display 5.21. Each ordered pair keeps the gap denominator. -/
theorem hilbert_antisymmetrization (S : Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → ℂ) :
    (∑ r ∈ S, ∑ s ∈ S.erase r,
      x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)) =
    ∑ r ∈ S, ∑ s ∈ S.filter (· < r),
      (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) /
        ((lam r - lam s : ℝ) : ℂ) := by
  let f := fun r s => x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)
  have hsplit (r : ℕ) : ∑ s ∈ S.erase r, f r s =
      ∑ s ∈ S, ((if s < r then f r s else 0) + (if r < s then f r s else 0)) := by
    have he : S.erase r = S.filter (· ≠ r) := by
      ext s
      simp [and_comm]
    rw [he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases lt_trichotomy s r with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hswap : (∑ r ∈ S, ∑ s ∈ S, if r < s then f r s else 0) =
      ∑ r ∈ S, ∑ s ∈ S, if s < r then f s r else 0 :=
    Finset.sum_comm
  change (∑ r ∈ S, ∑ s ∈ S.erase r, f r s) = _
  simp only [hsplit, Finset.sum_add_distrib, hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s < r
  · simp only [hs, ite_eq_left, f]
    rw [show ((lam s - lam r : ℝ) : ℂ) = -((lam r - lam s : ℝ) : ℂ) by push_cast; ring,
      div_neg, sub_div]
    ring
  · simp [hs]

/-- P0069 page 52 display 5.21. The reciprocal of a positive gap is the
integral of its decaying exponential. -/
theorem reciprocal_gap_integral {a b : ℝ} (hab : a < b) :
    (1 : ℝ) / (b - a) = ∫ (t : ℝ) in Set.Ici (0 : ℝ), Real.exp (-(b - a) * t) := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hab))]
  rw [mul_zero, Real.exp_zero, div_neg, ← neg_div, neg_neg]

/-- P0069 page 52 display 5.21. The sign in the older lab integral exchange
produces a growing exponential even with strictly increasing frequencies. -/
theorem two_point_integral_exchange_mismatch :
    let S : Finset ℕ := {0, 1}
    let lam : ℕ → ℝ := fun n => 2 * n
    let x : ℕ → ℂ := fun n => if n = 0 then 1 else I
    (∑ r ∈ S, ∑ s ∈ S.filter (· < r),
      (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) /
        ((lam r - lam s : ℝ) : ℂ))
    ≠ ∫ (t : ℝ) in Set.Ici (0 : ℝ), (∑ r ∈ S, ∑ s ∈ S.filter (· < r),
        (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) *
          Complex.exp (-(↑(lam s - lam r) : ℂ) * t)) := by
  dsimp only
  rw [ordered_pair_sum]
  simp_rw [ordered_pair_sum]
  rw [integral_Ici_eq_integral_Ioi]
  push_cast
  norm_num only [Nat.cast_one, Nat.cast_zero, one_ne_zero, ite_eq_right, ite_eq_left,
    mul_one, mul_zero, zero_sub, neg_neg, map_one, Complex.conj_I, one_mul, sub_neg_eq_add]
  have hnot : ¬ IntegrableOn (fun t : ℝ => cexp (2 * t)) (Set.Ioi 0) := by
    intro h
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) := by
      apply h.norm.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Real.norm_of_nonneg zero_le_one, Complex.norm_exp]
      apply Real.one_le_exp (by simp; linarith [Set.mem_Ioi.mp ht])
    have hh := (integrableOn_const_iff).mp hc
    simp [Real.volume_Ioi] at hh
  rw [integral_const_mul, integral_undef hnot]
  norm_num [Complex.ext_iff, Complex.div_im]

/-- P0069 page 52 display 5.21. The older lab integrand rewrite includes
a diagonal term on a singleton. -/
theorem singleton_integrand_mismatch :
    let S : Finset ℕ := {0}
    let lam : ℕ → ℝ := fun _ => 0
    let x : ℕ → ℂ := fun _ => 1
    let t : ℝ := 1
    (∑ r ∈ S, ∑ s ∈ S.filter (· < r),
      (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) *
        Complex.exp (-(↑(lam s - lam r) : ℂ) * t))
    ≠ 2 * Complex.I * (∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t)) *
        (∑ s ∈ S, (starRingEnd ℂ) (x s) * Complex.exp (↑(lam s) * t)) := by
  dsimp only
  norm_num [Complex.ext_iff]

/-- P0069 page 52 display 5.21. With one frequency, the older lab integral
bound allows an arbitrary positive spacing parameter on the right. -/
theorem singleton_integral_bound_mismatch :
    let S : Finset ℕ := {0}
    let lam : ℕ → ℝ := fun _ => 1
    let δ : ℕ → ℝ := fun _ => 100
    let x : ℕ → ℂ := fun _ => 1
    ¬ (∫ (t : ℝ) in Set.Ici (0 : ℝ), ‖(∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t))‖ ^ 2) ≤
      (3 * Real.pi / 4 : ℝ) * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r := by
  dsimp only
  simp only [Finset.sum_singleton, Complex.ofReal_one, neg_mul, one_mul,
    ← Complex.ofReal_neg, Complex.norm_exp, Complex.ofReal_re, norm_one, one_pow]
  simp_rw [← Real.exp_nat_mul]
  rw [integral_Ici_eq_integral_Ioi]
  have hIntegral := integral_exp_mul_Ioi (a := -2) (by norm_num) 0
  have he : (fun t : ℝ => Real.exp ((2 : ℕ) * -t)) = fun t => Real.exp (-2 * t) := by
    funext t
    congr 1
    push_cast
    ring
  rw [he, hIntegral]
  norm_num
  linarith [Real.pi_lt_four]

/-- P0069 page 52. The two point witness refutes the exact lab
integral exchange statement. -/
theorem leaf_sum_integral_exchange_false_task794 :
    ¬ (type_of% @DecompF7577.LEAF_sum_integral_exchange) := by
  intro h
  apply two_point_integral_exchange_mismatch
  refine h {0, 1} (fun n => 2 * n) (fun n => if n = 0 then 1 else I) ?_
  intro r s _ _ hrs
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hrs) (by norm_num)

/-- P0069 page 52. The singleton witness refutes the exact lab
integrand rewrite. -/
theorem leaf_integrand_as_imaginary_part_false_task794 :
    ¬ (type_of% @DecompF7577.LEAF_integrand_as_imaginary_part) := by
  intro h
  apply singleton_integrand_mismatch
  simpa using h {0} (fun _ => 0) (fun _ => 1) 1

/-- P0069 page 52. The singleton witness refutes the exact lab
integral bound. -/
theorem leaf_integral_bound_false_task794 :
    ¬ (type_of% @DecompF7577.LEAF_integral_bound) := by
  intro h
  apply singleton_integral_bound_mismatch
  refine h {0} (fun _ => 1) (fun _ => 100) (fun _ => 1) (fun _ _ => by norm_num) ?_ ?_
  · intro r hr s hs hrs
    rw [Finset.mem_singleton] at hr hs
    omega
  · intro r s hr hs hrs
    rw [Finset.mem_singleton] at hr hs
    omega

end LeanLab.BHP1997.Audit7577

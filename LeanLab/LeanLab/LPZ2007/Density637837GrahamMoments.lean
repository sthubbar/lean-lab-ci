import LeanLab.LPZ2007.GrahamFinite942
import LeanLab.LPZ2007.GrahamDiagonal942
import Mathlib.Analysis.PSeries

/-!
Graham 1978, page 85, Lemma 1. The divisor sums with negative exponent
have uniformly bounded first and second moments after division by the limit.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- Graham's bound for the first two moments of negative divisor powers. -/
theorem graham_divisor_rpow_moments {a : ℝ} (ha : a < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
      (∑ n ∈ Ioc 0 Q, ∑ d ∈ n.divisors, (d : ℝ) ^ a) ≤
        (∑ n ∈ Ioc 0 Q, (∑ d ∈ n.divisors, (d : ℝ) ^ a) ^ 2) ∧
      (∑ n ∈ Ioc 0 Q, (∑ d ∈ n.divisors, (d : ℝ) ^ a) ^ 2) ≤ C * (Q : ℝ) := by
  let f (n : ℕ) : ℝ := (n : ℝ) ^ (a - 1)
  let h (n : ℕ) : ℝ := (n : ℝ) ^ (2 * a - 1)
  let T := ∑' n, f n
  let S := ∑' n, h n
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hh : Summable h := Real.summable_nat_rpow.mpr (by linarith)
  have hf0 (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hh0 (n : ℕ) : 0 ≤ h n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hT0 : 0 ≤ T := tsum_nonneg hf0
  have hS0 : 0 ≤ S := tsum_nonneg hh0
  refine ⟨1 + T ^ 2 * S, by positivity, fun Q => ⟨?_, ?_⟩⟩
  · apply sum_le_sum
    intro n hn
    have hn0 := (mem_Ioc.mp hn).1.ne'
    have hone : (1 : ℝ) ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ a := by
      simpa using single_le_sum
        (f := fun d : ℕ => (d : ℝ) ^ a)
        (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) a)
        (Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩)
    nlinarith
  have hcut (n : ℕ) (hn : n ∈ Ioc 0 Q) :
      n.divisors.filter (fun d => d ≤ Q) = n.divisors :=
    filter_true_of_mem fun d hd =>
      (Nat.divisor_le hd).trans (mem_Ioc.mp hn).2
  have hmoment :
      (∑ n ∈ Ioc 0 Q, (∑ d ∈ n.divisors, (d : ℝ) ^ a) ^ 2) =
        ∑ d ∈ Ioc 0 Q, ∑ e ∈ Ioc 0 Q,
          ((d : ℝ) ^ a * (e : ℝ) ^ a) * (Q / d.lcm e : ℕ) := by
    rw [← graham_divisor_bilinear_floor]
    exact sum_congr rfl fun n hn => by simp [hcut n hn, pow_two]
  have hratio {d : ℕ} (hd : 0 < d) : (d : ℝ) ^ a / d = f d := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [show f d = (d : ℝ) ^ (a - 1) by rfl, Real.rpow_sub hd', Real.rpow_one]
  have hinner {g : ℕ} (hg : g ∈ Ioc 0 Q) :
      (∑ d ∈ (Ioc 0 Q).filter (fun d => g ∣ d), (d : ℝ) ^ a / d) ≤ f g * T := by
    have hg0 := (mem_Ioc.mp hg).1
    let A := (Ioc 0 Q).filter fun d => g ∣ d
    have hchange (d : ℕ) (hd : d ∈ A) :
        (d : ℝ) ^ a / d = f g * f (d / g) := by
      obtain ⟨hdI, hgd⟩ := mem_filter.mp hd
      rw [hratio (mem_Ioc.mp hdI).1]
      have hmul : d / g * g = d := Nat.div_mul_cancel hgd
      calc
        f d = f (d / g * g) := by rw [hmul]
        _ = f g * f (d / g) := by
          simp only [f, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          ring
    have hinj : ∀ d ∈ A, ∀ e ∈ A, d / g = e / g → d = e := by
      intro d hd e he h
      calc
        d = d / g * g := (Nat.div_mul_cancel (mem_filter.mp hd).2).symm
        _ = e / g * g := by rw [h]
        _ = e := Nat.div_mul_cancel (mem_filter.mp he).2
    rw [sum_congr rfl hchange, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hf0 g)
    refine (sum_le_sum_of_injOn (fun d => d / g) ?_ ?_ ?_ ?_).trans
      (hf.sum_le_tsum (Ioc 0 Q) fun d _ => hf0 d)
    · intro d hd e he heq
      exact hinj d hd e he heq
    · intro d hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      refine mem_Ioc.mpr ⟨?_, (Nat.div_le_self e g).trans (mem_Ioc.mp (mem_filter.mp he).1).2⟩
      exact Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2) hg0
    · intro _ _
      exact le_rfl
    · intro d _ _
      exact hf0 d
  calc
    _ = _ := hmoment
    _ ≤ ∑ d ∈ Ioc 0 Q, ∑ e ∈ Ioc 0 Q,
        (Q : ℝ) * ((d : ℝ) ^ a * (e : ℝ) ^ a / (d.lcm e : ℝ)) := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro e _
      have hfloor : ⌊(Q : ℝ) / (d.lcm e : ℝ)⌋₊ = Q / d.lcm e :=
        Nat.floor_div_eq_div Q _
      rw [← hfloor]
      calc
        _ ≤ ((d : ℝ) ^ a * (e : ℝ) ^ a) * ((Q : ℝ) / (d.lcm e : ℝ)) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
        _ = _ := by ring
    _ = (Q : ℝ) * (∑ g ∈ Ioc 0 Q, (g.totient : ℝ) *
        (∑ d ∈ (Ioc 0 Q).filter (fun d => g ∣ d), (d : ℝ) ^ a / d) ^ 2) := by
      simp_rw [← mul_sum]
      rw [graham_bilinear_totient, min_self]
      exact congrArg (fun x : ℝ => (Q : ℝ) * x) (sum_congr rfl fun _ _ => by ring)
    _ ≤ (Q : ℝ) * (∑ g ∈ Ioc 0 Q, T ^ 2 * h g) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro g hg
      have hg' : (0 : ℝ) < g := by exact_mod_cast (mem_Ioc.mp hg).1
      have hsum0 : 0 ≤ (∑ d ∈ (Ioc 0 Q).filter (fun d => g ∣ d), (d : ℝ) ^ a / d) :=
        sum_nonneg fun _ _ => by positivity
      refine (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le g))
        (pow_le_pow_left₀ hsum0 (hinner hg) 2) (sq_nonneg _) (Nat.cast_nonneg g)).trans_eq ?_
      have hpow : (g : ℝ) * f g ^ 2 = h g := by
        dsimp only [f, h]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg'.le]
        nth_rw 1 [← Real.rpow_one (g : ℝ)]
        rw [← Real.rpow_add hg']
        congr 1
        norm_num
        ring
      calc
        (g : ℝ) * (f g * T) ^ 2 = T ^ 2 * ((g : ℝ) * f g ^ 2) := by ring
        _ = T ^ 2 * h g := by rw [hpow]
    _ ≤ (1 + T ^ 2 * S) * (Q : ℝ) := by
      rw [← mul_sum, mul_comm (Q : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hs := mul_le_mul_of_nonneg_left (hh.sum_le_tsum (Ioc 0 Q) fun d _ => hh0 d)
        (sq_nonneg T)
      dsimp only [S]
      linarith

end LeanLab.LPZ2007.SplitDensity837

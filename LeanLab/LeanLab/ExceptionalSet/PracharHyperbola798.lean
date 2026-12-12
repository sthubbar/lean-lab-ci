import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The weighted hyperbola calculation for the estimate cited on Knapowski 1962 page 176.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PracharHyperbola798

open Finset

/-- LEAF. Class EASY. Knapowski 1962 page 176, before display 7.3.
Split a weighted divisor convolution at the integer square root. The second
sum uses the strict lower boundary to count each pair once. -/
theorem weighted_hyperbola {A : Type*} [Semiring A] (N : ℕ) (f g : ArithmeticFunction A) :
    let K := Nat.sqrt N
    (∑ n ∈ Ioc 0 N, (f * g) n) =
      (∑ a ∈ Ioc 0 K, f a * ∑ b ∈ Ioc 0 (N / a), g b) +
        ∑ b ∈ Ioc 0 K, (∑ a ∈ Ioc K (N / b), f a) * g b := by
  dsimp only
  let K := Nat.sqrt N
  let S := (Ioc 0 N ×ˢ Ioc 0 N).filter fun p => p.1 * p.2 ≤ N
  have hKN : K ≤ N := Nat.sqrt_le_self N
  have hsq : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
  change ∑ p ∈ S, f p.1 * g p.2 = _
  rw [← sum_filter_add_sum_filter_not S (fun p => p.1 ≤ K)]
  simp only [mul_sum, sum_mul]
  congr 1
  · refine sum_finset_product' _ _ _ ?_ (f := fun a b => f a * g b)
    rintro ⟨a, b⟩
    simp only [S, mem_filter, mem_product, mem_Ioc]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hle⟩, hak⟩ := h
      exact ⟨⟨ha, hak⟩, hb, (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using hle)⟩
    · rintro ⟨⟨ha, hak⟩, hb, hle⟩
      refine ⟨⟨⟨⟨ha, hak.trans hKN⟩, hb, hle.trans (Nat.div_le_self _ _)⟩, ?_⟩, hak⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hle
  · refine sum_finset_product_right' _ _ _ ?_ (f := fun a b => f a * g b)
    rintro ⟨a, b⟩
    simp only [S, mem_filter, mem_product, mem_Ioc]
    constructor
    · intro h
      obtain ⟨⟨⟨⟨_, _⟩, ⟨hb, _⟩⟩, hle⟩, hak⟩ := h
      have hbk : b ≤ K := by
        by_contra hbk
        have hp := Nat.mul_le_mul (show K + 1 ≤ a by omega) (show K + 1 ≤ b by omega)
        omega
      exact ⟨⟨hb, hbk⟩, Nat.lt_of_not_ge hak, (Nat.le_div_iff_mul_le hb).mpr hle⟩
    · rintro ⟨⟨hb, hbk⟩, hak, hle⟩
      exact ⟨⟨⟨⟨by omega, hle.trans (Nat.div_le_self _ _)⟩, hb, hbk.trans hKN⟩,
        (Nat.le_div_iff_mul_le hb).mp hle⟩, Nat.not_le_of_gt hak⟩

/-- LEAF. Class EASY. Knapowski 1962 page 176, before display 7.3.
The harmonic sum truncated at a real cutoff differs from log of that cutoff
plus Euler's constant by at most twice the inverse cutoff. -/
theorem harmonic_floor_log_error (x : ℝ) (hx : 1 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x := by
  let n := ⌊x⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlo : (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) < Real.eulerMascheroniConstant := by
    exact Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhi : Real.eulerMascheroniConstant < (harmonic n : ℝ) - Real.log n := by
    simpa only [Real.eulerMascheroniSeq', ite_eq_right hn.ne'] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hlog₁ := Real.log_le_log hn0 hnx
  have hlog₂ := Real.log_le_log hx0 hxn.le
  have hdiff : Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
    rw [← Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    have heq : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by field_simp; ring
    rwa [heq] at h
  have hratio : (n : ℝ)⁻¹ ≤ 2 / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn0 hx0, one_mul]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change |(harmonic n : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- LEAF. Class EASY. Knapowski 1962 page 176, before display 7.3.
For uniformly bounded partial sums, summation by parts bounds a weighted tail
by twice the partial sum bound times the first nonnegative decreasing weight. -/
theorem abel_tail_bound (u v : ℕ → ℝ) (B : ℝ) (l h : ℕ) (hB : 0 ≤ B)
    (hu : ∀ n, |∑ k ∈ range n, u k| ≤ B)
    (hv : ∀ n, l + 1 ≤ n → 0 ≤ v n) (hvanti : AntitoneOn v (Set.Ici (l + 1))) :
    |∑ k ∈ Ioc l h, v k * u k| ≤ 2 * B * v (l + 1) := by
  by_cases hl : l < h
  · let U : ℕ → ℝ := fun n => ∑ k ∈ range n, u k
    have hv1 := hv (l + 1) le_rfl
    have hvh := hv h (by omega)
    have hdiff (k : ℕ) (hk : k ∈ Ioc l (h - 1)) : v (k + 1) ≤ v k := by
      have hk₁ : l + 1 ≤ k := (mem_Ioc.mp hk).1
      exact hvanti hk₁ (hk₁.trans (Nat.le_succ k)) (Nat.le_succ k)
    have htel : ∑ k ∈ Ioc l (h - 1), (v k - v (k + 1)) = v (l + 1) - v h := by
      rw [← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ h)]
      calc
        _ = -(∑ k ∈ Ico (l + 1) h, (v (k + 1) - v k)) := by
          rw [← sum_neg_distrib]
          simp only [neg_sub]
        _ = _ := by rw [sum_Ico_sub v (by omega : l + 1 ≤ h), neg_sub]
    have hsum : |∑ k ∈ Ioc l (h - 1), (v (k + 1) - v k) * U (k + 1)| ≤
        (v (l + 1) - v h) * B := by
      calc
        _ ≤ ∑ k ∈ Ioc l (h - 1), |(v (k + 1) - v k) * U (k + 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ioc l (h - 1), (v k - v (k + 1)) * B := by
          apply sum_le_sum
          intro k hk
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hdiff k hk)), neg_sub]
          exact mul_le_mul_of_nonneg_left (hu (k + 1)) (sub_nonneg.mpr (hdiff k hk))
        _ = _ := by rw [← sum_mul, htel]
    have hleft : |v h * U (h + 1)| ≤ v h * B := by
      rw [abs_mul, abs_of_nonneg hvh]
      exact mul_le_mul_of_nonneg_left (hu (h + 1)) hvh
    have hright : |v (l + 1) * U (l + 1)| ≤ v (l + 1) * B := by
      rw [abs_mul, abs_of_nonneg hv1]
      exact mul_le_mul_of_nonneg_left (hu (l + 1)) hv1
    have hab := sum_Ioc_by_parts v u hl
    simp only [smul_eq_mul] at hab
    rw [hab]
    let T := ∑ k ∈ Ioc l (h - 1), (v (k + 1) - v k) * U (k + 1)
    change |v h * U (h + 1) - v (l + 1) * U (l + 1) - T| ≤ _
    change |T| ≤ _ at hsum
    have htri := abs_sub_le (v h * U (h + 1) - v (l + 1) * U (l + 1)) 0 T
    have htri' := abs_sub_le (v h * U (h + 1)) 0 (v (l + 1) * U (l + 1))
    simp only [sub_zero, zero_sub, abs_neg] at htri htri'
    linarith only [htri, htri', hsum, hleft, hright]
  · rw [Ioc_eq_empty_of_le (Nat.le_of_not_gt hl), sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hv _ le_rfl)

/-- LEAF. Class MEDIUM. Knapowski 1962 page 176, before display 7.3.
The divisor sum differs from its truncated logarithmic main term by the
harmonic approximation error and the bound for the second hyperbola sum. -/
theorem divisor_sum_truncated_log (f : ℕ → ℝ) (B x : ℝ) (hB : 0 ≤ B) (hx : 1 ≤ x)
    (hf : ∀ n, |f n| ≤ 1) (hpartial : ∀ n, |∑ k ∈ range n, f k| ≤ B) :
    let K := Nat.sqrt ⌊x⌋₊
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ a ∈ n.divisors, f a) / n) -
      ∑ a ∈ Ioc 0 K, (f a / a) * (Real.log x + Real.eulerMascheroniConstant - Real.log a)| ≤
        2 * K / x + (2 * B / ((K : ℝ) + 1)) * (harmonic K : ℝ) := by
  dsimp only
  let N := ⌊x⌋₊
  let K := Nat.sqrt N
  let u : ArithmeticFunction ℝ := ⟨fun a => f a / a, by simp⟩
  let v : ArithmeticFunction ℝ := ⟨fun b => (b : ℝ)⁻¹, by simp⟩
  let main : ℕ → ℝ := fun a => Real.log x + Real.eulerMascheroniConstant - Real.log a
  have hx0 : 0 < x := by linarith
  have hKN : K ≤ N := Nat.sqrt_le_self N
  have hv (n : ℕ) : ∑ b ∈ Ioc 0 n, v b = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, show Ioc 0 n = Icc 1 n from rfl]
    simp [v]
  have hconv (n : ℕ) : (u * v) n = (∑ a ∈ n.divisors, f a) / n := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => u a * v b), sum_div]
    apply sum_congr rfl
    intro a ha
    obtain ⟨had, hn⟩ := Nat.mem_divisors.mp ha
    have heq : ((n / a : ℕ) : ℝ) * (a : ℝ) = n := by
      exact_mod_cast Nat.div_mul_cancel had
    simp only [u, v, ArithmeticFunction.coe_mk, div_eq_mul_inv, mul_assoc, ← mul_inv]
    rw [mul_comm (a : ℝ), heq]
  have hab (t : ℕ) : |∑ a ∈ Ioc K t, u a| ≤ 2 * B / ((K : ℝ) + 1) := by
    have h := abel_tail_bound f (fun a => (a : ℝ)⁻¹) B K t hB hpartial
      (fun _ _ => by positivity) (by
        intro a ha b _ hab
        have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by exact Nat.zero_lt_of_lt ha)
        simpa only [one_div] using one_div_le_one_div_of_le hap (by exact_mod_cast hab))
    simpa only [u, ArithmeticFunction.coe_mk, div_eq_mul_inv, mul_comm, Nat.cast_add, Nat.cast_one] using h
  have hfirst (a : ℕ) (ha : a ∈ Ioc 0 K) :
      |u a * (harmonic (N / a) : ℝ) - u a * main a| ≤ 2 / x := by
    obtain ⟨ha1, hak⟩ := mem_Ioc.mp ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hax : (a : ℝ) ≤ x := (by exact_mod_cast hak.trans hKN : (a : ℝ) ≤ N).trans
      (Nat.floor_le hx0.le)
    have hXa : 1 ≤ x / (a : ℝ) := (one_le_div ha0).mpr hax
    have h := harmonic_floor_log_error _ hXa
    rw [Nat.floor_div_natCast, Real.log_div hx0.ne' ha0.ne'] at h
    have hmain : Real.log x - Real.log (a : ℝ) + Real.eulerMascheroniConstant = main a := by
      dsimp [main]
      ring
    have habs : |(harmonic (N / a) : ℝ) - main a| ≤ 2 / (x / a) := by
      simpa only [hmain] using h
    rw [← mul_sub, abs_mul]
    have hu : |u a| ≤ 1 / (a : ℝ) := by
      change |f a / (a : ℝ)| ≤ _
      rw [abs_div, abs_of_pos ha0]
      exact div_le_div_of_nonneg_right (hf a) ha0.le
    calc
      _ ≤ (1 / (a : ℝ)) * (2 / (x / a)) := mul_le_mul hu habs (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hhead : |(∑ a ∈ Ioc 0 K, u a * (harmonic (N / a) : ℝ)) - ∑ a ∈ Ioc 0 K, u a * main a| ≤
      2 * K / x := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ Ioc 0 K, |u a * (harmonic (N / a) : ℝ) - u a * main a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Ioc 0 K, 2 / x := sum_le_sum hfirst
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]; ring
  have htail : |∑ b ∈ Ioc 0 K, (∑ a ∈ Ioc K (N / b), u a) * v b| ≤
      (2 * B / ((K : ℝ) + 1)) * (harmonic K : ℝ) := by
    calc
      _ ≤ ∑ b ∈ Ioc 0 K, |(∑ a ∈ Ioc K (N / b), u a) * v b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Ioc 0 K, (2 * B / ((K : ℝ) + 1)) * v b := by
        apply sum_le_sum
        intro b _
        have hvb : 0 ≤ v b := by change 0 ≤ (b : ℝ)⁻¹; positivity
        rw [abs_mul, abs_of_nonneg hvb]
        exact mul_le_mul_of_nonneg_right (hab _) hvb
      _ = _ := by rw [← mul_sum, hv]
  change |(∑ n ∈ Ioc 0 N, (∑ a ∈ n.divisors, f a) / n) - (∑ a ∈ Ioc 0 K, u a * main a)| ≤ _
  simp_rw [← hconv]
  rw [weighted_hyperbola, add_sub_right_comm]
  simp_rw [hv]
  exact (abs_add_le _ _).trans (add_le_add hhead htail)

end LeanLab.ExceptionalSet.PracharHyperbola798

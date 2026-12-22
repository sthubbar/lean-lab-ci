import LeanLab.LanguascoPintzZaccagnini2007.HuxleyEnergy901
import LeanLab.LanguascoPintzZaccagnini2007.HuxleyHalasz901
import LeanLab.LanguascoPintzZaccagnini2007.HuxleySpacing901

/-!
Huxley 1972 display 4.7. The dyadic class count with the large values row estimate as an input.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real
open LeanLab.Perelli1996.Section2
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 page 168, display 4.7. On a dyadic block, the local Halasz
row bound and the divisor second moment give the two terms of the class count.
CONDITIONAL ON the uniform row estimate of display 2.6. -/
theorem huxley_display47_of_rows901 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X U a : ℕ) (hU : 1 ≤ U) (ha : 0 < a)
      (Y α T V L : ℝ), 0 < Y → 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T → 0 < V → 0 < L →
      ∀ S : Finset ℂ,
      let N := (2 * U) ^ a
      let G := (U ^ a : ℕ) ^ (-(2 * α)) *
        (exp (-(2 * (a : ℝ) * U) / Y) * (N : ℝ) * (1 + log N) ^ (4 * a ^ 2 - 1))
      let A (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧
        V ≤ ‖∑ n ∈ Ioc U (2 * U), A n * (exp (-(n : ℝ) / Y) : ℂ) * (n : ℂ) ^ (-ρ)‖) →
      (∀ D : ℝ, 0 < D → ∀ W : Finset ℂ, W ⊆ S →
        (∀ ρ ∈ W, ∀ ρ' ∈ W, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) →
        (∀ ρ ∈ W, ∀ ρ' ∈ W, |ρ.im - ρ'.im| ≤ D) →
        ∃ b : ℕ → ℝ, (∀ n ∈ Icc 1 N, 1 ≤ b n) ∧
          (∑ ρ ∈ W, ∑ ρ' ∈ W,
            ‖∑ n ∈ Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-(ρ - (α : ℂ)) -
              star (ρ' - (α : ℂ)))‖) ≤ (W.card : ℝ) * (N + (W.card : ℝ) * L * sqrt D)) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        K * log (T + 3) * (2 * G * N / (V ^ a) ^ 2 + 8 * G ^ 3 * N * (2 * T) * L ^ 2 / (V ^ a) ^ 6) := by
  obtain ⟨K, hK, hspace⟩ := huxley_zeros_separated901
  refine ⟨K, hK, ?_⟩
  intro X U a hU ha Y α T V L hY hα hα' hT hV hL S N G A hS hrow
  let f : ArithmeticFunction ℂ := ⟨fun n => if U < n ∧ n ≤ 2 * U then
    A n * (exp (-(n : ℝ) / Y) : ℂ) else 0, by simp⟩
  let J := Ioc (U ^ a) N
  let c (n : ℕ) := if n ∈ J then (f ^ a) n * (n : ℂ) ^ (-(α : ℂ)) else 0
  have hUa : 1 ≤ U ^ a := one_le_pow₀ hU
  have hN : 1 ≤ N := one_le_pow₀ (by omega)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hG : 0 < G := by
    have hpos : 0 < ((U ^ a : ℕ) : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hUa)
    have hposN : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
    have hlogN := log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    dsimp only [G]
    positivity
  have hI : J ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨hUa.trans hlo.le, hhi⟩
  have hpower (ρ : ℂ) :
      (∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(ρ - (α : ℂ)))) =
        (∑ n ∈ Ioc U (2 * U), A n * (exp (-(n : ℝ) / Y) : ℂ) * (n : ℂ) ^ (-ρ)) ^ a := by
    rw [huxley_display41_convolution901 X U a ha Y ρ]
    change _ = ∑ n ∈ J, (f ^ a) n * (n : ℂ) ^ (-ρ)
    have he (n : ℕ) :
        c n * (n : ℂ) ^ (-(ρ - (α : ℂ))) = if n ∈ J then (f ^ a) n * (n : ℂ) ^ (-ρ) else 0 := by
      by_cases hn : n ∈ J
      · have hn0 : (n : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))
        simp only [c, hn, ite_true]
        rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
        congr 2
        ring
      · simp [c, hn]
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI]
  have henergy : (∑ n ∈ Icc 1 N, ‖c n‖ ^ 2) ≤ G := by
    have he (n : ℕ) : ‖c n‖ ^ 2 =
        if n ∈ J then ‖(f ^ a) n * (n : ℂ) ^ (-(α : ℂ))‖ ^ 2 else 0 := by
      by_cases hn : n ∈ J <;> simp [c, hn]
    simp_rw [he]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI]
    let g : ℝ := ((U ^ a : ℕ) : ℝ) ^ (-(2 * α))
    have hg : 0 ≤ g := by dsimp [g]; positivity
    have hcoeff : ∀ m ∈ J, ‖(f ^ a) m‖ ≤
        (divisorCount (2 * a) m : ℝ) * exp (-((a : ℝ) * U) / Y) :=
      fun m _ => huxley_display43_901 X U a Y hY m
    have hE := huxley_display44_energy901 U a ha Y (fun m => (f ^ a) m) hcoeff
    calc
      _ ≤ ∑ n ∈ J, g * ‖(f ^ a) n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hI hn |> mem_Icc.mp).1
        have hUpos : (0 : ℝ) < (U ^ a : ℕ) := by exact_mod_cast (zero_lt_one.trans_le hUa)
        have hUn : ((U ^ a : ℕ) : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
        have hp : (((n : ℝ) ^ (-α)) ^ (2 : ℕ)) = (n : ℝ) ^ (-(2 * α)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans_le hn1).le]
          congr 1
          norm_num
          ring
        rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hn1), Complex.neg_re,
          Complex.ofReal_re, mul_pow, hp, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hUpos hUn (by linarith))
          (sq_nonneg _)
      _ = g * ∑ n ∈ J, ‖(f ^ a) n‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by
        change g * (∑ n ∈ J, ‖(f ^ a) n‖ ^ 2) ≤ _
        exact mul_le_mul_of_nonneg_left hE hg
  obtain ⟨R, hRS, hsep, hcount⟩ := hspace T hT S (fun ρ hρ => by
    obtain ⟨hz, hl, hu, hv, _⟩ := hS ρ hρ
    exact ⟨hz, hα.trans hl, hu, hv⟩)
  have hrange (ρ : ℂ) (hρ : ρ ∈ R) : -T ≤ ρ.im ∧ ρ.im ≤ -T + 2 * T := by
    have h := abs_le.mp (hS ρ (hRS hρ)).2.2.2.1
    exact ⟨h.1, by linarith [h.2]⟩
  have hrows (D : ℝ) (hD : 0 < D) (W : Finset ℂ) (hWR : W ⊆ R)
      (hnear : ∀ ρ ∈ W, ∀ ρ' ∈ W, |ρ.im - ρ'.im| ≤ D) :
      (W.card : ℝ) ^ 2 * (V ^ a) ^ 2 ≤ G * (W.card : ℝ) * (N + (W.card : ℝ) * L * sqrt D) := by
    obtain ⟨b, hb, hrow'⟩ := hrow D hD W (hWR.trans hRS)
      (fun ρ hρ ρ' hρ' hne => hsep ρ (hWR hρ) ρ' (hWR hρ') hne) hnear
    have hv (ρ : ℂ) (hρ : ρ ∈ W) :
        V ^ a ≤ ‖∑ n ∈ Icc 1 N, c n * (n : ℂ) ^ (-(ρ - (α : ℂ)))‖ := by
      rw [hpower, norm_pow]
      exact pow_le_pow_left₀ hV.le (hS ρ (hRS (hWR hρ))).2.2.2.2 _
    have hhalf := huxley_display25_901 W (fun ρ => ρ - (α : ℂ)) N c b
      (V ^ a) (by positivity) hb hv
    refine hhalf.trans ?_
    rw [mul_assoc]
    exact mul_le_mul henergy hrow'
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hG.le
  have hR := huxley_display29_of_rows901 R (fun ρ => ρ.im) (-T) (2 * T)
    G N L (V ^ a) (by linarith) hG hN0 hL (by positivity) hrange hrows
  exact hcount.trans (mul_le_mul_of_nonneg_left hR
    (mul_nonneg hK (log_nonneg (by linarith))))

#print axioms huxley_display47_of_rows901

end LeanLab.LPZ2007

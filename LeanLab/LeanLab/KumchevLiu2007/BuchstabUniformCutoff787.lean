/-
Kumchev and Liu 2007, arXiv 0801.0130, page 12 Lemma 3.6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.BHP1997.Decomp308a
import LeanLab.ChenDoubleSieve.BuchstabBounds

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a
open LeanLab.ChenDoubleSieve.Wu04Functional (IsBuchstab)
open scoped BigOperators

/-- Page 12 Lemma 3.6 needs the range exponent fixed before the large-x
threshold. At cutoff two the count is exactly the integer part of x.
The model has a fixed proportional shortfall even for a standard solution. -/
theorem lemma36_uniform_cutoff_false :
    ¬ ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ c : ℝ, 0 < c →
      ∀ w : ℝ → ℝ, IsBuchstab w → ∀ x : ℝ, x0 ≤ x → x ≤ (2 : ℝ) ^ c →
        |(∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (roughWeight 2 m).re) -
          (1 / Real.log 2) * (∑ m ∈ Finset.Ioc 2 ⌊x⌋₊,
            w (Real.log (m : ℝ) / Real.log 2))| ≤ C * x * (Real.log x)⁻¹ := by
  rintro ⟨C, x0, hC, hx0, h⟩
  obtain ⟨w, hw, _⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists
  let n := ⌈max x0 (Real.exp (52 * C))⌉₊
  have hn : max x0 (Real.exp (52 * C)) ≤ (n : ℝ) := Nat.le_ceil _
  have hxn : x0 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn2 : (2 : ℝ) ≤ n := hx0.trans hxn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogn' : 52 * C ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le hn0).mpr ((le_max_right _ _).trans hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := Real.log (n : ℝ) / Real.log 2
  have hc : 0 < c := div_pos hlogn hlog2
  have hbound : (n : ℝ) ≤ (2 : ℝ) ^ c := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), show
      Real.log 2 * c = Real.log (n : ℝ) by dsimp [c]; field_simp, Real.exp_log hn0]
  have hrough (m : ℕ) : (roughWeight 2 m).re = 1 := by
    unfold roughWeight
    rw [ite_eq_left (fun p hp _ => by exact_mod_cast hp.two_le), Complex.one_re]
  have hcount : (∑ m ∈ Finset.Icc 1 n, (roughWeight 2 m).re) = (n : ℝ) := by
    simp [hrough, Nat.card_Icc]
  have hmodel (m : ℕ) (hm : m ∈ Finset.Ioc 2 n) :
      w (Real.log (m : ℝ) / Real.log 2) ≤ 2 / 3 := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_Ioc.mp hm).1
    have hlog3 : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
      have hh := Real.log_le_log (show (0 : ℝ) < 2 ^ (3 : ℕ) by norm_num)
        (show (2 : ℝ) ^ (3 : ℕ) ≤ 3 ^ (2 : ℕ) by norm_num)
      simpa only [Real.log_pow, Nat.cast_ofNat] using hh
    have hlarge : (3 / 2 : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hm3]
    by_cases hu : 2 ≤ Real.log (m : ℝ) / Real.log 2
    · exact (LeanLab.ChenDoubleSieve.Wu04Buchstab.buchstab_le_567144 hw hu).trans (by norm_num)
    · rw [hw.2.1 _ (by linarith) (le_of_not_ge hu), one_div]
      have hpos : 0 < Real.log (m : ℝ) / Real.log 2 := by linarith
      have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 3 / 2)).mpr hlarge
      norm_num at hinv ⊢
      exact hinv
  have hcard : ((Finset.Ioc 2 n).card : ℝ) ≤ n := by
    exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Finset.Ioc 2 n).card ≤ n)
  have hsum : (∑ m ∈ Finset.Ioc 2 n, w (Real.log (m : ℝ) / Real.log 2)) ≤ n * (2 / 3) := by
    calc
      _ ≤ ∑ _m ∈ Finset.Ioc 2 n, (2 / 3 : ℝ) := Finset.sum_le_sum hmodel
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by norm_num)
  have hfrac : (2 / 3 : ℝ) / Real.log 2 ≤ 50 / 51 := by
    rw [div_le_iff₀ hlog2]
    linarith [Real.log_two_gt_d9]
  have hsum' : (1 / Real.log 2) * (∑ m ∈ Finset.Ioc 2 n,
      w (Real.log (m : ℝ) / Real.log 2)) ≤ (n : ℝ) * (50 / 51) := by
    calc
      _ ≤ (1 / Real.log 2) * (n * (2 / 3)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = n * ((2 / 3) / Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac hn0.le
  have herror := h c hc w hw n hxn hbound
  rw [Nat.floor_natCast, hcount] at herror
  have hsmall : C / Real.log (n : ℝ) ≤ 1 / 52 := by
    rw [div_le_iff₀ hlogn]
    linarith
  have hsmall' : C * (n : ℝ) * (Real.log (n : ℝ))⁻¹ ≤ n * (1 / 52) := by
    convert mul_le_mul_of_nonneg_left hsmall hn0.le using 1
    ring
  have hgap : (n : ℝ) * (1 / 52) < n * (1 / 51) :=
    mul_lt_mul_of_pos_left (by norm_num) hn0
  have hlower := (le_abs_self ((n : ℝ) - (1 / Real.log 2) * (∑ m ∈ Finset.Ioc 2 n,
    w (Real.log (m : ℝ) / Real.log 2)))).trans (herror.trans hsmall')
  linarith

end LeanLab.KumchevLiu2007.BlockSplit628

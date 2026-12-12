/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.EnvelopingFourierSplit
import LeanLab.Teravainen2016.BohrFourier

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/--The sum of a nontrivial reduced character over the first M positive integers
has norm at most its period. Complete periods contribute zero. -/
theorem reduced_character_interval_bound (M q a : ℕ) (hq : 1 < q) (ha : a < q)
    (hcop : a.Coprime q) :
    ‖∑ n ∈ range M, eC (-((a : ℝ) * (n + 1) / q))‖ ≤ q := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ha0 : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hcop
    omega
  let y := eC (-(a : ℝ) / q)
  have hy : ‖y‖ = 1 := eC_norm _
  have hy1 : y ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := efs_eC_eq_one h
    have h₁ : (-1:ℝ) < -(a:ℝ)/q := (lt_div_iff₀ hqR).mpr (by
      have : (a:ℝ) < q := by exact_mod_cast ha
      linarith)
    have h₂ : -(a:ℝ)/q < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (show -(a:ℤ) < 0 by omega)) hqR
    rw [hk] at h₁ h₂
    exact (show False from by
      have hk₁ : (-1:ℤ) < k := by exact_mod_cast h₁
      have hk₂ : k < 0 := by exact_mod_cast h₂
      omega)
  have hyq : y ^ q = 1 := by
    dsimp [y]
    rw [← efs_eC_nat_mul, show (q:ℝ) * (-(a:ℝ)/q) = ((-(a:ℤ) : ℤ) : ℝ) by
      push_cast; field_simp]
    exact efs_eC_int _
  have hpow : y ^ M = y ^ (M % q) := calc
    _ = y ^ (M % q + q * (M / q)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, hyq, one_pow, mul_one]
  have hsum : (∑ n ∈ range M, y ^ n) = ∑ n ∈ range (M % q), y ^ n := by
    rw [geom_sum_eq hy1, geom_sum_eq hy1, hpow]
  have he (n : ℕ) : eC (-((a : ℝ) * (n + 1) / q)) = y ^ n * y := by
    rw [← pow_succ]
    dsimp [y]
    rw [← efs_eC_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [← sum_mul, norm_mul, hy, mul_one, hsum]
  calc
    _ ≤ ∑ n ∈ range (M % q), ‖y ^ n‖ := norm_sum_le _ _
    _ = (M % q : ℕ) := by simp [norm_pow, hy]
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt M (show 0 < q by omega)).le

/--Each Fourier coefficient of the nonnegative Selberg weight has norm at most
one by its exact mean over a full period. -/
theorem selberg_fourier_norm_le_one {J w M : ℕ} (hJ : 5 ≤ J) (hw : wBig ≤ w)
    {b : ℤ} (hb : 0 ≤ b) (hbW : b < WW J w) (hamen : Amenable (WW J w) b) (hM : 1 ≤ M)
    (q a : ℕ) : ‖envelopingVraw w (WW J w) b M q a‖ ≤ 1 := by
  let P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))
  let F := envelopingF w (WW J w) b M
  have hF (s : ℕ) : 0 ≤ F s := mul_nonneg (envelopingG_nonneg _ _ _) (sq_nonneg _)
  have hzero := congrArg Complex.re (enveloping_vraw_one_zero hJ hw hb hbW hamen hM)
  have hmass : (P : ℝ)⁻¹ * (∑ s ∈ range P, F s) = 1 := by
    simpa [envelopingVraw, eC, P, F, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul] using hzero
  unfold envelopingVraw
  change ‖(1 / (P : ℂ)) * ∑ s ∈ range P, (F s : ℂ) * eC ((a : ℝ) * s / q)‖ ≤ 1
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← hmass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ s ∈ range P, ‖(F s : ℂ) * eC ((a : ℝ) * s / q)‖ := norm_sum_le _ _
    _ = _ := by simp [eC_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF _)]

/--Proposition 4.1 ii. The normalized Selberg weight has mean at most two
on the first M positive integers. -/
theorem selberg_interval_mean_bound {J w M : ℕ} (hJ : 5 ≤ J) (hw : wBig ≤ w)
    {b : ℤ} (hb : 0 ≤ b) (hbW : b < WW J w) (hamen : Amenable (WW J w) b) (hM : 1 ≤ M) :
    ∑ n ∈ range M, envelopingBeta w (WW J w) b M n ≤ 2 * (M : ℝ) := by
  let P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))
  let Q := ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊
  let V := envelopingVraw w (WW J w) b M
  let F := envelopingF w (WW J w) b M
  let T := fun q a : ℕ => ∑ n ∈ range M, eC (-((a : ℝ) * (n + 1) / q))
  let R := fun q => ∑ a ∈ (range q).filter (fun a => a.Coprime q), V q a * T q a
  have hsum : ((∑ n ∈ range M, F (n+1) : ℝ) : ℂ) = ∑ q ∈ P.divisors, R q := by
    push_cast
    simp_rw [F, enveloping_fourier_inversion]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    simp only [T, V, Nat.cast_add, Nat.cast_one, mul_sum]
  have h1 : R 1 = (M : ℂ) := by
    have hv : V 1 0 = 1 := enveloping_vraw_one_zero hJ hw hb hbW hamen hM
    simp [R,T,hv,eC]
  have hP0 : P ≠ 0 := envelopingPrimeProduct_ne_zero _ _
  have h1P : 1 ∈ P.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hP0⟩
  have hvan (q : ℕ) (hq : q ∈ P.divisors) (ht : Q < q) : R q = 0 := by
    apply sum_eq_zero
    intro a ha
    have h := enveloping_vraw_vanish w (WW J w) b M q a (Nat.dvd_of_mem_divisors hq) ht
      (mem_filter.mp ha).2
    simp only [V, h, zero_mul]
  let S := (P.divisors.erase 1).filter (fun q => q ≤ Q)
  have hrest : (∑ q ∈ P.divisors.erase 1, R q) = ∑ q ∈ S, R q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    exact hvan q (mem_of_mem_erase hq) (by simpa [S, hq] using hn)
  have hqbound (q : ℕ) (hq : q ∈ S) : ‖R q‖ ≤ (Q : ℝ)^2 := by
    obtain ⟨he,hqQ⟩ := mem_filter.mp hq
    have hq0 := Nat.pos_of_mem_divisors (mem_of_mem_erase he)
    have hq1 : 1 < q := by have := ne_of_mem_erase he; omega
    calc
      _ ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖V q a * T q a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (range q).filter (fun a => a.Coprime q), (q : ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haq,hcop⟩ := mem_filter.mp ha
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul
          (selberg_fourier_norm_le_one hJ hw hb hbW hamen hM q a)
          (reduced_character_interval_bound M q a hq1 (mem_range.mp haq) hcop)
          (norm_nonneg _) zero_le_one
      _ ≤ ∑ _a ∈ range q, (q : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := by simp [sq]; exact_mod_cast Nat.mul_self_le_mul_self hqQ
  have hc : S.card ≤ Q := by
    have hsub : S ⊆ Icc 1 Q := by
      intro q hq
      have h := mem_filter.mp hq
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_of_mem_erase h.1),h.2⟩
    simpa using card_le_card hsub
  have hQR : (Q : ℝ) ≤ (M : ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
  have hcube : (Q : ℝ)^3 ≤ M := calc
    _ ≤ ((M : ℝ)^((1:ℝ)/5))^3 := by gcongr
    _ = (M : ℝ)^((3:ℝ)/5) := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ M by exact_mod_cast hM) (show (3:ℝ)/5 ≤ 1 by norm_num)
  have hnorm : ‖∑ q ∈ S, R q‖ ≤ M := calc
    _ ≤ ∑ q ∈ S, ‖R q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, (Q : ℝ)^2 := sum_le_sum hqbound
    _ = (S.card : ℝ) * (Q:ℝ)^2 := by simp
    _ ≤ (Q:ℝ) * Q^2 := by gcongr
    _ ≤ _ := by linarith [hcube]
  rw [← sum_erase_add _ _ h1P, hrest, h1] at hsum
  have h := congrArg Complex.re hsum
  simp only [Complex.ofReal_re, Complex.add_re, Complex.natCast_re] at h
  have transport (k : ℕ) : (∑ n ∈ range k, F (if n = 0 then k else n)) =
      ∑ n ∈ range k, F (n+1) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [sum_range_succ', sum_range_succ (f := fun n => F (n+1))]
      simp
  change ∑ n ∈ range M, F (if n = 0 then M else n) ≤ _
  rw [transport]
  linarith [Complex.re_le_norm (∑ q ∈ S, R q)]

/--The capped majorant in Proposition 4.1 ii has normalized mean at most two. -/
theorem capped_selberg_mean_bound {J w M : ℕ} (hJ : 5 ≤ J) (hw : wBig ≤ w)
    {b : ℤ} (hb : 0 ≤ b) (hbW : b < WW J w) (hamen : Amenable (WW J w) b) (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n ≤ 2 := by
  rw [← div_eq_inv_mul, div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)]
  exact (sum_le_sum fun n _ => min_le_left _ _).trans (selberg_interval_mean_bound hJ hw hb hbW hamen hM)

end LeanLab.Teravainen2016

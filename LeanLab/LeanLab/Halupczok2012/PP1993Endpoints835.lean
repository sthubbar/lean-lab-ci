import LeanLab.Halupczok2012.U1496PP

/-!
Perelli and Pintz 1993 page 44, the endpoint estimates preceding display 2.
Source https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.PP1993Endpoints835

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

/-- PP1993 page 44 before display 2. For Y equal to N the number of
restricted ordered pairs is explicit for the integer parameters of page 43. -/
theorem restricted_pair_count (N m : ℕ) (hNm : N < m) (hm : m ≤ 2 * N) :
    ppM m N N = ((2 * N + 1 - m : ℕ) : ℝ) := by
  have hset : (Ioo 0 m).filter (ppCond m N N) = Icc (m - N) N := by
    ext h
    simp only [mem_filter, mem_Ioo, mem_Icc, ppCond, sub_self]
    norm_cast
    omega
  unfold ppM
  rw [hset, Nat.card_Icc]
  congr 1
  omega

/-- PP1993 page 44 before display 2. For Y equal to N the restricted
count differs from m by at most two times the distance from m to N. -/
theorem restricted_pair_count_error (N m : ℕ) (hNm : N < m) (hm : m ≤ 2 * N) :
    |ppM m N N - (m : ℝ)| ≤ 2 * ((m : ℝ) - N) := by
  rw [restricted_pair_count N m hNm hm, Nat.cast_sub (by omega)]
  push_cast
  have hh : (N : ℝ) + 1 ≤ m := by exact_mod_cast (show N + 1 ≤ m by omega)
  rw [abs_le]
  constructor <;> linarith

/-- PP1993 page 44 before display 2. For Y equal to N a removed ordered
pair has a coordinate at most H. Chebyshev bounds the removed Mangoldt
mass by a constant times H log N. -/
theorem restricted_mangoldt_error (N H m : ℕ) (hN : 2 ≤ N) (hH : H ≤ N)
    (hm : m ≤ N + H) :
    |(∑ h ∈ Ioo 0 m, Λ h * Λ (m - h)) - ppR m N N| ≤
      4 * (Real.log 4 + 4) * H * Real.log N := by
  let W := Ioo 0 m
  let f (h : ℕ) : ℝ := Λ h * Λ (m - h)
  let p := ppCond m (N : ℝ) (N : ℝ)
  let g (h : ℕ) : ℝ := if h ≤ H then f h else 0
  have hf (h : ℕ) : 0 ≤ f h := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    ArithmeticFunction.vonMangoldt_nonneg
  have hg (h : ℕ) : 0 ≤ g h := by
    unfold g
    split_ifs
    · exact hf h
    · exact le_rfl
  have hs : (∑ h ∈ W, f h) - ppR m N N =
      ∑ h ∈ W.filter (fun h => ¬ p h), f h := by
    have hh := sum_filter_add_sum_filter_not W p f
    change (∑ h ∈ W.filter p, f h) + (∑ h ∈ W.filter (fun h => ¬ p h), f h) =
      ∑ h ∈ W, f h at hh
    change (∑ h ∈ W, f h) - (∑ h ∈ W.filter p, f h) = _
    linarith
  change |(∑ h ∈ W, f h) - ppR m N N| ≤ _
  rw [hs, abs_of_nonneg (sum_nonneg fun h _ => hf h)]
  have hmirror : (∑ h ∈ W, g (m - h)) = ∑ h ∈ W, g h := by
    apply sum_bij (fun h _ => m - h)
    · intro h hh
      obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hh
      exact mem_Ioo.mpr ⟨by omega, by omega⟩
    · intro h hh k hk he
      have hh' := (mem_Ioo.mp hh).2
      have hk' := (mem_Ioo.mp hk).2
      omega
    · intro h hh
      obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hh
      exact ⟨m - h, mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh
      rfl
  have hsplit (h : ℕ) (hh : h ∈ W.filter (fun h => ¬ p h)) :
      f h ≤ g h + g (m - h) := by
    obtain ⟨hhW, hhP⟩ := mem_filter.mp hh
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hhW
    have hbad : N < h ∨ N < m - h := by
      by_contra! hgood
      apply hhP
      exact ⟨by simpa using (Nat.cast_pos.mpr h₁ : (0 : ℝ) < h),
        Nat.cast_le.mpr hgood.1, Nat.cast_le.mpr hgood.2⟩
    rcases hbad with hbad | hbad
    · have hle : m - h ≤ H := by omega
      have he : g (m - h) = f h := by
        simp only [g, ite_eq_left hle]
        unfold f
        rw [show m - (m - h) = h by omega, mul_comm]
      rw [he]
      exact le_add_of_nonneg_left (hg h)
    · have hle : h ≤ H := by omega
      have hgEq : g h = f h := by simp [g, hle]
      rw [hgEq]
      exact le_add_of_nonneg_right (hg _)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogSum :
      (∑ h ∈ W, g h) ≤ 2 * Real.log (N : ℝ) * Chebyshev.psi H := by
    unfold g
    rw [← sum_filter, Chebyshev.psi]
    have hsub : W.filter (fun h => h ≤ H) ⊆ Ioc 0 H := by
      intro h hh
      obtain ⟨hhW, hhH⟩ := mem_filter.mp hh
      exact mem_Ioc.mpr ⟨(mem_Ioo.mp hhW).1, hhH⟩
    rw [Nat.floor_natCast, mul_sum]
    calc
      _ ≤ ∑ h ∈ W.filter (fun h => h ≤ H), 2 * Real.log (N : ℝ) * Λ h := by
        refine sum_le_sum fun h hh => ?_
        have hhm := (mem_Ioo.mp (mem_filter.mp hh).1).2
        have hpos : 0 < (m - h : ℕ) := by omega
        have hle : (m - h : ℕ) ≤ N * N := by
          calc
            _ ≤ m := Nat.sub_le _ _
            _ ≤ N * 2 := by omega
            _ ≤ _ := Nat.mul_le_mul_left N hN
        have hreal : ((m - h : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
        have hlog := Real.log_le_log (by exact_mod_cast hpos) hreal
        rw [Real.log_mul (by positivity) (by positivity)] at hlog
        unfold f
        rw [mul_comm (Λ h)]
        exact mul_le_mul_of_nonneg_right
          (ArithmeticFunction.vonMangoldt_le_log.trans (by linarith))
          ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hψ := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ H by positivity)
  calc
    _ ≤ ∑ h ∈ W.filter (fun h => ¬ p h), (g h + g (m - h)) :=
      sum_le_sum hsplit
    _ ≤ ∑ h ∈ W, (g h + g (m - h)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun h _ _ => add_nonneg (hg h) (hg _))
    _ = 2 * ∑ h ∈ W, g h := by rw [sum_add_distrib, hmirror]; ring
    _ ≤ 2 * (2 * Real.log (N : ℝ) * ((Real.log 4 + 4) * H)) :=
      mul_le_mul_of_nonneg_left
        (hlogSum.trans (mul_le_mul_of_nonneg_left hψ (by positivity))) (by norm_num)
    _ = _ := by ring

end LeanLab.Halupczok2012.PP1993Endpoints835

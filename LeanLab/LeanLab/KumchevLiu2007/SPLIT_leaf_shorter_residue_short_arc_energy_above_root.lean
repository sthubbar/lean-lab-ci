import LeanLab.KumchevLiu2007.SPLIT_P12_lowH_minor

namespace LeanLab.KumchevLiu2007.Task768rP12

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Diagonal leaf helpers, chat tag `_r2541`.

A rough number of the window `[√Y/2, √Y)` has no prime factor below `z`.
When `√Y ≤ z ^ 3` such a number has at most two prime factors, so its count
is bounded by the count of primes of the window plus the count of prime pairs
with both factors at least `z`.  The prime counts come from the eventual
Chebyshev bound `LeanLab.PNTSieve.BrunTitchmarsh.card_range_filter_prime_isBigO`
and the prime reciprocal sum over the pair range from partial summation
against the Rosser-Schoenfeld sum of `LeanLab.PNTSieve.MertensUpper`.  -/

/-- The diagonal term counts the rough numbers of the window. -/

private theorem rough_sq_sum_eq_card_r2541 (z Y : ℝ) :
    (∑ m ∈ squareWindow Y, ‖roughWeight z m‖ ^ 2) =
      (((squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ))).card : ℝ) := by
  have h : ∀ m : ℕ, ‖roughWeight z m‖ ^ 2 =
      if (∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ)) then (1 : ℝ) else 0 := by
    intro m
    simp only [roughWeight]
    split_ifs with h
    · simp
    · simp
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  rw [← Finset.sum_filter]
  simp

/-- Telescoping over a range of integers. -/

private theorem tele_range_r2541 (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

/-- The telescoping estimate used by the lab's Mertens unit, on one integer. -/

private theorem one_sub_log_ratio_le_r2541 {n : ℕ} (hn : 2 ≤ n) :
    Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have h : 1 - Real.log n / Real.log ((n : ℝ) + 1) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
    have h0 := Real.one_sub_inv_le_log_of_pos (div_pos hl1 hl)
    rw [inv_div, Real.log_div hl1.ne' hl.ne'] at h0
    exact h0
  have e : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
      1 - Real.log n / Real.log ((n : ℝ) + 1) := by field_simp <;> ring
  rw [e]
  exact h

/-- Partial summation of the prime reciprocals over a range `3 ≤ A ≤ B`,
from the lab's Rosser-Schoenfeld sum `C n ≤ log n + 7`. -/

private theorem sum_inv_primes_Icc_le_r2541 (A B : ℕ) (hA : 3 ≤ A) (hB : A ≤ B) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / p) ≤
      1 + 7 / Real.log B + (Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))) +
        7 / Real.log ((A - 1 : ℕ) : ℝ) := by
  have hA2 : 2 ≤ A - 1 := by omega
  have hE : (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / p) =
      LeanLab.PNTSieve.Mertens.E B - LeanLab.PNTSieve.Mertens.E (A - 1) := by
    rw [LeanLab.PNTSieve.Mertens.E_eq B, LeanLab.PNTSieve.Mertens.E_eq (A - 1)]
    have hu : ((Finset.Icc 1 B).filter Nat.Prime) =
        ((Finset.Icc 1 (A - 1)).filter Nat.Prime) ∪ ((Finset.Icc A B).filter Nat.Prime) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro h
        have hp : Nat.Prime x := h.2
        have h12 : 1 ≤ x ∧ x ≤ B := Finset.mem_Icc.mp h.1
        by_cases hA1 : x ≤ A - 1
        · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, hA1⟩, hp⟩
        · exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, h12.2⟩, hp⟩
      · intro h
        rcases h with h | h
        · have hp : Nat.Prime x := h.2
          have h12 : 1 ≤ x ∧ x ≤ A - 1 := Finset.mem_Icc.mp h.1
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
        · have hp : Nat.Prime x := h.2
          have h12 : A ≤ x ∧ x ≤ B := Finset.mem_Icc.mp h.1
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
    have hd : Disjoint ((Finset.Icc 1 (A - 1)).filter Nat.Prime)
        ((Finset.Icc A B).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hx1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      omega
    rw [hu, Finset.sum_union hd]
    ring
  have hAb := LeanLab.PNTSieve.Mertens.abel B (by omega)
  have hAb1 := LeanLab.PNTSieve.Mertens.abel (A - 1) hA2
  have hsplit : (∑ n ∈ Finset.Ico 2 B,
      LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))) =
      (∑ n ∈ Finset.Ico 2 (A - 1),
        LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))) +
      (∑ n ∈ Finset.Ico (A - 1) B,
        LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))) :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have hEq : LeanLab.PNTSieve.Mertens.E B - LeanLab.PNTSieve.Mertens.E (A - 1) =
      LeanLab.PNTSieve.Mertens.C B / Real.log B -
        LeanLab.PNTSieve.Mertens.C (A - 1) / Real.log ((A - 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ico (A - 1) B,
          LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    linarith
  have hC0 : ∀ N : ℕ, 0 ≤ LeanLab.PNTSieve.Mertens.C N := by
    intro N
    unfold LeanLab.PNTSieve.Mertens.C
    apply Finset.sum_nonneg
    intro n _
    unfold LeanLab.PNTSieve.Mertens.c
    split_ifs with h
    · have := Nat.Prime.pos h
      positivity
    · positivity
  have hterm : ∀ n ∈ Finset.Ico (A - 1) B,
      LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) +
          7 * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn2 : 2 ≤ n := by omega
    have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) :=
      LeanLab.PNTSieve.Mertens.diff_nonneg hn2
    have hCn : LeanLab.PNTSieve.Mertens.C n ≤ Real.log n + 7 :=
      LeanLab.PNTSieve.Mertens.C_le n (by omega)
    have h2 := one_sub_log_ratio_le_r2541 hn2
    have h3 : LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) +
          7 * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_right hCn hd
      convert h1 using 1 <;> ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have ht1 : ∑ n ∈ Finset.Ico (A - 1) B,
      (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
      Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := by
    have h := tele_range_r2541 (A - 1) B (by omega) (fun n => Real.log (Real.log n))
    push_cast at h
    exact h
  have ht2 : ∑ n ∈ Finset.Ico (A - 1) B,
      (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
      1 / Real.log ((A - 1 : ℕ) : ℝ) - 1 / Real.log B := by
    have h := tele_range_r2541 (A - 1) B (by omega) (fun n => -(1 / Real.log n))
    push_cast at h
    rw [show (∑ n ∈ Finset.Ico (A - 1) B, (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))) =
        ∑ n ∈ Finset.Ico (A - 1) B, (-(1 / Real.log ((n : ℝ) + 1)) - -(1 / Real.log n)) from
      Finset.sum_congr rfl (fun n _ => by ring)]
    rw [h]
    ring
  have hlogApos : 0 < Real.log ((A - 1 : ℕ) : ℝ) := by
    have h3 : (2 : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by exact_mod_cast hA2
    exact Real.log_pos (by linarith)
  have hlogBpos : 0 < Real.log B := by
    have h3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 3 ≤ B by omega)
    exact Real.log_pos (by linarith)
  have hpos : 0 ≤ LeanLab.PNTSieve.Mertens.C (A - 1) / Real.log ((A - 1 : ℕ) : ℝ) :=
    div_nonneg (hC0 _) hlogApos.le
  have hCB : LeanLab.PNTSieve.Mertens.C B / Real.log B ≤ 1 + 7 / Real.log B := by
    rw [div_le_iff₀ hlogBpos, add_mul, one_mul, div_mul_cancel₀ _ hlogBpos.ne']
    have := LeanLab.PNTSieve.Mertens.C_le B (by omega)
    nlinarith
  rw [hE, hEq]
  rw [ht1, ← Finset.mul_sum, ht2] at hsum
  have ha : 0 ≤ 7 / Real.log B := div_nonneg (by norm_num) hlogBpos.le
  have hb : 0 ≤ 7 / Real.log ((A - 1 : ℕ) : ℝ) := div_nonneg (by norm_num) hlogApos.le
  have hS : ∑ n ∈ Finset.Ico (A - 1) B,
      LeanLab.PNTSieve.Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
      (Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))) +
        7 / Real.log ((A - 1 : ℕ) : ℝ) - 7 / Real.log B := by
    calc _ ≤ (Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))) +
          7 * (1 / Real.log ((A - 1 : ℕ) : ℝ) - 1 / Real.log B) := by
          convert hsum using 1 <;> ring
      _ = _ := by ring
  linarith [hS, hpos, hCB, ha, hb]

/-- The range bound in the constant form used below. -/

private theorem sum_inv_primes_Icc_le_six_r2541 (A B : ℕ) (hA : 3 ≤ A) (hB : A ≤ B)
    (h7 : 7 ≤ Real.log ((A - 1 : ℕ) : ℝ))
    (h8 : Real.log B ≤ 8 * Real.log ((A - 1 : ℕ) : ℝ)) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 : ℝ) / p) ≤ 6 := by
  have h1 := sum_inv_primes_Icc_le_r2541 A B hA hB
  have hlogApos : 0 < Real.log ((A - 1 : ℕ) : ℝ) := by linarith
  have hlogB : Real.log ((A - 1 : ℕ) : ℝ) ≤ Real.log B := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < A - 1 by omega) : (0 : ℝ) < ((A - 1 : ℕ) : ℝ))
    exact_mod_cast (show A - 1 ≤ B by omega)
  have hlogBpos : 0 < Real.log B := lt_of_lt_of_le hlogApos hlogB
  have hdiv1 : 7 / Real.log B ≤ 1 := by rw [div_le_iff₀ hlogBpos]; linarith
  have hdiv2 : 7 / Real.log ((A - 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_iff₀ hlogApos]; linarith
  have hloglog : Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) =
      Real.log (Real.log B / Real.log ((A - 1 : ℕ) : ℝ)) :=
    (Real.log_div hlogBpos.ne' hlogApos.ne').symm
  have hle : Real.log B / Real.log ((A - 1 : ℕ) : ℝ) ≤ 8 := by
    rw [div_le_iff₀ hlogApos]; linarith
  have hlogmono : Real.log (Real.log B / Real.log ((A - 1 : ℕ) : ℝ)) ≤ Real.log 8 :=
    Real.log_le_log (div_pos hlogBpos hlogApos) hle
  have hlog8 : Real.log 8 ≤ 3 := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    linarith
  calc
    _ ≤ 1 + 7 / Real.log B + (Real.log (Real.log B) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))) +
        7 / Real.log ((A - 1 : ℕ) : ℝ) := h1
    _ = 1 + 7 / Real.log B + Real.log (Real.log B / Real.log ((A - 1 : ℕ) : ℝ)) +
        7 / Real.log ((A - 1 : ℕ) : ℝ) := by rw [hloglog]
    _ ≤ 1 + 1 + Real.log 8 + 1 := by linarith
    _ ≤ 6 := by linarith

/-- From `1 ≤ (1 / c) * t` with `0 < c` we get `c ≤ t`. -/

private theorem one_le_inv_mul_r2541 {c t : ℝ} (hc : 0 < c) (h : (1 : ℝ) ≤ (1 / c) * t) : c ≤ t := by
  have h2 : c * 1 ≤ c * ((1 / c) * t) := mul_le_mul_of_nonneg_left h hc.le
  have h3 : c * ((1 / c) * t) = t := by field_simp
  rw [mul_one, h3] at h2
  exact h2
/-- A composite rough number of the window is a product of two primes, the
smaller one below `Y ^ (1/4)` and the larger one at most `√Y / z`. -/

private theorem rough_composite_factors_r2541 {z Y : ℝ} {m : ℕ} (hz1 : 1 ≤ z) (hY : 16 ≤ Y)
    (hYz : Real.sqrt Y ≤ z ^ 3)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ))
    (hmlt : (m : ℝ) < Real.sqrt Y) (hml : Real.sqrt Y / 2 ≤ (m : ℝ))
    (hp : ¬ m.Prime) :
    ∃ q : ℕ × ℕ, q.1.Prime ∧ q.2.Prime ∧ z ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 * q.2 = m ∧
      (q.1 : ℝ) < Y ^ (1 / 4 : ℝ) ∧ (q.2 : ℝ) * z < Real.sqrt Y := by
  have hz0 : 0 ≤ z := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hm2 : 2 ≤ m := by
    have h4 : 4 ≤ Real.sqrt Y := by nlinarith [Real.sq_sqrt hY0]
    have h : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h
  -- the fourth root is the square root of the square root, and it is below `z ^ 2`
  have hroot : Y ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt Y) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt Y), Real.sqrt_eq_rpow Y, ← Real.rpow_mul hY0]
    congr 1
    ring
  have hY4 : Y ^ (1 / 4 : ℝ) ≤ z ^ 2 := by
    rw [hroot, Real.sqrt_le_iff]
    refine ⟨sq_nonneg z, ?_⟩
    have hz3' : z ^ (3 : ℕ) ≤ z ^ (4 : ℕ) := by
      have h1 : z ^ (3 : ℕ) * (z - 1) ≥ 0 := mul_nonneg (pow_nonneg hz0 3) (sub_nonneg.mpr hz1)
      have h2 : z ^ (4 : ℕ) = z ^ (3 : ℕ) * z := pow_succ z 3
      nlinarith
    have hpow : (z ^ (2 : ℕ)) ^ (2 : ℕ) = z ^ (4 : ℕ) := by
      rw [← pow_mul]
    linarith
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hm2).mp hp
  have ha1 : 1 < a := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one]
    refine ⟨?_, ?_⟩ <;> intro h <;> subst h <;> simp at hab <;> omega
  have hb1 : 1 < b := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one]
    refine ⟨?_, ?_⟩ <;> intro h <;> subst h <;> simp at hab <;> omega
  have key : ∀ c d : ℕ, 1 < c → 1 < d → c ≤ d → c * d = m →
      c.Prime ∧ d.Prime ∧ z ≤ (c : ℝ) ∧ (c : ℝ) < Y ^ (1 / 4 : ℝ) ∧ (d : ℝ) * z < Real.sqrt Y := by
    intro c d hc hd hcd hcdm
    have hc1 : c ≠ 1 := by omega
    have hd1 : d ≠ 1 := by omega
    have hc0 : 0 < c := by omega
    have hd0 : 0 < d := by omega
    have hfac : ∀ r : ℕ, r.Prime → r ∣ c → z ≤ (r : ℝ) := by
      intro r hr hrc
      exact hrough r hr (by rw [← hcdm]; exact dvd_mul_of_dvd_left hrc d)
    have hfacd : ∀ r : ℕ, r.Prime → r ∣ d → z ≤ (r : ℝ) := by
      intro r hr hrd
      exact hrough r hr (by rw [← hcdm]; exact dvd_mul_of_dvd_right hrd c)
    obtain ⟨q₀, hq₀, hq₀c⟩ := Nat.exists_prime_and_dvd hc1
    have hcz : z ≤ (c : ℝ) :=
      (hfac q₀ hq₀ hq₀c).trans (by exact_mod_cast Nat.le_of_dvd hc0 hq₀c)
    have hc4 : (c : ℝ) < Y ^ (1 / 4 : ℝ) := by
      rw [hroot]
      apply (Real.lt_sqrt (by positivity : 0 ≤ (c : ℝ))).mpr
      have h1 : (c : ℝ) ^ 2 ≤ (c : ℝ) * (d : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hcd : (c : ℝ) ≤ (d : ℝ))
          (by positivity : 0 ≤ (c : ℝ))]
      have h2 : (c : ℝ) * (d : ℝ) = (m : ℝ) := by exact_mod_cast hcdm
      rw [h2] at h1
      linarith
    have hdz : (d : ℝ) * z < Real.sqrt Y := by
      have h1 : (d : ℝ) * z ≤ (d : ℝ) * (c : ℝ) := mul_le_mul_of_nonneg_left hcz (by positivity)
      have h2 : (d : ℝ) * (c : ℝ) = (m : ℝ) := by
        rw [Nat.mul_comm c d] at hcdm
        exact_mod_cast hcdm
      rw [h2] at h1
      linarith
    have hcP : c.Prime := by
      by_contra hnp
      obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
      have hqc2 : q < c := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hc0 hqc) with h | h
        · exact absurd (h ▸ hq) hnp
        · exact h
      have hq1 : 1 ≤ q := Nat.Prime.pos hq
      have hm : q * (c / q) = c := Nat.mul_div_cancel' hqc
      have hdiv : c / q ≠ 1 := by
        intro h
        rw [h, mul_one] at hm
        omega
      obtain ⟨q', hq', hq'c⟩ := Nat.exists_prime_and_dvd hdiv
      have hq'c' : q' ∣ c := by
        have hcd : c / q ∣ c := ⟨q, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hqc).symm⟩
        exact dvd_trans hq'c hcd
      have hqcz : z ≤ (q : ℝ) := hfac q hq hqc
      have hq'z : z ≤ (q' : ℝ) := hfac q' hq' hq'c'
      have hzz' : z ^ 2 ≤ (c : ℝ) := by
        have h1 : z * z ≤ (q : ℝ) * (q' : ℝ) := mul_le_mul hqcz hq'z hz0 (by positivity)
        have hq'le : ((q' : ℕ) : ℝ) ≤ ((c / q : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm; simp at hm; omega)) hq'c
        have hcq : (c : ℝ) = (q : ℝ) * ((c / q : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hqc]
        have h2 : (q : ℝ) * (q' : ℝ) ≤ (q : ℝ) * ((c / q : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq'le (by positivity)
        nlinarith
      linarith
    have hdP : d.Prime := by
      by_contra hnp
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
      have hqz : z ≤ (q : ℝ) := hfacd q hq hqd
      have hqd2 : q < d := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hd0 hqd) with h | h
        · exact absurd (h ▸ hq) hnp
        · exact h
      have hm : q * (d / q) = d := Nat.mul_div_cancel' hqd
      have hdiv : d / q ≠ 1 := by
        intro h
        rw [h, mul_one] at hm
        omega
      obtain ⟨q', hq', hq'd⟩ := Nat.exists_prime_and_dvd hdiv
      have hq'd' : q' ∣ d := by
        have hcd : d / q ∣ d := ⟨q, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hqd).symm⟩
        exact dvd_trans hq'd hcd
      have hq'z : z ≤ (q' : ℝ) := hfacd q' hq' hq'd'
      have hzz' : z ^ 2 ≤ (d : ℝ) := by
        have h1 : z * z ≤ (q : ℝ) * (q' : ℝ) := mul_le_mul hqz hq'z hz0 (by positivity)
        have hq'le : ((q' : ℕ) : ℝ) ≤ ((d / q : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hm; simp at hm; omega)) hq'd
        have hdq : (d : ℝ) = (q : ℝ) * ((d / q : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hqd]
        have h2 : (q : ℝ) * (q' : ℝ) ≤ (q : ℝ) * ((d / q : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq'le (by positivity)
        nlinarith
      have hzpos : 0 < z := by linarith
      have hdlt : (d : ℝ) < z ^ (2 : ℕ) := by
        have hz3 : z ^ (3 : ℕ) = z ^ (2 : ℕ) * z := pow_succ z 2
        have h1 : 0 < z * (z ^ (2 : ℕ) - (d : ℝ)) := by nlinarith
        nlinarith [(mul_pos_iff_of_pos_left hzpos).mp h1]
      linarith
    exact ⟨hcP, hdP, hcz, hc4, hdz⟩
  rcases le_total a b with h | h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key a b ha1 hb1 h hab
    exact ⟨(a, b), h1, h2, h3, h, hab, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := key b a hb1 ha1 h (Nat.mul_comm b a ▸ hab)
    exact ⟨(b, a), h1, h2, h3, h, Nat.mul_comm b a ▸ hab, h4, h5⟩
/-- The count of rough numbers of the window `√Y/2 ≤ m < √Y`.  Here `N` is
the threshold of the eventual prime count bound with constant `C`, and `K`
bounds the prime reciprocal sum over the pair range `[⌈z⌉, ⌊Y ^ (1/4)⌋]`. -/

private theorem rough_window_count_le_r2541 {Y z C K : ℝ} (N : ℕ) (hC : 0 ≤ C)
    (hY : 16 ≤ Y) (hz1 : 1 ≤ z) (hYz : Real.sqrt Y ≤ z ^ 3)
    (hN : (N : ℝ) ≤ Real.sqrt (Real.sqrt Y))
    (hpc : ∀ n : ℕ, N ≤ n →
      (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) ≤ C * (n + 1) / Real.log (n + 1))
    (hK : (∑ p ∈ (Finset.Icc (Nat.ceil z) (Nat.floor (Y ^ (1 / 4 : ℝ)))).filter Nat.Prime,
        (1 : ℝ) / p) ≤ K) :
    (((squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ))).card : ℝ) ≤
      (2 + 4 * K) * C * Real.sqrt Y / Real.log (Real.sqrt Y) := by
  have hY0 : 0 ≤ Y := by linarith
  have hMpos : 0 < Real.sqrt Y := Real.sqrt_pos_of_pos (by linarith)
  have hM1 : 1 ≤ Real.sqrt Y := by nlinarith [Real.sq_sqrt hY0]
  have hΛ : 0 < Real.log (Real.sqrt Y) := Real.log_pos (by nlinarith [Real.sq_sqrt hY0])
  set M := Real.sqrt Y with hMdef
  set Λ := Real.log M with hΛdef
  set R := (squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ (p : ℝ)) with hRdef
  have hwin : ∀ m ∈ squareWindow Y, M / 2 ≤ (m : ℝ) ∧ (m : ℝ) < M := by
    intro m hm
    have h := Finset.mem_filter.mp hm
    exact ⟨h.2.1, h.2.2⟩
  have hsqM : Real.sqrt M ≤ M := by
    rw [Real.sqrt_le_iff]
    exact ⟨hMpos.le, by nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr hM1)]⟩
  -- the primes of the window
  have hpr : (((R.filter Nat.Prime).card : ℕ) : ℝ) ≤ 2 * C * M / Λ := by
    have hsub : R.filter Nat.Prime ⊆ (Finset.range (Nat.floor M + 1)).filter Nat.Prime := by
      intro m hm
      have hmR := Finset.mem_filter.mp hm
      have hm1 := Finset.mem_filter.mp hmR.1
      have hmlt : (m : ℝ) < M := (hwin m hm1.1).2
      have hfl : m ≤ Nat.floor M := Nat.le_floor (le_of_lt hmlt)
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmR.2⟩
    have hcard := Finset.card_le_card hsub
    have hfloorN : N ≤ Nat.floor M := Nat.le_floor (hN.trans hsqM)
    have hb := hpc (Nat.floor M) hfloorN
    have hfl1 : ((Nat.floor M : ℕ) : ℝ) + 1 ≤ 2 * M := by
      have h1 : ((Nat.floor M : ℕ) : ℝ) ≤ M := Nat.floor_le (by linarith)
      linarith
    have hfl2 : Λ ≤ Real.log (((Nat.floor M : ℕ) : ℝ) + 1) := by
      have h1 : M < ((Nat.floor M : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one M
        push_cast
        linarith
      exact Real.log_le_log hMpos (le_of_lt h1)
    have hxa : 0 ≤ ((Nat.floor M : ℕ) : ℝ) + 1 := by positivity
    have hla : 0 ≤ Real.log (((Nat.floor M : ℕ) : ℝ) + 1) := hΛ.le.trans hfl2
    have hL' : 0 < Real.log (((Nat.floor M : ℕ) : ℝ) + 1) := lt_of_lt_of_le hΛ hfl2
    have hdiv : (((Nat.floor M : ℕ) : ℝ) + 1) / Real.log (((Nat.floor M : ℕ) : ℝ) + 1) ≤
        2 * M / Λ := by
      rw [le_div_iff₀ hΛ, div_mul_eq_mul_div, div_le_iff₀ hL']
      exact mul_le_mul hfl1 hfl2 hΛ.le (by positivity)
    calc (((R.filter Nat.Prime).card : ℕ) : ℝ) ≤
        (((Finset.range (Nat.floor M + 1)).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ C * (((Nat.floor M : ℕ) : ℝ) + 1) / Real.log (((Nat.floor M : ℕ) : ℝ) + 1) := hb
      _ ≤ C * (2 * M / Λ) := by
          convert mul_le_mul_of_nonneg_left hdiv hC using 1 <;> ring
      _ = 2 * C * M / Λ := by ring
  -- the composite rough numbers are prime pairs
  set P₁ := (Finset.Icc (Nat.ceil z) (Nat.floor (Y ^ (1 / 4 : ℝ)))).filter Nat.Prime with hP₁def
  set P₂ := (Finset.range (Nat.floor M + 1)).filter Nat.Prime with hP₂def
  set T := (P₁ ×ˢ P₂).filter (fun v => v.1 ≤ v.2 ∧ v.1 * v.2 ∈ squareWindow Y) with hTdef
  have hex : ∀ m ∈ R.filter (fun m => ¬ m.Prime), ∃ q : ℕ × ℕ, q ∈ T ∧ q.1 * q.2 = m := by
    intro m hm
    have hmR := Finset.mem_filter.mp hm
    have hmW := Finset.mem_filter.mp hmR.1
    obtain ⟨q, hq1, hq2, hqz, hqle, hqmul, hq4, hqz2⟩ :=
      rough_composite_factors_r2541 hz1 hY hYz hmW.2 (hwin m hmW.1).2 (hwin m hmW.1).1 hmR.2
    refine ⟨q, ?_, hqmul⟩
    have hq2M : (q.2 : ℝ) ≤ M := by nlinarith
    have hq2' : q.2 ≤ Nat.floor M := Nat.le_floor hq2M
    have hq1P : q.1 ∈ P₁ := by
      simp only [hP₁def, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.ceil_le.mpr hqz, Nat.le_floor (le_of_lt hq4)⟩, hq1⟩
    have hq2P : q.2 ∈ P₂ := by
      simp only [hP₂def, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq2⟩
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, hqmul]
    exact ⟨⟨hq1P, hq2P⟩, hqle, hmW.1⟩
  have h1le : (((R.filter (fun m => ¬ m.Prime)).card : ℕ) : ℝ) ≤ ((T.card : ℕ) : ℝ) := by
    choose! f hf using hex
    have hmaps : Set.MapsTo f ↑(R.filter (fun m => ¬ m.Prime)) ↑T := by
      intro m hm
      exact (hf m hm).1
    have hinj : Set.InjOn f ↑(R.filter (fun m => ¬ m.Prime)) := by
      intro m hm m' hm' h
      have h1 := (hf m hm).2
      have h2 := (hf m' hm').2
      rw [h] at h1
      exact_mod_cast h1.symm.trans h2
    have h := Finset.card_le_card_of_injOn f hmaps hinj
    exact_mod_cast h
  -- each prime of the pair range has at most `4CM/(pΛ)` partners
  have hTw : ∀ v ∈ T, v.1 ∈ P₁ := by
    intro v hv
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1
  have hY4 : Y ^ (1 / 4 : ℝ) = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow M, hMdef, Real.sqrt_eq_rpow Y, ← Real.rpow_mul hY0]
    congr 1
    ring
  have hfib : ∀ p ∈ P₁, ((({v ∈ T | v.1 = p}.card : ℕ) : ℝ) ≤ 4 * C * M / ((p : ℝ) * Λ)) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.Prime.pos hpP
    have hpY : (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    have hpM : (p : ℝ) ≤ Real.sqrt M := by rw [← hY4]; exact hpY
    have hMp : Real.sqrt M ≤ M / (p : ℝ) := by
      rw [le_div_iff₀ hp0]
      calc Real.sqrt M * p ≤ Real.sqrt M * Real.sqrt M :=
            mul_le_mul_of_nonneg_left hpM (Real.sqrt_nonneg M)
        _ = M := by rw [← pow_two]; exact Real.sq_sqrt (by linarith)
    set n := Nat.floor (M / (p : ℝ)) with hn
    have hfloorN2 : N ≤ n := Nat.le_floor (le_trans hN hMp)
    have hb := hpc n hfloorN2
    have hsub : Finset.filter (fun v => v.1 = p) T ⊆
        Finset.image (fun k => (p, k)) ((Finset.range (n + 1)).filter Nat.Prime) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvT' := Finset.mem_filter.mp hv'.1
      have hvprod : v.1 * v.2 ∈ squareWindow Y := hvT'.2.2
      have hv2P : v.2.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hvT'.1).2).2
      have hlt : ((v.1 * v.2 : ℕ) : ℝ) < M := (hwin (v.1 * v.2) hvprod).2
      rw [hv'.2, Nat.cast_mul] at hlt
      have hvn : v.2 ≤ n := by
        apply Nat.le_floor
        rw [le_div_iff₀ hp0]
        nlinarith
      refine Finset.mem_image.mpr ⟨v.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hv2P⟩
      · exact Prod.ext (hv'.2.symm) rfl
    have hcard2 : (Finset.filter (fun v => v.1 = p) T).card ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at h1
      · exact h1
      · intro a b h
        exact congrArg Prod.snd h
    have hb := hpc n hfloorN2
    have hsub : Finset.filter (fun v => v.1 = p) T ⊆
        Finset.image (fun k => (p, k)) ((Finset.range (n + 1)).filter Nat.Prime) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hvT' := Finset.mem_filter.mp hv'.1
      have hvprod : v.1 * v.2 ∈ squareWindow Y := hvT'.2.2
      have hv2P : v.2.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hvT'.1).2).2
      have hlt : ((v.1 * v.2 : ℕ) : ℝ) < M := (hwin (v.1 * v.2) hvprod).2
      rw [hv'.2, Nat.cast_mul] at hlt
      have hvn : v.2 ≤ n := by
        apply Nat.le_floor
        rw [le_div_iff₀ hp0]
        nlinarith
      refine Finset.mem_image.mpr ⟨v.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hv2P⟩
      · exact Prod.ext (hv'.2.symm) rfl
    have hcard2 : (Finset.filter (fun v => v.1 = p) T).card ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at h1
      · exact h1
      · intro a b h
        exact congrArg Prod.snd h
    have hb := hpc n hfloorN2
    have hn1 : (n : ℝ) + 1 ≤ 2 * (M / (p : ℝ)) := by
      have h1 : ((n : ℕ) : ℝ) ≤ M / (p : ℝ) := Nat.floor_le (by positivity)
      have h2 : 1 ≤ M / (p : ℝ) := by
        rw [le_div_iff₀ hp0]
        nlinarith
      linarith
    have hn2 : Λ / 2 ≤ Real.log ((n : ℝ) + 1) := by
      have h1 : Real.sqrt M ≤ (n : ℝ) + 1 := by
        have h2 : M / (p : ℝ) < (n : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (M / (p : ℝ))
          push_cast
          linarith
        linarith
      have hls : Real.log (Real.sqrt M) = Λ / 2 := by
        rw [hΛdef]
        exact Real.log_sqrt (by linarith)
      rw [← hls]
      exact Real.log_le_log (Real.sqrt_pos.2 hMpos) h1
    have hL2 : 0 < Real.log ((n : ℝ) + 1) := by linarith
    have hxa : 0 ≤ (n : ℝ) + 1 := by positivity
    have hΛ2 : Λ ≤ 2 * Real.log ((n : ℝ) + 1) := by linarith
    have hdiv : ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) ≤
        4 * (M / (p : ℝ)) / Λ := by
      rw [div_le_iff₀ hL2]
      have hk : 4 * (M / (p : ℝ)) / Λ * (Λ / 2) = 2 * (M / (p : ℝ)) := by field_simp <;> ring
      have hpos : 0 ≤ 4 * (M / (p : ℝ)) / Λ := by positivity
      have h4 : 4 * (M / (p : ℝ)) / Λ * (Λ / 2) ≤ 4 * (M / (p : ℝ)) / Λ * Real.log ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith : Λ / 2 ≤ Real.log ((n : ℝ) + 1)) hpos
      rw [hk] at h4
      nlinarith
    have hc1 : (((Finset.filter (fun v => v.1 = p) T).card : ℕ) : ℝ) ≤
        (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast hcard2
    calc (((Finset.filter (fun v => v.1 = p) T).card : ℕ) : ℝ) ≤
        (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) := hc1
      _ ≤ C * (n + 1) / Real.log (n + 1) := hb
      _ ≤ C * (4 * (M / (p : ℝ)) / Λ) := by
          convert mul_le_mul_of_nonneg_left hdiv hC using 1 <;> ring
      _ = 4 * C * M / ((p : ℝ) * Λ) := by field_simp <;> ring
  have hTcard : ((T.card : ℕ) : ℝ) ≤ 4 * K * C * M / Λ := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := P₁) (fun v hv => hTw v hv)
    rw [h]
    push_cast
    have hsum : (∑ b ∈ P₁, ((({a ∈ T | Prod.fst a = b}.card : ℕ) : ℝ))) ≤
        ∑ b ∈ P₁, 4 * C * M / ((b : ℝ) * Λ) := by
      apply Finset.sum_le_sum
      intro b hb
      exact hfib b hb
    have hrew : (∑ b ∈ P₁, 4 * C * M / ((b : ℝ) * Λ)) = (4 * C * M / Λ) * (∑ b ∈ P₁, (1 : ℝ) / b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hbP : b.Prime := (Finset.mem_filter.mp hb).2
      have hb0 : (b : ℝ) ≠ 0 := by
        have := Nat.Prime.pos hbP
        exact_mod_cast (by omega : b ≠ 0)
      field_simp <;> ring
    rw [hrew] at hsum
    have hK' : 0 ≤ 4 * C * M / Λ := by positivity
    calc (∑ b ∈ P₁, ((({a ∈ T | Prod.fst a = b}.card : ℕ) : ℝ))) ≤
        (4 * C * M / Λ) * (∑ b ∈ P₁, (1 : ℝ) / b) := hsum
      _ ≤ (4 * C * M / Λ) * K := mul_le_mul_of_nonneg_left hK hK'
      _ = 4 * K * C * M / Λ := by ring
  have hcardR : R.card = (R.filter Nat.Prime).card + (R.filter (fun m => ¬ m.Prime)).card := by
    rw [Finset.card_filter_add_card_filter_not]
  have hsum : ((R.card : ℕ) : ℝ) =
      (((R.filter Nat.Prime).card : ℕ) : ℝ) + (((R.filter (fun m => ¬ m.Prime)).card : ℕ) : ℝ) := by
    rw [hcardR, Nat.cast_add]
  rw [hsum]
  exact (add_le_add hpr (h1le.trans hTcard)).trans (le_of_eq (by ring))

/-- The lab's eventual Chebyshev bound, with a positive constant and an
explicit threshold on the natural index. -/

private theorem prime_count_bound_r2541 :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) ≤ C * (n + 1) / Real.log (n + 1) := by
  obtain ⟨c, hc⟩ := LeanLab.PNTSieve.BrunTitchmarsh.card_range_filter_prime_isBigO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  refine ⟨|c| + 1, by positivity, N + 1, ?_⟩
  intro n hn
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show (1 : ℕ) < n + 1 by omega)
  have h1 : (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) ≤
      c * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
    have h := hN (n + 1) (by omega)
    norm_num only [RCLike.norm_natCast, norm_div, Real.norm_eq_abs] at h
    rw [abs_of_pos hlog] at h
    convert h using 1 <;> ring
  have h2 : c * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤
      (|c| + 1) * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlog.le
    apply mul_le_mul_of_nonneg_right (le_trans (le_abs_self c) (by linarith : |c| ≤ |c| + 1))
      (Nat.cast_nonneg _)
  have h3 : (|c| + 1) * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) =
      (|c| + 1) * (((n : ℕ) : ℝ) + 1) / Real.log (((n : ℕ) : ℝ) + 1) := by
    push_cast
    ring
  exact h1.trans (h2.trans h3.le)

/-- A power of the logarithm is eventually bounded by any positive constant
times a positive power, including the constant `1 = log ^ 0`. -/

private theorem polylog_le_r2541 {s k c : ℝ} (hs : 0 < s) (_hk : 0 ≤ k) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ c * x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop k hs).def hc
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (le_trans (by norm_num) h1)) k),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_trans (by norm_num) h1) s)] at hx
  exact hx
/-- The eventual bound on the count of rough numbers of the square window,
for the cutoff `Y ^ (1/4) * (log X ^ B) ^ (-2)` of the diagonal leaf.  The
constant is `26` times the constant of the eventual prime count. -/

private theorem diagonal_count_eventual_r2541 (B ε : ℝ) (hB : 1 ≤ B) (hεlo : 11 / 24 ≤ ε)
    (hεhi : ε ≤ 5 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      (((squareWindow (windowY X ε)).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) ≤
      26 * C * Real.sqrt (windowY X ε) / Real.log (Real.sqrt (windowY X ε)) := by
  obtain ⟨C₀, hC₀pos, N₀, hpc⟩ := prime_count_bound_r2541
  refine ⟨C₀, hC₀pos, ?_⟩
  set N := max N₀ 1 with hNdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpc' : ∀ n : ℕ, N ≤ n →
      (((Finset.range (n + 1)).filter Nat.Prime).card : ℝ) ≤ C₀ * (n + 1) / Real.log (n + 1) := by
    intro n hn
    exact hpc n (le_trans (le_max_left _ _) hn)
  have hc : 13 / 16 ≤ 7 / 12 + ε / 2 := by linarith
  have he1 : 7 / 12 + ε / 2 ≤ 1 := by linarith
  have htop : ∀ᶠ X : ℝ in Filter.atTop, 1 < X := Filter.eventually_gt_atTop 1
  have hL64 : ∀ᶠ X : ℝ in Filter.atTop, 64 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 64
  have hlogL : ∀ᶠ X : ℝ in Filter.atTop, Real.log (Real.log X) ≤ Real.log X / (32 * B) := by
    have h := (isLittleO_log_rpow_rpow_atTop 1 one_pos).def (one_div_pos.mpr (by linarith : (0 : ℝ) < 32 * B))
    filter_upwards [Real.tendsto_log_atTop.eventually h, hL64] with X hX hL
    have h1 : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hL
    have h2 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log X)
    simp only [Real.norm_eq_abs] at hX
    rw [abs_of_nonneg (Real.rpow_nonneg h2 1), abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log X) 1)] at hX
    simp only [Real.rpow_one] at hX
    convert hX using 1 <;> ring
  have hY16 : ∀ᶠ X : ℝ in Filter.atTop, 16 ≤ windowY X ε := by
    filter_upwards [htop, polylog_le_r2541 (s := 13 / 16) (k := 0) (c := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num)] with X hX1 hX2
    exact one_le_inv_mul_r2541 (by norm_num) (by simpa only [Real.rpow_zero] using hX2) |>.trans
      (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith))
  have hzp : ∀ X : ℝ, 1 < X → (Real.log X ^ B) ^ (-2 : ℤ) = (Real.log X ^ (2 * B))⁻¹ := by
    intro X hX
    have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)
    rw [← Real.rpow_intCast (Real.log X ^ B) (-2 : ℤ), ← Real.rpow_mul hL]
    push_cast
    have hexp : B * (-2 : ℝ) = -(2 * B) := by ring
    rw [hexp, Real.rpow_neg hL]
  have hY4 : ∀ᶠ X : ℝ in Filter.atTop,
      windowY X ε ^ (1 / 4 : ℝ) = X ^ ((7 / 12 + ε / 2) / 4 : ℝ) := by
    filter_upwards [htop] with X hX1
    change (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) = _
    rw [← Real.rpow_mul (by linarith : 0 ≤ X)]
    congr 1
    ring
  have hYge : ∀ᶠ X : ℝ in Filter.atTop, X ^ (13 / 64 : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) := by
    filter_upwards [htop, hY4] with X hX1 hY4'
    rw [hY4']
    exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  have hroot4 : ∀ᶠ X : ℝ in Filter.atTop,
      Real.sqrt (Real.sqrt (windowY X ε)) = windowY X ε ^ (1 / 4 : ℝ) := by
    filter_upwards [htop] with X hX1
    have h0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    calc Real.sqrt (Real.sqrt (windowY X ε)) = (Real.sqrt (windowY X ε)) ^ (1 / 2 : ℝ) :=
          Real.sqrt_eq_rpow _
      _ = windowY X ε ^ ((1 / 2 : ℝ) / 2) := (Real.rpow_div_two_eq_sqrt (1 / 2 : ℝ) h0).symm
      _ = windowY X ε ^ (1 / 4 : ℝ) := by norm_num
  have hz34 : ∀ᶠ X : ℝ in Filter.atTop,
      34 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    filter_upwards [htop, hL64, polylog_le_r2541 (s := 13 / 64) (k := 2 * B) (c := 1 / 34)
      (by norm_num) (by linarith : (0 : ℝ) ≤ 2 * B) (by norm_num), hYge] with X hX1 hL64' hX2 hYge'
    have hL : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hL64'
    have hLp : 0 < Real.log X ^ (2 * B) := Real.rpow_pos_of_pos hL _
    rw [hzp X hX1]
    have h1 : 34 * Real.log X ^ (2 * B) ≤ X ^ (13 / 64 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 34)
      have h3 : 34 * ((1 / 34) * X ^ (13 / 64 : ℝ)) = X ^ (13 / 64 : ℝ) := by field_simp
      rw [h3] at h2
      exact h2
    have h2 : 34 ≤ X ^ (13 / 64 : ℝ) * (Real.log X ^ (2 * B))⁻¹ := (le_mul_inv_iff₀ hLp).mpr h1
    exact h2.trans (mul_le_mul_of_nonneg_right hYge' (by positivity))
  have hlogz : ∀ᶠ X : ℝ in Filter.atTop,
      (7 / 12 + ε / 2) / 4 * Real.log X - Real.log X / 16 ≤
        Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) := by
    filter_upwards [htop, hL64, hlogL, hY4] with X hX1 hL64' hlogL' hY4'
    have hL : 0 < Real.log X := by linarith
    have hw : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith : 0 < X) _
    have hLB : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
    have hLBz : (Real.log X ^ B) ^ (-2 : ℤ) ≠ 0 := by
      rw [zpow_neg]
      positivity
    rw [Real.log_mul (Real.rpow_pos_of_pos hw _).ne' hLBz, hY4', hzp X hX1,
      Real.log_inv, Real.log_rpow (by linarith) _, Real.log_rpow hL _]
    have h2 : 2 * B * Real.log (Real.log X) ≤ Real.log X / 16 := by
      have hB0 : 0 ≤ 2 * B := by linarith
      have h3 := mul_le_mul_of_nonneg_left hlogL' hB0
      have h4 : 2 * B * (Real.log X / (32 * B)) = Real.log X / 16 := by field_simp <;> ring
      rw [h4] at h3
      linarith
    linarith
  have hz3 : ∀ᶠ X : ℝ in Filter.atTop,
      Real.sqrt (windowY X ε) ≤ (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) ^ 3 := by
    filter_upwards [htop, hlogz, hL64] with X hX1 hlogz' hL64'
    have hL : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hL64'
    have hw : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith : 0 < X) _
    have hzz : 0 < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
      rw [hzp X hX1]
      exact mul_pos (Real.rpow_pos_of_pos hw _) (inv_pos.mpr (Real.rpow_pos_of_pos hL _))
    have hlogY : Real.log (Real.sqrt (windowY X ε)) = (7 / 12 + ε / 2) / 2 * Real.log X := by
      unfold windowY
      rw [Real.log_sqrt (Real.rpow_nonneg (by linarith : 0 ≤ X) _), Real.log_rpow (by linarith) _]
      ring
    have hkey : Real.log (Real.sqrt (windowY X ε)) ≤
        3 * Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) := by
      rw [hlogY]
      have h2 : 3 / 16 * Real.log X ≤ (7 / 12 + ε / 2) / 4 * Real.log X := by
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) / 16 ≤ (7 / 12 + ε / 2) / 4)
          (by linarith : 0 ≤ Real.log X)]
      have h3 : (7 / 12 + ε / 2) / 2 * Real.log X ≤
          3 * ((7 / 12 + ε / 2) / 4 * Real.log X - Real.log X / 16) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    rw [← Real.rpow_natCast]
    exact (Real.le_rpow_iff_log_le (Real.sqrt_pos_of_pos hw) hzz).mpr (by simpa using hkey)
  have hsqN : ∀ᶠ X : ℝ in Filter.atTop,
      (N : ℝ) ≤ Real.sqrt (Real.sqrt (windowY X ε)) := by
    filter_upwards [htop, hYge, hroot4,
      polylog_le_r2541 (s := 13 / 64) (k := 0) (c := 1 / (N : ℝ)) (by norm_num) (by norm_num)
        (one_div_pos.mpr hNpos)] with X hX1 hYge' hroot4' hX2
    have h2 : N ≤ X ^ (13 / 64 : ℝ) :=
      one_le_inv_mul_r2541 hNpos (by simpa only [Real.rpow_zero] using hX2)
    rw [hroot4']
    exact h2.trans hYge'
  have hK6 : ∀ᶠ X : ℝ in Filter.atTop,
      (∑ p ∈ (Finset.Icc (Nat.ceil (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)))
        (Nat.floor (windowY X ε ^ (1 / 4 : ℝ)))).filter Nat.Prime, (1 : ℝ) / p) ≤ 6 := by
    filter_upwards [htop, hz34, hlogz, hY4, hL64, hroot4, hY16] with X hX1 hz34' hlogz' hY4' hL64' hroot4' hY16'
    have hL : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hL64'
    set z := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) with hzdef
    have hzz : 0 < z := lt_of_lt_of_le (by norm_num) hz34'
    have hceil : 34 ≤ Nat.ceil z := by
      have h := Nat.le_ceil z
      exact_mod_cast (le_trans hz34' h)
    have hceil1 : (1 : ℕ) ≤ Nat.ceil z := by omega
    have hhalf : z / 2 ≤ ((Nat.ceil z - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hceil1]
      nlinarith [Nat.le_ceil z]
    have hlogA : Real.log z - Real.log 2 ≤ Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) := by
      have h1 : Real.log (z / 2) ≤ Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith : 0 < z / 2) hhalf
      rw [Real.log_div (ne_of_gt hzz) (by norm_num : (2 : ℝ) ≠ 0)] at h1
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9.le]
    have hlogz9 : 9 / 64 * Real.log X - 1 ≤ Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) := by
      have h1 : 9 / 64 * Real.log X ≤
          (7 / 12 + ε / 2) / 4 * Real.log X - Real.log X / 16 := by
        nlinarith [mul_le_mul_of_nonneg_right
          (by linarith : (9 : ℝ) / 64 + 1 / 16 ≤ (7 / 12 + ε / 2) / 4) (by linarith : 0 ≤ Real.log X)]
      linarith
    have h7 : 7 ≤ Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) := by linarith
    have h8 : Real.log ((Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) : ℕ) : ℝ) ≤
        8 * Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) := by
      have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
      have h1 : ((Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) : ℕ) : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hY0 _)
      have hfloorpos : 0 < ((Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) := by
          have h3 : (4 : ℝ) ≤ Real.sqrt (windowY X ε) := by
            nlinarith [Real.sq_sqrt hY0, hY16', Real.sqrt_nonneg (windowY X ε)]
          calc (2 : ℝ) = Real.sqrt 4 := by norm_num
            _ ≤ Real.sqrt (Real.sqrt (windowY X ε)) := Real.sqrt_le_sqrt (by linarith)
            _ = windowY X ε ^ (1 / 4 : ℝ) := hroot4'
        have h4 : 1 ≤ Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) := Nat.le_floor (by linarith)
        exact_mod_cast (show 0 < Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) by omega)
      have h2 : Real.log ((Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) : ℕ) : ℝ) ≤
          Real.log (windowY X ε ^ (1 / 4 : ℝ)) := Real.log_le_log hfloorpos h1
      have h3 : Real.log (windowY X ε ^ (1 / 4 : ℝ)) = (7 / 12 + ε / 2) / 4 * Real.log X := by
        rw [hY4', Real.log_rpow (by linarith) _]
      rw [h3] at h2
      have h4 : Real.log X / 8 ≤ Real.log ((Nat.ceil z - 1 : ℕ) : ℝ) := by linarith
      have h5 : (7 / 12 + ε / 2) * Real.log X ≤ 1 * Real.log X :=
        mul_le_mul_of_nonneg_right he1 hL.le
      nlinarith
    by_cases hAB : Nat.ceil z ≤ Nat.floor (windowY X ε ^ (1 / 4 : ℝ))
    · exact sum_inv_primes_Icc_le_six_r2541 (Nat.ceil z) (Nat.floor (windowY X ε ^ (1 / 4 : ℝ)))
        (by omega) hAB h7 h8
    · have hempty : Nat.floor (windowY X ε ^ (1 / 4 : ℝ)) < Nat.ceil z := by omega
      rw [Finset.Icc_eq_empty_of_lt hempty]
      simp
  filter_upwards [hY16, hz34, hz3, hsqN, hK6] with X hY16' hz34' hz3' hsqN' hK6'
  have hz1 : 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by linarith
  have h : (((squareWindow (windowY X ε)).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) ≤
      26 * C₀ * Real.sqrt (windowY X ε) / Real.log (Real.sqrt (windowY X ε)) := by
    have h' := rough_window_count_le_r2541 (N := N) (C := C₀) (K := 6) hC₀pos.le hY16' hz1 hz3'
      hsqN' hpc' hK6'
    simpa only [show (2 : ℝ) + 4 * 6 = 26 by ring] using h'
  exact h

/-- The final arithmetic of the diagonal leaf: the count bound over `H`
against `log X ^ (3A + 1)`, using `√Y * log X ^ (3A) ≤ H` and
`log √Y ≥ (13 / 32) log X`. -/

private theorem diagonal_final_step_r2541 (A B ε C X H : ℝ) (hC : 0 < C) (hX : 2 ≤ X)
    (hHp : 0 < H) (hc1 : 13 / 16 ≤ 7 / 12 + ε / 2)
    (hc : (((squareWindow (windowY X ε)).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) ≤
      26 * C * Real.sqrt (windowY X ε) / Real.log (Real.sqrt (windowY X ε)))
    (hroot : Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H) :
    (∑ m ∈ squareWindow (windowY X ε),
      ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H ≤
      (64 * C + 1) / Real.log X ^ (3 * A + 1) := by
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hsweep : 26 * Real.log X ≤ 64 * Real.log (Real.sqrt (windowY X ε)) := by
    unfold windowY
    rw [Real.log_sqrt (Real.rpow_nonneg (by linarith : 0 ≤ X) _), Real.log_rpow (by linarith) _]
    have h := mul_le_mul_of_nonneg_right hc1 hL.le
    nlinarith
  have hΛpos : 0 < Real.log (Real.sqrt (windowY X ε)) := by linarith
  have hLA : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hL _
  have hΛne : Real.log (Real.sqrt (windowY X ε)) ≠ 0 := hΛpos.ne'
  have hLAne : Real.log X ^ (3 * A) ≠ 0 := hLA.ne'
  have hroot' : Real.sqrt (windowY X ε) / H ≤ 1 / Real.log X ^ (3 * A) := by
    rw [div_le_iff₀ hHp, one_div_mul_eq_div]
    exact (le_div_iff₀ hLA).mpr hroot
  rw [rough_sq_sum_eq_card_r2541]
  have huv : Real.log X ^ (3 * A + 1) = Real.log X ^ (3 * A) * Real.log X := by
    rw [Real.rpow_add hL, Real.rpow_one]
  have hkey : 26 * C * Real.log X ≤ (64 * C + 1) * Real.log (Real.sqrt (windowY X ε)) := by
    have h2 : C * (26 * Real.log X) ≤ C * (64 * Real.log (Real.sqrt (windowY X ε))) :=
      mul_le_mul_of_nonneg_left hsweep hC.le
    nlinarith
  calc (((squareWindow (windowY X ε)).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ (p : ℝ))).card : ℝ) / H ≤
      (26 * C * Real.sqrt (windowY X ε) / Real.log (Real.sqrt (windowY X ε))) / H :=
        div_le_div_of_nonneg_right hc hHp.le
    _ = 26 * C * (Real.sqrt (windowY X ε) / H) / Real.log (Real.sqrt (windowY X ε)) := by
        field_simp <;> ring
    _ ≤ 26 * C * (1 / Real.log X ^ (3 * A)) / Real.log (Real.sqrt (windowY X ε)) := by
        apply div_le_div_of_nonneg_right _ hΛpos.le
        exact mul_le_mul_of_nonneg_left hroot' (by positivity)
    _ = (26 * C) / (Real.log X ^ (3 * A) * Real.log (Real.sqrt (windowY X ε))) := by
        field_simp <;> ring
    _ = (26 * C * Real.log X) / (Real.log X ^ (3 * A) * Real.log (Real.sqrt (windowY X ε)) *
        Real.log X) := by field_simp <;> ring
    _ ≤ ((64 * C + 1) * Real.log (Real.sqrt (windowY X ε))) / (Real.log X ^ (3 * A) *
        Real.log (Real.sqrt (windowY X ε)) * Real.log X) :=
        div_le_div_of_nonneg_right hkey (by positivity)
    _ = (64 * C + 1) / (Real.log X ^ (3 * A) * Real.log X) := by
        field_simp <;> ring
    _ = (64 * C + 1) / Real.log X ^ (3 * A + 1) := by rw [huv]

/-- LEAF: diagonal contribution of the short arc energy in the shorter residue
above the root scale. The weighted square sum diagonal term, the sum of the
squared rough weights over the square window divided by H, is bounded by a
constant over log X to the 3 A + 1 uniformly in the stated parameter range.
This separates the rough density and diagonal orthogonality step from the
analytic cancellation on the minor arcs. -/
theorem leaf_short_arc_diagonal_energy_le_log (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          (∑ m ∈ squareWindow (windowY X ε),
            ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
              (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H ≤
            C / Real.log X ^ (3 * A + 1) := by
  -- Constants: any positive `B0` and `eta`; the constant comes from the prime count.
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hεlo hεhi
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨C, hCpos, hcount⟩ := diagonal_count_eventual_r2541 B ε hB hεlo hεhi
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hcount
  refine ⟨64 * C + 1, max 2 X₁, by positivity, le_max_left _ _, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hroot
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hX)
  have hHp : 0 < H := by
    have := Real.rpow_pos_of_pos hXpos (1 - ε)
    linarith
  exact diagonal_final_step_r2541 A B ε C X H hCpos (le_trans (le_max_left _ _) hX) hHp (by linarith)
    (hX₁ X (le_trans (le_max_right _ _) hX)) hroot

/-- LEAF: lower half of the shorter residue short arc energy, for
11 / 24 ≤ epsilon ≤ 1 / 2 where the window exponent is at most 5 / 6. The
short arc integral at a minor arc point is bounded by its explicit diagonal
term plus a saving of 3 A + 1 logarithms. This is the off diagonal
cancellation estimate on the lower half, with the diagonal term kept
explicit so that it can be bounded separately. -/
theorem leaf_short_arc_energy_low_epsilon (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 1 / 2 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
            (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              C / Real.log X ^ (3 * A + 1) := by
  sorry

/-- LEAF: upper half of the shorter residue short arc energy, for
1 / 2 ≤ epsilon ≤ 5 / 6 where the window exponent is at least 5 / 6. The
short arc integral at a minor arc point is bounded by its explicit diagonal
term plus a saving of 3 A + 1 logarithms. This is the off diagonal
cancellation estimate on the upper half, with the diagonal term kept
explicit so that it can be bounded separately. -/
theorem leaf_short_arc_energy_high_epsilon (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      1 / 2 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
            (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              C / Real.log X ^ (3 * A + 1) := by
  sorry

/-- Assembly of the shorter residue short arc energy above the root scale
from the diagonal bound and the two off diagonal epsilon range estimates.
The parameter constants are the maximum of the B0 thresholds, the minimum of
the eta values, the sum of the constants and the maximum of the X0 cutoffs;
for epsilon at most one half we use the lower range leaf and otherwise the
upper range leaf, and the diagonal is absorbed with the separate diagonal
bound. -/
theorem leaf_shorter_residue_short_arc_energy_above_root_split
    (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) ≤ H →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
            ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2) ≤
              C / Real.log X ^ (3 * A + 1) := by
  obtain ⟨Bd, hBd, hdiag⟩ := leaf_short_arc_diagonal_energy_le_log A hA
  obtain ⟨Bl, hBl, hlow⟩ := leaf_short_arc_energy_low_epsilon A hA
  obtain ⟨Bh, hBh, hhigh⟩ := leaf_short_arc_energy_high_epsilon A hA
  refine ⟨max (max Bd Bl) Bh, ?_, ?_⟩
  · exact lt_of_lt_of_le hBd (le_trans (le_max_left _ _) (le_max_left _ _))
  intro B hB ε hlo hhi
  have hBd' : Bd ≤ B := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hB
  have hBl' : Bl ≤ B := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hB
  have hBh' : Bh ≤ B := (le_max_right _ _).trans hB
  by_cases hε : ε ≤ 1 / 2
  · obtain ⟨ηl, hηl, Cl, Xl, hCl, hXl, hleaf⟩ := hlow B hBl' ε hlo hε
    obtain ⟨ηd, hηd, Cd, Xd, hCd, hXd, hdcard⟩ := hdiag B hBd' ε hlo hhi
    refine ⟨min ηl ηd, lt_min hηl hηd, Cl + Cd, max Xl Xd,
      add_pos hCl hCd, le_trans hXl (le_max_left _ _), ?_⟩
    intro X H hX hlowH hHX hHY hH718 hshort hθ hroot α hα
    have hXl' : Xl ≤ X := (le_max_left _ _).trans hX
    have hXd' : Xd ≤ X := (le_max_right _ _).trans hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hXl hXl'
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hY1 : (1 : ℝ) ≤ windowY X ε := by
      unfold windowY
      exact Real.one_le_rpow hX1 (by linarith)
    have hθl : H < windowY X ε ^ (2 / 3 + ηl) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_left ηl ηd]))
    have hθd : H < windowY X ε ^ (2 / 3 + ηd) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_right ηl ηd]))
    have h1 := hleaf X H hXl' hlowH hHX hHY hH718 hshort hθl hroot α hα
    have h0 := hdcard X H hXd' hlowH hHX hHY hH718 hshort hθd hroot
    calc
      (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
        ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2)
          ≤ (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              Cl / Real.log X ^ (3 * A + 1) := h1
      _ ≤ Cd / Real.log X ^ (3 * A + 1) +
            Cl / Real.log X ^ (3 * A + 1) := add_le_add h0 le_rfl
      _ = (Cl + Cd) / Real.log X ^ (3 * A + 1) := by ring
  · have hε' : 1 / 2 ≤ ε := le_of_not_ge hε
    obtain ⟨ηh, hηh, Ch, Xh, hCh, hXh, hleaf⟩ := hhigh B hBh' ε hε' hhi
    obtain ⟨ηd, hηd, Cd, Xd, hCd, hXd, hdcard⟩ := hdiag B hBd' ε hlo hhi
    refine ⟨min ηh ηd, lt_min hηh hηd, Ch + Cd, max Xh Xd,
      add_pos hCh hCd, le_trans hXh (le_max_left _ _), ?_⟩
    intro X H hX hlowH hHX hHY hH718 hshort hθ hroot α hα
    have hXh' : Xh ≤ X := (le_max_left _ _).trans hX
    have hXd' : Xd ≤ X := (le_max_right _ _).trans hX
    have hX2 : (2 : ℝ) ≤ X := le_trans hXh hXh'
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hY1 : (1 : ℝ) ≤ windowY X ε := by
      unfold windowY
      exact Real.one_le_rpow hX1 (by linarith)
    have hθh : H < windowY X ε ^ (2 / 3 + ηh) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_left ηh ηd]))
    have hθd : H < windowY X ε ^ (2 / 3 + ηd) :=
      hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
        (by linarith [min_le_right ηh ηd]))
    have h1 := hleaf X H hXh' hlowH hHX hHY hH718 hshort hθh hroot α hα
    have h0 := hdcard X H hXd' hlowH hHX hHY hH718 hshort hθd hroot
    calc
      (∫ β in (-(1 / (2 * H)))..(1 / (2 * H)),
        ‖roughSum (windowY X ε) (Real.log X ^ B) (α + β)‖ ^ 2)
          ≤ (∑ m ∈ squareWindow (windowY X ε),
              ‖roughWeight ((windowY X ε) ^ (1 / 4 : ℝ) *
                (Real.log X ^ B) ^ (-2 : ℤ)) m‖ ^ 2) / H +
              Ch / Real.log X ^ (3 * A + 1) := h1
      _ ≤ Cd / Real.log X ^ (3 * A + 1) +
            Ch / Real.log X ^ (3 * A + 1) := add_le_add h0 le_rfl
      _ = (Ch + Cd) / Real.log X ^ (3 * A + 1) := by ring

end LeanLab.KumchevLiu2007.Task768rP12

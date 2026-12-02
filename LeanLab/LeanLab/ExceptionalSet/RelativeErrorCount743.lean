import LeanLab.ExceptionalSet.MeanSquareBridge729

/-!
The exceptional count in the unnumbered display following P0029 page 13 display 3.8.
The constant is independent of the relative error threshold.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026

open Finset Real Supply385

/-- The squared relative error summed over positive even indices in the middle of
the unnumbered display after P0029 page 13 display 3.8. -/
theorem relative_error_energy {Θ ε : ℝ} (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      (∑ n ∈ (Ioc 0 X).filter Even, (error n / ((n : ℝ) * Sing n)) ^ 2) ≤
        C * (X : ℝ) ^ (2 * Θ - 1 / 2 + ε) := by
  classical
  obtain ⟨K, hK, hE⟩ := Supply729.even_error_energy729 Θ hΘ1 hΘ2 hZF ε hε
  let γ := 2 * Θ - 1 / 2 + ε
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let r := (2 : ℝ) ^ (-γ)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C := (K / C0 ^ 2) / (1 - r)
  have hC : 0 ≤ C := div_nonneg (div_nonneg hK (sq_nonneg _)) (by linarith)
  have hrec : C * (1 - r) = K / C0 ^ 2 := div_mul_cancel₀ _ (by linarith : 1 - r ≠ 0)
  refine ⟨C, hC, fun X => ?_⟩
  let e := fun n : ℕ => (error n / ((n : ℝ) * Sing n)) ^ 2
  change ∑ n ∈ (Ioc 0 X).filter Even, e n ≤ C * (X : ℝ) ^ γ
  induction X using Nat.strong_induction_on with
  | h X ih =>
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp [Real.zero_rpow hγ.ne']
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    have hhalf := ih (X / 2) (Nat.div_lt_self hX (by decide))
    have hdiv : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self X 2
    have hratio : ((X / 2 : ℕ) : ℝ) ^ γ ≤ r * (X : ℝ) ^ γ := calc
      _ ≤ ((X : ℝ) / 2) ^ γ := Real.rpow_le_rpow (by positivity) hdiv hγ.le
      _ = _ := by
        dsimp only [r]
        rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    let upper := (Ioc (X / 2) X).filter Even
    have hs : upper ⊆ (range (X + 1)).filter Even := by
      intro n hn
      obtain ⟨hn, he⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2), he⟩
    have hmid : ∑ n ∈ upper, e n ≤ K * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) / (C0 * X) ^ 2 := calc
      _ ≤ ∑ n ∈ upper, (error n) ^ 2 / (C0 * X) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have hn2 : (X : ℝ) ≤ 2 * n := by
          have := (mem_Ioc.mp (mem_filter.mp hn).1).1
          exact_mod_cast (by omega : X ≤ 2 * n)
        have hden : C0 * X ≤ n * Sing n := calc
          _ ≤ C0 * (2 * n) := mul_le_mul_of_nonneg_left hn2 C0_pos.le
          _ = n * (2 * C0) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Sing_ge n) (Nat.cast_nonneg n)
        dsimp only [e]
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (mul_pos C0_pos hx))
          (pow_le_pow_left₀ (mul_nonneg C0_pos.le hx.le) hden 2)
      _ = (∑ n ∈ upper, (error n) ^ 2) / (C0 * X) ^ 2 := (sum_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (hE X hX)) (sq_nonneg _)
    have hpow : (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) = (X : ℝ) ^ γ * (X : ℝ) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hx]
      congr 1
      dsimp [γ]
      ring
    rw [hpow] at hmid
    have hblocks : Ioc 0 X = Ioc 0 (X / 2) ∪ Ioc (X / 2) X :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)).symm
    have hdis : Disjoint ((Ioc 0 (X / 2)).filter Even) upper := by
      refine disjoint_left.mpr fun n hn hm => ?_
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hn).1).2) (mem_Ioc.mp (mem_filter.mp hm).1).1
    rw [hblocks, filter_union, sum_union hdis]
    calc
      _ ≤ C * (r * (X : ℝ) ^ γ) + (K * ((X : ℝ) ^ γ * (X : ℝ) ^ 2)) / (C0 * X) ^ 2 :=
        add_le_add (hhalf.trans (mul_le_mul_of_nonneg_left hratio hC)) hmid
      _ = _ := by
        have hsum : C * r + K / C0 ^ 2 = C := by linarith [hrec]
        calc _ = (C * r + K / C0 ^ 2) * (X : ℝ) ^ γ := by
                    field_simp [C0_pos.ne', hx.ne']
             _ = _ := by rw [hsum]

/-- The number of positive even indices up to X where the weighted count differs from
the singular main term by more than its fraction η. Source is P0029 page 13 after 3.8. -/
theorem relative_error_exception_count {Θ ε : ℝ} (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ X : ℕ,
      (((Ioc 0 X).filter fun n => Even n ∧ η * n * Sing n < |error n|).card : ℝ) ≤
        C / η ^ 2 * (X : ℝ) ^ (2 * Θ - 1 / 2 + ε) := by
  classical
  obtain ⟨C, hC, henergy⟩ := relative_error_energy hΘ1 hΘ2 hZF hε
  refine ⟨C, hC, fun η hη X => ?_⟩
  have h := count_from_energy
    (s := (Ioc 0 X).filter fun n => Even n ∧ η * n * Sing n < |error n|)
    (t := (Ioc 0 X).filter Even) (f := fun n => error n / ((n : ℝ) * Sing n)) hη
    (by intro n hn; obtain ⟨hn, he, _⟩ := mem_filter.mp hn; exact mem_filter.mpr ⟨hn, he⟩)
    (by
      intro n hn
      obtain ⟨hn, _, hbad⟩ := mem_filter.mp hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      have hpos := mul_pos hn' (Sing_pos n)
      rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, ← mul_assoc]
      exact hbad.le)
    (henergy X)
  convert h using 1
  ring

/-- Outside the exceptional set the weighted count reaches half the singular main term.
Source is P0029 page 13 in the paragraph following the relative error bound. -/
theorem half_main_term_exception_count {Θ ε : ℝ} (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      (((Ioc 0 X).filter fun n => Even n ∧ r2 n < n * Sing n / 2).card : ℝ) ≤
        C * (X : ℝ) ^ (2 * Θ - 1 / 2 + ε) := by
  classical
  obtain ⟨C, hC, h⟩ := relative_error_exception_count hΘ1 hΘ2 hZF hε
  refine ⟨C / (1 / 2 : ℝ) ^ 2, by positivity, fun X => ?_⟩
  refine le_trans ?_ (h (1 / 2) (by norm_num) X)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, he, hsmall⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, he, ?_⟩
  dsimp only [error]
  linarith [neg_le_abs (r2 n - n * Sing n)]


open Filter Topology in
/-- With a zero free line below three quarters, the relative error exceptions at
any fixed positive threshold have density zero. Source is P0029 page 13 after 3.8. -/
theorem relative_error_density_zero {Θ η : ℝ} (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (hη : 0 < η) :
    Tendsto (fun X : ℕ =>
      (((Ioc 0 X).filter fun n => Even n ∧ η * n * Sing n < |error n|).card : ℝ) / X)
      atTop (𝓝 0) := by
  let d := 3 / 4 - Θ
  have hd : 0 < d := sub_pos.mpr hΘ2
  obtain ⟨C, _, h⟩ := relative_error_exception_count hΘ1 hΘ2 hZF hd
  have hlim : Tendsto (fun X : ℕ => C / η ^ 2 * (X : ℝ) ^ (-d)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hd |>.comp tendsto_natCast_atTop_atTop).const_mul (C / η ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ C / η ^ 2 * (X : ℝ) ^ (2 * Θ - 1 / 2 + d) / X :=
      div_le_div_of_nonneg_right (h η hη X) hx.le
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hx.ne']
      congr 2
      dsimp [d]
      ring

end LeanLab.ExceptionalSet.BG2026

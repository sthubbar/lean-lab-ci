import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Iwaniec 1974, On zeros of Dirichlet's L series, Invent. Math. 23, page 101, proof of Lemma 8,
read on the page image of `papers/Iwaniec1974.pdf`. S14, FABLE RESET BURST fable-20261129.

The printed proof sets `log Z = 2l`, `log Y = 60 (l log 2l)^(3/4)`, assumes `Y ≤ Z`, puts
`z₁ = l / log Y` and states: "An easy computation shows that `η < ε_{600 z₁}` and
`3 l γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1`", with `γ_k = exp (k log² 6k)` and
`ε_k = (3k)^(-2) log^(-1) 6k` of Lemma 4, page 99, and `η^(-1) = √l (log 2l)^(3/4)`,
`l = log q(|t| + 3)` of page 97.

`iwaniec_easy_computation_false1129` exhibits `l = exp 40 / 2`, which is `log q(|t| + 3)` for
`q = 3` and a suitable `t`, where `Y ≤ Z` holds and the first claimed inequality fails, so the
printed conjunction fails. Floating point puts the failing range of the first inequality at
`23.1 < log l < 77.5` and of the second at `23.1 < log l < 226.35`, see
`numerics/iwaniec_easy_computation_1129.py`. This is a gap in the printed proof of Lemma 8; it
does not refute Lemma 8, Theorem 2 or any lab statement.
`iwaniec_easy_computation_second_false1129` takes `l = exp 100 / 2`, where the first inequality
holds and the second fails.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Real

/-- Iwaniec 1974 page 101, proof of Lemma 8: the printed easy computation fails at
`l = exp 40 / 2` although `Y ≤ Z` there. -/
theorem iwaniec_easy_computation_false1129 :
    ∃ l : ℝ, (∃ q : ℕ, 3 ≤ q ∧ ∃ t : ℝ, l = Real.log ((q : ℝ) * (|t| + 3))) ∧
      Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) ≤ Real.exp (2 * l) ∧
      ¬ ((Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ <
            ((3 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2)⁻¹ *
              (Real.log (6 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))))⁻¹ ∧
          3 * l * Real.exp ((200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) *
              Real.log (6 * (200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2) *
            Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) ^
              ((Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ -
                ((3 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2)⁻¹ *
                  (Real.log (6 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))))⁻¹)
            < 1) := by
  set u : ℝ := Real.exp 10 with hu_def
  have hu0 : 0 < u := Real.exp_pos 10
  have hu600 : 600 ≤ u := by
    have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
    rw [hu_def, h1]; nlinarith [h3]
  set l : ℝ := u ^ 4 / 2 with hl_def
  have h2l : 2 * l = u ^ 4 := by rw [hl_def]; ring
  have hlog2l : Real.log (2 * l) = 40 := by
    rw [h2l, Real.log_pow, hu_def, Real.log_exp]; norm_num
  set a : ℝ := (20 : ℝ) ^ (3 / 4 : ℝ) with ha_def
  set b : ℝ := (40 : ℝ) ^ (3 / 4 : ℝ) with hb_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have ha4 : a ^ 4 = 8000 := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hb4 : b ^ 4 = 64000 := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha10 : a ≤ 10 := by
    by_contra h
    rw [not_le] at h
    have : (10 : ℝ) ^ 4 < a ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [ha4] at this; norm_num at this
  have hb16 : b ≤ 16 := by
    by_contra h
    rw [not_le] at h
    have : (16 : ℝ) ^ 4 < b ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hb4] at this; norm_num at this
  have hP : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) = a * u ^ 3 := by
    have e1 : l * Real.log (2 * l) = 20 * u ^ 4 := by rw [hlog2l, hl_def]; ring
    rw [e1, Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu0.le]
    norm_num
  have hsq : Real.sqrt l = u ^ 2 / Real.sqrt 2 := by
    rw [hl_def, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hz : l / (60 * (a * u ^ 3)) = u / (120 * a) := by
    rw [hl_def]; field_simp; ring
  refine ⟨l, ⟨3, le_refl 3, Real.exp l / 3 - 3, ?_⟩, ?_, ?_⟩
  · have hl8 : 8 ≤ l := by
      rw [hl_def]
      have : (600 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu600 4
      nlinarith
    have hexp : 9 ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    have habs : |Real.exp l / 3 - 3| = Real.exp l / 3 - 3 := abs_of_nonneg (by linarith)
    rw [habs]
    push_cast
    rw [show (3 : ℝ) * (Real.exp l / 3 - 3 + 3) = Real.exp l by ring, Real.log_exp]
  · rw [hP, h2l]
    apply Real.exp_le_exp.mpr
    have : 60 * a ≤ u := by linarith
    have hu3 : 0 ≤ u ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hu3]
  · rintro ⟨hlt, -⟩
    rw [hP, hsq, hlog2l, hz] at hlt
    rw [show (40 : ℝ) ^ (3 / 4 : ℝ) = b from rfl] at hlt
    have hk3 : 3 * (600 * (u / (120 * a))) = 15 * u / a := by field_simp; ring
    have hk6 : 6 * (600 * (u / (120 * a))) = 30 * u / a := by field_simp; ring
    rw [hk3, hk6] at hlt
    have hL : 10 ≤ Real.log (30 * u / a) := by
      have h1 : u ≤ 30 * u / a := by
        rw [le_div_iff₀ ha0]; nlinarith
      have h2 : Real.log u ≤ Real.log (30 * u / a) := Real.log_le_log hu0 h1
      rw [hu_def, Real.log_exp] at h2
      exact h2
    have hL0 : 0 < Real.log (30 * u / a) := by linarith
    have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hs20 : 0 < Real.sqrt 2 := by positivity
    -- hlt : (u^2 / √2 * b)⁻¹ < ((15u/a)^2)⁻¹ * (log (30u/a))⁻¹
    have e1 : (u ^ 2 / Real.sqrt 2 * b)⁻¹ = Real.sqrt 2 / (u ^ 2 * b) := by
      field_simp
    have e2 : ((15 * u / a) ^ 2)⁻¹ * (Real.log (30 * u / a))⁻¹ =
        a ^ 2 / (225 * u ^ 2 * Real.log (30 * u / a)) := by
      field_simp; ring
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
    have hab : a ^ 2 * b ≤ 1600 := by
      have : a ^ 2 ≤ 100 := by nlinarith
      nlinarith
    have hu2 : 0 < u ^ 2 := by positivity
    have key : a ^ 2 * (u ^ 2 * b) ≤ Real.sqrt 2 * (225 * u ^ 2 * Real.log (30 * u / a)) := by
      have h1 : a ^ 2 * (u ^ 2 * b) = (a ^ 2 * b) * u ^ 2 := by ring
      have h2 : Real.sqrt 2 * (225 * u ^ 2 * Real.log (30 * u / a)) =
          (225 * Real.sqrt 2 * Real.log (30 * u / a)) * u ^ 2 := by ring
      rw [h1, h2]
      apply mul_le_mul_of_nonneg_right _ hu2.le
      nlinarith
    linarith

/-- Iwaniec 1974 page 101, proof of Lemma 8: at `l = exp 100 / 2`, where `Y ≤ Z`, the first
claimed inequality `η < ε_{600 z₁}` holds but the second, `3 l γ_{200 z₁} Y^(η - ε_{600 z₁}) < 1`,
fails. So the gap is not confined to the first inequality. -/
theorem iwaniec_easy_computation_second_false1129 :
    ∃ l : ℝ, (∃ q : ℕ, 3 ≤ q ∧ ∃ t : ℝ, l = Real.log ((q : ℝ) * (|t| + 3))) ∧
      Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) ≤ Real.exp (2 * l) ∧
      (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ <
            ((3 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2)⁻¹ *
              (Real.log (6 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))))⁻¹ ∧
      ¬ (3 * l * Real.exp ((200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) *
              Real.log (6 * (200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2) *
            Real.exp (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) ^
              ((Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ -
                ((3 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2)⁻¹ *
                  (Real.log (6 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))))⁻¹)
            < 1) := by
  set u : ℝ := Real.exp 25 with hu_def
  have hu0 : 0 < u := Real.exp_pos 25
  have hlogu : Real.log u = 25 := by rw [hu_def, Real.log_exp]
  have hu1000 : 1000000 ≤ u := by
    have h1 : Real.exp 25 = Real.exp 1 ^ 25 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ 25 ≤ Real.exp 1 ^ 25 := pow_le_pow_left₀ (by norm_num) h2 25
    have h4 : (1000000 : ℝ) ≤ 2.7 ^ 25 := by norm_num
    rw [hu_def, h1]; linarith
  set l : ℝ := u ^ 4 / 2 with hl_def
  have hl0 : 0 < l := by positivity
  have h2l : 2 * l = u ^ 4 := by rw [hl_def]; ring
  have hlog2l : Real.log (2 * l) = 100 := by
    rw [h2l, Real.log_pow, hlogu]; norm_num
  set c : ℝ := (50 : ℝ) ^ (3 / 4 : ℝ) with hc_def
  set d : ℝ := (100 : ℝ) ^ (3 / 4 : ℝ) with hd_def
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hd0 : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
  have hc4 : c ^ 4 = 125000 := by
    rw [hc_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hd4 : d ^ 4 = 1000000 := by
    rw [hd_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc_lo : 18.7 ≤ c := by
    by_contra h; rw [not_le] at h
    have : c ^ 4 < (18.7 : ℝ) ^ 4 := pow_lt_pow_left₀ h hc0.le (by norm_num)
    rw [hc4] at this; norm_num at this
  have hc_hi : c ≤ 18.9 := by
    by_contra h; rw [not_le] at h
    have : (18.9 : ℝ) ^ 4 < c ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hc4] at this; norm_num at this
  have hd_lo : 31.6 ≤ d := by
    by_contra h; rw [not_le] at h
    have : d ^ 4 < (31.6 : ℝ) ^ 4 := pow_lt_pow_left₀ h hd0.le (by norm_num)
    rw [hd4] at this; norm_num at this
  have hd_hi : d ≤ 31.7 := by
    by_contra h; rw [not_le] at h
    have : (31.7 : ℝ) ^ 4 < d ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hd4] at this; norm_num at this
  have hP : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) = c * u ^ 3 := by
    have e1 : l * Real.log (2 * l) = 50 * u ^ 4 := by rw [hlog2l, hl_def]; ring
    rw [e1, Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu0.le]
    norm_num
  have hsq : Real.sqrt l = u ^ 2 / Real.sqrt 2 := by
    rw [hl_def, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hz : l / (60 * (c * u ^ 3)) = u / (120 * c) := by
    rw [hl_def]; field_simp; ring
  have hs2lo : (1.414 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2hi : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 < Real.sqrt 2 := by positivity
  have hk3 : 3 * (600 * (u / (120 * c))) = 15 * u / c := by field_simp; ring
  have hk6 : 6 * (600 * (u / (120 * c))) = 30 * u / c := by field_simp; ring
  have hk2 : 6 * (200 * (u / (120 * c))) = 10 * u / c := by field_simp; ring
  -- logarithm bounds
  have hL30lo : 25 ≤ Real.log (30 * u / c) := by
    have h1 : u ≤ 30 * u / c := by rw [le_div_iff₀ hc0]; nlinarith
    have := Real.log_le_log hu0 h1; linarith
  have hL30hi : Real.log (30 * u / c) ≤ 25.7 := by
    have h1 : 30 * u / c ≤ 2 * u := by rw [div_le_iff₀ hc0]; nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hu0.ne', hlogu] at h2
    have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hL10lo : 24.3 ≤ Real.log (10 * u / c) := by
    have h1 : u / 2 ≤ 10 * u / c := by
      rw [div_le_div_iff₀ (by norm_num) hc0]; nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div hu0.ne' (by norm_num), hlogu] at h2
    have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hL30pos : 0 < Real.log (30 * u / c) := by linarith
  have hY : 60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) = 60 * c * u ^ 3 := by rw [hP]; ring
  have heta : (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ = Real.sqrt 2 / (u ^ 2 * d) := by
    rw [hsq, hlog2l, ← hd_def]; field_simp
  have heps : ((3 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2)⁻¹ *
      (Real.log (6 * (600 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))))⁻¹ =
      c ^ 2 / (225 * u ^ 2 * Real.log (30 * u / c)) := by
    rw [hP, hz, hk3, hk6]; field_simp; ring
  have hgam : (200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) *
      Real.log (6 * (200 * (l / (60 * (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))) ^ 2 =
      5 * u / (3 * c) * Real.log (10 * u / c) ^ 2 := by
    rw [hP, hz, hk2]; field_simp; ring
  clear_value u l c d
  refine ⟨l, ⟨3, le_refl 3, Real.exp l / 3 - 3, ?_⟩, ?_, ?_, ?_⟩
  · have hl8 : 8 ≤ l := by
      rw [hl_def]
      have h1 : (1 : ℝ) ≤ u := by linarith
      have h2 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ h1
      have h3 : u ≤ u ^ 4 := by
        calc u = u * 1 := by ring
          _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hu0.le
          _ = u ^ 4 := by ring
      linarith
    have hexp : 9 ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    have habs : |Real.exp l / 3 - 3| = Real.exp l / 3 - 3 := abs_of_nonneg (by linarith)
    rw [habs]
    push_cast
    rw [show (3 : ℝ) * (Real.exp l / 3 - 3 + 3) = Real.exp l by ring, Real.log_exp]
  · rw [hY, h2l]
    apply Real.exp_le_exp.mpr
    have : 60 * c ≤ u := by linarith
    have hu3 : 0 ≤ u ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hu3]
  · rw [heta, heps, div_lt_div_iff₀ (by positivity) (by positivity)]
    -- √2 * (225 u² L) < c² * (u² d)
    have hc2 : 349 ≤ c ^ 2 := by
      have h := mul_le_mul hc_lo hc_lo (by norm_num) hc0.le
      have e : c ^ 2 = c * c := by ring
      rw [e]; linarith
    have hu2 : 0 < u ^ 2 := by positivity
    have h1 : Real.sqrt 2 * (225 * u ^ 2 * Real.log (30 * u / c)) =
        (225 * Real.sqrt 2 * Real.log (30 * u / c)) * u ^ 2 := by ring
    have h2 : c ^ 2 * (u ^ 2 * d) = (c ^ 2 * d) * u ^ 2 := by ring
    rw [h1, h2]
    apply mul_lt_mul_of_pos_right _ hu2
    have hA := mul_le_mul hs2hi hL30hi hL30pos.le (by norm_num)
    have : (349 : ℝ) * 31.6 ≤ c ^ 2 * d := mul_le_mul hc2 hd_lo (by norm_num) (by positivity)
    have e : 225 * Real.sqrt 2 * Real.log (30 * u / c) = 225 * (Real.sqrt 2 * Real.log (30 * u / c)) := by ring
    rw [e]; linarith
  · intro hlt
    rw [heps, hgam, hY, heta] at hlt
    set G : ℝ := 5 * u / (3 * c) * Real.log (10 * u / c) ^ 2 with hG
    set A : ℝ := 60 * c * u ^ 3 with hA
    set e : ℝ := Real.sqrt 2 / (u ^ 2 * d) - c ^ 2 / (225 * u ^ 2 * Real.log (30 * u / c)) with he
    have hexpo : 0 ≤ G + A * e := by
      have eq : G + A * e =
          u * (5 / (3 * c) * Real.log (10 * u / c) ^ 2 + 60 * Real.sqrt 2 * c / d -
            60 * c ^ 3 / (225 * Real.log (30 * u / c))) := by
        rw [hG, hA, he]; field_simp; ring
      rw [eq]
      apply mul_nonneg hu0.le
      have t1 : 52 ≤ 5 / (3 * c) * Real.log (10 * u / c) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (24.3 : ℝ) ^ 2 ≤ Real.log (10 * u / c) ^ 2 := pow_le_pow_left₀ (by norm_num) hL10lo 2
        linarith
      have t2 : 50 ≤ 60 * Real.sqrt 2 * c / d := by
        rw [le_div_iff₀ hd0]
        have := mul_le_mul hs2lo hc_lo (by norm_num) hs20.le
        have e2 : 60 * Real.sqrt 2 * c = 60 * (Real.sqrt 2 * c) := by ring
        rw [e2]; linarith
      have t3 : 60 * c ^ 3 / (225 * Real.log (30 * u / c)) ≤ 73 := by
        rw [div_le_iff₀ (by positivity)]
        have hc3 : c ^ 3 ≤ 18.9 ^ 3 := pow_le_pow_left₀ hc0.le hc_hi 3
        linarith
      linarith
    have h3l : 1 ≤ 3 * l := by
      have h1 : (1 : ℝ) ≤ u := by linarith
      have h2 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ h1
      rw [hl_def]; linarith
    have hE : Real.exp G * Real.exp A ^ e = Real.exp (G + A * e) := by
      rw [← Real.exp_mul, ← Real.exp_add]
    have h1 : 1 ≤ Real.exp (G + A * e) := Real.one_le_exp hexpo
    have h2 : 3 * l * Real.exp G * Real.exp A ^ e = 3 * l * (Real.exp G * Real.exp A ^ e) := by ring
    rw [h2, hE] at hlt
    have h3 := mul_le_mul h3l h1 (by norm_num) (by linarith)
    rw [one_mul] at h3
    exact (not_lt.mpr h3) hlt

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_easy_computation_false1129
#print axioms LeanLab.LPZ2007.iwaniec_easy_computation_second_false1129

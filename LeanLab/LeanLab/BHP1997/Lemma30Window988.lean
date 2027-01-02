/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30Height988
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.CriticalLine605
import LeanLab.BHP1997.Lemma30Smoothing988

namespace LeanLab.BHP1997.Lemma30

open Filter MeasureTheory Set Decomp513a Gallagher605 Complex LeanLab.Linnik.U1394Fejer

/-- The fixed-modulus hybrid mean square, integrated against the
attachment kernel in display 5.1 on page 43. The diagonal term keeps the
index of each coefficient. -/
theorem hybrid_mean_square_window (q N : ℕ) [NeZero q] (c : ℕ → ℂ)
    {T U : ℝ} (hT : 0 ≤ T) (hU : 1 ≤ U) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T, ‖characterPolynomial χ c N t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      (8 * Real.pi ^ 3) / U ^ 2 * ∑ n ∈ Finset.Icc 1 N, ((q : ℝ) * U + n) * ‖c n‖ ^ 2 := by
  classical
  let G (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖characterPolynomial χ c N t‖ ^ 2
  let f (t : ℝ) := ∑ χ : DirichletCharacter ℂ q, G χ t
  let E := ∑ n ∈ Finset.Icc 1 N, ((q : ℝ) * U + n) * ‖c n‖ ^ 2
  let H := 2 * Real.pi ^ 3 / U * E
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hE : 0 ≤ E := Finset.sum_nonneg fun n _ =>
    mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg q) hU0.le) (Nat.cast_nonneg n)) (sq_nonneg _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG (χ : DirichletCharacter ℂ q) : Continuous (G χ) := by
    unfold G characterPolynomial
    apply Continuous.pow (Continuous.norm ?_)
    exact continuous_finsetSum _ fun n _ => by fun_prop
  have hf : Continuous f := continuous_finsetSum _ fun χ _ => hG χ
  have hf0 (t : ℝ) : 0 ≤ f t := Finset.sum_nonneg fun χ _ => sq_nonneg _
  have hlinear (R : ℝ) (hR : U ≤ R) (_ : R ≤ T + U) :
      (∫ t in (-R)..R, f t) ≤ H * R := by
    have hR1 := hU.trans hR
    have hM := fixed_modulus_hybrid_mean_value q N c hR1
    unfold f
    rw [intervalIntegral.integral_finsetSum (fun χ _ => (hG χ).intervalIntegrable _ _)]
    refine hM.trans ?_
    have hS : (∑ n ∈ Finset.Icc 1 N, ((q : ℝ) * R + n) * ‖c n‖ ^ 2) ≤ (R / U) * E := by
      unfold E
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hRdiv : 1 ≤ R / U := (le_div_iff₀ hU0).mpr (by simpa using hR)
      have hn' : (n : ℝ) ≤ R / U * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hRdiv
      have hh : (R / U) * ((q : ℝ) * U) = (q : ℝ) * R := by field_simp
      have hw : (q : ℝ) * R + n ≤ (R / U) * ((q : ℝ) * U + n) := by
        rw [mul_add, hh]
        linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖c n‖)
    calc _ ≤ (2 * Real.pi ^ 3) * ((R / U) * E) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = H * R := by dsimp [H]; ring
  have hmain : (∫ t in (-T)..T, f t / (U ^ 2 + t ^ 2)) ≤ 4 * H / U := by
    simpa only [add_zero] using
      window_integral_shift_le hU0 hT hH (v := 0) (by simpa using hU0.le) hf hf0 hlinear
  have hd : Continuous (fun t : ℝ => U ^ 2 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  calc _ = ∫ t in (-T)..T, f t / (U ^ 2 + t ^ 2) := by
        unfold f
        simp_rw [Finset.sum_div]
        rw [intervalIntegral.integral_finsetSum]
        exact fun χ _ => ((hG χ).div hd (fun t => (add_pos_of_pos_of_nonneg
          (pow_pos hU0 2) (sq_nonneg t)).ne')).intervalIntegrable _ _
    _ ≤ 4 * H / U := hmain
    _ = _ := by dsimp [H, E]; ring

/-- Pages 11 and 45, displays 3.3 and 5.6. A coefficient error is small away
from a set near the interval endpoints. Its contribution to the hybrid
diagonal splits into a harmonic sum and the size of that set. -/
theorem cutoff_error_diagonal_le (N : ℕ) (near : Finset ℕ)
    (hsub : near ⊆ Finset.Icc 1 N) (b : ℕ → ℂ) (e : ℕ → ℝ)
    {Q Y C α : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ Y) (hY : 0 < Y)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ C)
    (hne : ∀ n ∈ near, Y / 2 ≤ (n : ℝ) ∧ |e n| ≤ 1)
    (hfar : ∀ n ∈ Finset.Icc 1 N, n ∉ near → |e n| ≤ α) :
    (∑ n ∈ Finset.Icc 1 N, (Q + n) * (‖b n * (e n : ℂ)‖ ^ 2 / n)) ≤
      C ^ 2 * (3 * near.card + α ^ 2 * (Q * (1 + Real.log N) + N)) := by
  classical
  have hweights :
      (∑ n ∈ Finset.Icc 1 N, (Q + (n : ℝ)) / n) ≤
        Q * (1 + Real.log N) + N := by
    have hhar := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hhar
    push_cast at hhar
    have hid (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        (Q + (n : ℝ)) / n = Q * (n : ℝ)⁻¹ + 1 := by
      have hn0 : (n : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      rw [add_div, div_self hn0, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa using add_le_add_right (mul_le_mul_of_nonneg_left hhar hQ0) (N : ℝ)
  have hsumnear :
      (∑ n ∈ near, (Q + (n : ℝ)) / n) ≤ 3 * near.card := by
    calc
      _ ≤ ∑ n ∈ near, (3 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : 0 < (n : ℝ) := by linarith [(hne n hn).1]
        apply (div_le_iff₀ hn0).mpr
        linarith [(hne n hn).1]
      _ = _ := by simp [mul_comm]
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (Q + n) * (‖b n * (e n : ℂ)‖ ^ 2 / n) ≤
        C ^ 2 * ((if n ∈ near then (Q + (n : ℝ)) / n else 0) +
          α ^ 2 * ((Q + (n : ℝ)) / n)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hC2 := pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2
    have he2 : |e n| ^ 2 ≤ (if n ∈ near then 1 else 0) + α ^ 2 := by
      by_cases h : n ∈ near
      · rw [ite_eq_left h]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hne n h).2 2, sq_nonneg α]
      · simpa [h] using pow_le_pow_left₀ (abs_nonneg _) (hfar n hn h) 2
    have hh := mul_le_mul hC2 he2 (sq_nonneg _) (sq_nonneg C)
    have hW : 0 ≤ (Q + (n : ℝ)) / n := by positivity
    have he (z : ℝ) : (Q + n) * (z / n) = z * ((Q + (n : ℝ)) / n) := by ring
    rw [he]
    refine (mul_le_mul_of_nonneg_right hh hW).trans_eq ?_
    by_cases h : n ∈ near <;> simp [h] <;> ring
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hfilter : (Finset.Icc 1 N).filter (· ∈ near) = near := by
    ext n
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩⟩
  rw [hfilter]
  gcongr

/-- Pages 11 and 45, displays 3.3 and 5.6. At the critical line the weighted
hybrid bound has the square of the original coefficient divided by its
index in the diagonal. -/
theorem critical_line_hybrid_window (q N : ℕ) [NeZero q] (c : ℕ → ℂ)
    {T U : ℝ} (hT : 0 ≤ T) (hU : 1 ≤ U) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 2 /
          (U ^ 2 + t ^ 2)) ≤
      (8 * Real.pi ^ 3) / U ^ 2 * ∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * U + n) * (‖c n‖ ^ 2 / n) := by
  let b (n : ℕ) := c n / (n : ℂ) ^ (1 / 2 : ℂ)
  have hterm (χ : DirichletCharacter ℂ q) (t : ℝ) :
      characterPolynomial χ b N t =
        ∑ n ∈ Finset.Icc 1 N, c n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
    unfold characterPolynomial
    apply Finset.sum_congr rfl
    intro n hn
    exact critical_line_term n (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (c n) (χ n) t
  have h := hybrid_mean_square_window q N b hT hU
  simp_rw [hterm] at h
  refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun n hn => ?_))
  rw [show ‖b n‖ ^ 2 = ‖c n‖ ^ 2 / (n : ℝ) from
    critical_line_coefficient_norm_sq n (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (c n)]

set_option maxHeartbeats 800000 in
/-- Page 45, display 5.6. The Fejér replacement of the sharp product cut
has a hybrid mean-square error controlled by the two boundary strips and
the reciprocal tail bound. -/
theorem fejer_sharp_window_error (q N : ℕ) [NeZero q] (b : ℕ → ℂ)
    {Y K δ T U C : ℝ} (hY : 0 < Y) (hK : 0 < K) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 4)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (hQ : (q : ℝ) * U ≤ Y)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ C) :
    let e (n : ℕ) :=
      (if Real.log Y < Real.log n ∧ Real.log n ≤ Real.log (2 * Y) then (1 : ℝ) else 0) -
        ∫ y in Real.log Y..Real.log (2 * Y), K * fej (K * (Real.log n - y))
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 N, (b n * (e n : ℂ)) * χ (n : ZMod q) /
        (n : ℂ) ^ Thm4.half t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      ((8 * Real.pi ^ 3) / U ^ 2) *
        (C ^ 2 * (36 * Y * δ + 6 +
          (2 / (Real.pi ^ 2 * (K * δ))) ^ 2 * ((q : ℝ) * U * (1 + Real.log N) + N))) := by
  classical
  dsimp only
  let e (n : ℕ) :=
    (if Real.log Y < Real.log n ∧ Real.log n ≤ Real.log (2 * Y) then (1 : ℝ) else 0) -
      ∫ y in Real.log Y..Real.log (2 * Y), K * fej (K * (Real.log n - y))
  let A (y : ℝ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => |Real.log (n : ℝ) - Real.log y| ≤ δ)
  let near := A Y ∪ A (2 * Y)
  have hsub : near ⊆ Finset.Icc 1 N := by
    intro n hn
    rcases Finset.mem_union.mp hn with h | h <;> exact (Finset.mem_filter.mp h).1
  have hlog := Real.log_le_log hY (show Y ≤ 2 * Y by linarith)
  have herr (n : ℕ) := fejer_interval_indicator_error hlog hK hδ (Real.log n)
  have hnear (n : ℕ) (hn : n ∈ near) : Y / 2 ≤ (n : ℝ) ∧ |e n| ≤ 1 := by
    refine ⟨?_, (herr n).1⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp (hsub hn)).1)
    rcases Finset.mem_union.mp hn with h | h
    · have hh := log_strip_linear hn0 hY (by linarith) (Finset.mem_filter.mp h).2
      nlinarith [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left hδ2 hY.le]
    · have hy2 : 0 < 2 * Y := by linarith
      have hh := log_strip_linear hn0 hy2 (by linarith) (Finset.mem_filter.mp h).2
      nlinarith [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left hδ2 hY.le]
  have hfar (n : ℕ) (hn : n ∈ Finset.Icc 1 N) (h : n ∉ near) :
      |e n| ≤ 2 / (Real.pi ^ 2 * (K * δ)) := by
    apply (herr n).2
    · apply le_of_not_ge
      intro hdist
      exact h (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hdist⟩))
    · apply le_of_not_ge
      intro hdist
      exact h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hdist⟩))
  have hcount (y : ℝ) (hy : 0 < y) : ((A y).card : ℝ) ≤ 4 * y * δ + 1 :=
    card_log_strip _ hy hδ.le hδ2 fun n hn =>
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
  have hcards : (near.card : ℝ) ≤ 12 * Y * δ + 2 := by
    have h := Finset.card_union_le (A Y) (A (2 * Y))
    have hh : (near.card : ℝ) ≤ ((A Y).card : ℝ) + ((A (2 * Y)).card : ℝ) := by exact_mod_cast h
    linarith [hcount Y hY, hcount (2 * Y) (by linarith)]
  change (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 N, (b n * (e n : ℂ)) * χ (n : ZMod q) /
        (n : ℂ) ^ Thm4.half t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤ _
  refine (critical_line_hybrid_window q N (fun n => b n * (e n : ℂ)) hT hU).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (cutoff_error_diagonal_le N near hsub b e (by positivity) hQ hY hb hnear hfar).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  linarith

/-- Page 45, display 5.6. A uniform translated mean square for the uncut
product gives a sharp-window bound after adding the Fejér replacement error. -/
theorem sharp_dirichlet_polynomial_window (q N : ℕ) [NeZero q]
    (X : Finset (DirichletCharacter ℂ q)) (b : ℕ → ℂ)
    {Y K δ T U C H : ℝ} (hY : 0 < Y) (hK : 0 < K) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 4)
    (hT : 0 ≤ T) (hU : 1 ≤ U) (hQ : (q : ℝ) * U ≤ Y) (hH : 0 ≤ H)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ C)
    (hmean : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      (∑ χ ∈ X, ∫ t in (-T)..T,
        ‖∑ n ∈ Finset.Icc 1 N, b n * χ (n : ZMod q) /
          (n : ℂ) ^ Thm4.half (t - (2 * Real.pi * K) * v)‖ ^ 2 /
          (U ^ 2 + t ^ 2)) ≤ H) :
    (∑ χ ∈ X, ∫ t in (-T)..T,
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y),
        b n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      2 * ((((2 * max (Real.log (2 * Y) - Real.log Y) 2) / Real.pi *
        Real.log (1 + 2 * Real.pi * K)) ^ 2 * H) +
        ((8 * Real.pi ^ 3) / U ^ 2) * (C ^ 2 * (36 * Y * δ + 6 +
          (2 / (Real.pi ^ 2 * (K * δ))) ^ 2 * ((q : ℝ) * U * (1 + Real.log N) + N)))) := by
  classical
  let S := Finset.Icc 1 N
  let W (n : ℕ) :=
    ∫ y in Real.log Y..Real.log (2 * Y), K * fej (K * (Real.log n - y))
  let e (n : ℕ) :=
    (if Real.log Y < Real.log n ∧ Real.log n ≤ Real.log (2 * Y) then (1 : ℝ) else 0) - W n
  let Ps (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ S, (b n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) * (W n : ℂ)
  let Pe (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ∑ n ∈ S, (b n * (e n : ℂ)) * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  have hU0 : 0 < U := by linarith
  have hylog : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY (by linarith)
  have hcont (c : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
      Continuous (fun t => ∑ n ∈ S, c n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) := by
    apply continuous_finsetSum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have he : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    refine continuous_const.div (he.const_cpow (Or.inl hn0)) (fun v => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have hconts (χ : DirichletCharacter ℂ q) : Continuous (Ps χ) := by
    convert hcont (fun n => b n * (W n : ℂ)) χ using 1
    ext t
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hconte (χ : DirichletCharacter ℂ q) : Continuous (Pe χ) :=
    hcont (fun n => b n * (e n : ℂ)) χ
  have hcut (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ n ∈ S.filter (fun n : ℕ => Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y),
      b n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) = Ps χ t + Pe χ t := by
    rw [Finset.sum_filter]
    unfold Ps Pe
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp hn).1)
    have hh :
        (Real.log Y < Real.log n ∧ Real.log n ≤ Real.log (2 * Y)) ↔
          (Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) := by
      rw [Real.log_lt_log_iff hY hn0, Real.log_le_log_iff hn0 (by positivity)]
    by_cases hp : Y < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y
    · simp [e, hh, hp]
      ring
    · simp [e, hh, hp]
      ring
  have hE : (∑ χ ∈ X, ∫ t in (-T)..T, ‖Pe χ t‖ ^ 2 / (U ^ 2 + t ^ 2)) ≤
      (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖Pe χ t‖ ^ 2 / (U ^ 2 + t ^ 2)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
    intro χ _ _
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity)
  have hs := smoothed_dirichlet_polynomial_window X S
    (fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    (fun χ n => b n * χ (n : ZMod q)) hylog hK hT hU0 hH hmean
  have he := fejer_sharp_window_error q N b hY hK hδ hδ2 hT hU hQ hb
  calc
    _ = ∑ χ ∈ X, ∫ t in (-T)..T, ‖Ps χ t + Pe χ t‖ ^ 2 / (U ^ 2 + t ^ 2) := by
      apply Finset.sum_congr rfl
      intro χ _
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2 / (U ^ 2 + t ^ 2)) (hcut χ t)
    _ ≤ 2 * ((∑ χ ∈ X, ∫ t in (-T)..T, ‖Ps χ t‖ ^ 2 / (U ^ 2 + t ^ 2)) +
        ∑ χ ∈ X, ∫ t in (-T)..T, ‖Pe χ t‖ ^ 2 / (U ^ 2 + t ^ 2)) :=
      window_sum_union_bound X hT hU0 Ps Pe hconts hconte
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hs (hE.trans he)) (by norm_num)

end LeanLab.BHP1997.Lemma30

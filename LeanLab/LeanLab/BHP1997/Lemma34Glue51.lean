/-
P0069 pages 43, 49 and 50. Buchstab and mean square lemmas for the display 5.1 reductions.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Thm4Statement

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 49, Buchstab's identity behind f_m - g_m, with the p1 range of g_m split at z,
here z = Y^eps as on page 50. PROVED from `upper_rough_buchstab_step`. -/
theorem l34s_buchstab (l : ℕ) {w z y : ℝ} (hwz : w ≤ z) (hzy : z ≤ y) :
    upperRough l y = upperRough l w -
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        upperRough (l / p : ℕ) (p : ℝ)) -
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y),
        upperRough (l / p : ℕ) (p : ℝ)) := by
  rw [upper_rough_buchstab_step l (z1 := w) (z2 := y) (hwz.trans hzy)]
  have hs : (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
        upperRough (l / p : ℕ) (p : ℝ)) =
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        upperRough (l / p : ℕ) (p : ℝ)) +
      (∑ p ∈ l.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y),
        upperRough (l / p : ℕ) (p : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rcases lt_or_ge (p : ℝ) z with h2 | h2
    · have h3 : (p : ℝ) < y := h2.trans_le hzy
      by_cases h1 : w ≤ (p : ℝ) <;> simp [h1, h2, h3, not_le.mpr h2]
    · have h1 : w ≤ (p : ℝ) := hwz.trans h2
      by_cases h3 : (p : ℝ) < y <;> simp [h1, h2, h3, not_lt.mpr h2]
  rw [hs]; ring

/-- P0069 page 25 and page 50: `w = exp(log^(9/10) x)` is eventually at most `x^c` for every
`c > 0`, so `w <= Y^eps` for large x. PROVED. -/
theorem l34s_w_le {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
    Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ x ^ c := by
  refine ⟨Real.exp (max 1 ((1 / c) ^ (10 : ℕ))), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : max 1 ((1 / c) ^ (10 : ℕ)) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hL0 : 0 < Real.log x := by linarith
  have h10 : 1 / c ≤ Real.log x ^ (1 / 10 : ℝ) := by
    have h1 : ((1 / c) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 1 / c := by
      rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL) (by norm_num)
  have hsplit : Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL0]; norm_num
  have key : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log x * c := by
    have h1 : Real.log x ^ (9 / 10 : ℝ) * (1 / c) ≤
        Real.log x ^ (9 / 10 : ℝ) * Real.log x ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hL0.le _)
    rw [hsplit] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (Real.log x ^ (9 / 10 : ℝ) * (1 / c)) = Real.log x ^ (9 / 10 : ℝ) := by
      field_simp
    rw [h3] at h2
    linarith
  rw [Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr key

/-- `Y = x^(11/20 + eps)` is at least 2 once `x >= 4`. PROVED. -/
theorem l34s_two_le {ε x : ℝ} (hε : 0 < ε) (hx : 4 ≤ x) : 2 ≤ x ^ (11 / 20 + ε) := by
  have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : 2 ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [← h4]; exact Real.sqrt_le_sqrt hx
  linarith

/-- The integrand of 5.1 is continuous in t, for any real coefficients on J and `k > 0`. PROVED. -/
theorem l34s_cont (ε x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {k : ℝ}
    (hk : 0 < k) :
    Continuous (fun t : ℝ => ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  refine Continuous.div ?_ ((continuous_const.pow 2).add (continuous_id.pow 2))
    (fun t => (add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)).ne')
  refine (Continuous.norm ?_).pow 2
  refine continuous_finsetSum _ (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by
    have h := (Finset.mem_Ioc.mp hm).1
    have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast this.ne'
  refine continuous_const.div ?_ (fun t h => hm0 ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  exact Continuous.const_cpow
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hm0)

/-- An interval integral inequality for continuous integrands. PROVED. -/
theorem l34s_int_le {Y : ℝ} (hY : 0 ≤ Y) (Fw Fu Fv : ℝ → ℝ) (hwc : Continuous Fw)
    (huc : Continuous Fu) (hvc : Continuous Fv) (h : ∀ t, Fw t ≤ 2 * Fu t + 2 * Fv t) :
    (∫ t in (-Y)..Y, Fw t) ≤ 2 * (∫ t in (-Y)..Y, Fu t) + 2 * (∫ t in (-Y)..Y, Fv t) := by
  have e1 : (∫ t in (-Y)..Y, (2 * Fu t + 2 * Fv t)) =
      2 * (∫ t in (-Y)..Y, Fu t) + 2 * (∫ t in (-Y)..Y, Fv t) := by
    rw [intervalIntegral.integral_add ((huc.const_mul 2).intervalIntegrable _ _)
      ((hvc.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [← e1]
  exact intervalIntegral.integral_mono_on (by linarith) (hwc.intervalIntegrable _ _)
    (((huc.const_mul 2).add (hvc.const_mul 2)).intervalIntegrable _ _) (fun t _ => h t)

/-- P0069 page 43: if 5.1 with E and its size holds for u and for v, and `w = u + v` on J for
large x, then it holds for w, with E the union. Used for f_m - g_m on page 49. PROVED. -/
theorem l34s_add {ε : ℝ} (u v w : ℝ → ℕ → ℝ)
    (hw : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x → ∀ m ∈ rightInterval ε x, w x m = u x m + v x m)
    (hu : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A'))
    (hv : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (v x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨C0, hw⟩ := hw
  obtain ⟨Eu, hu⟩ := hu
  obtain ⟨Ev, hv⟩ := hv
  refine ⟨fun A x q => Eu A x q ∪ Ev A x q, fun A hA A' hA' => ?_⟩
  obtain ⟨Cu, hCu⟩ := hu A hA A' hA'
  obtain ⟨Cv, hCv⟩ := hv A hA A' hA'
  refine ⟨max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))), fun x hx q hq1 hq2 => ?_⟩
  have hxu : Cu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxv : Cv ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx0 : C0 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hCC : 2 * (|Cu| + |Cv|) ≤ max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hEu, hIu⟩ := hCu x hxu q hq1 hq2
  obtain ⟨hEv, hIv⟩ := hCv x hxv q hq1 hq2
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have habs : Cu + Cv ≤ |Cu| + |Cv| := add_le_add (le_abs_self _) (le_abs_self _)
  have habs0 : 0 ≤ |Cu| + |Cv| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · calc ((Eu A x q ∪ Ev A x q).card : ℝ) ≤ (Eu A x q).card + (Ev A x q).card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ Cu * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) +
          Cv * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := add_le_add hEu hEv
      _ = (Cu + Cv) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))) *
          ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
      _ = _ := by ring
  · have hnn : ∀ (c : ℕ → ℝ) (χ : DirichletCharacter ℂ q),
        0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro c χ
      exact intervalIntegral.integral_nonneg (by linarith)
        (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hpt : ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        2 * (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (u x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        2 * (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (v x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
      intro χ
      refine l34s_int_le hY.le _ _ _ (l34s_cont ε x q χ (w x) hk) (l34s_cont ε x q χ (u x) hk)
        (l34s_cont ε x q χ (v x) hk) (fun t => ?_)
      have hsum : ∑ m ∈ rightInterval ε x, (w x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
          ∑ m ∈ rightInterval ε x, (u x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) +
          ∑ m ∈ rightInterval ε x, (v x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [hw x hx0 m hm]; push_cast; ring
      have hd : 0 < (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
      rw [hsum, mul_div_assoc', mul_div_assoc', ← add_div]
      refine div_le_div_of_nonneg_right ?_ hd.le
      set a := ∑ m ∈ rightInterval ε x, (u x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      set b := ∑ m ∈ rightInterval ε x, (v x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hsubu : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (Eu A x q ∪ Ev A x q)).filter
        (· ≠ 1) ⊆ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Eu A x q).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
        true_and] at hχ ⊢
      tauto
    have hsubv : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (Eu A x q ∪ Ev A x q)).filter
        (· ≠ 1) ⊆ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Ev A x q).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
        true_and] at hχ ⊢
      tauto
    have hS1 := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
      (Eu A x q ∪ Ev A x q)).filter (· ≠ 1)) => hpt χ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hS1
    have hSu := Finset.sum_le_sum_of_subset_of_nonneg hsubu (fun χ _ _ => hnn (u x) χ)
    have hSv := Finset.sum_le_sum_of_subset_of_nonneg hsubv (fun χ _ _ => hnn (v x) χ)
    refine hS1.trans ?_
    calc _ ≤ 2 * (Cu * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) +
          2 * (Cv * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := by linarith
      _ = (2 * (Cu + Cv)) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := by ring
      _ ≤ max (max Cu Cv) (max (max C0 1) (2 * (|Cu| + |Cv|))) *
          ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring

/-- P0069 page 43: 5.1 with E and its size passes from u to -u, with the same E. PROVED. -/
theorem l34s_neg {ε : ℝ} (u : ℝ → ℕ → ℝ)
    (hu : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (u x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, ((-u x m : ℝ) : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := hu
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  refine ⟨C, fun x hx q hq1 hq2 => ?_⟩
  obtain ⟨h1, h2⟩ := hC x hx q hq1 hq2
  refine ⟨h1, le_of_eq_of_le ?_ h2⟩
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  congr 1
  funext t
  simp only [Complex.ofReal_neg, neg_mul, neg_div, Finset.sum_neg_distrib, norm_neg]

/-- Cauchy's inequality for J complex numbers: |u_1 + ... + u_J|^2 <= J sum |u_j|^2. PROVED. -/
theorem upD52_sq_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖∑ j ∈ s, u j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖u j‖ ^ 2 := by
  calc ‖∑ j ∈ s, u j‖ ^ 2 ≤ (∑ j ∈ s, ‖u j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (s.card : ℝ) * ∑ j ∈ s, ‖u j‖ ^ 2 := sq_sum_le_card_mul_sum_sq

end LeanLab.BHP1997.DecompC165d

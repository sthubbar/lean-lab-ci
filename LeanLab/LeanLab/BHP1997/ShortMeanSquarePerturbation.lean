import LeanLab.BHP1997.ShortConditions308
import LeanLab.BHP1997.WindowIntegrability308
import LeanLab.BHP1997.HybridWindow605

/-!
P0069 page 3 display 1.9. Character orthogonality bounds the cost of replacing
the coefficient by one that differs by every logarithmic power on the window.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Task308

open Complex DecompC165b MeasureTheory

/-- Square mean of a uniformly small perturbation in the windows of display 1.9.
The estimate includes all characters. -/
theorem short_window_perturbation_bound {ε x z R : ℝ} {q : ℕ}
    (hY : 0 < x ^ (11 / 20 + ε)) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hz : 0 ≤ z) (hz' : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε))
    (a : ℕ → ℂ) (ha : ∀ m ∈ rightInterval ε x, ‖a m‖ ≤ R) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          a m * χ (m : ZMod q)‖ ^ 2) ≤
      1000 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * R ^ 2 := by
  classical
  let hq0 : NeZero q := ⟨by omega⟩
  let Y := x ^ (11 / 20 + ε)
  let N := (q : ℝ) * sieveQ ε x
  let f (χ : DirichletCharacter ℂ q) (y : ℝ) : ℝ :=
    ‖∑ m ∈ (rightInterval ε x).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      a m * χ (m : ZMod q)‖ ^ 2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hqN : (q : ℝ) ≤ N := le_mul_of_one_le_right (by positivity) hQ1
  have hN : 1 ≤ N := hq1.trans hqN
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hf (χ : DirichletCharacter ℂ q) : IntervalIntegrable (f χ) volume (Y / 2) (3 * Y) :=
    window_sum_sq_intervalIntegrable _ _ _ _ _
  have hpoint (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
      ∑ χ : DirichletCharacter ℂ q, f χ y ≤ 400 * N ^ 2 * R ^ 2 := by
    let S := (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
    have hy0 : 0 ≤ y := (div_nonneg hY.le (by norm_num)).trans hy.1
    have hw0 : 0 ≤ y * z + 1 := by positivity
    have hw (m : ℕ) (hm : m ∈ S) : y - 1 < (m : ℝ) ∧ (m : ℝ) ≤ y - 1 + (y * z + 1) := by
      obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hm
      constructor <;> linarith
    have hchar := Decomp513a.character_square_sum_interval (q := q) S a (y - 1) (y * z + 1) hw0 hw
    have hc := LeanLab.RieselVaughan1983.L11.card_class_le_real (d := 1) S
      (y - 1) (y * z + 1) hw0 hw 0
    have hc' : (S.card : ℝ) ≤ y * z + 2 := by
      have hfilter : S.filter (fun m : ℕ => (m : ZMod 1) = 0) = S :=
        Finset.filter_true_of_mem (fun m _ => Subsingleton.elim (m : ZMod 1) 0)
      rw [hfilter] at hc
      norm_num at hc
      linarith only [hc]
    have hzY : z * Y ≤ 6 * N := (le_div_iff₀ hY).mp (by simpa [N, Y, mul_assoc] using hz')
    have hwidth : y * z ≤ 18 * N := by
      calc
        _ ≤ (3 * Y) * z := mul_le_mul_of_nonneg_right hy.2 hz
        _ = 3 * (z * Y) := by ring
        _ ≤ _ := by linarith only [hzY]
    have hsize : (S.card : ℝ) ≤ 20 * N := by linarith only [hc', hwidth, hN]
    have hmult : (q : ℝ) + (y * z + 1) ≤ 20 * N := by
      linarith only [hqN, hwidth, hN]
    have henergy : (∑ m ∈ S, ‖a m‖ ^ 2) ≤ 20 * N * R ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ S, R ^ 2 :=
          Finset.sum_le_sum fun m hm =>
            pow_le_pow_left₀ (norm_nonneg _) (ha m (Finset.mem_filter.mp hm).1) 2
        _ = (S.card : ℝ) * R ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    calc
      _ ≤ ((q : ℝ) + (y * z + 1)) * ∑ m ∈ S, ‖a m‖ ^ 2 := hchar
      _ ≤ (20 * N) * (20 * N * R ^ 2) :=
        mul_le_mul hmult henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
      _ = _ := by ring
  change (∑ χ : DirichletCharacter ℂ q, ∫ y in (Y / 2)..(3 * Y), f χ y) ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun χ _ => hf χ)]
  have heq : (fun y => ∑ χ : DirichletCharacter ℂ q, f χ y) =
      ∑ χ : DirichletCharacter ℂ q, f χ := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [heq]
  have hi := IntervalIntegrable.sum Finset.univ (fun χ _ => hf χ)
  refine (intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
    (fun y hy => by simpa only [Finset.sum_apply] using hpoint y hy)).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  change (3 * Y - Y / 2) * (400 * N ^ 2 * R ^ 2) = 1000 * N ^ 2 * Y * R ^ 2
  ring

/-- Pointwise error on J with every logarithmic saving satisfies the zero-density
case of display 1.9 with empty exceptional sets. -/
theorem short_mean_square_zero_of_pointwise {ε : ℝ} {b : ℝ → ℕ → ℝ}
    (h : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x, |b x m| ≤ C * Real.log x ^ (-A)) :
    ShortMeanSquare ε 0 b := by
  classical
  refine ⟨fun _ _ _ => ∅, fun A hA => ?_⟩
  obtain ⟨C, -, hb⟩ := h (A / 2) (by linarith)
  let D := max (max C 1) (1000 * C ^ 2)
  refine ⟨D, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := ((le_max_right C 1).trans (le_max_left _ _)).trans hx
  have hxC : C ≤ x := ((le_max_left C 1).trans (le_max_left _ _)).trans hx
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hlog := Real.log_nonneg hx1
  have hD0 : 0 ≤ D := zero_le_one.trans ((le_max_right C 1).trans (le_max_left _ _))
  constructor
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hD0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hlog _)
  · intro z hz1 hz2
    have hz : 0 ≤ z := (by positivity : 0 ≤ (q * sieveQ ε x : ℝ) /
      (6 * x ^ (11 / 20 + ε))).trans hz1
    have he := short_window_perturbation_bound hY hq hqQ hz hz2
      (fun m => (b x m : ℂ)) (fun m hm => by simpa [Complex.norm_real, Real.norm_eq_abs] using hb x hxC m hm)
    simp only [Finset.sdiff_empty, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
    refine he.trans ?_
    have hpow : (Real.log x ^ (-(A / 2))) ^ (2 : ℕ) = Real.log x ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]
      norm_num
    rw [show (C * Real.log x ^ (-(A / 2))) ^ 2 = C ^ 2 * Real.log x ^ (-A) by
      rw [mul_pow, hpow]]
    calc
      _ = (1000 * C ^ 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hY.le)
        (Real.rpow_nonneg hlog _)

/-- Display 1.9 is closed under adding a term of zero density. -/
theorem short_mean_square_add_zero_density {ε v : ℝ} {b e : ℝ → ℕ → ℝ}
    (hb : ShortMeanSquare ε v b) (he : ShortMeanSquare ε 0 e) :
    ShortMeanSquare ε v (fun x m => b x m + e x m) := by
  classical
  obtain ⟨E, hE⟩ := hb
  obtain ⟨F, hF⟩ := he
  refine ⟨fun A x q => E A x q ∪ F A x q, fun A hA => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hE A hA
  obtain ⟨C₂, hC₂⟩ := hF A hA
  let M := max (max C₁ C₂) 1
  have h₁M : C₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂M : C₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨4 * M, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans (by linarith)
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨hcard₁, hm₁⟩ := hC₁ x (h₁M.trans (by linarith)) q hq hqQ
  obtain ⟨hcard₂, hm₂⟩ := hC₂ x (h₂M.trans (by linarith)) q hq hqQ
  constructor
  · have hcard : (((E A x q ∪ F A x q).card : ℕ) : ℝ) ≤
        ((E A x q).card : ℝ) + (F A x q).card := by
      exact_mod_cast Finset.card_union_le (E A x q) (F A x q)
    let P := (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
    have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg hL _)
    calc
      _ ≤ _ := hcard
      _ ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) +
          C₂ * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := add_le_add hcard₁ hcard₂
      _ = (C₁ + C₂) * P := by dsimp [P]; ring
      _ ≤ (4 * M) * P := mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by dsimp [P]; ring
  · intro z hz1 hz2
    let Y := x ^ (11 / 20 + ε)
    let J := rightInterval ε x
    let G := (Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E A x q ∪ F A x q)
    let c (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
      (b x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * (v : ℂ) / Real.log Y
    let d (χ : DirichletCharacter ℂ q) (m : ℕ) : ℂ :=
      (e x m : ℂ) * χ (m : ZMod q)
    let W (f : ℕ → ℂ) (y : ℝ) : ℂ :=
      ∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), f m
    let I (f : ℕ → ℂ) : ℝ := ∫ y in (Y / 2)..(3 * Y), ‖W f y‖ ^ 2
    have hJadd (χ : DirichletCharacter ℂ q) (y : ℝ) :
        W (fun m => (((b x m + e x m : ℝ) : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * (v : ℂ) / Real.log Y)) y = W (c χ) y + W (d χ) y := by
      dsimp [W]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      simp only [c, d, Complex.ofReal_add]
      ring
    have hint (f : ℕ → ℂ) : IntervalIntegrable (fun y => ‖W f y‖ ^ 2) volume (Y / 2) (3 * Y) :=
      window_sum_sq_intervalIntegrable J f z _ _
    have hI0 (f : ℕ → ℂ) : 0 ≤ I f :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hG₁ : G ⊆ Finset.univ \ E A x q := by
      intro χ hχ
      simp only [G, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hχ ⊢
      exact fun hbad => hχ (Or.inl hbad)
    have hG₂ : G ⊆ Finset.univ \ F A x q := by
      intro χ hχ
      simp only [G, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hχ ⊢
      exact fun hbad => hχ (Or.inr hbad)
    have hbound (χ : DirichletCharacter ℂ q) :
        (∫ y in (Y / 2)..(3 * Y), ‖W (c χ) y + W (d χ) y‖ ^ 2) ≤
          2 * I (c χ) + 2 * I (d χ) := by
      have hp (y : ℝ) (hy : y ∈ Set.Icc (Y / 2) (3 * Y)) :
          ‖W (c χ) y + W (d χ) y‖ ^ 2 ≤ 2 * ‖W (c χ) y‖ ^ 2 + 2 * ‖W (d χ) y‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
        nlinarith only [sq_nonneg (‖W (c χ) y‖ - ‖W (d χ) y‖)]
      have hi : IntervalIntegrable (fun y => ‖W (c χ) y + W (d χ) y‖ ^ 2)
          volume (Y / 2) (3 * Y) := by
        convert hint (fun m => c χ m + d χ m) using 1
        ext y
        simp [W, Finset.sum_add_distrib]
      have hmono := intervalIntegral.integral_mono_on (by linarith)
        hi (((hint (c χ)).const_mul 2).add ((hint (d χ)).const_mul 2)) hp
      rw [intervalIntegral.integral_add ((hint (c χ)).const_mul 2) ((hint (d χ)).const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hmoment₁ : ∑ χ ∈ G, I (c χ) ≤
        C₁ * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hG₁ (fun χ _ _ => hI0 (c χ))).trans
        (hm₁ z hz1 hz2)
    have hmoment₂ : ∑ χ ∈ G, I (d χ) ≤
        C₂ * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hG₂ (fun χ _ _ => hI0 (d χ))).trans ?_
      simpa only [I, W, d, Complex.ofReal_zero, mul_zero, zero_div, sub_zero] using hm₂ z hz1 hz2
    change (∑ χ ∈ G, ∫ y in (Y / 2)..(3 * Y),
      ‖W (fun m => (((b x m + e x m : ℝ) : ℂ) * χ (m : ZMod q) -
        Thm2.delta χ * (v : ℂ) / Real.log Y)) y‖ ^ 2) ≤ _
    simp_rw [hJadd]
    refine (Finset.sum_le_sum fun χ _ => hbound χ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    let P := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg (sq_nonneg _) hY)
      (Real.rpow_nonneg hL _)
    calc
      _ ≤ 2 * (C₁ * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) +
          2 * (C₂ * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmoment₁ (by norm_num))
          (mul_le_mul_of_nonneg_left hmoment₂ (by norm_num))
      _ = (2 * C₁ + 2 * C₂) * P := by dsimp [P]; ring
      _ ≤ (4 * M) * P := mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by dsimp [P]; ring

/-- Replacing the coefficient by a pointwise logarithmically small perturbation
preserves display 1.9 at the same density. -/
theorem short_mean_square_of_pointwise_perturbation {ε v : ℝ} {b b' : ℝ → ℕ → ℝ}
    (hb : ShortMeanSquare ε v b)
    (h : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x →
      ∀ m ∈ rightInterval ε x, |b' x m - b x m| ≤ C * Real.log x ^ (-A)) :
    ShortMeanSquare ε v b' := by
  have he := short_mean_square_zero_of_pointwise
    (b := fun x m => b' x m - b x m) h
  have hsum := short_mean_square_add_zero_density hb he
  simpa only [add_sub_cancel] using hsum

end LeanLab.BHP1997.Task308

/-
Baker, Harman and Pintz 1997, pages 3, 43 to 44 and 49 to 53.
Separate the central height range from the outer range in display 5.1.
The outer range uses a fixed-modulus mean value over all characters.
The central range alone needs an exceptional set.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_p04_piece_h_mean_square
import LeanLab.BHP1997.Prep1122Lemma34Split51
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.CriticalLine605

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex DecompC165b MeasureTheory
open scoped BigOperators

/-- LEAF: EASY. P0069 page 3, the definition of Q. The floor in Q preserves growth
beyond every fixed positive power of log x. -/
theorem recut955_log_le_sieveQ {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ^ A ≤ (sieveQ ε x : ℝ) := by
  let θ : ℝ := 11 / 20 + ε
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hγ : 0 < γ := by norm_num [γ]
  have hθγ := mul_pos hθ hγ
  have hlog := (isLittleO_log_rpow_rpow_atTop A hθγ).def
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hpow := (tendsto_rpow_atTop hθγ).eventually (Filter.eventually_ge_atTop (8 : ℝ))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (hlog.and (hpow.and (Filter.eventually_ge_atTop (2 : ℝ))))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hl, hp, hx2⟩ := hX x hx
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) A),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hl
  have hQ : (sieveQ ε x : ℝ) = (⌊x ^ (θ * γ) / 2⌋₊ : ℝ) := by
    unfold sieveQ
    change (⌊((x ^ θ) ^ (2 * γ)) ^ (1 / 2 : ℝ) / 2⌋₊ : ℝ) = _
    rw [← Real.rpow_mul (Real.rpow_nonneg hx0 θ), ← Real.rpow_mul hx0]
    rw [show θ * (2 * γ * (1 / 2 : ℝ)) = θ * γ by ring]
  rw [hQ]
  set V : ℝ := x ^ (θ * γ)
  clear_value V
  calc
    _ ≤ V / 4 := by linarith only [hl]
    _ ≤ V / 2 - 1 := by linarith only [hp]
    _ ≤ _ := (Nat.sub_one_lt_floor (V / 2)).le

/-- P0069 page 11 display 3.3, in its continuous fixed-modulus form.
A bounded coefficient on the right interval has an unweighted height
moment at most a constant times the square of its bound times qY.
Use Gallagher 1970 page 331 display 13. -/
theorem p04_bounded_unweighted_mass {ε x B : ℝ} (hY : 2 ≤ x ^ (11 / 20 + ε))
    (q : ℕ) (hq : 1 ≤ q) (b : ℕ → ℝ)
    (hb : ∀ m ∈ rightInterval ε x, |b m| ≤ B) :
    let Y := x ^ (11 / 20 + ε)
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y,
      ‖∑ m ∈ rightInterval ε x, (b m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (6 * B ^ 2 * (2 * Real.pi ^ 3)) * ((q : ℝ) * Y) := by
  let Y : ℝ := x ^ (11 / 20 + ε)
  let N := ⌊2 * Y⌋₊
  let S := rightInterval ε x
  let a (m : ℕ) : ℂ :=
    if m ∈ S then (b m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) else 0
  have hY0 : 0 < Y := by change 2 ≤ Y at hY; linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have : NeZero q := ⟨by omega⟩
  have hmem (m : ℕ) (hm : m ∈ S) : Y < (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    change m ∈ Finset.Ioc ⌊Y⌋₊ N at hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hY0.le).mp hmlo,
      (Nat.cast_le.mpr hmhi).trans (Nat.floor_le (by positivity))⟩
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro m hm
    change m ∈ Finset.Ioc ⌊Y⌋₊ N at hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, hmhi⟩
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) :
      Gallagher605.characterPolynomial χ a N t =
        ∑ m ∈ S, (b m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    unfold Gallagher605.characterPolynomial
    rw [← Finset.sum_subset hsub (fun m _ hm => by simp [a, hm])]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [a, ite_eq_left hm]
    exact Decomp513a.critical_line_term m (hY0.trans (hmem m hm).1)
      (b m) (χ (m : ZMod q)) t
  have henergy : (∑ m ∈ Finset.Icc 1 N, ((q : ℝ) * Y + m) * ‖a m‖ ^ 2) ≤
      (6 * B ^ 2) * ((q : ℝ) * Y) := by
    rw [← Finset.sum_subset hsub (fun m _ hm => by simp [a, hm])]
    have hn : (S.card : ℝ) ≤ 2 * Y := by
      calc
        (S.card : ℝ) ≤ ((Finset.Icc 1 N).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ = (N : ℝ) := by simp
        _ ≤ 2 * Y := Nat.floor_le (by positivity)
    calc
      _ ≤ ∑ _m ∈ S, ((3 * B ^ 2) * (q : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmlo := (hmem m hm).1
        have hmhi := (hmem m hm).2
        have hm0 : 0 < (m : ℝ) := hY0.trans hmlo
        have hnorm : ‖(b m : ℂ)‖ ≤ B := by
          simpa only [Complex.norm_real, Real.norm_eq_abs] using hb m hm
        have hfirst : (q : ℝ) * Y + m ≤ 3 * ((q : ℝ) * Y) := by
          nlinarith [mul_le_mul_of_nonneg_right hqR hY0.le]
        have hsecond : ‖(b m : ℂ)‖ ^ 2 / (m : ℝ) ≤ B ^ 2 / Y := by
          have hsquare : ‖(b m : ℂ)‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          exact (div_le_div_of_nonneg_right hsquare hm0.le).trans
            (div_le_div_of_nonneg_left (sq_nonneg B) hY0 hmlo.le)
        rw [show a m = (b m : ℂ) / (m : ℂ) ^ (1 / 2 : ℂ) by simp [a, hm],
          Decomp513a.critical_line_coefficient_norm_sq m hm0]
        calc
          _ ≤ (3 * ((q : ℝ) * Y)) * (B ^ 2 / Y) :=
            mul_le_mul hfirst hsecond (by positivity) (by positivity)
          _ = _ := by field_simp
      _ = (S.card : ℝ) * ((3 * B ^ 2) * (q : ℝ)) := by simp
      _ ≤ (6 * B ^ 2) * ((q : ℝ) * Y) := by
        calc
          _ ≤ (2 * Y) * ((3 * B ^ 2) * (q : ℝ)) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = _ := by ring
  have hm := Decomp513a.fixed_modulus_hybrid_mean_value q N a
    (show 1 ≤ Y by linarith [hY])
  simp_rw [hpoly] at hm
  exact hm.trans (by
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 2 * Real.pi ^ 3))

/-- P0069 page 53. The h coefficient has at most eighteen terms on the right interval. -/
theorem p04_h_abs_le {ε x : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    |upperH ε (x ^ (11 / 20 + ε)) m| ≤ 18 := by
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hmhi := (upslack_del_mem_bounds hm).2.1
  have hH : 0 ≤ upperH ε (x ^ (11 / 20 + ε)) m ∧
      upperH ε (x ^ (11 / 20 + ε)) m ≤ (18 : ℕ) * 1 := by
    unfold upperH
    apply p04_sum_bound (by norm_num)
    · apply p04_large_prime_card_le hε8 hY hm0 hmhi
      · exact Finset.filter_subset _ _
      · exact fun p hp => (Finset.mem_filter.mp hp).2.1
    · exact fun p _ => ⟨upperRough_nonneg _ _, p04_rough_le_one _ _⟩
  rw [abs_of_nonneg hH.1]
  simpa using hH.2

/-- LEAF: MEDIUM. P0069 page 53 for the coefficient and page 11 for mean values.
Its unweighted full height moment is bounded by a constant times qY.
Use Patrick X. Gallagher, A large sieve density estimate near sigma equals one,
Inventiones Mathematicae 11, 1970, pages 329 to 339, page 331 display 13. -/
theorem recut955_h_unweighted_mass {ε x : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (q : ℕ) (hq : 1 ≤ q) :
    let Y := x ^ (11 / 20 + ε)
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y,
      ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (1944 * (2 * Real.pi ^ 3)) * ((q : ℝ) * Y) := by
  simpa only [show (6 : ℝ) * 18 ^ 2 = 1944 by norm_num] using p04_bounded_unweighted_mass hY q hq
    (upperH ε (x ^ (11 / 20 + ε))) (fun _ hm => p04_h_abs_le hε8 hY hm)

/-- LEAF: EASY. P0069 page 43, the kernel of display 5.1. Above height Y divided by
the square root of Q the kernel is at most Q divided by Y squared. -/
theorem recut955_outer_kernel {Y Q P t : ℝ} (hY : 0 < Y) (hQ : 0 < Q)
    (ht : Y / Real.sqrt Q ≤ |t|) :
    1 / ((Y / P) ^ 2 + t ^ 2) ≤ Q / Y ^ 2 := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hh := pow_le_pow_left₀ (div_nonneg hY.le hs.le) ht 2
  rw [sq_abs, div_pow, Real.sq_sqrt hQ.le] at hh
  calc
    _ ≤ 1 / (Y ^ 2 / Q) :=
      one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hY) hQ)
        (hh.trans (le_add_of_nonneg_left (sq_nonneg _)))
    _ = _ := by rw [one_div_div]

/-- LEAF: HARD. CITED. R. C. Baker, G. Harman and J. Pintz, The exceptional set for
Goldbach's problem in short intervals, Sieve Methods, Exponential Sums, and their
Applications in Number Theory, Cambridge University Press, 1997, pages 1 to 54.
DOI 10.1017/CBO9780511526091.004. Lemma 34 on pages 49 and 50 and its application
to h on page 53 give display 5.1 on page 43. The input is the indicator of
the prime range in p04_piece_h_convolution. Restrict the integral to the central band. The exceptional-set count is the one on pages 3 and 19.
CONDITIONAL on Theorem 4 and Lemma 9 as cited inputs. -/
theorem recut955_h_central_51
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        let Y := x ^ (11 / 20 + ε)
        let P := (q : ℝ) * sieveQ ε x
        let T := Y / Real.sqrt (sieveQ ε x)
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-T)..T,
            ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
          C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') := by
  sorry

/-- P0069 page 43 display 5.1 and page 3 for Q. For any bounded coefficient,
the two outer intervals have every logarithmic saving over any set of characters. -/
theorem p04_bounded_outer_51 {ε x A B : ℝ} (hx : 1 < x)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hlog : Real.log x ^ A ≤ (sieveQ ε x : ℝ)) (S : Finset (DirichletCharacter ℂ q))
    (b : ℕ → ℝ) (hb : ∀ m ∈ rightInterval ε x, |b m| ≤ B) :
    let Y := x ^ (11 / 20 + ε)
    let P := (q : ℝ) * sieveQ ε x
    let T := Y / Real.sqrt (sieveQ ε x)
    let D (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      ‖∑ m ∈ rightInterval ε x, (b m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)
    (∑ χ ∈ S, ((∫ t in (-Y)..(-T), D χ t) + (∫ t in T..Y, D χ t))) ≤
      (12 * B ^ 2 * (2 * Real.pi ^ 3)) * (Y / (Y / P) ^ 2) * Real.log x ^ (-A) := by
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let P : ℝ := (q : ℝ) * Q
  let T : ℝ := Y / Real.sqrt Q
  let R : ℝ := Q / Y ^ 2
  let G (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ‖∑ m ∈ rightInterval ε x, (b m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  let D (χ : DirichletCharacter ℂ q) (t : ℝ) := G χ t / ((Y / P) ^ 2 + t ^ 2)
  have hY0 : 0 < Y := by change 2 ≤ Y at hY; linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    exact_mod_cast hq.trans hqQ
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hP0 : 0 < P := mul_pos (lt_of_lt_of_le zero_lt_one hqR) hQ0
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTY : T ≤ Y := by
    dsimp [T]
    have hs : 1 ≤ Real.sqrt Q := by simpa using Real.sqrt_le_sqrt hQ
    exact div_le_self hY0.le hs
  have hDc (χ : DirichletCharacter ℂ q) : Continuous (D χ) :=
    l34s_cont ε x q χ b (div_pos hY0 hP0)
  have hGc (χ : DirichletCharacter ℂ q) : Continuous (G χ) := by
    have hc := l34s_cont ε x q χ b (by norm_num : (0 : ℝ) < 1)
    have hw : Continuous (fun t : ℝ => (1 : ℝ) ^ 2 + t ^ 2) := by fun_prop
    convert hc.mul hw using 1
    funext t
    exact (div_mul_cancel₀ _ (by positivity : (1 : ℝ) ^ 2 + t ^ 2 ≠ 0)).symm
  have hbridge (χ : DirichletCharacter ℂ q) {a b : ℝ}
      (ha : -Y ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (ht : ∀ t ∈ Set.Icc a b, T ≤ |t|) :
      (∫ t in a..b, D χ t) ≤ R * ∫ t in (-Y)..Y, G χ t := by
    calc
      _ ≤ ∫ t in a..b, R * G χ t := by
        apply intervalIntegral.integral_mono_on hab ((hDc χ).intervalIntegrable _ _)
          (((hGc χ).const_mul R).intervalIntegrable _ _)
        intro t ht'
        calc
          D χ t = (1 / ((Y / P) ^ 2 + t ^ 2)) * G χ t := by
            simp only [D, G, div_eq_inv_mul, mul_one]
          _ ≤ R * G χ t := mul_le_mul_of_nonneg_right
            (recut955_outer_kernel (P := P) hY0 hQ0 (ht t ht')) (sq_nonneg _)
      _ = R * ∫ t in a..b, G χ t := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval ha hab hb
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ((hGc χ).intervalIntegrable _ _)) hR0
  have houter :
      (∑ χ ∈ S, ((∫ t in (-Y)..(-T), D χ t) + (∫ t in T..Y, D χ t))) ≤
        (2 * R) * ∑ χ : DirichletCharacter ℂ q, ∫ t in (-Y)..Y, G χ t := by
    calc
      _ ≤ ∑ χ ∈ S, (2 * R) * ∫ t in (-Y)..Y, G χ t := by
        apply Finset.sum_le_sum
        intro χ _
        have hl := hbridge χ le_rfl (neg_le_neg hTY) (by linarith) (by
          intro t ht
          exact (show T ≤ -t by linarith [ht.2]).trans (neg_le_abs t))
        have hr := hbridge χ (by linarith) hTY le_rfl (by
          intro t ht
          exact ht.1.trans (le_abs_self t))
        calc
          _ ≤ _ := add_le_add hl hr
          _ = _ := by ring
      _ = (2 * R) * ∑ χ ∈ S, ∫ t in (-Y)..Y, G χ t := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun χ _ _ => intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _))
  have hmass := p04_bounded_unweighted_mass hY q hq b hb
  have hscale : (q : ℝ) * Q / Y ≤ (Y / (Y / P) ^ 2) * Real.log x ^ (-A) := by
    have hL : 0 < Real.log x := Real.log_pos hx
    have hsave : 1 ≤ Q * Real.log x ^ (-A) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
      simpa using hlog
    have hsave' : 1 ≤ P * Real.log x ^ (-A) := by
      calc
        _ ≤ Q * Real.log x ^ (-A) := hsave
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (by
            simpa [P] using mul_le_mul_of_nonneg_right hqR hQ0.le)
            (Real.rpow_nonneg hL.le _)
    have heq : Y / (Y / P) ^ 2 = P ^ 2 / Y := by field_simp
    rw [heq]
    change P / Y ≤ _
    calc
      _ = P / Y * 1 := by ring
      _ ≤ P / Y * (P * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hsave' (div_nonneg hP0.le hY0.le)
      _ = _ := by ring
  calc
    _ ≤ (2 * R) * ((6 * B ^ 2 * (2 * Real.pi ^ 3)) * ((q : ℝ) * Y)) :=
      houter.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = (12 * B ^ 2 * (2 * Real.pi ^ 3)) * ((q : ℝ) * Q / Y) := by
      dsimp [R]
      field_simp
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hscale
        (by positivity : 0 ≤ 12 * B ^ 2 * (2 * Real.pi ^ 3))

/-- LEAF: MEDIUM. P0069 page 43 display 5.1 and page 3 for Q. The two outer
intervals have every logarithmic saving even before discarding any characters. -/
theorem recut955_h_outer_51 {ε x A : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 < x)
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (q : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hlog : Real.log x ^ A ≤ (sieveQ ε x : ℝ)) (S : Finset (DirichletCharacter ℂ q)) :
    let Y := x ^ (11 / 20 + ε)
    let P := (q : ℝ) * sieveQ ε x
    let T := Y / Real.sqrt (sieveQ ε x)
    let D (χ : DirichletCharacter ℂ q) (t : ℝ) :=
      ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)
    (∑ χ ∈ S, ((∫ t in (-Y)..(-T), D χ t) + (∫ t in T..Y, D χ t))) ≤
      (3888 * (2 * Real.pi ^ 3)) * (Y / (Y / P) ^ 2) * Real.log x ^ (-A) := by
  simpa only [show (12 : ℝ) * 18 ^ 2 = 3888 by norm_num] using p04_bounded_outer_51 hx hY q hq hqQ hlog S
    (upperH ε (x ^ (11 / 20 + ε))) (fun _ hm => p04_h_abs_le hε8 hY hm)

/-- CONDITIONAL on the central part of display 5.1 on page 43 and its
exceptional count on pages 3 and 19. For a bounded coefficient with divisor growth,
the outer estimate and Lemma 29 give the nonprincipal bound of display 1.9. -/
theorem p04_window_of_central_51 {ε B Kb : ℝ} (hε : 0 < ε) (b : ℝ → ℕ → ℝ)
    (hb : ∀ x : ℝ, 4 ≤ x → ∀ m ∈ rightInterval ε x, |b x m| ≤ Kb)
    (hdiv : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hcentral :
      ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
        ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
          1 ≤ q → q ≤ sieveQ ε x →
          let Y := x ^ (11 / 20 + ε)
          let P := (q : ℝ) * sieveQ ε x
          let T := Y / Real.sqrt (sieveQ ε x)
          ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
            ∫ t in (-T)..T,
              ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
            C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A')) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((b x m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := hcentral
  have hwindow := p04_piece_h_lemma29_nonprincipal
    b (B := B) hε hdiv E (by
      intro A hA A' hA'
      obtain ⟨C, hC⟩ := hE A hA A' hA'
      obtain ⟨X, hX⟩ := recut955_log_le_sieveQ hε A'
      let K : ℝ := 12 * Kb ^ 2 * (2 * Real.pi ^ 3)
      let M := max (max C X) (max 4 (C + K))
      refine ⟨M, fun x hx q hq hqQ => ?_⟩
      have hCx : C ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
      have hXx : X ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
      have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
      have hCK : C + K ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      let Y : ℝ := x ^ (11 / 20 + ε)
      let P : ℝ := (q : ℝ) * sieveQ ε x
      let T : ℝ := Y / Real.sqrt (sieveQ ε x)
      let S := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1)
      let D (χ : DirichletCharacter ℂ q) (t : ℝ) :=
        ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)
      let L := Y / (Y / P) ^ 2 * Real.log x ^ (-A')
      have hY := p04_Y_ge_two hε hx4
      have hY0 : 0 < Y := by change 2 ≤ Y at hY; linarith
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hQ0 : (0 : ℝ) < sieveQ ε x := by
        exact_mod_cast (show 0 < sieveQ ε x by omega)
      have hP0 : 0 < P := mul_pos hq0 hQ0
      have hL : 0 ≤ L := by
        dsimp [L]
        exact mul_nonneg (div_nonneg hY0.le (sq_nonneg _))
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      have hDc (χ : DirichletCharacter ℂ q) : Continuous (D χ) :=
        l34s_cont ε x q χ (b x) (div_pos hY0 hP0)
      have hcentral := (hC x hCx q hq hqQ).2
      have houter := p04_bounded_outer_51 (by linarith : 1 < x)
        hY q hq hqQ (hX x hXx) S (b x) (hb x hx4)
      change (∑ χ ∈ S, ∫ t in (-Y)..Y, D χ t) ≤ M * (Y / (Y / P) ^ 2) * Real.log x ^ (-A')
      calc
        _ = ∑ χ ∈ S, (((∫ t in (-Y)..(-T), D χ t) + (∫ t in T..Y, D χ t)) +
            (∫ t in (-T)..T, D χ t)) := by
          apply Finset.sum_congr rfl
          intro χ _
          have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hDc χ).intervalIntegrable (-Y) (-T)) ((hDc χ).intervalIntegrable (-T) T)
          have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hDc χ).intervalIntegrable (-Y) T) ((hDc χ).intervalIntegrable T Y)
          rw [← h2, ← h1]
          ring
        _ ≤ K * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') +
            C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') := by
          rw [Finset.sum_add_distrib]
          exact add_le_add houter hcentral
        _ = (C + K) * L := by dsimp [L]; ring
        _ ≤ M * L := mul_le_mul_of_nonneg_right hCK hL
        _ = _ := by dsimp [L]; ring)
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A hA
  obtain ⟨D, hD⟩ := hwindow A hA
  let M := max (max C D) 4
  refine ⟨M, fun x hx q hq hqQ => ?_⟩
  have hCM : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY : 0 ≤ x ^ (11 / 20 + ε) := (by norm_num : (0 : ℝ) ≤ 2).trans (p04_Y_ge_two hε hx4)
  refine ⟨((hC x (hCM.trans hx) q hq hqQ).1).trans ?_, fun z hzlo hzhi => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hlog _)
  · exact (hD x (hDM.trans hx) q hq hqQ z hzlo hzhi).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDM (sq_nonneg _)) hY)
        (Real.rpow_nonneg hlog _))

/-- CONDITIONAL on recut955_h_central_51, Theorem 4 and Lemma 9. Rejoin the three
height intervals in display 5.1, then apply the nonprincipal part of Lemma 29. -/
theorem recut955_p04_piece_h_mean_square
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact p04_window_of_central_51 hε (fun x m => upperH ε (x ^ (11 / 20 + ε)) m)
    (fun _ hx _ hm => p04_h_abs_le hε8 (p04_Y_ge_two hε hx) hm)
    (p04_piece_h_divisor_bound ε) (recut955_h_central_51 h4 h9 hε hε8)

end LeanLab.BHP1997.DecompC165d

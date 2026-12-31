/-
P0069 page 52. The first order estimate 5.21 supplies the square integral 5.23.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.UpperCoefficientCore
import LeanLab.BHP1997.MeanValue132
import LeanLab.BHP1997.Decomp132
import LeanLab.BHP1997.WindowIntegrability308

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 52, the display 5.18 principal-character window difference estimate: the integral over
the window of the squared norm of the window sum of the normalized coefficient minus the
first Perron integral is bounded by C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_518_k922
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) - W y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 52, the display 5.22 mean square estimate: the integral over the window of the squared
norm of z times the second Perron integral minus the constant window sum is bounded by
C (q Q)^2 Y (log x)^(-A), with its integrability clause. -/
theorem p04_principal_522_k922
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y =>
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖z * H y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry


/-! ### Private helpers for the 521 leaf, tag c4n7v2 -/

private theorem p04_rough_le_one_c4n7v2 (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough; split_ifs <;> norm_num

private theorem p04_large_primes_pow_le_c4n7v2 {w : ℝ} (hw : 0 ≤ w) {m : ℕ} (hm : m ≠ 0)
    (S : Finset ℕ) (hS : S ⊆ m.primeFactors) (hSw : ∀ p ∈ S, w ≤ (p : ℝ)) :
    w ^ S.card ≤ (m : ℝ) := by
  have hdvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p) hS).trans
      (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ S, p) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  calc w ^ S.card = ∏ _p ∈ S, w := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, (p : ℝ) := by gcongr with p hp; exact hSw p hp
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (m : ℝ) := by exact_mod_cast hle

private theorem p04_C1_ge_c4n7v2 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 1 / 9 ≤ upperC1 ε := by
  unfold upperC1; norm_num at hε8 ⊢; linarith

private theorem p04_large_prime_card_le_c4n7v2 {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 2 ≤ Y)
    {m : ℕ} (hm : m ≠ 0) (hmY : (m : ℝ) ≤ 2 * Y)
    (S : Finset ℕ) (hS : S ⊆ m.primeFactors) (hSw : ∀ p ∈ S, Y ^ upperC1 ε ≤ (p : ℝ)) :
    S.card ≤ 18 := by
  have hY0 : 0 < Y := by linarith
  have h1 := p04_large_primes_pow_le_c4n7v2 (Real.rpow_nonneg hY0.le _) hm S hS hSw
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le] at h1
  have h2 : (m : ℝ) ≤ Y ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have h3 : upperC1 ε * (S.card : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_left_iff (by linarith)).mp (h1.trans h2)
  have h4 := p04_C1_ge_c4n7v2 hε8
  have h5 : (S.card : ℝ) ≤ 18 := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast h5

private theorem p04_sum_bound_c4n7v2 {S : Finset ℕ} {f : ℕ → ℝ} {a : ℝ} {N : ℕ} (ha : 0 ≤ a)
    (hN : S.card ≤ N)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ a) : 0 ≤ ∑ p ∈ S, f p ∧ ∑ p ∈ S, f p ≤ N * a := by
  refine ⟨Finset.sum_nonneg fun p hp => (hf p hp).1, ?_⟩
  calc ∑ p ∈ S, f p ≤ ∑ _p ∈ S, a := Finset.sum_le_sum fun p hp => (hf p hp).2
    _ = S.card * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) ha

private theorem p04_raw_abs_le_c4n7v2 {ε Y : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 2 ≤ Y)
    {m : ℕ} (hm : m ≠ 0) (hmY : (m : ℝ) ≤ 2 * Y) :
    |upperRawWeight ε Y m| ≤ 1 + 18 + 18 ^ 2 + 18 ^ 3 := by
  have hcard : ∀ n : ℕ, n ∣ m → ∀ P : ℕ → Prop,
      ((n.primeFactors.filter fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ P p).card ≤ 18) := by
    intro n hn P
    apply p04_large_prime_card_le_c4n7v2 hε8 hY hm hmY
    · intro p hp
      exact Nat.primeFactors_mono hn hm (Finset.mem_filter.mp hp).1
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
  have hdivp : ∀ {n p : ℕ}, p ∈ n.primeFactors → n / p ∣ n := fun hp =>
    Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1
  have hG := upperRough_nonneg m (Y ^ upperC1 ε)
  have hG' := p04_rough_le_one_c4n7v2 m (Y ^ upperC1 ε)
  have hH : 0 ≤ upperH ε Y m ∧ upperH ε Y m ≤ (18 : ℕ) * 1 := by
    unfold upperH
    exact p04_sum_bound_c4n7v2 (by positivity) (hcard m dvd_rfl _)
      (fun p _ => ⟨upperRough_nonneg _ _, p04_rough_le_one_c4n7v2 _ _⟩)
  have hJ : 0 ≤ upperJ ε Y m ∧ upperJ ε Y m ≤ (18 : ℕ) * ((18 : ℕ) * 1) := by
    unfold upperJ
    apply p04_sum_bound_c4n7v2 (by positivity) (hcard m dvd_rfl _)
    intro p1 hp1
    exact p04_sum_bound_c4n7v2 (by positivity) (hcard (m / p1) (hdivp (Finset.mem_filter.mp hp1).1) _)
      (fun p _ => ⟨upperRough_nonneg _ _, p04_rough_le_one_c4n7v2 _ _⟩)
  have hK : 0 ≤ upperKept ε Y m ∧
      upperKept ε Y m ≤ (18 : ℕ) * ((18 : ℕ) * ((18 : ℕ) * 1)) := by
    unfold upperKept
    apply p04_sum_bound_c4n7v2 (by positivity) (hcard m dvd_rfl _)
    intro p1 hp1
    have h1 := hdivp (Finset.mem_filter.mp hp1).1
    apply p04_sum_bound_c4n7v2 (by positivity) (hcard (m / p1) h1 _)
    intro p2 hp2
    apply p04_sum_bound_c4n7v2 (by positivity) (hcard (m / p1 / p2) ((hdivp (Finset.mem_filter.mp hp2).1).trans h1) _)
    intro p3 _
    split_ifs
    · exact ⟨upperRough_nonneg _ _, p04_rough_le_one_c4n7v2 _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  unfold upperRawWeight upperG
  push_cast at hH hJ hK
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2, hJ.1, hJ.2, hK.1, hK.2]


private theorem p04_521_half_line_ne_zero_c4n7v2 (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The parametrisation `t -> 1/2 + it` is continuous. PROVED. -/
private theorem p04_521_half_line_continuous_c4n7v2 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by
  fun_prop

/-- P0069 page 43, Lemma 29: `G(1/2 + it, χ0)` is a finite sum, so it is continuous in `t`.
PROVED. -/
private theorem p04_521_G_continuous_c4n7v2 (S : Finset ℕ) (a : ℕ → ℂ) (q : ℕ) :
    Continuous (fun t : ℝ =>
      ∑ m ∈ S,
        a m * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_finsetSum _ (fun m _ => ?_)
  by_cases hm : (m : ℂ) = 0
  · have : ∀ t : ℝ, (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := fun t => by
      rw [hm, Complex.zero_cpow (p04_521_half_line_ne_zero_c4n7v2 t)]
    simp only [this, div_zero]
    exact continuous_const
  · refine Continuous.div continuous_const
      (Continuous.const_cpow p04_521_half_line_continuous_c4n7v2 (Or.inr p04_521_half_line_ne_zero_c4n7v2)) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hm h.1

/-- For positive real `y`, `y^s = exp(s log y)`. PROVED. -/
private theorem p04_521_cpow_pos_eq_c4n7v2 {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), Complex.ofReal_log hy.le, mul_comm]

/-- P0069 page 25, the proof of display 4.4, used for display 5.21 on page 52: for `|s| >= 1/2`,
`z >= 0` and `|s| z <= 1` one has `|((1+z)^s - 1)/s - z| <= 3 |s| z^2`. This is the first of the
four steps of the LEAF `route1129_leaf_523_pointwise`; it is not yet used by the assembly.
Proof: with `w = s log(1+z)`, `|e^w - 1 - w| <= |w|^2`, and `z/(1+z) <= log(1+z) <= z`.
PROVED. -/
private theorem p04_521_cpow_sub_one_div_sub_le_c4n7v2 {s : ℂ} {z : ℝ} (hs : 1 / 2 ≤ ‖s‖) (hz : 0 ≤ z)
    (hsz : ‖s‖ * z ≤ 1) :
    ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ 3 * ‖s‖ * z ^ 2 := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  have hs0 : 0 < ‖s‖ := by linarith
  have hsne : s ≠ 0 := norm_pos_iff.1 hs0
  set l : ℝ := Real.log (1 + z) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hlz : l ≤ z := by
    have := Real.log_le_sub_one_of_pos h1z
    linarith
  have hlow : z - l ≤ z ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos h1z
    have e : z - (1 - (1 + z)⁻¹) = z ^ 2 / (1 + z) := by
      field_simp; ring
    have h2 : z ^ 2 / (1 + z) ≤ z ^ 2 := div_le_self (sq_nonneg z) (by linarith)
    linarith
  set w : ℂ := s * (l : ℂ) with hw
  have hwn : ‖w‖ = ‖s‖ * l := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]
    exact le_trans (mul_le_mul_of_nonneg_left hlz hs0.le) hsz
  have hexp := Complex.norm_exp_sub_one_sub_id_le hw1
  have e : (Complex.exp w - 1) / s - (z : ℂ) =
      (Complex.exp w - 1 - w) / s + (((l - z : ℝ)) : ℂ) := by
    rw [hw]; push_cast; field_simp; ring
  rw [p04_521_cpow_pos_eq_c4n7v2 h1z, e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have h3 : ‖Complex.exp w - 1 - w‖ / ‖s‖ ≤ ‖s‖ * z ^ 2 := by
    rw [div_le_iff₀ hs0]
    refine le_trans hexp ?_
    rw [hwn]
    have : l ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hl0 hlz 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖s‖)]
  have h4 : z ^ 2 ≤ 2 * ‖s‖ * z ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg z)]
  linarith

private theorem p04_521_continuity_c4n7v2
    (ε : ℝ) (b : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun y : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          (∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
              (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
            ((1 / 2 : ℂ) + (t : ℂ) * I))
      (Set.Ioi 0) ∧
    ContinuousOn (fun y : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          (∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε b x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun y hy => ne_of_gt hy)
  constructor
  · set gW : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        (∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          (Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * ((u + Real.log (1 + z) : ℝ) : ℂ)) -
            Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ))) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)
      with hgW
    have hg : Continuous gW := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (p04_521_G_continuous_c4n7v2 (rightInterval ε x) (fun m => (upperNormCoeff ε b x m : ℂ)) q).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := p04_521_half_line_continuous_c4n7v2.comp
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      refine Continuous.div (hG.mul ?_) hs (fun p => p04_521_half_line_ne_zero_c4n7v2 p.2)
      refine Continuous.sub ?_ ?_
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp
          (continuous_fst.add continuous_const)))
      · exact Complex.continuous_exp.comp (hs.mul (Complex.continuous_ofReal.comp continuous_fst))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    have h1z : (0 : ℝ) < 1 + z := by linarith
    have hyz : y + y * z = y * (1 + z) := by ring
    have hyz0 : 0 < y + y * z := by rw [hyz]; exact mul_pos hy0 h1z
    simp only [hgW, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [p04_521_cpow_pos_eq_c4n7v2 hyz0, p04_521_cpow_pos_eq_c4n7v2 hy0, hyz,
      Real.log_mul hy0.ne' h1z.ne']
  · set gH : ℝ → ℂ := fun u => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        (∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          Complex.exp (((1 / 2 : ℂ) + (t : ℂ) * I) * (u : ℂ)) with hgH
    have hg : Continuous gH := by
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      have hG := (p04_521_G_continuous_c4n7v2 (rightInterval ε x) (fun m => (upperNormCoeff ε b x m : ℂ)) q).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      have hs := p04_521_half_line_continuous_c4n7v2.comp
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      exact hG.mul (Complex.continuous_exp.comp
        (hs.mul (Complex.continuous_ofReal.comp continuous_fst)))
    refine (hg.comp_continuousOn hlog).congr (fun y hy => ?_)
    have hy0 : (0 : ℝ) < y := hy
    simp only [hgH, Function.comp]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [p04_521_cpow_pos_eq_c4n7v2 hy0]


/-- P0069 page 43, Lemma 29 with the divisor bound of page 53: at `Re s = 1/2` the Dirichlet
polynomial of the rescaled raw weight is `O(Y^(1/2))`, with the explicit constant
`4 (|v|/c)(1 + 18 + 18^2 + 18^3)`. PROVED. -/
private theorem p04_521_G_bound_c4n7v2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    {x : ℝ} (hY2 : 2 ≤ x ^ (11 / 20 + ε)) (q : ℕ) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖∑ m ∈ rightInterval ε x,
        (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖ ≤
      4 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3)) * (x ^ (11 / 20 + ε)) ^ (1 / 2 : ℝ) := by
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : (0 : ℝ) < Y := by linarith
  set B : ℝ := |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3) with hB
  have hB0 : (0 : ℝ) ≤ B := by rw [hB]; positivity
  have hcoef : ∀ m ∈ rightInterval ε x,
      ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ)‖ ≤ B := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    have hmY : (m : ℝ) ≤ 2 * Y := by
      have h2 := (Finset.mem_Ioc.mp hm).2
      have h3 : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h2
      have h4 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      linarith
    have hraw := p04_raw_abs_le_c4n7v2 hε8 hY2 (by omega) hmY
    have hD0 : (0 : ℝ) < D x m := lt_of_lt_of_le hc (hDc x m)
    have hlam : |v / D x m| ≤ |v| / c := by
      rw [abs_div, abs_of_pos hD0]
      exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hDc x m)
    have hdef : upperNormCoeff ε (fun x m => v / D x m) x m =
        (v / D x m) * upperRawWeight ε Y m := by
      unfold upperNormCoeff
      rw [if_pos ⟨hY2, hm⟩]
    rw [hdef, Complex.norm_real, Real.norm_eq_abs, abs_mul, hB]
    exact mul_le_mul hlam hraw (abs_nonneg _) (by positivity)
  have hterm : ∀ m ∈ rightInterval ε x,
      ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖ ≤
        B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    intro m hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hm).1
      omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnorm : ‖(m : ℂ) ^ s‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmpos, hs]
    have hmp : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
    have hχ : ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    rw [norm_div, norm_mul, hnorm]
    calc ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ)‖ *
          ‖(1 : DirichletCharacter ℂ q) (m : ZMod q)‖ / (m : ℝ) ^ (1 / 2 : ℝ)
        ≤ B * 1 / (m : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul (hcoef m hm) hχ (norm_nonneg _) hB0) hmp.le
      _ = B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [mul_one, div_eq_mul_inv]
  have hsum : ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 4 * Y ^ (1 / 2 : ℝ) := by
    have hY2' : (2 : ℝ) ≤ Y := hY2
    have hYh : (0 : ℝ) < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hstep : ∀ m ∈ rightInterval ε x,
        ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := by
      intro m hm
      have hmY : Y / 2 ≤ (m : ℝ) := by
        have h1 := (Finset.mem_Ioc.mp hm).1
        have h2 : Y - 1 < (⌊Y⌋₊ : ℝ) := Nat.sub_one_lt_floor Y
        have h3 : (⌊Y⌋₊ : ℝ) < (m : ℝ) := by exact_mod_cast h1
        linarith
      have hmp : (0 : ℝ) < (m : ℝ) := by linarith
      have hge : (Y / 2) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hmY (by norm_num)
      have hge2 : (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤ (Y / 2) ^ (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ 2 * Y) ^ (1 / 2 : ℝ) by
          rw [Real.mul_rpow (by norm_num) hY0.le, ← Real.rpow_natCast, ← Real.rpow_mul
            (by norm_num : (0:ℝ) ≤ 1/2)]
          norm_num]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by positivity
      have hmp2 : (0 : ℝ) < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hmp _
      have : ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (((1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)))⁻¹ :=
        (inv_le_inv₀ hmp2 hpos2).mpr (le_trans hge2 hge)
      calc ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ ((1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ))⁻¹ := this
        _ = 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := by
          rw [mul_inv]; norm_num
    have hcard : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
      have h1 : (rightInterval ε x).card ≤ ⌊2 * Y⌋₊ := by
        unfold rightInterval
        rw [← hY, Nat.card_Ioc]
        omega
      have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      have h3 : ((rightInterval ε x).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h1
      linarith
    calc ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹
        ≤ ∑ _m ∈ rightInterval ε x, 2 * (Y ^ (1 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hstep
      _ = ((rightInterval ε x).card : ℝ) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Y) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * Y ^ (1 / 2 : ℝ) := by
          have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
            rw [← Real.rpow_add hY0]
            norm_num
          have hmul : Y * (Y ^ (1 / 2 : ℝ))⁻¹ = Y ^ (1 / 2 : ℝ) := by
            nth_rewrite 1 [← hsq]
            rw [mul_assoc, mul_inv_cancel₀ hYh.ne', mul_one]
          rw [show (2 * Y) * (2 * (Y ^ (1 / 2 : ℝ))⁻¹) = 4 * (Y * (Y ^ (1 / 2 : ℝ))⁻¹) by ring,
            hmul]
  calc ‖∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖
      ≤ ∑ m ∈ rightInterval ε x,
          ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ rightInterval ε x, B * ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = B * ∑ m ∈ rightInterval ε x, ((m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ B * (4 * Y ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsum hB0
    _ = 4 * B * Y ^ (1 / 2 : ℝ) := by ring

/- P0069 page 52 display 5.21, "The proof of (4.4) yields", the pointwise form behind display
5.23: for `y` in `[Y/2, 3Y]` the difference `W(y, z) - z H(y)` is at most `K T0^2 Y z^2` in norm,
`T0 = exp(L^(1/3))`. The bracket `((1+z)^s - 1)/s - z` is `O(|s| z^2)` by
`p04_521_cpow_sub_one_div_sub_le_c4n7v2`, `|G(1/2 + it)|` is bounded by `p04_521_G_bound_c4n7v2`,
`|y^s| = y^(1/2)`, and the segment has length `2 T0`. PROVED. -/
set_option maxHeartbeats 2000000 in
private theorem p04_521_pointwise_c4n7v2
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∃ K : ℝ, ∀ x : ℝ, K ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∀ y : ℝ, x ^ (11 / 20 + ε) / 2 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) →
            ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                (∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                  (∑ m ∈ rightInterval ε x,
                    (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                      (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
                    ((1 / 2 : ℂ) + (t : ℂ) * I)) -
              (z : ℂ) *
                (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                  (∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
                    (∑ m ∈ rightInterval ε x,
                      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                    (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ≤
              K * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 * x ^ (11 / 20 + ε) * z ^ 2 := by
  refine ⟨max (16 * (|v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3))) (Real.exp 64),
    fun x hx q hq1 hqQ z hzl hzu y hy1 hy2 => ?_⟩
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  set B : ℝ := |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3) with hB
  set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0
  set bb : ℝ → ℕ → ℝ := upperNormCoeff ε (fun x m => v / D x m) with hbb
  set G : ℂ → ℂ := fun s =>
    ∑ m ∈ rightInterval ε x, (bb x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s with hG
  have hB0 : (0 : ℝ) ≤ B := by rw [hB]; positivity
  have hK16 : 16 * B ≤ max (16 * B) (Real.exp 64) := le_max_left _ _
  -- x is large
  have hx64 : Real.exp 64 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx64
  have hx0 : (0 : ℝ) < x := by linarith
  have hx4 : (4 : ℝ) ≤ x := le_trans (by have := Real.add_one_le_exp 64; linarith) hx64
  have hL64 : (64 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx64
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hY0 : (0 : ℝ) < Y := by rw [hY]; positivity
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hY]; exact Real.one_le_rpow hx1 (by linarith)
  have hYh : (0 : ℝ) < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : x ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hY]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hT0pos : (0 : ℝ) < T0 := by rw [hT0]; exact Real.exp_pos _
  have hT01 : (1 : ℝ) ≤ T0 := by
    rw [hT0]; exact Real.one_le_exp (Real.rpow_nonneg hL0 _)
  -- z is positive, and the sieve bound gives the size of z
  have hq0 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hQ1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    have : (1 : ℕ) ≤ sieveQ ε x := le_trans hq1 hqQ
    exact_mod_cast this
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hzl
  have hQ16 : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    unfold sieveQ
    have h0 : 0 ≤ (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    refine le_trans (Nat.floor_le (by positivity)) ?_
    refine le_trans (half_le_self h0) ?_
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hZZ : (q : ℝ) * sieveQ ε x ≤ Y ^ (1 / 8 : ℝ) := by
    have h1 : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    calc (q : ℝ) * sieveQ ε x ≤ (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) :=
          mul_le_mul h1 le_rfl (Nat.cast_nonneg _) (le_trans (by norm_num : (0 : ℝ) ≤ 1) hQ1)
      _ ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) := by gcongr
      _ = Y ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hY0]; norm_num
  -- `12 T0 <= Y^(7/8)`
  have hY78 : (12 : ℝ) * T0 ≤ Y ^ (7 / 8 : ℝ) := by
    have hlog : Real.log 12 ≤ 11 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
      linarith
    have ht3 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 8 := by
      have ht : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := by
        rw [← Real.rpow_natCast (Real.log x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hL0]
        norm_num
      have ht0 : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
      have ht4 : (4 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := by
        by_contra h
        have hlt : Real.log x ^ (1 / 3 : ℝ) < 4 := lt_of_not_ge h
        have hp := pow_lt_pow_left₀ hlt ht0 (by norm_num : (3 : ℕ) ≠ 0)
        rw [ht] at hp
        norm_num at hp
        linarith
      have ht2 : (8 : ℝ) ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left ht2 ht0, ht]
    have hexp : Real.log x ^ (1 / 3 : ℝ) + Real.log 12 ≤
        (7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x) := by
      nlinarith [ht3, hlog, hL64, hε, hL0]
    have hYeq : Y ^ (7 / 8 : ℝ) =
        Real.exp ((7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x)) := by
      rw [Real.rpow_def_of_pos hY0,
        show Real.log Y = (11 / 20 + ε) * Real.log x by rw [hY, Real.log_rpow hx0]]
      ring
    calc (12 : ℝ) * T0 = Real.exp (Real.log 12) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
          rw [hT0, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
      _ = Real.exp (Real.log 12 + Real.log x ^ (1 / 3 : ℝ)) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((7 / 8 : ℝ) * ((11 / 20 + ε) * Real.log x)) :=
          Real.exp_le_exp.2 (by linarith [hexp])
      _ = Y ^ (7 / 8 : ℝ) := by rw [hYeq]
  have hzlt : z ≤ 6 * Y ^ (-7 / 8 : ℝ) := by
    calc z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / Y := by
          have h := hzu
          push_cast at h
          exact h
      _ ≤ 6 * Y ^ (1 / 8 : ℝ) / Y := by
          have h1 : 6 * (q : ℝ) * (sieveQ ε x : ℝ) ≤ 6 * Y ^ (1 / 8 : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hZZ (by norm_num : (0 : ℝ) ≤ 6)
            calc 6 * (q : ℝ) * (sieveQ ε x : ℝ) = 6 * ((q : ℝ) * (sieveQ ε x : ℝ)) := by ring
              _ ≤ 6 * Y ^ (1 / 8 : ℝ) := h
          exact div_le_div_of_nonneg_right h1 hY0.le
      _ = 6 * Y ^ (-7 / 8 : ℝ) := by
          have h : Y ^ (1 / 8 : ℝ) / Y = Y ^ (-7 / 8 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one Y]
            rw [← Real.rpow_sub hY0]
            norm_num
          rw [show 6 * Y ^ (1 / 8 : ℝ) / Y = 6 * (Y ^ (1 / 8 : ℝ) / Y) by ring, h]
  have hsz : (2 : ℝ) * T0 * z ≤ 1 := by
    have hYp : (0 : ℝ) < Y ^ (-7 / 8 : ℝ) := Real.rpow_pos_of_pos hY0 _
    have hkey : Y ^ (7 / 8 : ℝ) * Y ^ (-7 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hY0]
      norm_num
    have h3 : 12 * T0 * Y ^ (-7 / 8 : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hY78 hYp.le
      rw [hkey] at h
      calc 12 * T0 * Y ^ (-7 / 8 : ℝ) = (12 * T0) * Y ^ (-7 / 8 : ℝ) := by ring
        _ ≤ 1 := h
    have h5 : (2 : ℝ) * T0 * z ≤ 2 * T0 * (6 * Y ^ (-7 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hzlt (by positivity)
    have h6 : (2 : ℝ) * T0 * (6 * Y ^ (-7 / 8 : ℝ)) = 12 * T0 * Y ^ (-7 / 8 : ℝ) := by ring
    linarith [h5, h6, h3]
  -- the two integrands
  set F : ℝ → ℂ := fun t => G ((1 / 2 : ℂ) + (t : ℂ) * I) *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I) with hF
  set F2 : ℝ → ℂ := fun t => G ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) with hF2
  have hWeq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T0)..T0,
        (∑ m ∈ rightInterval ε x, (bb x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F t := by
    rw [hF]
  have hHeq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T0)..T0,
        (∑ m ∈ rightInterval ε x, (bb x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F2 t := by
    rw [hF2]
  -- continuity of the integrands
  have hscont : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    p04_521_half_line_continuous_c4n7v2
  have hy0 : (0 : ℝ) < y := by linarith
  have hyz0 : (0 : ℝ) < y + y * z := by nlinarith
  have hAcont : Continuous (fun t : ℝ => (((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    Continuous.const_cpow hscont (Or.inl (by exact_mod_cast hyz0.ne'))
  have hBcontC : Continuous (fun t : ℝ => (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    Continuous.const_cpow hscont (Or.inl (by exact_mod_cast hy0.ne'))
  have hGcont : Continuous (fun t : ℝ => G ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    simpa only [hG] using p04_521_G_continuous_c4n7v2 (rightInterval ε x) (fun m => (bb x m : ℂ)) q
  have hFcont : Continuous F := by
    rw [hF]
    exact (hGcont.mul (hAcont.sub hBcontC)).div hscont
      (fun t => p04_521_half_line_ne_zero_c4n7v2 t)
  have hF2cont : Continuous F2 := by
    rw [hF2]
    exact hGcont.mul hBcontC
  have hFint : IntervalIntegrable F volume (-T0) T0 := hFcont.intervalIntegrable (-T0) T0
  have hF2int : IntervalIntegrable (fun t : ℝ => (z : ℂ) * F2 t) volume (-T0) T0 :=
    (hF2cont.const_mul (z : ℂ)).intervalIntegrable (-T0) T0
  -- the difference as one integral
  have hsplit : (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T0)..T0, F t) -
        (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F2 t)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t) := by
    rw [intervalIntegral.integral_sub hFint hF2int,
      intervalIntegral.integral_const_mul]
    ring
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F t) -
      (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, F2 t)‖ ≤
    max (16 * B) (Real.exp 64) * T0 ^ 2 * Y * z ^ 2
  rw [hsplit]
  -- the pointwise size of the integrand
  have hbrk : ∀ t ∈ Set.uIcc (-T0) T0,
      ‖F t - (z : ℂ) * F2 t‖ ≤ 48 * B * Y * T0 * z ^ 2 := by
    intro t ht
    have htT : |t| ≤ T0 := by
      rw [Set.uIcc_of_le (by linarith : -T0 ≤ T0)] at ht
      exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsd
    have hsne : s ≠ 0 := p04_521_half_line_ne_zero_c4n7v2 t
    have hsn : ‖s‖ ≤ 2 * T0 := by
      have h1 : ‖s‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := by
        rw [hsd]; exact norm_add_le _ _
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h3 : ‖(t : ℂ) * I‖ = |t| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      rw [h2, h3] at h1
      linarith
    have hsn12 : (1 / 2 : ℝ) ≤ ‖s‖ := by
      have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
      have h2 : s.re = 1 / 2 := by
        rw [hsd]; norm_num
      linarith
    have hszs : ‖s‖ * z ≤ 1 := by
      have h1 : ‖s‖ * z ≤ (2 * T0) * z := mul_le_mul_of_nonneg_right hsn hz0.le
      have h2 : (2 : ℝ) * T0 * z = 2 * T0 * z := rfl
      linarith [hsz]
    have hB0n : ‖(y : ℂ) ^ s‖ = y ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have hsr : s.re = 1 / 2 := by
        rw [hsd]
        norm_num
      rw [hsr]
    have hA : ((y + y * z : ℝ) : ℂ) ^ s = (y : ℂ) ^ s * (((1 + z : ℝ)) : ℂ) ^ s := by
      have hmul : ((y + y * z : ℝ) : ℂ) = (y : ℂ) * (((1 + z : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.mul_cpow_ofReal_nonneg hy0.le (by linarith)]
    have hfac : (((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s - (z : ℂ) * (y : ℂ) ^ s =
        (y : ℂ) ^ s * (((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)) := by
      rw [hA]
      field_simp
    have h1 : F t - (z : ℂ) * F2 t = G s *
        ((((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s - (z : ℂ) * (y : ℂ) ^ s) := by
      simp only [hF, hF2, hsd]
      field_simp
    have heq : F t - (z : ℂ) * F2 t = G s *
        ((y : ℂ) ^ s * (((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ))) := by
      rw [h1, hfac]
    have hnormeq : ‖F t - (z : ℂ) * F2 t‖ = ‖G s‖ *
        ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ * y ^ (1 / 2 : ℝ) := by
      rw [heq, norm_mul, norm_mul, hB0n]
      ring
    rw [hnormeq]
    have hcp := p04_521_cpow_sub_one_div_sub_le_c4n7v2 (s := s) (z := z) hsn12 hz0.le hszs
    have hGb := p04_521_G_bound_c4n7v2 hε hε8 v hc hDc hY2 q s (by rw [hsd]; norm_num)
    have hyh : y ^ (1 / 2 : ℝ) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      have h1 : y ^ (1 / 2 : ℝ) ≤ (4 * Y) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hy0.le (by linarith) (by norm_num)
      have h2 : (4 * Y) ^ (1 / 2 : ℝ) = 2 * Y ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hY0.le, ← Real.sqrt_eq_rpow,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hK1 : ‖G s‖ ≤ 4 * B * Y ^ (1 / 2 : ℝ) := by
      rw [hB, hY]
      simpa only [hG, hbb] using hGb
    have hmul2 : ‖G s‖ *
        ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤
        24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2 := by
      have hcp2 : ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ 3 * (2 * T0) * z ^ 2 := by
        have h1 : 3 * ‖s‖ * z ^ 2 ≤ 3 * (2 * T0) * z ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
          linarith
        linarith
      calc ‖G s‖ * ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖
          ≤ (4 * B * Y ^ (1 / 2 : ℝ)) * (3 * (2 * T0) * z ^ 2) :=
            mul_le_mul hK1 hcp2 (norm_nonneg _) (by positivity)
        _ = 24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2 := by ring
    calc ‖G s‖ *
          ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ * y ^ (1 / 2 : ℝ)
        ≤ (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * y ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul2 (Real.rpow_nonneg hy0.le _)
      _ ≤ (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * (2 * Y ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hyh (by positivity)
      _ = 48 * B * Y * T0 * z ^ 2 := by
          have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
            rw [← Real.rpow_add hY0]
            norm_num
          calc (24 * B * Y ^ (1 / 2 : ℝ) * T0 * z ^ 2) * (2 * Y ^ (1 / 2 : ℝ))
              = 48 * B * (Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) * T0 * z ^ 2 := by ring
            _ = 48 * B * Y * T0 * z ^ 2 := by rw [hsq]
  -- assemble
  have hlen : |T0 - -T0| = 2 * T0 := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T0 - -T0)]
    ring
  have hcst : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 / 6 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [show ((2 * Real.pi : ℝ))⁻¹ = 1 / (2 * Real.pi) by ring]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hInt : ‖∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖ ≤ (48 * B * Y * T0 * z ^ 2) * (2 * T0) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -T0) (b := T0) (C := 48 * B * Y * T0 * z ^ 2)
      (fun t ht => hbrk t (Set.uIoc_subset_uIcc ht))
    rw [hlen] at h
    exact h
  calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖
      = ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
          ‖∫ t in (-T0)..T0, (F t - (z : ℂ) * F2 t)‖ := norm_mul _ _
    _ ≤ (1 / 6) * ((48 * B * Y * T0 * z ^ 2) * (2 * T0)) := by
        apply mul_le_mul hcst hInt (norm_nonneg _) (by norm_num)
    _ = 16 * B * Y * T0 ^ 2 * z ^ 2 := by ring
    _ ≤ max (16 * B) (Real.exp 64) * T0 ^ 2 * Y * z ^ 2 := by
        have h1 : 16 * B ≤ max (16 * B) (Real.exp 64) := le_max_left _ _
        have h2 : (0 : ℝ) ≤ T0 ^ 2 * Y * z ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 h2]
    _ = max (16 * B) (Real.exp 64) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 *
          x ^ (11 / 20 + ε) * z ^ 2 := by rw [hT0, hY]

private theorem p04_521_log_decay_c4n7v2
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) :
    ∀ A : ℝ, 0 < A → ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
      12 * K * Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) * Real.log x ^ A ≤
        (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) := by
  intro A hA
  set α : ℝ := (7 / 8 : ℝ) * (11 / 20 + ε) with hαdef
  have hα : 0 < α := by
    rw [hαdef]
    have : 0 < 11 / 20 + ε := by linarith
    positivity
  have hexp_le : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (2 * L ^ (1 / 3 : ℝ)) ≤ Real.exp ((α / 2) * L) := by
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually
      (Filter.eventually_ge_atTop (4 / α))
    filter_upwards [hpow, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    apply Real.exp_le_exp.2
    have hL0 : 0 ≤ L := by linarith
    have hLpos : 0 < L := by linarith
    have hL13 : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0 _
    have hmul : L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) = L := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hstep : (α / 2) * L ≥ 2 * L ^ (1 / 3 : ℝ) := by
      have h4 : L ^ (1 / 3 : ℝ) * (4 / α) ≤ L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hL hL13
      have h5 : L ^ (1 / 3 : ℝ) * (4 / α) ≤ L := by simpa only [hmul] using h4
      calc (α / 2) * L = (α / 2) * L := rfl
        _ ≥ (α / 2) * (L ^ (1 / 3 : ℝ) * (4 / α)) := by
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 * L ^ (1 / 3 : ℝ) := by
            field_simp [hα.ne']
            ring
    linarith
  have hlo := isLittleO_exp_mul_rpow_of_lt A (show α / 2 < α by linarith)
  by_cases hK0 : K = 0
  · refine ⟨1, le_rfl, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    rw [hK0]
    norm_num
    exact Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hb := Asymptotics.isLittleO_iff.1 hlo (show (0 : ℝ) < (12 * K)⁻¹ by positivity)
    have hLev : ∀ᶠ L : ℝ in Filter.atTop,
        12 * K * (Real.exp (2 * L ^ (1 / 3 : ℝ)) * L ^ A) ≤ Real.exp (α * L) := by
      filter_upwards [hexp_le, hb, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hm hL1
      have hL0 : 0 ≤ L := by linarith
      have hLA0 : 0 ≤ L ^ A := Real.rpow_nonneg hL0 _
      have hnorm1 : ‖Real.exp ((α / 2) * L) * L ^ A‖ =
          Real.exp ((α / 2) * L) * L ^ A := by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hLA0)]
      have hnorm2 : ‖Real.exp (α * L)‖ = Real.exp (α * L) :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hnorm1, hnorm2] at hm
      have hmul := mul_le_mul_of_nonneg_right hL hLA0
      have hle : Real.exp (2 * L ^ (1 / 3 : ℝ)) * L ^ A ≤
          (12 * K)⁻¹ * Real.exp (α * L) := by
        calc Real.exp (2 * L ^ (1 / 3 : ℝ)) * L ^ A
            ≤ Real.exp ((α / 2) * L) * L ^ A := hmul
          _ ≤ (12 * K)⁻¹ * Real.exp (α * L) := hm
      have h12 : 0 < 12 * K := by positivity
      have := mul_le_mul_of_nonneg_left hle h12.le
      calc 12 * K * (Real.exp (2 * L ^ (1 / 3 : ℝ)) * L ^ A)
          ≤ 12 * K * ((12 * K)⁻¹ * Real.exp (α * L)) := this
        _ = Real.exp (α * L) := by field_simp
    have hxev := Real.tendsto_log_atTop.eventually hLev
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hxev
    refine ⟨max M 1, le_max_right _ _, fun x hx => ?_⟩
    have hxM : M ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    have h1 := hM x hxM
    have hYeq : (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) = Real.exp (α * Real.log x) := by
      rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _) (7 / 8 : ℝ)]
      congr 1
      rw [Real.log_rpow hx0]
      rw [hαdef]
      ring
    rw [hYeq]
    simpa only [mul_assoc] using h1


private theorem p04_521_z_decay_c4n7v2
    {ε : ℝ} (hε : 0 < ε) :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ 6 * (x ^ (11 / 20 + ε)) ^ (-7 / 8 : ℝ) := by
  intro x hx1 q hq1 hqQ z hzl hzu
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact Real.one_le_rpow hx1 (by linarith)
  have hQ1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by
    have : (1 : ℕ) ≤ sieveQ ε x := le_trans hq1 hqQ
    exact_mod_cast this
  have hQ16 : (sieveQ ε x : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    rw [hY]
    exact S64LowExcCharNP.sieveQ_le_sixteenth hY1
  have hZZ : (q : ℝ) * sieveQ ε x ≤ Y ^ (1 / 8 : ℝ) := by
    have h1 : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
    calc (q : ℝ) * sieveQ ε x ≤ (sieveQ ε x : ℝ) * (sieveQ ε x : ℝ) :=
          mul_le_mul h1 le_rfl (Nat.cast_nonneg _) (le_trans (by norm_num : (0 : ℝ) ≤ 1) hQ1)
      _ ≤ Y ^ (1 / 16 : ℝ) * Y ^ (1 / 16 : ℝ) := by gcongr
      _ = Y ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hY0]; norm_num
  calc z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / Y := by
          have h := hzu
          push_cast at h
          exact h
      _ ≤ 6 * Y ^ (1 / 8 : ℝ) / Y := by
          have h1 : 6 * (q : ℝ) * (sieveQ ε x : ℝ) ≤ 6 * Y ^ (1 / 8 : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hZZ (by norm_num : (0 : ℝ) ≤ 6)
            calc 6 * (q : ℝ) * (sieveQ ε x : ℝ) = 6 * ((q : ℝ) * (sieveQ ε x : ℝ)) := by ring
              _ ≤ 6 * Y ^ (1 / 8 : ℝ) := h
          exact div_le_div_of_nonneg_right h1 hY0.le
      _ = 6 * Y ^ (-7 / 8 : ℝ) := by
          have h : Y ^ (1 / 8 : ℝ) / Y = Y ^ (-7 / 8 : ℝ) := by
            nth_rewrite 2 [← Real.rpow_one Y]
            rw [← Real.rpow_sub hY0]
            norm_num
          rw [show 6 * Y ^ (1 / 8 : ℝ) / Y = 6 * (Y ^ (1 / 8 : ℝ) / Y) by ring, h]



/-- LEAF: P0069 page 52, display 5.21. Linearize the principal Perron window on the
bounded contour. Use the coefficient bound and the upper bound on the window length.
The lab uses y to the power s in H because the window increment is y times z.
The pointwise estimate in route1129_523_pointwise_proved gives the analytic bound. -/
theorem p04_principal_521_uniform
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        ContinuousOn (fun y => W y - (z : ℂ) * H y)
          (Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
        ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)),
          ‖W y - (z : ℂ) * H y‖ ≤ C * z * y * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK⟩ := p04_521_pointwise_c4n7v2 hε hε8 v hc hDc
  set Kp : ℝ := max K 0 with hKpdef
  have hKp0 : 0 ≤ Kp := by rw [hKpdef]; exact le_max_right _ _
  obtain ⟨M, hM1, hM⟩ := p04_521_log_decay_c4n7v2 (ε := ε) hε (K := Kp) hKp0 A hA
  set C0 : ℝ := max (max (max M Kp) 1) (Real.exp 64) with hC0
  have hC0_nonneg : 0 ≤ C0 := by
    rw [hC0]
    exact le_trans (Real.exp_pos 64).le (le_max_right _ _)
  refine ⟨C0, hC0_nonneg, fun x hx q hq hqQ z hzl hzu => ?_⟩
  dsimp only
  have hx' : max (max (max M Kp) 1) (Real.exp 64) ≤ x := by simpa only [hC0] using hx
  have hxM : M ≤ x :=
    le_trans (le_trans (le_max_left M Kp) (le_max_left (max M Kp) 1))
      (le_trans (le_max_left (max (max M Kp) 1) (Real.exp 64)) hx')
  have hxKp : Kp ≤ x :=
    le_trans (le_trans (le_max_right M Kp) (le_max_left (max M Kp) 1))
      (le_trans (le_max_left (max (max M Kp) 1) (Real.exp 64)) hx')
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right (max M Kp) 1)
      (le_max_left (max (max M Kp) 1) (Real.exp 64))) hx'
  have hxexp : Real.exp 64 ≤ x := le_trans (le_max_right _ _) hx'
  have hx0 : 0 < x := by linarith [hx1]
  have hL64 : 64 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxexp
  have hL1 : 0 < Real.log x := by linarith
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hz0 : 0 ≤ z := by
    have hnum : 0 ≤ (q : ℝ) * sieveQ ε x :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hden : 0 ≤ 6 * x ^ (11 / 20 + ε) := by positivity
    exact le_trans (div_nonneg hnum hden) hzl
  refine ⟨?_, ?_⟩
  · obtain ⟨hWc, hHc⟩ := p04_521_continuity_c4n7v2 ε (fun x m => v / D x m) x q hz0
    have hsub : Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ⊆ Set.Ioi 0 := by
      intro y hy
      have hyle : x ^ (11 / 20 + ε) / 2 ≤ y := hy.1
      have h2 : 0 < x ^ (11 / 20 + ε) / 2 := by positivity
      show (0 : ℝ) < y
      linarith
    exact (hWc.sub (continuousOn_const.mul hHc)).mono hsub
  · intro y hy
    set Y : ℝ := x ^ (11 / 20 + ε) with hY
    set T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hT0
    have hKx : K ≤ x := le_trans (by rw [hKpdef]; exact le_max_left K 0) hxKp
    have hpt := hK x hKx q hq hqQ z hzl hzu
    have hptY := hpt y hy.1 hy.2
    rw [← hY, ← hT0] at hptY
    have hY0 : 0 < Y := by rw [hY]; exact hYpos
    have hKKp : K ≤ Kp := by rw [hKpdef]; exact le_max_left K 0
    have hstepK : K * T0 ^ 2 * Y * z ^ 2 ≤ Kp * T0 ^ 2 * Y * z ^ 2 := by
      have hnn : 0 ≤ T0 ^ 2 * Y * z ^ 2 := by positivity
      calc K * T0 ^ 2 * Y * z ^ 2 = K * (T0 ^ 2 * Y * z ^ 2) := by ring
        _ ≤ Kp * (T0 ^ 2 * Y * z ^ 2) := mul_le_mul_of_nonneg_right hKKp hnn
        _ = _ := by ring
    have hT02 : T0 ^ 2 = Real.exp (2 * Real.log x ^ (1 / 3 : ℝ)) := by
      rw [hT0, sq, ← Real.exp_add]
      congr 1
      ring
    have hdec := hM x hxM
    rw [← hT02, ← hY] at hdec
    have hzdec := p04_521_z_decay_c4n7v2 hε x hx1 q hq hqQ z hzl hzu
    have hzle : z ≤ 6 * Y ^ (-7 / 8 : ℝ) := by simpa only [hY] using hzdec
    have hb1 : Kp * T0 ^ 2 * Y * z ^ 2 ≤ 6 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z := by
      calc Kp * T0 ^ 2 * Y * z ^ 2 = (Kp * T0 ^ 2 * Y * z) * z := by ring
        _ ≤ (Kp * T0 ^ 2 * Y * z) * (6 * Y ^ (-7 / 8 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hzle (by positivity)
        _ = 6 * Kp * T0 ^ 2 * (Y * Y ^ (-7 / 8 : ℝ)) * z := by ring
        _ = 6 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z := by
            have hYp : Y * Y ^ (-7 / 8 : ℝ) = Y ^ (1 / 8 : ℝ) := by
              calc Y * Y ^ (-7 / 8 : ℝ) = Y ^ (1 : ℝ) * Y ^ (-7 / 8 : ℝ) := by
                    rw [Real.rpow_one]
                _ = Y ^ ((1 : ℝ) + (-7 / 8 : ℝ)) := by rw [← Real.rpow_add hY0]
                _ = Y ^ (1 / 8 : ℝ) := by norm_num
            rw [hYp]
    have hLApos : 0 < Real.log x ^ (-A) := Real.rpow_pos_of_pos hL1 _
    have hLcancel : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hL1]
      norm_num
    have hmuldec : 12 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z ≤ z * Y * Real.log x ^ (-A) := by
      have hnonneg : 0 ≤ Y ^ (1 / 8 : ℝ) * z * Real.log x ^ (-A) := by positivity
      have h := mul_le_mul_of_nonneg_right hdec hnonneg
      have hLHS : (12 * Kp * T0 ^ 2 * Real.log x ^ A) *
          (Y ^ (1 / 8 : ℝ) * z * Real.log x ^ (-A)) =
          12 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z := by
        calc (12 * Kp * T0 ^ 2 * Real.log x ^ A) *
              (Y ^ (1 / 8 : ℝ) * z * Real.log x ^ (-A))
            = 12 * Kp * T0 ^ 2 * (Real.log x ^ A * Real.log x ^ (-A)) *
                (Y ^ (1 / 8 : ℝ) * z) := by ring
          _ = 12 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z := by rw [hLcancel]; ring
      have hRHS : Y ^ (7 / 8 : ℝ) * (Y ^ (1 / 8 : ℝ) * z * Real.log x ^ (-A)) =
          z * Y * Real.log x ^ (-A) := by
        have hYmul : Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) = Y := by
          rw [← Real.rpow_add hY0,
            show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, Real.rpow_one]
        calc Y ^ (7 / 8 : ℝ) * (Y ^ (1 / 8 : ℝ) * z * Real.log x ^ (-A))
            = (Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ)) * z * Real.log x ^ (-A) := by ring
          _ = z * Y * Real.log x ^ (-A) := by rw [hYmul]; ring
      rw [hLHS, hRHS] at h
      exact h
    have hb2 : Kp * T0 ^ 2 * Y * z ^ 2 ≤ (1 / 2) * (z * Y * Real.log x ^ (-A)) := by
      calc Kp * T0 ^ 2 * Y * z ^ 2 ≤ 6 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z := hb1
        _ = (1 / 2) * (12 * Kp * T0 ^ 2 * Y ^ (1 / 8 : ℝ) * z) := by ring
        _ ≤ (1 / 2) * (z * Y * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_left hmuldec (by norm_num)
    have hC01 : (1 : ℝ) ≤ C0 := by
      rw [hC0]
      exact le_trans (le_max_right (max M Kp) 1) (le_max_left _ _)
    have hWy : Y / 2 ≤ y := by simpa only [hY] using hy.1
    have hypos : 0 < y := by linarith
    have hfinalstep : (1 / 2) * (z * Y * Real.log x ^ (-A)) ≤ C0 * z * y * Real.log x ^ (-A) := by
      have hzy0 : 0 ≤ z * y := mul_nonneg hz0 hypos.le
      have hmid : (1 / 2) * (z * Y) ≤ C0 * (z * y) := by
        have h1 : (1 / 2) * (z * Y) ≤ z * y := by
          have hhalf : (1 / 2) * Y ≤ y := by linarith
          calc (1 / 2) * (z * Y) = z * ((1 / 2) * Y) := by ring
            _ ≤ z * y := mul_le_mul_of_nonneg_left hhalf hz0
        have h2 : z * y ≤ C0 * (z * y) := by
          calc z * y = 1 * (z * y) := (one_mul _).symm
            _ ≤ C0 * (z * y) := mul_le_mul_of_nonneg_right hC01 hzy0
        linarith
      have hm := mul_le_mul_of_nonneg_right hmid hLApos.le
      calc (1 / 2) * (z * Y * Real.log x ^ (-A))
          = ((1 / 2) * (z * Y)) * Real.log x ^ (-A) := by ring
        _ ≤ (C0 * (z * y)) * Real.log x ^ (-A) := hm
        _ = C0 * z * y * Real.log x ^ (-A) := by ring
    exact le_trans hptY (le_trans hstepK (le_trans hb2 hfinalstep))

/-- P0069 page 52, display 5.23. Square and integrate the pointwise bound at half the exponent.
CONDITIONAL on `p04_principal_521_uniform`. -/
theorem p04_principal_523_from_521
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        let G : ℂ → ℂ := fun s =>
          ∑ m ∈ rightInterval ε x,
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
        let W : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
        let H : ℝ → ℂ := fun y =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
              G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
        IntervalIntegrable (fun y => ‖W y - z * H y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖W y - z * H y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨B, hB, hBound⟩ :=
    p04_principal_521_uniform hε hε8 v hc hDc (A / 2) (by positivity)
  let C := max (max B 4) (810 * B ^ 2)
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ z hz1 hz2
  have hBx : B ≤ x := (le_max_left B 4).trans ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right B 4).trans ((le_max_left _ _).trans hx)
  let Y := x ^ (11 / 20 + ε)
  let P := (q : ℝ) * sieveQ ε x
  let L := Real.log x ^ (-(A / 2))
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : 1 ≤ x := by linarith
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hz0 : 0 ≤ z := (div_nonneg hP (mul_nonneg (by norm_num) hY.le)).trans hz1
  have hzY : z * Y ≤ 6 * P := by
    simpa only [P, mul_assoc] using (le_div_iff₀ hY).mp hz2
  have hSquare : z ^ 2 * Y ^ 3 ≤ 36 * P ^ 2 * Y := by
    calc z ^ 2 * Y ^ 3 = (z * Y) ^ 2 * Y := by ring
      _ ≤ (6 * P) ^ 2 * Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hz0 hY.le) hzY 2) hY.le
      _ = 36 * P ^ 2 * Y := by ring
  have hLog : L ^ 2 = Real.log x ^ (-A) := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.log_nonneg hx1)]
    congr 1
    push_cast
    ring
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hIntegrate (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc (Y / 2) (3 * Y)))
      (hPt : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖F y‖ ≤ B * z * y * L) :
      IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) ∧
        ∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2 ≤ C * P ^ 2 * Y * Real.log x ^ (-A) := by
    have hI : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) :=
      ContinuousOn.intervalIntegrable_of_Icc hab (hF.norm.pow 2)
    refine ⟨hI, ?_⟩
    have hPt' : ∀ y ∈ Set.Icc (Y / 2) (3 * Y), ‖F y‖ ^ 2 ≤ (B * z * (3 * Y) * L) ^ 2 := by
      intro y hy
      have hMono := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hB hz0)) hL
      exact pow_le_pow_left₀ (norm_nonneg _) ((hPt y hy).trans hMono) 2
    have hI' := intervalIntegral.integral_mono_on hab hI
      (continuous_const.intervalIntegrable (Y / 2) (3 * Y)) hPt'
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI'
    calc
      _ ≤ (3 * Y - Y / 2) * (B * z * (3 * Y) * L) ^ 2 := hI'
      _ = (45 / 2) * B ^ 2 * L ^ 2 * (z ^ 2 * Y ^ 3) := by ring
      _ ≤ (45 / 2) * B ^ 2 * L ^ 2 * (36 * P ^ 2 * Y) :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = (810 * B ^ 2) * (P ^ 2 * Y * Real.log x ^ (-A)) := by rw [← hLog]; ring
      _ ≤ C * (P ^ 2 * Y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (mul_nonneg (sq_nonneg P) hY.le) (Real.rpow_nonneg (Real.log_nonneg hx1) _))
      _ = _ := by ring
  obtain ⟨hCont, hPt⟩ := hBound x hBx q hq hqQ z hz1 hz2
  exact hIntegrate _ hCont hPt

/-- P0069 page 52 and display 1.9. Assemble the exact principal window statement.
CONDITIONAL on `p04_principal_518_k922`, `p04_principal_521_uniform`, and `p04_principal_522_k922`. -/
theorem p04_principal_mean_square_linearized_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, h1⟩ := p04_principal_518_k922 hε hε8 v hc hDc hDLip A hA
  obtain ⟨C2, h2⟩ := p04_principal_523_from_521 (D := D) hε hε8 v hc hDc A hA
  obtain ⟨C3, h3⟩ := p04_principal_522_k922 hε hε8 v hc hDc hDLip hDpre A hA
  set K0 := max (max C1 C2) C3 with hK0
  set Kc := max K0 0 with hKc
  set X := max (max (max C1 C2) C3) 1 with hX
  refine ⟨max (9 * Kc) X, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  rcases max_le_iff.mp hx with ⟨hx9, hxX⟩
  have hxX' : max (max (max C1 C2) C3) 1 ≤ x := by simpa only [hX] using hxX
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxX'
  have hmax : max (max C1 C2) C3 ≤ x := le_trans (le_max_left _ _) hxX'
  have hxC1 : C1 ≤ x :=
    le_trans (le_trans (le_max_left C1 C2) (le_max_left _ _)) hmax
  have hxC2 : C2 ≤ x :=
    le_trans (le_trans (le_max_right C1 C2) (le_max_left _ _)) hmax
  have hxC3 : C3 ≤ x := le_trans (le_max_right _ _) hmax
  let G : ℂ → ℂ := fun s =>
    ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ s
  let W : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) *
          ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)
  let H : ℝ → ℂ := fun y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        G ((1 / 2 : ℂ) + (t : ℂ) * I) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  obtain ⟨hint1, hb1⟩ := h1 x hxC1 q hq hqQ z hz1 hz2
  obtain ⟨hint2, hb2⟩ := h2 x hxC2 q hq hqQ z hz1 hz2
  obtain ⟨hint3, hb3⟩ := h3 x hxC3 q hq hqQ z hz1 hz2
  set Y := x ^ (11 / 20 + ε) with hY
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hY0 : 0 ≤ Y := hYpos.le
  have hab : Y / 2 ≤ 3 * Y := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hqQ0 : 0 ≤ (q : ℝ) * sieveQ ε x := by
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hQ0 : 0 ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    positivity
  set R0 : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) with hR0def
  have hR0 : 0 ≤ R0 := by
    rw [hR0def]
    have h1' : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    positivity
  let Csum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let Msum : ℝ → ℂ := fun y =>
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)
  let f1 : ℝ → ℝ := fun y => ‖Csum y - W y‖ ^ 2
  let f2 : ℝ → ℝ := fun y => ‖W y - z * H y‖ ^ 2
  let f3 : ℝ → ℝ := fun y => ‖z * H y - Msum y‖ ^ 2
  have hint1f : IntervalIntegrable f1 volume (Y / 2) (3 * Y) := by
    simpa only [f1, Csum, W, Y, G] using hint1
  have hint2f : IntervalIntegrable f2 volume (Y / 2) (3 * Y) := by
    simpa only [f2, W, H, Y, G] using hint2
  have hint3f : IntervalIntegrable f3 volume (Y / 2) (3 * Y) := by
    simpa only [f3, H, Msum, Y, G] using hint3
  have hb1R : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ C1 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f1 y
        ≤ C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f1, Csum, W, Y, G] using hb1
      _ = C1 * R0 := by rw [hR0def]; ring
  have hb2R : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ C2 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f2 y
        ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f2, W, H, Y, G] using hb2
      _ = C2 * R0 := by rw [hR0def]; ring
  have hb3R : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ C3 * R0 := by
    calc ∫ y in (Y / 2)..(3 * Y), f3 y
        ≤ C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
          simpa only [f3, H, Msum, Y, G] using hb3
      _ = C3 * R0 := by rw [hR0def]; ring
  have hsum_eq : ∀ y : ℝ,
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))) =
      Csum y - Msum y := by
    intro y
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by simp [Thm2.delta]
    simp only [Csum, Msum, hd, one_mul, Finset.sum_sub_distrib, Complex.ofReal_div]
  have hpt : ∀ y : ℝ,
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
              Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        3 * (f1 y + f2 y + f3 y) := by
    intro y
    rw [hsum_eq y]
    have he : Csum y - Msum y = (Csum y - W y) + (W y - z * H y) + (z * H y - Msum y) := by
      ring
    have hn := norm_add₃_le (a := Csum y - W y) (b := W y - z * H y) (c := z * H y - Msum y)
    rw [← he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    dsimp [f1, f2, f3]
    nlinarith [sq_nonneg (‖Csum y - W y‖ - ‖W y - z * H y‖),
      sq_nonneg (‖W y - z * H y‖ - ‖z * H y - Msum y‖),
      sq_nonneg (‖Csum y - W y‖ - ‖z * H y - Msum y‖)]
  let LHS : ℝ → ℝ := fun y =>
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have hRint : IntervalIntegrable (fun y => 3 * (f1 y + f2 y + f3 y)) volume (Y / 2) (3 * Y) :=
    (((hint1f.add hint2f).add hint3f).const_mul 3)
  have hint_main : ∫ y in (Y / 2)..(3 * Y), LHS y ≤
      3 * (∫ y in (Y / 2)..(3 * Y), f1 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f2 y) +
        3 * (∫ y in (Y / 2)..(3 * Y), f3 y) := by
    have hintL : IntervalIntegrable LHS volume (Y / 2) (3 * Y) := by
      dsimp [LHS]
      exact Task308.window_sum_sq_intervalIntegrable (rightInterval ε x) _ z (Y / 2) (3 * Y)
    have hmono := intervalIntegral.integral_mono_on hab hintL hRint (fun y _ => hpt y)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint1f.add hint2f) hint3f,
      intervalIntegral.integral_add hint1f hint2f] at hmono
    linarith
  have hC1K : C1 ≤ Kc := by
    have h1' : C1 ≤ K0 := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h1' (le_max_left _ _)
  have hC2K : C2 ≤ Kc := by
    have h2' : C2 ≤ K0 := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hKc]; exact le_trans h2' (le_max_left _ _)
  have hC3K : C3 ≤ Kc := by
    have h3' : C3 ≤ K0 := le_max_right _ _
    rw [hKc]; exact le_trans h3' (le_max_left _ _)
  have hb1K : ∫ y in (Y / 2)..(3 * Y), f1 y ≤ Kc * R0 :=
    le_trans hb1R (mul_le_mul_of_nonneg_right hC1K hR0)
  have hb2K : ∫ y in (Y / 2)..(3 * Y), f2 y ≤ Kc * R0 :=
    le_trans hb2R (mul_le_mul_of_nonneg_right hC2K hR0)
  have hb3K : ∫ y in (Y / 2)..(3 * Y), f3 y ≤ Kc * R0 :=
    le_trans hb3R (mul_le_mul_of_nonneg_right hC3K hR0)
  have h3_1 : 0 ≤ (3 : ℝ) := by norm_num
  have s1 := mul_le_mul_of_nonneg_left hb1K h3_1
  have s2 := mul_le_mul_of_nonneg_left hb2K h3_1
  have s3 := mul_le_mul_of_nonneg_left hb3K h3_1
  have hmainR : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ (9 * Kc) * R0 := by
    nlinarith [hint_main, s1, s2, s3]
  have hfinal : (9 * Kc) ≤ max (9 * Kc) X := le_max_left _ _
  have hmainC : ∫ y in (Y / 2)..(3 * Y), LHS y ≤ max (9 * Kc) X * R0 :=
    le_trans hmainR (mul_le_mul_of_nonneg_right hfinal hR0)
  have hstep1 : (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
            Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) = ∫ y in (Y / 2)..(3 * Y), LHS y := by
    simp only [LHS, Y]
  have heq : max (9 * Kc) X * R0 =
      max (9 * Kc) X * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
        Real.log x ^ (-A) := by
    rw [hR0def, hY]; ring
  rw [hstep1, ← heq]
  exact hmainC

end LeanLab.BHP1997.DecompC165d

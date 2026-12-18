/-
P0069 page 43, display 5.1. The integrability, kernel cut and
height tail for a finite prefix polynomial.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Count
import LeanLab.BHP1997.HybridWindow605

namespace LeanLab.BHP1997.Fable1129EM0Cut
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count
open scoped BigOperators FourierTransform
open MeasureTheory

/-- The integrand of display 5.1 of page 43 over any finite set of positive integers is
integrable on the whole line: it is continuous and at most `(Σ |c m|)^2 / (k^2 + t^2)`.
PROVED. -/
theorem prefix_integrable (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (k ^ 2 + t ^ 2)) := by
  have hcont := prefix_cont s hs q χ c hk
  have hmin : 0 < min 1 (k ^ 2) := lt_min one_pos (pow_pos hk 2)
  refine Integrable.mono' (g := fun t : ℝ => (∑ m ∈ s, |c m|) ^ 2 / min 1 (k ^ 2) *
    (1 + t ^ 2)⁻¹) (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hM0 : 0 ≤ ∑ m ∈ s, |c m| := Finset.sum_nonneg (fun m _ => abs_nonneg _)
  have hP : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ ∑ m ∈ s, |c m| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm0 : 0 < m := Nat.pos_of_ne_zero (hs m hm)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hpow : ‖(m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hm0]
      congr 1
      simp
    have hge : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    rw [norm_div, norm_mul, hpow, Complex.norm_real, Real.norm_eq_abs]
    have hχ : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    rw [div_le_iff₀ (by linarith)]
    calc |c m| * ‖χ (m : ZMod q)‖ ≤ |c m| * 1 :=
          mul_le_mul_of_nonneg_left hχ (abs_nonneg _)
      _ ≤ |c m| * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have hP2 : ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ (∑ m ∈ s, |c m|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hP 2
  have hd : 0 < k ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg t)
  have h1t : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)
  have hden : min 1 (k ^ 2) * (1 + t ^ 2) ≤ k ^ 2 + t ^ 2 := by
    have ha : min 1 (k ^ 2) ≤ 1 := min_le_left _ _
    have hb : min 1 (k ^ 2) ≤ k ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg t]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le),
    div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (1 + t ^ 2) (min 1 (k ^ 2)),
    div_le_div_iff₀ hd (mul_pos hmin h1t)]
  calc ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2))
      ≤ (∑ m ∈ s, |c m|) ^ 2 * (min 1 (k ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_right hP2 (mul_pos hmin h1t).le
    _ ≤ (∑ m ∈ s, |c m|) ^ 2 * (k ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left hden (sq_nonneg _)

end LeanLab.BHP1997.Fable1129EM0Cut

namespace LeanLab.BHP1997.Fable1129EM0FullTail
open Classical Complex
open LeanLab.BHP1997.Fable1129EM0Cut
open scoped BigOperators
open MeasureTheory

/-- One dyadic step of the tail: for a continuous `f ≥ 0`, the integral of `f / (T^2 + t^2)`
over `U < |t| ≤ 2U` is at most `U^(-2)` times the integral of f over `[-2U, 2U]`. -/
theorem dyadic_step {f : ℝ → ℝ} (hfc : Continuous f) (hf : ∀ t, 0 ≤ f t) {T U : ℝ}
    (hT : 0 < T) (hU : 0 < U) :
    (∫ t in (-(2 * U))..(2 * U), f t / (T ^ 2 + t ^ 2)) -
        (∫ t in (-U)..U, f t / (T ^ 2 + t ^ 2)) ≤
      1 / U ^ 2 * ∫ t in (-(2 * U))..(2 * U), f t := by
  have hgc : Continuous (fun t : ℝ => f t / (T ^ 2 + t ^ 2)) :=
    hfc.div ((continuous_const.pow 2).add (continuous_id.pow 2))
      (fun t => (add_pos_of_pos_of_nonneg (pow_pos hT 2) (sq_nonneg t)).ne')
  have hhc : Continuous (fun t : ℝ => 1 / U ^ 2 * f t) := continuous_const.mul hfc
  have ig : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => f t / (T ^ 2 + t ^ 2)) volume a b :=
    fun a b => hgc.intervalIntegrable a b
  have iff : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hfc.intervalIntegrable a b
  have ih : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => 1 / U ^ 2 * f t) volume a b :=
    fun a b => hhc.intervalIntegrable a b
  have e1 : (∫ t in (-(2 * U))..(2 * U), f t / (T ^ 2 + t ^ 2)) =
      (∫ t in (-(2 * U))..(-U), f t / (T ^ 2 + t ^ 2)) +
      (∫ t in (-U)..U, f t / (T ^ 2 + t ^ 2)) + ∫ t in U..(2 * U), f t / (T ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _),
      intervalIntegral.integral_add_adjacent_intervals (ig _ _) (ig _ _)]
  have e2 : (∫ t in (-(2 * U))..(2 * U), f t) =
      (∫ t in (-(2 * U))..(-U), f t) + (∫ t in (-U)..U, f t) + ∫ t in U..(2 * U), f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (iff _ _) (iff _ _),
      intervalIntegral.integral_add_adjacent_intervals (iff _ _) (iff _ _)]
  have hpt : ∀ t : ℝ, U ^ 2 ≤ t ^ 2 → f t / (T ^ 2 + t ^ 2) ≤ 1 / U ^ 2 * f t := by
    intro t ht
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (hf t) (pow_pos hU 2) (by nlinarith [sq_nonneg T])
  have m1 : (∫ t in (-(2 * U))..(-U), f t / (T ^ 2 + t ^ 2)) ≤
      1 / U ^ 2 * ∫ t in (-(2 * U))..(-U), f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (ig _ _) (ih _ _)
      (fun t ht => hpt t (by nlinarith [ht.1, ht.2]))
  have m2 : (∫ t in U..(2 * U), f t / (T ^ 2 + t ^ 2)) ≤
      1 / U ^ 2 * ∫ t in U..(2 * U), f t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (ig _ _) (ih _ _)
      (fun t ht => hpt t (by nlinarith [ht.1, ht.2]))
  have m3 : 0 ≤ 1 / U ^ 2 * ∫ t in (-U)..U, f t :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun t _ => hf t))
  rw [e1, e2, mul_add, mul_add]
  linarith

/-- The dyadic tail sum in abstract form: a finite family of continuous `f i ≥ 0` whose mean
squares up to every height `U ≥ 1` total at most `α U + β` has whole line weighted tail beyond
`Y ≥ 1` at most `4 α / Y + 2 β / Y^2`. -/
theorem tail_abstract {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i t, 0 ≤ f i t) {T Y α β : ℝ} (hT : 0 < T) (hY : 1 ≤ Y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hint : ∀ i, Integrable (fun t : ℝ => f i t / (T ^ 2 + t ^ 2)))
    (H : ∀ U : ℝ, 1 ≤ U → ∑ i, ∫ t in (-U)..U, f i t ≤ α * U + β) :
    ∑ i, ((∫ t : ℝ, f i t / (T ^ 2 + t ^ 2)) - ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2)) ≤
      4 * α / Y + 2 * β / Y ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hfin : ∀ K : ℕ, ∑ i, ((∫ t in (-(2 ^ K * Y))..(2 ^ K * Y), f i t / (T ^ 2 + t ^ 2)) -
      ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2)) ≤
      (4 * α / Y + 2 * β / Y ^ 2) * (1 - (1 / 2) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hU : 0 < 2 ^ K * Y := by positivity
      have hU1 : 1 ≤ 2 * (2 ^ K * Y) := by
        have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      have hstep := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
        dyadic_step (hfc i) (hf i) hT hU)
      rw [← Finset.mul_sum] at hstep
      have hH := mul_le_mul_of_nonneg_left (H _ hU1) (by positivity : 0 ≤ 1 / (2 ^ K * Y) ^ 2)
      have hK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      have hbd : 1 / (2 ^ K * Y) ^ 2 * (α * (2 * (2 ^ K * Y)) + β) ≤
          (4 * α / Y + 2 * β / Y ^ 2) * ((1 / 2) ^ K - (1 / 2) ^ (K + 1)) := by
        have e : 1 / (2 ^ K * Y) ^ 2 * (α * (2 * (2 ^ K * Y)) + β) =
            2 * α / (2 ^ K * Y) + β / ((2 ^ K) ^ 2 * Y ^ 2) := by
          field_simp
        have e' : (4 * α / Y + 2 * β / Y ^ 2) * ((1 / 2 : ℝ) ^ K - (1 / 2) ^ (K + 1)) =
            2 * α / (2 ^ K * Y) + β / (2 ^ K * Y ^ 2) := by
          have hh : (1 / 2 : ℝ) ^ K = (2 ^ K)⁻¹ := by rw [one_div, inv_pow]
          have key : ∀ w : ℝ, 0 < w → (4 * α / Y + 2 * β / Y ^ 2) * (w⁻¹ - w⁻¹ * (1 / 2)) =
              2 * α / (w * Y) + β / (w * Y ^ 2) := by
            intro w hw
            field_simp
            ring
          rw [pow_succ (1 / 2 : ℝ) K, hh]
          exact key _ (by positivity)
        rw [e, e']
        have : β / ((2 ^ K) ^ 2 * Y ^ 2) ≤ β / (2 ^ K * Y ^ 2) :=
          div_le_div_of_nonneg_left hβ (by positivity)
            (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        linarith
      have hsplit : ∑ i, ((∫ t in (-(2 ^ (K + 1) * Y))..(2 ^ (K + 1) * Y),
            f i t / (T ^ 2 + t ^ 2)) - ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2)) =
          ∑ i, ((∫ t in (-(2 ^ K * Y))..(2 ^ K * Y), f i t / (T ^ 2 + t ^ 2)) -
            ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2)) +
          ∑ i, ((∫ t in (-(2 * (2 ^ K * Y)))..(2 * (2 ^ K * Y)), f i t / (T ^ 2 + t ^ 2)) -
            ∫ t in (-(2 ^ K * Y))..(2 ^ K * Y), f i t / (T ^ 2 + t ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show (2 : ℝ) ^ (K + 1) * Y = 2 * (2 ^ K * Y) by ring]
        ring
      rw [hsplit]
      linarith
  have hlim : Filter.Tendsto (fun K : ℕ => ∑ i,
      ((∫ t in (-(2 ^ K * Y))..(2 ^ K * Y), f i t / (T ^ 2 + t ^ 2)) -
      ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2))) Filter.atTop
      (nhds (∑ i, ((∫ t : ℝ, f i t / (T ^ 2 + t ^ 2)) -
        ∫ t in (-Y)..Y, f i t / (T ^ 2 + t ^ 2)))) := by
    refine tendsto_finsetSum _ (fun i _ => Filter.Tendsto.sub_const ?_ _)
    have hpow : Filter.Tendsto (fun K : ℕ => (2 : ℝ) ^ K * Y) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hY0 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact intervalIntegral_tendsto_integral (hint i)
      (Filter.tendsto_neg_atTop_atBot.comp hpow) hpow
  refine le_of_tendsto' hlim (fun K => (hfin K).trans ?_)
  have h0 : 0 ≤ 4 * α / Y + 2 * β / Y ^ 2 := by positivity
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
  nlinarith

/-- For a positive integer m, `m^(1/2+it) = sqrt m · exp(i t log m)`. -/
theorem natCast_cpow_half_add (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      (Real.sqrt m : ℂ) * Complex.exp (((Real.log m * t : ℝ) : ℂ) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Complex.cpow_add _ _ hm0]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg m)]
    push_cast
    rfl
  · rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.natCast_log]
    congr 1
    push_cast
    ring

/-- The square mean value input: Gallagher 1970 Theorem 2 in the proved explicit form
`Decomp513a.fixed_modulus_hybrid_mean_value`, for real coefficients bounded by B on a set of
integers in `(N, 2N]` with the weight `m^(-1/2)`: the total over all characters up to height
`U ≥ 1` is at most `4 π^3 B^2 q U + 4 π^3 B^2 N`. -/
theorem hybrid_on_window (q : ℕ) (hq : 1 ≤ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B : ℝ} (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B)
    {U : ℝ} (hU : 1 ≤ U) :
    ∑ χ : DirichletCharacter ℂ q, ∫ t in (-U)..U, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      4 * Real.pi ^ 3 * B ^ 2 * q * U + 4 * Real.pi ^ 3 * B ^ 2 * N := by
  have : NeZero q := ⟨by omega⟩
  have hN0 : 0 < N := by linarith
  have hspos : ∀ m ∈ s, 0 < m := by
    intro m hm
    have h1 := (hs m hm).1
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  set a : ℕ → ℂ := fun n => if n ∈ s then ((c n / Real.sqrt n : ℝ) : ℂ) else 0 with ha
  set M : ℕ := ⌊2 * N⌋₊ with hM
  have hsub : s ⊆ Finset.Icc 1 M := by
    intro m hm
    rw [Finset.mem_Icc]
    exact ⟨hspos m hm, Nat.le_floor (hs m hm).2⟩
  have hpoly : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        Gallagher605.characterPolynomial χ a M t := by
    intro χ t
    unfold Gallagher605.characterPolynomial
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [ha, hn])]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm0 := hspos m hm
    have hsq : (Real.sqrt m : ℂ) ≠ 0 := by
      have : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm0)).ne'
      exact_mod_cast this
    rw [natCast_cpow_half_add m hm0 t, ha]
    simp only [hm, if_true]
    rw [neg_mul, Complex.exp_neg]
    push_cast
    field_simp
  have hmv := Decomp513a.fixed_modulus_hybrid_mean_value q M a hU
  have hL : ∑ χ : DirichletCharacter ℂ q, ∫ t in (-U)..U, ‖∑ m ∈ s, (c m : ℂ) *
      χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-U)..U, ‖Gallagher605.characterPolynomial χ a M t‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    congr 1
    funext t
    rw [hpoly χ t]
  rw [hL]
  refine hmv.trans ?_
  have hcard : (s.card : ℝ) ≤ 2 * N := by
    have hsub2 : s ⊆ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := by
      intro m hm
      rw [Finset.mem_Ioc]
      exact ⟨(Nat.floor_lt hN0.le).mpr (hs m hm).1, Nat.le_floor (hs m hm).2⟩
    have h1 := Finset.card_le_card hsub2
    rw [Nat.card_Ioc] at h1
    have hfl : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
    have h2 : (s.card : ℝ) ≤ ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hfl] at h2
    have h3 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have h4 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    linarith
  have hU0 : 0 < U := by linarith
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hterm : ∀ n ∈ s, ((q : ℝ) * U + n) * ‖a n‖ ^ 2 ≤ B ^ 2 * (q * U / N + 1) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hspos n hn
    have hnN := (hs n hn).1
    have hnorm : ‖a n‖ ^ 2 = c n ^ 2 / n := by
      simp only [ha, hn, if_true]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn0.le]
    have hc2 : c n ^ 2 ≤ B ^ 2 := by
      have := hc n hn
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [hnorm]
    have e : ((q : ℝ) * U + n) * (c n ^ 2 / n) = c n ^ 2 * (q * U / n + 1) := by
      field_simp
    rw [e]
    have h5 : (q : ℝ) * U / n ≤ q * U / N :=
      div_le_div_of_nonneg_left (by positivity) hN0 hnN.le
    exact mul_le_mul hc2 (by linarith) (by positivity) (sq_nonneg _)
  have hsum : ∑ n ∈ Finset.Icc 1 M, ((q : ℝ) * U + n) * ‖a n‖ ^ 2 ≤
      B ^ 2 * (2 * q * U + 2 * N) := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [ha, hn])]
    calc ∑ n ∈ s, ((q : ℝ) * U + n) * ‖a n‖ ^ 2 ≤ ∑ _n ∈ s, B ^ 2 * (q * U / N + 1) :=
          Finset.sum_le_sum hterm
      _ = s.card * (B ^ 2 * (q * U / N + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * N) * (B ^ 2 * (q * U / N + 1)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = B ^ 2 * (2 * q * U + 2 * N) := by field_simp
  have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * Real.pi ^ 3)
  linarith

/-- `Fable1129EM0Cut.leaf_full_tail` PROVED: the tail of display 5.1 of page 43 beyond height
Y for the full polynomial, summed over any set of characters mod q, is at most
`16 π^3 B^2 (q / Y + N / Y^2)`. Gallagher 1970 Theorem 2 and a dyadic sum over heights. -/
theorem leaf_full_tail_closed (q : ℕ) (hq : 1 ≤ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T Y : ℝ} (hN : 1 ≤ N) (hY : 1 ≤ Y) (hB : 0 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B)
    (S : Finset (DirichletCharacter ℂ q)) :
    ∑ χ ∈ S, ((∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) -
      ∫ t in (-Y)..Y, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      16 * Real.pi ^ 3 * B ^ 2 * (q / Y + N / Y ^ 2) := by
  have hs0 : ∀ m ∈ s, m ≠ 0 := by
    intro m hm h
    have h1 := (hs m hm).1
    rw [h] at h1
    simp at h1
    linarith
  have hY0 : 0 < Y := by linarith
  have hπ := Real.pi_pos
  have hfc : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ =>
      ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
    intro χ
    have h1 : Continuous (fun t : ℝ => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((1 : ℝ) ^ 2 + t ^ 2) *
        ((1 : ℝ) ^ 2 + t ^ 2)) :=
      (Fable1129EM0Count.prefix_cont s hs0 q χ c one_pos).mul
        ((continuous_const.pow 2).add (continuous_id.pow 2))
    refine h1.congr (fun t => ?_)
    have : (1 : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
    exact div_mul_cancel₀ _ this
  have hall := tail_abstract (ι := DirichletCharacter ℂ q)
    (fun χ t => ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) hfc (fun _ _ => sq_nonneg _) hT hY
    (by positivity : 0 ≤ 4 * Real.pi ^ 3 * B ^ 2 * q)
    (by positivity : 0 ≤ 4 * Real.pi ^ 3 * B ^ 2 * N)
    (fun χ => prefix_integrable s hs0 q χ c hT)
    (fun U hU => hybrid_on_window q hq c s hN hB hs hc hU)
  have hnn : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), χ ∉ S →
      0 ≤ (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) -
      ∫ t in (-Y)..Y, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    intro χ _ _
    rw [sub_nonneg, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral (prefix_integrable s hs0 q χ c hT)
      (Filter.Eventually.of_forall fun t =>
        div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) hnn).trans
    (hall.trans ?_)
  have e : 4 * (4 * Real.pi ^ 3 * B ^ 2 * q) / Y + 2 * (4 * Real.pi ^ 3 * B ^ 2 * N) / Y ^ 2 =
      16 * Real.pi ^ 3 * B ^ 2 * (q / Y) + 8 * Real.pi ^ 3 * B ^ 2 * (N / Y ^ 2) := by
    field_simp
    ring
  rw [e, mul_add]
  have : 0 ≤ Real.pi ^ 3 * B ^ 2 * (N / Y ^ 2) := by positivity
  linarith

end LeanLab.BHP1997.Fable1129EM0FullTail

namespace LeanLab.BHP1997.Fable1129EM0KernelCut
open Classical Complex
open scoped BigOperators

/-- The kernel of the Cauchy weight on positive integers in closed form:
`exp(-T |log m - log n|) = min(m, n)^(2T) / (m^T n^T)`. Standard. PROVED. -/
theorem kernel_eq (T : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Real.exp (-T * |Real.log m - Real.log n|) =
      ((min m n : ℕ) : ℝ) ^ (2 * T) /
        (Real.exp (T * Real.log m) * Real.exp (T * Real.log n)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [eq_div_iff (by positivity), ← Real.exp_add, ← Real.exp_add]
  rcases le_total m n with h | h
  · have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast h)
    rw [min_eq_left h, Real.rpow_def_of_pos hm0, abs_of_nonpos (by linarith)]
    congr 1
    ring
  · have hl : Real.log n ≤ Real.log m := Real.log_le_log hn0 (by exact_mod_cast h)
    rw [min_eq_right h, Real.rpow_def_of_pos hn0, abs_of_nonneg (by linarith)]
    congr 1
    ring

/-- The kernel `exp(-T |log m - log n|)` on positive integers is positive semidefinite. Standard,
the Fourier transform of the Cauchy density; proved here by the elementary decomposition
`min(m, n)^(2T) = Σ_{j < min(m, n)} ((j+1)^(2T) - j^(2T))`. PROVED. -/
theorem kernel_psd (A : Finset ℕ) (hA : ∀ m ∈ A, m ≠ 0) (b : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ ∑ m ∈ A, ∑ n ∈ A, b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ j, w j = ((j + 1 : ℕ) : ℝ) ^ (2 * T) - (j : ℝ) ^ (2 * T) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, ∀ j m, g j m =
      if j < m then b m / Real.exp (T * Real.log m) else 0 := ⟨_, fun _ _ => rfl⟩
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    rw [hw]
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.le_succ j) (by positivity))
  have hM : ∀ m ∈ A, m ≤ A.sup id := fun m hm => Finset.le_sup (f := id) hm
  have key : ∀ m ∈ A, ∀ n ∈ A, ∑ j ∈ Finset.range (A.sup id), w j * (g j m * g j n) =
      b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
    intro m hm n hn
    have hsub : Finset.range (min m n) ⊆ Finset.range (A.sup id) :=
      Finset.range_subset_range.mpr ((min_le_left m n).trans (hM m hm))
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      have hj' : ¬ j < min m n := by simpa using hj
      rw [hg, hg]
      by_cases h1 : j < m
      · have h2 : ¬ j < n := fun h2 => hj' (lt_min h1 h2)
        simp [h2]
      · simp [h1])]
    have e1 : ∀ j ∈ Finset.range (min m n), w j * (g j m * g j n) =
        w j * (b m / Real.exp (T * Real.log m) * (b n / Real.exp (T * Real.log n))) := by
      intro j hj
      have hj' : j < min m n := Finset.mem_range.mp hj
      have ha := lt_of_lt_of_le hj' (min_le_left m n)
      have hb := lt_of_lt_of_le hj' (min_le_right m n)
      rw [hg, hg]
      simp [ha, hb]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_mul]
    have e2 : ∑ j ∈ Finset.range (min m n), w j = ((min m n : ℕ) : ℝ) ^ (2 * T) := by
      have := Finset.sum_range_sub (fun j : ℕ => (j : ℝ) ^ (2 * T)) (min m n)
      simp only [Nat.cast_zero] at this
      rw [Real.zero_rpow (by positivity), sub_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun j _ => hw j)
    rw [e2, kernel_eq T (hA m hm) (hA n hn)]
    field_simp
  calc (0 : ℝ) ≤ ∑ j ∈ Finset.range (A.sup id), w j * (∑ m ∈ A, g j m) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _))
    _ = ∑ m ∈ A, ∑ n ∈ A, b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n hn => key m hm n hn

/-- A sum of powers of `r` in `[0, 1)` over distinct exponents is at most `1 / (1 - r)`.
The geometric series. PROVED. -/
theorem geo_inj (A : Finset ℕ) (φ : ℕ → ℕ) (hφ : ∀ a ∈ A, ∀ b ∈ A, φ a = φ b → a = b)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∑ a ∈ A, r ^ φ a ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_image (f := fun k => r ^ k) hφ, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun k _ => pow_nonneg h0 k)

/-- For integers `m < n` in `(N, 2N]` the kernel is at most `exp(-T / (2N))^(n - m)`, by
`log n - log m ≥ 1 - m / n ≥ (n - m) / (2N)`. PROVED. -/
theorem kernel_le_pow {N T : ℝ} (hN : 0 < N) (hT : 0 < T) {m n : ℕ} (hmn : m < n)
    (hm : N < (m : ℝ)) (hn : (n : ℝ) ≤ 2 * N) :
    Real.exp (-T * |Real.log m - Real.log n|) ≤ Real.exp (-(T / (2 * N))) ^ (n - m) := by
  have hm0 : (0 : ℝ) < m := hN.trans hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < n := hm0.trans hmn'
  have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 hmn'.le
  have h1 : Real.log m - Real.log n ≤ (m : ℝ) / n - 1 := by
    rw [← Real.log_div hm0.ne' hn0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
  have h2 : ((n : ℝ) - m) / (2 * N) ≤ 1 - (m : ℝ) / n := by
    have : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) hn0 hn
  have h3 : ((n : ℝ) - m) / (2 * N) ≤ Real.log n - Real.log m := by linarith
  rw [← Real.exp_nat_mul, abs_of_nonpos (by linarith), Nat.cast_sub hmn.le]
  apply Real.exp_le_exp.mpr
  have h4 := mul_le_mul_of_nonneg_left h3 hT.le
  have e : T * (((n : ℝ) - m) / (2 * N)) = ((n : ℝ) - m) * (T / (2 * N)) := by ring
  rw [e] at h4
  linarith

/-- `Fable1129EM0Cut.leaf_kernel_cut`, the cost of a sharp cut on the physical side, a lab step
under display 5.1 of page 43 of P0069 Baker Harman Pintz 1997. PROVED. -/
theorem leaf_kernel_cut_closed (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B) (i : ℕ) :
    (∑ m ∈ s.filter (fun m => m ≤ i), ∑ n ∈ s.filter (fun m => m ≤ i),
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) ≤
      (∑ m ∈ s, ∑ n ∈ s,
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) +
      T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℝ, ∀ m n, f m n =
      c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) := ⟨_, fun _ _ => rfl⟩
  simp only [← hf]
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = s.filter (fun m => m ≤ i) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = s.filter (fun m => ¬ m ≤ i) := ⟨_, rfl⟩
  rw [← hP]
  have hPm : ∀ m ∈ P, m ∈ s ∧ m ≤ i := fun m hm => by
    rw [hP] at hm; exact Finset.mem_filter.mp hm
  have hQm : ∀ m ∈ Q, m ∈ s ∧ i < m := fun m hm => by
    rw [hQ] at hm; exact ⟨(Finset.mem_filter.mp hm).1, not_le.mp (Finset.mem_filter.mp hm).2⟩
  have split : ∀ G : ℕ → ℝ, ∑ m ∈ s, G m = ∑ m ∈ P, G m + ∑ m ∈ Q, G m := fun G => by
    rw [hP, hQ]; exact (Finset.sum_filter_add_sum_filter_not s _ G).symm
  have h1 : ∀ A : Finset ℕ, ∑ m ∈ A, ∑ n ∈ s, f m n =
      ∑ m ∈ A, ∑ n ∈ P, f m n + ∑ m ∈ A, ∑ n ∈ Q, f m n := fun A => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => split (f m)
  rw [split (fun m => ∑ n ∈ s, f m n), h1 P, h1 Q]
  have hpos : ∀ m ∈ s, (0 : ℝ) < m := fun m hm => hN.trans (hs m hm).1
  have hQ0 : ∀ m ∈ Q, m ≠ 0 := fun m hm h => by
    have := hpos m (hQm m hm).1
    rw [h] at this
    simp at this
  -- the suffix form is not negative
  have hQQ : 0 ≤ ∑ m ∈ Q, ∑ n ∈ Q, f m n := by
    have e : ∀ m n, f m n =
        (c m * (χ (m : ZMod q)).re / Real.sqrt m) * (c n * (χ (n : ZMod q)).re / Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) +
        (c m * (χ (m : ZMod q)).im / Real.sqrt m) * (c n * (χ (n : ZMod q)).im / Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) := by
      intro m n
      rw [hf]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [e, Finset.sum_add_distrib]
    exact add_nonneg (kernel_psd Q hQ0 _ hT) (kernel_psd Q hQ0 _ hT)
  -- pointwise bound of a term
  have hterm : ∀ a ∈ s, ∀ b ∈ s,
      |f a b| ≤ B * B * 1 / N * Real.exp (-T * |Real.log a - Real.log b|) := by
    intro a ha b hb
    have hsa : Real.sqrt N ≤ Real.sqrt a := Real.sqrt_le_sqrt (hs a ha).1.le
    have hsb : Real.sqrt N ≤ Real.sqrt b := Real.sqrt_le_sqrt (hs b hb).1.le
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hNab : N ≤ Real.sqrt a * Real.sqrt b := by
      calc N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN.le).symm
        _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul hsa hsb hsN.le (hsN.le.trans hsa)
    have hR : |(χ (a : ZMod q) * (starRingEnd ℂ) (χ (b : ZMod q))).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      have ha1 := DirichletCharacter.norm_le_one χ (a : ZMod q)
      have hb1 := DirichletCharacter.norm_le_one χ (b : ZMod q)
      nlinarith [norm_nonneg (χ (a : ZMod q)), norm_nonneg (χ (b : ZMod q))]
    rw [hf, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (hN.trans_le hNab),
      abs_of_pos (Real.exp_pos _)]
    have hnum : |c a| * |c b| * |(χ (a : ZMod q) * (starRingEnd ℂ) (χ (b : ZMod q))).re| ≤
        B * B * 1 := by
      have := hc a ha
      have := hc b hb
      gcongr
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) hnum hN hNab) (Real.exp_pos _).le
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-(T / (2 * N))) := ⟨_, rfl⟩
  have hx : 0 < T / (2 * N) := by positivity
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show -(T / (2 * N)) < 0 by linarith)
    rwa [Real.exp_zero, ← hr] at this
  have hK : 0 ≤ B * B * 1 / N := by positivity
  have hcross : ∀ a ∈ P, ∀ b ∈ Q,
      |f a b| ≤ B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) ∧
      |f b a| ≤ B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) := by
    intro a ha b hb
    obtain ⟨has, hai⟩ := hPm a ha
    obtain ⟨hbs, hbi⟩ := hQm b hb
    have hk := kernel_le_pow hN hT (lt_of_le_of_lt hai hbi) (hs a has).1 (hs b hbs).2
    rw [← hr] at hk
    have hpow : r ^ (i - a) * (r * r ^ (b - i - 1)) = r ^ (b - a) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hpow]
    refine ⟨(hterm a has b hbs).trans (mul_le_mul_of_nonneg_left hk hK), ?_⟩
    rw [abs_sub_comm] at hk
    exact (hterm b hbs a has).trans (mul_le_mul_of_nonneg_left hk hK)
  have hsum : ∑ a ∈ P, ∑ b ∈ Q, B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) =
      B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1))) := by
    rw [Finset.mul_sum (s := Q), Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hgP : ∑ a ∈ P, r ^ (i - a) ≤ (1 - r)⁻¹ :=
    geo_inj P (fun a => i - a) (fun a ha b hb h => by
      have := (hPm a ha).2
      have := (hPm b hb).2
      have h' : i - a = i - b := h
      omega) hr0.le hr1
  have hgQ : ∑ b ∈ Q, r ^ (b - i - 1) ≤ (1 - r)⁻¹ :=
    geo_inj Q (fun b => b - i - 1) (fun a ha b hb h => by
      have := (hQm a ha).2
      have := (hQm b hb).2
      have h' : a - i - 1 = b - i - 1 := h
      omega) hr0.le hr1
  have hgP0 : 0 ≤ ∑ a ∈ P, r ^ (i - a) := Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  have hgQ0 : 0 ≤ ∑ b ∈ Q, r ^ (b - i - 1) := Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  -- the two cross sums
  have hc1 : -(B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)))) ≤
      ∑ m ∈ P, ∑ n ∈ Q, f m n := by
    rw [← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    exact (neg_le_neg (hcross a ha b hb).1).trans (neg_abs_le _)
  have hc2 : -(B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)))) ≤
      ∑ m ∈ Q, ∑ n ∈ P, f m n := by
    rw [Finset.sum_comm, ← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    exact (neg_le_neg (hcross a ha b hb).2).trans (neg_abs_le _)
  -- the geometric bound
  have hrx : r ≤ 1 / (1 + T / (2 * N)) := by
    rw [hr, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (T / (2 * N))])
  have hy : (1 - r)⁻¹ ≤ (1 + T / (2 * N)) / (T / (2 * N)) := by
    have h : T / (2 * N) / (1 + T / (2 * N)) ≤ 1 - r := by
      have : T / (2 * N) / (1 + T / (2 * N)) = 1 - 1 / (1 + T / (2 * N)) := by
        field_simp
        ring
      linarith
    have := inv_anti₀ (by positivity) h
    rwa [inv_div] at this
  have hprod : (∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)) ≤
      (1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))) := by
    have hy0 : 0 ≤ (1 + T / (2 * N)) / (T / (2 * N)) := by positivity
    exact mul_le_mul (hgP.trans hy)
      (mul_le_mul hrx (hgQ.trans hy) hgQ0 (by positivity))
      (mul_nonneg hr0.le hgQ0) hy0
  have hKb := mul_le_mul_of_nonneg_left hprod hK
  have hfin : 2 * (B * B * 1 / N * ((1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))))) ≤
      T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) := by
    have e : T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) -
        2 * (B * B * 1 / N * ((1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))))) =
        B ^ 2 * (2 * (T - N) ^ 2 + 38 * N ^ 2) / (N * T ^ 2) := by
      have : (1 + T / (2 * N)) ≠ 0 := by positivity
      field_simp
      ring
    have : 0 ≤ B ^ 2 * (2 * (T - N) ^ 2 + 38 * N ^ 2) / (N * T ^ 2) := by positivity
    linarith
  linarith

end LeanLab.BHP1997.Fable1129EM0KernelCut

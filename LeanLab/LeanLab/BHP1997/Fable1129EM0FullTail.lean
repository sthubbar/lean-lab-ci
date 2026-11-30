/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-cutsize, layer 4, stacked on em0-cut layer 3.
PROOF of `Fable1129EM0Cut.leaf_full_tail`, the tail beyond height Y of the whole line weighted
mean square under display 5.1 of page 43 of P0069 Baker Harman Pintz 1997. The whole line is a
lab addition; the paper never leaves `[-Y, Y]`.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Cut
import LeanLab.BHP1997.HybridWindow605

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

example : type_of% @leaf_full_tail_closed = type_of% @leaf_full_tail := rfl

end LeanLab.BHP1997.Fable1129EM0FullTail

/-
P0069 page 11. Lower bounds for well spaced samples.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open scoped BigOperators

/-- P0069 page 11. A nonnegative lower bound throughout a height interval
of length R gives a well spaced set of at least R divided by two points. -/
theorem exists_well_spaced_sample_with_lower_bound {R M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, R ≤ t → t ≤ 2 * R → M / R ≤ f t) :
    ∃ S : Finset ℝ, (∀ t ∈ S, R ≤ t ∧ t ≤ 2 * R) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) ∧ M / 2 ≤ ∑ t ∈ S, f t := by
  let embed : ℕ ↪ ℝ := ⟨fun k => R + (k : ℝ), fun _ _ h => by
    exact_mod_cast add_left_cancel h⟩
  let S := (Finset.range ⌊R⌋₊).map embed
  have hR₀ : 0 < R := by linarith
  have hrange : ∀ t ∈ S, R ≤ t ∧ t ≤ 2 * R := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    have hkR : (k : ℝ) ≤ R := (Nat.cast_le.mpr (Finset.mem_range.mp hk).le).trans
      (Nat.floor_le hR₀.le)
    change R ≤ R + (k : ℝ) ∧ R + (k : ℝ) ≤ 2 * R
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨S, hrange, ?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp ht
    have hmn : m ≠ n := fun h => hst (congrArg embed h)
    have hdiff : embed m - embed n = (m : ℝ) - n := by
      change R + (m : ℝ) - (R + (n : ℝ)) = (m : ℝ) - n
      ring
    rw [hdiff]
    rcases lt_or_gt_of_ne hmn with h | h
    · have hm₁ : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith : (m : ℝ) - n ≤ 0)]
      linarith
    · have hn₁ : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - n)]
      linarith
  · have hcard : R / 2 ≤ (S.card : ℝ) := by
      simp only [S, Finset.card_map, Finset.card_range]
      linarith [Nat.lt_floor_add_one R]
    calc
      M / 2 = (R / 2) * (M / R) := by field_simp
      _ ≤ (S.card : ℝ) * (M / R) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hM hR₀.le)
      _ = ∑ _t ∈ S, M / R := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, f t :=
        Finset.sum_le_sum (fun t ht => hf t (hrange t ht).1 (hrange t ht).2)


open Filter

/-- P0069 page 11. A reciprocal height lower bound on a fixed proportion of
a height band prevents a squared logarithmic saving for every well-spaced set. -/
theorem sample_log_squared_saving_obstruction (F : ℝ → ℝ → ℝ) {D : ℝ} (hD : 0 < D)
    (hpoint : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t →
      t ≤ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
      x ^ (1 / 2 : ℝ) / (D * Real.log x * t) ≤ F x t) :
    ∀ C X : ℝ, ∃ x : ℝ, X ≤ x ∧ ∃ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ)) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) ∧
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) < ∑ t ∈ S, F x t := by
  intro C X
  have hlogs := Real.tendsto_log_atTop.eventually_ge_atTop (max 64 (4 * D * max C 0 + 1))
  obtain ⟨x, hx, hx₁, hlogx, hF⟩ : ∃ x : ℝ, X ≤ x ∧ 1 ≤ x ∧
      max 64 (4 * D * max C 0 + 1) ≤ Real.log x ∧
      (∀ t, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t →
        t ≤ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
        x ^ (1 / 2 : ℝ) / (D * Real.log x * t) ≤ F x t) := by
    exact ((eventually_ge_atTop X).and ((eventually_ge_atTop 1).and (hlogs.and hpoint))).exists
  let L := Real.log x
  let R := Real.exp (L ^ (1 / 3 : ℝ))
  have hL : 64 ≤ L := (le_max_left _ _).trans hlogx
  have hLpos : 0 < L := by linarith
  have hR : 2 ≤ R := by
    have hpow : 1 ≤ L ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h := Real.add_one_le_exp (L ^ (1 / 3 : ℝ))
    dsimp [R]
    linarith
  have hcube : L ^ (1 / 3 : ℝ) ≤ L / 8 := calc
    _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    _ ≤ L / 8 := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [sq_nonneg (L - 64)]⟩
  have hband : 2 * R ≤ x ^ (1 / 4 : ℝ) := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
    change 2 * Real.exp (L ^ (1 / 3 : ℝ)) ≤ Real.exp (L * (1 / 4 : ℝ))
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith
  let M := x ^ (1 / 2 : ℝ) / (2 * D * L)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨S, hS, hsep, hSum⟩ := exists_well_spaced_sample_with_lower_bound hR hM (F x)
    fun t htlo hthi => by
      have hR₀ : 0 < R := by linarith
      have ht₀ : 0 < t := hR₀.trans_le htlo
      refine le_trans ?_ (hF t htlo hthi)
      dsimp only [M]
      rw [div_div]
      apply div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith : 0 ≤ x) _)
        (mul_pos (mul_pos hD hLpos) ht₀)
      nlinarith [mul_le_mul_of_nonneg_left hthi (mul_nonneg hD.le hLpos.le)]
  refine ⟨x, hx, S, fun t ht => ⟨(hS t ht).1, (hS t ht).2.trans hband⟩, hsep, ?_⟩
  apply lt_of_lt_of_le ?_ hSum
  have hC : 4 * D * C < L := by
    have hC₁ := (le_max_right _ _).trans hlogx
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left C 0) hD.le]
  have hxpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith : 0 < x) _
  change C * x ^ (1 / 2 : ℝ) * L ^ (-2 : ℝ) < M / 2
  rw [Real.rpow_neg hLpos.le, Real.rpow_two]
  dsimp only [M]
  have hcoef : C < L / (4 * D) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  calc
    _ < (L / (4 * D)) * x ^ (1 / 2 : ℝ) * (L ^ 2)⁻¹ := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcoef hxpos) (by positivity)
    _ = _ := by field_simp [hLpos.ne', hD.ne']; ring



/-- P0069 page 20, Lemma 5. On the first dyadic height band, a root logarithm
prime-counting error absorbs one factor of the height and is smaller than
the endpoint contribution. -/
theorem root_log_error_below_sample_endpoint {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, 1 ≤ t →
      t ≤ 2 * Real.exp (Real.log x ^ (1 / 3 : ℝ)) →
      C * (1 + t) * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        1 / (4 * Real.log x * t) := by
  have hroot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop (4 / c)
  have hL := (eventually_ge_atTop (max 1 (32 * C)))
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 4 (show 0 < c / 2 by positivity)).bound
    (show (0 : ℝ) < 1 by norm_num))
  have hLgoal : ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, 1 ≤ t →
      t ≤ 2 * Real.exp (L ^ (1 / 3 : ℝ)) →
      C * (1 + t) * Real.exp (-c * Real.sqrt L) ≤ 1 / (4 * L * t) := by
    filter_upwards [hroot, hL, Real.tendsto_sqrt_atTop.eventually hsmall] with L hLroot hLlarge hLsmall
    intro t ht hthi
    have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLlarge
    have hLpos : 0 < L := zero_lt_one.trans_le hL₁
    have hCscale : 32 * C ≤ L := (le_max_right _ _).trans hLlarge
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    let R := Real.exp (L ^ (1 / 3 : ℝ))
    have hR : 0 < R := Real.exp_pos _
    have hcube : 2 * L ^ (1 / 3 : ℝ) ≤ (c / 2) * Real.sqrt L := by
      have hroot₂ : 2 ≤ (c / 2) * L ^ (1 / 6 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hLroot (show 0 ≤ c / 2 by positivity)
        rw [show c / 2 * (4 / c) = 2 by field_simp; norm_num] at hm
        exact hm
      have hm := mul_le_mul_of_nonneg_right hroot₂ (Real.rpow_nonneg hLpos.le (1 / 3 : ℝ))
      rwa [mul_assoc, ← Real.rpow_add hLpos, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow] at hm
    have hE : R ^ 2 * Real.exp (-c * Real.sqrt L) ≤ Real.exp (-(c / 2) * Real.sqrt L) := by
      dsimp only [R]
      rw [pow_two, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hP : L ^ 2 * Real.exp (-(c / 2) * Real.sqrt L) ≤ 1 := by
      have hP₁ : L ^ 2 ≤ Real.exp (c / 2 * Real.sqrt L) := by
        simpa only [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg L) _),
          Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.norm_of_nonneg (sq_nonneg L),
          show Real.sqrt L ^ 4 = L ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hLpos.le]] using hLsmall
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
      exact hP₁
    have hheight : (1 + t) * t ≤ 8 * R ^ 2 := by
      have ht₂ := pow_le_pow_left₀ ht₀.le hthi 2
      nlinarith
    have hweight : 32 * C * L ≤ L ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hCscale hLpos.le]
    apply (le_div_iff₀ (show 0 < 4 * L * t by positivity)).mpr
    calc
      _ = (4 * C * L) * (((1 + t) * t) * Real.exp (-c * Real.sqrt L)) := by ring
      _ ≤ (4 * C * L) * ((8 * R ^ 2) * Real.exp (-c * Real.sqrt L)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hheight (Real.exp_pos _).le) (by positivity)
      _ = (32 * C * L) * (R ^ 2 * Real.exp (-c * Real.sqrt L)) := by ring
      _ ≤ L ^ 2 * Real.exp (-(c / 2) * Real.sqrt L) :=
        mul_le_mul hweight hE (by positivity) (sq_nonneg L)
      _ ≤ 1 := hP
  exact Real.tendsto_log_atTop.eventually hLgoal

end LeanLab.BHP1997.LowerSupply795.Recut888

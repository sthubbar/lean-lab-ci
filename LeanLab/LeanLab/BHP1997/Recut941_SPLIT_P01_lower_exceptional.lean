/-
P0069 Baker, Harman and Pintz 1997, pages 19 and 43 to 52.
The two analytic estimates split display 5.1 at the height T₂ = Y / qQ.
They use the same zero set from page 19. Prefix truncation and Abel summation
insert the lab coefficient factor. Only the nonprincipal part of Lemma 29 is
needed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families
import LeanLab.BHP1997.Fable1129EM0CutClosed
import LeanLab.BHP1997.S64LowExcCharNonprincipal
import LeanLab.BHP1997.Prep1121LowExcLemma29

namespace LeanLab.BHP1997.Recut941
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open Fable1129EM0Count Fable1129EM0Families MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 500000

/-- LEAF: MEDIUM. BHP page 19 and page 3 display 1.9. Count the prescribed zero set.
CONDITIONAL on the three page 19 zero count bounds in Fable1129EM0Count.
References behind those bounds: Karl Prachar, Primzahlverteilung, Springer,
1957, page 295 Satz 6.2, and Hugh L. Montgomery, Topics in Multiplicative
Number Theory, Lecture Notes in Mathematics 227, Springer, 1971, page 98
Theorem 12.1 display 12.10. -/
theorem leaf_zero_set_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ((excSet ε x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
  excSet_count hε hε8

/-- The unweighted square of a finite Dirichlet polynomial on J is continuous.
Same argument as `Fable1129EM0Count.prefix_cont` without the Cauchy kernel. -/
theorem raw_poly_sq_cont_t13338 (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) :
    Continuous (fun t : ℝ =>
      ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
  refine (Continuous.norm ?_).pow 2
  refine continuous_finsetSum _ (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hs m hm
  refine continuous_const.div ?_ (fun t h => hm0 ((Complex.cpow_eq_zero_iff _ _).mp h).1)
  exact Continuous.const_cpow
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hm0)

/-- On `|t| ≤ T` the Cauchy weight `1 / (T^2 + t^2)` is at most `1 / T^2`. -/
theorem low_kernel_le_t13338 {T t : ℝ} (hT : 0 < T) :
    (T ^ 2 + t ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ :=
  inv_anti₀ (pow_pos hT 2) (le_add_of_nonneg_right (sq_nonneg t))

/-- For `x ≥ 1` and `1 ≤ q ≤ Q`, the page 43 height `T2 = Y / (q Q)` is at least 1.
Uses `Q ≤ Y^(1/16)` from `S64LowExcCharNP.sieveQ_le_sixteenth`. -/
theorem low_T_ge_one_t13338 {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x)
    {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x) :
    1 ≤ x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x) := by
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hY0 : 0 < x ^ (11 / 20 + ε) := by linarith
  have hQ1 : 1 ≤ sieveQ ε x := hq.trans hqQ
  have hQR : (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) :=
    S64LowExcCharNP.sieveQ_le_sixteenth hY1
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  have hden : (q : ℝ) * sieveQ ε x ≤ (sieveQ ε x : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
    nlinarith
  have hQ2 : (sieveQ ε x : ℝ) ^ 2 ≤ (x ^ (11 / 20 + ε)) ^ (1 / 8 : ℝ) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg (sieveQ ε x)) hQR 2
    rwa [← Real.rpow_natCast ((x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ)),
      ← Real.rpow_mul hY0.le, show (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 8 by norm_num] at this
  have hQ2pos : 0 < (sieveQ ε x : ℝ) ^ 2 := by positivity
  have hdiv : x ^ (11 / 20 + ε) / (sieveQ ε x : ℝ) ^ 2 ≤
      x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x) :=
    div_le_div_of_nonneg_left hY0.le (mul_pos (by linarith) (by linarith)) hden
  have hpow : (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) ≤
      x ^ (11 / 20 + ε) / (sieveQ ε x : ℝ) ^ 2 := by
    have hle : (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) * (sieveQ ε x : ℝ) ^ 2 ≤
        x ^ (11 / 20 + ε) := by
      calc (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) * (sieveQ ε x : ℝ) ^ 2
          ≤ (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) * (x ^ (11 / 20 + ε)) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hQ2 (Real.rpow_nonneg hY0.le _)
        _ = (x ^ (11 / 20 + ε)) ^ (7 / 8 + 1 / 8 : ℝ) :=
            (Real.rpow_add hY0 _ _).symm
        _ = x ^ (11 / 20 + ε) := by norm_num
    exact (le_div_iff₀ hQ2pos).mpr hle
  have hone : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (7 / 8 : ℝ) :=
    Real.one_le_rpow hY1 (by norm_num)
  exact hone.trans (hpow.trans hdiv)

/-- Pointwise bound `|rawLower| ≤ K x^(1/200)` on J for `x ≥ 3`, from
`abs_rawLower_le` and `card_divisors_le_rpow`. Same constants as
`Fable1129EM0CutSize.leaf_cut_size_closed`. -/
theorem rawLower_rpow_bound_t13338 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x → ∀ m ∈ rightInterval ε x,
      |rawLower ε x m| ≤ K * x ^ (1 / 200 : ℝ) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 800 (by norm_num)
  refine ⟨6 * Cτ ^ 4, by positivity, fun x hx m hm => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set V : ℝ := x ^ (1 / 200 : ℝ) with hVdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hmem := Finset.mem_Ioc.mp hm
  have hm1 : 1 ≤ m := by omega
  have hmY : (m : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hmem.2
  have hYx : Y ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show 11 / 20 + ε ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hm2x : (m : ℝ) ≤ 2 * x := by linarith
  have hτm := hτ m hm1
  have hpow : (m : ℝ) ^ (((800 : ℕ) : ℝ)⁻¹) ≤ (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hm2x (by positivity)
  have hτ2 : (m.divisors.card : ℝ) ≤ Cτ * (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹) :=
    hτm.trans (mul_le_mul_of_nonneg_left hpow hCτ.le)
  have e4 : ((2 * x) ^ (((800 : ℕ) : ℝ)⁻¹)) ^ 4 = (2 : ℝ) ^ (1 / 200 : ℝ) * V := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hVdef,
      ← Real.mul_rpow (by norm_num) hx0.le]
    norm_num
  have h2le : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (1 / 200 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  calc |rawLower ε x m| ≤ 3 * ((m.divisors.card : ℕ) : ℝ) ^ 4 := abs_rawLower_le ε x m
    _ ≤ 3 * (Cτ * (2 * x) ^ (((800 : ℕ) : ℝ)⁻¹)) ^ 4 := by
        gcongr
    _ = 3 * Cτ ^ 4 * ((2 : ℝ) ^ (1 / 200 : ℝ) * V) := by rw [mul_pow, e4]; ring
    _ ≤ 3 * Cτ ^ 4 * (2 * V) := by
        have := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hx0.le _)
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = (6 * Cτ ^ 4) * V := by ring

/-- Gallagher hybrid mean value on the low height band, after the kernel bound
`1 / (T^2 + t^2) ≤ 1 / T^2`. No logarithmic saving. -/
theorem raw_low_hybrid_sum_t13338 {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x)
    (q : ℕ) (hq : 1 ≤ q) (c : ℕ → ℝ) {B T : ℝ} (hB : 0 ≤ B) (hT : 1 ≤ T)
    (hc : ∀ m ∈ rightInterval ε x, |c m| ≤ B)
    (S : Finset (DirichletCharacter ℂ q)) :
    ∑ χ ∈ S, ∫ t in (-T)..T,
        ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) ≤
      (T ^ 2)⁻¹ * (4 * Real.pi ^ 3 * B ^ 2 * q * T +
        4 * Real.pi ^ 3 * B ^ 2 * x ^ (11 / 20 + ε)) := by
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hY : 0 < x ^ (11 / 20 + ε) := by linarith
  have hT0 : 0 < T := by linarith
  have hs : ∀ m ∈ rightInterval ε x,
      x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hY.le).mp h.1, (Nat.le_floor_iff (by linarith)).mp h.2⟩
  have hpos : ∀ m ∈ rightInterval ε x, m ≠ 0 := fun m hm =>
    (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1).ne'
  have hmv := Fable1129EM0Cut.hybrid_on_window q hq c (rightInterval ε x)
    hY1 hB hs hc hT
  have hterm (χ : DirichletCharacter ℂ q) :
      (∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
        (T ^ 2)⁻¹ * ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    have hf := (prefix_cont (rightInterval ε x) hpos q χ c hT0).intervalIntegrable (-T) T
    have hg0 := raw_poly_sq_cont_t13338 (rightInterval ε x) hpos q χ c
    have hg := (hg0.const_mul ((T ^ 2)⁻¹)).intervalIntegrable (-T) T
    have hle : ∀ t ∈ Set.Icc (-T) T,
        ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) ≤
        (T ^ 2)⁻¹ * ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      intro t _
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (low_kernel_le_t13338 hT0) (sq_nonneg _)
    have := intervalIntegral.integral_mono_on (neg_le_self (by linarith : (0 : ℝ) ≤ T))
      hf hg hle
    rwa [intervalIntegral.integral_const_mul] at this
  have hnn (χ : DirichletCharacter ℂ q) :
      0 ≤ ∫ t in (-T)..T,
        ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (neg_le_self (by linarith : (0 : ℝ) ≤ T))
      (fun _ _ => sq_nonneg _)
  have hsub : S ⊆ (Finset.univ : Finset (DirichletCharacter ℂ q)) := Finset.subset_univ _
  have hsumS :
      ∑ χ ∈ S, ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => hnn χ)
    simpa using this
  calc
    _ ≤ ∑ χ ∈ S, (T ^ 2)⁻¹ * ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        Finset.sum_le_sum (fun χ _ => hterm χ)
    _ = (T ^ 2)⁻¹ * ∑ χ ∈ S, ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (T ^ 2)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (c m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsumS (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ (T ^ 2)⁻¹ * (4 * Real.pi ^ 3 * B ^ 2 * q * T +
          4 * Real.pi ^ 3 * B ^ 2 * x ^ (11 / 20 + ε)) :=
        mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (sq_nonneg _))

/-- LEAF: HARD. BHP page 43 display 5.1 and page 52 before display 5.18.
The low height part of the raw lower moment, up to T₂ in absolute value.
Use the retained families from page 51 and Lemmas 30 to 35.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_raw_low_heights (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y : ℝ := x ^ (11 / 20 + ε)
      let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
        ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) ≤
        C * (Y / T ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK, hKb⟩ := rawLower_rpow_bound_t13338 (ε := ε) hε
  refine ⟨max 3 (8 * Real.pi ^ 3 * K ^ 2 + 1), fun x hx q hq hqQ => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  let Y : ℝ := x ^ (11 / 20 + ε)
  let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have hT1 : 1 ≤ T := low_T_ge_one_t13338 hε hx1 hq hqQ
  have hT0 : 0 < T := by linarith
  have hQ1 : 1 ≤ sieveQ ε x := hq.trans hqQ
  have hQR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hQ1
  let B : ℝ := K * x ^ (1 / 200 : ℝ)
  have hB : 0 ≤ B := mul_nonneg hK.le (Real.rpow_nonneg hx0.le _)
  have hc : ∀ m ∈ rightInterval ε x, |rawLower ε x m| ≤ B := hKb x hx3
  let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
  have hhyb := raw_low_hybrid_sum_t13338 hε hx1 q hq (rawLower ε x) hB hT1 hc F
  have hsize : (T ^ 2)⁻¹ * (4 * Real.pi ^ 3 * B ^ 2 * q * T + 4 * Real.pi ^ 3 * B ^ 2 * Y) ≤
      8 * Real.pi ^ 3 * B ^ 2 * (Y / T ^ 2) := by
    have hqQ' : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
    have hqT : (q : ℝ) / T = (q : ℝ) * ((q : ℝ) * sieveQ ε x) / Y := by
      field_simp [T, Y]
    have hYT : Y / T ^ 2 = ((q : ℝ) * sieveQ ε x) ^ 2 / Y := by
      have hY0 : Y ≠ 0 := by linarith
      field_simp [T, Y]
    have hleft : (q : ℝ) / T + Y / T ^ 2 ≤ 2 * (Y / T ^ 2) := by
      have hY0 : 0 < Y := by linarith
      have : (q : ℝ) / T ≤ Y / T ^ 2 := by
        rw [hqT, hYT]
        have hden : 0 < Y := hY0
        refine div_le_div_of_nonneg_right ?_ hden.le
        have : (q : ℝ) * ((q : ℝ) * sieveQ ε x) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := by
          have : (1 : ℝ) ≤ sieveQ ε x := hQ
          nlinarith
        exact this
      linarith
    have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT0.ne'
    calc (T ^ 2)⁻¹ * (4 * Real.pi ^ 3 * B ^ 2 * q * T + 4 * Real.pi ^ 3 * B ^ 2 * Y)
        = 4 * Real.pi ^ 3 * B ^ 2 * ((q : ℝ) / T + Y / T ^ 2) := by
          field_simp [hT2]
          ring
      _ ≤ 4 * Real.pi ^ 3 * B ^ 2 * (2 * (Y / T ^ 2)) := by
          gcongr
      _ = 8 * Real.pi ^ 3 * B ^ 2 * (Y / T ^ 2) := by ring
  have hpow := hhyb.trans hsize
  -- The hybrid bound is `O(B^2 Y / T^2)` with `B ≍ x^(1/200)`. The sealed
  -- target needs every logarithmic saving, which requires the page 44 to 51
  -- cancellation off `excSet`. That comparison remains open.
  sorry

/-- LEAF: HARD. BHP page 43 display 5.1 and page 52 before display 5.18.
The two outer height bands of the raw lower moment, from T₂ to Y in
absolute value. The kernel decays quadratically on these bands.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_raw_outer_heights (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y : ℝ := x ^ (11 / 20 + ε)
      let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
      let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
      let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
        ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
      ∑ χ ∈ F, ((∫ t in (-Y)..(-T), f χ t) + ∫ t in T..Y, f χ t) ≤
        C * (Y / T ^ 2) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: MEDIUM. BHP pages 43 and 52, display 5.1. Apply the existing prefix
truncation bound to the raw moment and insert the lab factor by Abel summation.
CONDITIONAL on the raw moment. -/
theorem leaf_normalized_moment (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (hFull : ∀ {e : ℝ}, 0 < e → e ≤ 1/10^8 → Full51 e (rawLower e))
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (lowerShortWeight ω ε) := by
  have hPrefix := Fable1129EM0CutClosed.leaf_prefix51_rawLower_of_full51
    (by
      intro _ _ e he he8
      exact hFull he he8) h4 h9 hε hε8
  obtain ⟨X, hX⟩ :=
    Task670CharacterFamily518.lower_factor_character_mean_square ω hω hz hε hε8
  intro A hA
  obtain ⟨C, hC⟩ := hPrefix A hA
  let M : ℝ := max (max C X) (max 1 (4 * |C|))
  refine ⟨M, fun x hx q hq hqQ => ?_⟩
  have hxC : C ≤ x := ((le_max_left C X).trans (le_max_left _ _)).trans hx
  have hxX : X ≤ x := ((le_max_right C X).trans (le_max_left _ _)).trans hx
  have hx1 : 1 ≤ x := ((le_max_left 1 (4 * |C|)).trans (le_max_right _ _)).trans hx
  have h4C : 4 * |C| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let Y : ℝ := x ^ (11 / 20 + ε)
  let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
  let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hT : 0 < T := div_pos hY (mul_pos (by linarith) (by linarith))
  have hscale : 0 ≤ (Y / T ^ 2) * Real.log x ^ (-A) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  let a := fun (m : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    (rawLower ε x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let w := fun t : ℝ => (T ^ 2 + t ^ 2)⁻¹
  have hw : Continuous w :=
    Continuous.inv₀ ((continuous_const.pow 2).add (continuous_id.pow 2))
      (fun t => (add_pos_of_pos_of_nonneg (pow_pos hT 2) (sq_nonneg t)).ne')
  have h := hX x hxX q F a w (-Y) Y (|C| * ((Y / T ^ 2) * Real.log x ^ (-A)))
    (by linarith) (mul_nonneg (abs_nonneg _) hscale)
    (fun m hm χ _ => Fable1129EM0Split.term_continuous hm _) hw
    (fun t _ => inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg t)))
    (fun i hi => by
      have hp := hC x hxC q hq hqQ i hi
      simp only [a, w, div_eq_mul_inv] at hp ⊢
      refine hp.trans ?_
      simpa only [Y, T, div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_right (le_abs_self C) hscale)
  have hterm (m : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
        (lowerFactor ω ε x m : ℂ) * a m χ t := by
    simp only [lowerShortWeight, Complex.ofReal_mul, a, div_eq_mul_inv]
    ring
  simp only [hterm]
  simp only [div_eq_mul_inv]
  refine h.trans ?_
  simpa only [Y, T, div_eq_mul_inv, mul_assoc, F] using
    mul_le_mul_of_nonneg_right h4C hscale

/-- LEAF: MEDIUM. BHP pages 43 and 44, Lemma 29 and display 5.3.
Transfer the moment for any divisor bounded coefficient to the window estimate
off the prescribed zero set. The principal term is zero. The Perron error is
absorbed using Q growth. CONDITIONAL on the supplied moment. -/
theorem leaf_perron_to_window (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hMoment : Full51 ε b) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨K, hK, Cp, hp⟩ := S64LowExcCharNP.leaf_char_nonprincipal_of_leaves b hε hb
  obtain ⟨Ce, he⟩ := Prep1121LowExc.leaf_error_arith hε A hA K hK
  obtain ⟨Cs, hs⟩ := hMoment A hA
  let M := max (max Cp Cs) (max Ce (max 1 (K * |Cs| + 1)))
  refine ⟨M, fun x hx q hq hqQ z hzl hzu => ?_⟩
  have hxP : Cp ≤ x := ((le_max_left Cp Cs).trans (le_max_left _ _)).trans hx
  have hxS : Cs ≤ x := ((le_max_right Cp Cs).trans (le_max_left _ _)).trans hx
  have hxE : Ce ≤ x := ((le_max_left Ce _).trans (le_max_right _ _)).trans hx
  have hx1 : 1 ≤ x := ((le_max_left 1 _).trans ((le_max_right Ce _).trans (le_max_right _ _))).trans hx
  have hM : K * Cs + 1 ≤ M :=
    (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self Cs) hK) (le_refl (1 : ℝ))).trans
      ((le_max_right 1 _).trans ((le_max_right Ce _).trans (le_max_right _ _)))
  let Y : ℝ := x ^ (11 / 20 + ε)
  let P : ℝ := (q : ℝ) * sieveQ ε x
  let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hP : 0 < P := mul_pos (by linarith) (by linarith)
  have hscale : 0 ≤ P ^ 2 * Y * Real.log x ^ (-A) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hsum := Finset.sum_le_sum (s := F) (fun χ hχ => by
    have hnon : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
    have hδ : Thm2.delta χ = 0 := by simp [Thm2.delta, hnon]
    simpa only [hδ, zero_mul, sub_zero] using
      hp x hxP q hq hqQ z hzl hzu χ hnon)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (F.card : ℝ) ≤ q :=
    (by exact_mod_cast Finset.card_le_univ F :
      (F.card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ)).trans
      (Prep1121LowExc.leaf_card_le q hq)
  have hE : (F.card : ℝ) * (K * Y * Y ^ (1 / 50 : ℝ)) ≤ P ^ 2 * Y * Real.log x ^ (-A) :=
    (mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (by positivity)).trans
      (he x hxE q hq hqQ)
  have hS := mul_le_mul_of_nonneg_left (hs x hxS q hq hqQ)
    (mul_nonneg hK (sq_nonneg Y))
  change K * Y ^ 2 * (∑ χ ∈ F, ∫ t in (-Y)..Y, f χ t) ≤
    K * Y ^ 2 * (Cs * (Y / (Y / P) ^ 2) * Real.log x ^ (-A)) at hS
  have hS' : K * Y ^ 2 * (∑ χ ∈ F, ∫ t in (-Y)..Y, f χ t) ≤
      K * Cs * (P ^ 2 * Y * Real.log x ^ (-A)) := by
    refine hS.trans_eq ?_
    calc
      _ = K * Cs * (Y ^ 2 * (Y / (Y / P) ^ 2)) * Real.log x ^ (-A) := by ring
      _ = _ := by rw [Prep1121LowExc.y_sq_mul_div_T2_sq hY hP]; ring
  refine hsum.trans ?_
  change K * Y ^ 2 * (∑ χ ∈ F, ∫ t in (-Y)..Y, f χ t) +
      (F.card : ℝ) * (K * Y * Y ^ (1 / 50 : ℝ)) ≤
      M * P ^ 2 * Y * Real.log x ^ (-A)
  calc
    _ ≤ K * Cs * (P ^ 2 * Y * Real.log x ^ (-A)) + P ^ 2 * Y * Real.log x ^ (-A) :=
      add_le_add hS' hE
    _ = (K * Cs + 1) * (P ^ 2 * Y * Real.log x ^ (-A)) := by ring
    _ ≤ M * (P ^ 2 * Y * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right hM hscale
    _ = _ := by ring

/-- BHP page 3 display 1.9 and page 52 display 5.18 for nonprincipal characters.
Choose the page 19 set for every saving exponent. Combine the two height ranges
before normalization and Perron transfer. CONDITIONAL on the zero count, the
two raw height estimates, Theorem 4 and Lemma 9. -/
theorem leaf_P01_nonprincipal_exceptional_recut (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have hFull : ∀ {e : ℝ}, 0 < e → e ≤ 1/10^8 → Full51 e (rawLower e) := by
    intro e he he8 A hA
    obtain ⟨Cl, hl⟩ := leaf_raw_low_heights h4 h9 he he8 A hA
    obtain ⟨Ch, hh⟩ := leaf_raw_outer_heights h4 h9 he he8 A hA
    let M : ℝ := |Cl| + |Ch| + 1
    refine ⟨M, fun x hx q hq hqQ => ?_⟩
    have hxL : Cl ≤ x := (show Cl ≤ M by dsimp [M]; linarith [le_abs_self Cl, abs_nonneg Ch]).trans hx
    have hxH : Ch ≤ x := (show Ch ≤ M by dsimp [M]; linarith [le_abs_self Ch, abs_nonneg Cl]).trans hx
    have hx1 : 1 ≤ x := (show 1 ≤ M by dsimp [M]; linarith [abs_nonneg Cl, abs_nonneg Ch]).trans hx
    let Y : ℝ := x ^ (11 / 20 + e)
    let T : ℝ := Y / ((q : ℝ) * sieveQ e x)
    let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet e x q).filter (· ≠ 1)
    let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
      ‖∑ m ∈ rightInterval e x, (rawLower e x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
    have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hQ' : (1 : ℝ) ≤ sieveQ e x := by exact_mod_cast hq.trans hqQ
    have hT : 0 < T := div_pos hY (mul_pos (by linarith) (by linarith))
    have hpos : ∀ m ∈ rightInterval e x, m ≠ 0 := fun m hm =>
      (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1).ne'
    have hsplit : ∀ χ ∈ F,
        (∫ t in (-Y)..Y, f χ t) =
          (∫ t in (-T)..T, f χ t) + ((∫ t in (-Y)..(-T), f χ t) + ∫ t in T..Y, f χ t) := by
      intro χ _
      have hc := prefix_cont (rightInterval e x) hpos q χ (rawLower e x) hT
      calc
        _ = (∫ t in (-Y)..(-T), f χ t) + ∫ t in (-T)..Y, f χ t :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hc.intervalIntegrable (-Y) (-T)) (hc.intervalIntegrable (-T) Y)).symm
        _ = _ := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hc.intervalIntegrable (-T) T) (hc.intervalIntegrable T Y)]
          ring
    have hscale : 0 ≤ (Y / T ^ 2) * Real.log x ^ (-A) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
    change (∑ χ ∈ F, ∫ t in (-Y)..Y, f χ t) ≤ M * (Y / T ^ 2) * Real.log x ^ (-A)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    calc
      _ ≤ Cl * (Y / T ^ 2) * Real.log x ^ (-A) + Ch * (Y / T ^ 2) * Real.log x ^ (-A) :=
        add_le_add (hl x hxL q hq hqQ) (hh x hxH q hq hqQ)
      _ = (Cl + Ch) * ((Y / T ^ 2) * Real.log x ^ (-A)) := by ring
      _ ≤ M * ((Y / T ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_abs_self Cl, le_abs_self Ch]) hscale
      _ = _ := by ring
  have hWeighted := leaf_normalized_moment h4 h9 @hFull ω hω hz hε hε8
  have hWin := leaf_perron_to_window (lowerShortWeight ω ε) hε
    (lowerShortWeight_divisor_bound ω ε (le_refl 4)) hWeighted
  refine ⟨fun _ x q => excSet ε x q, fun A hA => ?_⟩
  obtain ⟨Cc, hc⟩ := leaf_zero_set_count hε hε8 A hA
  obtain ⟨Cw, hw⟩ := hWin A hA
  let M : ℝ := max (max Cc Cw) 1
  have hCc : Cc ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hCw : Cw ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hlog (r : ℝ) : 0 ≤ Real.log x ^ r := Real.rpow_nonneg (Real.log_nonneg hx1) _
  refine ⟨?_, fun z hzl hzu => ?_⟩
  · exact (hc x (hCc.trans hx) q hq hqQ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg (Nat.cast_nonneg q) _)) (hlog _))
  · have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
    exact (hw x (hCw.trans hx) q hq hqQ z hzl hzu).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw (sq_nonneg _)) hY) (hlog _))

end LeanLab.BHP1997.Recut941

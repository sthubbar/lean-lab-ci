/-
P0045 Languasco, Pintz, Zaccagnini 2007: ROUTE SPLIT of the repaired (25), AGY task123.
`Repaired.eq25_twoC0` is proved from the two LEAF statements below by the triangle inequality.
They live in their own file because `Eq14FromCor42` and `D4Final`, which hold `R3`, `Cor42W` and
`R3Asymp`, import `Repaired`; so `R^(3)` is written inline here.

AI-written Lean code, Antigravity. Binary Goldbach is OPEN.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3
import LeanLab.LPZ2007.Elementary
import LeanLab.LPZ2007.R3AsympClean
import LeanLab.LPZ2007.IwaniecFaithful

open Finset Real Filter

namespace LeanLab.LPZ2007

/-- LEAF. ROUTE SPLIT, AGY task123, part 1 of 2: displays (11) to (14) p.6 to 7. On the major
arcs `R''_𝔐(N)` is `R^(3)_k(N) = Σ_{ν ∈ [1, L']^k} n_ν 𝔖(n_ν)`, `n_ν = N − 2^{ν_1} − … − 2^{ν_k}`,
up to `O(η N L^k)`, uniformly in even `N ∈ J(X)`. The analytic part: it follows from
Corollary 4.2 on `[X/2, X]`, `Eq14FromCor42.Cor42W`, by the proof of
`Eq14FromCor42.eq25_twoC0_of_cor42_r3`, which `Repaired` cannot import.
COORD1 S3, 2026-12-25: the zero free region now comes from the faithful Iwaniec 1974
Theorem 2, `IwaniecFaithful.correctedRegion`, not from the sealed stronger `iwaniec`. -/
theorem eq25_major_to_R3 : ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
      ‖RMpp k X P N - ((∑ ν ∈ tuples k ⌊Lp X⌋₊,
          ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν) : ℝ) : ℂ)‖ ≤ B * η * N * Lg X ^ k := by
  exact eq25_major_of_integrated_modes jutila IwaniecFaithful.correctedRegion
    eq25_integer_mode_expansion

/-- LEAF. ROUTE SPLIT, AGY task123, part 2 of 2: displays (15) to (24) p.7 to 8 with the factor
`2c0` of F-0038, `R^(3)_k(N) = 2c0 C(k, N) N L^k + o(N L^k)` uniformly in even `N ∈ J(X)`. This
is `Eq14FromCor42.R3Asymp` unfolded, PROVED as `D4Final.r3Asymp_proved`, which imports
`Repaired`, so here it stays a sorry. -/
theorem eq25_R3_asymp : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ N : ℕ, Even N → InJ X N →
      |(∑ ν ∈ tuples k ⌊Lp X⌋₊, ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν)) -
        twoC0 * Ckn k N * N * Lg X ^ k| ≤ η * N * Lg X ^ k := by
  exact R3AsympClean.eq25_R3_asymp_proved

/-- At the left endpoint all positive power shifts leave the printed interval.
P0045 page 6, Corollary 4.2 and displays 11 and 12. -/
theorem eq25_endpoint_shifts_outside {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (ν : Fin k → ℕ) : ¬ InJ (3 * (m : ℝ)) (2 * m - pow2sum ν) := by
  let i : Fin k := ⟨0, hk⟩
  have hs : 0 < pow2sum ν := (Nat.two_pow_pos _).trans_le (pow_le_pow2sum ν i)
  have hn : 2 * m - pow2sum ν < 2 * m := Nat.sub_lt (by omega) hs
  intro h
  have hlt : ((2 * m - pow2sum ν : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hn
  linarith [h.1]

open Classical in
/-- P0045 pages 6 and 7, displays 11 to 15. On the left endpoints the part
of the arithmetic sum outside the printed interval has positive main order. -/
theorem eq25_endpoint_omitted_mass (j : ℕ) :
    ∃ X0 : ℝ, ∀ m : ℕ, 0 < m → X0 ≤ 3 * (m : ℝ) →
      twoC0 / 2 * (2 * m : ℕ) * Lg (3 * (m : ℝ)) ^ (j + 1) ≤
        ∑ ν ∈ (tuples (j + 1) ⌊Lp (3 * (m : ℝ))⌋₊).filter
          (fun ν => ¬ InJ (3 * (m : ℝ)) (2 * m - pow2sum ν)),
          ((2 * m - pow2sum ν : ℕ) : ℝ) * sing (2 * m - pow2sum ν) := by
  classical
  have hc := R3AsympClean.twoC0_pos
  obtain ⟨X0, hX0⟩ := eq25_R3_asymp (j + 1) (by omega) (twoC0 / 2) (by positivity)
  refine ⟨X0, fun m hm hX => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ : InJ (3 * (m : ℝ)) (2 * m) := by
    unfold InJ
    push_cast
    constructor <;> linarith
  have h := (abs_le.mp (hX0 _ hX _ (even_two.mul_right _) hJ)).1
  rw [Finset.filter_true_of_mem (fun ν _ => eq25_endpoint_shifts_outside (by omega) hm ν)]
  have hL : 0 ≤ Lg (3 * (m : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have hcoef := one_le_Ckn Lemma61Port.lemma61_proved j (2 * m)
  have hweight : 0 ≤ ((2 * m : ℕ) : ℝ) * Lg (3 * (m : ℝ)) ^ (j + 1) := by positivity
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hc.le) hweight
  linarith only [h, hmain]

/-- P0045 pages 6 and 7, the window in displays 11 and 12.
The tuple with all exponents maximal gives the exact interior cutoff. -/
theorem eq25_all_shifts_in_J_iff {k M N : ℕ} {X : ℝ} (hX : 0 < X)
    (hM : 1 ≤ M) (hN : (N : ℝ) ≤ X) :
    (∀ ν ∈ tuples k M, InJ X (N - pow2sum ν)) ↔
      2 * X / 3 + (k * 2 ^ M : ℕ) ≤ N := by
  classical
  constructor
  · intro h
    let ν : Fin k → ℕ := fun _ => M
    have hm : ν ∈ tuples k M := Fintype.mem_piFinset.mpr fun _ => mem_Icc.mpr ⟨hM, le_rfl⟩
    have hs : pow2sum ν = k * 2 ^ M := by simp [pow2sum, ν]
    have hlo := (h ν hm).1
    rw [hs] at hlo
    have hle : k * 2 ^ M ≤ N := by
      by_contra! hgt
      rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero] at hlo
      linarith
    rw [Nat.cast_sub hle] at hlo
    linarith
  · intro h ν hν
    have hle : pow2sum ν ≤ k * 2 ^ M := by
      calc pow2sum ν ≤ ∑ _i : Fin k, 2 ^ M := sum_le_sum fun i _ =>
             Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp (Fintype.mem_piFinset.mp hν i)).2
           _ = _ := by simp
    have hle' : (pow2sum ν : ℝ) ≤ (k * 2 ^ M : ℕ) := by exact_mod_cast hle
    have hs : pow2sum ν ≤ N := by exact_mod_cast (show (pow2sum ν : ℝ) ≤ N by linarith)
    unfold InJ
    rw [Nat.cast_sub hs]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (pow2sum ν)]

open Classical in
/-- P0045 pages 6 and 7, displays 11 and 12.
The left strip contains at least b even inputs with a shift outside J
when the maximal shift exceeds twice b by at least two. -/
theorem eq25_boundary_even_count (X M b : ℕ) (hX : 0 < X) (hM : 1 ≤ M)
    (hsize : 6 * b + 6 ≤ X) (hpow : 2 * b + 2 ≤ 2 ^ M) :
    b ≤ ((range (X + 1)).filter (fun N => Even N ∧ InJ X N ∧
      ¬ ∀ ν ∈ tuples 1 M, InJ X (N - pow2sum ν))).card := by
  classical
  let f (i : ℕ) := 2 * (X / 3 + 1 + i)
  calc
    b = (range b).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        have hib : i < b := mem_range.mp hi
        have hlo : 2 * X ≤ 3 * f i := by dsimp [f]; omega
        have hhi : f i ≤ X := by dsimp [f]; omega
        have hlt : 3 * f i < 2 * X + 3 * 2 ^ M := by dsimp [f]; omega
        have hlo' : 2 * (X : ℝ) ≤ 3 * (f i : ℝ) := by exact_mod_cast hlo
        have hhi' : (f i : ℝ) ≤ X := by exact_mod_cast hhi
        have hlt' : 3 * (f i : ℝ) < 2 * (X : ℝ) + 3 * (2 : ℝ) ^ M := by exact_mod_cast hlt
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega), even_two.mul_right _, ⟨by linarith, hhi'⟩, ?_⟩
        intro hall
        have h := (eq25_all_shifts_in_J_iff (by exact_mod_cast hX) hM hhi').mp hall
        simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat] at h
        linarith
      · intro i _ j _ he
        dsimp [f] at he
        omega

open Classical in
/-- P0045 pages 6 and 7, compared with the exceptional count in the theorem on page 2.
For one exponent the set excluded by the exact interior cutoff eventually
exceeds every constant times the paper's exceptional count scale.
This counts failure of window membership alone. -/
theorem eq25_boundary_exceeds_exception_budget (A : ℝ) :
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      A * (X : ℝ) ^ (3 / 5 : ℝ) * Real.log X ^ 10 <
        (((range (X + 1)).filter (fun N => Even N ∧ InJ X N ∧
          ¬ ∀ ν ∈ tuples 1 ⌊Lp X⌋₊, InJ X (N - pow2sum ν))).card : ℝ) := by
  classical
  have he₁ := (isLittleO_log_rpow_rpow_atTop 10 (by norm_num : 0 < (1 / 20 : ℝ))).bound
    (by norm_num : (0 : ℝ) < 1)
  have he₂ := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 20 : ℝ))).eventually_ge_atTop (max 10 A)
  have he₃ := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop 100
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (he₁.and (he₂.and he₃))
  refine ⟨max 2 ⌈Y⌉₊, ?_⟩
  intro X hX
  have hx2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hx : 0 < (X : ℝ) := by positivity
  obtain ⟨hlg, ht, hL⟩ := hY X ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right 2 ⌈Y⌉₊).trans hX)))
  let t : ℝ := (X : ℝ) ^ (1 / 20 : ℝ)
  have ht10 : 10 ≤ t := (le_max_left _ _).trans ht
  have hAt : A ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  have hlog : Real.log (X : ℝ) ^ 10 ≤ t := by
    change ‖Real.log (X : ℝ) ^ (10 : ℝ)‖ ≤ 1 * ‖t‖ at hlg
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity : 0 ≤ Real.log (X : ℝ) ^ 10),
      Real.norm_of_nonneg ht0, one_mul] at hlg
    exact hlg
  have htPow (d : ℕ) : t ^ d = (X : ℝ) ^ ((1 / 20 : ℝ) * d) :=
    (Real.rpow_mul_natCast hx.le _ d).symm
  have h20 : t ^ 20 = X := by rw [htPow]; norm_num
  have h12 : (X : ℝ) ^ (3 / 5 : ℝ) = t ^ 12 := by rw [htPow]; norm_num
  have hstep (d : ℕ) : 10 * t ^ d ≤ t ^ (d + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left ht10 (pow_nonneg ht0 _)
  have hone (d : ℕ) : 1 ≤ t ^ d := one_le_pow₀ (by linarith)
  have h16 : t ^ 16 ≤ (2 : ℝ) ^ ⌊Lp X⌋₊ := by
    have hL' : 100 ≤ Lg X := hL
    have hs : √(Lg X) ≤ Lg X / 10 :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hL') (by linarith : 0 ≤ Lg X)]⟩
    have hf := Nat.lt_floor_add_one (Lp X)
    have hcut : Lg X * (4 / 5) ≤ (⌊Lp X⌋₊ : ℝ) := by change Lg X - √(Lg X) < (⌊Lp X⌋₊ : ℝ) + 1 at hf; linarith
    rw [htPow, show (1 / 20 : ℝ) * (16 : ℕ) = 4 / 5 by norm_num]
    calc (X : ℝ) ^ (4 / 5 : ℝ) = ((2 : ℝ) ^ Lg X) ^ (4 / 5 : ℝ) := by
           unfold Lg; rw [Real.rpow_logb (by norm_num) (by norm_num) hx]
         _ = (2 : ℝ) ^ (Lg X * (4 / 5)) := (Real.rpow_mul (by norm_num) _ _).symm
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcut
  let b := ⌊t ^ 15⌋₊
  have hb : (b : ℝ) ≤ t ^ 15 := Nat.floor_le (by positivity)
  have hb' : t ^ 15 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have h15 : 10 * t ^ 15 ≤ t ^ 16 := hstep 15
  have h16' : 10 * t ^ 16 ≤ t ^ 17 := hstep 16
  have h14 : 10 * t ^ 14 ≤ t ^ 15 := hstep 14
  have hsize : 6 * b + 6 ≤ X := by
    exact_mod_cast (show 6 * (b : ℝ) + 6 ≤ X by
      linarith only [h15, h16', h20, hb, show t ^ 17 ≤ t ^ 20 from
        pow_le_pow_right₀ (by linarith) (by decide), hone 15])
  have hpow : 2 * b + 2 ≤ 2 ^ ⌊Lp X⌋₊ := by
    exact_mod_cast (show 2 * (b : ℝ) + 2 ≤ (2 : ℝ) ^ ⌊Lp X⌋₊ by linarith only [h16, h15, hb, hone 15])
  have hM : 1 ≤ ⌊Lp X⌋₊ := by
    by_contra! h
    have hm : ⌊Lp X⌋₊ = 0 := by omega
    rw [hm, pow_zero] at hpow
    omega
  have hc := eq25_boundary_even_count X _ b (by omega) hM hsize hpow
  refine lt_of_lt_of_le (b := (b : ℝ)) ?_ (by exact_mod_cast hc)
  rw [h12]
  calc A * t ^ 12 * Real.log X ^ 10 ≤ t * t ^ 12 * t := by
         apply mul_le_mul (mul_le_mul_of_nonneg_right hAt (pow_nonneg ht0 _)) hlog
           (by positivity) (by positivity)
       _ = t ^ 14 := by ring
       _ < (b : ℝ) := by linarith only [hb', h14, hone 14]

end LeanLab.LPZ2007

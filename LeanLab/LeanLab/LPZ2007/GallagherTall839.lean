/-
Gallagher 1970 pages 335 and 336, Theorem 6 display 24.
Pintz 2018 page 32, displays 10.2 and 10.3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.TallGap839
import LeanLab.Linnik.Decomp1532b

namespace LeanLab.LPZ2007

open Finset in
/-- Gallagher's log-free square count supplies the distinct tall inventory
used to select the arc parameter. -/
theorem eq25_tall_count_gallagher839 {H : ℝ} (hH : 0 ≤ H) :
    ∃ M X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))).ncard ≤ M := by
  apply eq25_tall_count_of_square_density839 hH
  obtain ⟨c, C, hc, hC⟩ := LeanLab.Linnik.Decomp1532b.gallagher_density
  refine ⟨c, |C|, hc, abs_nonneg _, fun α T hα hα1 hT => ?_⟩
  let F (r : ℕ) : ℝ :=
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
      ({ρ : ℂ | Lfun χ ρ = 0 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T}.ncard : ℝ)
  have hF (r : ℕ) : F (r + 1) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (r + 1))).filter (fun χ => χ.IsPrimitive),
        (LeanLab.Linnik.Decomp1532b.zeroCount χ α T : ℝ) := by
    dsimp [F, LeanLab.Linnik.Decomp1532b.zeroCount]
    apply sum_congr rfl
    intro χ _
    simp [Lfun]
  push_cast
  change (∑ r ∈ Icc 1 ⌊T⌋₊, F r) ≤ _
  rw [show Icc 1 ⌊T⌋₊ = Ico 1 (⌊T⌋₊ + 1) by ext q; simp,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hind : (∑ r ∈ range ⌊T⌋₊, F (1 + r)) = ∑ r ∈ range ⌊T⌋₊, F (r + 1) :=
    sum_congr rfl fun r _ => congrArg F (Nat.add_comm _ _)
  rw [hind]
  simp_rw [hF]
  exact (hC T hT α hα hα1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))


open Classical Filter Finset in
/-- A fixed-height indexed family has bounded size when each fiber is
charged to its analytic order. Gallagher supplies the number of distinct
zeros and the local Jutila window estimate supplies the order of each zero. -/
theorem eq25_indexed_low_count_gallagher839 {H T : ℝ} (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ M X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ P : ℝ, PRange X P →
      ∀ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ i, i ≠ 0 → z i ∈ EZero X H T P) →
        (∀ w ∈ EZero X H T P, ((univ.erase (0 : Fin (K + 1))).filter
          (fun i => z i = w)).card ≤ analyticOrderNatAt (Lfun w.2.1) w.2.2) →
        K ≤ M := by
  obtain ⟨M, Xd, hdistinct⟩ := eq25_tall_count_gallagher839 (zero_le_one.trans hH)
  obtain ⟨L, hL, hlocal⟩ := local_window_multiplicity780
  obtain ⟨Xl, hl⟩ := hlocal H T hH hT
  obtain ⟨Xt, ht⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop (max 2 T))
  let Y := max 1 (max Xt (max Xl (T ^ 2)))
  refine ⟨M * ⌈L * (H + 1)⌉₊, max Xd ⌈Y⌉₊, ?_⟩
  intro X hX P hP K z hz hfib
  have hY : Y ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Xd ⌈Y⌉₊).trans hX)
  have hX1 : (1 : ℝ) ≤ X := (le_max_left _ _).trans hY
  have hT2 : T ^ 2 ≤ (X : ℝ) := (le_max_right Xl _).trans ((le_max_right Xt _).trans ((le_max_right (1 : ℝ) _).trans hY))
  have hTg : T ≤ √(X : ℝ) := by
    rw [← Real.sqrt_sq (zero_le_one.trans hT)]
    exact Real.sqrt_le_sqrt hT2
  have hPmax : max 2 T ≤ P := (ht X ((le_max_left Xt _).trans ((le_max_right (1 : ℝ) _).trans hY))).trans hP.1
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hPmax
  have hTP : T ≤ P := (le_max_right _ _).trans hPmax
  have hPX : P ≤ √(X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hP.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  let s := univ.erase (0 : Fin (K + 1))
  let u := s.image z
  have hu (w) (hw : w ∈ u) : w ∈ EZero X H T P := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact hz i (mem_erase.mp hi).1
  have hord (w) (hw : w ∈ u) : analyticOrderNatAt (Lfun w.2.1) w.2.2 ≤ ⌈L * (H + 1)⌉₊ := by
    have hlog : 0 < Real.log (P ^ 2 * T) := Real.log_pos (by nlinarith)
    have hbound := hl X P ((le_max_left Xl _).trans ((le_max_right Xt _).trans
      ((le_max_right (1 : ℝ) _).trans hY))) hP2 hTP hPX w (hu w hw) {w}
      (by simpa using hu w hw) (by simp [hlog])
    have hr : (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ) ≤ L * (H + 1) := by
      simpa only [sum_singleton] using hbound.2
    exact_mod_cast hr.trans (Nat.le_ceil _)
  let Z := EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))
  have hZ : Z.Finite := ZeroFamily373.EZero_finite X H _ _
  have hsub : ∀ w ∈ u, w ∈ Z := by
    intro w hw
    obtain ⟨hr, hP', hprim, hzero, hleft, him⟩ := hu w hw
    exact ⟨hr, hP'.trans hP.2, hprim, hzero, hleft, him.trans hTg⟩
  have huc : u.card ≤ M := by
    refine le_trans ?_ (hdistinct X ((le_max_left _ _).trans hX))
    change u.card ≤ Z.ncard
    rw [Set.ncard_eq_toFinset_card _ hZ]
    exact card_le_card fun w hw => hZ.mem_toFinset.mpr (hsub w hw)
  have hs : s.card = K := by simp [s]
  rw [← hs, card_eq_sum_card_image z s]
  calc
    _ ≤ ∑ _w ∈ u, ⌈L * (H + 1)⌉₊ :=
      sum_le_sum fun w hw => (hfib w (hu w hw)).trans (hord w hw)
    _ = u.card * ⌈L * (H + 1)⌉₊ := by simp
    _ ≤ M * ⌈L * (H + 1)⌉₊ := Nat.mul_le_mul_right _ huc


open Classical Finset in
/-- The bounded full-order low inventory and the conductor gap hold at
the same admissible parameter. -/
theorem eq25_common_parameter_gallagher839 {H T : ℝ} (hH : 1 ≤ H) (hT : 1 ≤ T) :
    ∃ (M : ℕ) (κ : ℝ) (X₀ : ℕ), 0 < κ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
        ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
          (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
          r 0 = 1 → ρ 0 = 1 →
          (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈ EZero X H T P) →
          (∀ w ∈ EZero X H T P, ((univ.erase (0 : Fin (K + 1))).filter fun i =>
            (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card ≤
              analyticOrderNatAt (Lfun w.2.1) w.2.2) →
          K ≤ M ∧ ∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
            (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ) := by
  obtain ⟨N, Xd, hd⟩ := eq25_tall_count_gallagher839 (zero_le_one.trans hH)
  obtain ⟨κ, hκ, Xp, hp⟩ := eq25_tall_gap_of_count839 H N Xd hd
  obtain ⟨M, Xm, hm⟩ := eq25_indexed_low_count_gallagher839 hH hT
  let Y := max Xm (max Xp ⌈T ^ 2⌉₊)
  refine ⟨M, κ, Y, hκ, fun X hX => ?_⟩
  have hmax := (le_max_right Xm _).trans hX
  have hs : T ^ 2 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right Xp ⌈T ^ 2⌉₊).trans hmax)
  have htall : T ≤ √(X : ℝ) := by
    rw [← Real.sqrt_sq (zero_le_one.trans hT)]
    exact Real.sqrt_le_sqrt hs
  obtain ⟨P, hlo, hhi, hgap⟩ := hp X ((le_max_left Xp _).trans hmax)
  have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hP : PRange (X : ℝ) P :=
    ⟨(Real.rpow_le_rpow hX0 (le_add_of_nonneg_right zero_le_one) (by norm_num)).trans hlo, hhi⟩
  refine ⟨P, hlo, hhi, ?_⟩
  intro K r χ ρ hr hρ hz horder
  refine ⟨hm X ((le_max_left Xm _).trans hX) P hP K
    (fun i => ⟨r i, χ i, ρ i⟩) hz horder, (hgap K r χ ρ hr hρ ?_).1⟩
  intro i hi
  have hz' := hz i hi
  exact ⟨hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2.1,
    hz'.2.2.2.2.1, hz'.2.2.2.2.2.trans htall⟩

end LeanLab.LPZ2007

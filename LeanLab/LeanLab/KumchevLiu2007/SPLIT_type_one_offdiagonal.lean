/-
P0088 page 10 Lemma 3.1, off diagonal part of the mean square, burst-20261208 S2-01.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib
import LeanLab.KumchevLiu2007.CofactorTypeIFiniteBound628
import LeanLab.KumchevLiu2007.CofactorWeightedResidues628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan pages 384 and 385, displays 17 through 20. Group the
positive gaps by the gap times the least common multiple. Bound the
absolute real part by the norm of the complex progression sum. -/
private theorem type_one_clipped_finite_abs_bound (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hRx : 4 * R ^ 2 ≤ Real.sqrt x)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) :
    |quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (cofactorTypeIWeight R c)| ≤
      8 * H * ∑ j ∈ Finset.Icc 1 ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊,
        (j.divisors.card : ℝ) ^ 5 * G (H / j) (α * (2 * j)) := by
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := min N ⌊H / (2 * Real.sqrt x)⌋₊
  let T := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  let M := cofactorTypeIIBlock R
  let g (n : ℕ) := G (H / n) (α * (2 * n))
  let F (r n : ℕ) : ℂ := quadraticOverlap H x (2 * x) (n + r) n •
    (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))
  let W (r a b : ℕ) : ℂ :=
    ∑ n ∈ (Finset.range (N - r)).filter (fun n => a ∣ n + r ∧ b ∣ n),
      quadraticOverlap H x (2 * x) (n + r) n •
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  have hs := Real.sqrt_pos.2 hx
  have hM (a : ℕ) (ha : a ∈ M) : R ≤ (a : ℝ) ∧ (a : ℝ) < 2 * R := (Finset.mem_filter.mp ha).2
  have hM0 (a : ℕ) (ha : a ∈ M) : 0 < a := by
    have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le (hR.trans (hM a ha).1)
    exact_mod_cast ha0
  have hDr (r : ℕ) (hr : r ∈ Finset.Icc 1 D) : (r : ℝ) ≤ H / (2 * Real.sqrt x) := by
    have hr' : r ≤ ⌊H / (2 * Real.sqrt x)⌋₊ := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
    exact (Nat.le_floor_iff (by positivity)).1 hr'
  have hfreq (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      (r : ℝ) * Nat.lcm a b ≤ 2 * H * R ^ 2 / Real.sqrt x := by
    have hab : (Nat.lcm a b : ℝ) ≤ (a : ℝ) * b := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hM0 a ha) (hM0 b hb)) (Nat.lcm_dvd_mul a b)
    have hab' : (a : ℝ) * b ≤ 4 * R ^ 2 := by
      have h := mul_le_mul (hM a ha).2.le (hM b hb).2.le (Nat.cast_nonneg b) (by positivity)
      nlinarith
    calc
      _ ≤ (H / (2 * Real.sqrt x)) * (4 * R ^ 2) :=
        mul_le_mul (hDr r hr) (hab.trans hab') (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcap : 2 * H * R ^ 2 / Real.sqrt x ≤ H / 2 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hRx hH]
  have hN : (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n := by
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)⟩
    · intro r hr hr'
      apply Finset.sum_eq_zero
      intro n _
      have hW : quadraticOverlap H x (2 * x) (n + r) n = 0 := by
        refine le_antisymm (le_of_not_gt (fun h => ?_)) (le_max_left _ _)
        have rr := (cofactor_overlap_gap_support hx h).2.2
        exact hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          le_min (Finset.mem_Icc.mp hr).2 ((Nat.le_floor_iff (by positivity)).2 rr)⟩)
      simp [F, hW]
  have hExpand : (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, (c a * (starRingEnd ℂ) (c b)) * W r a b := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    exact cofactor_typeI_gap_reindex x H α R hx c N r (Finset.mem_Icc.mp hr).1
  have hW (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖W r a b‖ ≤ 4 * H * g (r * Nat.lcm a b) := by
    have hp := cofactor_typeI_progression_row x H α hx hH a b r N
      (hM0 a ha) (hM0 b hb) (Finset.mem_Icc.mp hr).1 ((hfreq r a b hr ha hb).trans hcap)
    simpa only [W, g, Nat.cast_mul, mul_assoc] using hp
  have hterm (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖(c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * (‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := by
    simp only [norm_mul, Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (hW r a b hr ha hb) (by positivity)).trans_eq ?_
    ring
  have hsum : ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
      (c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
          ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b) := by
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => hterm r a b hr ha hb))
  have hg (n : ℕ) : 0 ≤ g n := G_nonneg (by positivity) _
  have hCount := cofactor_typeI_frequency_multiplicity M D T (fun a => ‖c a‖) g hM0
    (fun a _ => ⟨norm_nonneg _, hc a⟩) hg (fun r hr a ha b hb => by
      apply (Nat.le_floor_iff (by positivity)).2
      push_cast
      exact hfreq r a b hr ha hb)
  rw [cofactor_offDiagonal_by_gap N H α x (2 * x), hN, hExpand, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        (c a * (starRingEnd ℂ) (c b)) * W r a b‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc, show (2 : ℝ) * (4 * H) = 8 * H by ring]
      exact mul_le_mul_of_nonneg_left hCount (by positivity)

/-- LEAF: P0088 page 10 Lemma 3.1, the pairs m not equal n of the exact overlap expansion
of the Type I mean square, with the hypotheses of the paper, x to the one half at most y.
The coefficient c m is the divisor sum over the window M to 2 M times the phase e of alpha m squared.
The diagonal pairs are bounded separately by the divisor moment, so only the phase cancellation
from the rational approximation of alpha remains. The source is Liu and Zhan 1997 page 383 and
pages 384 and 385. Class HARD. WAITING COPY of Liu and Zhan 1997, no copy in papers. -/
theorem type_one_offdiagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        ∀ c : ℕ → ℂ, (∀ n : ℕ, c n =
          (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) →
        |∑ m ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
            ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).erase m,
              max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
                max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y)) *
                (c m * (starRingEnd ℂ) (c n)).re| ≤
          C * y ^ 2 / Real.log x ^ A := by
  let d : ℕ := 2 ^ (2 * 5)
  let K : ℝ := 240 * (2 : ℝ) ^ d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max 2 (2 * A + (d : ℝ) + 1), by positivity, ?_⟩
  intro B hB
  have hB2 := (le_max_left (2 : ℝ) _).trans hB
  have hB' := (le_max_right (2 : ℝ) (2 * A + (d : ℝ) + 1)).trans hB
  refine ⟨8 * Real.sqrt K, Real.exp 2, by positivity, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (2 : ℝ)]
  intro x H hx hsqrt hHx α q a hcop hqlo hqhi hα w hw R hR hRcap c hc
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hs := Real.sqrt_pos.2 hx0
  let L := Real.log x
  have hL : 2 ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hL2 : 2 ≤ L ^ B := by
    calc
      _ ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH : 0 ≤ H := hs.le.trans hsqrt
  have hR2 : R ^ 2 * (L ^ B) ^ 2 ≤ Real.sqrt x := by
    have hr := pow_le_pow_left₀ (show 0 ≤ R by linarith) hRcap 2
    rw [div_pow, ← Real.rpow_mul_natCast hx0.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hr
    exact (le_div_iff₀ (sq_pos_of_pos hLP)).1 hr
  have hRsmall : 4 * R ^ 2 ≤ Real.sqrt x := by
    have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hL2 2
    exact (show 4 * R ^ 2 ≤ R ^ 2 * (L ^ B) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg R)]).trans hR2
  let N := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  have hN : (N : ℝ) ≤ H / L ^ B := by
    refine (Nat.floor_le (by positivity : 0 ≤ 2 * H * R ^ 2 / Real.sqrt x)).trans ?_
    have hh : 2 * R ^ 2 * L ^ B ≤ Real.sqrt x := by
      have hh' := mul_le_mul_of_nonneg_right hL2 (show 0 ≤ R ^ 2 * L ^ B by positivity)
      exact (show 2 * R ^ 2 * L ^ B ≤ R ^ 2 * (L ^ B) ^ 2 by nlinarith).trans hR2
    apply (le_div_iff₀ hLP).2
    calc
      _ = H * ((2 * R ^ 2 * L ^ B) / Real.sqrt x) := by ring
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).2 hh) hH
      _ = _ := mul_one _
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (5 : ℕ) * G (H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * H ^ 2 / (L ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving 5 N q a A B x H α hA.le hB' hL1 hH hHx
      hN hqlo hqhi hcop hα.le
  have hS : S ≤ Real.sqrt K * (H / L ^ A) := by
    apply (sq_le_sq₀ hS0 (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
    exact hS2
  let w₀ (m : ℕ) := if m = 0 then 0 else w m
  have hw₀ (m : ℕ) : ‖w₀ m‖ ≤ (m.divisors.card : ℝ) := by
    by_cases hm : m = 0
    · simp [w₀, hm]
    · have hcard : (1 : ℝ) ≤ m.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
      simpa only [w₀, ite_eq_right hm] using (hw m).trans hcard
  have hcoeff (n : ℕ) : c n = cofactorTypeIWeight R w₀ n *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    rw [hc n, cofactorTypeIWeight]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [w₀, (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne']
  simp_rw [hcoeff]
  change |quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
    (cofactorTypeIWeight R w₀)| ≤ _
  calc
    _ ≤ 8 * H * S := type_one_clipped_finite_abs_bound x H α R hx0 hH hR hRsmall w₀ hw₀
    _ ≤ 8 * H * (Real.sqrt K * (H / L ^ A)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628

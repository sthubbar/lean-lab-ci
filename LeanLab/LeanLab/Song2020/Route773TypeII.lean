/-
AI wrote the Lean code. CODEX task773.
Source: https://arxiv.org/pdf/2012.06322v1, printed pages 5 to 7.
On a window with y at most n over twelve, apply the Type II estimate with the
larger dyadic factor first. This changes the bound used in the Vaughan identity.
Binary Goldbach is open.
-/
import LeanLab.Song2020.RouteVaughanUV
import Batteries.Tactic.OpenPrivate

namespace LeanLab.Song2020.Route773TypeII

open LeanLab.Song2020 LeanLab.Song2020.State1562
open LeanLab.Akeno2026.Vaughan86
open scoped Classical

open private window_dyadic log_factor absorb from LeanLab.Song2020.RouteVaughanTypeII

noncomputable section

/-- Page 6, dyadic division with the larger factor first. The active products are at
least n over four. On the support of the convolution both factors are at most W. -/
theorem conv_large_factor773 (n W K L B : ℝ) (hn : 0 < n) (hK : 0 < K) (hL : 0 < L)
    (hB : 0 ≤ B) (M : ℕ) (P : ℕ → Prop) [DecidablePred P] (G : ℕ → ℂ)
    (a b : ArithmeticFunction ℝ) (ha : ∀ r < M, |a r| ≤ K) (hb : ∀ s < M, |b s| ≤ L)
    (hP : ∀ x, P x → n / 4 ≤ (x : ℝ) ∧ x < M)
    (hsupp : ∀ r s, a r ≠ 0 → b s ≠ 0 → P (r * s) → (r : ℝ) ≤ W ∧ (s : ℝ) ≤ W)
    (hblock : ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → n ^ ((1 : ℝ) / 2) / 4 ≤ R → R ≤ W →
      ∀ c d : ℕ → ℂ, (∀ r, ‖c r‖ ≤ 1) → (∀ s, ‖d s‖ ≤ 1) →
        ‖∑ r ∈ (Finset.range M).filter (fun r : ℕ => R ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R),
          ∑ s ∈ (Finset.range M).filter (fun s : ℕ => S ≤ (s : ℝ) ∧ (s : ℝ) < 2 * S),
            if P (r * s) then c r * d s * G (r * s) else 0‖ ≤ B) :
    ‖∑ x ∈ (Finset.range M).filter P, ((a * b) x : ℂ) * G x‖ ≤
      K * L * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * B := by
  let F (R : ℝ) := (Finset.range M).filter (fun r : ℕ => R ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R)
  let T (R S : ℝ) (c d : ℕ → ℂ) : ℂ :=
    ∑ r ∈ F R, ∑ s ∈ F S, if P (r * s) then c r * d s * G (r * s) else 0
  let c (r : ℕ) : ℂ := if r < M then (a r : ℂ) / (K : ℂ) else 0
  let d (s : ℕ) : ℂ := if s < M then (b s : ℂ) / (L : ℂ) else 0
  have hc : ∀ r, ‖c r‖ ≤ 1 := by
    intro r
    dsimp [c]
    split_ifs with hr
    · simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, div_le_one hK]
        using ha r hr
    · simp
  have hd : ∀ s, ‖d s‖ ≤ 1 := by
    intro s
    dsimp [d]
    split_ifs with hs
    · simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_le_one hL]
        using hb s hs
    · simp
  have hswap (R S : ℝ) : T R S c d = T S R d c := by
    unfold T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.mul_comm r s, mul_comm (c r) (d s)]
  have hscale (R S : ℝ) :
      T R S (fun r => (a r : ℂ)) (fun s => (b s : ℂ)) = ((K * L : ℝ) : ℂ) * T R S c d := by
    unfold T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hrM : r < M := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hsM : s < M := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    simp only [c, d, hrM, hsM, ↓reduceIte]
    split_ifs
    · push_cast
      field_simp [show (K : ℂ) ≠ 0 by exact_mod_cast hK.ne',
        show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']
    · simp
  have hT (R S : ℝ) (hR : 1 ≤ R) (hS : 1 ≤ S) :
      ‖T R S (fun r => (a r : ℂ)) (fun s => (b s : ℂ))‖ ≤ K * L * B := by
    by_cases hactive : ∃ r ∈ F R, ∃ s ∈ F S, a r ≠ 0 ∧ b s ≠ 0 ∧ P (r * s)
    · obtain ⟨r, hr, s, hs, har, hbs, hrs⟩ := hactive
      obtain ⟨hrW, hsW⟩ := hsupp r s har hbs hrs
      have hrRange := (Finset.mem_filter.mp hr).2
      have hsRange := (Finset.mem_filter.mp hs).2
      have hmaxW : max R S ≤ W := max_le (hrRange.1.trans hrW) (hsRange.1.trans hsW)
      have hx := (hP (r * s) hrs).1
      push_cast at hx
      have hRS : (r : ℝ) * (s : ℝ) ≤ (2 * R) * (2 * S) :=
        mul_le_mul hrRange.2.le hsRange.2.le (by positivity) (by linarith)
      have hmax : (2 * R) * (2 * S) ≤ (2 * max R S) * (2 * max R S) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hroot : n ^ ((1 : ℝ) / 2) / 4 ≤ max R S := by
        rw [← Real.sqrt_eq_rpow, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
        apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        nlinarith [hx.trans (hRS.trans hmax)]
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hK hL)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total S R with hSR | hRS'
      · rw [max_eq_left hSR] at hroot hmaxW
        exact hblock R S hR hS hroot hmaxW c d hc hd
      · rw [max_eq_right hRS'] at hroot hmaxW
        rw [hswap R S]
        exact hblock S R hS hR hroot hmaxW d c hd hc
    · have hz : T R S (fun r => (a r : ℂ)) (fun s => (b s : ℂ)) = 0 := by
        unfold T
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        by_cases hrs : P (r * s)
        · rw [ite_eq_left hrs]
          by_cases ha0 : a r = 0
          · simp [ha0]
          · have hb0 : b s = 0 := by
              by_contra hbs
              exact hactive ⟨r, hr, s, hs, ha0, hbs, hrs⟩
            simp [hb0]
        · rw [ite_eq_right hrs]
      rw [hz, norm_zero]
      positivity
  have hP0 : ¬ P 0 := by
    intro h
    have := (hP 0 h).1
    push_cast at this
    linarith
  refine (window_dyadic a b G M P hP0 (fun x hx => (hP x hx).2)).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    hT ((2 : ℝ) ^ i) ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Pages 6 and 7. On the short window, the three negative powers in the Type II
bound can use one quarter of the square root of n in place of the first factor. -/
theorem typeII_convolution773 (γ : ℝ) (hγ : 44 / 45 < γ) (hγ1 : γ < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ songExponent γ < y → y ≤ (n : ℝ) / 12 → ∀ (α t : ℝ) (h : ℤ), h ≠ 0 →
      ∀ (W K L : ℝ), 0 ≤ W → 0 < K → 0 < L → K * L ≤ 1 + Real.log n →
      ∀ a b : ArithmeticFunction ℝ,
        (∀ r : ℕ, r ≤ n → |a r| ≤ K) → (∀ s : ℕ, s ≤ n → |b s| ≤ L) →
        (∀ r s : ℕ, a r ≠ 0 → b s ≠ 0 → |((r * s : ℕ) : ℝ) - (n : ℝ) / 3| < y →
          (r : ℝ) ≤ W ∧ (s : ℝ) ≤ W) →
        ‖∑ x ∈ (Finset.range (Nat.ceil ((n : ℝ) / 3 + y) + 1)).filter
          (fun x : ℕ => |(x : ℝ) - (n : ℝ) / 3| < y ∧ (x : ℝ) ≤ t),
          ((a * b) x : ℂ) * eC (α * x + h * (x : ℝ) ^ γ)‖ ≤
          C * (n : ℝ) ^ ε *
            (W ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) +
              (n : ℝ) ^ (1 - γ / 4) * |(h : ℝ)| ^ (-(1 : ℝ) / 4) +
              (n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4) +
              (n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * |(h : ℝ)| ^ ((1 : ℝ) / 6) +
              (n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * |(h : ℝ)| ^ ((1 : ℝ) / 4)) := by
  obtain ⟨C₀, hC₀, N, htype⟩ := RouteVaughanTypeII.typeII_bound γ hγ hγ1 (ε / 2) (by positivity)
  obtain ⟨c, hc, hlog⟩ := log_factor ε hε
  refine ⟨2 * C₀ * c, by positivity, max 1 N, ?_⟩
  intro n hn y hy hy12 α t h hh W K L hW hK hL hKL a b ha hb hsupp
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := (Real.rpow_pos_of_pos hn0 _).trans hy
  have hy3 : y ≤ (n : ℝ) / 3 := by linarith
  let M := Nat.ceil ((n : ℝ) / 3 + y) + 1
  let P (x : ℕ) := |(x : ℝ) - (n : ℝ) / 3| < y ∧ (x : ℝ) ≤ t
  let G (x : ℕ) := eC (α * x + h * (x : ℝ) ^ γ)
  let A := |(h : ℝ)|
  let X := W ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) +
    (n : ℝ) ^ (1 - γ / 4) * A ^ (-(1 : ℝ) / 4) +
    (n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4) +
    (n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6) +
    (n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4)
  have hM : M ≤ n + 1 := by
    exact Nat.succ_le_succ (Nat.ceil_le.mpr (by linarith))
  have hP (x : ℕ) (hx : P x) : (n : ℝ) / 4 ≤ x ∧ x < M := by
    have hwin := abs_lt.mp hx.1
    constructor
    · linarith
    · have hle : (x : ℝ) < (Nat.ceil ((n : ℝ) / 3 + y) : ℝ) := by
        linarith [Nat.le_ceil ((n : ℝ) / 3 + y)]
      exact Nat.lt_succ_of_lt (by exact_mod_cast hle)
  have hX : 0 ≤ X := by dsimp [X, A]; positivity
  change ‖∑ x ∈ (Finset.range M).filter P, ((a * b) x : ℂ) * G x‖ ≤
    (2 * C₀) * c * (n : ℝ) ^ ε * X
  apply absorb _ K L (((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2) (2 * C₀) ((n : ℝ) ^ (ε / 2)) _ c X hX (by positivity) (by positivity)
  · rw [← Real.rpow_add hn0]
    ring_nf
  · refine (conv_large_factor773 n W K L (2 * ((2 * C₀) * (n : ℝ) ^ (ε / 2)) * X)
      hn0 hK hL (by positivity) M P G a b (fun r hr => ha r (by omega))
      (fun s hs => hb s (by omega)) hP (fun r s hr hs hw => hsupp r s hr hs hw.1)
        ?_).trans_eq (by ring)
    intro R S hR hS hroot hRW a' b' ha' hb'
    have ht := htype n (by omega) y hy hy3 α h hh t a' b' ha' hb' R S hR hS
    change _ ≤ C₀ * (n : ℝ) ^ (ε / 2) *
      (R ^ (-(1 : ℝ) / 6) * ((n : ℝ) ^ ((γ + 3) / 6) * y ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)) +
        (n : ℝ) ^ (1 - γ / 4) * A ^ (-(1 : ℝ) / 4) +
        R ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) +
        R ^ (-(1 : ℝ) / 4) * ((n : ℝ) ^ ((γ + 1) / 4) * y ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4)) +
        R ^ (-(1 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 4))) at ht
    refine ht.trans ?_
    have hneg (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
        R ^ (-z) ≤ 4 * (n : ℝ) ^ (-z / 2) := by
      calc
        _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) ^ (-z) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hroot (neg_nonpos.mpr hz)
        _ = (n : ℝ) ^ (-z / 2) * (4 : ℝ) ^ z := by
          rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
            ← Real.rpow_mul hn0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
          ring_nf
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hz1).trans_eq
              (Real.rpow_one 4)) (by positivity)
    have hQ₁ : R ^ (-(1 : ℝ) / 4) * ((n : ℝ) ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 4)) ≤
        4 * ((n : ℝ) ^ ((5 : ℝ) / 8) * y ^ ((1 : ℝ) / 4)) := by
      calc
        _ ≤ (4 * (n : ℝ) ^ (-(1 : ℝ) / 4 / 2)) *
            ((n : ℝ) ^ ((3 : ℝ) / 4) * y ^ ((1 : ℝ) / 4)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [neg_div] using hneg (1 / 4) (by norm_num) (by norm_num)
        _ = _ := by rw [mul_assoc, ← mul_assoc ((n : ℝ) ^ _), ← Real.rpow_add hn0]; norm_num
    have hQ₂ : R ^ (-(1 : ℝ) / 6) *
        ((n : ℝ) ^ ((γ + 3) / 6) * y ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)) ≤
        4 * ((n : ℝ) ^ ((2 * γ + 5) / 12) * y ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)) := by
      calc
        _ ≤ (4 * (n : ℝ) ^ (-(1 : ℝ) / 6 / 2)) *
            ((n : ℝ) ^ ((γ + 3) / 6) * y ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 6)) := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [A]; positivity)
          simpa only [neg_div] using hneg (1 / 6) (by norm_num) (by norm_num)
        _ = _ := by
          rw [mul_assoc, ← mul_assoc ((n : ℝ) ^ _), ← mul_assoc ((n : ℝ) ^ _), ← Real.rpow_add hn0]
          ring_nf
    have hQ₃ : R ^ (-(1 : ℝ) / 4) *
        ((n : ℝ) ^ ((γ + 1) / 4) * y ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4)) ≤
        4 * ((n : ℝ) ^ ((2 * γ + 1) / 8) * y ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4)) := by
      calc
        _ ≤ (4 * (n : ℝ) ^ (-(1 : ℝ) / 4 / 2)) *
            ((n : ℝ) ^ ((γ + 1) / 4) * y ^ ((1 : ℝ) / 2) * A ^ ((1 : ℝ) / 4)) := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [A]; positivity)
          simpa only [neg_div] using hneg (1 / 4) (by norm_num) (by norm_num)
        _ = _ := by
          rw [mul_assoc, ← mul_assoc ((n : ℝ) ^ _), ← mul_assoc ((n : ℝ) ^ _), ← Real.rpow_add hn0]
          ring_nf
    have hW' : R ^ ((1 : ℝ) / 2) ≤ W ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) hRW (by norm_num)
    have hW'' := mul_le_mul_of_nonneg_right hW' (Real.rpow_nonneg hn0.le ((1 : ℝ) / 2))
    suffices hp : C₀ * (n : ℝ) ^ (ε / 2) * (4 * X) =
        2 * (2 * C₀ * (n : ℝ) ^ (ε / 2)) * X by
      rw [← hp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [X]
      nlinarith only [hQ₁, hQ₂, hQ₃, hW'',
        show 0 ≤ W ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) by positivity,
        show 0 ≤ (n : ℝ) ^ (1 - γ / 4) * A ^ (-(1 : ℝ) / 4) by dsimp [A]; positivity]
    ring
  · calc
      _ ≤ (1 + Real.log n) * ((Nat.log 2 M + 1 : ℕ) : ℝ) ^ 2 * 2 := by gcongr
      _ ≤ _ := hlog n hn1 M (by simp [M]) hM

end

end LeanLab.Song2020.Route773TypeII

#print axioms LeanLab.Song2020.Route773TypeII.conv_large_factor773
#print axioms LeanLab.Song2020.Route773TypeII.typeII_convolution773

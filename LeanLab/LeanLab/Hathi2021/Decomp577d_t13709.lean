/-
Port of the Prove2Me accepted proof for `rieger_nontrivial_collision_bound`.

Original: Prove2Me theorem id 214ddba6-65b7-5597-b8b8-c6f388b3da20,
submission 261b35b6-b735-4eee-a5f8-e9f7c2708ac0, mission 5670f005-d30f-4f07-8e5e-f83af0c7f59f,
accepted 2026-12-23 by Nickrobbins95. Apache 2.0 per Prove2Me terms.
Original environment: Lean v4.33.1. Ported to Lean 4.35.0 / Mathlib v4.35.0.
Full credit for the proof to Nickrobbins95; the lab ported it mechanically and fixed 4.35 renames.

This file does NOT import Decomp577d. It defines helpers (definitions and theorems tagged
`_t13709` or `_v7k2`) that are imported by Decomp577d.lean to close the open leaf.
-/
import Mathlib
import LeanLab.PNTSieve.Selberg
import LeanLab.PNTSieve.SelbergBounds
import LeanLab.Hathi2021.Decomp570a
import LeanLab.Hathi2021.Decomp577b

/-!
# Port of the Prove2Me accepted proof of `rieger_nontrivial_collision_bound`

The Prove2Me development (namespace `PSQ` there) proves `final_bound`, an unweighted bound on
`Q.quadratic collision counts` reduced to `SelbergSieve.selberg_bound_simple`, which the lab holds
in `LeanLab/PNTSieve/Selberg.lean`. Every declaration here keeps its Prove2Me shape; new names
end in `_t13709` (definitions ported earlier) or `_v7k2` (everything else).
-/

open Finset Real
open LeanLab.PNTSieve.SelbergSieve LeanLab.PNTSieve.SelbergSieve.UpperBoundSieve
open ArithmeticFunction
open Nat
open LeanLab.Hathi2021.Decomp319a

set_option autoImplicit false

namespace PSQ_t13709


/-- Weighted sum over the subsets of `P` whose product is at most `B`. -/
noncomputable def H_t13709 (P : Finset ℕ) (h : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ s ∈ P.powerset, if ((∏ p ∈ s, p : ℕ) : ℝ) ≤ B then ∏ p ∈ s, h p else 0

/-- `rr n = ∏_{p ∣ n} p / (p - 1) = n / φ(n)`. -/
noncomputable def rr_t13709 (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))

/-- The constant of the `K`-th moment. -/
noncomputable def cK_t13709 (K : ℕ) : ℝ := 2 * (2 ^ K - 1)

noncomputable def CQ_t13709 (K : ℕ) : ℝ := 3 * Real.exp (8 * K + cK_t13709 K * 2) + 18 ^ K

noncomputable def CT_t13709 : ℝ := 10 * Real.exp (cK_t13709 20) + 2 * CQ_t13709 20 + 4

/-- `Rac a c = rr a * rr c * rr (a - c + (c - a)) * rr (a + c) * rr (a ^ 2 + c ^ 2)`. -/
noncomputable def Rac_t13709 (a c : ℕ) : ℝ :=
  rr_t13709 a * rr_t13709 c * rr_t13709 (a - c + (c - a)) * rr_t13709 (a + c) * rr_t13709 (a ^ 2 + c ^ 2)

/-- `Hs W = ∑_{m=1}^W 1/m`. -/
noncomputable def Hs_t13709 (W : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 W, 1 / (m : ℝ)

/-- `Es W = (W^8)^3 + 4*(2W+1)`. -/
noncomputable def Es_t13709 (W : ℕ) : ℝ := ((W : ℝ) ^ 8) ^ 3 + 4 * (2 * W + 1)


/-!
# LL_Decomp577d.rieger_nontrivial_collision_bound, as a reduction to `selberg_bound_simple`

The library (namespace `PSQ`) proves `final_bound_v7k2`, which takes the exact statement of
`selberg_bound_simple` as a hypothesis; `solution_v7k2` applies it.
-/

-- ===== PSQ_SLB_comb =====
/-!
# PSQ: the four-dimensional lower bound for the Selberg sum (combinatorial part)

`H_t13709 P h B` is the sum, over the subsets `s` of a finite set `P` of positive integers whose product is at most `B`,
of `∏ p ∈ s, h p`. For the Selberg sieve with sifting primes `P` and `ν p = 4 / p` the Selberg sum is
`H_t13709 P (fun p => 4 / (p - 4)) y` (squarefree `l ∣ ∏ P` correspond to subsets of `P`).
Main result `slb4_v7k2`: `H_t13709 P (1/(p-1)) W ^ 4 ≤ H_t13709 P (4/(p-4)) (W ^ 4)` when every element of `P` is at least `5`.
-/

set_option autoImplicit false

open Finset


theorem H_nonneg_v7k2 (P : Finset ℕ) (h : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p) (B : ℝ) :
    0 ≤ H_t13709 P h B := by
  unfold H_t13709
  apply Finset.sum_nonneg
  intro s hs
  split_ifs
  · exact Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hs hp))
  · exact le_refl 0

theorem H_mono_v7k2 (P : Finset ℕ) (h : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p) {B B' : ℝ} (hB : B ≤ B') :
    H_t13709 P h B ≤ H_t13709 P h B' := by
  unfold H_t13709
  apply Finset.sum_le_sum
  intro s hs
  have h0 : 0 ≤ ∏ p ∈ s, h p :=
    Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hs hp))
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans hB) h2
  · exact h0
  · exact le_refl _

theorem H_empty_v7k2 (h : ℕ → ℝ) (B : ℝ) : H_t13709 ∅ h B = if (1 : ℝ) ≤ B then 1 else 0 := by
  simp only [H_t13709, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one]

theorem H_insert_v7k2 (P : Finset ℕ) (h : ℕ → ℝ) (q : ℕ) (hq : q ∉ P) (hq0 : 0 < q) (B : ℝ) :
    H_t13709 (insert q P) h B = H_t13709 P h B + h q * H_t13709 P h (B / q) := by
  unfold H_t13709
  rw [Finset.sum_powerset_insert hq, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hqt : q ∉ t := fun h' => hq (Finset.mem_powerset.mp ht h')
  rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have key : (((q * ∏ p ∈ t, p : ℕ)) : ℝ) ≤ B ↔ ((∏ p ∈ t, p : ℕ) : ℝ) ≤ B / q := by
    rw [le_div_iff₀ hq']
    push_cast
    constructor <;> intro h' <;> linarith [mul_comm (q : ℝ) (∏ p ∈ t, (p : ℝ))]
  by_cases hc : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ B / q
  · rw [if_pos (key.mpr hc), if_pos hc]
  · rw [if_neg (fun h' => hc (key.mp h')), if_neg hc, mul_zero]

/-- The bilinear step: if `h₁ p + h₂ p + h₁ p * h₂ p ≤ G p` on `P`, then
`H_t13709 P h₁ B₁ * H_t13709 P h₂ B₂ ≤ H_t13709 P G (B₁ * B₂)`. -/
theorem H_bilinear_v7k2 (h1 h2 G : ℕ → ℝ) (P : Finset ℕ) :
    (∀ p ∈ P, 1 ≤ p) → (∀ p ∈ P, 0 ≤ h1 p) → (∀ p ∈ P, 0 ≤ h2 p) →
    (∀ p ∈ P, h1 p + h2 p + h1 p * h2 p ≤ G p) →
    ∀ B1 B2 : ℝ, 0 ≤ B1 → 0 ≤ B2 → H_t13709 P h1 B1 * H_t13709 P h2 B2 ≤ H_t13709 P G (B1 * B2) := by
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _ _ B1 B2 _ hB2
    rw [H_empty_v7k2, H_empty_v7k2, H_empty_v7k2]
    by_cases c1 : (1 : ℝ) ≤ B1
    · by_cases c2 : (1 : ℝ) ≤ B2
      · have : (1 : ℝ) ≤ B1 * B2 := by nlinarith
        rw [if_pos c1, if_pos c2, if_pos this]; norm_num
      · rw [if_neg c2, mul_zero]; split_ifs <;> norm_num
    · rw [if_neg c1, zero_mul]; split_ifs <;> norm_num
  | @insert q P hq ih =>
    intro hP hh1 hh2 hG B1 B2 hB1 hB2
    have hP' : ∀ p ∈ P, 1 ≤ p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hh1' : ∀ p ∈ P, 0 ≤ h1 p := fun p hp => hh1 p (Finset.mem_insert_of_mem hp)
    have hh2' : ∀ p ∈ P, 0 ≤ h2 p := fun p hp => hh2 p (Finset.mem_insert_of_mem hp)
    have hG' : ∀ p ∈ P, h1 p + h2 p + h1 p * h2 p ≤ G p :=
      fun p hp => hG p (Finset.mem_insert_of_mem hp)
    have hGn : ∀ p ∈ P, 0 ≤ G p := fun p hp => by
      have := hG' p hp; have := hh1' p hp; have := hh2' p hp; nlinarith
    have IH := ih hP' hh1' hh2' hG'
    have hq1 : 1 ≤ q := hP q (Finset.mem_insert_self q P)
    have h1q : 0 ≤ h1 q := hh1 q (Finset.mem_insert_self q P)
    have h2q : 0 ≤ h2 q := hh2 q (Finset.mem_insert_self q P)
    have hGq := hG q (Finset.mem_insert_self q P)
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hq0 : (0 : ℝ) < q := by linarith
    rw [H_insert_v7k2 P h1 q hq (by omega) B1, H_insert_v7k2 P h2 q hq (by omega) B2,
      H_insert_v7k2 P G q hq (by omega) (B1 * B2)]
    have hB1q : 0 ≤ B1 / q := div_nonneg hB1 hq0.le
    have hB2q : 0 ≤ B2 / q := div_nonneg hB2 hq0.le
    have e1 := IH B1 B2 hB1 hB2
    have e2 : H_t13709 P h1 (B1 / q) * H_t13709 P h2 B2 ≤ H_t13709 P G (B1 * B2 / q) := by
      have := IH (B1 / q) B2 hB1q hB2
      rwa [div_mul_eq_mul_div] at this
    have e3 : H_t13709 P h1 B1 * H_t13709 P h2 (B2 / q) ≤ H_t13709 P G (B1 * B2 / q) := by
      have := IH B1 (B2 / q) hB1 hB2q
      rwa [← mul_div_assoc] at this
    have e4 : H_t13709 P h1 (B1 / q) * H_t13709 P h2 (B2 / q) ≤ H_t13709 P G (B1 * B2 / q) := by
      have := IH (B1 / q) (B2 / q) hB1q hB2q
      refine this.trans (H_mono_v7k2 P G hGn ?_)
      have hx : 0 ≤ B1 * B2 / q := div_nonneg (mul_nonneg hB1 hB2) hq0.le
      calc B1 / q * (B2 / q) = (B1 * B2 / q) / q := by ring
        _ ≤ B1 * B2 / q := div_le_self hx hqR
    have hF1 : 0 ≤ H_t13709 P G (B1 * B2 / q) := H_nonneg_v7k2 P G hGn _
    calc (H_t13709 P h1 B1 + h1 q * H_t13709 P h1 (B1 / q)) * (H_t13709 P h2 B2 + h2 q * H_t13709 P h2 (B2 / q))
        = H_t13709 P h1 B1 * H_t13709 P h2 B2 + h1 q * (H_t13709 P h1 (B1 / q) * H_t13709 P h2 B2)
          + h2 q * (H_t13709 P h1 B1 * H_t13709 P h2 (B2 / q))
          + (h1 q * h2 q) * (H_t13709 P h1 (B1 / q) * H_t13709 P h2 (B2 / q)) := by ring
      _ ≤ H_t13709 P G (B1 * B2) + h1 q * H_t13709 P G (B1 * B2 / q) + h2 q * H_t13709 P G (B1 * B2 / q)
          + (h1 q * h2 q) * H_t13709 P G (B1 * B2 / q) :=
        add_le_add (add_le_add (add_le_add e1 (mul_le_mul_of_nonneg_left e2 h1q))
          (mul_le_mul_of_nonneg_left e3 h2q)) (mul_le_mul_of_nonneg_left e4 (mul_nonneg h1q h2q))
      _ = H_t13709 P G (B1 * B2) + (h1 q + h2 q + h1 q * h2 q) * H_t13709 P G (B1 * B2 / q) := by ring
      _ ≤ H_t13709 P G (B1 * B2) + G q * H_t13709 P G (B1 * B2 / q) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hGq hF1) _

/-- The four-fold step: `H_t13709 P h B ^ 4 ≤ H_t13709 P G (B ^ 4)` when `(1 + h p) ^ 4 - 1 ≤ G p` on `P`. -/
theorem H_four_v7k2 (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (h G : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p)
    (hG : ∀ p ∈ P, (1 + h p) ^ 4 - 1 ≤ G p) (B : ℝ) (hB : 0 ≤ B) :
    H_t13709 P h B ^ 4 ≤ H_t13709 P G (B ^ 4) := by
  set G2 : ℕ → ℝ := fun p => 2 * h p + h p ^ 2 with hG2def
  have hG2n : ∀ p ∈ P, 0 ≤ G2 p := fun p hp => by
    have := hh p hp; simp only [hG2def]; positivity
  have s1 : H_t13709 P h B * H_t13709 P h B ≤ H_t13709 P G2 (B * B) :=
    H_bilinear_v7k2 h h G2 P hP hh hh (fun p _ => le_of_eq (by simp only [hG2def]; ring)) B B hB hB
  have s2 : H_t13709 P G2 (B * B) * H_t13709 P G2 (B * B) ≤ H_t13709 P G ((B * B) * (B * B)) :=
    H_bilinear_v7k2 G2 G2 G P hP hG2n hG2n (fun p hp => by
      have := hG p hp
      have e : G2 p + G2 p + G2 p * G2 p = (1 + h p) ^ 4 - 1 := by simp only [hG2def]; ring
      linarith) (B * B) (B * B) (mul_nonneg hB hB) (mul_nonneg hB hB)
  have n1 : 0 ≤ H_t13709 P h B := H_nonneg_v7k2 P h hh B
  have n2 : 0 ≤ H_t13709 P h B * H_t13709 P h B := mul_nonneg n1 n1
  calc H_t13709 P h B ^ 4 = (H_t13709 P h B * H_t13709 P h B) * (H_t13709 P h B * H_t13709 P h B) := by ring
    _ ≤ H_t13709 P G2 (B * B) * H_t13709 P G2 (B * B) := mul_le_mul s1 s1 n2 (n2.trans s1)
    _ ≤ H_t13709 P G ((B * B) * (B * B)) := s2
    _ = H_t13709 P G (B ^ 4) := by ring_nf

theorem weight_ineq_v7k2 (x : ℝ) (hx : 5 ≤ x) : (1 + 1 / (x - 1)) ^ 4 - 1 ≤ 4 / (x - 4) := by
  have h1 : 0 < x - 1 := by linarith
  have h4 : 0 < x - 4 := by linarith
  have e : 1 + 1 / (x - 1) = x / (x - 1) := by field_simp; ring
  rw [e, div_pow, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) h4]
  have hq : 0 ≤ 6 * x ^ 2 - 4 * x + 1 := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) hq]

/-- **Lower bound for the four-dimensional Selberg sum.** -/
theorem slb4_v7k2 (P : Finset ℕ) (hP : ∀ p ∈ P, 5 ≤ p) (W : ℝ) (hW : 0 ≤ W) :
    H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) W ^ 4 ≤ H_t13709 P (fun p => 4 / ((p : ℝ) - 4)) (W ^ 4) := by
  apply H_four_v7k2 P (fun p hp => by have := hP p hp; omega) _ _ _ _ W hW
  · intro p hp
    have : (5 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  · intro p hp
    exact weight_ineq_v7k2 p (by exact_mod_cast hP p hp)


-- ===== PSQ_SLB_kappa1 =====
/-!
# PSQ: the one-dimensional lower bound `H_t13709 P (1/(p-1)) N ≥ ∏_{p ∣ D₀} (1 - 1/p) · ∑_{m ≤ N} 1/m`

`P` is any finite set of primes not dividing `D₀` that contains every prime `≤ N` not dividing `D₀`.
-/

set_option autoImplicit false

open Finset


/-- Multiples of `q` in a reciprocal sum. -/
theorem sum_dvd_split_v7k2 (A : ℕ → Prop) [DecidablePred A] (q N : ℕ) (hq : 0 < q) :
    ∑ m ∈ (Icc 1 N).filter (fun m => A m ∧ q ∣ m), (1 / (m : ℝ)) =
      (1 / (q : ℝ)) * ∑ k ∈ (Icc 1 (N / q)).filter (fun k => A (q * k)), (1 / (k : ℝ)) := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun k => q * k) (fun m => m / q)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    refine ⟨⟨?_, ?_⟩, hk.2, dvd_mul_right q k⟩
    · nlinarith [hk.1.1]
    · calc q * k ≤ q * (N / q) := Nat.mul_le_mul_left q hk.1.2
        _ ≤ N := Nat.mul_div_le N q
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, hA, ⟨c, rfl⟩⟩ := hm
    rw [Nat.mul_div_cancel_left c hq]
    refine ⟨⟨?_, ?_⟩, hA⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · simp [h] at h1
      · exact h
    · exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact h2)
  · intro k _
    simp [Nat.mul_div_cancel_left k hq]
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2.2
  · intro k _
    rw [Nat.cast_mul, one_div_mul_one_div]

theorem sum_split_dvd_v7k2 (A : ℕ → Prop) [DecidablePred A] (q N : ℕ) :
    ∑ m ∈ (Icc 1 N).filter A, (1 / (m : ℝ)) =
      ∑ m ∈ (Icc 1 N).filter (fun m => A m ∧ ¬ q ∣ m), (1 / (m : ℝ)) +
      ∑ m ∈ (Icc 1 N).filter (fun m => A m ∧ q ∣ m), (1 / (m : ℝ)) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Icc 1 N).filter A) (fun m => q ∣ m),
    Finset.filter_filter, Finset.filter_filter, add_comm]

theorem recip_sum_nonneg_v7k2 (s : Finset ℕ) : 0 ≤ ∑ m ∈ s, (1 / (m : ℝ)) :=
  Finset.sum_nonneg (fun m _ => by positivity)

theorem recip_mono_v7k2 (A : ℕ → Prop) [DecidablePred A] {N N' : ℕ} (h : N ≤ N') :
    ∑ m ∈ (Icc 1 N).filter A, (1 / (m : ℝ)) ≤ ∑ m ∈ (Icc 1 N').filter A, (1 / (m : ℝ)) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h)
  · intro m _ _; positivity

theorem C_insert_v7k2 (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (q : ℕ) (hq : q.Prime) (hqR : q ∉ R)
    (N : ℕ) : (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) = (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ (insert q R), ¬ p ∣ m), (1 / (m : ℝ))) + (1 / (q : ℝ)) * (∑ m ∈ (Icc 1 (N / q)).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) := by
  rw [sum_split_dvd_v7k2 _ q N, sum_dvd_split_v7k2 _ q N hq.pos]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro m _
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto
  · congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro k _
    constructor
    · intro h p hp hpk
      exact h p hp (Dvd.dvd.mul_left hpk q)
    · intro h p hp hpk
      rcases (Nat.Prime.dvd_mul (hR p hp)).mp hpk with h1 | h1
      · have : p = q := (Nat.prime_dvd_prime_iff_eq (hR p hp) hq).mp h1
        exact hqR (this ▸ hp)
      · exact h p hp h1

theorem C_lower_v7k2 (R : Finset ℕ) : (∀ p ∈ R, p.Prime) →
    ∀ N : ℕ, (∏ p ∈ R, (1 - 1 / (p : ℝ))) * (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ m), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) := by
  induction R using Finset.induction_on with
  | empty => intro _ N; simp
  | @insert q R hqR ih =>
    intro hR N
    have hR' : ∀ p ∈ R, p.Prime := fun p hp => hR p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hR q (Finset.mem_insert_self q R)
    have e := C_insert_v7k2 R hR' q hq hqR N
    have hmono : (∑ m ∈ (Icc 1 (N / q)).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) := recip_mono_v7k2 _ (Nat.div_le_self N q)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hqinv : 0 ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h1 : (1 - 1 / (q : ℝ)) * (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ R, ¬ p ∣ m), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ (insert q R), ¬ p ∣ m), (1 / (m : ℝ))) := by
      have : 0 ≤ 1 / (q : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hmono this]
    rw [Finset.prod_insert hqR, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hR' N) hqinv).trans h1

theorem C_empty_v7k2 (N : ℕ) : (∑ m ∈ (Icc 1 N).filter (fun m => ∀ p ∈ (∅ : Finset ℕ), ¬ p ∣ m), (1 / (m : ℝ))) = ∑ m ∈ Icc 1 N, (1 / (m : ℝ)) := by
  congr 1
  apply Finset.filter_true_of_mem
  intro m _ p hp
  simp at hp

theorem Sm_insert_v7k2 (P : Finset ℕ) (q : ℕ) (hq : q.Prime) (hqP : q ∉ P) (N : ℕ) :
    (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors ⊆ (insert q P)), (1 / (m : ℝ))) = (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) + (1 / (q : ℝ)) * (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ (insert q P)), (1 / (m : ℝ))) := by
  rw [sum_split_dvd_v7k2 _ q N, sum_dvd_split_v7k2 _ q N hq.pos]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro m hm
    have hm0 : m ≠ 0 := by simp only [Finset.mem_Icc] at hm; omega
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases Finset.mem_insert.mp (h1 hp) with h | h
      · exact absurd (h ▸ (Nat.mem_primeFactors.mp hp).2.1) h2
      · exact h
    · intro h
      refine ⟨h.trans (Finset.subset_insert q P), fun hqm => hqP (h ?_)⟩
      exact Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩
  · congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro k hk
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    rw [Nat.primeFactors_mul hq.ne_zero hk0, hq.primeFactors, Finset.union_subset_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by simp, h⟩

theorem Sm_le_v7k2 (P : Finset ℕ) (q : ℕ) (hq : q.Prime) (hqP : q ∉ P) (N : ℕ) :
    (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors ⊆ (insert q P)), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) + (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) / ((q : ℝ) - 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · have hlt : N / q < N := Nat.div_lt_self hpos hq.one_lt
      have e := Sm_insert_v7k2 P q hq hqP N
      have i1 := ih (N / q) hlt
      have hmono : (∑ m ∈ (Icc 1 (N / q / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) := recip_mono_v7k2 _ (Nat.div_le_self _ q)
      have hx : 0 ≤ (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) := recip_sum_nonneg_v7k2 _
      have hqpos : (0 : ℝ) < q := by linarith
      rw [e]
      have step : (1 / (q : ℝ)) * (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ (insert q P)), (1 / (m : ℝ))) ≤ (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) / ((q : ℝ) - 1) := by
        calc (1 / (q : ℝ)) * (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ (insert q P)), (1 / (m : ℝ)))
            ≤ (1 / (q : ℝ)) * ((∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) + (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) / ((q : ℝ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact i1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hmono hq1.le))
          _ = (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) / ((q : ℝ) - 1) := by
              field_simp
              ring
      linarith

theorem H_ge_Sm_v7k2 (P : Finset ℕ) : (∀ p ∈ P, p.Prime) →
    ∀ N : ℕ, (∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) ≤ H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) N := by
  induction P using Finset.induction_on with
  | empty =>
    intro _ N
    rw [H_empty_v7k2]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp; norm_num
    · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      rw [if_pos hN]
      have : (Icc 1 N).filter (fun m => m.primeFactors ⊆ (∅ : Finset ℕ)) = {1} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
          Nat.primeFactors_eq_empty, Finset.mem_singleton]
        omega
      rw [this]; simp
  | @insert q P hqP ih =>
    intro hP N
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hhn : ∀ p ∈ P, 0 ≤ (fun p : ℕ => 1 / ((p : ℝ) - 1)) p := fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hP' p hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    rw [H_insert_v7k2 P _ q hqP hq.pos]
    have a1 := Sm_le_v7k2 P q hq hqP N
    have a2 := ih hP' N
    have a3 := ih hP' (N / q)
    have a4 : H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) ((N / q : ℕ) : ℝ) ≤
        H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) ((N : ℝ) / q) :=
      H_mono_v7k2 P _ hhn (Nat.cast_div_le)
    have a5 : (∑ m ∈ (Icc 1 (N / q)).filter (fun m => m.primeFactors ⊆ P), (1 / (m : ℝ))) / ((q : ℝ) - 1) ≤
        1 / ((q : ℝ) - 1) * H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) ((N : ℝ) / q) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (a3.trans a4) (by positivity)
    linarith

/-- **One-dimensional lower bound.** -/
theorem slb1_v7k2 (D0 N : ℕ) (hD0 : D0 ≠ 0) (P : Finset ℕ) (hPp : ∀ p ∈ P, p.Prime) (hPc : ∀ p ∈ P, ¬ p ∣ D0)
    (hPall : ∀ p : ℕ, p.Prime → p ≤ N → ¬ p ∣ D0 → p ∈ P) :
    (∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 N, (1 / (m : ℝ)) ≤
      H_t13709 P (fun p => 1 / ((p : ℝ) - 1)) N := by
  rw [← C_empty_v7k2]
  refine (C_lower_v7k2 D0.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) N).trans ?_
  refine le_of_eq_of_le ?_ (H_ge_Sm_v7k2 P hPp N)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro m hm
  simp only [Finset.mem_Icc] at hm
  constructor
  · intro h p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    refine hPall p hpp ((Nat.le_of_dvd (by omega) hpm).trans hm.2) ?_
    intro hpD
    exact h p (Nat.mem_primeFactors.mpr ⟨hpp, hpD, hD0⟩) hpm
  · intro h p hp hpm
    have hpD := (Nat.mem_primeFactors.mp hp).2.1
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hm0 : m ≠ 0 := by omega
    exact hPc p (h (Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm0⟩)) hpD


-- ===== PSQ_SLB_selberg =====
/-!
# PSQ: lower bound for the Selberg sum `S` of a sieve with `ν p = 4 / p`

`selbergSum_lower_v7k2`: if the sifting primes `Ps` are primes `≥ 5` not dividing `D₀`, contain every prime `≤ W`
not dividing `D₀`, `ν p = 4 / p` on `Ps`, and `W ^ 8 ≤ level`, then
`(∏_{p ∣ D₀} (1 - 1/p) · ∑_{m ≤ W} 1/m) ^ 4 ≤ S`.
-/

set_option autoImplicit false

open Finset


theorem selbergTerms_prod_v7k2 (s : BoundingSieve) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    selbergTerms s (∏ p ∈ t, p) = ∏ p ∈ t, (s.nu p * (1 / (1 - s.nu p))) := by
  rw [selbergTerms_apply, Nat.primeFactors_prod ht,
    ArithmeticFunction.IsMultiplicative.map_prod_of_prime s.nu_mult t ht,
    ← Finset.prod_mul_distrib]

theorem four_weight_v7k2 (p : ℕ) (hp : 5 ≤ p) :
    (4 / (p : ℝ)) * (1 / (1 - 4 / (p : ℝ))) = 4 / ((p : ℝ) - 4) := by
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by positivity
  have h4 : (p : ℝ) - 4 ≠ 0 := by linarith
  have e : (1 : ℝ) - 4 / p = ((p : ℝ) - 4) / p := by field_simp
  rw [e]
  field_simp

theorem selbergSum_ge_H_v7k2 (s : SelbergSieve) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (hP : s.prodPrimes = ∏ p ∈ Ps, p) (hν : ∀ p ∈ Ps, s.nu p = 4 / p) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : B ^ 2 ≤ s.level) :
    H_t13709 Ps (fun p => 4 / ((p : ℝ) - 4)) B ≤ selbergBoundingSum s := by
  have hprime : ∀ p ∈ Ps, p.Prime := fun p hp => (hPs p hp).1
  set g := selbergTerms s.toBoundingSieve with hg
  set F : ℕ → ℝ := fun l => if (l : ℝ) ≤ B then g l else 0 with hF
  set F' : ℕ → ℝ := fun l => if (l : ℝ) ^ 2 ≤ s.level then g l else 0 with hF'
  have hP0 : s.prodPrimes ≠ 0 := by
    rw [hP]; exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero)
  -- step 1: `H_t13709` as a sum of `F` over products of subsets
  have e1 : H_t13709 Ps (fun p => 4 / ((p : ℝ) - 4)) B = ∑ t ∈ Ps.powerset, F (∏ p ∈ t, p) := by
    unfold H_t13709
    apply Finset.sum_congr rfl
    intro t ht
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => hprime p (Finset.mem_powerset.mp ht hp)
    simp only [hF]
    congr 1
    rw [hg, selbergTerms_prod_v7k2 s.toBoundingSieve t ht']
    apply Finset.prod_congr rfl
    intro p hp
    have hpPs := Finset.mem_powerset.mp ht hp
    rw [hν p hpPs, four_weight_v7k2 p (hPs p hpPs).2]
  -- step 2: reindex by the products
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (Ps.powerset : Set (Finset ℕ)) := by
    intro t1 h1 t2 h2 he
    have h1' : ∀ p ∈ t1, p.Prime := fun p hp => hprime p (Finset.mem_powerset.mp h1 hp)
    have h2' : ∀ p ∈ t2, p.Prime := fun p hp => hprime p (Finset.mem_powerset.mp h2 hp)
    rw [← Nat.primeFactors_prod h1', ← Nat.primeFactors_prod h2']
    exact congrArg Nat.primeFactors he
  rw [e1, ← Finset.sum_image hinj]
  have hsub : Ps.powerset.image (fun t : Finset ℕ => ∏ p ∈ t, p) ⊆ s.prodPrimes.divisors := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
    rw [Nat.mem_divisors]
    refine ⟨?_, hP0⟩
    rw [hP]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  have gnn : ∀ l ∈ s.prodPrimes.divisors, 0 ≤ g l := fun l hl =>
    (selbergTerms_pos s.toBoundingSieve l (Nat.dvd_of_mem_divisors hl)).le
  have hFF : ∀ l ∈ s.prodPrimes.divisors, F l ≤ F' l := by
    intro l hl
    simp only [hF, hF']
    by_cases c : (l : ℝ) ≤ B
    · have : (l : ℝ) ^ 2 ≤ s.level := by
        have hl0 : (0 : ℝ) ≤ l := by positivity
        nlinarith
      rw [if_pos c, if_pos this]
    · rw [if_neg c]; split_ifs
      · exact gnn l hl
      · exact le_refl 0
  calc ∑ l ∈ Ps.powerset.image (fun t : Finset ℕ => ∏ p ∈ t, p), F l
      ≤ ∑ l ∈ Ps.powerset.image (fun t : Finset ℕ => ∏ p ∈ t, p), F' l :=
        Finset.sum_le_sum (fun l hl => hFF l (hsub hl))
    _ ≤ ∑ l ∈ s.prodPrimes.divisors, F' l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro l hl _
        simp only [hF']
        split_ifs
        · exact gnn l hl
        · exact le_refl 0
    _ = selbergBoundingSum s := by
        unfold selbergBoundingSum
        rfl

/-- **Lower bound for the Selberg sum with `ν p = 4 / p`.** -/
theorem selbergSum_lower_v7k2 (s : SelbergSieve) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (hP : s.prodPrimes = ∏ p ∈ Ps, p) (hν : ∀ p ∈ Ps, s.nu p = 4 / p) (D0 W : ℕ) (hD0 : D0 ≠ 0)
    (hc : ∀ p ∈ Ps, ¬ p ∣ D0) (hall : ∀ p : ℕ, p.Prime → p ≤ W → ¬ p ∣ D0 → p ∈ Ps)
    (hW : ((W : ℝ) ^ 4) ^ 2 ≤ s.level) :
    ((∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 W, (1 / (m : ℝ))) ^ 4 ≤
      selbergBoundingSum s := by
  have hprime : ∀ p ∈ Ps, p.Prime := fun p hp => (hPs p hp).1
  have hbase : 0 ≤ (∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 W, (1 / (m : ℝ)) := by
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · exact recip_sum_nonneg_v7k2 _
  have a1 := slb1_v7k2 D0 W hD0 Ps hprime hc hall
  have a2 := slb4_v7k2 Ps (fun p hp => (hPs p hp).2) (W : ℝ) (by positivity)
  have a3 := selbergSum_ge_H_v7k2 s Ps hPs hP hν ((W : ℝ) ^ 4) (by positivity) hW
  exact (pow_le_pow_left₀ hbase a1 4).trans (a2.trans a3)


-- ===== PSQ_CRT_count =====
/-!
# PSQ: counting `x < Y` with `d ∣ N x` (Chinese remainder theorem)

For `N : ℕ → ℤ` whose divisibility by `m` depends only on `x % m` (true for integer polynomials),
`((range d`).filter (fun r => (d` : ℤ) ∣ N r)) is the set of residues `r < d` with `d ∣ N r`.
* `card_rootsMod_prod_v7k2`: for a finite set `t` of primes, `#((range (∏ t)).filter (fun r => ((∏ t) : ℤ) ∣ N r)) = ∏_{p ∈ t} #((range p`.).filter (fun r => (p`. : ℤ) ∣ N r))
* `count_dvd_v7k2`: `|#{x < Y : d ∣ N x} - #((range d).filter (fun r => (d : ℤ) ∣ N r)) · Y / d| ≤ #((range d`.).filter (fun r => (d`. : ℤ) ∣ N r))
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Finset



theorem card_rootsMod_mul_v7k2 (N : ℕ → ℤ) (hN : (∀ m x : ℕ, ((m : ℤ) ∣ N x ↔ (m : ℤ) ∣ N (x % m)))) {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (((range (a * b)).filter (fun r => (Nat.cast (a * b) : ℤ) ∣ N r))).card = (((range a).filter (fun r => (a : ℤ) ∣ N r))).card * (((range b).filter (fun r => (b : ℤ) ∣ N r))).card := by
  rw [← Finset.card_product]
  apply Finset.card_nbij' (fun r => (r % a, r % b))
    (fun q => (Nat.chineseRemainder hab q.1 q.2 : ℕ))
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
    have hA : (a : ℤ) ∣ N r :=
      (show (a : ℤ) ∣ ((a * b : ℕ) : ℤ) by push_cast; exact dvd_mul_right _ _).trans hr.2
    have hB : (b : ℤ) ∣ N r :=
      (show (b : ℤ) ∣ ((a * b : ℕ) : ℤ) by push_cast; exact dvd_mul_left _ _).trans hr.2
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero ha), (hN a r).mp hA⟩,
      ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hb), (hN b r).mp hB⟩⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hq ⊢
    obtain ⟨⟨hu, hAu⟩, ⟨hv, hBv⟩⟩ := hq
    set k := Nat.chineseRemainder hab q.1 q.2 with hk
    have k1 : (k : ℕ) % a = q.1 := by rw [k.2.1]; exact Nat.mod_eq_of_lt hu
    have k2 : (k : ℕ) % b = q.2 := by rw [k.2.2]; exact Nat.mod_eq_of_lt hv
    refine ⟨Nat.chineseRemainder_lt_mul hab q.1 q.2 ha hb, ?_⟩
    have hA : (a : ℤ) ∣ N k := (hN a k).mpr (by rw [k1]; exact hAu)
    have hB : (b : ℤ) ∣ N k := (hN b k).mpr (by rw [k2]; exact hBv)
    have := IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hab) hA hB
    push_cast
    exact this
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    set k := Nat.chineseRemainder hab (r % a) (r % b) with hk
    have e1 : (k : ℕ) ≡ r [MOD a] := k.2.1.trans (Nat.mod_modEq r a)
    have e2 : (k : ℕ) ≡ r [MOD b] := k.2.2.trans (Nat.mod_modEq r b)
    have e := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨e1, e2⟩
    have hk' : (k : ℕ) < a * b := Nat.chineseRemainder_lt_mul hab _ _ ha hb
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hr.1] at e
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hq
    set k := Nat.chineseRemainder hab q.1 q.2 with hk
    have k1 : (k : ℕ) % a = q.1 := by rw [k.2.1]; exact Nat.mod_eq_of_lt hq.1.1
    have k2 : (k : ℕ) % b = q.2 := by rw [k.2.2]; exact Nat.mod_eq_of_lt hq.2.1
    show ((k : ℕ) % a, (k : ℕ) % b) = q
    exact Prod.ext k1 k2

theorem card_rootsMod_prod_v7k2 (N : ℕ → ℤ) (hN : (∀ m x : ℕ, ((m : ℤ) ∣ N x ↔ (m : ℤ) ∣ N (x % m)))) (t : Finset ℕ) :
    (∀ p ∈ t, p.Prime) → (((range (∏ p ∈ t, p)).filter (fun r => (Nat.cast (∏ p ∈ t, p) : ℤ) ∣ N r))).card = ∏ p ∈ t, (((range p).filter (fun r => (p : ℤ) ∣ N r))).card := by
  induction t using Finset.induction_on with
  | empty => intro _; simp []
  | @insert q t hqt ih =>
    intro ht
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := ht q (Finset.mem_insert_self q t)
    rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hq (ht' p hp)).mpr (fun h => hqt (h ▸ hp)))
    have hne : (∏ p ∈ t, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (ht' p hp).ne_zero)
    rw [card_rootsMod_mul_v7k2 N hN hcop hq.ne_zero hne, ih ht']

theorem count_residue_v7k2 (Y d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((range Y).filter (fun x => x % d = r)).card : ℝ) - (Y : ℝ) / d| ≤ 1 := by
  have e : ((range Y).filter (fun x => x % d = r)).card = Y.count (· ≡ r [MOD d]) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro x _
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  rw [e, Nat.count_modEq_card _ hd]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / d := Nat.cast_div_le
  have h2 : (Y : ℝ) / d - 1 ≤ ((Y / d : ℕ) : ℝ) := by
    have hY : (Y : ℝ) ≤ d * ((Y / d : ℕ) : ℝ) + d := by
      have := Nat.div_add_mod Y d
      have hm := Nat.mod_lt Y hd
      have : (Y : ℝ) = d * ((Y / d : ℕ) : ℝ) + ((Y % d : ℕ) : ℝ) := by exact_mod_cast this.symm
      have : ((Y % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hm.le
      linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith
  push_cast
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith

theorem count_dvd_v7k2 (N : ℕ → ℤ) (hN : (∀ m x : ℕ, ((m : ℤ) ∣ N x ↔ (m : ℤ) ∣ N (x % m)))) (d Y : ℕ) (hd : 0 < d) :
    |(((range Y).filter (fun x => (d : ℤ) ∣ N x)).card : ℝ) -
        (((range d).filter (fun r => (d : ℤ) ∣ N r))).card * ((Y : ℝ) / d)| ≤ (((range d).filter (fun r => (d : ℤ) ∣ N r))).card := by
  have hmaps : ∀ x ∈ (range Y).filter (fun x => (d : ℤ) ∣ N x), x % d ∈ ((range d).filter (fun r => (d : ℤ) ∣ N r)) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hd, (hN d x).mp hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ ((range d).filter (fun r => (d : ℤ) ∣ N r)),
      (((range Y).filter (fun x => (d : ℤ) ∣ N x)).filter (fun x => x % d = r)).card =
        ((range Y).filter (fun x => x % d = r)).card := by
    intro r hr
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(hN d x).mpr ?_, h⟩
      rw [h]; exact hr.2
  rw [Finset.sum_congr rfl hfib]
  push_cast
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ ((range d).filter (fun r => (d : ℤ) ∣ N r)), ((((range Y).filter (fun x => x % d = r)).card : ℝ) - (Y : ℝ) / d)|
      ≤ ∑ r ∈ ((range d).filter (fun r => (d : ℤ) ∣ N r)), |(((range Y).filter (fun x => x % d = r)).card : ℝ) - (Y : ℝ) / d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ ((range d).filter (fun r => (d : ℤ) ∣ N r)), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact count_residue_v7k2 Y d r hd hr.1
    _ = (((range d).filter (fun r => (d : ℤ) ∣ N r))).card := by simp


-- ===== PSQ_roots4 =====
/-!
# PSQ: four linear forms have exactly `4 ^ #t` roots modulo `∏ t` at good primes

`(∏ i, (α i * x + β i)) = ∏ i, (α i * x + β i)`. At a prime `p` dividing no `α i` and no `α i β j - α j β i` (`i ≠ j`)
the four roots `-β i / α i` in `ZMod p` are distinct, so `#((range p).filter (fun r => (p : ℤ) ∣ ((fun x : ℕ => ∏ i, (α i * x + β i))) r)) = 4`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Finset


theorem N4_periodic_v7k2 (α β : Fin 4 → ℤ) :
    (∀ m x : ℕ, ((m : ℤ) ∣ (fun t : ℕ => ∏ i, (α i * t + β i)) x ↔ (m : ℤ) ∣ (fun t : ℕ => ∏ i, (α i * t + β i)) (x % m))) := by
  intro m x
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  · have : NeZero m := ⟨hm.ne'⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ZMod.natCast_mod]

theorem card_rootsMod_N4_v7k2 (α β : Fin 4 → ℤ) (p : ℕ) (hp : p.Prime) (hα : ∀ i, ¬ (p : ℤ) ∣ α i)
    (hd : ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i)) :
    (((range p).filter (fun r => (p : ℤ) ∣ ((fun x : ℕ => ∏ i, (α i * x + β i))) r))).card = 4 := by
  have := Fact.mk hp
  set rt : Fin 4 → ZMod p := fun i => -(β i : ZMod p) / (α i : ZMod p) with hrt
  have hα' : ∀ i, (α i : ZMod p) ≠ 0 := fun i h =>
    hα i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hinj : Function.Injective rt := by
    intro i j hij
    by_contra hne
    apply hd i j hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [hrt] at hij
    rw [div_eq_div_iff (hα' i) (hα' j)] at hij
    linear_combination hij
  have hcard : (((range p).filter (fun r => (p : ℤ) ∣ ((fun x : ℕ => ∏ i, (α i * x + β i))) r))).card = (Finset.univ.image rt).card := by
    apply Finset.card_nbij' (fun r : ℕ => ((r : ℕ) : ZMod p)) (fun z : ZMod p => z.val)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      have h0 : (((∏ i, (α i * r + β i)) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr.2
      push_cast at h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0
      refine ⟨i, ?_⟩
      simp only [hrt]
      rw [div_eq_iff (hα' i)]
      linear_combination (-1 : ZMod p) * hi
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨i, rfl⟩ := hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have : (α i : ZMod p) * (-(β i : ZMod p) / (α i : ZMod p)) = -(β i : ZMod p) := by
        rw [mul_div_assoc', mul_neg, neg_div, mul_comm, mul_div_assoc, div_self (hα' i), mul_one]
      simp only [hrt]
      rw [this]; ring
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      exact ZMod.val_cast_of_lt hr.1
    · intro z _
      exact ZMod.natCast_zmod_val z
  rw [hcard, Finset.card_image_of_injective _ hinj]
  simp

/-- At a product of good primes the root count is `4 ^ #t`. -/
theorem card_rootsMod_N4_prod_v7k2 (α β : Fin 4 → ℤ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime)
    (hα : ∀ p ∈ t, ∀ i, ¬ (p : ℤ) ∣ α i)
    (hd : ∀ p ∈ t, ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i)) :
    (((range (∏ p ∈ t, p)).filter (fun r => (Nat.cast (∏ p ∈ t, p) : ℤ) ∣ ((fun x : ℕ => ∏ i, (α i * x + β i))) r))).card = 4 ^ t.card := by
  rw [card_rootsMod_prod_v7k2 _ (N4_periodic_v7k2 α β) t ht, Finset.prod_congr rfl
    (fun p hp => card_rootsMod_N4_v7k2 α β p (ht p hp) (hα p hp) (hd p hp)), Finset.prod_const]


-- ===== PSQ_sieve4 =====
/-!
# PSQ: Selberg upper bound for four linear forms prime at once

`sieve4_bound_v7k2`: given the statement of the site theorem `selberg_bound_simple`
(as the hypothesis `(∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)`), for four forms `α i * x + β i` with `α i ≥ 1` and a modulus `D₀`
(divisible by 2 and 3) outside of which the forms have four distinct roots,
`#{x < Y : all four |α i x + β i| prime} ≤ Y / (∏_{p ∣ D₀} (1 - 1/p) · ∑_{m ≤ W} 1/m) ^ 4 + y ^ 3 + 4 (2 W + 1)`
whenever `W ≥ 1` and `W ^ 8 ≤ y`.
-/

set_option autoImplicit false

open Finset


theorem sum_fiber_ite_v7k2 (Y : ℕ) (f : ℕ → ℕ) (vC : ℕ → Prop) [DecidablePred vC] :
    ∑ n ∈ (range Y).image f, (if vC n then (((range Y).filter (fun x => f x = n)).card : ℝ) else 0) =
      (((range Y).filter (fun x => vC (f x))).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (t := (range Y).image f)
      (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs with hc
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
    simp [hc]
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
    simp [hc]

theorem nu4_prime_v7k2 (p : ℕ) (hp : p.Prime) : (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ)) p) = 4 / p := by
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]

theorem mem_of_prime_dvd_prod_v7k2 (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ Ps, q) : p ∈ Ps := by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hPs q hq)).mp hpq]

theorem nu4_lt_one_v7k2 (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ ∏ q ∈ Ps, q) : (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ)) p) < 1 := by
  have h5 := (hPs p (mem_of_prime_dvd_prod_v7k2 Ps (fun q hq => (hPs q hq).1) p hp hd)).2
  have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
  rw [nu4_prime_v7k2 p hp, div_lt_one (by linarith)]
  linarith

theorem sieve4_sifted_v7k2 (α β : Fin 4 → ℤ) (Y : ℕ) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (y : ℝ) (hy : 1 ≤ y) :
    BoundingSieve.siftedSum (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) =
      (((range Y).filter (fun (x : ℕ) => Nat.Coprime (∏ p ∈ Ps, p) ((∏ i, (α i * x + β i))).natAbs)).card : ℝ) := by
  unfold BoundingSieve.siftedSum
  exact sum_fiber_ite_v7k2 Y _ (fun n => Nat.Coprime (∏ p ∈ Ps, p) n)

theorem sieve4_multSum_v7k2 (α β : Fin 4 → ℤ) (Y : ℕ) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (y : ℝ) (hy : 1 ≤ y) (d : ℕ) :
    BoundingSieve.multSum (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) d =
      (((range Y).filter (fun (x : ℕ) => (d : ℤ) ∣ (∏ i, (α i * x + β i)))).card : ℝ) := by
  unfold BoundingSieve.multSum
  rw [show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve.support =
    (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs) from rfl]
  refine (sum_fiber_ite_v7k2 Y (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs) (fun n => d ∣ n)).trans ?_
  congr 2
  apply Finset.filter_congr
  intro x _
  exact Int.natCast_dvd.symm

theorem omega_eq_card_v7k2 (d : ℕ) : ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- `|R_d| ≤ 4 ^ ω(d)` for `d ∣ ∏ Ps`. -/
theorem sieve4_rem_v7k2 (α β : Fin 4 → ℤ) (Y : ℕ) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (y : ℝ) (hy : 1 ≤ y)
    (hgood : ∀ p ∈ Ps, (∀ i, ¬ (p : ℤ) ∣ α i) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i))
    (d : ℕ) (hd : d ∣ ∏ p ∈ Ps, p) :
    |BoundingSieve.rem (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) d| ≤
      (4 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
  have hP0 : (∏ p ∈ Ps, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPs p hp).1.ne_zero)
  have hd0 : d ≠ 0 := fun h => hP0 (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have hsq : Squarefree d :=
    (LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1)).squarefree_of_dvd hd
  set t := d.primeFactors with ht
  have hdt : d = ∏ p ∈ t, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have htP : ∀ p ∈ t, p ∈ Ps := fun p hp =>
    mem_of_prime_dvd_prod_v7k2 Ps (fun q hq => (hPs q hq).1) p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  have htp : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hroots : ((((range d).filter (fun r => (d : ℤ) ∣ ((fun x : ℕ => ∏ i, (α i * x + β i))) r))).card : ℝ) = 4 ^ t.card := by
    rw [hdt, card_rootsMod_N4_prod_v7k2 α β t htp (fun p hp => (hgood p (htP p hp)).1)
      (fun p hp => (hgood p (htP p hp)).2)]
    push_cast; ring
  have hnu : (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ)) d) = 4 ^ t.card / d := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hd0, ← ht, Finset.prod_div_distrib,
      Finset.prod_const]
    congr 1
    conv_rhs => rw [hdt]
    push_cast; rfl
  have hmult := sieve4_multSum_v7k2 α β Y Ps hPs y hy d
  unfold BoundingSieve.rem
  rw [hmult]
  rw [show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve.nu = ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ)) from rfl,
    show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve.totalMass = (Y : ℝ) from rfl, hnu, omega_eq_card_v7k2,
    ← ht]
  have key := count_dvd_v7k2 ((fun x : ℕ => ∏ i, (α i * x + β i))) (N4_periodic_v7k2 α β) d Y (Nat.pos_of_ne_zero hd0)
  rw [hroots] at key
  have e : (4 : ℝ) ^ t.card / d * Y = 4 ^ t.card * ((Y : ℝ) / d) := by ring
  rw [e]
  exact key

/-- `12 ^ ω(d) ≤ d ^ 2` for `d` a product of primes `≥ 5`. -/
theorem twelve_pow_omega_le_v7k2 (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p) (d : ℕ)
    (hd : d ∣ ∏ p ∈ Ps, p) : (12 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d ≤ (d : ℝ) ^ 2 := by
  have hsq : Squarefree d :=
    (LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1)).squarefree_of_dvd hd
  have hdt : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  rw [omega_eq_card_v7k2]
  conv_rhs => rw [hdt]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
  intro p hp
  have hP0 : (∏ p ∈ Ps, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPs p hp).1.ne_zero)
  have hpPs := mem_of_prime_dvd_prod_v7k2 Ps (fun q hq => (hPs q hq).1) p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (hPs p hpPs).2
  nlinarith

/-- The error sum of the Selberg bound is at most `y ^ 3`. -/
theorem sieve4_err_v7k2 (α β : Fin 4 → ℤ) (Y : ℕ) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p)
    (y : ℝ) (hy : 1 ≤ y)
    (hgood : ∀ p ∈ Ps, (∀ i, ¬ (p : ℤ) ∣ α i) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i)) :
    (∑ d ∈ Nat.divisors ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).prodPrimes,
      if (d : ℝ) ≤ ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).level then
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) d|
      else 0) ≤ y ^ 3 := by
  rw [show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).prodPrimes = ∏ p ∈ Ps, p from rfl,
    show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).level = y from rfl]
  have hP0 : (∏ p ∈ Ps, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPs p hp).1.ne_zero)
  have h1 : ∀ d ∈ Nat.divisors (∏ p ∈ Ps, p),
      (if (d : ℝ) ≤ y then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) d| else 0) ≤
        if (d : ℝ) ≤ y then y ^ 2 else 0 := by
    intro d hdm
    have hd := Nat.dvd_of_mem_divisors hdm
    split_ifs with hdy
    · have r := sieve4_rem_v7k2 α β Y Ps hPs y hy hgood d hd
      have tw := twelve_pow_omega_le_v7k2 Ps hPs d hd
      have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
            |BoundingSieve.rem (s := ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy } : SelbergSieve).toBoundingSieve) d|
          ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d * 4 ^ ArithmeticFunction.cardDistinctFactors d :=
            mul_le_mul_of_nonneg_left r (by positivity)
        _ = 12 ^ ArithmeticFunction.cardDistinctFactors d := by rw [← mul_pow]; norm_num
        _ ≤ (d : ℝ) ^ 2 := tw
        _ ≤ y ^ 2 := pow_le_pow_left₀ h0 hdy 2
    · exact le_refl 0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Nat.divisors (∏ p ∈ Ps, p)).filter (fun d : ℕ => (d : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have hsub : (Nat.divisors (∏ p ∈ Ps, p)).filter (fun d : ℕ => (d : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero (fun h => hP0 (Nat.eq_zero_of_zero_dvd (h ▸ hd.1.1))), ?_⟩
      exact Nat.le_floor hd.2
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (((Nat.divisors (∏ p ∈ Ps, p)).filter (fun d : ℕ => (d : ℝ) ≤ y)).card : ℝ)
        ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ y := Nat.floor_le (by linarith)
  have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
  nlinarith

/-- Values `x < Y` at which one of the forms is at most `W` in absolute value: at most `4 (2 W + 1)`. -/
theorem small_forms_card_v7k2 (α β : Fin 4 → ℤ) (hα : ∀ i, 1 ≤ α i) (Y W : ℕ) :
    ((range Y).filter (fun x : ℕ => ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W)).card ≤ 4 * (2 * W + 1) := by
  have e : (range Y).filter (fun x : ℕ => ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W) =
      Finset.univ.biUnion (fun i => (range Y).filter (fun x : ℕ => (α i * (x : ℤ) + β i).natAbs ≤ W)) := by
    ext x
    simp
  rw [e]
  refine (Finset.card_biUnion_le).trans ?_
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      ((range Y).filter (fun x : ℕ => (α i * (x : ℤ) + β i).natAbs ≤ W)).card ≤ 2 * W + 1 := by
    intro i _
    have hmap : ∀ x ∈ (range Y).filter (fun x : ℕ => (α i * (x : ℤ) + β i).natAbs ≤ W),
        α i * (x : ℤ) + β i ∈ Icc (-(W : ℤ)) W := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Icc]
      have := hx.2
      omega
    have hinj : Set.InjOn (fun x : ℕ => α i * (x : ℤ) + β i)
        ((range Y).filter (fun x : ℕ => (α i * (x : ℤ) + β i).natAbs ≤ W) : Set ℕ) := by
      intro x _ x' _ hxx
      have h1 := hα i
      have : α i * (x : ℤ) = α i * x' := by simpa using hxx
      have := mul_left_cancel₀ (by omega : α i ≠ 0) this
      exact_mod_cast this
    have := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Int.card_Icc] at this
    omega
  refine (Finset.sum_le_sum hi).trans ?_
  simp

/-- If all four forms are primes `> W`, the product is coprime to every prime `≤ W`. -/
theorem coprime_of_large_primes_v7k2 (α β : Fin 4 → ℤ) (Ps : Finset ℕ) (W : ℕ)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ p ≤ W) (x : ℕ)
    (hx : ∀ i, (α i * (x : ℤ) + β i).natAbs.Prime ∧ W < (α i * (x : ℤ) + β i).natAbs) :
    Nat.Coprime (∏ p ∈ Ps, p) ((∏ i, (α i * x + β i))).natAbs := by
  apply Nat.Coprime.prod_left
  intro p hp
  rw [Nat.Prime.coprime_iff_not_dvd (hPs p hp).1]
  intro hdvd
  rw [← Int.natCast_dvd] at hdvd
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp (hPs p hp).1) _).mp hdvd
  rw [Int.natCast_dvd] at hi
  have := (Nat.prime_dvd_prime_iff_eq (hPs p hp).1 (hx i).1).mp hi
  have := (hx i).2
  have := (hPs p hp).2
  omega

/-- **Selberg upper bound for four linear forms prime at once** (from the site's `selberg_bound_simple`). -/
theorem sieve4_bound_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (α β : Fin 4 → ℤ) (hα : ∀ i, 1 ≤ α i) (D0 : ℕ)
    (hD0 : D0 ≠ 0) (h2 : 2 ∣ D0) (h3 : 3 ∣ D0)
    (hgood : ∀ p : ℕ, p.Prime → ¬ p ∣ D0 →
      (∀ i, ¬ (p : ℤ) ∣ α i) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i))
    (Y W : ℕ) (hW : 1 ≤ W) (y : ℝ) (hy : ((W : ℝ) ^ 4) ^ 2 ≤ y) :
    (((range Y).filter (fun x : ℕ => ∀ i, (α i * (x : ℤ) + β i).natAbs.Prime)).card : ℝ) ≤
      Y / ((∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 W, 1 / (m : ℝ)) ^ 4 +
        y ^ 3 + 4 * (2 * W + 1) := by
  set Ps := (range (W + 1)).filter (fun p => p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ D0) with hPsdef
  have hPs : ∀ p ∈ Ps, p.Prime ∧ 5 ≤ p := fun p hp => by
    rw [hPsdef, Finset.mem_filter] at hp; exact ⟨hp.2.1, hp.2.2.1⟩
  have hPsW : ∀ p ∈ Ps, p.Prime ∧ p ≤ W := fun p hp => by
    rw [hPsdef, Finset.mem_filter, Finset.mem_range] at hp; exact ⟨hp.2.1, by omega⟩
  have hPsD : ∀ p ∈ Ps, ¬ p ∣ D0 := fun p hp => by
    rw [hPsdef, Finset.mem_filter] at hp; exact hp.2.2.2
  have hall : ∀ p : ℕ, p.Prime → p ≤ W → ¬ p ∣ D0 → p ∈ Ps := by
    intro p hp hpW hpD
    rw [hPsdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hp, ?_, hpD⟩
    by_contra hlt
    have h2le := hp.two_le
    interval_cases p
    all_goals first | exact hpD h2 | exact hpD h3 | norm_num at hp
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hy1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ ((W : ℝ) ^ 4) ^ 2 := one_le_pow₀ (one_le_pow₀ hW1)
    linarith
  have hgood' : ∀ p ∈ Ps,
      (∀ i, ¬ (p : ℤ) ∣ α i) ∧ ∀ i j, i ≠ j → ¬ (p : ℤ) ∣ (α i * β j - α j * β i) :=
    fun p hp => hgood p (hPs p hp).1 (hPsD p hp)
  have hA : (range Y).filter (fun x : ℕ => ∀ i, (α i * (x : ℤ) + β i).natAbs.Prime) ⊆
      (range Y).filter (fun (x : ℕ) => Nat.Coprime (∏ p ∈ Ps, p) ((∏ i, (α i * x + β i))).natAbs) ∪
      (range Y).filter (fun x : ℕ => ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hsm : ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W
    · exact Or.inr ⟨hx.1, hsm⟩
    · simp only [not_exists, not_le] at hsm
      exact Or.inl ⟨hx.1, coprime_of_large_primes_v7k2 α β Ps W hPsW x (fun i => ⟨hx.2 i, hsm i⟩)⟩
  have hcardA := (Finset.card_le_card hA).trans (Finset.card_union_le _ _)
  have hsmall := small_forms_card_v7k2 α β hα Y W
  have hsift := sieve4_sifted_v7k2 α β Y Ps hPs y hy1
  have hS := hsel ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy1 } : SelbergSieve)
  have herr := sieve4_err_v7k2 α β Y Ps hPs y hy1 hgood'
  have hLBpos : 0 < (∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 W, 1 / (m : ℝ) := by
    apply mul_pos
    · apply Finset.prod_pos
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    · apply Finset.sum_pos (fun m hm => by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        positivity)
      exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hW⟩⟩
  have hSlow := selbergSum_lower_v7k2 ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy1 } : SelbergSieve) Ps hPs rfl
    (fun p hp => nu4_prime_v7k2 p (hPs p hp).1) D0 W hD0 hPsD hall hy
  have hmain : ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy1 } : SelbergSieve).totalMass /
      selbergBoundingSum ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy1 } : SelbergSieve) ≤
      Y / ((∏ p ∈ D0.primeFactors, (1 - 1 / (p : ℝ))) * ∑ m ∈ Icc 1 W, 1 / (m : ℝ)) ^ 4 := by
    rw [show ({ support := (range Y).image (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs), prodPrimes := ∏ p ∈ Ps, p, prodPrimes_squarefree := LeanLab.PNTSieve.Sieve.prodDistinctPrimes_squarefree Ps (fun p hp => (hPs p hp).1), weights := fun n => (((range Y).filter (fun (x : ℕ) => ((∏ i, (α i * x + β i))).natAbs = n)).card : ℝ), weights_nonneg := fun _ => Nat.cast_nonneg _, totalMass := Y, nu := (ArithmeticFunction.prodPrimeFactors (fun p => 4 / (p : ℝ))), nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _, nu_pos_of_prime := fun p hp _ => by rw [nu4_prime_v7k2 p hp]; exact _root_.div_pos (by norm_num) (by exact_mod_cast hp.pos), nu_lt_one_of_prime := fun p hp hd => nu4_lt_one_v7k2 Ps hPs p hp hd, level := y, one_le_level := hy1 } : SelbergSieve).totalMass = (Y : ℝ) from rfl]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity) hSlow
  have c1 : (((range Y).filter (fun x : ℕ => ∀ i, (α i * (x : ℤ) + β i).natAbs.Prime)).card : ℝ) ≤
      (((range Y).filter (fun (x : ℕ) => Nat.Coprime (∏ p ∈ Ps, p) ((∏ i, (α i * x + β i))).natAbs)).card : ℝ) +
      (((range Y).filter (fun x : ℕ => ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W)).card : ℝ) := by
    exact_mod_cast hcardA
  have c2 : (((range Y).filter (fun x : ℕ => ∃ i, (α i * (x : ℤ) + β i).natAbs ≤ W)).card : ℝ) ≤
      4 * (2 * (W : ℝ) + 1) := by exact_mod_cast hsmall
  rw [← hsift] at c1
  linarith


-- ===== PSQ_rr =====
/-!
# PSQ: `rr_t13709 n = ∏_{p ∣ n} p / (p - 1)` and its moments

* `rr_mul_le_v7k2`, `rr_dvd_le_v7k2`, `rr_pow_v7k2`: `rr_t13709` is submultiplicative, monotone under divisibility, blind to powers.
* `moment_general_v7k2`: if the weight of `{i : s ⊆ primeFactors (n i)}` is at most `C₀ ∏_{p ∈ s} q / p` for every set `s`
  of primes in `P₀`, then `∑ w i ∏_{p ∣ n i, p ∈ P₀} (p / (p - 1)) ^ K ≤ exp (cK_t13709 K * q) * C₀`.
* `moment_lin_v7k2`: `∑_{0 < x ≤ N} rr_t13709 x ^ K ≤ exp (cK_t13709 K) * N`;
  `moment_inv_v7k2`: `∑_{0 < x ≤ N} rr_t13709 x ^ K / x ≤ exp (cK_t13709 K) * (1 + log N)`.
-/

set_option autoImplicit false

open Finset


theorem cK_nonneg_v7k2 (K : ℕ) : 0 ≤ cK_t13709 K := by
  unfold cK_t13709
  have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := K)
  linarith

theorem rr_factor_ge_one_v7k2 (p : ℕ) (hp : 2 ≤ p) : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

theorem one_le_prod_real_v7k2 (f : ℕ → ℝ) (s : Finset ℕ) (hf : ∀ p ∈ s, 1 ≤ f p) : 1 ≤ ∏ p ∈ s, f p := by
  calc (1 : ℝ) = ∏ p ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ s, f p := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

theorem prod_le_prod_of_subset_real_v7k2 (f : ℕ → ℝ) (s t : Finset ℕ) (h : s ⊆ t) (hf : ∀ p ∈ t, 1 ≤ f p) :
    ∏ p ∈ s, f p ≤ ∏ p ∈ t, f p := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ p ∈ t \ s, f p := one_le_prod_real_v7k2 f _ (fun p hp => hf p (Finset.mem_sdiff.mp hp).1)
  have h0 : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg (fun p hp => by linarith [hf p (h hp)])
  nlinarith

theorem rr_one_le_v7k2 (n : ℕ) : 1 ≤ rr_t13709 n :=
  one_le_prod_real_v7k2 _ _ (fun p hp => rr_factor_ge_one_v7k2 p (Nat.prime_of_mem_primeFactors hp).two_le)

theorem rr_nonneg_v7k2 (n : ℕ) : 0 ≤ rr_t13709 n := by linarith [rr_one_le_v7k2 n]

theorem rr_mono_v7k2 (m n : ℕ) (h : m.primeFactors ⊆ n.primeFactors) : rr_t13709 m ≤ rr_t13709 n :=
  prod_le_prod_of_subset_real_v7k2 _ _ _ h
    (fun p hp => rr_factor_ge_one_v7k2 p (Nat.prime_of_mem_primeFactors hp).two_le)

theorem rr_dvd_le_v7k2 (d n : ℕ) (hd : d ∣ n) (hn : n ≠ 0) : rr_t13709 d ≤ rr_t13709 n :=
  rr_mono_v7k2 d n (Nat.primeFactors_mono hd hn)

theorem rr_pow_v7k2 (n k : ℕ) (hk : k ≠ 0) : rr_t13709 (n ^ k) = rr_t13709 n := by
  unfold rr_t13709; rw [Nat.primeFactors_pow n hk]

theorem rr_mul_le_v7k2 (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) : rr_t13709 (m * n) ≤ rr_t13709 m * rr_t13709 n := by
  unfold rr_t13709
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    one_le_prod_real_v7k2 _ _ (fun p hp =>
      rr_factor_ge_one_v7k2 p (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le)
  have h0 : 0 ≤ ∏ p ∈ m.primeFactors ∪ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg (fun p hp => by
      have := Finset.mem_union.mp hp
      have h2 : 2 ≤ p := by
        rcases this with h | h
        · exact (Nat.prime_of_mem_primeFactors h).two_le
        · exact (Nat.prime_of_mem_primeFactors h).two_le
      linarith [rr_factor_ge_one_v7k2 p h2])
  nlinarith

theorem one_add_pow_le_v7k2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (K : ℕ) :
    (1 + t) ^ K ≤ 1 + (2 ^ K - 1) * t := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
      _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
        rw [pow_succ]
        have htt : t * t ≤ t := by nlinarith
        have hk' : (0 : ℝ) ≤ 2 ^ k - 1 := by linarith
        have := mul_le_mul_of_nonneg_left htt hk'
        nlinarith

theorem factor_pow_le_v7k2 (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ K ≤ 1 + cK_t13709 K / p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  have e : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [e]
  have t0 : 0 ≤ 1 / ((p : ℝ) - 1) := by
    apply div_nonneg zero_le_one; linarith
  have t1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have t2 : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hk : (0 : ℝ) ≤ 2 ^ K - 1 := by
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := K); linarith
  refine (one_add_pow_le_v7k2 _ t0 t1 K).trans ?_
  have : cK_t13709 K / p = (2 ^ K - 1) * (2 / p) := by unfold cK_t13709; ring
  rw [this]
  have := mul_le_mul_of_nonneg_left t2 hk
  linarith

theorem sum_inv_sq_primes_le_v7k2 (P0 : Finset ℕ) (hP : ∀ p ∈ P0, p.Prime) :
    ∑ p ∈ P0, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : P0 ⊆ Ioo 1 (P0.sup id + 1) := by
    intro p hp
    rw [Finset.mem_Ioo]
    refine ⟨(hP p hp).one_lt, ?_⟩
    have := Finset.le_sup (f := id) hp
    simp only [id] at this
    omega
  calc ∑ p ∈ P0, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ i ∈ Ioo 1 (P0.sup id + 1), ((i : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 _
    _ = 1 := by norm_num

/-- **General moment bound.** -/
theorem moment_general_v7k2 {ι : Type*} (I : Finset ι) (n : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (P0 : Finset ℕ) (hP : ∀ p ∈ P0, p.Prime) (K : ℕ) (C0 q : ℝ) (hC0 : 0 ≤ C0) (hq : 0 ≤ q)
    (hB : ∀ s ⊆ P0, ∑ i ∈ I.filter (fun i => s ⊆ (n i).primeFactors), w i ≤ C0 * ∏ p ∈ s, (q / p)) :
    ∑ i ∈ I, w i * ∏ p ∈ (n i).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K ≤
      Real.exp (cK_t13709 K * q) * C0 := by
  classical
  have hc := cK_nonneg_v7k2 K
  have hfp : ∀ p ∈ P0, 0 ≤ cK_t13709 K / (p : ℝ) := fun p _ => by positivity
  -- step 1: factorwise bound
  have s1 : ∀ i ∈ I, w i * ∏ p ∈ (n i).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K ≤
      ∑ s ∈ P0.powerset, if s ⊆ (n i).primeFactors then w i * ∏ p ∈ s, (cK_t13709 K / (p : ℝ)) else 0 := by
    intro i hi
    have hle : ∏ p ∈ (n i).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K ≤
        ∏ p ∈ (n i).primeFactors ∩ P0, (1 + cK_t13709 K / (p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have := rr_factor_ge_one_v7k2 p (hP p (Finset.mem_inter.mp hp).2).two_le
        positivity
      · intro p hp
        exact factor_pow_le_v7k2 p (hP p (Finset.mem_inter.mp hp).2).two_le K
    refine (mul_le_mul_of_nonneg_left hle (hw i hi)).trans (le_of_eq ?_)
    rw [Finset.prod_one_add, Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      tauto
    · intro _ _; rfl
  refine (Finset.sum_le_sum s1).trans ?_
  rw [Finset.sum_comm]
  have s2 : ∀ s ∈ P0.powerset,
      (∑ i ∈ I, if s ⊆ (n i).primeFactors then w i * ∏ p ∈ s, (cK_t13709 K / (p : ℝ)) else 0) ≤
        C0 * ∏ p ∈ s, (cK_t13709 K * q / (p : ℝ) ^ 2) := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hprod0 : 0 ≤ ∏ p ∈ s, (cK_t13709 K / (p : ℝ)) := Finset.prod_nonneg (fun p hp => hfp p (hs' hp))
    calc (∑ i ∈ I.filter (fun i => s ⊆ (n i).primeFactors), w i) * ∏ p ∈ s, (cK_t13709 K / (p : ℝ))
        ≤ (C0 * ∏ p ∈ s, (q / p)) * ∏ p ∈ s, (cK_t13709 K / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (hB s hs') hprod0
      _ = C0 * ∏ p ∈ s, (cK_t13709 K * q / (p : ℝ) ^ 2) := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          apply Finset.prod_congr rfl
          intro p _
          ring
  refine (Finset.sum_le_sum s2).trans ?_
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  have hexp : ∏ p ∈ P0, (1 + cK_t13709 K * q / (p : ℝ) ^ 2) ≤ Real.exp (cK_t13709 K * q) := by
    calc ∏ p ∈ P0, (1 + cK_t13709 K * q / (p : ℝ) ^ 2) ≤ ∏ p ∈ P0, Real.exp (cK_t13709 K * q / (p : ℝ) ^ 2) := by
          apply Finset.prod_le_prod₀
          · intro p _; positivity
          · intro p _
            have := Real.add_one_le_exp (cK_t13709 K * q / (p : ℝ) ^ 2)
            linarith
      _ = Real.exp (∑ p ∈ P0, cK_t13709 K * q / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (cK_t13709 K * q) := by
          apply Real.exp_le_exp.mpr
          have h1 := sum_inv_sq_primes_le_v7k2 P0 hP
          have e : ∑ p ∈ P0, cK_t13709 K * q / (p : ℝ) ^ 2 = (cK_t13709 K * q) * ∑ p ∈ P0, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          rw [e]
          have hcq : 0 ≤ cK_t13709 K * q := mul_nonneg hc hq
          nlinarith
  rw [mul_comm C0]
  exact mul_le_mul_of_nonneg_right hexp hC0

theorem prod_dvd_of_subset_primeFactors_v7k2 (s : Finset ℕ) (x : ℕ) (h : s ⊆ x.primeFactors) :
    (∏ p ∈ s, p) ∣ x :=
  (Finset.prod_dvd_prod_of_subset s x.primeFactors id h).trans (Nat.prod_primeFactors_dvd x)

theorem primeFactors_inter_Ioc_v7k2 (N x : ℕ) (hx : x ∈ Ioc 0 N) :
    x.primeFactors ∩ (Ioc 0 N).filter Nat.Prime = x.primeFactors := by
  apply Finset.inter_eq_left.mpr
  intro p hp
  have hx' := Finset.mem_Ioc.mp hx
  have hpx := Nat.le_of_dvd hx'.1 (Nat.dvd_of_mem_primeFactors hp)
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(Nat.prime_of_mem_primeFactors hp).pos, hpx.trans hx'.2⟩, Nat.prime_of_mem_primeFactors hp⟩

theorem rr_pow_eq_v7k2 (x K : ℕ) : rr_t13709 x ^ K = ∏ p ∈ x.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ K := by
  unfold rr_t13709; rw [Finset.prod_pow]

theorem prod_inv_eq_v7k2 (s : Finset ℕ) (CC : ℝ) :
    CC * ∏ p ∈ s, ((1 : ℝ) / p) = CC / ((∏ p ∈ s, p : ℕ) : ℝ) := by
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  ring

/-- **Linear moment.** `∑_{0 < x ≤ N} rr_t13709 x ^ K ≤ exp (cK_t13709 K) * N`. -/
theorem moment_lin_v7k2 (K N : ℕ) : ∑ x ∈ Ioc 0 N, rr_t13709 x ^ K ≤ Real.exp (cK_t13709 K) * N := by
  have key := moment_general_v7k2 (Ioc 0 N) id (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    ((Ioc 0 N).filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2) K N 1
    (Nat.cast_nonneg N) zero_le_one (by
      intro s hs
      rw [prod_inv_eq_v7k2 s (N : ℝ)]
      have hd : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp =>
        (Finset.mem_filter.mp (hs hp)).2.pos)
      have hsub : (Ioc 0 N).filter (fun x => s ⊆ (id x).primeFactors) ⊆
          (Ioc 0 N).filter (fun x => (∏ p ∈ s, p) ∣ x) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, prod_dvd_of_subset_primeFactors_v7k2 s x hx.2⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc (((Ioc 0 N).filter (fun x => s ⊆ (id x).primeFactors)).card : ℝ)
          ≤ ((N / ∏ p ∈ s, p : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (N : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) := Nat.cast_div_le)
  rw [mul_one] at key
  refine le_trans (le_of_eq ?_) key
  apply Finset.sum_congr rfl
  intro x hx
  rw [one_mul, id, primeFactors_inter_Ioc_v7k2 N x hx, rr_pow_eq_v7k2]

theorem harm_le_v7k2 (M : ℕ) : ∑ k ∈ Ioc 0 M, (1 : ℝ) / k ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ioc 0 M = Icc 1 M := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [e]
  simpa [one_div] using h

theorem log_nat_mono_v7k2 (m n : ℕ) (h : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem sum_inv_multiples_v7k2 (N d : ℕ) (hd : 0 < d) :
    ∑ x ∈ (Ioc 0 N).filter (fun x => d ∣ x), (1 : ℝ) / x ≤ (1 + Real.log N) / d := by
  have e : (Ioc 0 N).filter (fun x => d ∣ x) = (Ioc 0 (N / d)).image (fun k => d * k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h0, hN⟩, k, rfl⟩
      refine ⟨k, ⟨Nat.pos_of_ne_zero (fun hk => by simp [hk] at h0), ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd]; linarith [mul_comm d k]
    · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hk0, ?_⟩, dvd_mul_right d k⟩
      have := (Nat.le_div_iff_mul_le hd).mp hkN
      linarith [mul_comm d k]
  rw [e, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have e2 : ∑ k ∈ Ioc 0 (N / d), (1 : ℝ) / ((d * k : ℕ) : ℝ) = (∑ k ∈ Ioc 0 (N / d), (1 : ℝ) / k) / d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rw [div_div, mul_comm]
  rw [e2]
  apply div_le_div_of_nonneg_right _ hdR.le
  exact (harm_le_v7k2 (N / d)).trans (by linarith [log_nat_mono_v7k2 (N / d) N (Nat.div_le_self N d)])

/-- **Harmonic moment.** `∑_{0 < x ≤ N} rr_t13709 x ^ K / x ≤ exp (cK_t13709 K) * (1 + log N)`. -/
theorem moment_inv_v7k2 (K N : ℕ) : ∑ x ∈ Ioc 0 N, rr_t13709 x ^ K / x ≤ Real.exp (cK_t13709 K) * (1 + Real.log N) := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key := moment_general_v7k2 (Ioc 0 N) id (fun x => (1 : ℝ) / x) (fun _ _ => by positivity)
    ((Ioc 0 N).filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2) K (1 + Real.log N) 1
    (by linarith) zero_le_one (by
      intro s hs
      rw [prod_inv_eq_v7k2 s]
      have hd : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp =>
        (Finset.mem_filter.mp (hs hp)).2.pos)
      have hsub : (Ioc 0 N).filter (fun x => s ⊆ (id x).primeFactors) ⊆
          (Ioc 0 N).filter (fun x => (∏ p ∈ s, p) ∣ x) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, prod_dvd_of_subset_primeFactors_v7k2 s x hx.2⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
      exact sum_inv_multiples_v7k2 N _ hd)
  rw [mul_one] at key
  refine le_trans (le_of_eq ?_) key
  apply Finset.sum_congr rfl
  intro x hx
  rw [id, primeFactors_inter_Ioc_v7k2 N x hx, ← rr_pow_eq_v7k2]
  ring


-- ===== PSQ_rrQ =====
/-!
# PSQ: the quadratic moment `∑_{0 < z ≤ M} rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤ CQ_t13709 K * M`

Primes `≤ y₀ = log₄ M` go through `moment_general_v7k2` (at most two square roots of `-M ^ 2` modulo a prime,
and `∏ s ≤ primorial y₀ ≤ 4 ^ y₀ ≤ M`); the primes `> y₀` dividing `M ^ 2 + z ^ 2 < 2 ^ (4 y₀ + 5)` number fewer
than `4 y₀ + 5`, so they contribute at most `exp 8`.
-/

set_option autoImplicit false

open Finset


theorem QM_periodic_v7k2 (M : ℕ) :
    (∀ m x : ℕ, ((m : ℤ) ∣ (fun t : ℕ => (M : ℤ) ^ 2 + (t : ℤ) ^ 2) x ↔ (m : ℤ) ∣ (fun t : ℕ => (M : ℤ) ^ 2 + (t : ℤ) ^ 2) (x % m))) := by
  intro m x
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  · have : NeZero m := ⟨hm.ne'⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp

theorem card_rootsMod_QM_le_v7k2 (M p : ℕ) (hp : p.Prime) : (((range p).filter (fun r => (p : ℤ) ∣ ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) r))).card ≤ 2 := by
  have := Fact.mk hp
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  rw [Finset.mem_filter, Finset.mem_range] at ha hb hc
  have cast_inj : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = (v : ZMod p) → u = v := by
    intro u v hu hv huv
    rw [ZMod.natCast_eq_natCast_iff'] at huv
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at huv
  have root : ∀ u : ℕ, (p : ℤ) ∣ ((M : ℤ) ^ 2 + (u : ℤ) ^ 2) → (u : ZMod p) ^ 2 = -(M : ZMod p) ^ 2 := by
    intro u hu
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hu
    push_cast at this
    linear_combination this
  have neg_of : ∀ u v : ℕ, u < p → v < p → u ≠ v → (p : ℤ) ∣ ((M : ℤ) ^ 2 + (u : ℤ) ^ 2) →
      (p : ℤ) ∣ ((M : ℤ) ^ 2 + (v : ℤ) ^ 2) → (v : ZMod p) = -(u : ZMod p) := by
    intro u v hu hv huv h1 h2
    have e : ((v : ZMod p) - u) * ((v : ZMod p) + u) = 0 := by
      linear_combination root v h2 - root u h1
    rcases mul_eq_zero.mp e with e1 | e1
    · exact absurd (cast_inj v u hv hu (sub_eq_zero.mp e1)) (Ne.symm huv)
    · linear_combination e1
  have h1 := neg_of a b ha.1 hb.1 hab ha.2 hb.2
  have h2 := neg_of a c ha.1 hc.1 hac ha.2 hc.2
  exact hbc (cast_inj b c hb.1 hc.1 (h1.trans h2.symm))

/-- `#{0 < z ≤ M : d ∣ M ^ 2 + z ^ 2} ≤ 3 M ∏_{p ∈ s} 2 / p` for `d = ∏ s ≤ M`, `s` a set of primes. -/
theorem count_QM_v7k2 (M : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hdM : ∏ p ∈ s, p ≤ M) :
    (((Ioc 0 M).filter (fun (z : ℕ) => ((∏ p ∈ s, p : ℕ) : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2))).card : ℝ) ≤
      3 * M * ∏ p ∈ s, ((2 : ℝ) / p) := by
  set d := ∏ p ∈ s, p with hd
  have hd0 : 0 < d := Finset.prod_pos (fun p hp => (hs p hp).pos)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hsub : (Ioc 0 M).filter (fun (z : ℕ) => (d : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2)) ⊆
      (range (M + 1)).filter (fun (z : ℕ) => (d : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2)) := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Ioc] at hz
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hz.2⟩
  have hc := count_dvd_v7k2 ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) (QM_periodic_v7k2 M) d (M + 1) hd0
  have hroots : ((((range d).filter (fun r => (d : ℤ) ∣ ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) r))).card : ℝ) ≤ 2 ^ s.card := by
    rw [hd, card_rootsMod_prod_v7k2 _ (QM_periodic_v7k2 M) s hs]
    have : ∏ p ∈ s, (((range p).filter (fun r => (p : ℤ) ∣ ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) r))).card ≤ ∏ _p ∈ s, 2 :=
      Finset.prod_le_prod (fun p hp => card_rootsMod_QM_le_v7k2 M p (hs p hp))
    rw [Finset.prod_const] at this
    simp only [Int.natCast_dvd_natCast] at this
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr hd0.ne') hdM
    exact_mod_cast this
  have hdM' : (d : ℝ) ≤ M := by exact_mod_cast hdM
  have hcount : ((((range (M + 1)).filter (fun (z : ℕ) => (d : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2))).card : ℕ) : ℝ) ≤
      (((range d).filter (fun r => (d : ℤ) ∣ ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) r))).card * (((M + 1 : ℕ) : ℝ) / d + 1) := by
    rw [abs_le] at hc
    nlinarith [hc.2]
  have hfrac : ((M + 1 : ℕ) : ℝ) / d + 1 ≤ 3 * M / d := by
    rw [div_add_one hdR.ne', div_le_div_iff_of_pos_right hdR]
    push_cast
    linarith
  have e : 3 * (M : ℝ) * ∏ p ∈ s, ((2 : ℝ) / p) = 2 ^ s.card * (3 * M / d) := by
    rw [hd, Finset.prod_div_distrib, Finset.prod_const]
    push_cast
    ring
  rw [e]
  calc (((Ioc 0 M).filter (fun (z : ℕ) => (d : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2))).card : ℝ)
      ≤ ((((range (M + 1)).filter (fun (z : ℕ) => (d : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((range d).filter (fun r => (d : ℤ) ∣ ((fun z : ℕ => (M : ℤ) ^ 2 + (z : ℤ) ^ 2)) r))).card * (((M + 1 : ℕ) : ℝ) / d + 1) := hcount
    _ ≤ 2 ^ s.card * (3 * M / d) := by
        apply mul_le_mul hroots hfrac (by positivity) (by positivity)

/-- The primes `> y₀` dividing `n < 2 ^ (4 y₀ + 5)` contribute at most `exp 8` to `rr_t13709 n`. -/
theorem large_part_le_v7k2 (n y0 : ℕ) (hn : n ≠ 0) (hy0 : 1 ≤ y0) (hlt : n < 2 ^ (4 * y0 + 5)) :
    ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∈ (range (y0 + 1)).filter Nat.Prime),
      ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp 8 := by
  set L := n.primeFactors.filter (fun p => ¬ p ∈ (range (y0 + 1)).filter Nat.Prime) with hL
  have hLp : ∀ p ∈ L, p.Prime ∧ y0 + 1 ≤ p := by
    intro p hp
    rw [hL, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    exact ⟨hpr, by by_contra h; exact hp.2 ⟨by omega, hpr⟩⟩
  have hy0R : (1 : ℝ) ≤ y0 := by exact_mod_cast hy0
  have hfac : ∀ p ∈ L, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / y0) := by
    intro p hp
    have hp1 : (y0 : ℝ) + 1 ≤ p := by exact_mod_cast (hLp p hp).2
    have e : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have : 1 / ((p : ℝ) - 1) ≤ 1 / y0 := one_div_le_one_div_of_le (by linarith) (by linarith)
    have := Real.add_one_le_exp (1 / (y0 : ℝ))
    linarith
  have hcard : L.card < 4 * y0 + 5 := by
    have h2 : 2 ^ L.card ≤ ∏ p ∈ L, p := Finset.pow_card_le_prod _ _ _ (fun p hp => (hLp p hp).1.two_le)
    have hdv : ∏ p ∈ L, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset L n.primeFactors id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv
    have h3 : 2 ^ L.card < 2 ^ (4 * y0 + 5) := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
  calc ∏ p ∈ L, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ _p ∈ L, Real.exp (1 / y0) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (hLp p hp).1.two_le
          apply div_nonneg <;> linarith
        · exact hfac
    _ = Real.exp (L.card * (1 / y0)) := by rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp 8 := by
        apply Real.exp_le_exp.mpr
        have hc : (L.card : ℝ) ≤ 4 * y0 + 4 := by
          have : L.card ≤ 4 * y0 + 4 := by omega
          exact_mod_cast this
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith

theorem rr_le_self_v7k2 (n : ℕ) (hn : n ≠ 0) : rr_t13709 n ≤ n := by
  unfold rr_t13709
  calc ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          apply div_nonneg <;> linarith
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem rr_pow_split_v7k2 (n K : ℕ) (P0 : Finset ℕ) :
    rr_t13709 n ^ K = (∏ p ∈ n.primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K) *
      (∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∈ P0), ((p : ℝ) / ((p : ℝ) - 1))) ^ K := by
  unfold rr_t13709
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ∈ P0), mul_pow,
    Finset.filter_mem_eq_inter, Finset.prod_pow]

/-- **Quadratic moment.** `∑_{0 < z ≤ M} rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤ CQ_t13709 K * M`. -/
theorem moment_quad_v7k2 (K M : ℕ) : ∑ z ∈ Ioc 0 M, rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤ CQ_t13709 K * M := by
  have hc := cK_nonneg_v7k2 K
  have hCQ : (18 : ℝ) ^ K ≤ CQ_t13709 K := by
    unfold CQ_t13709; have := Real.exp_pos (8 * K + cK_t13709 K * 2); linarith
  rcases Nat.lt_or_ge M 4 with hM | hM
  · -- small `M`: `rr_t13709 n ≤ n ≤ 18`
    have hterm : ∀ z ∈ Ioc 0 M, rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤ 18 ^ K := by
      intro z hz
      have hz' := Finset.mem_Ioc.mp hz
      have hn0 : M ^ 2 + z ^ 2 ≠ 0 := by
        have : 0 < z ^ 2 := pow_pos hz'.1 2
        omega
      have h18 : M ^ 2 + z ^ 2 ≤ 18 := by
        have : z ≤ 3 := by omega
        interval_cases M <;> interval_cases z <;> norm_num
      have h1 := rr_le_self_v7k2 _ hn0
      have h2 : ((M ^ 2 + z ^ 2 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast h18
      exact pow_le_pow_left₀ (rr_nonneg_v7k2 _) (h1.trans h2) K
    calc ∑ z ∈ Ioc 0 M, rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤ ∑ _z ∈ Ioc 0 M, (18 : ℝ) ^ K := Finset.sum_le_sum hterm
      _ = 18 ^ K * M := by rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring
      _ ≤ CQ_t13709 K * M := mul_le_mul_of_nonneg_right hCQ (Nat.cast_nonneg M)
  · set y0 := Nat.log 4 M with hy0
    have hy01 : 1 ≤ y0 := Nat.log_pos (by norm_num) hM
    have hpow : 4 ^ y0 ≤ M := Nat.pow_log_le_self 4 (by omega)
    have hlt : M < 4 ^ (y0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    set P0 := (range (y0 + 1)).filter Nat.Prime with hP0
    have hP0p : ∀ p ∈ P0, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hterm : ∀ z ∈ Ioc 0 M, rr_t13709 (M ^ 2 + z ^ 2) ^ K ≤
        Real.exp (8 * K) * (1 * ∏ p ∈ (M ^ 2 + z ^ 2).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K) := by
      intro z hz
      have hz' := Finset.mem_Ioc.mp hz
      have hn0 : M ^ 2 + z ^ 2 ≠ 0 := by
        have : 0 < z ^ 2 := pow_pos hz'.1 2
        omega
      have hnlt : M ^ 2 + z ^ 2 < 2 ^ (4 * y0 + 5) := by
        have h4 : (4 : ℕ) ^ (y0 + 1) = 2 ^ (2 * y0 + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
        rw [h4] at hlt
        have hzM : z ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hz'.2 2
        have hM2 : M ^ 2 < (2 ^ (2 * y0 + 2)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
        have e : (2 : ℕ) ^ (4 * y0 + 5) = 2 * (2 ^ (2 * y0 + 2)) ^ 2 := by
          rw [show 4 * y0 + 5 = (2 * y0 + 2) + (2 * y0 + 2) + 1 by ring, pow_succ, pow_add]; ring
        omega
      have hB := large_part_le_v7k2 _ y0 hn0 hy01 hnlt
      rw [rr_pow_split_v7k2 _ K P0, one_mul, mul_comm (Real.exp _)]
      have hA0 : 0 ≤ ∏ p ∈ (M ^ 2 + z ^ 2).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K :=
        Finset.prod_nonneg (fun p hp => by
          have := rr_factor_ge_one_v7k2 p (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
          positivity)
      have hB0 : 0 ≤ ∏ p ∈ (M ^ 2 + z ^ 2).primeFactors.filter (fun p => ¬ p ∈ P0),
          ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg (fun p hp => by
          have := rr_factor_ge_one_v7k2 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          positivity)
      apply mul_le_mul_of_nonneg_left _ hA0
      calc (∏ p ∈ (M ^ 2 + z ^ 2).primeFactors.filter (fun p => ¬ p ∈ P0),
            ((p : ℝ) / ((p : ℝ) - 1))) ^ K ≤ Real.exp 8 ^ K := pow_le_pow_left₀ hB0 hB K
        _ = Real.exp (8 * K) := by rw [← Real.exp_nat_mul]; ring_nf
    have key := moment_general_v7k2 (Ioc 0 M) (fun z => M ^ 2 + z ^ 2) (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) P0 hP0p K (3 * M) 2 (by positivity) (by norm_num) (by
        intro s hs
        have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP0p p (hs hp)
        have hprim : ∏ p ∈ s, p ≤ M := by
          have hdv : ∏ p ∈ s, p ∣ primorial y0 := by
            unfold primorial
            exact Finset.prod_dvd_prod_of_subset s _ id hs
          exact (Nat.le_of_dvd (primorial_pos y0) hdv).trans ((primorial_le_four_pow y0).trans hpow)
        have hsub : (Ioc 0 M).filter (fun z => s ⊆ (M ^ 2 + z ^ 2).primeFactors) ⊆
            (Ioc 0 M).filter (fun (z : ℕ) => ((∏ p ∈ s, p : ℕ) : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2)) := by
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          refine ⟨hz.1, ?_⟩
          have := prod_dvd_of_subset_primeFactors_v7k2 s _ hz.2
          have e : ((M : ℤ) ^ 2 + (z : ℤ) ^ 2) = ((M ^ 2 + z ^ 2 : ℕ) : ℤ) := by push_cast; ring
          rw [e]
          exact_mod_cast this
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        calc (((Ioc 0 M).filter (fun z => s ⊆ (M ^ 2 + z ^ 2).primeFactors)).card : ℝ)
            ≤ (((Ioc 0 M).filter (fun (z : ℕ) => ((∏ p ∈ s, p : ℕ) : ℤ) ∣ ((M : ℤ) ^ 2 + (z : ℤ) ^ 2))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ 3 * M * ∏ p ∈ s, ((2 : ℝ) / p) := count_QM_v7k2 M s hsp hprim)
    calc ∑ z ∈ Ioc 0 M, rr_t13709 (M ^ 2 + z ^ 2) ^ K
        ≤ ∑ z ∈ Ioc 0 M, Real.exp (8 * K) *
            (1 * ∏ p ∈ (M ^ 2 + z ^ 2).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (8 * K) * ∑ z ∈ Ioc 0 M,
            (1 * ∏ p ∈ (M ^ 2 + z ^ 2).primeFactors ∩ P0, ((p : ℝ) / ((p : ℝ) - 1)) ^ K) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (8 * K) * (Real.exp (cK_t13709 K * 2) * (3 * M)) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = 3 * Real.exp (8 * K + cK_t13709 K * 2) * M := by rw [Real.exp_add]; ring
      _ ≤ CQ_t13709 K * M := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg M)
          unfold CQ_t13709; have : (0 : ℝ) ≤ 18 ^ K := by positivity
          linarith


-- ===== PSQ_Tsum =====
/-!
# PSQ: `T(N) = ∑_{a, c ≤ N} Rac_t13709 a c ^ 4 / max(a, c) ^ 2 ≤ CT_t13709 * (1 + log N)`

`Rac_t13709 a c = rr_t13709 a · rr_t13709 c · rr_t13709 |a - c| · rr_t13709 (a + c) · rr_t13709 (a ^ 2 + c ^ 2)`. The fourth power is at most the sum of the
twentieth powers of the five factors (the largest one dominates); the sum is symmetric in `(a, c)`, so it is twice
the sum over `c ≤ a`, where `max = a`; the inner sums are linear or quadratic moments.
-/

set_option autoImplicit false

open Finset


theorem fac_symm_v7k2 (a c : ℕ) : (rr_t13709 c ^ 20 + rr_t13709 a ^ 20 + rr_t13709 (c - a + (a - c)) ^ 20 + rr_t13709 (c + a) ^ 20 + rr_t13709 (c ^ 2 + a ^ 2) ^ 20) = (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20) := by
  rw [add_comm c a, add_comm (c ^ 2) (a ^ 2), add_comm (c - a) (a - c)]
  ring

theorem fac_nonneg_v7k2 (a c : ℕ) : 0 ≤ (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20) := by
  positivity

theorem prod5_pow4_le_v7k2 (x1 x2 x3 x4 x5 : ℝ) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h5 : 0 ≤ x5) : (x1 * x2 * x3 * x4 * x5) ^ 4 ≤ x1 ^ 20 + x2 ^ 20 + x3 ^ 20 + x4 ^ 20 + x5 ^ 20 := by
  have p1 : 0 ≤ x1 ^ 20 := by positivity
  have p2 : 0 ≤ x2 ^ 20 := by positivity
  have p3 : 0 ≤ x3 ^ 20 := by positivity
  have p4 : 0 ≤ x4 ^ 20 := by positivity
  have p5 : 0 ≤ x5 ^ 20 := by positivity
  have key : ∀ m : ℝ, 0 ≤ m → x1 ≤ m → x2 ≤ m → x3 ≤ m → x4 ≤ m → x5 ≤ m →
      m ^ 20 ≤ x1 ^ 20 + x2 ^ 20 + x3 ^ 20 + x4 ^ 20 + x5 ^ 20 →
      (x1 * x2 * x3 * x4 * x5) ^ 4 ≤ x1 ^ 20 + x2 ^ 20 + x3 ^ 20 + x4 ^ 20 + x5 ^ 20 := by
    intro m hm b1 b2 b3 b4 b5 hS
    have q2 := mul_le_mul b1 b2 h2 hm
    have q3 := mul_le_mul q2 b3 h3 (mul_nonneg hm hm)
    have q4 := mul_le_mul q3 b4 h4 (by positivity)
    have q5 := mul_le_mul q4 b5 h5 (by positivity)
    have q0 : 0 ≤ x1 * x2 * x3 * x4 * x5 := by positivity
    calc (x1 * x2 * x3 * x4 * x5) ^ 4 ≤ (m * m * m * m * m) ^ 4 := pow_le_pow_left₀ q0 q5 4
      _ = m ^ 20 := by ring
      _ ≤ _ := hS
  have mp : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (max u v) ^ 20 ≤ u ^ 20 + v ^ 20 := by
    intro u v hu hv
    have : 0 ≤ u ^ 20 := by positivity
    have : 0 ≤ v ^ 20 := by positivity
    rcases max_choice u v with h | h <;> rw [h] <;> linarith
  have n45 : 0 ≤ max x4 x5 := le_trans h4 (le_max_left _ _)
  have n3 : 0 ≤ max x3 (max x4 x5) := le_trans h3 (le_max_left _ _)
  have n2 : 0 ≤ max x2 (max x3 (max x4 x5)) := le_trans h2 (le_max_left _ _)
  have s1 := mp x1 _ h1 n2
  have s2 := mp x2 _ h2 n3
  have s3 := mp x3 _ h3 n45
  have s4 := mp x4 x5 h4 h5
  have r2 := le_max_right x1 (max x2 (max x3 (max x4 x5)))
  have r3 := (le_max_right x2 (max x3 (max x4 x5))).trans r2
  have r4 := (le_max_right x3 (max x4 x5)).trans r3
  exact key _ (le_trans h1 (le_max_left _ _)) (le_max_left _ _) ((le_max_left _ _).trans r2)
    ((le_max_left _ _).trans r3) ((le_max_left _ _).trans r4) ((le_max_right _ _).trans r4)
    (by linarith)

theorem Rac_pow4_le_v7k2 (a c : ℕ) : Rac_t13709 a c ^ 4 ≤ (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20) :=
  prod5_pow4_le_v7k2 _ _ _ _ _ (rr_nonneg_v7k2 _) (rr_nonneg_v7k2 _) (rr_nonneg_v7k2 _) (rr_nonneg_v7k2 _) (rr_nonneg_v7k2 _)

/-- A symmetric nonnegative `f` over the square, divided by `max ^ 2`, is at most twice the `c ≤ a` part. -/
theorem sum_div_max_sq_le_v7k2 (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a c, 0 ≤ f a c) (hs : ∀ a c, f c a = f a c) :
    ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, f a c / ((max a c : ℕ) : ℝ) ^ 2 ≤
      2 * ∑ a ∈ Ioc 0 N, (∑ c ∈ Ioc 0 a, f a c) / (a : ℝ) ^ 2 := by
  set g : ℕ → ℕ → ℝ := fun a c => if c ≤ a then f a c / (a : ℝ) ^ 2 else 0 with hg
  have hpt : ∀ a c, f a c / ((max a c : ℕ) : ℝ) ^ 2 ≤ g a c + g c a := by
    intro a c
    simp only [hg]
    rcases le_total c a with h | h
    · rw [max_eq_left h, if_pos h]
      split_ifs
      · have := hf c a
        have : 0 ≤ f c a / (c : ℝ) ^ 2 := by positivity
        linarith
      · linarith
    · rw [max_eq_right h, if_pos h, hs c a]
      split_ifs
      · have : 0 ≤ f c a / (a : ℝ) ^ 2 := by have := hf c a; positivity
        linarith
      · linarith
  have hG : ∀ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, g a c = (∑ c ∈ Ioc 0 a, f a c) / (a : ℝ) ^ 2 := by
    intro a ha
    simp only [hg]
    rw [← Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr
    · ext c
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      have := (Finset.mem_Ioc.mp ha).2
      omega
    · intro _ _; rfl
  calc ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, f a c / ((max a c : ℕ) : ℝ) ^ 2
      ≤ ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, (g a c + g c a) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ => hpt a c))
    _ = ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, g a c + ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, g c a := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_add_distrib]
    _ = 2 * ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, g a c := by
        rw [Finset.sum_comm (f := fun a c => g c a)]
        ring
    _ = 2 * ∑ a ∈ Ioc 0 N, (∑ c ∈ Ioc 0 a, f a c) / (a : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl hG]

/-- `∑_{0 < c ≤ a} rr_t13709 (a - c) ^ K ≤ 1 + exp (cK_t13709 K) * a`. -/
theorem sum_rr_sub_v7k2 (a K : ℕ) : ∑ c ∈ Ioc 0 a, rr_t13709 (a - c) ^ K ≤ 1 + Real.exp (cK_t13709 K) * a := by
  have hinj : Set.InjOn (fun c => a - c) (Ioc 0 a : Set ℕ) := by
    intro c hc c' hc' h
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at hc hc'
    simp only at h
    omega
  rw [← Finset.sum_image (f := fun k => rr_t13709 k ^ K) hinj]
  have hsub : (Ioc 0 a).image (fun c => a - c) ⊆ insert 0 (Ioc 0 a) := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioc] at hc
    rw [Finset.mem_insert, Finset.mem_Ioc]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (rr_nonneg_v7k2 _) K)).trans ?_
  rw [Finset.sum_insert (by simp)]
  have h0 : rr_t13709 0 = 1 := by simp [rr_t13709]
  rw [h0, one_pow]
  linarith [moment_lin_v7k2 K a]

/-- `∑_{0 < c ≤ a} rr_t13709 (a + c) ^ K ≤ exp (cK_t13709 K) * (2 a)`. -/
theorem sum_rr_add_v7k2 (a K : ℕ) : ∑ c ∈ Ioc 0 a, rr_t13709 (a + c) ^ K ≤ Real.exp (cK_t13709 K) * (2 * a) := by
  have hinj : Set.InjOn (fun c => a + c) (Ioc 0 a : Set ℕ) := by
    intro c _ c' _ h
    simp only at h
    omega
  rw [← Finset.sum_image (f := fun k => rr_t13709 k ^ K) hinj]
  have hsub : (Ioc 0 a).image (fun c => a + c) ⊆ Ioc 0 (2 * a) := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioc] at hc ⊢
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (rr_nonneg_v7k2 _) K)).trans ?_
  have := moment_lin_v7k2 K (2 * a)
  push_cast at this
  exact this

theorem inner_fac_le_v7k2 (a : ℕ) :
    ∑ c ∈ Ioc 0 a, (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20) ≤ a * rr_t13709 a ^ 20 + (4 * Real.exp (cK_t13709 20) + CQ_t13709 20) * a + 1 := by
  have e1 : ∑ c ∈ Ioc 0 a, rr_t13709 ((a - c + (c - a))) ^ 20 = ∑ c ∈ Ioc 0 a, rr_t13709 (a - c) ^ 20 := by
    apply Finset.sum_congr rfl
    intro c hc
    have := (Finset.mem_Ioc.mp hc).2
    rw [show c - a = 0 by omega, add_zero]
  have t1 : ∑ c ∈ Ioc 0 a, rr_t13709 a ^ 20 = a * rr_t13709 a ^ 20 := by
    rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  have t2 := moment_lin_v7k2 20 a
  have t3 := sum_rr_sub_v7k2 a 20
  have t4 := sum_rr_add_v7k2 a 20
  have t5 := moment_quad_v7k2 20 a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, t1]
  nlinarith

theorem sum_inv_sq_Ioc_v7k2 (N : ℕ) : ∑ a ∈ Ioc 0 N, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 2 := by
  have e : Ioc 0 N = Ioo 0 (N + 1) := by ext a; simp only [Finset.mem_Ioc, Finset.mem_Ioo]; omega
  rw [e]
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  simp only [one_div]
  norm_num at this ⊢
  exact this

/-- **`T(N) ≤ CT_t13709 (1 + log N)`.** -/
theorem Tsum_le_v7k2 (N : ℕ) :
    ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2 ≤ CT_t13709 * (1 + Real.log N) := by
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hE := Real.exp_pos (cK_t13709 20)
  have hCQ : 0 ≤ CQ_t13709 20 := by unfold CQ_t13709; positivity
  have step1 : ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2 ≤
      ∑ a ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20) / ((max a c : ℕ) : ℝ) ^ 2 := by
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro c _
    exact div_le_div_of_nonneg_right (Rac_pow4_le_v7k2 a c) (by positivity)
  refine step1.trans ((sum_div_max_sq_le_v7k2 N (fun a c => (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20)) fac_nonneg_v7k2 (fun a c => fac_symm_v7k2 a c)).trans ?_)
  have step2 : ∀ a ∈ Ioc 0 N, (∑ c ∈ Ioc 0 a, (rr_t13709 a ^ 20 + rr_t13709 c ^ 20 + rr_t13709 (a - c + (c - a)) ^ 20 + rr_t13709 (a + c) ^ 20 + rr_t13709 (a ^ 2 + c ^ 2) ^ 20)) / (a : ℝ) ^ 2 ≤
      rr_t13709 a ^ 20 / a + (4 * Real.exp (cK_t13709 20) + CQ_t13709 20) * (1 / a) + 1 / (a : ℝ) ^ 2 := by
    intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
    have := inner_fac_le_v7k2 a
    rw [div_le_iff₀ (by positivity)]
    have e : (rr_t13709 a ^ 20 / a + (4 * Real.exp (cK_t13709 20) + CQ_t13709 20) * (1 / a) + 1 / (a : ℝ) ^ 2) * (a : ℝ) ^ 2 =
        a * rr_t13709 a ^ 20 + (4 * Real.exp (cK_t13709 20) + CQ_t13709 20) * a + 1 := by
      field_simp
    rw [e]
    exact this
  have s2 := Finset.sum_le_sum step2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  have m1 := moment_inv_v7k2 20 N
  have m2 := harm_le_v7k2 N
  have m3 := sum_inv_sq_Ioc_v7k2 N
  have hfac : 0 ≤ 4 * Real.exp (cK_t13709 20) + CQ_t13709 20 := by positivity
  have m2' := mul_le_mul_of_nonneg_left m2 hfac
  unfold CT_t13709
  nlinarith


-- ===== PSQ_triple =====
/-!
# PSQ: the sieve bound for one triple `(g, a, c)`

The four forms `c x + g a`, `c x - g a`, `a x + g c`, `a x - g c` (`a ≠ c`, all `≥ 1`) are prime (in absolute value)
together for at most `Y (3 rr_t13709(g) Rac_t13709(a, c)) ^ 4 / H_W ^ 4 + W ^ 24 + 4 (2 W + 1)` values `x < Y`.
(Case 2 of the count uses the same lemma with `(g, a, c) := (z, h, g)`.)
-/

set_option autoImplicit false

open Finset


theorem adist_sq_cast_v7k2 (a c : ℕ) : (((a - c : ℕ) : ℤ) + ((c - a : ℕ) : ℤ)) ^ 2 = ((a : ℤ) - c) ^ 2 := by
  rcases le_total a c with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]

theorem D0of_cast_v7k2 (g a c : ℕ) : (((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) : ℕ) : ℤ) =
    6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2 := by
  push_cast
  rw [adist_sq_cast_v7k2]

theorem adist_pos_v7k2 (a c : ℕ) (h : a ≠ c) : 0 < (a - c + (c - a)) := by omega

theorem D0of_ne_zero_v7k2 (g a c : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : a ≠ c) : (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) ≠ 0 := by
  have := adist_pos_v7k2 a c hac
  positivity

theorem rr_prime_v7k2 (p : ℕ) (hp : p.Prime) : rr_t13709 p = p / ((p : ℝ) - 1) := by
  unfold rr_t13709; rw [hp.primeFactors, Finset.prod_singleton]

theorem rr_six_v7k2 : rr_t13709 6 ≤ 3 := by
  have h := rr_mul_le_v7k2 2 3 (by norm_num) (by norm_num)
  rw [rr_prime_v7k2 2 Nat.prime_two, rr_prime_v7k2 3 Nat.prime_three] at h
  norm_num at h
  linarith

theorem rr_D0of_le_v7k2 (g a c : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (hc : 1 ≤ c) (hac : a ≠ c) :
    rr_t13709 ((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2)) ≤ 3 * rr_t13709 g * Rac_t13709 a c := by
  have hd := adist_pos_v7k2 a c hac
  have n1 : 6 * a ≠ 0 := by positivity
  have n2 : 6 * a * c ≠ 0 := by positivity
  have n3 : 6 * a * c * g ≠ 0 := by positivity
  have n4 : 6 * a * c * g * (a + c) ≠ 0 := by positivity
  have n5 : 6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) ≠ 0 := by positivity
  have r1 := rr_mul_le_v7k2 6 a (by norm_num) (by omega)
  have r2 := rr_mul_le_v7k2 (6 * a) c n1 (by omega)
  have r3 := rr_mul_le_v7k2 (6 * a * c) g n2 (by omega)
  have r4 := rr_mul_le_v7k2 (6 * a * c * g) (a + c) n3 (by omega)
  have r5 := rr_mul_le_v7k2 (6 * a * c * g * (a + c)) (a ^ 2 + c ^ 2) n4 (by positivity)
  have r6 := rr_mul_le_v7k2 (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2)) ((a - c + (c - a)) ^ 2) n5 (by positivity)
  rw [rr_pow_v7k2 _ 2 (by norm_num)] at r6
  have p0 := rr_nonneg_v7k2 a
  have p1 := rr_nonneg_v7k2 c
  have p2 := rr_nonneg_v7k2 g
  have p3 := rr_nonneg_v7k2 (a + c)
  have p4 := rr_nonneg_v7k2 (a ^ 2 + c ^ 2)
  have p5 := rr_nonneg_v7k2 ((a - c + (c - a)))
  have q1 : rr_t13709 (6 * a) ≤ 3 * rr_t13709 a := r1.trans (mul_le_mul_of_nonneg_right rr_six_v7k2 p0)
  have q2 : rr_t13709 (6 * a * c) ≤ 3 * rr_t13709 a * rr_t13709 c := r2.trans (mul_le_mul_of_nonneg_right q1 p1)
  have q3 : rr_t13709 (6 * a * c * g) ≤ 3 * rr_t13709 a * rr_t13709 c * rr_t13709 g := r3.trans (mul_le_mul_of_nonneg_right q2 p2)
  have q4 : rr_t13709 (6 * a * c * g * (a + c)) ≤ 3 * rr_t13709 a * rr_t13709 c * rr_t13709 g * rr_t13709 (a + c) :=
    r4.trans (mul_le_mul_of_nonneg_right q3 p3)
  have q5 : rr_t13709 (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2)) ≤
      3 * rr_t13709 a * rr_t13709 c * rr_t13709 g * rr_t13709 (a + c) * rr_t13709 (a ^ 2 + c ^ 2) :=
    r5.trans (mul_le_mul_of_nonneg_right q4 p4)
  have q6 := r6.trans (mul_le_mul_of_nonneg_right q5 p5)
  calc rr_t13709 (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2)
      ≤ 3 * rr_t13709 a * rr_t13709 c * rr_t13709 g * rr_t13709 (a + c) * rr_t13709 (a ^ 2 + c ^ 2) * rr_t13709 ((a - c + (c - a))) := q6
    _ = 3 * rr_t13709 g * (rr_t13709 a * rr_t13709 c * rr_t13709 ((a - c + (c - a))) * rr_t13709 (a + c) * rr_t13709 (a ^ 2 + c ^ 2)) := by ring

theorem inv_prod_eq_rr_v7k2 (n : ℕ) : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ = rr_t13709 n := by
  unfold rr_t13709
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) ≠ 0 := by positivity
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem triple_dvd_v7k2 (g a c : ℕ) :
    (∀ i, ![(c : ℤ), c, a, a] i ∣ (((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) : ℕ) : ℤ)) ∧
      ∀ i j, i ≠ j → (![(c : ℤ), c, a, a] i * ![(g : ℤ) * a, -((g : ℤ) * a), (g : ℤ) * c, -((g : ℤ) * c)] j - ![(c : ℤ), c, a, a] j * ![(g : ℤ) * a, -((g : ℤ) * a), (g : ℤ) * c, -((g : ℤ) * c)] i) ∣ (((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) : ℕ) : ℤ) := by
  rw [D0of_cast_v7k2]
  constructor
  · intro i
    fin_cases i <;> simp
    · exact ⟨6 * a * g * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, by ring⟩
    · exact ⟨6 * a * g * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, by ring⟩
    · exact ⟨6 * c * g * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, by ring⟩
    · exact ⟨6 * c * g * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, by ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (refine ⟨-3 * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, ?_⟩; ring1)
    | (refine ⟨3 * (a + c) * (a ^ 2 + c ^ 2) * ((a : ℤ) - c) ^ 2, ?_⟩; ring1)
    | (refine ⟨-6 * a * c * (a ^ 2 + c ^ 2) * ((a : ℤ) - c), ?_⟩; ring1)
    | (refine ⟨6 * a * c * (a ^ 2 + c ^ 2) * ((a : ℤ) - c), ?_⟩; ring1)
    | (refine ⟨-6 * a * c * (a + c) * ((a : ℤ) - c) ^ 2, ?_⟩; ring1)
    | (refine ⟨6 * a * c * (a + c) * ((a : ℤ) - c) ^ 2, ?_⟩; ring1)

/-- **Sieve bound for one triple.** -/
theorem triple_bound_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (g a c : ℕ) (hg : 1 ≤ g) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hac : a ≠ c) (Y W : ℕ) (hW : 1 ≤ W) :
    (((range Y).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧
        ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime)).card : ℝ) ≤
      Y * (3 * rr_t13709 g * Rac_t13709 a c) ^ 4 / (∑ m ∈ Icc 1 W, 1 / (m : ℝ)) ^ 4 + ((W : ℝ) ^ 8) ^ 3 +
        4 * (2 * W + 1) := by
  have hD := triple_dvd_v7k2 g a c
  have h2 : 2 ∣ (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) := ⟨3 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2, by ring⟩
  have h3 : 3 ∣ (6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2) := ⟨2 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2, by ring⟩
  have key := sieve4_bound_v7k2 hsel (![(c : ℤ), c, a, a]) (![(g : ℤ) * a, -((g : ℤ) * a), (g : ℤ) * c, -((g : ℤ) * c)])
    (by intro i; fin_cases i <;> simp <;> omega) ((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2)) (D0of_ne_zero_v7k2 g a c hg ha hc hac) h2 h3
    (by
      intro p _ hpD
      refine ⟨fun i hpi => hpD (Int.natCast_dvd_natCast.mp (hpi.trans (hD.1 i))), ?_⟩
      intro i j hij hpi
      exact hpD (Int.natCast_dvd_natCast.mp (hpi.trans (hD.2 i j hij))))
    Y W hW ((W : ℝ) ^ 8) (le_of_eq (by ring))
  have e : (range Y).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧
        ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime) =
      (range Y).filter (fun x : ℕ => ∀ i, (![(c : ℤ), c, a, a] i * (x : ℤ) + ![(g : ℤ) * a, -((g : ℤ) * a), (g : ℤ) * c, -((g : ℤ) * c)] i).natAbs.Prime) := by
    apply Finset.filter_congr
    intro x _
    simp [Fin.forall_fin_succ, ← sub_eq_add_neg]
  rw [e]
  refine key.trans ?_
  generalize hPi : (∏ p ∈ (((6 * a * c * g * (a + c) * (a ^ 2 + c ^ 2) * (a - c + (c - a)) ^ 2)).primeFactors : Finset ℕ), (1 - 1 / (p : ℝ))) = Pi
  generalize hH : (∑ m ∈ Icc 1 W, 1 / (m : ℝ)) = H_t13709
  have hPi0 : 0 < Pi := by
    rw [← hPi]
    apply Finset.prod_pos
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hH0 : 0 < H_t13709 := by
    rw [← hH]
    apply Finset.sum_pos (fun m hm => by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      positivity)
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hW⟩⟩
  have e2 : (Y : ℝ) / (Pi * H_t13709) ^ 4 = Y * (Pi⁻¹) ^ 4 / H_t13709 ^ 4 := by
    field_simp
  rw [e2, ← hPi, inv_prod_eq_rr_v7k2]
  have hb := pow_le_pow_left₀ (rr_nonneg_v7k2 _) (rr_D0of_le_v7k2 g a c hg ha hc hac) 4
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hY) (pow_nonneg hH0.le 4)
  linarith


-- ===== PSQ_param =====
/-!
# PSQ: parametrization of the nontrivial solutions

A nontrivial solution_v7k2 `p1 ^ 2 + p2 ^ 2 = q1 ^ 2 + q2 ^ 2` in primes `≤ X` has all four primes odd. With
`A = (p1 - q1) / 2`, `B = (p1 + q1) / 2`, `Cc = (q2 - p2) / 2`, `D = (q2 + p2) / 2` (after the sign is fixed),
`A B = Cc D`; with `g = gcd (A, Cc)`, `A = g a`, `Cc = g c`, `B = c h`, `D = a h`, the primes are
`c h ± g a` and `a h ± g c`. The map to `(sign, g, a, c, h)` is injective, so `#Sol ≤ 2 #T4`.
-/

set_option autoImplicit false

open Finset


theorem mem_T4_v7k2 (X g a c h : ℕ) : (g, a, c, h) ∈ (((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime)) ↔
    (1 ≤ g ∧ g < h ∧ 1 ≤ a ∧ 1 ≤ c ∧ a ≠ c ∧ c * h + g * a ≤ X ∧ a * h + g * c ≤ X ∧
      (c * h + g * a).Prime ∧ (c * h - g * a).Prime ∧ (a * h + g * c).Prime ∧ (a * h - g * c).Prime) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro H_t13709
    refine ⟨?_, H_t13709⟩
    obtain ⟨hg, hgh, ha, hc, -, h1, h2, -⟩ := H_t13709
    have e1 : g ≤ g * a := Nat.le_mul_of_pos_right g ha
    have e2 : h ≤ c * h := Nat.le_mul_of_pos_left h hc
    have e3 : a ≤ a * h := Nat.le_mul_of_pos_right a (by omega)
    have e4 : c ≤ c * h := Nat.le_mul_of_pos_right c (by omega)
    omega

theorem mem_Sol_v7k2 (X p1 p2 q1 q2 : ℕ) : (p1, p2, q1, q2) ∈ ((((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1))) ↔
    ((p1 ≤ X ∧ p1.Prime) ∧ (p2 ≤ X ∧ p2.Prime) ∧ (q1 ≤ X ∧ q1.Prime) ∧ (q2 ≤ X ∧ q2.Prime)) ∧
      p1 ^ 2 + p2 ^ 2 = q1 ^ 2 + q2 ^ 2 ∧ (q1, q2) ≠ (p1, p2) ∧ (q1, q2) ≠ (p2, p1) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

/-- **Parity.** All four primes of a nontrivial solution_v7k2 are odd, and the two sides share no prime. -/
theorem sol_odd_v7k2 (p1 p2 q1 q2 : ℕ) (h1 : p1.Prime) (h2 : p2.Prime) (h3 : q1.Prime) (h4 : q2.Prime)
    (heq : p1 ^ 2 + p2 ^ 2 = q1 ^ 2 + q2 ^ 2) (hn1 : (q1, q2) ≠ (p1, p2)) (hn2 : (q1, q2) ≠ (p2, p1)) :
    p1 % 2 = 1 ∧ p2 % 2 = 1 ∧ q1 % 2 = 1 ∧ q2 % 2 = 1 ∧ p1 ≠ q1 ∧ p1 ≠ q2 ∧ p2 ≠ q1 ∧ p2 ≠ q2 := by
  have sq_inj : ∀ x y : ℕ, x ^ 2 = y ^ 2 → x = y := fun x y h => Nat.pow_left_injective (by norm_num) h
  have d1 : p1 ≠ q1 := by
    intro e; subst e; apply hn1
    rw [sq_inj q2 p2 (by omega)]
  have d2 : p1 ≠ q2 := by
    intro e; subst e; apply hn2
    rw [sq_inj q1 p2 (by omega)]
  have d3 : p2 ≠ q1 := by
    intro e; subst e; apply hn2
    rw [sq_inj q2 p1 (by omega)]
  have d4 : p2 ≠ q2 := by
    intro e; subst e; apply hn1
    rw [sq_inj q1 p1 (by omega)]
  have m : ∀ x : ℕ, x.Prime → (x = 2 ∧ x ^ 2 = 4) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
    intro x hx
    rcases hx.eq_two_or_odd with h | h
    · left; subst h; norm_num
    · right; refine ⟨h, ?_⟩
      rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h4 | h4 <;> simp [Nat.pow_mod, h4]
  rcases m p1 h1 with ⟨e1, s1⟩ | ⟨o1, s1⟩ <;> rcases m p2 h2 with ⟨e2, s2⟩ | ⟨o2, s2⟩ <;>
    rcases m q1 h3 with ⟨e3, s3⟩ | ⟨o3, s3⟩ <;> rcases m q2 h4 with ⟨e4, s4⟩ | ⟨o4, s4⟩ <;>
    first
    | exact ⟨o1, o2, o3, o4, d1, d2, d3, d4⟩
    | (exfalso; omega)

theorem prm_spec_v7k2 (u v z w : ℕ) (hu : u % 2 = 1) (hv : v % 2 = 1) (hz : z % 2 = 1) (hw : w % 2 = 1)
    (huv : v < u) (hwz : w < z) (heq : u ^ 2 + w ^ 2 = v ^ 2 + z ^ 2) (g a c h : ℕ)
    (hp : (Nat.gcd ((u - v) / 2) ((z - w) / 2), (u - v) / 2 / Nat.gcd ((u - v) / 2) ((z - w) / 2), (z - w) / 2 / Nat.gcd ((u - v) / 2) ((z - w) / 2), (u + v) / 2 / ((z - w) / 2 / Nat.gcd ((u - v) / 2) ((z - w) / 2))) = (g, a, c, h)) :
    u = c * h + g * a ∧ v + g * a = c * h ∧ z = a * h + g * c ∧ w + g * c = a * h ∧
      1 ≤ g ∧ 1 ≤ a ∧ 1 ≤ c ∧ (a = c → u = z) := by
  simp only [Prod.mk.injEq] at hp
  obtain ⟨hg, ha, hc, hh⟩ := hp
  generalize hA : (u - v) / 2 = A at hg ha hc hh
  generalize hC : (z - w) / 2 = Cc at hg ha hc hh
  generalize hB : (u + v) / 2 = B at hh
  rw [hg] at ha hc hh
  rw [hc] at hh
  have eA : u = v + 2 * A := by omega
  have eB : B = v + A := by omega
  have eC : z = w + 2 * Cc := by omega
  have A1 : 1 ≤ A := by omega
  have C1 : 1 ≤ Cc := by omega
  have key : A * B = Cc * (w + Cc) := by
    rw [eA, eC] at heq
    rw [eB]
    have heq' : ((v : ℤ) + 2 * A) ^ 2 + w ^ 2 = v ^ 2 + (w + 2 * Cc) ^ 2 := by exact_mod_cast heq
    have h4 : (4 : ℤ) * (A * (v + A)) = 4 * (Cc * (w + Cc)) := by linear_combination heq'
    have h5 : ((A : ℤ) * (v + A)) = Cc * (w + Cc) := mul_left_cancel₀ (by norm_num) h4
    exact_mod_cast h5
  have gpos : 0 < g := by rw [← hg]; exact Nat.gcd_pos_of_pos_left _ A1
  have gA : g * a = A := by rw [← ha, ← hg]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left A Cc)
  have gC : g * c = Cc := by rw [← hc, ← hg]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right A Cc)
  have cop : Nat.Coprime a c := by
    rw [← ha, ← hc, ← hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ A1)
  have a1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at gA; omega
    · exact h0
  have c1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at gC; omega
    · exact h0
  have aB : a * B = c * (w + Cc) := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    calc g * (a * B) = (g * a) * B := by ring
      _ = Cc * (w + Cc) := by rw [gA, key]
      _ = g * (c * (w + Cc)) := by rw [← gC]; ring
  have hcB : c ∣ B := cop.symm.dvd_of_dvd_mul_left ⟨w + Cc, aB⟩
  have Bch : c * h = B := by rw [← hh]; exact Nat.mul_div_cancel' hcB
  have Dah : a * h = w + Cc := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < c by omega)
    calc c * (a * h) = a * (c * h) := by ring
      _ = c * (w + Cc) := by rw [Bch, aB]
  refine ⟨by omega, by omega, by omega, by omega, by omega, a1, c1, ?_⟩
  intro eac
  subst eac
  have a1' : a = 1 := by
    have h1 := cop
    unfold Nat.Coprime at h1
    rwa [Nat.gcd_self] at h1
  subst a1'
  omega

theorem g_lt_h_v7k2 (g a c h v w : ℕ) (hv : 1 ≤ v) (hw : 1 ≤ w) (e1 : v + g * a = c * h) (e2 : w + g * c = a * h) :
    g < h := by
  by_contra hgh
  have hgh : h ≤ g := by omega
  have m1 : c * h ≤ c * g := Nat.mul_le_mul_left c hgh
  have m2 : a * h ≤ a * g := Nat.mul_le_mul_left a hgh
  have : g * a < g * c := by nlinarith
  have : g * c < g * a := by nlinarith
  omega

theorem fmap_spec_v7k2 (X : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ ((((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))) :
    (if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2))))) ∈ range 2 ×ˢ (((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime)) ∧ (if ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).1 = 0 then (((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 + ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 - ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 - ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 + ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1) else (((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 - ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 + ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 + ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1, ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.2 - ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.1 * ((if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2)))))).2.2.2.1)) = t := by
  obtain ⟨p1, p2, q1, q2⟩ := t
  rw [mem_Sol_v7k2] at ht
  obtain ⟨⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, ⟨x4, h4⟩⟩, heq, hn1, hn2⟩ := ht
  obtain ⟨o1, o2, o3, o4, d1, d2, d3, d4⟩ := sol_odd_v7k2 p1 p2 q1 q2 h1 h2 h3 h4 heq hn1 hn2
  have t1 := h1.two_le
  have t2 := h2.two_le
  have t3 := h3.two_le
  have t4 := h4.two_le
  by_cases hq : q1 < p1
  · have hq2 : p2 < q2 := by
      by_contra hc
      have hc : q2 ≤ p2 := by omega
      have := Nat.pow_lt_pow_left hq (by norm_num : (2 : ℕ) ≠ 0)
      have := Nat.pow_le_pow_left hc 2
      omega
    simp only [if_pos hq]
    rcases hP : (Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (p1 - q1) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (q2 - p2) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (p1 + q1) / 2 / ((q2 - p2) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2))) with ⟨g, a, c, h⟩
    simp only [Prod.mk.injEq] at hP
    obtain ⟨hg, ha, hc, hh⟩ := hP
    have hpre : (Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (p1 - q1) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (q2 - p2) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2), (p1 + q1) / 2 / ((q2 - p2) / 2 / Nat.gcd ((p1 - q1) / 2) ((q2 - p2) / 2))) = (g, a, c, h) :=
      Prod.ext_iff.2 ⟨hg, Prod.ext_iff.2 ⟨ha, Prod.ext_iff.2 ⟨hc, hh⟩⟩⟩
    rw [hh, hc, ha, hg]
    obtain ⟨e1, e2, e3, e4, g1, a1, c1, eac⟩ :=
      prm_spec_v7k2 p1 q1 q2 p2 o1 o3 o4 o2 hq hq2 (by omega) g a c h hpre
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩, ?_⟩
    · rw [mem_T4_v7k2]
      have ef1 : c * h - g * a = q1 := by omega
      have ef2 : a * h - g * c = p2 := by omega
      refine ⟨g1, g_lt_h_v7k2 g a c h q1 p2 (by omega) (by omega) e2 e4, a1, c1,
        fun e => d2 (eac e), by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [← e1]; exact h1
      · rw [ef1]; exact h3
      · rw [← e3]; exact h4
      · rw [ef2]; exact h2
    · simp only [↓reduceIte, Prod.mk.injEq]
      omega
  · have hq' : p1 < q1 := by omega
    have hq2 : q2 < p2 := by
      by_contra hc
      have hc : p2 ≤ q2 := by omega
      have := Nat.pow_lt_pow_left hq' (by norm_num : (2 : ℕ) ≠ 0)
      have := Nat.pow_le_pow_left hc 2
      omega
    simp only [if_neg hq]
    rcases hP : (Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (q1 - p1) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (p2 - q2) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (q1 + p1) / 2 / ((p2 - q2) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2))) with ⟨g, a, c, h⟩
    simp only [Prod.mk.injEq] at hP
    obtain ⟨hg, ha, hc, hh⟩ := hP
    have hpre : (Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (q1 - p1) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (p2 - q2) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2), (q1 + p1) / 2 / ((p2 - q2) / 2 / Nat.gcd ((q1 - p1) / 2) ((p2 - q2) / 2))) = (g, a, c, h) :=
      Prod.ext_iff.2 ⟨hg, Prod.ext_iff.2 ⟨ha, Prod.ext_iff.2 ⟨hc, hh⟩⟩⟩
    rw [hh, hc, ha, hg]
    obtain ⟨e1, e2, e3, e4, g1, a1, c1, eac⟩ :=
      prm_spec_v7k2 q1 p1 p2 q2 o3 o1 o2 o4 hq' hq2 (by omega) g a c h hpre
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by norm_num), ?_⟩, ?_⟩
    · rw [mem_T4_v7k2]
      have ef1 : c * h - g * a = p1 := by omega
      have ef2 : a * h - g * c = q2 := by omega
      refine ⟨g1, g_lt_h_v7k2 g a c h p1 q2 (by omega) (by omega) e2 e4, a1, c1,
        fun e => d3 (eac e).symm, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [← e1]; exact h3
      · rw [ef1]; exact h1
      · rw [← e3]; exact h2
      · rw [ef2]; exact h4
    · simp only [one_ne_zero, ↓reduceIte, Prod.mk.injEq]
      omega

/-- **`#Sol ≤ 2 #T4`.** -/
theorem card_Sol_le_v7k2 (X : ℕ) : (((((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))).card ≤ 2 * ((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).card := by
  have h := Finset.card_le_card_of_injOn (s := ((((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))) (t := range 2 ×ˢ (((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime)))
    (fun t => (if t.2.2.1 < t.1 then (0, (Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 - t.2.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2), (t.1 + t.2.2.1) / 2 / ((t.2.2.2 - t.2.1) / 2 / Nat.gcd ((t.1 - t.2.2.1) / 2) ((t.2.2.2 - t.2.1) / 2)))) else (1, (Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 - t.1) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2), (t.2.2.1 + t.1) / 2 / ((t.2.1 - t.2.2.2) / 2 / Nat.gcd ((t.2.2.1 - t.1) / 2) ((t.2.1 - t.2.2.2) / 2))))))
    (by intro t ht; exact (fmap_spec_v7k2 X t ht).1)
    (by
      intro x hx y hy hxy
      have h1 := (fmap_spec_v7k2 X x hx).2
      have h2 := (fmap_spec_v7k2 X y hy).2
      rw [← h1, ← h2]
      dsimp only at hxy
      rw [hxy])
  rw [Finset.card_product, Finset.card_range] at h
  exact h

/-- **The collision count is at most `#((((range ((√n) + 1)).filter Nat.Prime) ×ˢ ((range ((√n) + 1)).filter Nat.Prime) ×ˢ ((range ((√n) + 1)).filter Nat.Prime) ×ˢ ((range ((√n) + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))`.** -/
theorem collision_le_v7k2 (n₁ n : ℕ) : (let Q := ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)).product ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)); ∑ i ∈ Q, ∑ j ∈ Q, if ((i.1 : ℤ) ^ 2 + (i.2 : ℤ) ^ 2) = ((j.1 : ℤ) ^ 2 + (j.2 : ℤ) ^ 2) ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ ((((((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))).card : ℝ) := by
  dsimp only
  rw [← Finset.sum_product']
  rw [Finset.sum_boole]
  have hm : ∀ p : ℕ, (p ∈ range (n + 1) ∧ Nat.Prime p ∧ cutoff n₁ n < ↑(p ^ 2) ∧ p ^ 2 ≤ n) → p ≤ Nat.sqrt n ∧ p.Prime := by
    intro p hp
    exact ⟨Nat.le_sqrt'.mpr hp.2.2.2, hp.2.1⟩
  exact_mod_cast Finset.card_le_card_of_injOn
    (fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.1.2, x.2.1, x.2.2))
    (by
      intro x hx
      obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ := x
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx
      obtain ⟨⟨⟨m1, m2⟩, ⟨m3, m4⟩⟩, hf, hne1, hne2⟩ := hx
      simp only [Finset.mem_coe]
      rw [mem_Sol_v7k2]
      refine ⟨⟨hm i1 m1, hm i2 m2, hm j1 m3, hm j2 m4⟩, ?_, ?_, ?_⟩
      · exact_mod_cast hf
      · intro e; exact hne1 (by simpa using e)
      · intro e; exact hne2 (by simpa using e))
    (by
      intro x _ y _ hxy
      obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ := x
      obtain ⟨⟨k1, k2⟩, ⟨l1, l2⟩⟩ := y
      simp only [Prod.mk.injEq] at hxy ⊢
      tauto)


-- ===== PSQ_sum =====
/-!
# PSQ: the sum of the triple bounds over the parameters

`#(((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime)) ≤ 3 A0 CT_t13709 (1 + log N) + 3 X E N (1 + log N)` with `N = √X`, `A0 = 162 e^{cK_t13709 4} X ^ 2 / H_W ^ 4`,
`E = W ^ 24 + 4 (2 W + 1)`. Case 1 (`max a c ≤ h`): sieve in `h` for fixed `(g, a, c)`. Case 2 (`h < max a c`):
sieve in `x = max a c` for fixed `(g, h, z = min a c)`, the triple `(z, h, g)`.
-/

set_option autoImplicit false

open Finset


theorem Es_nonneg_v7k2 (W : ℕ) : 0 ≤ Es_t13709 W := by unfold Es_t13709; positivity

theorem Hs_pos_v7k2 (W : ℕ) (hW : 1 ≤ W) : 0 < Hs_t13709 W := by
  unfold Hs_t13709
  apply Finset.sum_pos (fun m hm => by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    positivity)
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hW⟩⟩

theorem natAbs_eq_of_cast_v7k2 (e : ℤ) (n : ℕ) (h : e = n ∨ e = -n) : e.natAbs = n := by
  rcases h with h | h <;> simp [h]

/-- Sum of the triple bound over the first parameter. -/
theorem sum_triple_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (W a c M : ℕ) (hW : 1 ≤ W) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hac : a ≠ c) :
    ∑ g ∈ Ioc 0 M, ((((range (M + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).card : ℝ) ≤
      162 * Real.exp (cK_t13709 4) * (M : ℝ) ^ 2 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 + M * Es_t13709 W := by
  have hH := Hs_pos_v7k2 W hW
  have step : ∀ g ∈ Ioc 0 M, ((((range (M + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).card : ℝ) ≤
      ((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) * rr_t13709 g ^ 4 + Es_t13709 W := by
    intro g hg
    have := triple_bound_v7k2 hsel g a c (Finset.mem_Ioc.mp hg).1 ha hc hac (M + 1) W hW
    have e : ((M + 1 : ℕ) : ℝ) * (3 * rr_t13709 g * Rac_t13709 a c) ^ 4 / (∑ m ∈ Icc 1 W, 1 / (m : ℝ)) ^ 4 =
        ((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) * rr_t13709 g ^ 4 := by
      unfold Hs_t13709; ring
    rw [e] at this
    unfold Es_t13709
    linarith [this]
  have hm := moment_lin_v7k2 4 M
  have h0 : 0 ≤ ((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) := by positivity
  have hE := Real.exp_pos (cK_t13709 4)
  have hMM : ((M + 1 : ℕ) : ℝ) * M ≤ 2 * (M : ℝ) ^ 2 := by
    have : M + 1 ≤ 2 * M ∨ M = 0 := by omega
    rcases this with h | h
    · have : ((M + 1 : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast h
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    · subst h; simp
  have hK : 0 ≤ 81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 * Real.exp (cK_t13709 4) := by positivity
  calc ∑ g ∈ Ioc 0 M, ((((range (M + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).card : ℝ)
      ≤ ∑ g ∈ Ioc 0 M, (((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) * rr_t13709 g ^ 4 + Es_t13709 W) :=
        Finset.sum_le_sum step
    _ = ((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) * ∑ g ∈ Ioc 0 M, rr_t13709 g ^ 4 + M * Es_t13709 W := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Finset.mul_sum]
        simp
    _ ≤ ((M + 1 : ℕ) : ℝ) * (81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4) * (Real.exp (cK_t13709 4) * M) + M * Es_t13709 W := by
        linarith [mul_le_mul_of_nonneg_left hm h0]
    _ = 81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 * Real.exp (cK_t13709 4) * (((M + 1 : ℕ) : ℝ) * M) + M * Es_t13709 W := by ring
    _ ≤ 81 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 * Real.exp (cK_t13709 4) * (2 * (M : ℝ) ^ 2) + M * Es_t13709 W := by
        linarith [mul_le_mul_of_nonneg_left hMM hK]
    _ = 162 * Real.exp (cK_t13709 4) * (M : ℝ) ^ 2 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 + M * Es_t13709 W := by ring

/-- The final double sum over `(a, c)`. -/
theorem double_sum_bound_v7k2 (N : ℕ) (S : ℕ → Finset ℕ) (hS : ∀ a ∈ Ioc 0 N, S a ⊆ Ioc 0 N) (A0 B0 : ℝ)
    (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) :
    ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, (A0 * (Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2) + B0 / a) ≤
      A0 * (CT_t13709 * (1 + Real.log N)) + B0 * N * (1 + Real.log N) := by
  have h1 : ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2 ≤ CT_t13709 * (1 + Real.log N) := by
    refine le_trans ?_ (Tsum_le_v7k2 N)
    apply Finset.sum_le_sum; intro a ha
    apply Finset.sum_le_sum_of_subset_of_nonneg (hS a ha)
    intro c _ _; positivity
  have h2 : ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, B0 / (a : ℝ) ≤ B0 * N * (1 + Real.log N) := by
    calc ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, B0 / (a : ℝ) ≤ ∑ a ∈ Ioc 0 N, (N : ℝ) * (B0 / a) := by
          apply Finset.sum_le_sum; intro a ha
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_le_card (hS a ha)
          rw [Nat.card_Ioc, Nat.sub_zero] at this
          exact_mod_cast this
      _ = B0 * N * ∑ a ∈ Ioc 0 N, (1 : ℝ) / a := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ B0 * N * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harm_le_v7k2 N) (by positivity)
  have e : ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, (A0 * (Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2) + B0 / a) =
      A0 * ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2 +
        ∑ a ∈ Ioc 0 N, ∑ c ∈ S a, B0 / (a : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h1 hA0]

theorem case1_sub_v7k2 (X : ℕ) : ((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2) ⊆
    (Ioc 0 (Nat.sqrt X)).biUnion (fun a => ((Ioc 0 (Nat.sqrt X)).erase a).biUnion (fun c =>
      (Ioc 0 (X / max a c)).biUnion (fun g => (((range (X / max a c + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).image (fun h => (g, a, c, h))))) := by
  intro t ht
  obtain ⟨g, a, c, h⟩ := t
  rw [Finset.mem_filter, mem_T4_v7k2] at ht
  obtain ⟨⟨g1, gh, a1, c1, ac, b1, b2, P1, P2, P3, P4⟩, hm⟩ := ht
  dsimp only at hm
  have f1 : g * a + 2 ≤ c * h := by have := P2.two_le; omega
  have f2 : g * c + 2 ≤ a * h := by have := P4.two_le; omega
  have ma : a ≤ h := le_trans (le_max_left a c) hm
  have mc : c ≤ h := le_trans (le_max_right a c) hm
  have hmpos : 0 < max a c := lt_of_lt_of_le a1 (le_max_left a c)
  have mh : max a c * h ≤ X := by
    rcases le_total a c with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]; omega
  have aN : a ≤ Nat.sqrt X := Nat.le_sqrt.mpr (le_trans (Nat.mul_le_mul_left a ma) (by omega))
  have cN : c ≤ Nat.sqrt X := Nat.le_sqrt.mpr (le_trans (Nat.mul_le_mul_left c mc) (by omega))
  have gM : g ≤ X / max a c := (Nat.le_div_iff_mul_le hmpos).mpr
    (le_trans (Nat.mul_le_mul_right _ gh.le) (by rw [Nat.mul_comm]; exact mh))
  have hM : h < X / max a c + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hmpos).mpr (by rw [Nat.mul_comm]; exact mh))
  refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ioc.mpr ⟨a1, aN⟩, Finset.mem_biUnion.mpr ⟨c,
    Finset.mem_erase.mpr ⟨Ne.symm ac, Finset.mem_Ioc.mpr ⟨c1, cN⟩⟩, Finset.mem_biUnion.mpr ⟨g,
    Finset.mem_Ioc.mpr ⟨g1, gM⟩, Finset.mem_image.mpr ⟨h, ?_, rfl⟩⟩⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, ?_, ?_, ?_, ?_⟩
  · rw [natAbs_eq_of_cast_v7k2 _ (c * h + g * a) (Or.inl (by push_cast; ring))]; exact P1
  · rw [natAbs_eq_of_cast_v7k2 _ (c * h - g * a) (Or.inl (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
    exact P2
  · rw [natAbs_eq_of_cast_v7k2 _ (a * h + g * c) (Or.inl (by push_cast; ring))]; exact P3
  · rw [natAbs_eq_of_cast_v7k2 _ (a * h - g * c) (Or.inl (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
    exact P4

theorem case1_le_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (X W : ℕ) (hW : 1 ≤ W) :
    (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) ≤
      162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (CT_t13709 * (1 + Real.log (Nat.sqrt X))) +
        X * Es_t13709 W * (Nat.sqrt X : ℕ) * (1 + Real.log (Nat.sqrt X)) := by
  have hnat : (((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2)).card ≤
      ∑ a ∈ Ioc 0 (Nat.sqrt X), ∑ c ∈ (Ioc 0 (Nat.sqrt X)).erase a, ∑ g ∈ Ioc 0 (X / max a c),
        (((range (X / max a c + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).card := by
    refine (Finset.card_le_card (case1_sub_v7k2 X)).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => ?_)
    exact Finset.card_image_le
  have hreal : (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) ≤
      ∑ a ∈ Ioc 0 (Nat.sqrt X), ∑ c ∈ (Ioc 0 (Nat.sqrt X)).erase a, ∑ g ∈ Ioc 0 (X / max a c),
        ((((range (X / max a c + 1)).filter (fun x : ℕ => ((c : ℤ) * x + g * a).natAbs.Prime ∧ ((c : ℤ) * x - g * a).natAbs.Prime ∧ ((a : ℤ) * x + g * c).natAbs.Prime ∧ ((a : ℤ) * x - g * c).natAbs.Prime))).card : ℝ) := by exact_mod_cast hnat
  have hH := Hs_pos_v7k2 W hW
  refine hreal.trans (le_trans ?_ (double_sum_bound_v7k2 (Nat.sqrt X) (fun a => (Ioc 0 (Nat.sqrt X)).erase a)
    (fun a _ => Finset.erase_subset a _) (162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4) (X * Es_t13709 W)
    (by positivity) (by have := Es_nonneg_v7k2 W; positivity)))
  apply Finset.sum_le_sum; intro a ha; apply Finset.sum_le_sum; intro c hc
  have ha1 : 1 ≤ a := (Finset.mem_Ioc.mp ha).1
  have hc' := Finset.mem_erase.mp hc
  have hc1 : 1 ≤ c := (Finset.mem_Ioc.mp hc'.2).1
  refine (sum_triple_v7k2 hsel W a c (X / max a c) hW ha1 hc1 (Ne.symm hc'.1)).trans ?_
  have hm1 : (1 : ℝ) ≤ ((max a c : ℕ) : ℝ) := by exact_mod_cast le_trans ha1 (le_max_left a c)
  have hMm : ((X / max a c : ℕ) : ℝ) ≤ (X : ℝ) / ((max a c : ℕ) : ℝ) := Nat.cast_div_le
  have hMa : ((X / max a c : ℕ) : ℝ) ≤ (X : ℝ) / a := hMm.trans
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast ha1) (by exact_mod_cast le_max_left a c))
  have e1 : 162 * Real.exp (cK_t13709 4) * ((X / max a c : ℕ) : ℝ) ^ 2 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 ≤
      162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2) := by
    have : 162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (Rac_t13709 a c ^ 4 / ((max a c : ℕ) : ℝ) ^ 2) =
        162 * Real.exp (cK_t13709 4) * ((X : ℝ) / ((max a c : ℕ) : ℝ)) ^ 2 * Rac_t13709 a c ^ 4 / Hs_t13709 W ^ 4 := by ring
    rw [this]; gcongr
  have e2 : ((X / max a c : ℕ) : ℝ) * Es_t13709 W ≤ X * Es_t13709 W / a := by
    have : (X : ℝ) * Es_t13709 W / a = Es_t13709 W * (X / a) := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left hMa (Es_nonneg_v7k2 W)
  linarith

theorem case2_sub_v7k2 (X : ℕ) : ((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => ¬ max t.2.1 t.2.2.1 ≤ t.2.2.2) ⊆
    (Ioc 0 (Nat.sqrt X)).biUnion (fun h => (Ioo 0 h).biUnion (fun g => (Ioc 0 (X / h)).biUnion (fun z =>
      (((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))).image (fun x => (g, x, z, h)) ∪
        (((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))).image (fun x => (g, z, x, h))))) := by
  intro t ht
  obtain ⟨g, a, c, h⟩ := t
  rw [Finset.mem_filter, mem_T4_v7k2] at ht
  obtain ⟨⟨g1, gh, a1, c1, ac, b1, b2, P1, P2, P3, P4⟩, hm⟩ := ht
  dsimp only at hm
  have hm' : h < max a c := not_le.mp hm
  have f1 : g * a + 2 ≤ c * h := by have := P2.two_le; omega
  have f2 : g * c + 2 ≤ a * h := by have := P4.two_le; omega
  have h0 : 0 < h := by omega
  have ahX : a * h ≤ X := by omega
  have chX : c * h ≤ X := by omega
  have hN : h ≤ Nat.sqrt X := by
    apply Nat.le_sqrt.mpr
    rcases le_total a c with hle | hle
    · rw [max_eq_right hle] at hm'
      have := Nat.mul_le_mul_right h hm'.le
      omega
    · rw [max_eq_left hle] at hm'
      have := Nat.mul_le_mul_right h hm'.le
      omega
  have aM : a ≤ X / h := (Nat.le_div_iff_mul_le h0).mpr ahX
  have cM : c ≤ X / h := (Nat.le_div_iff_mul_le h0).mpr chX
  refine Finset.mem_biUnion.mpr ⟨h, Finset.mem_Ioc.mpr ⟨h0, hN⟩,
    Finset.mem_biUnion.mpr ⟨g, Finset.mem_Ioo.mpr ⟨g1, gh⟩, ?_⟩⟩
  rcases lt_or_gt_of_ne ac with hlt | hgt
  · refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ioc.mpr ⟨a1, aM⟩,
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨c, ?_, rfl⟩))⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cM), ?_, ?_, ?_, ?_⟩
    · rw [natAbs_eq_of_cast_v7k2 _ (a * h + g * c) (Or.inl (by push_cast; ring))]; exact P3
    · rw [natAbs_eq_of_cast_v7k2 _ (a * h - g * c) (Or.inr (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
      exact P4
    · rw [natAbs_eq_of_cast_v7k2 _ (c * h + g * a) (Or.inl (by push_cast; ring))]; exact P1
    · rw [natAbs_eq_of_cast_v7k2 _ (c * h - g * a) (Or.inl (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
      exact P2
  · refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_Ioc.mpr ⟨c1, cM⟩,
      Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨a, ?_, rfl⟩))⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le aM), ?_, ?_, ?_, ?_⟩
    · rw [natAbs_eq_of_cast_v7k2 _ (c * h + g * a) (Or.inl (by push_cast; ring))]; exact P1
    · rw [natAbs_eq_of_cast_v7k2 _ (c * h - g * a) (Or.inr (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
      exact P2
    · rw [natAbs_eq_of_cast_v7k2 _ (a * h + g * c) (Or.inl (by push_cast; ring))]; exact P3
    · rw [natAbs_eq_of_cast_v7k2 _ (a * h - g * c) (Or.inl (by rw [Nat.cast_sub (by omega)]; push_cast; ring))]
      exact P4

theorem case2_le_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (X W : ℕ) (hW : 1 ≤ W) :
    (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => ¬ max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) ≤
      2 * (162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (CT_t13709 * (1 + Real.log (Nat.sqrt X))) +
        X * Es_t13709 W * (Nat.sqrt X : ℕ) * (1 + Real.log (Nat.sqrt X))) := by
  have hnat : (((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => ¬ max t.2.1 t.2.2.1 ≤ t.2.2.2)).card ≤
      ∑ h ∈ Ioc 0 (Nat.sqrt X), ∑ g ∈ Ioo 0 h, ∑ z ∈ Ioc 0 (X / h), 2 * (((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))).card := by
    refine (Finset.card_le_card (case2_sub_v7k2 X)).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun h _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => ?_)
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := ((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))) (f := fun x => (g, x, z, h))
    have := Finset.card_image_le (s := ((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))) (f := fun x => (g, z, x, h))
    omega
  have hreal : (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => ¬ max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) ≤
      ∑ h ∈ Ioc 0 (Nat.sqrt X), ∑ g ∈ Ioo 0 h,
        2 * ∑ z ∈ Ioc 0 (X / h), ((((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))).card : ℝ) := by
    refine (by exact_mod_cast hnat : _ ≤ ∑ h ∈ Ioc 0 (Nat.sqrt X), ∑ g ∈ Ioo 0 h, ∑ z ∈ Ioc 0 (X / h),
      ((2 * (((range (X / h + 1)).filter (fun x : ℕ => ((g : ℤ) * x + z * h).natAbs.Prime ∧ ((g : ℤ) * x - z * h).natAbs.Prime ∧ ((h : ℤ) * x + z * g).natAbs.Prime ∧ ((h : ℤ) * x - z * g).natAbs.Prime))).card : ℕ) : ℝ)).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro g _
    rw [Finset.mul_sum]; push_cast; rfl
  have hH := Hs_pos_v7k2 W hW
  have hsub : ∀ h ∈ Ioc 0 (Nat.sqrt X), Ioo 0 h ⊆ Ioc 0 (Nat.sqrt X) := by
    intro h hh g hg
    have := Finset.mem_Ioc.mp hh
    have := Finset.mem_Ioo.mp hg
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have key := double_sum_bound_v7k2 (Nat.sqrt X) (fun h => Ioo 0 h) hsub
    (162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4) (X * Es_t13709 W) (by positivity)
    (by have := Es_nonneg_v7k2 W; positivity)
  refine hreal.trans (le_trans ?_ (mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro h hh; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro g hg
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hg' := Finset.mem_Ioo.mp hg
  have h1 : 1 ≤ h := by omega
  refine (sum_triple_v7k2 hsel W h g (X / h) hW h1 hg'.1 (by omega)).trans ?_
  have hmax : ((max h g : ℕ) : ℝ) = h := by rw [max_eq_left hg'.2.le]
  rw [hmax]
  have hMm : ((X / h : ℕ) : ℝ) ≤ (X : ℝ) / h := Nat.cast_div_le
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have e1 : 162 * Real.exp (cK_t13709 4) * ((X / h : ℕ) : ℝ) ^ 2 * Rac_t13709 h g ^ 4 / Hs_t13709 W ^ 4 ≤
      162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (Rac_t13709 h g ^ 4 / (h : ℝ) ^ 2) := by
    have : 162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (Rac_t13709 h g ^ 4 / (h : ℝ) ^ 2) =
        162 * Real.exp (cK_t13709 4) * ((X : ℝ) / h) ^ 2 * Rac_t13709 h g ^ 4 / Hs_t13709 W ^ 4 := by ring
    rw [this]; gcongr
  have e2 : ((X / h : ℕ) : ℝ) * Es_t13709 W ≤ X * Es_t13709 W / h := by
    have : (X : ℝ) * Es_t13709 W / h = Es_t13709 W * (X / h) := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left hMm (Es_nonneg_v7k2 W)
  linarith

/-- **The parameter count.** -/
theorem T4_card_le_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (X W : ℕ) (hW : 1 ≤ W) :
    (((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).card : ℝ) ≤
      3 * (162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (CT_t13709 * (1 + Real.log (Nat.sqrt X)))) +
        3 * (X * Es_t13709 W * (Nat.sqrt X : ℕ) * (1 + Real.log (Nat.sqrt X))) := by
  have e := Finset.card_filter_add_card_filter_not (s := (((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))) (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2)
  have c1 := case1_le_v7k2 hsel X W hW
  have c2 := case2_le_v7k2 hsel X W hW
  have hr : (((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).card : ℝ) = (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) +
      (((((((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).filter (fun t => ¬ max t.2.1 t.2.2.1 ≤ t.2.2.2)).card : ℕ) : ℝ) := by
    exact_mod_cast e.symm
  have hH := Hs_pos_v7k2 W hW
  have hlog : 0 ≤ Real.log (Nat.sqrt X) := Real.log_natCast_nonneg _
  have hCT : 0 ≤ CT_t13709 := by unfold CT_t13709 CQ_t13709; positivity
  have hA : 0 ≤ 162 * Real.exp (cK_t13709 4) * (X : ℝ) ^ 2 / Hs_t13709 W ^ 4 * (CT_t13709 * (1 + Real.log (Nat.sqrt X))) := by
    positivity
  have hB : 0 ≤ (X : ℝ) * Es_t13709 W * (Nat.sqrt X : ℕ) * (1 + Real.log (Nat.sqrt X)) := by
    have := Es_nonneg_v7k2 W; positivity
  linarith


-- ===== PSQ_final =====
/-!
# PSQ: the final estimate

With `X = √n`, `N = √X`, `W = √^[6] X` (so `W ^ 64 ≤ X < (W + 1) ^ 64`):
`collisionCount ≤ #((((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime) ×ˢ ((range (X + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1))) ≤ 2 #(((range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1) ×ˢ range (X + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ X ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ X ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime)) ≤ K n / log ^ 3 n` once `16 ≤ n` and `log ^ 64 n ≤ n / 4`.
-/

set_option autoImplicit false

open Finset


theorem iter_sqrt_v7k2 (k m : ℕ) : (Nat.sqrt^[k] m) ^ (2 ^ k) ≤ m ∧ m < (Nat.sqrt^[k] m + 1) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : Nat.sqrt (Nat.sqrt^[k] m) ^ 2 ≤ Nat.sqrt^[k] m := Nat.sqrt_le' _
    have h2 : Nat.sqrt^[k] m < (Nat.sqrt (Nat.sqrt^[k] m) + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e, pow_mul, pow_mul]
    exact ⟨le_trans (Nat.pow_le_pow_left h1 _) ih.1, lt_of_lt_of_le ih.2 (Nat.pow_le_pow_left h2 _)⟩

theorem iter_pos_v7k2 (k m : ℕ) (h : 1 ≤ m) : 1 ≤ Nat.sqrt^[k] m := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.sqrt_pos.mpr ih

theorem Hs_ge_log_v7k2 (W : ℕ) : Real.log ((W : ℝ) + 1) ≤ Hs_t13709 W := by
  have h := log_add_one_le_harmonic W
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  unfold Hs_t13709
  simpa [one_div] using h

theorem power_bound_v7k2 (x y w L n : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (_hw : 0 ≤ w) (_hL : 0 ≤ L) (hy2 : y ^ 2 ≤ x)
    (hw64 : w ^ 64 ≤ x) (hL32 : L ^ 32 ≤ x) (hxn : x ^ 2 ≤ n) : x * y * w ^ 24 * L ^ 4 ≤ n := by
  have a : (x * y * w ^ 24 * L ^ 4) ^ 8 = x ^ 8 * (y ^ 2) ^ 4 * (w ^ 64) ^ 3 * L ^ 32 := by ring
  have b1 : (y ^ 2) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hy2 4
  have b2 : (w ^ 64) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hw64 3
  have c : x ^ 8 * (y ^ 2) ^ 4 * (w ^ 64) ^ 3 * L ^ 32 ≤ x ^ 8 * x ^ 4 * x ^ 3 * x :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b1 (by positivity)) b2 (by positivity) (by positivity))
      hL32 (by positivity) (by positivity)
  have d : x ^ 8 * x ^ 4 * x ^ 3 * x = (x ^ 2) ^ 8 := by ring
  have e : (x ^ 2) ^ 8 ≤ n ^ 8 := pow_le_pow_left₀ (by positivity) hxn 8
  have hn : 0 ≤ n := le_trans (by positivity) hxn
  exact (pow_le_pow_iff_left₀ (by positivity) hn (by norm_num : (8 : ℕ) ≠ 0)).mp (by rw [a]; linarith)

theorem real_final_v7k2 (cc S T x y w Hh E lN L m Ce CT_t13709 : ℝ) (hcc : cc ≤ S) (hS : S ≤ 2 * T)
    (hT : T ≤ 3 * (162 * Ce * x ^ 2 / Hh ^ 4 * (CT_t13709 * (1 + lN))) + 3 * (x * E * y * (1 + lN)))
    (hL1 : 1 ≤ L) (hlN : lN ≤ L) (hlN0 : 0 ≤ lN) (hH : L / 128 ≤ Hh) (hx2 : x ^ 2 ≤ m) (hy0 : 0 ≤ y)
    (hy2 : y ^ 2 ≤ x) (hw0 : 0 ≤ w) (hw64 : w ^ 64 ≤ x) (hE : E ≤ 13 * w ^ 24) (hL32 : L ^ 32 ≤ x)
    (hx1 : 1 ≤ x) (hCe : 0 < Ce) (hCT : 0 ≤ CT_t13709) :
    cc ≤ (6 * 162 * Ce * CT_t13709 * 2 * 128 ^ 4 + 156) * m / L ^ 3 := by
  have hL0 : 0 < L := by linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hx2
  have hHpos : 0 < Hh := lt_of_lt_of_le (by positivity) hH
  have hP : x * y * w ^ 24 * L ^ 4 ≤ m :=
    power_bound_v7k2 x y w L m (by linarith) hy0 hw0 hL0.le hy2 hw64 hL32 hx2
  have term1 : 162 * Ce * x ^ 2 / Hh ^ 4 * (CT_t13709 * (1 + lN)) ≤ 162 * Ce * CT_t13709 * 2 * 128 ^ 4 * m / L ^ 3 := by
    have num : x ^ 2 * (1 + lN) ≤ m * (2 * L) :=
      mul_le_mul hx2 (by linarith) (by positivity) hm0
    have den : (L / 128) ^ 4 ≤ Hh ^ 4 := pow_le_pow_left₀ (by positivity) hH 4
    have q := div_le_div₀ (by positivity) num (by positivity) den
    have e1 : 162 * Ce * x ^ 2 / Hh ^ 4 * (CT_t13709 * (1 + lN)) = 162 * Ce * CT_t13709 * (x ^ 2 * (1 + lN) / Hh ^ 4) := by
      ring
    have e2 : 162 * Ce * CT_t13709 * 2 * 128 ^ 4 * m / L ^ 3 = 162 * Ce * CT_t13709 * (m * (2 * L) / (L / 128) ^ 4) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have term2 : x * E * y * (1 + lN) ≤ 26 * m / L ^ 3 := by
    have a1 : x * E * y ≤ x * (13 * w ^ 24) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by linarith)) hy0
    have a2 : x * E * y * (1 + lN) ≤ x * (13 * w ^ 24) * y * (2 * L) :=
      mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hy0)
    have e3 : x * (13 * w ^ 24) * y * (2 * L) = 26 * (x * y * w ^ 24 * L ^ 4) / L ^ 3 := by
      field_simp
      ring
    rw [e3] at a2
    refine a2.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e4 : (6 * 162 * Ce * CT_t13709 * 2 * 128 ^ 4 + 156) * m / L ^ 3 =
      6 * (162 * Ce * CT_t13709 * 2 * 128 ^ 4 * m / L ^ 3) + 6 * (26 * m / L ^ 3) := by
    ring
  rw [e4]
  linarith

-- Main estimate, for a fixed `n`.
theorem bound_at_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) (n₁ n : ℕ) (hn16 : 16 ≤ n)
    (hL64 : Real.log n ^ 64 ≤ n / 4) :
    (let Q := ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)).product ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)); ∑ i ∈ Q, ∑ j ∈ Q, if ((i.1 : ℤ) ^ 2 + (i.2 : ℤ) ^ 2) = ((j.1 : ℤ) ^ 2 + (j.2 : ℤ) ^ 2) ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤
      (6 * 162 * Real.exp (cK_t13709 4) * CT_t13709 * 2 * 128 ^ 4 + 156) * (n : ℝ) / Real.log n ^ 3 := by
  have hX4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hW1 : 1 ≤ Nat.sqrt^[6] (Nat.sqrt n) := iter_pos_v7k2 6 _ (by omega)
  obtain ⟨hW64, hXW⟩ := iter_sqrt_v7k2 6 (Nat.sqrt n)
  have e64 : (2 : ℕ) ^ 6 = 64 := by norm_num
  rw [e64] at hW64 hXW
  have hcoll : (let Q := ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)).product ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)); ∑ i ∈ Q, ∑ j ∈ Q, if ((i.1 : ℤ) ^ 2 + (i.2 : ℤ) ^ 2) = ((j.1 : ℤ) ^ 2 + (j.2 : ℤ) ^ 2) ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ ((((((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))).card : ℝ) := collision_le_v7k2 n₁ n
  have hsol : ((((((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime) ×ˢ ((range ((Nat.sqrt n) + 1)).filter Nat.Prime)).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2 ∧ (t.2.2.1, t.2.2.2) ≠ (t.1, t.2.1) ∧ (t.2.2.1, t.2.2.2) ≠ (t.2.1, t.1)))).card : ℝ) ≤ 2 * ((((range ((Nat.sqrt n) + 1) ×ˢ range ((Nat.sqrt n) + 1) ×ˢ range ((Nat.sqrt n) + 1) ×ˢ range ((Nat.sqrt n) + 1))).filter (fun t => 1 ≤ t.1 ∧ t.1 < t.2.2.2 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 * t.2.2.2 + t.1 * t.2.1 ≤ (Nat.sqrt n) ∧ t.2.1 * t.2.2.2 + t.1 * t.2.2.1 ≤ (Nat.sqrt n) ∧ (t.2.2.1 * t.2.2.2 + t.1 * t.2.1).Prime ∧ (t.2.2.1 * t.2.2.2 - t.1 * t.2.1).Prime ∧ (t.2.1 * t.2.2.2 + t.1 * t.2.2.1).Prime ∧ (t.2.1 * t.2.2.2 - t.1 * t.2.2.1).Prime))).card := by
    exact_mod_cast card_Sol_le_v7k2 (Nat.sqrt n)
  have hT := T4_card_le_v7k2 hsel (Nat.sqrt n) (Nat.sqrt^[6] (Nat.sqrt n)) hW1
  generalize Nat.sqrt^[6] (Nat.sqrt n) = W at hW1 hW64 hXW hT
  have hXn : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hnX : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hNX : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le _
  have hNn : Nat.sqrt (Nat.sqrt n) ≤ n := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self n)
  generalize Nat.sqrt (Nat.sqrt n) = N at hT hNX hNn
  generalize Nat.sqrt n = X at hX4 hW64 hXW hsol hT hXn hnX hNX hcoll
  have hnW : n < (W + 1) ^ 128 := by
    calc n < (X + 1) * (X + 1) := hnX
      _ ≤ (W + 1) ^ 64 * (W + 1) ^ 64 := Nat.mul_le_mul hXW hXW
      _ = (W + 1) ^ 128 := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    linarith
  have hL0 : 0 < Real.log n := by linarith
  have hlogN : Real.log N ≤ Real.log n := log_nat_mono_v7k2 N n hNn
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hH : Real.log n / 128 ≤ Hs_t13709 W := by
    have h2 : Real.log n < 128 * Real.log ((W : ℝ) + 1) := by
      have hc : (n : ℝ) < ((W : ℝ) + 1) ^ 128 := by exact_mod_cast hnW
      have := Real.log_lt_log hn0 hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    linarith [Hs_ge_log_v7k2 W]
  have hX2 : (X : ℝ) ^ 2 ≤ n := by
    have : X ^ 2 ≤ n := by rw [pow_two]; exact hXn
    exact_mod_cast this
  have hn4 : (n : ℝ) ≤ 4 * (X : ℝ) ^ 2 := by
    have : n ≤ 4 * X ^ 2 := by
      have h1 : (X + 1) * (X + 1) = X * X + 2 * X + 1 := by ring
      have h2 := Nat.le_mul_self X
      rw [pow_two]
      omega
    exact_mod_cast this
  have hN2 : (N : ℝ) ^ 2 ≤ X := by
    have : N ^ 2 ≤ X := by rw [pow_two]; exact hNX
    exact_mod_cast this
  have hW64r : (W : ℝ) ^ 64 ≤ X := by exact_mod_cast hW64
  have hw1 : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hE : Es_t13709 W ≤ 13 * (W : ℝ) ^ 24 := by
    unfold Es_t13709
    have h1 : (W : ℝ) ≤ (W : ℝ) ^ 24 := le_self_pow₀ hw1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (W : ℝ) ^ 24 := one_le_pow₀ hw1
    have h3 : ((W : ℝ) ^ 8) ^ 3 = (W : ℝ) ^ 24 := by ring
    rw [h3]; linarith
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hL32 : Real.log n ^ 32 ≤ X := by
    have : (Real.log n ^ 32) ^ 2 ≤ (X : ℝ) ^ 2 := by
      have e : (Real.log n ^ 32) ^ 2 = Real.log n ^ 64 := by ring
      rw [e]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  have hCT : 0 ≤ CT_t13709 := by unfold CT_t13709 CQ_t13709; positivity
  exact real_final_v7k2 _ _ _ X N W (Hs_t13709 W) (Es_t13709 W) (Real.log N) (Real.log n) n (Real.exp (cK_t13709 4)) CT_t13709 hcoll hsol hT
    hL1 hlogN hlogN0 hH hX2 (Nat.cast_nonneg N) hN2 (Nat.cast_nonneg W) hW64r hE hL32 hx1 (Real.exp_pos _) hCT

/-- **The goal, with the child as a hypothesis.** -/
theorem final_bound_v7k2 (hsel : (∀ s : SelbergSieve, BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤ s.totalMass / selbergBoundingSum s + ∑ d ∈ Nat.divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d * |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ → (let Q := ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)).product ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)); ∑ i ∈ Q, ∑ j ∈ Q, if ((i.1 : ℤ) ^ 2 + (i.2 : ℤ) ^ 2) = ((j.1 : ℤ) ^ 2 + (j.2 : ℤ) ^ 2) ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ K * (n : ℝ) / Real.log n ^ 3 := by
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 64)).bound (by norm_num : (0 : ℝ) < 1 / 4))
  have hCT : 0 ≤ CT_t13709 := by unfold CT_t13709 CQ_t13709; positivity
  refine ⟨6 * 162 * Real.exp (cK_t13709 4) * CT_t13709 * 2 * 128 ^ 4 + 156, by positivity, max 16 ⌈x0⌉₊, ?_⟩
  intro n₁ n hn _
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnx : x0 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil x0) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have h := hx0 n hnx
  simp only [Real.norm_eq_abs, id] at h
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log n ^ 64)] at h
  have hL64 : Real.log n ^ 64 ≤ n / 4 := by linarith
  exact bound_at_v7k2 hsel n₁ n hn16 hL64

/-- The collision-bound goal of `LeanLab.Hathi2021.Decomp577d.rieger_nontrivial_collision_bound`,
proved about the inline copy of `collisionCount`; the target converts by `rfl`. -/
theorem solution_v7k2 :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ n₁ n : ℕ,
      N₀ ≤ n → n ≤ n₁ →
        (let Q := ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)).product ((range (n + 1)).filter (fun p : ℕ => p.Prime ∧ cutoff n₁ n < (p : ℝ) ^ 2 ∧ p ^ 2 ≤ n)); ∑ i ∈ Q, ∑ j ∈ Q, if ((i.1 : ℤ) ^ 2 + (i.2 : ℤ) ^ 2) = ((j.1 : ℤ) ^ 2 + (j.2 : ℤ) ^ 2) ∧ j ≠ i ∧ j ≠ i.swap then (1 : ℝ) else 0) ≤ K * (n : ℝ) / Real.log n ^ 3 := by
  exact final_bound_v7k2 (fun s => selberg_bound_simple s)

end PSQ_t13709

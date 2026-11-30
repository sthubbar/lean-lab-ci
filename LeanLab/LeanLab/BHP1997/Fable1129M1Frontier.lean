/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2 for b0: the frontier of the M1 route.
WIRING only. One theorem with eleven named hypotheses; nothing open, no definition, no LEAF.
The eleven hypotheses are the statements of the open LEAFs
`Fable1129M1Cut.leaf_cut_inequality` and the ten `Fable1129M1KeptFull.leaf_full_*`.
The bodies of `Fable1129M1Cut.prefix52_of_full52`,
`Fable1129M1KeptFull.leaf_518_M1_prefix_of_full` and
`Fable1129M1Split.leaf_518_M1_of_prefix` are re-run with the hypotheses in place of the
open constants. WARNING: hypothesis `hF6`, the balanced two prime family, is covered by
no lemma of the paper. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1KeptFull

namespace LeanLab.BHP1997.Fable1129M1Frontier
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut Fable1129M1KeptFull
open scoped BigOperators
open MeasureTheory

/-- P0069 page 43 display 5.2 for the normalized b0, the exact conclusion of the open
`DQLeaf518Split.leaf_518_M1`, from eleven named hypotheses: `hcut` the truncation inequality
under display 5.2, and `hF1` to `hF10` display 5.2 for the full sums of the ten kept families
of display 5.15 on page 50, Lemmas 33, 34, 35 and display 5.16. No open constant on the route.
WARNING: `hF6`, the balanced products of two primes, is covered by no lemma of the paper. -/
theorem leaf_518_M1_of_full_families
    (hcut : type_of% @Fable1129M1Cut.leaf_cut_inequality)
    (hF1 : type_of% @Fable1129M1KeptFull.leaf_full_sieve)
    (hF2 : type_of% @Fable1129M1KeptFull.leaf_full_prime_sieve)
    (hF3 : type_of% @Fable1129M1KeptFull.leaf_full_two_lemma33)
    (hF4 : type_of% @Fable1129M1KeptFull.leaf_full_two_lemma35_Q1)
    (hF5 : type_of% @Fable1129M1KeptFull.leaf_full_two_lemma35_Q2)
    (hF6 : type_of% @Fable1129M1KeptFull.leaf_full_two_prime_product)
    (hF7 : type_of% @Fable1129M1KeptFull.leaf_full_D_sieve)
    (hF8 : type_of% @Fable1129M1KeptFull.leaf_full_D_three_sieve)
    (hF9 : type_of% @Fable1129M1KeptFull.leaf_full_D_three_516)
    (hF10 : type_of% @Fable1129M1KeptFull.leaf_full_D_four_lemma33) :
    type_of% @DQLeaf518Split.leaf_518_M1 := by
  intro h4 h9 ω hω hz ε hε hε8
  -- body of `Fable1129M1Cut.prefix52_of_full52` with `hcut`
  have hP : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 10 ^ 8 → ∀ (b : ℝ → ℕ → ℝ) (B : ℝ),
      0 ≤ B → Full52 ε (1 / 2) b → LogBounded52 ε B b → Prefix52 ε b := by
    intro ε hε hε8 b B hB hfull hb
    intro A hA
    obtain ⟨K, k, hK, hk, hleaf⟩ := hcut hε hε8
    obtain ⟨Cb, hCb⟩ := hb
    obtain ⟨C1, hC1⟩ := hfull (2 * A + 2 * B + 2 * k) (by linarith)
    obtain ⟨X3, hX3⟩ := log_rpow_exp_absorb (2 * B + A)
    refine ⟨max (max (max K Cb) (max C1 X3))
      (max (Real.exp 1) (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2)),
      fun x hx q hq hqs i hi => ?_⟩
    have hxK : K ≤ x :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
    have hxb : Cb ≤ x :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
    have hx1 : C1 ≤ x :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
    have hx3 : X3 ≤ x :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
    have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    have hCc : K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2 ≤
        max (max (max K Cb) (max C1 X3))
          (max (Real.exp 1) (K * |C1| + K * Real.sqrt |C1| * |Cb| + K * Cb ^ 2)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hl1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hD : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 := by positivity
    have hl := hleaf x hxK q hq hqs (b x) (Cb * Real.log x ^ B) (hCb x hxb) i hi
    have hf := hC1 x hx1 q hq hqs
    have h3 := hX3 x hx3
    have hfin := cut_arith hK hk hA hB hD hl1 rfl hl hf h3
    refine hfin.trans ?_
    have hw : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hD) hw
  -- body of `Fable1129M1KeptFull.leaf_518_M1_prefix_of_full` with `hF1` to `hF10`
  have hprefix : type_of% @Fable1129M1Split.leaf_518_M1_prefix := by
    intro h4 h9 ε hε hε8
    show Prefix52 ε (rawLower ε)
    have h0 := hP ε hε hε8 _ _ le_rfl (hF1 h4 h9 hε hε8) (logBounded_sieve ε)
    have h1 := prefix52_neg (hP ε hε hε8 _ _ le_rfl (hF2 h4 h9 hε hε8)
      (logBounded_prime_sieve hε hε8))
    have h2 := hP ε hε hε8 _ _ le_rfl (hF3 h4 h9 hε hε8)
      (logBounded_two_lemma33 hε hε8)
    have h3 := hP ε hε hε8 _ _ le_rfl (hF4 h4 h9 hε hε8)
      (logBounded_two_lemma35_Q1 hε hε8)
    have h4' := hP ε hε hε8 _ _ le_rfl (hF5 h4 h9 hε hε8)
      (logBounded_two_lemma35_Q2 hε hε8)
    have h5 := hP ε hε hε8 _ _ le_rfl (hF6 h4 h9 hε hε8)
      (logBounded_two_prime_product hε hε8)
    have h6 := hP ε hε hε8 _ _ le_rfl (hF7 h4 h9 hε hε8)
      (logBounded_D_sieve hε hε8)
    have h7 := prefix52_neg (hP ε hε hε8 _ _ le_rfl
      (hF8 h4 h9 hε hε8) (logBounded_D_three_sieve hε hε8))
    have h8 := prefix52_neg (hP ε hε hε8 _ _ le_rfl
      (hF9 h4 h9 hε hε8) (logBounded_D_three_516 hε hε8))
    have h9' := hP ε hε hε8 _ _ le_rfl (hF10 h4 h9 hε hε8)
      (logBounded_D_four_lemma33 hε hε8)
    have hsum := prefix52_add (prefix52_add (prefix52_add (prefix52_add (prefix52_add
      (prefix52_add (prefix52_add (prefix52_add (prefix52_add h0 h1) h2) h3) h4') h5) h6) h7) h8) h9'
    obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
    refine prefix52_congr hsum ⟨X, fun x hx m hm => ?_⟩
    have := hX x hx m hm
    linarith
  -- body of `Fable1129M1Split.leaf_518_M1_of_prefix` with `hprefix`
  intro A hA
  obtain ⟨C1, hC1⟩ := hprefix h4 h9 hε hε8 A hA
  obtain ⟨X, hX⟩ := range52_transfer ω hω hz hε hε8
  refine ⟨max (max C1 X) (max 1 (8 * |C1|)), fun x hx q hq hqs => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : 8 * |C1| ≤ max (max C1 X) (max 1 (8 * |C1|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < sieveQ ε x := by exact_mod_cast lt_of_lt_of_le hq hqs
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) := div_pos hY (by positivity)
  have hpre := hC1 x hx1 q hq hqs
  set T := x ^ (11 / 20 + ε) / (q * sieveQ ε x) with hTdef
  set K := x ^ (11 / 20 + ε) / T ^ 2 * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    positivity
  have hmulK : ∀ C : ℝ, C * (x ^ (11 / 20 + ε) / T ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C; rw [hK]; ring
  simp only [hmulK] at hpre
  rw [hmulK]
  set χ := (1 : DirichletCharacter ℂ q)
  have hR : 0 ≤ |C1| * K := mul_nonneg (abs_nonneg _) hK0
  have hCK : C1 * K ≤ |C1| * K := mul_le_mul_of_nonneg_right (le_abs_self _) hK0
  have hfin : 8 * (|C1| * K) ≤ max (max C1 X) (max 1 (8 * |C1|)) * K := by
    nlinarith [mul_le_mul_of_nonneg_right hCc hK0]
  by_cases hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε)
  · have hu1 : -x ^ (11 / 20 + ε) ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by linarith
    have ia := hX x hxX (fun m => χ (m : ZMod q)) T (-x ^ (11 / 20 + ε))
      (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) (|C1| * K) hT hu1 hR (fun i hi => by
        have h1 := hpre i hi
        have h2 := integral52_nonneg ((rightInterval ε x).filter (fun m => m ≤ i))
          (fun m => (rawLower ε x m : ℂ) * χ (m : ZMod q)) T hTY
        linarith)
    have ib := hX x hxX (fun m => χ (m : ZMod q)) T (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (x ^ (11 / 20 + ε)) (|C1| * K) hT hTY hR (fun i hi => by
        have h1 := hpre i hi
        have h2 := integral52_nonneg ((rightInterval ε x).filter (fun m => m ≤ i))
          (fun m => (rawLower ε x m : ℂ) * χ (m : ZMod q)) T hu1
        linarith)
    linarith
  · rw [not_le] at hTY
    have hneg : ∀ (c : ℕ → ℂ) (a d : ℝ), d ≤ a →
        (∫ t in a..d, ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          (T ^ 2 + t ^ 2)) ≤ 0 := by
      intro c a d hda
      rw [intervalIntegral.integral_symm]
      have := integral52_nonneg (rightInterval ε x) c T hda
      linarith
    have ha := hneg (fun m => (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))
      (-x ^ (11 / 20 + ε)) (-Real.exp (Real.log x ^ (1 / 3 : ℝ))) (by linarith)
    have hb := hneg (fun m => (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q))
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (11 / 20 + ε)) hTY.le
    linarith

/-- The frontier theorem fed with the current open LEAFs: CONDITIONAL ON those eleven. -/
theorem leaf_518_M1_wired : type_of% @DQLeaf518Split.leaf_518_M1 :=
  leaf_518_M1_of_full_families @Fable1129M1Cut.leaf_cut_inequality @Fable1129M1KeptFull.leaf_full_sieve @Fable1129M1KeptFull.leaf_full_prime_sieve @Fable1129M1KeptFull.leaf_full_two_lemma33 @Fable1129M1KeptFull.leaf_full_two_lemma35_Q1 @Fable1129M1KeptFull.leaf_full_two_lemma35_Q2 @Fable1129M1KeptFull.leaf_full_two_prime_product @Fable1129M1KeptFull.leaf_full_D_sieve @Fable1129M1KeptFull.leaf_full_D_three_sieve @Fable1129M1KeptFull.leaf_full_D_three_516 @Fable1129M1KeptFull.leaf_full_D_four_lemma33

example : type_of% @leaf_518_M1_wired = type_of% @DQLeaf518Split.leaf_518_M1 := rfl

end LeanLab.BHP1997.Fable1129M1Frontier

/-
Split of `leaf_section4Block_lower_block_mean_value_well_spaced_shell` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_lower_block_mean_value. CLOUD S5 burst-20261124.

The parent is the bound 3.9 of P0069 page 12 for the tapered block of pages 26 and 27 over
one dyadic shell of one separated heights, in the region max m n at most 0.46. Page 27 proves
it by writing the truncated Mobius coefficient of page 26 as a sum over `d ~ D`, applying
Lemma 10 to each product `M1(s) N(s) L(s)` and then summing "over D = γ 2^(-j) for
j = 0, 1, ...". This file proves the sum over D and leaves one leaf, Lemma 10 for one piece:

* Definition `lowerBlockDyadicPiece`, for a reviewer: the block with `d` restricted to the
  range `γ 2^(-j-1) < d ≤ γ 2^(-j)`, written as `⌊logb 2 (γ / d)⌋₊ = j`.
* Glue, PROVED: the dyadic decomposition of the truncated coefficient, linearity of the
  convolution 4.7, the block as the sum of its pieces, the triangle inequality over pieces,
  and the count of at most `2 log x` pieces.
* LEAF `leaf_section4Block_lower_block_mean_value_well_spaced_shell_dyadic_piece`, HARD:
  the shell bound for one piece, uniformly in `j`.
* Assembly `leaf_section4Block_lower_block_mean_value_well_spaced_shell_split`: the parent
  statement verbatim, from the leaf at `A + 1`, with no sorry.

The parent keeps its sorry, as this file imports it. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_lower_block_mean_value

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- Page 27 of P0069, the piece of the block of display 4.7 whose Mobius variable `d`
lies in one dyadic range `d ~ D`, `D = γ 2^(-j)`, `γ = x^(ε/12)`, the `w` of the paper being
`exp ((log x)^(9/10))` as in `section4Block`. For `1 ≤ d ≤ γ` the condition
`⌊logb 2 (γ / d)⌋₊ = j` says exactly `γ 2^(-j-1) < d ≤ γ 2^(-j)`. Its Dirichlet polynomial is
the product `M1(s) N(s) L(s)` displayed on page 27, with the taper of `section4Block`. -/
noncomputable def lowerBlockDyadicPiece (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (j : ℕ) :
    ℝ → ℕ → ℝ :=
  tapered (fun x k => finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
    (fun l => ∑ d ∈ (l.divisors.filter (fun d : ℕ =>
        d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
          (d : ℝ) ≤ x ^ (ε / 12))).filter
        (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j),
      (ArithmeticFunction.moebius d : ℝ)) k)

/-- Glue, PROVED. Page 27, "sum over `D = γ 2^(-j)` for `j = 0, 1, ...`": the truncated
Mobius coefficient of page 26 splits over the dyadic ranges of `d`, finitely many since
`d ≥ 1`. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_rough_dyadic
    (l : ℕ) (z γ : ℝ) (J : ℕ) (hJ : Real.logb 2 γ < J) :
    truncatedRough l z γ = ∑ j ∈ Finset.range J,
      ∑ d ∈ (l.divisors.filter (fun d : ℕ => d ∣ Thm2.primorialBelow z ∧ (d : ℝ) ≤ γ)).filter
        (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j), (ArithmeticFunction.moebius d : ℝ) := by
  unfold truncatedRough
  rw [Finset.sum_fiberwise_of_maps_to]
  intro d hd
  obtain ⟨hdl, _, hdγ⟩ := Finset.mem_filter.mp hd
  have hd1 : (1 : ℝ) ≤ d := by
    have := Nat.pos_of_mem_divisors hdl
    exact_mod_cast this
  apply Finset.mem_range.mpr
  have hγ : 0 < γ := by linarith
  have h1 : Real.logb 2 (γ / d) ≤ Real.logb 2 γ :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hγ (by linarith))
      (div_le_self hγ.le hd1)
  have h0 : 0 ≤ Real.logb 2 (γ / d) :=
    Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr hdγ)
  have := Nat.floor_le h0
  have h2 : (⌊Real.logb 2 (γ / d)⌋₊ : ℝ) < J := by linarith
  exact_mod_cast h2

/-- Glue, PROVED. The convolution of display 4.7 is linear in its last factor. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_conv_sum
    (M N : ℝ) (a b : ℕ → ℝ) (ι : Finset ℕ) (r : ℕ → ℕ → ℝ) (k : ℕ) :
    finiteConvolution M N a b (fun l => ∑ j ∈ ι, r j l) k =
      ∑ j ∈ ι, finiteConvolution M N a b (r j) k := by
  unfold finiteConvolution
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs <;> simp [Finset.mul_sum]

/-- Glue, PROVED. Page 27: the block is the sum of its dyadic pieces in `d`. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_block_eq
    (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (x : ℝ) (J : ℕ)
    (hJ : Real.logb 2 (x ^ (ε / 12)) < J) (k : ℕ) :
    section4Block ε m n a b x k =
      ∑ j ∈ Finset.range J, lowerBlockDyadicPiece ε m n a b j x k := by
  simp only [section4Block, auxiliaryConvolution, lowerBlockDyadicPiece, tapered]
  rw [← Finset.mul_sum]
  congr 1
  rw [show (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) =
      fun l => ∑ j ∈ Finset.range J,
        ∑ d ∈ (l.divisors.filter (fun d : ℕ =>
          d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
            (d : ℝ) ≤ x ^ (ε / 12))).filter
          (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j),
        (ArithmeticFunction.moebius d : ℝ) from
      funext fun l => leaf_section4Block_lower_block_mean_value_well_spaced_shell_rough_dyadic
        l _ _ J hJ]
  exact leaf_section4Block_lower_block_mean_value_well_spaced_shell_conv_sum _ _ _ _ _ _ _

/-- Glue, PROVED. The shell sum of a polynomial whose coefficients are a sum of `J` pieces
is at most `J` times a uniform bound for the shell sums of the pieces. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_pieces_sum
    (S : Finset ℝ) (I : Finset ℕ) (J : ℕ) (c : ℕ → ℕ → ℝ) (w : ℝ → ℕ → ℂ) (K : ℝ)
    (hK : ∀ j, ∑ t ∈ S, ‖∑ k ∈ I, (c j k : ℂ) * w t k‖ ≤ K) :
    ∑ t ∈ S, ‖∑ k ∈ I, ((∑ j ∈ Finset.range J, c j k : ℝ) : ℂ) * w t k‖ ≤ J * K := by
  calc ∑ t ∈ S, ‖∑ k ∈ I, ((∑ j ∈ Finset.range J, c j k : ℝ) : ℂ) * w t k‖
      = ∑ t ∈ S, ‖∑ j ∈ Finset.range J, ∑ k ∈ I, (c j k : ℂ) * w t k‖ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        push_cast
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
    _ ≤ ∑ t ∈ S, ∑ j ∈ Finset.range J, ‖∑ k ∈ I, (c j k : ℂ) * w t k‖ :=
        Finset.sum_le_sum (fun t _ => norm_sum_le _ _)
    _ = ∑ j ∈ Finset.range J, ∑ t ∈ S, ‖∑ k ∈ I, (c j k : ℂ) * w t k‖ := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range J, K := Finset.sum_le_sum (fun j _ => hK j)
    _ = J * K := by simp

/-- LEAF: Lemma 10 for one dyadic piece `M1(s) N(s) L(s)`, P0069 page 27, `d ~ D`,
`D = γ 2^(-j)`; "M1 has length MD ≤ M x^(ε/12) so (3.38) or (3.39) holds", here the repaired
max m n at most 0.46, see `Lemma11_12.lemma12_339_ok`; Lemma 10 page 23 with 3.37 gives
3.9 of page 12. For every `j`, `T` and one separated `S` in the range and in `[T/2, T]`, the
shell sum of the piece over the lower half block is `O (x^(1/2) (log x)^(-A))`, uniformly
in `j`. Smaller than the parent: one range of `d`. Not vacuous: the zero family.
Class: HARD -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_dyadic_piece
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max m n ≤ 0.46 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ j : ℕ, ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
                (lowerBlockDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- Glue, PROVED. The number of dyadic ranges: with `γ = x^(ε/12)`, `0 < ε < 1` and
`log x ≥ 1`, `⌊logb 2 γ⌋₊ + 1 ≤ 2 log x`. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_count
    (ε x : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x) :
    ((⌊Real.logb 2 (x ^ (ε / 12))⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlb : Real.logb 2 (x ^ (ε / 12)) = ε / 12 * Real.log x / Real.log 2 := by
    rw [Real.logb, Real.log_rpow hx0]
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h0 : 0 ≤ Real.logb 2 (x ^ (ε / 12)) := by
    rw [hlb]; positivity
  have h1 : Real.logb 2 (x ^ (ε / 12)) ≤ Real.log x := by
    rw [hlb, div_le_iff₀ (by linarith)]
    nlinarith
  have := Nat.floor_le h0
  push_cast
  linarith

/-- The assembly, with no sorry. The shell leaf statement of the parent file, binder for
binder, from the dyadic piece leaf at `A + 1` and the glue above: the block is the sum of
at most `2 log x` pieces, page 27 "then sum over D". The threshold is capped at one and the
constant becomes `2 |C|`. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max m n ≤ 0.46 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_lower_block_mean_value_well_spaced_shell_dyadic_piece h4 B hB
  refine ⟨min η 1, lt_min hη one_pos, ?_⟩
  intro ε hε hεη m n hm0 hn0 hreg a b ha hb A hA
  have hεη' : ε < η := hεη.trans_le (min_le_left _ _)
  have hε1 : ε < 1 := hεη.trans_le (min_le_right _ _)
  obtain ⟨C, X, hC⟩ := H ε hε hεη' m n hm0 hn0 hreg a b ha hb (A + 1) (by linarith)
  refine ⟨2 * |C|, max X (Real.exp 1), ?_⟩
  intro x hx q hq hlog χ T S hS hsep
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hlogpos : 0 < Real.log x := by linarith
  have hq' : (q : ℝ) ≤ Real.log x ^ (A + 1) :=
    hlog.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
  set J := ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ + 1 with hJdef
  have hJ : Real.logb 2 (x ^ (ε / 12)) < J := by
    rw [hJdef]; push_cast; exact Nat.lt_floor_add_one _
  have hP : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hlogpos.le _)
  have hsum := leaf_section4Block_lower_block_mean_value_well_spaced_shell_pieces_sum S
    (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) J (fun j k => lowerBlockDyadicPiece ε m n a b j x k)
    (fun t k => χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t))
    (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) (fun j => by
      refine le_trans ?_ ((hC x hxX q hq hq' χ j T S hS hsep).trans ?_)
      · apply le_of_eq
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hP)
  have hcount := leaf_section4Block_lower_block_mean_value_well_spaced_shell_count ε x hε hε1 hx1 hlog1
  have hrp : Real.log x * Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) := by
    rw [show -A = 1 + (-(A + 1)) by ring, Real.rpow_add hlogpos, Real.rpow_one]
  calc (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖)
      = ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ((∑ j ∈ Finset.range J, lowerBlockDyadicPiece ε m n a b j x k : ℝ) : ℂ) *
            (χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t))‖ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← leaf_section4Block_lower_block_mean_value_well_spaced_shell_block_eq ε m n a b x J hJ k]
        ring
    _ ≤ J * (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) := hsum
    _ ≤ (2 * Real.log x) * (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (abs_nonneg _) hP)
    _ = 2 * |C| * x ^ (1 / 2 : ℝ) * (Real.log x * Real.log x ^ (-(A + 1))) := by ring
    _ = 2 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by rw [hrp]

private theorem dyadic_piece_eval_t304 {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    lowerBlockDyadicPiece ε 0 0
      (fun _ n => if n = 2 then 1 else 0)
      (fun _ n => if n = 2 then 1 else 0)
      ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ x k =
    if 4 ∣ k then taper x k else 0 := by
  unfold lowerBlockDyadicPiece tapered finiteConvolution
  rw [Real.rpow_zero]
  set γ := x ^ (ε / 12) with hγdef
  have hγ1 : 1 ≤ γ := Real.one_le_rpow hx (by positivity)
  have hγpos : 0 < γ := by linarith
  have hrough : ∀ l : ℕ, 1 ≤ l →
      (∑ d ∈ (l.divisors.filter (fun d : ℕ =>
          d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
            (d : ℝ) ≤ γ)).filter
          (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = ⌊Real.logb 2 γ⌋₊),
        (ArithmeticFunction.moebius d : ℝ)) = 1 := by
    intro l hl
    have hfilt :
        ((l.divisors.filter (fun d : ℕ =>
          d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
            (d : ℝ) ≤ γ)).filter
          (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = ⌊Real.logb 2 γ⌋₊)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hd, _⟩, _, hdγ⟩, hfl⟩
        by_contra hd1
        have hd0 : d ≠ 0 := by
          intro h0; subst h0; simp at hd; omega
        have hd2 : 2 ≤ d := by omega
        have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        have hlogd : 1 ≤ Real.logb 2 (d : ℝ) := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2r
        have hlogdiv : Real.logb 2 (γ / (d : ℝ)) ≤ Real.logb 2 γ - 1 := by
          rw [Real.logb_div hγpos.ne' (by positivity)]
          linarith
        have hlogγ1 : 1 ≤ Real.logb 2 γ := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (hd2r.trans hdγ)
        have hfl_lt : ⌊Real.logb 2 (γ / (d : ℝ))⌋₊ < ⌊Real.logb 2 γ⌋₊ := by
          by_cases hnonneg : 0 ≤ Real.logb 2 (γ / (d : ℝ))
          · have hle : (⌊Real.logb 2 (γ / (d : ℝ))⌋₊ : ℝ) + 1 ≤ Real.logb 2 γ := by
              have := Nat.floor_le hnonneg
              linarith
            have hle' : ⌊Real.logb 2 (γ / (d : ℝ))⌋₊ + 1 ≤ ⌊Real.logb 2 γ⌋₊ := by
              exact Nat.le_floor (by exact_mod_cast hle)
            omega
          · push Not at hnonneg
            rw [Nat.floor_eq_zero.mpr hnonneg.le]
            have : 1 ≤ ⌊Real.logb 2 γ⌋₊ := Nat.le_floor (by exact_mod_cast hlogγ1)
            omega
        omega
      · rintro rfl
        refine ⟨⟨⟨one_dvd l, by omega⟩, one_dvd _, by simpa using hγ1⟩, by simp⟩
    rw [hfilt, Finset.sum_singleton]
    simp
  have hconv :
      (∑ m ∈ k.divisors, ∑ n ∈ k.divisors,
        if (1 : ℝ) < m ∧ (m : ℝ) ≤ 2 * 1 ∧ (1 : ℝ) < n ∧ (n : ℝ) ≤ 2 * 1 ∧ m * n ∣ k
        then (if m = 2 then (1 : ℝ) else 0) * (if n = 2 then (1 : ℝ) else 0) *
          (∑ d ∈ ((k / (m * n)).divisors.filter (fun d : ℕ =>
              d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
                (d : ℝ) ≤ γ)).filter
              (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = ⌊Real.logb 2 γ⌋₊),
            (ArithmeticFunction.moebius d : ℝ))
        else 0) = if 4 ∣ k then 1 else 0 := by
    by_cases h4 : 4 ∣ k
    · rw [if_pos h4]
      have h2mem : 2 ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_trans (by norm_num) h4, by omega⟩
      rw [Finset.sum_eq_single 2]
      · rw [Finset.sum_eq_single 2]
        · have hcond : (1 : ℝ) < (2 : ℕ) ∧ ((2 : ℕ) : ℝ) ≤ 2 * 1 ∧
              (1 : ℝ) < (2 : ℕ) ∧ ((2 : ℕ) : ℝ) ≤ 2 * 1 ∧ 2 * 2 ∣ k := by
            refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
            simpa using h4
          rw [if_pos hcond]
          simp only [↓reduceIte, one_mul]
          have hdiv1 : 1 ≤ k / (2 * 2) := by
            obtain ⟨r, rfl⟩ := h4
            have hr : 1 ≤ r := by omega
            simpa using hr
          exact hrough (k / (2 * 2)) hdiv1
        · intro n _ hn2
          split_ifs with h
          · simp [hn2]
          · rfl
        · intro h2; exact absurd h2mem h2
      · intro m _ hm2
        apply Finset.sum_eq_zero
        intro n _
        split_ifs with h
        · simp [hm2]
        · rfl
      · intro h2; exact absurd h2mem h2
    · rw [if_neg h4]
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro n _
      split_ifs with h
      · rcases h with ⟨hm1, hm2, hn1, hn2, hdvd⟩
        have hm' : m = 2 := by
          have h1 : 1 < m := by exact_mod_cast hm1
          have h2 : m ≤ 2 := by exact_mod_cast (show (m : ℝ) ≤ 2 by linarith)
          omega
        have hn' : n = 2 := by
          have h1 : 1 < n := by exact_mod_cast hn1
          have h2 : n ≤ 2 := by exact_mod_cast (show (n : ℝ) ≤ 2 by linarith)
          omega
        subst hm'; subst hn'
        exact absurd hdvd h4
      · rfl
  rw [hconv]
  split_ifs <;> ring

private theorem sum_reindex_four_t304 {ε x t : ℝ} (hε : 0 < ε) (hx : 2 ≤ x) :
    (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      (lowerBlockDyadicPiece ε 0 0
        (fun _ n => if n = 2 then 1 else 0)
        (fun _ n => if n = 2 then 1 else 0)
        ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ x k : ℂ) *
      (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (-t)) =
    ∑ r ∈ Finset.Ioc (⌊x / 2⌋₊ / 4) (⌊x⌋₊ / 4),
      (taper x (4 * (r : ℝ)) : ℂ) * ((4 * (r : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
  have hx1 : 1 ≤ x := by linarith
  have h1 : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      (lowerBlockDyadicPiece ε 0 0
        (fun _ n => if n = 2 then 1 else 0)
        (fun _ n => if n = 2 then 1 else 0)
        ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ x k : ℂ) *
      (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (-t)) =
    ∑ k ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊).filter (fun k => 4 ∣ k),
      (taper x (k : ℝ) : ℂ) * ((k : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    rw [dyadic_piece_eval_t304 hε hx1 hk1]
    have hχ : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
      rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
    rw [hχ, mul_one]
    split_ifs with h4
    · rw [div_eq_mul_inv, ← Complex.cpow_neg]
      congr 2
      · simp
      · unfold Thm4.half; push_cast; ring
    · simp
  rw [h1]
  refine Finset.sum_bij (fun k _ => k / 4) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkI, h4⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hkI
    rw [Finset.mem_Ioc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    omega
  · intro r hr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hr
    refine ⟨4 * r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨r, rfl⟩⟩, by omega⟩
  · intro k hk
    have h4 := (Finset.mem_filter.mp hk).2
    have hk4 : (4 : ℝ) * ((k / 4 : ℕ) : ℝ) = (k : ℝ) := by
      have : 4 * (k / 4) = k := Nat.mul_div_cancel' h4
      exact_mod_cast this
    rw [hk4]

private theorem taper_eq_taper_one_t304 (x u : ℝ) : taper x u = taper 1 (u / x) := by
  unfold taper
  simp

private theorem deriv_taper_one_zero_left_t304 {s : ℝ} (hs : s ≤ 1 / 2) :
    deriv (taper 1) s = 0 := by
  have hdiff : DifferentiableAt ℝ (taper 1) s :=
    ((taper_contDiff 1).of_le (by simp : (1 : ℕ∞) ≤ ⊤)).differentiable (by simp) s
  have hdw : HasDerivWithinAt (taper 1) 0 (Set.Iic (1 / 2 : ℝ)) s := by
    have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic (1 / 2 : ℝ)) s :=
      hasDerivWithinAt_const s (Set.Iic (1 / 2 : ℝ)) 0
    refine hconst.congr (fun y hy => ?_) ?_
    · exact taper_zero one_pos (Or.inl (by simpa using hy))
    · exact taper_zero one_pos (Or.inl (by linarith))
  have hud : UniqueDiffWithinAt ℝ (Set.Iic (1 / 2 : ℝ)) s := uniqueDiffOn_Iic (1 / 2 : ℝ) s hs
  rw [← hdiff.hasDerivAt.derivWithin hud, hdw.derivWithin hud]

private theorem deriv_taper_one_zero_mid_t304 {s : ℝ} (hlo : 3 / 4 < s) (hhi : s < 3 / 2) :
    deriv (taper 1) s = 0 := by
  have hev : taper 1 =ᶠ[nhds s] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
    exact taper_one one_pos (by linarith [hy.1]) (by linarith [hy.2])
  rw [hev.deriv_eq, deriv_const]

private theorem exists_deriv_taper_one_bounds_t304 :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv (taper 1) s| ≤ M₁) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (taper 1)) s| ≤ M₂) := by
  have hcd3 : ContDiff ℝ ((2 : ℕ) + 1) (taper 1) :=
    (taper_contDiff 1).of_le (by simp)
  have hcd_d1 : ContDiff ℝ ((1 : ℕ) + 1) (deriv (taper 1)) :=
    (contDiff_succ_iff_deriv.mp hcd3).2
  have hcd_d2 : ContDiff ℝ (1 : ℕ) (deriv (deriv (taper 1))) :=
    (contDiff_succ_iff_deriv.mp hcd_d1).2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd_d1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd_d2.continuous.continuousOn
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro s hs
    exact (by simpa [Real.norm_eq_abs] using hM₁ s hs).trans (le_max_left _ _)
  · intro s hs
    exact (by simpa [Real.norm_eq_abs] using hM₂ s hs).trans (le_max_left _ _)

private theorem hasDerivAt_four_mul_cpow_t304 {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun v : ℝ => ((4 * v : ℝ) : ℂ) ^ z)
      (4 * z * ((4 * u : ℝ) : ℂ) ^ (z - 1)) u := by
  have hlin : HasDerivAt (fun v : ℝ => 4 * v) 4 u := by
    simpa using (hasDerivAt_id u).const_mul 4
  have hof : HasDerivAt (fun v : ℝ => ((4 * v : ℝ) : ℂ)) (4 : ℂ) u := by
    simpa using hlin.ofReal_comp
  have hslit : ((4 * u : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp; positivity)
  have hcp := (Complex.hasDerivAt_cpow_const hslit).comp u hof
  convert hcp using 1
  ring

private theorem norm_four_mul_cpow_t304 {u : ℝ} (hu : 0 < u) (a t : ℝ) :
    ‖((4 * u : ℝ) : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ = (4 * u) ^ a := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

private theorem integral_lower_bound_t304 {x t M₂ : ℝ} (hx : 25 ≤ x) (ht : 1 ≤ t)
    (hM₂0 : 0 ≤ M₂)
    (hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (taper 1)) s| ≤ M₂) :
    let r₀ : ℕ := ⌊x / 2⌋₊ / 4
    let r₁ : ℕ := ⌊x⌋₊ / 4
    x ^ (1 / 2 : ℝ) / (16 * t) - M₂ * x ^ (1 / 2 : ℝ) / (4 * t ^ 2) ≤
      ‖∫ u in (r₀ : ℝ)..(r₁ : ℝ),
        (taper x (4 * u) : ℂ) * ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  intro r₀ r₁
  have hxpos : 0 < x := by linarith
  have hcd3 : ContDiff ℝ ((2 : ℕ) + 1) (taper 1) := (taper_contDiff 1).of_le (by simp)
  have ⟨hdiff1, hcd_d1⟩ := contDiff_succ_iff_deriv.mp hcd3
  have ⟨hdiff2, hcd_d2⟩ := contDiff_succ_iff_deriv.mp hcd_d1
  -- Bounds on r₀ and r₁
  have hr0_le : 4 * (r₀ : ℝ) ≤ x / 2 := by
    have h1 : 4 * r₀ ≤ ⌊x / 2⌋₊ := Nat.mul_div_le ⌊x / 2⌋₊ 4
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
    have h1' : 4 * (r₀ : ℝ) ≤ (⌊x / 2⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hr0_ge : x / 4 ≤ 4 * (r₀ : ℝ) := by
    have h1 : ⌊x / 2⌋₊ < 4 * r₀ + 4 := by
      have := Nat.div_add_mod ⌊x / 2⌋₊ 4
      have := Nat.mod_lt ⌊x / 2⌋₊ (by norm_num : 0 < 4)
      omega
    have h2 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h1' : (⌊x / 2⌋₊ : ℝ) < 4 * (r₀ : ℝ) + 4 := by exact_mod_cast h1
    linarith
  have hr1_le : 4 * (r₁ : ℝ) ≤ x := by
    have h1 : 4 * r₁ ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ 4
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h1' : 4 * (r₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hr1_gt : 3 * x / 4 < 4 * (r₁ : ℝ) := by
    have h1 : ⌊x⌋₊ < 4 * r₁ + 4 := by
      have := Nat.div_add_mod ⌊x⌋₊ 4
      have := Nat.mod_lt ⌊x⌋₊ (by norm_num : 0 < 4)
      omega
    have h2 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have h1' : (⌊x⌋₊ : ℝ) < 4 * (r₁ : ℝ) + 4 := by exact_mod_cast h1
    linarith
  have hr01 : (r₀ : ℝ) ≤ (r₁ : ℝ) := by linarith
  have hu_pos : ∀ u ∈ Set.uIcc (r₀ : ℝ) (r₁ : ℝ), 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le hr01] at hu
    linarith [hu.1]
  have hu_unit : ∀ u ∈ Set.uIcc (r₀ : ℝ) (r₁ : ℝ), 4 * u / x ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    rw [Set.uIcc_of_le hr01] at hu
    constructor
    · positivity
    · rw [div_le_one hxpos]; linarith [hu.2]
  set z₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  set z₂ : ℂ := (3 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hz1_ne : z₁ ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp [z₁] at this
  have hz2_ne : z₂ ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp [z₂] at this
  have h4z1_ne : (4 : ℂ) * z₁ ≠ 0 := mul_ne_zero (by norm_num) hz1_ne
  have h4z2_ne : (4 : ℂ) * z₂ ≠ 0 := mul_ne_zero (by norm_num) hz2_ne
  -- First integration by parts
  have hderiv_w1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => (taper 1 (4 * v / x) : ℂ))
      (((4 / x) * deriv (taper 1) (4 * u / x) : ℝ) : ℂ) u := by
    intro u
    have hlin : HasDerivAt (fun v : ℝ => 4 * v / x) (4 / x) u := by
      have := ((hasDerivAt_id u).const_mul 4).div_const x
      simpa using this
    have hcomp : HasDerivAt (fun v : ℝ => taper 1 (4 * v / x))
        (deriv (taper 1) (4 * u / x) * (4 / x)) u :=
      (hdiff1 (4 * u / x)).hasDerivAt.comp u hlin
    convert hcomp.ofReal_comp using 1
    push_cast; ring
  have hderiv_v1 : ∀ u ∈ Set.uIcc (r₀ : ℝ) (r₁ : ℝ),
      HasDerivAt (fun v : ℝ => ((4 * v : ℝ) : ℂ) ^ z₁ / (4 * z₁))
        (((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) u := by
    intro u hu
    have hcp := (hasDerivAt_four_mul_cpow_t304 (hu_pos u hu) z₁).div_const (4 * z₁)
    convert hcp using 1
    have hexp : z₁ - 1 = -(1 / 2 : ℂ) + (t : ℂ) * Complex.I := by simp [z₁]; ring
    rw [hexp, mul_div_cancel_left₀ _ h4z1_ne]
  have hint_w1' : IntervalIntegrable (fun u : ℝ => (((4 / x) * deriv (taper 1) (4 * u / x) : ℝ) : ℂ))
      MeasureTheory.volume (r₀ : ℝ) (r₁ : ℝ) := by
    apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (hcd_d1.continuous.comp (by fun_prop)))
  have hint_v1' : IntervalIntegrable
      (fun u : ℝ => ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (r₀ : ℝ) (r₁ : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    refine (ContinuousAt.continuousWithinAt ?_)
    have hne : ((4 * u : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith [hu_pos u hu])
    exact (Complex.continuousAt_cpow_const hne).comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ => hderiv_w1 u) hderiv_v1 hint_w1' hint_v1'
  have htaper_r0 : taper 1 (4 * (r₀ : ℝ) / x) = 0 :=
    taper_zero one_pos (Or.inl (by rw [div_le_iff₀ hxpos]; linarith))
  have htaper_r1 : taper 1 (4 * (r₁ : ℝ) / x) = 1 :=
    taper_one one_pos (by rw [le_div_iff₀ hxpos]; linarith) (by rw [div_le_iff₀ hxpos]; linarith)
  -- Second integration by parts
  have hderiv_w2 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => (deriv (taper 1) (4 * v / x) : ℂ))
      (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) u := by
    intro u
    have hlin : HasDerivAt (fun v : ℝ => 4 * v / x) (4 / x) u := by
      have := ((hasDerivAt_id u).const_mul 4).div_const x
      simpa using this
    have hcomp : HasDerivAt (fun v : ℝ => deriv (taper 1) (4 * v / x))
        (deriv (deriv (taper 1)) (4 * u / x) * (4 / x)) u :=
      (hdiff2 (4 * u / x)).hasDerivAt.comp u hlin
    convert hcomp.ofReal_comp using 1
    push_cast; ring
  have hderiv_v2 : ∀ u ∈ Set.uIcc (r₀ : ℝ) (r₁ : ℝ),
      HasDerivAt (fun v : ℝ => ((4 * v : ℝ) : ℂ) ^ z₂ / (4 * z₂))
        (((4 * u : ℝ) : ℂ) ^ z₁) u := by
    intro u hu
    have hcp := (hasDerivAt_four_mul_cpow_t304 (hu_pos u hu) z₂).div_const (4 * z₂)
    convert hcp using 1
    have hexp : z₂ - 1 = z₁ := by simp [z₁, z₂]; ring
    rw [hexp, mul_div_cancel_left₀ _ h4z2_ne]
  have hint_w2' : IntervalIntegrable
      (fun u : ℝ => (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ))
      MeasureTheory.volume (r₀ : ℝ) (r₁ : ℝ) := by
    apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (hcd_d2.continuous.comp (by fun_prop)))
  have hint_v2' : IntervalIntegrable (fun u : ℝ => ((4 * u : ℝ) : ℂ) ^ z₁)
      MeasureTheory.volume (r₀ : ℝ) (r₁ : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    refine (ContinuousAt.continuousWithinAt ?_)
    have hne : ((4 * u : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith [hu_pos u hu])
    exact (Complex.continuousAt_cpow_const hne).comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousAt
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ => hderiv_w2 u) hderiv_v2 hint_w2' hint_v2'
  have hdw_r0 : deriv (taper 1) (4 * (r₀ : ℝ) / x) = 0 :=
    deriv_taper_one_zero_left_t304 (by rw [div_le_iff₀ hxpos]; linarith)
  have hdw_r1 : deriv (taper 1) (4 * (r₁ : ℝ) / x) = 0 :=
    deriv_taper_one_zero_mid_t304 (by rw [lt_div_iff₀ hxpos]; linarith)
      (by rw [div_lt_iff₀ hxpos]; linarith)
  -- Combine the two IBP identities
  have heq_int :
      (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
        (taper x (4 * u) : ℂ) * ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ((4 * (r₁ : ℝ) : ℝ) : ℂ) ^ z₁ / (4 * z₁) +
        (1 / ((x : ℂ) * z₁)) *
          (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
            (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
              (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))) := by
    have hrew : (fun u : ℝ => (taper x (4 * u) : ℂ) *
        ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (fun u : ℝ => (taper 1 (4 * u / x) : ℂ) *
        ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      ext u; rw [taper_eq_taper_one_t304]
    rw [hrew, hibp1, htaper_r0, htaper_r1]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    have hfactor :
        (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
          (((4 / x) * deriv (taper 1) (4 * u / x) : ℝ) : ℂ) *
            (((4 * u : ℝ) : ℂ) ^ z₁ / (4 * z₁))) =
        (1 / ((x : ℂ) * z₁)) *
          (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
            (deriv (taper 1) (4 * u / x) : ℂ) * ((4 * u : ℝ) : ℂ) ^ z₁) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      push_cast
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
      field_simp [hxC, hz1_ne]
    rw [hfactor, hibp2, hdw_r0, hdw_r1]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
  -- Now bound main term from below and error term from above
  rw [heq_int]
  have hnorm_z1_ge : t ≤ ‖z₁‖ := by
    have := Complex.abs_im_le_norm z₁
    simp only [z₁, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, zero_add] at this
    rwa [abs_of_nonneg (by linarith)] at this
  have hnorm_z2_ge : t ≤ ‖z₂‖ := by
    have := Complex.abs_im_le_norm z₂
    simp only [z₂, Complex.add_im, Complex.div_ofNat_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add] at this
    have him : (3 / 2 : ℂ).im = 0 := by norm_num
    rw [him, zero_add, abs_of_nonneg (by linarith)] at this
    exact this
  have hnorm_z1_le : ‖z₁‖ ≤ 2 * t := by
    calc ‖z₁‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + t := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
          norm_num
      _ ≤ 2 * t := by linarith
  have hmain : x ^ (1 / 2 : ℝ) / (16 * t) ≤ ‖((4 * (r₁ : ℝ) : ℝ) : ℂ) ^ z₁ / (4 * z₁)‖ := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have hnum : x ^ (1 / 2 : ℝ) / 2 ≤ ‖((4 * (r₁ : ℝ) : ℝ) : ℂ) ^ z₁‖ := by
      have hz1' : z₁ = (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by simp [z₁]
      rw [hz1', norm_four_mul_cpow_t304 (by linarith : 0 < (r₁ : ℝ))]
      have h4r1 : x / 4 ≤ 4 * (r₁ : ℝ) := by linarith
      calc x ^ (1 / 2 : ℝ) / 2 = (x / 4) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow hxpos.le (by norm_num)]
            have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h4half]
        _ ≤ (4 * (r₁ : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h4r1 (by norm_num)
    have hden : 4 * ‖z₁‖ ≤ 8 * t := by linarith
    calc x ^ (1 / 2 : ℝ) / (16 * t) = (x ^ (1 / 2 : ℝ) / 2) / (8 * t) := by ring
      _ ≤ ‖((4 * (r₁ : ℝ) : ℝ) : ℂ) ^ z₁‖ / (4 * ‖z₁‖) := by
          exact div_le_div₀ (norm_nonneg _) hnum (by positivity) hden
  have herr :
      ‖(1 / ((x : ℂ) * z₁)) *
        (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
          (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
            (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂)))‖ ≤
      M₂ * x ^ (1 / 2 : ℝ) / (4 * t ^ 2) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hxpos]
    have hint_le :
        ‖∫ u in (r₀ : ℝ)..(r₁ : ℝ),
          (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
            (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))‖ ≤
        (M₂ * x ^ (3 / 2 : ℝ) / (x * t)) * (x / 4) := by
      have hconst : ∀ u ∈ Set.uIoc (r₀ : ℝ) (r₁ : ℝ),
          ‖(((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
            (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))‖ ≤
          M₂ * x ^ (3 / 2 : ℝ) / (x * t) := by
        intro u hu
        have huIcc : u ∈ Set.uIcc (r₀ : ℝ) (r₁ : ℝ) := Set.uIoc_subset_uIcc hu
        rw [Set.uIcc_of_le hr01] at huIcc
        rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 / x)]
        have hdd : |deriv (deriv (taper 1)) (4 * u / x)| ≤ M₂ :=
          hM₂ (4 * u / x) (hu_unit u (Set.uIoc_subset_uIcc hu))
        have hpow : ‖((4 * u : ℝ) : ℂ) ^ z₂‖ ≤ x ^ (3 / 2 : ℝ) := by
          have hz2' : z₂ = (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by simp [z₂]; norm_num
          rw [hz2', norm_four_mul_cpow_t304 (hu_pos u (Set.uIoc_subset_uIcc hu))]
          exact Real.rpow_le_rpow (by positivity) (by linarith [huIcc.2]) (by norm_num)
        have h1 : (4 / x) * |deriv (deriv (taper 1)) (4 * u / x)| *
            (‖((4 * u : ℝ) : ℂ) ^ z₂‖ / (4 * ‖z₂‖)) ≤
            (4 / x) * M₂ * (x ^ (3 / 2 : ℝ) / (4 * t)) := by
          gcongr
        calc (4 / x) * |deriv (deriv (taper 1)) (4 * u / x)| *
              (‖((4 * u : ℝ) : ℂ) ^ z₂‖ / (4 * ‖z₂‖))
            ≤ (4 / x) * M₂ * (x ^ (3 / 2 : ℝ) / (4 * t)) := h1
          _ = M₂ * x ^ (3 / 2 : ℝ) / (x * t) := by field_simp [hxpos.ne', (by linarith : t ≠ 0)]
      have hlen : |(r₁ : ℝ) - (r₀ : ℝ)| ≤ x / 4 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hconst).trans
        (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hpre : 1 / (x * ‖z₁‖) ≤ 1 / (x * t) := by
      gcongr
    calc (1 / (x * ‖z₁‖)) *
          ‖∫ u in (r₀ : ℝ)..(r₁ : ℝ),
            (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
              (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))‖
        ≤ (1 / (x * t)) * ((M₂ * x ^ (3 / 2 : ℝ) / (x * t)) * (x / 4)) := by
          gcongr
      _ = M₂ * (x ^ (3 / 2 : ℝ) / x) / (4 * t ^ 2) := by
          field_simp [hxpos.ne', (by linarith : t ≠ 0)]
      _ = M₂ * x ^ (1 / 2 : ℝ) / (4 * t ^ 2) := by
          have hx32 : x ^ (3 / 2 : ℝ) / x = x ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hxpos,
              Real.rpow_one, mul_div_cancel_right₀ _ hxpos.ne']
          rw [hx32]
  have htri := norm_sub_norm_le (((4 * (r₁ : ℝ) : ℝ) : ℂ) ^ z₁ / (4 * z₁) +
    (1 / ((x : ℂ) * z₁)) *
      (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
        (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
          (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))))
    ((1 / ((x : ℂ) * z₁)) *
      (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
        (((4 / x) * deriv (deriv (taper 1)) (4 * u / x) : ℝ) : ℂ) *
          (((4 * u : ℝ) : ℂ) ^ z₂ / (4 * z₂))))
  rw [add_sub_cancel_right] at htri
  linarith

private theorem riemann_sum_diff_bound_t304 {x t M₁ : ℝ} (hx : 25 ≤ x) (ht : 1 ≤ t)
    (hM₁0 : 0 ≤ M₁)
    (hM₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv (taper 1) s| ≤ M₁) :
    let r₀ : ℕ := ⌊x / 2⌋₊ / 4
    let r₁ : ℕ := ⌊x⌋₊ / 4
    ‖(∑ r ∈ Finset.Ioc r₀ r₁,
        (taper x (4 * (r : ℝ)) : ℂ) *
          ((4 * (r : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ u in (r₀ : ℝ)..(r₁ : ℝ),
        (taper x (4 * u) : ℂ) *
          ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
    (2 * M₁ + 16 * t) * x ^ (-(1 / 2 : ℝ)) := by
  intro r₀ r₁
  have hxpos : 0 < x := by linarith
  have hcd2 : ContDiff ℝ ((1 : ℕ) + 1) (taper 1) := (taper_contDiff 1).of_le (by simp)
  have ⟨hdiff1, _⟩ := contDiff_succ_iff_deriv.mp hcd2
  have hr0_ge : x / 4 ≤ 4 * (r₀ : ℝ) := by
    have h1 : ⌊x / 2⌋₊ < 4 * r₀ + 4 := by
      have := Nat.div_add_mod ⌊x / 2⌋₊ 4
      have := Nat.mod_lt ⌊x / 2⌋₊ (by norm_num : 0 < 4)
      omega
    have h2 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h1' : (⌊x / 2⌋₊ : ℝ) < 4 * (r₀ : ℝ) + 4 := by exact_mod_cast h1
    linarith
  have hr1_le : 4 * (r₁ : ℝ) ≤ x := by
    have h1 : 4 * r₁ ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ 4
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h1' : 4 * (r₁ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hr01_nat : r₀ ≤ r₁ := by
    have : (r₀ : ℝ) ≤ (r₁ : ℝ) := by
      have h1 : 4 * r₀ ≤ ⌊x / 2⌋₊ := Nat.mul_div_le ⌊x / 2⌋₊ 4
      have h2 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
      have h3 : ⌊x⌋₊ < 4 * r₁ + 4 := by
        have := Nat.div_add_mod ⌊x⌋₊ 4
        have := Nat.mod_lt ⌊x⌋₊ (by norm_num : 0 < 4)
        omega
      have h4 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have h1' : 4 * (r₀ : ℝ) ≤ (⌊x / 2⌋₊ : ℝ) := by exact_mod_cast h1
      have h3' : (⌊x⌋₊ : ℝ) < 4 * (r₁ : ℝ) + 4 := by exact_mod_cast h3
      linarith
    exact_mod_cast this
  set g : ℝ → ℂ := fun u =>
    (taper x (4 * u) : ℂ) * ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)
  set K : ℝ := (8 * M₁ + 64 * t) * x ^ (-(3 / 2 : ℝ))
  have hg_cont : ContinuousOn g (Set.Icc (r₀ : ℝ) (r₁ : ℝ)) := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 : ContinuousAt (fun v : ℝ => (taper x (4 * v) : ℂ)) u :=
      (Complex.continuous_ofReal.comp ((taper_contDiff x).continuous.comp (by fun_prop))).continuousAt
    have h2 : ContinuousAt (fun v : ℝ => ((4 * v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)) u :=
      (Complex.continuousAt_cpow_const (Or.inl (by simp; positivity))).comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousAt
    exact h1.mul h2
  have hg_deriv_bound : ∀ u ∈ Set.Icc (r₀ : ℝ) (r₁ : ℝ),
      ∃ g' : ℂ, HasDerivAt g g' u ∧ ‖g'‖ ≤ K := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h4u_ge : x / 4 ≤ 4 * u := by linarith [hu.1]
    have h4u_le : 4 * u ≤ x := by linarith [hu.2]
    have hlin : HasDerivAt (fun v : ℝ => 4 * v / x) (4 / x) u := by
      have := ((hasDerivAt_id u).const_mul 4).div_const x
      simpa using this
    have hw : HasDerivAt (fun v : ℝ => (taper x (4 * v) : ℂ))
        (((4 / x) * deriv (taper 1) (4 * u / x) : ℝ) : ℂ) u := by
      have hrew : (fun v : ℝ => (taper x (4 * v) : ℂ)) =
          (fun v : ℝ => (taper 1 (4 * v / x) : ℂ)) := by
        ext v; rw [taper_eq_taper_one_t304]
      rw [hrew]
      have hcomp := ((hdiff1 (4 * u / x)).hasDerivAt.comp u hlin).ofReal_comp
      convert hcomp using 1
      push_cast; ring
    have hcp := hasDerivAt_four_mul_cpow_t304 hu0 (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    refine ⟨_, hw.mul hcp, ?_⟩
    have hnorm1 : ‖(((4 / x) * deriv (taper 1) (4 * u / x) : ℝ) : ℂ) *
        ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        8 * M₁ * x ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have hpow : ‖((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2 * x ^ (-(1 / 2 : ℝ)) := by
        have hz : -(1 / 2 : ℂ) + (t : ℂ) * Complex.I = ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hz, norm_four_mul_cpow_t304 hu0]
        calc (4 * u) ^ (-(1 / 2 : ℝ)) ≤ (x / 4) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h4u_ge (by norm_num)
          _ = 2 * x ^ (-(1 / 2 : ℝ)) := by
              rw [Real.div_rpow hxpos.le (by norm_num), Real.rpow_neg (by norm_num)]
              have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
              rw [h4half, div_inv_eq_mul]; ring
      have hd1 : |deriv (taper 1) (4 * u / x)| ≤ M₁ :=
        hM₁ (4 * u / x) ⟨by positivity, (div_le_one hxpos).mpr h4u_le⟩
      have hx32 : x ^ (-(1 / 2 : ℝ)) / x = x ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]
        congr 1; norm_num
      calc (4 / x) * |deriv (taper 1) (4 * u / x)| *
            ‖((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (4 / x) * M₁ * (2 * x ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = 8 * M₁ * (x ^ (-(1 / 2 : ℝ)) / x) := by ring
        _ = 8 * M₁ * x ^ (-(3 / 2 : ℝ)) := by rw [hx32]
    have hnorm2 : ‖(taper x (4 * u) : ℂ) *
        (4 * (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1))‖ ≤
        64 * t * x ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (taper_bounds x (4 * u)).1]
      have htaper_le : taper x (4 * u) ≤ 1 := (taper_bounds x (4 * u)).2
      have hz_le : ‖-(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 * t := by
        calc ‖-(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖-(1 / 2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 / 2 + t := by
              rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (by linarith)]
              norm_num
          _ ≤ 2 * t := by linarith
      have hpow : ‖((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1)‖ ≤
          8 * x ^ (-(3 / 2 : ℝ)) := by
        have hz : -(1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1 =
            ((-(3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hz, norm_four_mul_cpow_t304 hu0]
        calc (4 * u) ^ (-(3 / 2 : ℝ)) ≤ (x / 4) ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h4u_ge (by norm_num)
          _ = 8 * x ^ (-(3 / 2 : ℝ)) := by
              rw [Real.div_rpow hxpos.le (by norm_num), Real.rpow_neg (by norm_num)]
              have h432 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]
                norm_num
              rw [h432, div_inv_eq_mul]; ring
      calc taper x (4 * u) * (4 * ‖-(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ *
            ‖((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I - 1)‖)
          ≤ 1 * (4 * (2 * t) * (8 * x ^ (-(3 / 2 : ℝ)))) := by gcongr
        _ = 64 * t * x ^ (-(3 / 2 : ℝ)) := by ring
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ 8 * M₁ * x ^ (-(3 / 2 : ℝ)) + 64 * t * x ^ (-(3 / 2 : ℝ)) := add_le_add hnorm1 hnorm2
      _ = K := by simp [K]; ring
  -- Split integral into unit intervals and sum
  have hsplit : (∫ u in (r₀ : ℝ)..(r₁ : ℝ), g u) =
      ∑ i ∈ Finset.range (r₁ - r₀), ∫ u in ((r₀ + i : ℕ) : ℝ)..((r₀ + (i + 1) : ℕ) : ℝ), g u := by
    symm
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => ((r₀ + i : ℕ) : ℝ))
      (n := r₁ - r₀) (f := g) (fun i hi => by
        have hi' : i < r₁ - r₀ := hi
        apply (hg_cont.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro u hu
        exact ⟨by push_cast at hu; linarith [hu.1], by
          have : r₀ + (i + 1) ≤ r₁ := by omega
          have hcast : ((r₀ + (i + 1) : ℕ) : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast this
          linarith [hu.2]⟩)
    rw [show r₀ + 0 = r₀ by omega, show r₀ + (r₁ - r₀) = r₁ by omega] at h
    exact h
  have hsum_rew : (∑ r ∈ Finset.Ioc r₀ r₁, g (r : ℝ)) =
      ∑ i ∈ Finset.range (r₁ - r₀), g ((r₀ + (i + 1) : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun r _ => r - r₀ - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ioc] at hr; rw [Finset.mem_range]; omega
    · intro r₁' hr₁' r₂' hr₂' heq; rw [Finset.mem_Ioc] at hr₁' hr₂'; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨r₀ + (i + 1), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; rw [Finset.mem_Ioc] at hr; congr 1; exact_mod_cast (by omega : r = r₀ + (r - r₀ - 1 + 1))
  rw [hsum_rew, hsplit, ← Finset.sum_sub_distrib]
  have hstep : ∀ i ∈ Finset.range (r₁ - r₀),
      ‖g ((r₀ + (i + 1) : ℕ) : ℝ) - ∫ u in ((r₀ + i : ℕ) : ℝ)..((r₀ + (i + 1) : ℕ) : ℝ), g u‖ ≤ K := by
    intro i hi
    have hi' : i < r₁ - r₀ := Finset.mem_range.mp hi
    set a : ℝ := ((r₀ + i : ℕ) : ℝ)
    set b : ℝ := ((r₀ + (i + 1) : ℕ) : ℝ)
    have hab : b - a = 1 := by simp [a, b]; push_cast; ring
    have hsub : Set.Icc a b ⊆ Set.Icc (r₀ : ℝ) (r₁ : ℝ) := by
      intro u hu
      have h1 : (r₀ : ℝ) ≤ a := by simp [a]; linarith
      have h2 : b ≤ (r₁ : ℝ) := by
        have : r₀ + (i + 1) ≤ r₁ := by omega
        exact_mod_cast this
      exact ⟨h1.trans hu.1, hu.2.trans h2⟩
    have hconst_int : g b = ∫ _ in a..b, g b := by
      rw [intervalIntegral.integral_const, hab, one_smul]
    rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
      ((hg_cont.mono hsub).intervalIntegrable_of_Icc (by linarith))]
    have hdiff_le : ∀ u ∈ Set.uIoc a b, ‖g b - g u‖ ≤ K := by
      intro u hu
      have huIcc : u ∈ Set.Icc a b := by
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact ⟨hu.1.le, hu.2⟩
      choose g' hg' hgnorm using hg_deriv_bound
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := fun v => if hv : v ∈ Set.Icc (r₀ : ℝ) (r₁ : ℝ) then g' v hv else 0)
        (s := Set.Icc a b) (C := K)
        (fun v hv => by
          have hv' := hsub hv
          simpa [hv'] using (hg' v hv').hasDerivWithinAt)
        (fun v hv => by
          have hv' := hsub hv
          simpa [hv'] using hgnorm v hv')
        (convex_Icc a b) huIcc ⟨by linarith, le_refl b⟩
      calc ‖g b - g u‖ ≤ K * ‖b - u‖ := hmvt
        _ ≤ K * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by simp [K]; positivity)
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [huIcc.2])]
            linarith [huIcc.1]
        _ = K := mul_one K
    calc ‖∫ u in a..b, (g b - g u)‖ ≤ K * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hdiff_le
      _ = K := by rw [hab, abs_one, mul_one]
  calc ‖∑ i ∈ Finset.range (r₁ - r₀),
        (g ((r₀ + (i + 1) : ℕ) : ℝ) - ∫ u in ((r₀ + i : ℕ) : ℝ)..((r₀ + (i + 1) : ℕ) : ℝ), g u)‖
      ≤ ∑ i ∈ Finset.range (r₁ - r₀),
        ‖g ((r₀ + (i + 1) : ℕ) : ℝ) - ∫ u in ((r₀ + i : ℕ) : ℝ)..((r₀ + (i + 1) : ℕ) : ℝ), g u‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (r₁ - r₀), K := Finset.sum_le_sum hstep
    _ = ((r₁ - r₀ : ℕ) : ℝ) * K := by simp
    _ ≤ (x / 4) * K := by
        apply mul_le_mul_of_nonneg_right _ (by simp [K]; positivity)
        have : ((r₁ - r₀ : ℕ) : ℝ) = (r₁ : ℝ) - (r₀ : ℝ) := Nat.cast_sub hr01_nat
        rw [this]
        linarith
    _ = (2 * M₁ + 16 * t) * (x * x ^ (-(3 / 2 : ℝ))) := by simp [K]; ring
    _ = (2 * M₁ + 16 * t) * x ^ (-(1 / 2 : ℝ)) := by
        congr 1
        rw [show x = x ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hxpos]
        congr 1; norm_num

/-- Refutation of `leaf_section4Block_lower_block_mean_value_well_spaced_shell_dyadic_piece`:
`taper x k` equals `1` at `k = x` (on the plateau `[3x/4, 3x/2]`), so restricting the sum to
the lower half block `(x/2, x]` introduces a sharp jump at the upper endpoint. Taking
`m = n = 0`, `a = b = 1_{k=2}`, `q = 1`, `χ = 1`, `j = ⌊logb 2 (x^(ε/12))⌋₊`, `A = 1`,
`T = x^(1/4)` and a 1-separated grid `S ⊂ [T/2, T]` gives a shell sum at least `x^(1/2) / 128`,
contradicting `C * x^(1/2) * (log x)^(-1)` for large `x`. -/
theorem leaf_section4Block_lower_block_mean_value_well_spaced_shell_dyadic_piece_false_t304
    (B : ℝ) (hB : 0 ≤ B) :
    ¬ (∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max m n ≤ 0.46 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ j : ℕ, ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
                (lowerBlockDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
  rintro ⟨η, hη, H⟩
  set ε : ℝ := min (η / 2) (1 / 10)
  have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεη : ε < η := (min_le_left _ _).trans_lt (by linarith)
  have hε10 : ε ≤ 1 / 10 := min_le_right _ _
  set a : ℝ → ℕ → ℝ := fun _ n => if n = 2 then 1 else 0
  have ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B := by
    intro x k
    simp only [a]
    split_ifs with hk
    · subst hk
      have h2 : (2 : ℕ).divisors.card = 2 := by decide
      rw [h2, abs_one]
      exact Real.one_le_rpow (by norm_num) hB
    · rw [abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) B
  obtain ⟨C, X, hC⟩ := H ε hεpos hεη 0 0 (le_refl 0) (le_refl 0) (by norm_num) a a ha ha 1 one_pos
  obtain ⟨M₁, M₂, hM₁0, hM₂0, hM₁, hM₂⟩ := exists_deriv_taper_one_bounds_t304
  set L : ℝ := max 64 (128 * (|C| + 1))
  set x : ℝ := max X (max (Real.exp L) (max (1152 ^ 2)
    (max ((32 * (M₂ + 1)) ^ 4) ((2 * (M₁ + 1)) ^ 4))))
  have hxX : X ≤ x := le_max_left _ _
  have hxexpL : Real.exp L ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx1152 : (1152 : ℝ) ^ 2 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hxM2 : (32 * (M₂ + 1)) ^ 4 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hxM1 : (2 * (M₁ + 1)) ^ 4 ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hx25 : 25 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogL : L ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L) hxexpL
    rwa [Real.log_exp] at this
  have hlog64 : 64 ≤ Real.log x := (le_max_left _ _).trans hlogL
  have hlogC : 128 * (|C| + 1) ≤ Real.log x := (le_max_right _ _).trans hlogL
  have hlogpos : 0 < Real.log x := by linarith
  set T : ℝ := x ^ (1 / 4 : ℝ)
  have hTpos : 0 < T := Real.rpow_pos_of_pos hxpos _
  have hT_M2 : 32 * (M₂ + 1) ≤ T := by
    have h1 : (32 * (M₂ + 1)) ^ (4 : ℝ) ≤ x := by simpa using hxM2
    calc 32 * (M₂ + 1) = ((32 * (M₂ + 1)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hT_M1 : 2 * (M₁ + 1) ≤ T := by
    have h1 : (2 * (M₁ + 1)) ^ (4 : ℝ) ≤ x := by simpa using hxM1
    calc 2 * (M₁ + 1) = ((2 * (M₁ + 1)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hT4 : 4 ≤ T := by linarith
  have hT_sq : T ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [show T ^ 2 = T ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hxpos.le]
    congr 1; norm_num
  have h1152_le : 1152 * T ^ 2 ≤ x := by
    rw [hT_sq]
    have hsqrt : (1152 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h1 : (1152 : ℝ) ^ (2 : ℝ) ≤ x := by simpa using hx1152
      calc (1152 : ℝ) = ((1152 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 1152 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  set N_S : ℕ := ⌊T / 2⌋₊
  set S : Finset ℝ := (Finset.range N_S).image (fun r : ℕ => T / 2 + (r : ℝ))
  have hS_cond : ∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
      t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    have hr_lt : (r : ℝ) < T / 2 := by
      have h1 : r < ⌊T / 2⌋₊ := Finset.mem_range.mp hr
      exact lt_of_lt_of_le (Nat.cast_lt.mpr h1) (Nat.floor_le (by positivity))
    have ht_lo : T / 2 ≤ T / 2 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have ht_hi : T / 2 + (r : ℝ) ≤ T := by linarith
    refine ⟨?_, ?_, ht_lo, ht_hi⟩
    · -- exp((log x)^(1/3)) ≤ T / 2
      have hcube : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 8 := by
        have h1 : (Real.log x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (Real.log x / 8) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le]
          norm_num
          nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h1
      have hlog2 : Real.log 2 ≤ Real.log x / 8 := by
        have : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        linarith
      have hexp_le : Real.exp (Real.log x ^ (1 / 3 : ℝ)) * 2 ≤ T := by
        calc Real.exp (Real.log x ^ (1 / 3 : ℝ)) * 2
            = Real.exp (Real.log x ^ (1 / 3 : ℝ) + Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (Real.log x / 4) := Real.exp_le_exp.mpr (by linarith)
          _ = x ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
      linarith
    · exact ht_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hS_sep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u| := by
    intro t ht u hu htu
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hu
    have hne : r₁ ≠ r₂ := fun h => htu (by rw [h])
    have hdiff : T / 2 + (r₁ : ℝ) - (T / 2 + (r₂ : ℝ)) = (r₁ : ℝ) - (r₂ : ℝ) := by ring
    rw [hdiff]
    rcases lt_or_gt_of_ne hne with h | h
    · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  have hbound := hC x hxX 1 (le_refl 1) (by rw [Real.rpow_one]; linarith)
    (1 : DirichletCharacter ℂ 1) ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ T S hS_cond hS_sep
  -- Lower bound each term in S
  have hterm_ge : ∀ t ∈ S, x ^ (1 / 2 : ℝ) / (32 * T) ≤
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (lowerBlockDyadicPiece ε 0 0 a a ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ x k : ℂ) *
          (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (-t)‖ := by
    intro t ht
    have ⟨_, _, ht_lo, ht_hi⟩ := hS_cond t ht
    have ht1 : 1 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    rw [sum_reindex_four_t304 hεpos (by linarith)]
    have hint := integral_lower_bound_t304 hx25 ht1 hM₂0 hM₂
    have hriem := riemann_sum_diff_bound_t304 hx25 ht1 hM₁0 hM₁
    set sumC := ∑ r ∈ Finset.Ioc (⌊x / 2⌋₊ / 4) (⌊x⌋₊ / 4),
      (taper x (4 * (r : ℝ)) : ℂ) * ((4 * (r : ℝ) : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    set intC := ∫ u in ((⌊x / 2⌋₊ / 4 : ℕ) : ℝ)..((⌊x⌋₊ / 4 : ℕ) : ℝ),
      (taper x (4 * u) : ℂ) * ((4 * u : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    have htri : ‖intC‖ - ‖sumC - intC‖ ≤ ‖sumC‖ := by
      have := norm_sub_norm_le intC sumC
      rw [norm_sub_rev] at this
      linarith
    have herr1 : M₂ * x ^ (1 / 2 : ℝ) / (4 * t ^ 2) ≤ x ^ (1 / 2 : ℝ) / (64 * t) := by
      have h16 : 16 * M₂ ≤ t := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hxh : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
      nlinarith
    have herr2 : (2 * M₁ + 16 * t) * x ^ (-(1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) / (64 * t) := by
      have hM1t : M₁ ≤ t := by linarith
      have h1 : (2 * M₁ + 16 * t) * x ^ (-(1 / 2 : ℝ)) ≤ 18 * t * x ^ (-(1 / 2 : ℝ)) := by
        have : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hxpos.le _
        nlinarith
      have h2 : 18 * t * x ^ (-(1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) / (64 * t) := by
        rw [Real.rpow_neg hxpos.le, le_div_iff₀ (by positivity)]
        have hmul : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h1152t : 1152 * t ^ 2 ≤ x := by
          have : t ^ 2 ≤ T ^ 2 := by nlinarith
          linarith
        have hinv : (x ^ (1 / 2 : ℝ))⁻¹ * x ^ (1 / 2 : ℝ) = 1 :=
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hxpos _).ne'
        have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
        rw [← mul_le_mul_iff_left₀ hpos]
        calc x ^ (1 / 2 : ℝ) * (18 * t * (x ^ (1 / 2 : ℝ))⁻¹ * (64 * t))
            = 1152 * t ^ 2 * ((x ^ (1 / 2 : ℝ))⁻¹ * x ^ (1 / 2 : ℝ)) := by ring
          _ = 1152 * t ^ 2 := by rw [hinv, mul_one]
          _ ≤ x := h1152t
          _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := hmul.symm
      exact h1.trans h2
    have hge_t : x ^ (1 / 2 : ℝ) / (32 * t) ≤ ‖sumC‖ := by
      have : x ^ (1 / 2 : ℝ) / (16 * t) - x ^ (1 / 2 : ℝ) / (64 * t) - x ^ (1 / 2 : ℝ) / (64 * t) =
          x ^ (1 / 2 : ℝ) / (32 * t) := by ring
      linarith
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (by positivity)
      (by linarith)).trans hge_t
  have hcard : T / 4 ≤ (S.card : ℝ) := by
    have hinj : Function.Injective (fun r : ℕ => T / 2 + (r : ℝ)) := by
      intro r₁ r₂ h
      have : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
      exact_mod_cast this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have h1 : T / 2 - 1 < (N_S : ℝ) := by linarith [Nat.lt_floor_add_one (T / 2)]
    linarith
  have hlhs : x ^ (1 / 2 : ℝ) / 128 ≤
      ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (lowerBlockDyadicPiece ε 0 0 a a ⌊Real.logb 2 (x ^ (ε / 12))⌋₊ x k : ℂ) *
          (1 : DirichletCharacter ℂ 1) (k : ZMod 1) / (k : ℂ) ^ Thm4.half (-t)‖ := by
    calc x ^ (1 / 2 : ℝ) / 128
        = (T / 4) * (x ^ (1 / 2 : ℝ) / (32 * T)) := by field_simp [hTpos.ne']; ring
      _ ≤ (S.card : ℝ) * (x ^ (1 / 2 : ℝ) / (32 * T)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _t ∈ S, (x ^ (1 / 2 : ℝ) / (32 * T)) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have hrhs : C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-(1 : ℝ)) < x ^ (1 / 2 : ℝ) / 128 := by
    rw [Real.rpow_neg_one]
    have hCdiv : C * (Real.log x)⁻¹ < 1 / 128 := by
      have h1 : C ≤ |C| := le_abs_self C
      have h2 : |C| * (Real.log x)⁻¹ ≤ |C| / (128 * (|C| + 1)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) hlogC) (abs_nonneg C)
      have h3 : |C| / (128 * (|C| + 1)) < 1 / 128 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc C * (Real.log x)⁻¹ ≤ |C| * (Real.log x)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlogpos.le)
        _ < 1 / 128 := h2.trans_lt h3
    have hxhpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    calc C * x ^ (1 / 2 : ℝ) * (Real.log x)⁻¹
        = (C * (Real.log x)⁻¹) * x ^ (1 / 2 : ℝ) := by ring
      _ < (1 / 128) * x ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right hCdiv hxhpos
      _ = x ^ (1 / 2 : ℝ) / 128 := by ring
  linarith

end LeanLab.BHP1997.Decomp528a

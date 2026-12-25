/-
Split of `leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_negative_large_upper_t. CLOUD S5 burst-20261124.

The parent is the bound 3.9 of P0069 page 12 for the tapered block of pages 26 and 27 over
one dyadic shell of one separated heights, in the region of display 4.8. Page 27 proves
it by writing the truncated Mobius coefficient of page 26 as a sum over `d ~ D`, applying
Lemma 10 to each product `M1(s) N(s) L(s)` and then summing "over D = γ 2^(-j) for
j = 0, 1, ...". This file proves the sum over D and leaves one leaf, Lemma 10 for one piece:

* Definition `upperTDyadicPiece`, for a reviewer: the block with `d` restricted to the
  range `γ 2^(-j-1) < d ≤ γ 2^(-j)`, written as `⌊logb 2 (γ / d)⌋₊ = j`.
* Glue, PROVED: the dyadic decomposition of the truncated coefficient, linearity of the
  convolution 4.7, the block as the sum of its pieces, the triangle inequality over pieces,
  and the count of at most `2 log x` pieces.
* LEAF `leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_dyadic_piece`, HARD:
  the shell bound for one piece, uniformly in `j`.
* Assembly `leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_split`: the parent
  statement verbatim, from the leaf at `A + 1`, with no sorry.

The parent keeps its sorry, as this file imports it. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_negative_large_upper_t

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- Page 27 of P0069, the piece of the block of display 4.7 whose Mobius variable `d`
lies in one dyadic range `d ~ D`, `D = γ 2^(-j)`, `γ = x^(ε/12)`, the `w` of the paper being
`exp ((log x)^(9/10))` as in `section4Block`. For `1 ≤ d ≤ γ` the condition
`⌊logb 2 (γ / d)⌋₊ = j` says exactly `γ 2^(-j-1) < d ≤ γ 2^(-j)`. Its Dirichlet polynomial is
the product `M1(s) N(s) L(s)` displayed on page 27, with the taper of `section4Block`. -/
noncomputable def upperTDyadicPiece (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (j : ℕ) :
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
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_rough_dyadic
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
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_conv_sum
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
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_block_eq
    (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (x : ℝ) (J : ℕ)
    (hJ : Real.logb 2 (x ^ (ε / 12)) < J) (k : ℕ) :
    section4Block ε m n a b x k =
      ∑ j ∈ Finset.range J, upperTDyadicPiece ε m n a b j x k := by
  simp only [section4Block, auxiliaryConvolution, upperTDyadicPiece, tapered]
  rw [← Finset.mul_sum]
  congr 1
  rw [show (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) =
      fun l => ∑ j ∈ Finset.range J,
        ∑ d ∈ (l.divisors.filter (fun d : ℕ =>
          d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
            (d : ℝ) ≤ x ^ (ε / 12))).filter
          (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j),
        (ArithmeticFunction.moebius d : ℝ) from
      funext fun l => leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_rough_dyadic
        l _ _ J hJ]
  exact leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_conv_sum _ _ _ _ _ _ _

/-- Glue, PROVED. The shell sum of a polynomial whose coefficients are a sum of `J` pieces
is at most `J` times a uniform bound for the shell sums of the pieces. -/
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_pieces_sum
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

private theorem dyadicRough_eq_divisor_filter_t305 {n : ℕ} (hn : n ≠ 0) (z γ : ℝ) (j : ℕ) :
    (∑ d ∈ (n.divisors.filter (fun d : ℕ => d ∣ Thm2.primorialBelow z ∧ (d : ℝ) ≤ γ)).filter
        (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j), (ArithmeticFunction.moebius d : ℝ)) =
      ∑ d ∈ ((Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)).filter
        (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j),
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hP : Thm2.primorialBelow z ≠ 0 := (primorial_squarefree z).ne_zero
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hn, hP, and_true]
  tauto

private theorem upperTDyadicPiece_eq_dyadic_sum_t305 {x : ℝ} (hx : 0 < x) (ε m n : ℝ)
    (a b : ℝ → ℕ → ℝ) (j : ℕ) {k : ℕ} (hk : k ≠ 0) :
    upperTDyadicPiece ε m n a b j x k =
      taper x k * ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
          (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
            (((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
              (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))).filter
              (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j))),
        a x p.1 * b x p.2.1 * (ArithmeticFunction.moebius p.2.2 : ℝ) *
          (if p.1 * p.2.1 * p.2.2 ∣ k then 1 else 0) := by
  have hM0 : (0 : ℝ) ≤ x ^ m := Real.rpow_nonneg hx.le _
  have hN0 : (0 : ℝ) ≤ x ^ n := Real.rpow_nonneg hx.le _
  unfold upperTDyadicPiece tapered
  dsimp only
  rw [finiteConvolution_eq_dyadic_sum hM0 hN0 (a x) (b x) _ hk]
  congr 1
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro n1 hn1
  by_cases hij : i * n1 ∣ k
  · have hl : k / (i * n1) ≠ 0 := by
      intro h0
      exact hk (by rw [← Nat.div_mul_cancel hij, h0, zero_mul])
    rw [if_pos hij, dyadicRough_eq_divisor_filter_t305 hl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have heq : d ∣ k / (i * n1) ↔ i * n1 * d ∣ k := Nat.dvd_div_iff_mul_dvd hij
    by_cases h : i * n1 * d ∣ k
    · rw [if_pos (heq.mpr h), if_pos h]; ring
    · rw [if_neg (mt heq.mp h), if_neg h]; ring
  · rw [if_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hnd : ¬ i * n1 * d ∣ k := fun h => hij ((dvd_mul_right (i * n1) d).trans h)
    simp [hnd]

private theorem upperTDyadicPiece_sum_reindex_t305
    {x : ℝ} (hx : 1 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (j : ℕ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
            (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
              (((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))).filter
                (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j))),
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q) *
              ((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-s)) *
            (∑ l ∈ Finset.Icc 1 ⌊2 * x⌋₊,
              χ (l : ZMod q) * (taper 1 (((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * l / x) : ℂ) *
                (l : ℂ) ^ (-s)) := by
  have hx0 : 0 < x := by linarith
  let S : Finset ℕ := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let J : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊
  let Z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ : ℝ := x ^ (ε / 12)
  let Dj : Finset ℕ := ((Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)).filter
    (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j)
  let Pset : Finset (ℕ × ℕ × ℕ) :=
    Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ Dj)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  have hexp : (∑ k ∈ S, (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = ∑ k ∈ S, ∑ p ∈ Pset,
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (if sp p ∣ k then (1 : ℂ) else 0) *
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : k ≠ 0 := by
      obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hk
      omega
    rw [upperTDyadicPiece_eq_dyadic_sum_t305 hx0 ε m n a b j hkpos]
    simp only [Z, γ, Dj, Pset, sp]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr (M := ℂ) rfl
    intro p _
    by_cases h : p.1 * p.2.1 * p.2.2 ∣ k
    · rw [if_pos h, if_pos h]; simp only [Complex.ofReal_one, mul_one]; ring
    · rw [if_neg h, if_neg h]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  set r : ℕ := sp p with hrdef
  have hr1 : 1 ≤ r := by
    dsimp only [r, sp]
    have h1 : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1; omega
    have h2 : 1 ≤ p.2.1 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1; omega
    have h3 : 1 ≤ p.2.2 := by
      have hd := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
      have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
      exact Nat.pos_of_mem_divisors hdP
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h3
  have hsp : sp p = r := hrdef.symm
  have hSf : (∑ k ∈ S,
        (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
          (if sp p ∣ k then (1 : ℂ) else 0) *
          (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
          ∑ k ∈ S.filter (fun k => r ∣ k),
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    rw [hsp, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : r ∣ k
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [hSf]
  have hJf : (∑ l ∈ J, χ (l : ZMod q) * (taper 1 ((r : ℝ) * l / x) : ℂ) * (l : ℂ) ^ (-s))
      = ∑ l ∈ J.filter (fun l => r * l ∈ S),
          χ (l : ZMod q) * (taper 1 ((r : ℝ) * l / x) : ℂ) * (l : ℂ) ^ (-s) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hlJ hlNot
    have hnotS : r * l ∉ S := fun h => hlNot (Finset.mem_filter.mpr ⟨hlJ, h⟩)
    have hz : taper 1 ((r : ℝ) * l / x) = 0 := by
      by_cases hhalf : (r * l : ℕ) ≤ ⌊x / 2⌋₊
      · apply taper1_zero_half_le
        have : ((r * l : ℕ) : ℝ) ≤ x / 2 :=
          (Nat.cast_le.mpr hhalf).trans (Nat.floor_le (by linarith))
        have he : (r : ℝ) * l / x = ((r * l : ℕ) : ℝ) / x := by push_cast; ring
        rw [he, div_le_iff₀ hx0]; linarith
      · apply taper1_zero_two_le
        have hgt : ⌊2 * x⌋₊ < r * l := by
          by_contra hle
          exact hnotS (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hhalf, le_of_not_gt hle⟩)
        have h2x : 2 * x ≤ ((r * l : ℕ) : ℝ) := by
          have h1 := Nat.lt_floor_add_one (2 * x)
          have h2 : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ ((r * l : ℕ) : ℝ) := by exact_mod_cast hgt
          push_cast at h2 ⊢; linarith
        have he : (r : ℝ) * l / x = ((r * l : ℕ) : ℝ) / x := by push_cast; ring
        rw [he, le_div_iff₀ hx0]; exact h2x
    rw [hz]; simp
  rw [hJf]
  have hbij : (∑ l ∈ J.filter (fun l => r * l ∈ S),
        χ (r : ZMod q) * (r : ℂ) ^ (-s) *
          (χ (l : ZMod q) * (taper 1 ((r : ℝ) * l / x) : ℂ) * (l : ℂ) ^ (-s)))
      = ∑ k ∈ S.filter (fun k => r ∣ k),
          (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    refine Finset.sum_bij (fun l _ => r * l) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2, dvd_mul_right r l⟩
    · intro l1 _ l2 _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) heq
    · intro k hk
      obtain ⟨hkS, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨l, rfl⟩ := hdvd
      have hl1 : 1 ≤ l := by
        obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hkS
        by_contra h0
        have : l = 0 := by omega
        rw [this, mul_zero] at h1; omega
      have hk4 : ((r * l : ℕ) : ℝ) ≤ 2 * x :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hkS).2).trans (Nat.floor_le (by positivity))
      have hl2 : l ≤ ⌊2 * x⌋₊ := by
        apply Nat.le_floor
        have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hlle : (l : ℝ) ≤ ((r * l : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
        linarith
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hl2⟩, hkS⟩, rfl⟩
    · intro l _
      have hχ : χ (((r * l : ℕ) : ZMod q)) = χ (r : ZMod q) * χ (l : ZMod q) := by
        rw [Nat.cast_mul]; exact map_mul χ _ _
      have hcp : (((r * l : ℕ) : ℂ)) ^ (-s) = ((r : ℂ) ^ (-s)) * ((l : ℂ) ^ (-s)) := by
        have hcast : ((r * l : ℕ) : ℂ) = ((r : ℝ) : ℂ) * ((l : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg l) (-s)]
        simp only [Complex.ofReal_natCast]
      have htap : (taper x ((r * l : ℕ) : ℝ) : ℂ) = (taper 1 ((r : ℝ) * l / x) : ℂ) := by
        rw [taper_eq_taper1 (x := x) (t := r * l)]; congr 1; push_cast; ring
      rw [htap, hχ, hcp]; ring
  rw [← hbij]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr (M := ℂ) rfl
  intro l _; ring

private theorem upperTDyadicPiece_sum_representation_t305
    {x : ℝ} (hx : 1 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (j : ℕ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s.re = 1 / 2) :
    (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ s)
      = LeanLab.BHP1997.Decomp530a.poleResidue χ *
          mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (x : ℂ) ^ (1 - s) *
            (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
                (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
                  (((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                    (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))).filter
                    (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j))),
              (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
                χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q)) *
                (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-1 : ℂ)))
        + (1 / (2 * Real.pi) : ℂ) *
            ∫ v : ℝ, mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * Complex.I) *
              (x : ℂ) ^ ((v : ℂ) * Complex.I) * χ.LFunction (s + (v : ℂ) * Complex.I) *
              (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
                (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
                  (((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                    (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))).filter
                    (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j))),
                (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
                  (χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q))) *
                  (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-(s + (v : ℂ) * Complex.I)))) := by
  have hx0 : 0 < x := by linarith
  have hdiv_eq : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ s) =
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [div_eq_mul_inv, Complex.cpow_neg]
  rw [hdiv_eq, upperTDyadicPiece_sum_reindex_t305 hx ε m n a b j q χ s]
  let Z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ : ℝ := x ^ (ε / 12)
  let Dj : Finset ℕ := ((Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)).filter
    (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j)
  let Pset : Finset (ℕ × ℕ × ℕ) :=
    Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ Dj)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let cc : ℕ × ℕ × ℕ → ℂ := fun p => (a x p.1 : ℂ) * (b x p.2.1 : ℂ) *
    (ArithmeticFunction.moebius p.2.2 : ℂ)
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let A : ℂ := LeanLab.BHP1997.Decomp530a.poleResidue χ
  let πc : ℂ := 1 / (2 * Real.pi)
  have hsp_pos : ∀ p ∈ Pset, 0 < sp p := by
    intro p hp
    have hp1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
    have hp2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
    have hp3 := Nat.pos_of_mem_divisors
      (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1).1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp3
  have hinner : ∀ p ∈ Pset,
      (∑ l ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          χ (l : ZMod q) * (taper 1 ((sp p : ℝ) * l / x) : ℂ) * (l : ℂ) ^ (-s))
      = A * W (1 - s) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) +
        πc * ∫ v : ℝ, W ((v : ℂ) * Complex.I) *
          ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
            χ.LFunction (s + (v : ℂ) * Complex.I) := by
    intro p hp
    have hr1 : 1 ≤ sp p := by have := hsp_pos p hp; omega
    have hr0 : 0 < (sp p : ℝ) := by exact_mod_cast hsp_pos p hp
    have hY : 0 < x / (sp p : ℝ) := div_pos hx0 hr0
    rw [taper1_sum_extend hx (sp p) hr1 q χ s]
    simpa only [A, W, πc] using smoothed_L_sum_identity q χ hY s hs
  have hpole : ∀ p ∈ Pset,
      ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
          (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s)))
        = (x : ℂ) ^ (1 - s) * (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))) := by
    intro p hp
    have hsp0r : (0 : ℝ) < sp p := by exact_mod_cast hsp_pos p hp
    have hsp0c : ((sp p : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (hsp_pos p hp))
    have hdiv := cpow_div_of_nonneg (a := x) (b := (sp p : ℝ)) hx0.le hsp0r (1 - s)
    rw [hdiv]
    have hcomb : (((sp p : ℕ) : ℂ) ^ (-(1 - s))) * (((sp p : ℕ) : ℂ) ^ (-s)) =
        ((sp p : ℕ) : ℂ) ^ (-1 : ℂ) := by
      rw [← Complex.cpow_add _ _ hsp0c]; congr 1; ring
    calc (x : ℂ) ^ (1 - s) * ((sp p : ℕ) : ℂ) ^ (-(1 - s)) *
          (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s))
        = (x : ℂ) ^ (1 - s) * (cc p * χ (sp p : ZMod q)) *
            ((((sp p : ℕ) : ℂ) ^ (-(1 - s))) * (((sp p : ℕ) : ℂ) ^ (-s))) := by ring
      _ = _ := by rw [hcomb]; ring
  have hint_eq :
      (∑ p ∈ Pset, (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
          ∫ v : ℝ, W ((v : ℂ) * Complex.I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
            χ.LFunction (s + (v : ℂ) * Complex.I))
      = ∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
          χ.LFunction (s + (v : ℂ) * Complex.I) *
          (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
            (((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * Complex.I)))) := by
    have hrew : ∀ p ∈ Pset,
        (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
          ∫ v : ℝ, W ((v : ℂ) * Complex.I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
            χ.LFunction (s + (v : ℂ) * Complex.I)
        = ∫ v : ℝ, (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
            (W ((v : ℂ) * Complex.I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
              χ.LFunction (s + (v : ℂ) * Complex.I)) := fun p _ =>
      (MeasureTheory.integral_const_mul _ _).symm
    rw [Finset.sum_congr rfl hrew]
    rw [← MeasureTheory.integral_finsetSum Pset (fun p hp =>
      (blockF_vertical_integrable q χ (div_pos hx0 (by exact_mod_cast hsp_pos p hp)) s hs).const_mul _)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hsp0r : (0 : ℝ) < sp p := by exact_mod_cast hsp_pos p hp
    have hsp0c : ((sp p : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (hsp_pos p hp))
    have hdiv := cpow_div_of_nonneg (a := x) (b := (sp p : ℝ)) hx0.le hsp0r ((v : ℂ) * Complex.I)
    have hcomb : (((sp p : ℕ) : ℂ) ^ (-s)) * (((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * Complex.I))) =
        ((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ hsp0c]; congr 1; ring
    rw [hdiv]
    calc (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
          (W ((v : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((v : ℂ) * Complex.I) * ((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * Complex.I))) *
            χ.LFunction (s + (v : ℂ) * Complex.I))
        = W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
            χ.LFunction (s + (v : ℂ) * Complex.I) *
            (cc p * χ (sp p : ZMod q) *
              ((((sp p : ℕ) : ℂ) ^ (-s)) * (((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * Complex.I))))) := by ring
      _ = _ := by rw [hcomb]
  calc (∑ p ∈ Pset,
      cc p * (χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
        (∑ l ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          χ (l : ZMod q) * (taper 1 ((sp p : ℝ) * l / x) : ℂ) * (l : ℂ) ^ (-s)))
      = ∑ p ∈ Pset,
          (A * W (1 - s) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
              (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) +
            πc * (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
              ∫ v : ℝ, W ((v : ℂ) * Complex.I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
                χ.LFunction (s + (v : ℂ) * Complex.I)) := by
        apply Finset.sum_congr rfl; intro p hp; rw [hinner p hp]; ring
      _ = A * W (1 - s) *
            (∑ p ∈ Pset, ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
              (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s)))) +
          πc * (∑ p ∈ Pset, (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
            ∫ v : ℝ, W ((v : ℂ) * Complex.I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) *
              χ.LFunction (s + (v : ℂ) * Complex.I)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro p _; ring
        · apply Finset.sum_congr rfl; intro p _; ring
      _ = A * W (1 - s) *
            (∑ p ∈ Pset, (x : ℂ) ^ (1 - s) *
              (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ)))) +
          πc * ∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
            χ.LFunction (s + (v : ℂ) * Complex.I) *
            (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
              (((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * Complex.I)))) := by
        rw [Finset.sum_congr rfl (fun p hp => hpole p hp), hint_eq]
      _ = A * W (1 - s) * (x : ℂ) ^ (1 - s) *
            (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))) +
          πc * ∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
            χ.LFunction (s + (v : ℂ) * Complex.I) *
            (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
              (((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * Complex.I)))) := by
        rw [← Finset.mul_sum]; ring

private theorem sep_card_Icc_le_t305 {R : ℝ} (hR : 1 ≤ R) {S : Finset ℝ}
    (hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ R)
    (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) :
    (S.card : ℝ) ≤ 2 * R := by
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋₊) (S : Set ℝ) := by
    intro t ht u hu hfl
    by_contra hne
    have h1 := hsep t ht u hu hne
    have ht0 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (hS t ht).1
    have ht1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hu0 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (hS u hu).1
    have hu1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    rw [hfl] at ht0 ht1
    have hlt : |t - u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : S.image (fun t : ℝ => ⌊t⌋₊) ⊆ Finset.range (⌊R⌋₊ + 1) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hS t ht).2))
  have hcard : S.card ≤ ⌊R⌋₊ + 1 := by
    calc S.card = (S.image (fun t : ℝ => ⌊t⌋₊)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊R⌋₊ + 1)).card := Finset.card_le_card hmaps
      _ = ⌊R⌋₊ + 1 := Finset.card_range _
  have hflR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hcardR : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private theorem sep_sum_inv_sq_le_t305 {lo T : ℝ} (hlo : 1 ≤ lo) {S : Finset ℝ}
    (hS : ∀ t ∈ S, lo ≤ t ∧ T / 2 ≤ t ∧ t ≤ T)
    (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) :
    (∑ t ∈ S, (1 : ℝ) / t ^ 2) ≤ 8 / lo := by
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hloT : lo ≤ T := (hS t₀ ht₀).1.trans (hS t₀ ht₀).2.2
    have hT1 : 1 ≤ T := hlo.trans hloT
    have hcard : (S.card : ℝ) ≤ 2 * T :=
      sep_card_Icc_le_t305 hT1 (fun t ht => ⟨by linarith [(hS t ht).1], (hS t ht).2.2⟩) hsep
    have hterm : ∀ t ∈ S, (1 : ℝ) / t ^ 2 ≤ 4 / T ^ 2 := by
      intro t ht
      have h1 : T / 2 ≤ t := (hS t ht).2.1
      have hTpos : 0 < T := by linarith
      have htpos : 0 < t := by linarith [(hS t ht).1]
      rw [div_le_div_iff₀ (pow_pos htpos 2) (pow_pos hTpos 2)]
      nlinarith
    calc (∑ t ∈ S, (1 : ℝ) / t ^ 2)
        ≤ ∑ _t ∈ S, (4 : ℝ) / T ^ 2 := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (4 / T ^ 2) := by simp
      _ ≤ (2 * T) * (4 / T ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 / T := by field_simp [show T ≠ 0 by linarith]; ring
      _ ≤ 8 / lo := div_le_div_of_nonneg_left (by norm_num) (by linarith) hloT
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private theorem sum_inv_mul_succ_eq_t305 (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hmem, ih]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

private theorem sep_sum_inv_one_add_sq_le_t305 (S : Finset ℝ)
    (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) (u : ℝ) :
    (∑ t ∈ S, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ 6 := by
  have hinj : Set.InjOn (fun t : ℝ => ⌊u + t⌋) (S : Set ℝ) := by
    intro t ht v hv hfl
    by_contra hne
    have h1 := hsep t ht v hv hne
    have ht0 : (⌊u + t⌋ : ℝ) ≤ u + t := Int.floor_le (u + t)
    have ht1 : u + t < (⌊u + t⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + t)
    have hv0 : (⌊u + v⌋ : ℝ) ≤ u + v := Int.floor_le (u + v)
    have hv1 : u + v < (⌊u + v⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + v)
    rw [hfl] at ht0 ht1
    have hlt : |t - v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  let S0 := S.filter (fun t => ⌊u + t⌋ = 0)
  let Sm1 := S.filter (fun t => ⌊u + t⌋ = -1)
  let Spos := S.filter (fun t => 1 ≤ ⌊u + t⌋)
  let Sneg := S.filter (fun t => ⌊u + t⌋ ≤ -2)
  have hpart : (∑ t ∈ S, (1 : ℝ) / (1 + (u + t) ^ 2)) =
      (∑ t ∈ S0, (1 : ℝ) / (1 + (u + t) ^ 2)) +
      (∑ t ∈ Sm1, (1 : ℝ) / (1 + (u + t) ^ 2)) +
      (∑ t ∈ Spos, (1 : ℝ) / (1 + (u + t) ^ 2)) +
      (∑ t ∈ Sneg, (1 : ℝ) / (1 + (u + t) ^ 2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun t => ⌊u + t⌋ = 0)
      (fun t => (1 : ℝ) / (1 + (u + t) ^ 2))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun t => ¬⌊u + t⌋ = 0))
      (fun t => ⌊u + t⌋ = -1) (fun t => (1 : ℝ) / (1 + (u + t) ^ 2))).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not
      ((S.filter (fun t => ¬⌊u + t⌋ = 0)).filter (fun t => ¬⌊u + t⌋ = -1))
      (fun t => 1 ≤ ⌊u + t⌋) (fun t => (1 : ℝ) / (1 + (u + t) ^ 2))).symm
    have hSm1 : (S.filter (fun t => ¬⌊u + t⌋ = 0)).filter (fun t => ⌊u + t⌋ = -1) = Sm1 := by
      ext t; simp only [Sm1, Finset.mem_filter]; omega
    have hSpos : ((S.filter (fun t => ¬⌊u + t⌋ = 0)).filter (fun t => ¬⌊u + t⌋ = -1)).filter
        (fun t => 1 ≤ ⌊u + t⌋) = Spos := by
      ext t; simp only [Spos, Finset.mem_filter]; omega
    have hSneg : ((S.filter (fun t => ¬⌊u + t⌋ = 0)).filter (fun t => ¬⌊u + t⌋ = -1)).filter
        (fun t => ¬1 ≤ ⌊u + t⌋) = Sneg := by
      ext t; simp only [Sneg, Finset.mem_filter]; omega
    rw [hSm1] at h2; rw [hSpos, hSneg] at h3
    linarith
  have hle1 : ∀ t : ℝ, (1 : ℝ) / (1 + (u + t) ^ 2) ≤ 1 := fun t => by
    rw [div_le_one (by positivity)]; nlinarith
  have hS0 : (∑ t ∈ S0, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ 1 := by
    have hcard : S0.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
      hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    calc (∑ t ∈ S0, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ ∑ _t ∈ S0, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hle1 t)
      _ = (S0.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hSm1 : (∑ t ∈ Sm1, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ 1 := by
    have hcard : Sm1.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
      hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    calc (∑ t ∈ Sm1, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ ∑ _t ∈ Sm1, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hle1 t)
      _ = (Sm1.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hnat_bound : ∀ (n : ℕ) (y : ℝ), 1 ≤ n → (n : ℝ) ≤ |y| →
      (1 : ℝ) / (1 + y ^ 2) ≤ 2 * ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
    intro n y hn hy
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (n : ℝ) ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hy 2
      rwa [sq_abs] at this
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hSpos : (∑ t ∈ Spos, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ 2 := by
    let f : ℝ → ℕ := fun t => ⌊u + t⌋.toNat
    have hfinj : Set.InjOn f (Spos : Set ℝ) := by
      intro a ha b hb hab
      have ha1 : 1 ≤ ⌊u + a⌋ := (Finset.mem_filter.mp ha).2
      have hb1 : 1 ≤ ⌊u + b⌋ := (Finset.mem_filter.mp hb).2
      apply hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      omega
    have hN : ∃ N : ℕ, Spos.image f ⊆ Finset.Icc 1 N := by
      refine ⟨(Spos.image f).sup id, ?_⟩
      intro n hn
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      have ht1 : 1 ≤ ⌊u + t⌋ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := id) hn⟩
    obtain ⟨N, hNsub⟩ := hN
    calc (∑ t ∈ Spos, (1 : ℝ) / (1 + (u + t) ^ 2))
        ≤ ∑ t ∈ Spos, 2 * ((1 : ℝ) / ((f t : ℝ) * ((f t : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht1 : 1 ≤ ⌊u + t⌋ := (Finset.mem_filter.mp ht).2
          have hft1 : 1 ≤ f t := by omega
          have hftle : (f t : ℝ) ≤ |u + t| := by
            have hfl : (⌊u + t⌋ : ℝ) ≤ u + t := Int.floor_le (u + t)
            have hcast : (f t : ℝ) = (⌊u + t⌋ : ℝ) := by
              have : (f t : ℤ) = ⌊u + t⌋ := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            rw [hcast, abs_of_nonneg (by linarith [show (1 : ℝ) ≤ (⌊u + t⌋ : ℝ) by exact_mod_cast ht1])]
            exact hfl
          exact hnat_bound (f t) (u + t) hft1 hftle
      _ = 2 * ∑ t ∈ Spos, (1 : ℝ) / ((f t : ℝ) * ((f t : ℝ) + 1)) := by rw [← Finset.mul_sum]
      _ = 2 * ∑ n ∈ Spos.image f, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
          rw [Finset.sum_image (fun a ha b hb h => hfinj ha hb h)]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _ => by positivity)
      _ = 2 * (1 - 1 / ((N : ℝ) + 1)) := by rw [sum_inv_mul_succ_eq_t305 N]
      _ ≤ 2 := by have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity; linarith
  have hSneg : (∑ t ∈ Sneg, (1 : ℝ) / (1 + (u + t) ^ 2)) ≤ 2 := by
    let g : ℝ → ℕ := fun t => (-1 - ⌊u + t⌋).toNat
    have hginj : Set.InjOn g (Sneg : Set ℝ) := by
      intro a ha b hb hab
      have ha2 : ⌊u + a⌋ ≤ -2 := (Finset.mem_filter.mp ha).2
      have hb2 : ⌊u + b⌋ ≤ -2 := (Finset.mem_filter.mp hb).2
      apply hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      omega
    have hN : ∃ N : ℕ, Sneg.image g ⊆ Finset.Icc 1 N := by
      refine ⟨(Sneg.image g).sup id, ?_⟩
      intro n hn
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
      have ht2 : ⌊u + t⌋ ≤ -2 := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := id) hn⟩
    obtain ⟨N, hNsub⟩ := hN
    calc (∑ t ∈ Sneg, (1 : ℝ) / (1 + (u + t) ^ 2))
        ≤ ∑ t ∈ Sneg, 2 * ((1 : ℝ) / ((g t : ℝ) * ((g t : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro t ht
          have ht2 : ⌊u + t⌋ ≤ -2 := (Finset.mem_filter.mp ht).2
          have hgt1 : 1 ≤ g t := by omega
          have hgtle : (g t : ℝ) ≤ |u + t| := by
            have hfl : u + t < (⌊u + t⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + t)
            have hcast : (g t : ℝ) = (-1 - ⌊u + t⌋ : ℝ) := by
              have : (g t : ℤ) = -1 - ⌊u + t⌋ := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            have hle0 : u + t ≤ 0 := by
              have : (⌊u + t⌋ : ℝ) ≤ -2 := by exact_mod_cast ht2
              linarith
            rw [hcast, abs_of_nonpos hle0]
            linarith
          exact hnat_bound (g t) (u + t) hgt1 hgtle
      _ = 2 * ∑ t ∈ Sneg, (1 : ℝ) / ((g t : ℝ) * ((g t : ℝ) + 1)) := by rw [← Finset.mul_sum]
      _ = 2 * ∑ n ∈ Sneg.image g, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
          rw [Finset.sum_image (fun a ha b hb h => hginj ha hb h)]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _ => by positivity)
      _ = 2 * (1 - 1 / ((N : ℝ) + 1)) := by rw [sum_inv_mul_succ_eq_t305 N]
      _ ≤ 2 := by have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity; linarith
  linarith

private theorem integrableOn_tail_rpow_neg_five_halves_t305 {R : ℝ} (hR : 1 ≤ R) :
    MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(5 / 2 : ℝ))) (Set.Icc (-R) R)ᶜ := by
  have hcont : ContinuousOn (fun u : ℝ => |u| ^ (-(5 / 2 : ℝ))) (Set.Icc (-R) R)ᶜ := by
    apply ContinuousOn.rpow_const continuous_abs.continuousOn
    intro u hu
    left
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · exact abs_ne_zero.mpr (by linarith)
    · exact abs_ne_zero.mpr (by linarith)
  refine ((integrable_one_add_abs_rpow.integrableOn (s := (Set.Icc (-R) R)ᶜ)).const_mul 4).mono'
    (hcont.aestronglyMeasurable measurableSet_Icc.compl) ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc.compl] with u hu
  rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hu
  have hu1 : 1 ≤ |u| := by
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  have h1 : |u| ^ (-(5 / 2 : ℝ)) ≤ |u| ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have h2 : (1 + |u|) ^ (-(3 / 2 : ℝ)) ≥ (2 * |u|) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h3 : (2 * |u|) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * |u| ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by norm_num) (abs_nonneg u)
  have h4 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h22 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    linarith
  have h5 : (1 / 4 : ℝ) * |u| ^ (-(3 / 2 : ℝ)) ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
    calc (1 / 4 : ℝ) * |u| ^ (-(3 / 2 : ℝ))
        ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * |u| ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (abs_nonneg u) _)
      _ = (2 * |u|) ^ (-(3 / 2 : ℝ)) := h3.symm
      _ ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) := h2
  linarith

private theorem integral_tail_rpow_neg_five_halves_t305 {R : ℝ} (hR : 1 ≤ R) :
    (∫ u in (Set.Icc (-R) R)ᶜ, |u| ^ (-(5 / 2 : ℝ))) ≤ 4 * R ^ (-(3 / 2 : ℝ)) := by
  have hIoi_eq : (∫ u in Set.Ioi R, |u| ^ (-(5 / 2 : ℝ))) = (2 / 3 : ℝ) * R ^ (-(3 / 2 : ℝ)) := by
    have hcongr : (∫ u in Set.Ioi R, |u| ^ (-(5 / 2 : ℝ))) =
        ∫ u in Set.Ioi R, u ^ (-(5 / 2 : ℝ)) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      rw [abs_of_pos (lt_trans (by linarith : (0 : ℝ) < R) hu)]
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    have hexp : (-(5 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) := by ring
    rw [hexp]; ring
  have hIic_eq : (∫ u in Set.Iic (-R), |u| ^ (-(5 / 2 : ℝ))) =
      ∫ u in Set.Ioi R, |u| ^ (-(5 / 2 : ℝ)) := by
    have h := integral_comp_neg_Ioi R (fun u : ℝ => |u| ^ (-(5 / 2 : ℝ)))
    simpa only [abs_neg] using h.symm
  have hIio_eq : (∫ u in Set.Iio (-R), |u| ^ (-(5 / 2 : ℝ))) =
      ∫ u in Set.Ioi R, |u| ^ (-(5 / 2 : ℝ)) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, hIic_eq]
  have hcompl : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext u; simp [Set.mem_Icc, not_and_or, lt_iff_not_ge]
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) := Set.disjoint_left.mpr (fun u h1 h2 => by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith)
  have hIoi_int : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(5 / 2 : ℝ))) (Set.Ioi R) :=
    (integrableOn_tail_rpow_neg_five_halves_t305 hR).mono_set (by rw [hcompl]; exact Set.subset_union_right)
  have hIio_int : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-(5 / 2 : ℝ))) (Set.Iio (-R)) :=
    (integrableOn_tail_rpow_neg_five_halves_t305 hR).mono_set (by rw [hcompl]; exact Set.subset_union_left)
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int,
    hIio_eq, hIoi_eq]
  have hnn : 0 ≤ R ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  linarith

/-- LEAF: Lemma 10 applied to one dyadic piece `M1(s) N(s) L(s)` of the block, P0069 page 27,
"apply Lemma 10 and 11 to" the product with `M1` carrying `d ~ D`, `D = γ 2^(-j)`; "in each
case M1 has length MD ≤ M x^(ε/12) so (3.38) or (3.39) holds", here display 4.8 giving
the grouping 3.38, see `Lemma11_12.lemma12_338`; Lemma 10, page 23,
with 3.37, gives the bound 3.9 of page 12. For every `j`, every `T` and every finite one
separated set `S` of heights in the range and in `[T/2, T]`, the sum over `S` of the norms of
the piece polynomial over the whole block from x/2 to 2x at `1/2 - i t` is `O (x^(1/2) (log x)^(-A))`,
uniformly in `j`. Smaller than the parent shell leaf: one dyadic range of `d` only, the sum
over `D` being proved glue. Not vacuous: met by the zero family.
Class: HARD -/
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_dyadic_piece
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ j : ℕ, ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, x ^ ((0.45 - 2 * ε / 3) / 2) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  let _ := h4
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro ε hε hε20 m n hm hn hlg a b ha hb A hA
  have hm55 : m ≤ 0.55 := by
    have := le_max_right (0.45 : ℝ) m
    have := le_max_left (0.225 : ℝ) n
    linarith
  have hn325 : n ≤ 0.325 := by
    have := le_max_left (0.45 : ℝ) m
    have := le_max_right (0.225 : ℝ) n
    linarith
  have hmn : m + n ≤ 0.775 := by
    have := le_max_right (0.45 : ℝ) m
    have := le_max_right (0.225 : ℝ) n
    linarith
  obtain ⟨CW, hCW0, hCW⟩ := taper1_mellin_bound_strip
  obtain ⟨CD, hCD0, hCD⟩ := taper1_mellin_decay3
  obtain ⟨B4, C4, hB40, hC40, h4mom⟩ := single_chi_fourth_moment
  obtain ⟨CL, hCLpos, hCL⟩ := LFunction_half_bound
  let kB : ℕ := ⌈2 * B⌉₊
  let e : ℕ := 2 ^ kB
  let K : ℕ := 2 ^ (2 * kB + 4) + 5
  let Npow : ℝ := 2 * (K : ℝ) + B4 / 4 + A + 2
  let Cbig : ℝ := (10 : ℝ) ^ (2 * K) *
    (8 * CW + 24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) + 256 * CD * CL) + 1
  have hCbig_pos : 0 < Cbig := by
    dsimp only [Cbig]
    have h1 : 0 ≤ 8 * CW := by positivity
    have h2 : 0 ≤ 24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) := by positivity
    have h3 : 0 ≤ 256 * CD * CL := by positivity
    positivity
  have hEv1 : ∀ᶠ x : ℝ in atTop,
      Cbig * (1 + Real.log x) ^ (Npow + A) ≤ x ^ (ε / 8 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * (Npow + A))
      (by positivity : (0 : ℝ) < ε / 8)).bound (div_pos one_pos hCbig_pos)
    filter_upwards [h, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx2
    have hl2 : 2 ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos 2) hx2
      rwa [Real.log_exp] at h'
    have hl0 : 0 ≤ Real.log x := by linarith
    have h1 : Real.log x ^ (2 * (Npow + A)) ≤ (1 / Cbig) * x ^ (ε / 8 : ℝ) := by
      have h' := hx
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h'
    have hbase : 1 + Real.log x ≤ (Real.log x) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have h2 : (1 + Real.log x) ^ (Npow + A) ≤ ((Real.log x) ^ (2 : ℝ)) ^ (Npow + A) :=
      Real.rpow_le_rpow (by positivity) hbase (by dsimp only [Npow]; positivity)
    rw [← Real.rpow_mul hl0] at h2
    have h3 : (1 + Real.log x) ^ (Npow + A) ≤ (1 / Cbig) * x ^ (ε / 8 : ℝ) := h2.trans h1
    have h4' := mul_le_mul_of_nonneg_left h3 hCbig_pos.le
    calc Cbig * (1 + Real.log x) ^ (Npow + A)
        ≤ Cbig * ((1 / Cbig) * x ^ (ε / 8 : ℝ)) := h4'
      _ = x ^ (ε / 8 : ℝ) := by field_simp [hCbig_pos.ne']
  have hEvQ : ∀ᶠ x : ℝ in atTop, Real.log x ^ A ≤ x := by
    have h := (isLittleO_log_rpow_rpow_atTop A zero_lt_one).bound zero_lt_one
    filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with x hx hx1
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx1
    have hl1 : 1 ≤ Real.log x := by
      have h' := Real.log_le_log (Real.exp_pos 1) hx1
      rwa [Real.log_exp] at h'
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _),
      abs_of_nonneg hx0.le] using hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hEv1.and (hEvQ.and (eventually_ge_atTop (64 : ℝ))))
  refine ⟨1, X, ?_⟩
  intro x hx q hq hqlog χ j T S hS hsep
  obtain ⟨hxpow, hqlog_le_x, hx64⟩ := hX x hx
  haveI : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  let L : ℝ := Real.log x
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ x))
    rwa [Real.log_exp] at h
  have hL0 : 0 ≤ L := by linarith
  have hq_le_x : (q : ℝ) ≤ x := hqlog.trans hqlog_le_x
  let lo : ℝ := x ^ ((0.45 - 2 * ε / 3) / 2)
  let hi : ℝ := x ^ (0.45 - 2 * ε / 3)
  let M : ℝ := x ^ m
  let N : ℝ := x ^ n
  let G : ℝ := x ^ (ε / 12)
  let Z : ℝ := Real.exp (L ^ (9 / 10 : ℝ))
  let D : Finset ℕ := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ G)
  let Dj : Finset ℕ := D.filter (fun d : ℕ => ⌊Real.logb 2 (G / d)⌋₊ = j)
  let Mset : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  let Nset : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
  let Pset : Finset (ℕ × ℕ × ℕ) := Mset ×ˢ (Nset ×ˢ Dj)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let cc : ℕ × ℕ × ℕ → ℂ := fun p => (a x p.1 : ℂ) * (b x p.2.1 : ℂ) *
    (ArithmeticFunction.moebius p.2.2 : ℂ)
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let Pfun : ℂ → ℂ := fun u => ∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-u))
  let Ac : ℕ → ℂ := fun m1 => (a x m1 : ℂ)
  let Bc : ℕ → ℂ := fun n1 => (b x n1 : ℂ)
  let μm : ℕ → ℂ := fun d => (ArithmeticFunction.moebius d : ℂ)
  let Mfun : ℂ → ℂ := fun u => ∑ m1 ∈ Mset, ∑ d ∈ Dj, Ac m1 * μm d * χ ((m1 * d : ℕ) : ZMod q) *
    (((m1 * d : ℕ) : ℂ) ^ (-u))
  let Nfun : ℂ → ℂ := fun u => ∑ n1 ∈ Nset, Bc n1 * χ ((n1 : ℕ) : ZMod q) * ((n1 : ℂ) ^ (-u))
  have hM1 : 1 ≤ M := Real.one_le_rpow hx1 hm
  have hMx : M ≤ x := by
    simpa only [M, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (show m ≤ 1 by linarith)
  have hN1 : 1 ≤ N := Real.one_le_rpow hx1 hn
  have hNx : N ≤ x := by
    simpa only [N, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (show n ≤ 1 by linarith)
  have hG1 : 1 ≤ G := Real.one_le_rpow hx1 (by positivity)
  have hGx : G ≤ x := by
    simpa only [G, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (show ε / 12 ≤ 1 by linarith)
  have hlo1 : 1 ≤ lo := Real.one_le_rpow hx1 (by linarith)
  have hhi1 : 1 ≤ hi := Real.one_le_rpow hx1 (by linarith)
  have hhi_xhalf : hi ≤ x / 2 := by
    have hle : hi ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 0.45 - 2 * ε / 3 ≤ 1 / 2)
    have hsqrt : x ^ (1 / 2 : ℝ) ≤ x / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; constructor <;> nlinarith
    exact hle.trans hsqrt
  let Bbase : ℝ := 10 * (1 + L)
  have hBbase1 : 1 ≤ Bbase := by dsimp only [Bbase]; nlinarith
  have hfloor_log : ∀ Y : ℝ, 1 ≤ Y → Y ≤ x → 1 + Real.log (⌊2 * Y⌋₊ : ℝ) ≤ Bbase := by
    intro Y hY1 hYx
    have hYpos : (0 : ℝ) < (⌊2 * Y⌋₊ : ℝ) := by
      have : 1 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      exact_mod_cast (by omega : 0 < ⌊2 * Y⌋₊)
    have hle : (⌊2 * Y⌋₊ : ℝ) ≤ x ^ 2 := by
      calc (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
        _ ≤ 2 * x := by nlinarith
        _ ≤ x ^ 2 := by nlinarith
    have hl : Real.log (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Real.log x := by
      calc _ ≤ Real.log (x ^ 2) := Real.log_le_log hYpos hle
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    dsimp only [Bbase, L]; linarith
  have hτ_le : ∀ k : ℕ, 1 ≤ k → ((k.divisors.card : ℕ) : ℝ) ^ B ≤
      ((k.divisors.card : ℕ) : ℝ) ^ kB := by
    intro k hk
    have hτ1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
      have : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hBkB : B ≤ (kB : ℝ) := le_trans (by linarith) (Nat.le_ceil (2 * B))
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hτ1 hBkB
  have hMpos : ∀ m1 ∈ Mset, 0 < m1 := fun m1 hm1 => by
    have := (Finset.mem_Ioc.mp hm1).1; omega
  have hNpos : ∀ n1 ∈ Nset, 0 < n1 := fun n1 hn1 => by
    have := (Finset.mem_Ioc.mp hn1).1; omega
  have hDpos : ∀ d ∈ Dj, 0 < d := fun d hd =>
    Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
  have hMsub : ∀ m1 ∈ Mset, m1 ∈ Finset.Icc 1 ⌊2 * M⌋₊ := fun m1 hm1 =>
    Finset.mem_Icc.mpr ⟨hMpos m1 hm1, (Finset.mem_Ioc.mp hm1).2⟩
  have hNsub : ∀ n1 ∈ Nset, n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊ := fun n1 hn1 =>
    Finset.mem_Icc.mpr ⟨hNpos n1 hn1, (Finset.mem_Ioc.mp hn1).2⟩
  have hDsub : ∀ d ∈ Dj, d ∈ Finset.Icc 1 ⌊G⌋₊ := fun d hd =>
    Finset.mem_Icc.mpr ⟨hDpos d hd, Nat.le_floor (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2⟩
  have hDsum : (∑ d ∈ Dj, (1 : ℝ) / (d : ℝ)) ≤ Bbase := by
    have hsubD : Dj ⊆ Finset.Icc 1 ⌊G⌋₊ := fun d hd => hDsub d hd
    have hharm : (∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ)) ≤ 1 + L := by
      have h0 := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_zero_le ⌊G⌋₊
      have heq : LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 0 ⌊G⌋₊ =
          ∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ) := by
        simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      rw [heq] at h0
      have hGpos : (0 : ℝ) < (⌊G⌋₊ : ℝ) := by
        have : 1 ≤ ⌊G⌋₊ := Nat.le_floor (by simpa using hG1)
        exact_mod_cast (by omega : 0 < ⌊G⌋₊)
      have hlog : Real.log (⌊G⌋₊ : ℝ) ≤ L :=
        Real.log_le_log hGpos ((Nat.floor_le (by positivity)).trans hGx)
      linarith
    calc (∑ d ∈ Dj, (1 : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 ⌊G⌋₊, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubD (fun _ _ _ => by positivity)
      _ ≤ 1 + L := hharm
      _ ≤ Bbase := by dsimp only [Bbase]; nlinarith
  have hMsum : (∑ m1 ∈ Mset, |a x m1| / (m1 : ℝ)) ≤ Bbase ^ e := by
    have hsub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m1 hm1 => hMsub m1 hm1
    have hlogM := hfloor_log M hM1 hMx
    calc (∑ m1 ∈ Mset, |a x m1| / (m1 : ℝ))
        ≤ ∑ m1 ∈ Mset, ((m1.divisors.card : ℝ) ^ kB) / (m1 : ℝ) := by
          apply Finset.sum_le_sum; intro m1 hm1
          exact div_le_div_of_nonneg_right ((ha x m1).trans (hτ_le m1 (hMpos m1 hm1))) (Nat.cast_nonneg _)
      _ ≤ ∑ m1 ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m1.divisors.card : ℝ) ^ kB) / (m1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment kB ⌊2 * M⌋₊ := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (⌊2 * M⌋₊ : ℝ)) ^ e :=
          LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le kB ⌊2 * M⌋₊
      _ ≤ Bbase ^ e := by
          have h1 : (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) := by
            have : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by push_cast; linarith)
            exact_mod_cast this
          exact pow_le_pow_left₀ (by linarith [Real.log_nonneg h1]) hlogM e
  have hNsum : (∑ n1 ∈ Nset, |b x n1| / (n1 : ℝ)) ≤ Bbase ^ e := by
    have hsub : Nset ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n1 hn1 => hNsub n1 hn1
    have hlogN := hfloor_log N hN1 hNx
    calc (∑ n1 ∈ Nset, |b x n1| / (n1 : ℝ))
        ≤ ∑ n1 ∈ Nset, ((n1.divisors.card : ℝ) ^ kB) / (n1 : ℝ) := by
          apply Finset.sum_le_sum; intro n1 hn1
          exact div_le_div_of_nonneg_right ((hb x n1).trans (hτ_le n1 (hNpos n1 hn1))) (Nat.cast_nonneg _)
      _ ≤ ∑ n1 ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n1.divisors.card : ℝ) ^ kB) / (n1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment kB ⌊2 * N⌋₊ := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (⌊2 * N⌋₊ : ℝ)) ^ e :=
          LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le kB ⌊2 * N⌋₊
      _ ≤ Bbase ^ e := by
          have h1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by
            have : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by push_cast; linarith)
            exact_mod_cast this
          exact pow_le_pow_left₀ (by linarith [Real.log_nonneg h1]) hlogN e
  have hPset_l1 : (∑ p ∈ Pset, ‖cc p‖ / (sp p : ℝ)) ≤ Bbase ^ (2 * e + 1) := by
    have hterm : ∀ p ∈ Pset, ‖cc p‖ / (sp p : ℝ) ≤
        (|a x p.1| / (p.1 : ℝ)) * ((|b x p.2.1| / (p.2.1 : ℝ)) * ((1 : ℝ) / (p.2.2 : ℝ))) := by
      intro p _
      have hμ : ‖(ArithmeticFunction.moebius p.2.2 : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2.2)
      have hcc : ‖cc p‖ ≤ |a x p.1| * |b x p.2.1| := by
        dsimp only [cc]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |a x p.1| * |b x p.2.1| * ‖(ArithmeticFunction.moebius p.2.2 : ℂ)‖
            ≤ |a x p.1| * |b x p.2.1| * 1 := by gcongr
          _ = |a x p.1| * |b x p.2.1| := mul_one _
      have hsp_eq : (sp p : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by
        dsimp only [sp]; push_cast; ring
      rw [hsp_eq]
      calc ‖cc p‖ / ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ))
          ≤ (|a x p.1| * |b x p.2.1|) / ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ)) :=
            div_le_div_of_nonneg_right hcc (by positivity)
        _ = (|a x p.1| / (p.1 : ℝ)) * ((|b x p.2.1| / (p.2.1 : ℝ)) * ((1 : ℝ) / (p.2.2 : ℝ))) := by
            ring
    calc (∑ p ∈ Pset, ‖cc p‖ / (sp p : ℝ))
        ≤ ∑ p ∈ Pset, (|a x p.1| / (p.1 : ℝ)) * ((|b x p.2.1| / (p.2.1 : ℝ)) * ((1 : ℝ) / (p.2.2 : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ m1 ∈ Mset, |a x m1| / (m1 : ℝ)) *
          ((∑ n1 ∈ Nset, |b x n1| / (n1 : ℝ)) * (∑ d ∈ Dj, (1 : ℝ) / (d : ℝ))) := by
          dsimp only [Pset]
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ Bbase ^ e * (Bbase ^ e * Bbase) := by
          gcongr
      _ = Bbase ^ (2 * e + 1) := by
          rw [show 2 * e + 1 = e + (e + 1) by ring, pow_add, pow_add, pow_one]
  have h2e1K : 2 * e + 1 ≤ K := by
    dsimp only [e, K]
    have h2 : 2 * 2 ^ kB = 2 ^ (kB + 1) := by rw [pow_succ]; ring
    have h3 : 2 ^ (kB + 1) ≤ 2 ^ (2 * kB + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hPset_l1_K : (∑ p ∈ Pset, ‖cc p‖ / (sp p : ℝ)) ≤ Bbase ^ K :=
    hPset_l1.trans (pow_le_pow_right₀ hBbase1 h2e1K)
  have hPfun_sup : ∀ u : ℝ, ‖Pfun (Thm4.half u)‖ ≤ 2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K := by
    intro u
    have hterm : ∀ p ∈ Pset, ‖cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-Thm4.half u))‖ ≤
        2 * (M * N * G) ^ (1 / 2 : ℝ) * (‖cc p‖ / (sp p : ℝ)) := by
      intro p hp
      have hp1 := (Finset.mem_product.mp hp).1
      have hp2 := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
      have hp3 := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
      have hsp_pos : 0 < sp p := Nat.mul_pos (Nat.mul_pos (hMpos _ hp1) (hNpos _ hp2)) (hDpos _ hp3)
      have hspR_pos : (0 : ℝ) < (sp p : ℝ) := by exact_mod_cast hsp_pos
      have hsp_le : (sp p : ℝ) ≤ 4 * (M * N * G) := by
        have h1 : (p.1 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp1).2).trans (Nat.floor_le (by positivity))
        have h2 : (p.2.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp2).2).trans (Nat.floor_le (by positivity))
        have h3 : (p.2.2 : ℝ) ≤ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hp3).1).2
        have heq : (sp p : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by dsimp only [sp]; push_cast; ring
        rw [heq]
        have h12 : (p.1 : ℝ) * (p.2.1 : ℝ) ≤ (2 * M) * (2 * N) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        have h123 : ((p.1 : ℝ) * (p.2.1 : ℝ)) * (p.2.2 : ℝ) ≤ ((2 * M) * (2 * N)) * G :=
          mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)
        linarith
      have hsp_sqrt : (sp p : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (M * N * G) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow hspR_pos.le hsp_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity)] at h
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rwa [h4] at h
      have hpow : ‖((sp p : ℂ) ^ (-Thm4.half u))‖ = (sp p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hspR_pos]
        congr 1; simp [Thm4.half]
      have hpow_eq : (sp p : ℝ) ^ (-(1 / 2 : ℝ)) = (sp p : ℝ) ^ (1 / 2 : ℝ) / (sp p : ℝ) := by
        rw [eq_div_iff hspR_pos.ne', ← Real.rpow_add_one hspR_pos.ne']; congr 1; norm_num
      rw [norm_mul, norm_mul, hpow, hpow_eq]
      have hχ1 := DirichletCharacter.norm_le_one χ (sp p : ZMod q)
      calc ‖cc p‖ * ‖χ (sp p : ZMod q)‖ * ((sp p : ℝ) ^ (1 / 2 : ℝ) / (sp p : ℝ))
          ≤ ‖cc p‖ * 1 * ((2 * (M * N * G) ^ (1 / 2 : ℝ)) / (sp p : ℝ)) := by gcongr
        _ = 2 * (M * N * G) ^ (1 / 2 : ℝ) * (‖cc p‖ / (sp p : ℝ)) := by ring
    calc ‖Pfun (Thm4.half u)‖
        ≤ ∑ p ∈ Pset, ‖cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-Thm4.half u))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pset, 2 * (M * N * G) ^ (1 / 2 : ℝ) * (‖cc p‖ / (sp p : ℝ)) := Finset.sum_le_sum hterm
      _ = 2 * (M * N * G) ^ (1 / 2 : ℝ) * ∑ p ∈ Pset, ‖cc p‖ / (sp p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K :=
          mul_le_mul_of_nonneg_left hPset_l1_K (by positivity)
  -- Representation and shift for each t ∈ S
  have hrep_t : ∀ t ∈ S,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ ≤
      CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (1 / t ^ 2) +
        (1 / (2 * Real.pi)) * ∫ u : ℝ,
          ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖ := by
    intro t ht
    have hsre : (Thm4.half (-t)).re = 1 / 2 := by simp [Thm4.half]
    have hrep := upperTDyadicPiece_sum_representation_t305 (by linarith : 1 < x) ε m n a b j q χ
      (Thm4.half (-t)) hsre
    have ht1 : 1 ≤ t := hlo1.trans (hS t ht).1
    -- pole norm bound
    have hpole_le : ‖LeanLab.BHP1997.Decomp530a.poleResidue χ * W (1 - Thm4.half (-t)) *
        (x : ℂ) ^ (1 - Thm4.half (-t)) *
        (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ)))‖ ≤
        CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (1 / t ^ 2) := by
      have h1s : 1 - Thm4.half (-t) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        unfold Thm4.half; push_cast; ring
      have hW_le : ‖W (1 - Thm4.half (-t))‖ ≤ CW / t ^ 2 := by
        rw [h1s]
        have hb := hCW (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp; norm_num)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, add_zero, zero_add] at hb
        rw [sq_abs] at hb
        exact hb.trans (div_le_div_of_nonneg_left hCW0 (by positivity) (by linarith))
      have hx_norm : ‖(x : ℂ) ^ (1 - Thm4.half (-t))‖ = x ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, h1s]; simp
      have hP1 : ‖∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))‖ ≤ Bbase ^ K := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp => ?_).trans hPset_l1_K)
        have hsp_pos : 0 < sp p := Nat.mul_pos
          (Nat.mul_pos (hMpos _ (Finset.mem_product.mp hp).1)
            (hNpos _ (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1))
          (hDpos _ (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2)
        have hspR_pos : (0 : ℝ) < (sp p : ℝ) := by exact_mod_cast hsp_pos
        rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hspR_pos]
        simp only [Complex.neg_re, Complex.one_re, Real.rpow_neg_one]
        have hχ1 := DirichletCharacter.norm_le_one χ (sp p : ZMod q)
        calc ‖cc p‖ * ‖χ (sp p : ZMod q)‖ * (sp p : ℝ)⁻¹
            ≤ ‖cc p‖ * 1 * (sp p : ℝ)⁻¹ := by gcongr
          _ = ‖cc p‖ / (sp p : ℝ) := by rw [mul_one, div_eq_mul_inv]
      have hres := LeanLab.BHP1997.Decomp530a.poleResidue_norm_le χ
      rw [norm_mul, norm_mul, norm_mul, hx_norm]
      calc ‖LeanLab.BHP1997.Decomp530a.poleResidue χ‖ * ‖W (1 - Thm4.half (-t))‖ *
            x ^ (1 / 2 : ℝ) * ‖∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))‖
          ≤ 1 * (CW / t ^ 2) * x ^ (1 / 2 : ℝ) * Bbase ^ K := by gcongr
        _ = CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (1 / t ^ 2) := by ring
    -- vertical integral shift & norm bound
    have hshift : (∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
        χ.LFunction (Thm4.half (-t) + (v : ℂ) * Complex.I) * Pfun (Thm4.half (-t) + (v : ℂ) * Complex.I)) =
        ∫ u : ℝ, W (((u + t : ℝ) : ℂ) * Complex.I) * (x : ℂ) ^ (((u + t : ℝ) : ℂ) * Complex.I) *
          χ.LFunction (Thm4.half u) * Pfun (Thm4.half u) := by
      have h := MeasureTheory.integral_add_right_eq_self
        (fun v : ℝ => W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
          χ.LFunction (Thm4.half (-t) + (v : ℂ) * Complex.I) * Pfun (Thm4.half (-t) + (v : ℂ) * Complex.I)) t
      rw [← h]
      congr 1; funext u
      have heq : Thm4.half (-t) + ((u + t : ℝ) : ℂ) * Complex.I = Thm4.half u := by
        unfold Thm4.half; push_cast; ring
      rw [heq]
    have hnorm_int : ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
          χ.LFunction (Thm4.half (-t) + (v : ℂ) * Complex.I) * Pfun (Thm4.half (-t) + (v : ℂ) * Complex.I)‖ ≤
        (1 / (2 * Real.pi)) * ∫ u : ℝ,
          ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖ := by
      rw [hshift, norm_mul]
      have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
        rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hpi]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; funext u
      rw [norm_mul, norm_mul, norm_mul]
      have hxnorm : ‖(x : ℂ) ^ (((u + t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp
      rw [hxnorm, mul_one]
    rw [hrep]
    exact (norm_add_le _ _).trans (add_le_add hpole_le hnorm_int)
  -- Integrability of each term for t ∈ S
  have hhalf_cont : Continuous (fun u : ℝ => Thm4.half u) := by
    unfold Thm4.half; exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hMfun_cont : Continuous (fun u : ℝ => Mfun (Thm4.half u)) := by
    simp only [Mfun]
    apply continuous_finsetSum; intro m1 hm1
    apply continuous_finsetSum; intro d hd
    refine Continuous.mul continuous_const (Continuous.const_cpow hhalf_cont.neg (Or.inl ?_))
    exact_mod_cast (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (hMpos m1 hm1) (hDpos d hd)))
  have hNfun_cont : Continuous (fun u : ℝ => Nfun (Thm4.half u)) := by
    simp only [Nfun]
    apply continuous_finsetSum; intro n1 hn1
    refine Continuous.mul continuous_const (Continuous.const_cpow hhalf_cont.neg (Or.inl ?_))
    exact_mod_cast (Nat.pos_iff_ne_zero.mp (hNpos n1 hn1))
  have hfac : ∀ u : ℂ, Pfun u = Mfun u * Nfun u := fun u =>
    (Pfun_factor q χ Mset Nset Dj Ac Bc μm u hMpos hNpos hDpos).symm
  have hPfun_cont : Continuous (fun u : ℝ => Pfun (Thm4.half u)) := by
    have heq : (fun u : ℝ => Pfun (Thm4.half u)) = fun u => Mfun (Thm4.half u) * Nfun (Thm4.half u) :=
      funext fun u => hfac (Thm4.half u)
    rw [heq]; exact hMfun_cont.mul hNfun_cont
  have hLfun_cont : Continuous (fun u : ℝ => χ.LFunction (Thm4.half u)) := by
    apply continuous_iff_continuousAt.mpr; intro u
    have hne : Thm4.half u ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; unfold Thm4.half at hre; simp at hre
    exact (DirichletCharacter.differentiableAt_LFunction χ (Thm4.half u) (Or.inl hne)).continuousAt.comp
      hhalf_cont.continuousAt
  have hterm_int : ∀ t ∈ S, MeasureTheory.Integrable (fun u : ℝ =>
      ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖) := by
    intro t ht
    have hcont : Continuous (fun u : ℝ =>
        ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖) := by
      refine Continuous.mul (Continuous.mul ?_ hLfun_cont.norm) hPfun_cont.norm
      exact (taper1_mellin_differentiable.continuous.comp (by fun_prop)).norm
    -- bound by K * (1 + |u + t|)^(-3/2)
    have hdom_int : MeasureTheory.Integrable (fun u : ℝ =>
        (2 * CW * CL * ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K)) *
          (1 + |u + t|) ^ (-(3 / 2 : ℝ))) :=
      (integrable_one_add_abs_rpow.comp_add_right t).const_mul _
    refine hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hWb : ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ ≤ CW / (1 + (u + t) ^ 2) := by
      have hb := hCW (((u + t : ℝ) : ℂ) * Complex.I) (by simp) (by simp)
      simpa [sq_abs] using hb
    have hLb : ‖χ.LFunction (Thm4.half u)‖ ≤ CL * ((q : ℝ) * (|u| + 1)) ^ (1 / 2 : ℝ) := hCL q χ u hq
    have hu_le : |u| + 1 ≤ (|t| + 1) * (1 + |u + t|) := by
      have htri : |u| ≤ |u + t| + |t| := by
        have := abs_add_le (u + t) (-t)
        simpa [add_neg_cancel_right, abs_neg] using this
      nlinarith [abs_nonneg t, abs_nonneg (u + t)]
    have hL2 : ((q : ℝ) * (|u| + 1)) ^ (1 / 2 : ℝ) ≤
        ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (1 + |u + t|) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg q)) (by norm_num)
    have hW_rpow : (1 : ℝ) / (1 + (u + t) ^ 2) * (1 + |u + t|) ^ (1 / 2 : ℝ) ≤
        2 * (1 + |u + t|) ^ (-(3 / 2 : ℝ)) := by
      have hy : 0 ≤ |u + t| := abs_nonneg _
      have hsq : (1 + |u + t|) ^ 2 ≤ 2 * (1 + (u + t) ^ 2) := by rw [← sq_abs (u + t)]; nlinarith
      have h1 : (1 : ℝ) / (1 + (u + t) ^ 2) ≤ 2 / (1 + |u + t|) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (1 + (u + t) ^ 2) * (1 + |u + t|) ^ (1 / 2 : ℝ)
          ≤ (2 / (1 + |u + t|) ^ 2) * (1 + |u + t|) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * ((1 + |u + t|) ^ (-(2 : ℝ)) * (1 + |u + t|) ^ (1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]; ring
        _ = 2 * (1 + |u + t|) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
    have hP_u := hPfun_sup u
    calc ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖
        ≤ (CW / (1 + (u + t) ^ 2)) *
          (CL * (((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (1 + |u + t|) ^ (1 / 2 : ℝ))) *
          (2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K) := by
          have hL3 : ‖χ.LFunction (Thm4.half u)‖ ≤
              CL * (((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (1 + |u + t|) ^ (1 / 2 : ℝ)) :=
            hLb.trans (mul_le_mul_of_nonneg_left hL2 hCLpos.le)
          gcongr
      _ = (CW * CL * ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K)) *
          ((1 : ℝ) / (1 + (u + t) ^ 2) * (1 + |u + t|) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (CW * CL * ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) * (2 * (M * N * G) ^ (1 / 2 : ℝ) * Bbase ^ K)) *
          (2 * (1 + |u + t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hW_rpow (by positivity)
      _ = _ := by ring
  -- Sum over t ∈ S
  have hsum_le : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (8 / lo) +
        (1 / (2 * Real.pi)) * ∫ u : ℝ,
          (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖) *
            ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖ := by
    have h1 := Finset.sum_le_sum hrep_t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← MeasureTheory.integral_finsetSum S hterm_int] at h1
    refine h1.trans (add_le_add ?_ (le_of_eq ?_))
    · exact mul_le_mul_of_nonneg_left
        (sep_sum_inv_sq_le_t305 hlo1 (fun t ht => ⟨(hS t ht).1, (hS t ht).2.2.1, (hS t ht).2.2.2⟩) hsep)
        (by positivity)
    · congr 1; apply MeasureTheory.integral_congr_ae; filter_upwards with u
      simp only [Finset.sum_mul]
  let Gtot : ℝ → ℝ := fun u =>
    (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖) *
      ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖
  have hGtot_int : MeasureTheory.Integrable Gtot := by
    have heq : Gtot = fun u => ∑ t ∈ S,
        ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖ := by
      funext u; simp only [Gtot, Finset.sum_mul]
    rw [heq]; exact MeasureTheory.integrable_finsetSum S hterm_int
  have hGtot_split : (∫ u : ℝ, Gtot u) =
      (∫ u in Set.Icc (-(2 * hi)) (2 * hi), Gtot u) +
      (∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u) :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hGtot_int).symm
  -- Piece 1: Main integral on [-2*hi, 2*hi]
  have hMain : (∫ u in Set.Icc (-(2 * hi)) (2 * hi), Gtot u) ≤
      6 * CW * (4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
        (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8)) := by
    have hK_le : ∀ u : ℝ, (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖) ≤ 6 * CW := fun u => by
      calc (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖)
          ≤ ∑ t ∈ S, CW / (1 + (u + t) ^ 2) := by
            apply Finset.sum_le_sum; intro t _
            have hb := hCW (((u + t : ℝ) : ℂ) * Complex.I) (by simp) (by simp)
            simpa [sq_abs] using hb
        _ = CW * ∑ t ∈ S, (1 : ℝ) / (1 + (u + t) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        _ ≤ CW * 6 := mul_le_mul_of_nonneg_left (sep_sum_inv_one_add_sq_le_t305 S hsep u) hCW0
        _ = 6 * CW := by ring
    have hcontLP : Continuous (fun u : ℝ => ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖) :=
      hLfun_cont.norm.mul hPfun_cont.norm
    have hstep0 : (∫ u in Set.Icc (-(2 * hi)) (2 * hi), Gtot u) ≤
        6 * CW * ∫ u in (-(2 * hi))..(2 * hi), ‖Mfun (Thm4.half u)‖ * ‖Nfun (Thm4.half u)‖ *
          ‖χ.LFunction (Thm4.half u)‖ := by
      have hIcc_eq : (∫ u in Set.Icc (-(2 * hi)) (2 * hi),
          6 * CW * (‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖)) =
          6 * CW * ∫ u in (-(2 * hi))..(2 * hi),
            ‖Mfun (Thm4.half u)‖ * ‖Nfun (Thm4.half u)‖ * ‖χ.LFunction (Thm4.half u)‖ := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -(2 * hi) ≤ 2 * hi)]
        congr 1; apply intervalIntegral.integral_congr; intro u _
        rw [hfac (Thm4.half u), norm_mul]; ring
      rw [← hIcc_eq]
      refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity)
        ((continuous_const.mul hcontLP).integrableOn_Icc) (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [Gtot]
      have h1 := mul_le_mul_of_nonneg_right (hK_le u)
        (mul_nonneg (norm_nonneg (χ.LFunction (Thm4.half u))) (norm_nonneg (Pfun (Thm4.half u))))
      linarith
    -- Apply interval_244_le + pair_poly_L2 + single_chi_fourth_moment + plan_exponent_bound
    let T2 : ℝ := 2 * hi
    have hT2_1 : 1 ≤ T2 := by dsimp only [T2]; linarith
    have hT2_x : T2 ≤ x := by dsimp only [T2]; linarith [hhi_xhalf]
    have hA_bound : ∀ m1 ∈ Mset, ‖Ac m1‖ ≤ ((m1.divisors.card : ℕ) : ℝ) ^ kB := fun m1 hm1 => by
      simp only [Ac, Complex.norm_real, Real.norm_eq_abs]
      exact (ha x m1).trans (hτ_le m1 (hMpos m1 hm1))
    have hB_bound : ∀ n1 ∈ Nset, ‖Bc n1‖ ≤ ((n1.divisors.card : ℕ) : ℝ) ^ kB := fun n1 hn1 => by
      simp only [Bc, Complex.norm_real, Real.norm_eq_abs]
      exact (hb x n1).trans (hτ_le n1 (hNpos n1 hn1))
    have hμ_bound : ∀ d ∈ Dj, ‖μm d‖ ≤ ((d.divisors.card : ℕ) : ℝ) ^ kB := fun d hd => by
      simp only [μm, Complex.norm_intCast]
      have h1 : (|(ArithmeticFunction.moebius d : ℤ)| : ℝ) ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hτ1 : (1 : ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) := by
        have : 0 < d.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := hDpos d hd; omega)⟩
        exact_mod_cast this
      exact h1.trans (one_le_pow₀ hτ1)
    have hgM : ∀ p ∈ Mset ×ˢ Dj, p.1 * p.2 ∈ Finset.Icc 1 ⌊2 * M * G⌋₊ := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (hMpos _ h1) (hDpos _ h2), Nat.le_floor ?_⟩
      have ha1 : (p.1 : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (Finset.mem_Ioc.mp h1).2).trans (Nat.floor_le (by positivity))
      have ha2 : (p.2 : ℝ) ≤ G := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      push_cast; exact mul_le_mul ha1 ha2 (Nat.cast_nonneg _) (by positivity)
    have hgN : ∀ p ∈ Nset ×ˢ Nset, p.1 * p.2 ∈ Finset.Icc 1 ⌊4 * N ^ 2⌋₊ := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (hNpos _ h1) (hNpos _ h2), Nat.le_floor ?_⟩
      have ha1 : (p.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp h1).2).trans (Nat.floor_le (by positivity))
      have ha2 : (p.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp h2).2).trans (Nat.floor_le (by positivity))
      push_cast; nlinarith [mul_le_mul ha1 ha2 (Nat.cast_nonneg _) (by positivity)]
    have hlogM := hfloor_log M hM1 hMx
    have hlogN := hfloor_log N hN1 hNx
    have hlogG : 1 + Real.log (⌊G⌋₊ : ℝ) ≤ Bbase := by
      have hGpos : (0 : ℝ) < (⌊G⌋₊ : ℝ) := by
        have : 1 ≤ ⌊G⌋₊ := Nat.le_floor (by simpa using hG1)
        exact_mod_cast (by omega : 0 < ⌊G⌋₊)
      have hl := Real.log_le_log hGpos ((Nat.floor_le (by positivity)).trans hGx)
      dsimp only [Bbase, L]; linarith
    have hpow_le : ∀ (u1 u2 : ℝ), 0 ≤ u1 → 0 ≤ u2 → u1 ≤ Bbase → u2 ≤ Bbase →
        u1 ^ (2 ^ (2 * kB + 1)) * u2 ^ (2 ^ (2 * kB + 1)) ≤ Bbase ^ K := fun u1 u2 hu1 hu2 h1 h2 => by
      have h3 : 2 * 2 ^ (2 * kB + 1) ≤ K := by
        dsimp only [K]
        have h5 : 2 * 2 ^ (2 * kB + 1) = 2 ^ (2 * kB + 2) := by rw [pow_succ]; ring
        have h6 : 2 ^ (2 * kB + 2) ≤ 2 ^ (2 * kB + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc u1 ^ (2 ^ (2 * kB + 1)) * u2 ^ (2 ^ (2 * kB + 1))
          ≤ Bbase ^ (2 ^ (2 * kB + 1)) * Bbase ^ (2 ^ (2 * kB + 1)) :=
            mul_le_mul (pow_le_pow_left₀ hu1 h1 _) (pow_le_pow_left₀ hu2 h2 _) (by positivity) (by positivity)
        _ = Bbase ^ (2 * 2 ^ (2 * kB + 1)) := by rw [← pow_add]; congr 1; ring
        _ ≤ Bbase ^ K := pow_le_pow_right₀ hBbase1 h3
    have hML2 : (∫ τ in (-T2)..T2, ‖Mfun (Thm4.half τ)‖ ^ 2) ≤
        2 * Real.pi ^ 3 * (T2 + 2 * M * G) * Bbase ^ K := by
      have h := pair_poly_L2 q χ Mset Dj Ac μm kB ⌊2 * M⌋₊ ⌊G⌋₊ ⌊2 * M * G⌋₊ hT2_1
        hA_bound hμ_bound hMsub hDsub hgM
      refine h.trans ?_
      have hlogM0 : 0 ≤ 1 + Real.log (⌊2 * M⌋₊ : ℝ) := by
        have : (1 : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊2 * M⌋₊)
        linarith [Real.log_nonneg this]
      have hlogG0 : 0 ≤ 1 + Real.log (⌊G⌋₊ : ℝ) := by
        have : (1 : ℝ) ≤ (⌊G⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using hG1) : 1 ≤ ⌊G⌋₊)
        linarith [Real.log_nonneg this]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * M * G)]) (by positivity))
        (hpow_le _ _ hlogM0 hlogG0 hlogM hlogG) (by positivity) (by positivity)
    have hNL4 : (∫ τ in (-T2)..T2, ‖Nfun (Thm4.half τ)‖ ^ 4) ≤
        2 * Real.pi ^ 3 * (T2 + 4 * N ^ 2) * Bbase ^ K := by
      have h := pair_poly_L2 q χ Nset Nset Bc Bc kB ⌊2 * N⌋₊ ⌊2 * N⌋₊ ⌊4 * N ^ 2⌋₊ hT2_1
        hB_bound hB_bound hNsub hNsub hgN
      have heq : ∀ τ : ℝ, ‖Nfun (Thm4.half τ)‖ ^ 4 =
          ‖∑ n1 ∈ Nset, ∑ n2 ∈ Nset, Bc n1 * Bc n2 * χ ((n1 * n2 : ℕ) : ZMod q) *
            (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * Complex.I)))‖ ^ 2 := by
        intro τ
        have hsq : (Nfun (Thm4.half τ)) ^ 2 =
            ∑ n1 ∈ Nset, ∑ n2 ∈ Nset, Bc n1 * Bc n2 * χ ((n1 * n2 : ℕ) : ZMod q) *
              (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * Complex.I))) := by
          simp only [Nfun]; rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro n1 _
          apply Finset.sum_congr rfl; intro n2 _
          have hchi : χ ((n1 : ℕ) : ZMod q) * χ ((n2 : ℕ) : ZMod q) = χ ((n1 * n2 : ℕ) : ZMod q) := by
            rw [← map_mul]; congr 1; push_cast; ring
          have hpow : ((n1 : ℂ) ^ (-Thm4.half τ)) * ((n2 : ℂ) ^ (-Thm4.half τ)) =
              (((n1 * n2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * Complex.I))) := by
            have hco1 : ((n1 : ℕ) : ℂ) = ((n1 : ℝ) : ℂ) := by push_cast; ring
            have hco2 : ((n2 : ℕ) : ℂ) = ((n2 : ℝ) : ℂ) := by push_cast; ring
            rw [hco1, hco2, ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n1) (Nat.cast_nonneg n2)]
            congr 1
            · push_cast; ring
            · simp [Thm4.half]
          calc (Bc n1 * χ ((n1 : ℕ) : ZMod q) * ((n1 : ℂ) ^ (-Thm4.half τ))) *
                (Bc n2 * χ ((n2 : ℕ) : ZMod q) * ((n2 : ℂ) ^ (-Thm4.half τ)))
              = Bc n1 * Bc n2 * (χ ((n1 : ℕ) : ZMod q) * χ ((n2 : ℕ) : ZMod q)) *
                  (((n1 : ℂ) ^ (-Thm4.half τ)) * ((n2 : ℂ) ^ (-Thm4.half τ))) := by ring
            _ = _ := by rw [hchi, hpow]
        rw [← hsq, norm_pow]; ring
      rw [intervalIntegral.integral_congr (fun τ _ => heq τ)]
      refine h.trans ?_
      have hlogN0 : 0 ≤ 1 + Real.log (⌊2 * N⌋₊ : ℝ) := by
        have : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊2 * N⌋₊)
        linarith [Real.log_nonneg this]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 * N ^ 2)]) (by positivity))
        (hpow_le _ _ hlogN0 hlogN0 hlogN hlogN) (by positivity) (by positivity)
    have hL4 : (∫ τ in (-T2)..T2, ‖χ.LFunction (Thm4.half τ)‖ ^ 4) ≤
        C4 * (q : ℝ) * T2 * L ^ B4 := h4mom x T2 q χ hx2 (by linarith) hT2_x hq hq_le_x
    have h244 := interval_244_le (by linarith : -T2 ≤ T2)
      hMfun_cont.norm hNfun_cont.norm hLfun_cont.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hMG_eq : 2 * M * G = 2 * x ^ (m + ε / 12) := by
      dsimp only [M, G]; rw [mul_assoc, ← Real.rpow_add hx0]
    have hN2_eq : 4 * N ^ 2 = 4 * x ^ (2 * n) := by
      dsimp only [N]; rw [sq, ← Real.rpow_add hx0]; congr 2; ring
    have hexp := plan_exponent_bound x ε m n T2 hx1 hε hε20 hm hn hlg (by linarith) (le_refl _)
    have hBhalf : (Bbase ^ K) ^ (1 / 2 : ℝ) ≤ Bbase ^ K :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hBbase1) (by norm_num)).trans_eq (Real.rpow_one _)
    have hBquart : (Bbase ^ K) ^ (1 / 4 : ℝ) ≤ Bbase ^ K :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hBbase1) (by norm_num)).trans_eq (Real.rpow_one _)
    have hI244 : (∫ u in (-T2)..T2, ‖Mfun (Thm4.half u)‖ * ‖Nfun (Thm4.half u)‖ * ‖χ.LFunction (Thm4.half u)‖) ≤
        4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
          (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8) := by
      refine h244.trans ?_
      have h1 : (∫ τ in (-T2)..T2, ‖Mfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) ≤
          (2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T2 + 2 * M * G) ^ (1 / 2 : ℝ) * Bbase ^ K := by
        refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
          hML2 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left hBhalf (by positivity)
      have h2 : (∫ τ in (-T2)..T2, ‖Nfun (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) ≤
          (2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T2 + 4 * N ^ 2) ^ (1 / 4 : ℝ) * Bbase ^ K := by
        refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity))
          hNL4 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left hBquart (by positivity)
      have h3 : (∫ τ in (-T2)..T2, ‖χ.LFunction (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) ≤
          C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T2 ^ (1 / 4 : ℝ) * L ^ (B4 / 4) := by
        refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity))
          hL4 (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0]
        congr 2; ring
      calc (∫ τ in (-T2)..T2, ‖Mfun (Thm4.half τ)‖ ^ 2) ^ (1 / 2 : ℝ) *
            (∫ τ in (-T2)..T2, ‖Nfun (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ) *
            (∫ τ in (-T2)..T2, ‖χ.LFunction (Thm4.half τ)‖ ^ 4) ^ (1 / 4 : ℝ)
          ≤ ((2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (T2 + 2 * M * G) ^ (1 / 2 : ℝ) * Bbase ^ K) *
            ((2 * Real.pi ^ 3) ^ (1 / 4 : ℝ) * (T2 + 4 * N ^ 2) ^ (1 / 4 : ℝ) * Bbase ^ K) *
            (C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * T2 ^ (1 / 4 : ℝ) * L ^ (B4 / 4)) := by gcongr
        _ = ((2 * Real.pi ^ 3) ^ (1 / 2 : ℝ) * (2 * Real.pi ^ 3) ^ (1 / 4 : ℝ)) * C4 ^ (1 / 4 : ℝ) *
            (q : ℝ) ^ (1 / 4 : ℝ) * (Bbase ^ K * Bbase ^ K) * L ^ (B4 / 4) *
            ((T2 + 2 * M * G) ^ (1 / 2 : ℝ) * (T2 + 4 * N ^ 2) ^ (1 / 4 : ℝ) * T2 ^ (1 / 4 : ℝ)) := by ring
        _ = (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) *
            Bbase ^ (2 * K) * L ^ (B4 / 4) *
            ((T2 + 2 * M * G) ^ (1 / 2 : ℝ) * (T2 + 4 * N ^ 2) ^ (1 / 4 : ℝ) * T2 ^ (1 / 4 : ℝ)) := by
            rw [← Real.rpow_add (by positivity), ← pow_add, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num,
              show K + K = 2 * K by ring]
        _ ≤ (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) *
            Bbase ^ (2 * K) * L ^ (B4 / 4) * (4 * x ^ (1 / 2 - ε / 8)) := by
            rw [hMG_eq, hN2_eq]
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    exact hstep0.trans (mul_le_mul_of_nonneg_left hI244 (by positivity))
  -- Piece 2: Tail integral on (Icc (-2*hi) (2*hi))ᶜ
  have hTail : (∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u) ≤
      256 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8) := by
    have hcardS : (S.card : ℝ) ≤ 2 * hi :=
      sep_card_Icc_le_t305 hhi1 (fun t ht => ⟨by linarith [(hS t ht).1, hlo1], (hS t ht).2.1⟩) hsep
    have hMNG_le : (M * N * G) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 - ε / 8) := by
      have heq : M * N * G = x ^ (m + n + ε / 12) := by
        dsimp only [M, N, G]; rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      rw [heq, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    let Ctail_u : ℝ := 64 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8) * hi
    have hpt : ∀ u ∈ (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u ≤ Ctail_u * |u| ^ (-(5 / 2 : ℝ)) := by
      intro u hu
      have hu_gt : 2 * hi < |u| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hu_pos : 0 < |u| := by linarith
      have hK_u : (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖) ≤ 16 * CD * hi / |u| ^ 3 := by
        have hterm : ∀ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖ ≤ 8 * CD / |u| ^ 3 := by
          intro t ht
          have ht0 : 0 ≤ t := by linarith [(hS t ht).1, hlo1]
          have hthi : t ≤ hi := (hS t ht).2.1
          have hlow : |u| / 2 ≤ |u + t| := by
            have htri : |u| ≤ |u + t| + |t| := by
              have := abs_add_le (u + t) (-t)
              simpa [add_neg_cancel_right, abs_neg] using this
            rw [abs_of_nonneg ht0] at htri
            linarith
          have h1ut : 1 ≤ |u + t| := by linarith
          have hb := hCD (((u + t : ℝ) : ℂ) * Complex.I) (by simp) (by simp) (by simpa using h1ut)
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
            Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hb
          calc ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖
              ≤ CD / |u + t| ^ 3 := hb
            _ ≤ CD / (|u| / 2) ^ 3 :=
                div_le_div_of_nonneg_left hCD0 (by positivity) (pow_le_pow_left₀ (by positivity) hlow 3)
            _ = 8 * CD / |u| ^ 3 := by ring
        calc (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖)
            ≤ ∑ _t ∈ S, 8 * CD / |u| ^ 3 := Finset.sum_le_sum hterm
          _ = (S.card : ℝ) * (8 * CD / |u| ^ 3) := by simp
          _ ≤ (2 * hi) * (8 * CD / |u| ^ 3) := mul_le_mul_of_nonneg_right hcardS (by positivity)
          _ = 16 * CD * hi / |u| ^ 3 := by ring
      have hL_u : ‖χ.LFunction (Thm4.half u)‖ ≤ 2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ) := by
        have hb := hCL q χ u hq
        have h1 : |u| + 1 ≤ 2 * |u| := by linarith
        have h2 : ((q : ℝ) * (|u| + 1)) ^ (1 / 2 : ℝ) ≤ ((q : ℝ) * (2 * |u|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)) (by norm_num)
        have h3 : ((q : ℝ) * (2 * |u|)) ^ (1 / 2 : ℝ) =
            (2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ) := by
          rw [show (q : ℝ) * (2 * |u|) = 2 * ((q : ℝ) * |u|) by ring,
            Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (Nat.cast_nonneg q) (abs_nonneg u)]
          ring
        have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
        calc ‖χ.LFunction (Thm4.half u)‖
            ≤ CL * ((q : ℝ) * (|u| + 1)) ^ (1 / 2 : ℝ) := hb
          _ ≤ CL * ((2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ)) := by
              rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hCLpos.le
          _ ≤ CL * (2 * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ)) := by gcongr
          _ = 2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ) := by ring
      have hP_u : ‖Pfun (Thm4.half u)‖ ≤ 2 * x ^ (1 / 2 - ε / 8) * Bbase ^ K :=
        (hPfun_sup u).trans (by gcongr)
      have hpow_u : |u| ^ (1 / 2 : ℝ) / |u| ^ 3 = |u| ^ (-(5 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast |u| 3, ← Real.rpow_neg (abs_nonneg u),
          ← Real.rpow_add hu_pos]
        congr 1; norm_num
      dsimp only [Gtot, Ctail_u]
      calc (∑ t ∈ S, ‖W (((u + t : ℝ) : ℂ) * Complex.I)‖) * ‖χ.LFunction (Thm4.half u)‖ * ‖Pfun (Thm4.half u)‖
          ≤ (16 * CD * hi / |u| ^ 3) * (2 * CL * (q : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ)) *
            (2 * x ^ (1 / 2 - ε / 8) * Bbase ^ K) := by gcongr
        _ = (64 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8) * hi) *
            (|u| ^ (1 / 2 : ℝ) / |u| ^ 3) := by ring
        _ = _ := by rw [hpow_u]
    have hR1 : 1 ≤ 2 * hi := by linarith
    have hint_le : (∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u) ≤
        Ctail_u * (4 * (2 * hi) ^ (-(3 / 2 : ℝ))) := by
      calc (∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u)
          ≤ ∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Ctail_u * |u| ^ (-(5 / 2 : ℝ)) := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => by positivity)
              ((integrableOn_tail_rpow_neg_five_halves_t305 hR1).const_mul Ctail_u) ?_
            filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc.compl] with u hu
            exact hpt u hu
        _ = Ctail_u * ∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, |u| ^ (-(5 / 2 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ Ctail_u * (4 * (2 * hi) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (integral_tail_rpow_neg_five_halves_t305 hR1) (by dsimp only [Ctail_u]; positivity)
    have hhi_kill : hi * (2 * hi) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      have h1 : (2 * hi) ^ (-(3 / 2 : ℝ)) ≤ hi ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      calc hi * (2 * hi) ^ (-(3 / 2 : ℝ))
          ≤ hi * hi ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = hi ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; congr 1; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hhi1 (by norm_num)
    refine hint_le.trans ?_
    dsimp only [Ctail_u]
    calc 64 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8) * hi *
          (4 * (2 * hi) ^ (-(3 / 2 : ℝ)))
        = (256 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8)) *
          (hi * (2 * hi) ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ (256 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8)) * 1 :=
          mul_le_mul_of_nonneg_left hhi_kill (by positivity)
      _ = _ := mul_one _
  -- Combine all three pieces
  have hpi1 : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hlo_kill : x ^ (1 / 2 : ℝ) * (8 / lo) ≤ 8 * x ^ (1 / 2 - ε / 8) := by
    dsimp only [lo]
    have heq : x ^ (1 / 2 : ℝ) * (8 / x ^ ((0.45 - 2 * ε / 3) / 2)) =
        8 * x ^ (1 / 2 - (0.45 - 2 * ε / 3) / 2) := by
      rw [mul_div_assoc', ← Real.rpow_sub hx0]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)
  have hBbase_K : Bbase ^ K ≤ (10 : ℝ) ^ (2 * K) * (1 + L) ^ (2 * K : ℝ) := by
    have h1 : Bbase ^ K ≤ Bbase ^ (2 * K) := pow_le_pow_right₀ hBbase1 (by omega)
    refine h1.trans_eq ?_
    dsimp only [Bbase]; rw [mul_pow, ← Real.rpow_natCast (1 + L) (2 * K)]; congr 2; push_cast; ring
  have hBbase_2K : Bbase ^ (2 * K) = (10 : ℝ) ^ (2 * K) * (1 + L) ^ (2 * K : ℝ) := by
    dsimp only [Bbase]; rw [mul_pow, ← Real.rpow_natCast (1 + L) (2 * K)]; congr 2; push_cast; ring
  have hq14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + L) ^ A := by
    have h1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num)).trans_eq (Real.rpow_one _)
    exact h1.trans (hqlog.trans (Real.rpow_le_rpow hL0 (by linarith) hA.le))
  have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (1 + L) ^ A := by
    have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num)).trans_eq (Real.rpow_one _)
    exact h1.trans (hqlog.trans (Real.rpow_le_rpow hL0 (by linarith) hA.le))
  have hLB4 : L ^ (B4 / 4) ≤ (1 + L) ^ (B4 / 4) :=
    Real.rpow_le_rpow hL0 (by linarith) (by positivity)
  have h1L1 : (1 : ℝ) ≤ 1 + L := by linarith
  have hpow1 : (1 + L) ^ (2 * K : ℝ) ≤ (1 + L) ^ Npow :=
    Real.rpow_le_rpow_of_exponent_le h1L1 (by dsimp only [Npow]; linarith [hB40, hA])
  have hpow2 : (1 + L) ^ (2 * K : ℝ) * (1 + L) ^ A * (1 + L) ^ (B4 / 4) ≤ (1 + L) ^ Npow := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h1L1 (by dsimp only [Npow]; linarith)
  have hpow3 : (1 + L) ^ (2 * K : ℝ) * (1 + L) ^ A ≤ (1 + L) ^ Npow := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h1L1 (by dsimp only [Npow]; linarith [hB40])
  have htot : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      Cbig * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
    have hp1 : CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (8 / lo) ≤
        (10 : ℝ) ^ (2 * K) * (8 * CW) * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
      calc CW * Bbase ^ K * x ^ (1 / 2 : ℝ) * (8 / lo)
          = CW * Bbase ^ K * (x ^ (1 / 2 : ℝ) * (8 / lo)) := by ring
        _ ≤ CW * ((10 : ℝ) ^ (2 * K) * (1 + L) ^ (2 * K : ℝ)) * (8 * x ^ (1 / 2 - ε / 8)) := by gcongr
        _ ≤ CW * ((10 : ℝ) ^ (2 * K) * (1 + L) ^ Npow) * (8 * x ^ (1 / 2 - ε / 8)) := by gcongr
        _ = _ := by ring
    have hp2 : 6 * CW * (4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
        (q : ℝ) ^ (1 / 4 : ℝ) * Bbase ^ (2 * K) * L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8)) ≤
        (10 : ℝ) ^ (2 * K) * (24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) *
          (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
      rw [hBbase_2K]
      calc 6 * CW * (4 * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) *
            (q : ℝ) ^ (1 / 4 : ℝ) * ((10 : ℝ) ^ (2 * K) * (1 + L) ^ (2 * K : ℝ)) *
            L ^ (B4 / 4) * x ^ (1 / 2 - ε / 8))
          = (10 : ℝ) ^ (2 * K) * (24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) *
            ((1 + L) ^ (2 * K : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) * L ^ (B4 / 4)) * x ^ (1 / 2 - ε / 8) := by ring
        _ ≤ (10 : ℝ) ^ (2 * K) * (24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) *
            ((1 + L) ^ (2 * K : ℝ) * (1 + L) ^ A * (1 + L) ^ (B4 / 4)) * x ^ (1 / 2 - ε / 8) := by gcongr
        _ ≤ (10 : ℝ) ^ (2 * K) * (24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) *
            (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by gcongr
    have hp3 : 256 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8) ≤
        (10 : ℝ) ^ (2 * K) * (256 * CD * CL) * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
      calc 256 * CD * CL * (q : ℝ) ^ (1 / 2 : ℝ) * Bbase ^ K * x ^ (1 / 2 - ε / 8)
          ≤ 256 * CD * CL * (1 + L) ^ A * ((10 : ℝ) ^ (2 * K) * (1 + L) ^ (2 * K : ℝ)) *
            x ^ (1 / 2 - ε / 8) := by gcongr
        _ = (10 : ℝ) ^ (2 * K) * (256 * CD * CL) *
            ((1 + L) ^ (2 * K : ℝ) * (1 + L) ^ A) * x ^ (1 / 2 - ε / 8) := by ring
        _ ≤ (10 : ℝ) ^ (2 * K) * (256 * CD * CL) * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by gcongr
    have hG_bound : (1 / (2 * Real.pi)) * ∫ u : ℝ, Gtot u ≤
        (10 : ℝ) ^ (2 * K) * (24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ)) *
          (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) +
        (10 : ℝ) ^ (2 * K) * (256 * CD * CL) * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
      have hG0 : 0 ≤ ∫ u : ℝ, Gtot u := MeasureTheory.integral_nonneg (fun u => by positivity)
      calc (1 / (2 * Real.pi)) * ∫ u : ℝ, Gtot u
          ≤ 1 * ∫ u : ℝ, Gtot u := mul_le_mul_of_nonneg_right hpi1 hG0
        _ = (∫ u in Set.Icc (-(2 * hi)) (2 * hi), Gtot u) +
            (∫ u in (Set.Icc (-(2 * hi)) (2 * hi))ᶜ, Gtot u) := by rw [one_mul, hGtot_split]
        _ ≤ _ := add_le_add (hMain.trans hp2) (hTail.trans hp3)
    have hsum_comb : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
        ((10 : ℝ) ^ (2 * K) * (8 * CW + 24 * CW * (2 * Real.pi ^ 3) ^ (3 / 4 : ℝ) * C4 ^ (1 / 4 : ℝ) +
          256 * CD * CL)) * (1 + L) ^ Npow * x ^ (1 / 2 - ε / 8) := by
      have := hsum_le.trans (add_le_add hp1 hG_bound)
      linarith
    refine hsum_comb.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [Cbig]; linarith
  -- Final absorption: Cbig * (1 + L)^Npow * x^(1/2 - ε/8) ≤ 1 * x^(1/2) * L^(-A)
  refine htot.trans ?_
  have h1L_inv : (1 + L) ^ (-A) ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hx_split : x ^ (1 / 2 - ε / 8) = x ^ (1 / 2 : ℝ) * x ^ (-(ε / 8)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h1L_split : (1 + L) ^ Npow = (1 + L) ^ (Npow + A) * (1 + L) ^ (-A) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [hx_split, h1L_split, one_mul]
  have hrat : Cbig * (1 + L) ^ (Npow + A) * x ^ (-(ε / 8)) ≤ 1 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hx0 _)]
    exact hxpow
  calc Cbig * ((1 + L) ^ (Npow + A) * (1 + L) ^ (-A)) * (x ^ (1 / 2 : ℝ) * x ^ (-(ε / 8)))
      = (Cbig * (1 + L) ^ (Npow + A) * x ^ (-(ε / 8))) * (x ^ (1 / 2 : ℝ) * (1 + L) ^ (-A)) := by ring
    _ ≤ 1 * (x ^ (1 / 2 : ℝ) * (1 + L) ^ (-A)) := mul_le_mul_of_nonneg_right hrat (by positivity)
    _ ≤ x ^ (1 / 2 : ℝ) * L ^ (-A) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h1L_inv (by positivity)

/-- Glue, PROVED. The number of dyadic ranges: with `γ = x^(ε/12)`, `0 < ε < 1` and
`log x ≥ 1`, `⌊logb 2 γ⌋₊ + 1 ≤ 2 log x`. -/
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_count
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
theorem leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, x ^ ((0.45 - 2 * ε / 3) / 2) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_dyadic_piece h4 B hB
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
  have hsum := leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_pieces_sum S
    (Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊) J (fun j k => upperTDyadicPiece ε m n a b j x k)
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
  have hcount := leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_count ε x hε hε1 hx1 hlog1
  have hrp : Real.log x * Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) := by
    rw [show -A = 1 + (-(A + 1)) by ring, Real.rpow_add hlogpos, Real.rpow_one]
  calc (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖)
      = ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          ((∑ j ∈ Finset.range J, upperTDyadicPiece ε m n a b j x k : ℝ) : ℂ) *
            (χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t))‖ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← leaf_section4Block_mean_value_negative_large_upper_t_well_spaced_shell_block_eq ε m n a b x J hJ k]
        ring
    _ ≤ J * (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) := hsum
    _ ≤ (2 * Real.log x) * (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (abs_nonneg _) hP)
    _ = 2 * |C| * x ^ (1 / 2 : ℝ) * (Real.log x * Real.log x ^ (-(A + 1))) := by ring
    _ = 2 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by rw [hrp]

end LeanLab.BHP1997.Decomp528a

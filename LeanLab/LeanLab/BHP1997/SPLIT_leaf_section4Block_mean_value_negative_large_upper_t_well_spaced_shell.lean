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

The parent imports this module to use the proved shell bound. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Section4BlockAux
import LeanLab.BHP1997.SPLIT_Decomp488a_830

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


/-- Helper (tag k7q2): the floor condition selecting one dyadic range of `d`. Under
`0 < γ`, `0 < d ≤ γ`, `⌊logb 2 (γ / d)⌋₊ = j` is equivalent to
`γ / 2^(j+1) < d ≤ γ / 2^j`. -/
private theorem floor_logb2_eq_iff_k7q2 {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hdγ : d ≤ γ)
    (j : ℕ) :
    (⌊Real.logb 2 (γ / d)⌋₊ = j) ↔
      γ / (2 : ℝ) ^ (j + 1) < d ∧ d ≤ γ / (2 : ℝ) ^ (j : ℕ) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hdivpos : 0 < γ / d := div_pos hγ hd
  have hge1 : 1 ≤ γ / d := (one_le_div hd).mpr hdγ
  have hlog0 : 0 ≤ Real.logb 2 (γ / d) := Real.logb_nonneg hb hge1
  have hpj : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) := pow_pos (by norm_num) j
  have hpj1 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) (j + 1)
  have hpoweq : (2 : ℝ) ^ ((j : ℝ) + 1) = (2 : ℝ) ^ (j : ℕ) * 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
  have hpow2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j : ℕ) * 2 := by rw [pow_succ]
  constructor
  · intro h
    have hlo : (j : ℝ) ≤ Real.logb 2 (γ / d) := by
      rw [← h]; exact Nat.floor_le hlog0
    have hhi : Real.logb 2 (γ / d) < (j : ℝ) + 1 := by
      rw [← h]; exact Nat.lt_floor_add_one _
    have hltR : γ / d < (2 : ℝ) ^ ((j : ℝ) + 1) :=
      (Real.logb_lt_iff_lt_rpow hb hdivpos).mp hhi
    have hloR : (2 : ℝ) ^ (j : ℕ) ≤ γ / d := by
      have h := (Real.le_logb_iff_rpow_le hb hdivpos).mp hlo
      simpa only [Real.rpow_natCast] using h
    constructor
    · rw [div_lt_iff₀ hpj1]
      rw [hpoweq] at hltR
      have hthis : γ < ((2 : ℝ) ^ (j : ℕ) * 2) * d := (div_lt_iff₀ hd).mp hltR
      have hgoal : γ < d * ((2 : ℝ) ^ (j : ℕ) * 2) := by
        rwa [mul_comm ((2 : ℝ) ^ (j : ℕ) * 2) d] at hthis
      rw [← hpow2] at hgoal
      exact hgoal
    · rw [le_div_iff₀ hpj]
      have h := (le_div_iff₀ hd).mp hloR
      simpa only [mul_comm] using h
  · rintro ⟨hlo, hhi⟩
    have hlt : γ < d * (2 : ℝ) ^ (j + 1) := (div_lt_iff₀ hpj1).mp hlo
    have hle : (2 : ℝ) ^ (j : ℕ) * d ≤ γ := by
      have h := (le_div_iff₀ hpj).mp hhi
      rwa [mul_comm] at h
    have hltR : γ / d < (2 : ℝ) ^ ((j : ℝ) + 1) := by
      rw [div_lt_iff₀ hd, hpoweq]
      calc γ < d * ((2 : ℝ) ^ (j : ℕ) * 2) := by rwa [hpow2] at hlt
        _ = ((2 : ℝ) ^ (j : ℕ) * 2) * d := by ring
    have hloR : (2 : ℝ) ^ (j : ℕ) ≤ γ / d := by
      rw [le_div_iff₀ hd]
      exact hle
    have hlo2 : (j : ℝ) ≤ Real.logb 2 (γ / d) := by
      have hloR' : (2 : ℝ) ^ (j : ℝ) ≤ γ / d := by
        simpa only [Real.rpow_natCast] using hloR
      exact (Real.le_logb_iff_rpow_le hb hdivpos).mpr hloR'
    have hhi2 : Real.logb 2 (γ / d) < (j : ℝ) + 1 :=
      (Real.logb_lt_iff_lt_rpow hb hdivpos).mpr hltR
    exact (Nat.floor_eq_iff hlog0).mpr ⟨hlo2, hhi2⟩

/-- Helper (tag k7q2): difference of two `truncatedRough` sums with dyadic cutoffs
equals the dyadic Mobius piece. -/
private theorem rough_piece_eq_diff_k7q2 (l : ℕ) (z γ : ℝ) (hγ : 0 < γ) (j : ℕ) :
    (∑ d ∈ (l.divisors.filter (fun d : ℕ =>
        d ∣ Thm2.primorialBelow z ∧ (d : ℝ) ≤ γ)).filter
        (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j),
      (ArithmeticFunction.moebius d : ℝ)) =
    truncatedRough l z (γ / (2 : ℝ) ^ (j : ℕ)) -
      truncatedRough l z (γ / (2 : ℝ) ^ (j + 1)) := by
  classical
  let P : ℕ → Prop := fun d => d ∣ Thm2.primorialBelow z
  let D1 : Finset ℕ := l.divisors.filter (fun d : ℕ => P d ∧ (d : ℝ) ≤ γ / (2 : ℝ) ^ (j : ℕ))
  let D2 : Finset ℕ := l.divisors.filter (fun d : ℕ => P d ∧ (d : ℝ) ≤ γ / (2 : ℝ) ^ (j + 1))
  have hpj : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) := pow_pos (by norm_num) j
  have hpj1 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := pow_pos (by norm_num) (j + 1)
  have hγ1pos : 0 < γ / (2 : ℝ) ^ (j : ℕ) := div_pos hγ hpj
  have hγ2pos : 0 < γ / (2 : ℝ) ^ (j + 1) := div_pos hγ hpj1
  have hD2sub : D2 ⊆ D1 := by
    intro d hd
    have hd' : d ∈ l.divisors ∧ P d ∧ (d : ℝ) ≤ γ / (2 : ℝ) ^ (j + 1) := by
      have := Finset.mem_filter.mp hd
      exact this
    refine Finset.mem_filter.mpr ⟨hd'.1, hd'.2.1, ?_⟩
    have hpow : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
    exact hd'.2.2.trans (div_le_div_of_nonneg_left hγ.le hpj hpow)
  have hdiff : truncatedRough l z (γ / (2 : ℝ) ^ (j : ℕ)) -
      truncatedRough l z (γ / (2 : ℝ) ^ (j + 1)) =
      ∑ d ∈ D1 \ D2, (ArithmeticFunction.moebius d : ℝ) := by
    unfold truncatedRough
    change (∑ d ∈ D1, _) - (∑ d ∈ D2, _) = ∑ d ∈ D1 \ D2, _
    rw [← Finset.sum_sdiff hD2sub]
    ring
  have hEeq : (l.divisors.filter (fun d : ℕ =>
        d ∣ Thm2.primorialBelow z ∧ (d : ℝ) ≤ γ)).filter
        (fun d : ℕ => ⌊Real.logb 2 (γ / d)⌋₊ = j) = D1 \ D2 := by
    ext d
    simp only [D1, D2, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hdl, hP, hdγ⟩, hfl⟩
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdl
      have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hiff := (floor_logb2_eq_iff_k7q2 hγ hdposR hdγ j).mp hfl
      refine ⟨?_, ?_⟩
      · exact ⟨hdl, hP, hiff.2⟩
      · intro hmem
        exact absurd hiff.1 (not_lt.mpr hmem.2.2)
    · rintro ⟨⟨hdl, hP, hd1⟩, hnot2⟩
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdl
      have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hleγ : (d : ℝ) ≤ γ := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hle : γ / (2 : ℝ) ^ (j : ℕ) ≤ γ := div_le_self hγ.le hpow
        exact hd1.trans hle
      have hnotle2 : ¬ ((d : ℝ) ≤ γ / (2 : ℝ) ^ (j + 1)) := by
        intro hle2
        exact hnot2 ⟨hdl, hP, hle2⟩
      have hgt2 : γ / (2 : ℝ) ^ (j + 1) < (d : ℝ) := lt_of_not_ge hnotle2
      have hfl := (floor_logb2_eq_iff_k7q2 hγ hdposR hleγ j).mpr ⟨hgt2, hd1⟩
      refine ⟨?_, ?_⟩
      · exact ⟨hdl, hP, hleγ⟩
      · exact hfl
  rw [hdiff, ← hEeq]

/-- Helper (tag k7q2): `finiteConvolution` is linear in its last factor. -/
private theorem finiteConvolution_sub_k7q2 (M N : ℝ) (a b : ℕ → ℝ) (r1 r2 : ℕ → ℝ)
    (k : ℕ) :
    finiteConvolution M N a b (fun l => r1 l - r2 l) k =
      finiteConvolution M N a b r1 k - finiteConvolution M N a b r2 k := by
  unfold finiteConvolution
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

/-- Helper (tag k7q2): for `1 < x`, `x^((ε - 12 j log 2 / log x)/12) = x^(ε/12) / 2^j`. -/
private theorem rpow_shift_cutoff_k7q2 {x ε : ℝ} (hx : 1 < x) (j : ℕ) :
    x ^ ((ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) / 12) =
      x ^ (ε / 12) / (2 : ℝ) ^ (j : ℕ) := by
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hsplit : (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) / 12 =
      ε / 12 + (-(j : ℝ) * Real.log 2 / Real.log x) := by ring
  rw [hsplit, Real.rpow_add hx0]
  rw [Real.rpow_def_of_pos hx0 (-(j : ℝ) * Real.log 2 / Real.log x)]
  have harg : Real.log x * (-(j : ℝ) * Real.log 2 / Real.log x) = -(j : ℝ) * Real.log 2 := by
    field_simp [hlogpos.ne']
  have hexp : Real.exp (-(j : ℝ) * Real.log 2) = ((2 : ℝ) ^ (j : ℕ))⁻¹ := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [harg, hexp]
  exact (div_eq_mul_inv _ _).symm

/-- Helper (tag k7q2): the dyadic piece is the difference of two `section4Block`
blocks with dyadic cutoff exponents. -/
private theorem upperTDyadicPiece_eq_sub_k7q2 (ε m n : ℝ) (a b : ℝ → ℕ → ℝ)
    (x : ℝ) (hx : 1 < x) (j : ℕ) (k : ℕ) :
    upperTDyadicPiece ε m n a b j x k =
      section4Block (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) m n a b x k -
        section4Block (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) m n a b x k := by
  have hx0 : 0 < x := by linarith
  have hγ : 0 < x ^ (ε / 12) := Real.rpow_pos_of_pos hx0 _
  have hshift1 : x ^ ((ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) / 12) =
      x ^ (ε / 12) / (2 : ℝ) ^ (j : ℕ) := rpow_shift_cutoff_k7q2 (x := x) (ε := ε) hx j
  have hshift2 : x ^ ((ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) / 12) =
      x ^ (ε / 12) / (2 : ℝ) ^ (j + 1) := by
    have := rpow_shift_cutoff_k7q2 (x := x) (ε := ε) hx (j + 1)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  unfold upperTDyadicPiece section4Block auxiliaryConvolution tapered
  simp only
  rw [hshift1, hshift2]
  have hr := fun l => rough_piece_eq_diff_k7q2 l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (x ^ (ε / 12)) hγ j
  -- show the two convolution expressions are equal after replacing the last factor
  have hconv : finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
      (fun l => ∑ d ∈ (l.divisors.filter (fun d : ℕ =>
          d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
            (d : ℝ) ≤ x ^ (ε / 12))).filter
          (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j),
        (ArithmeticFunction.moebius d : ℝ)) k =
      finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
        (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
          (x ^ (ε / 12) / (2 : ℝ) ^ (j : ℕ))) k -
      finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
        (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
          (x ^ (ε / 12) / (2 : ℝ) ^ (j + 1))) k := by
    rw [← finiteConvolution_sub_k7q2]
    congr 1
    funext l
    exact hr l
  calc
    taper x k * finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
        (fun l => ∑ d ∈ (l.divisors.filter (fun d : ℕ =>
            d ∣ Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
              (d : ℝ) ≤ x ^ (ε / 12))).filter
            (fun d : ℕ => ⌊Real.logb 2 (x ^ (ε / 12) / d)⌋₊ = j),
          (ArithmeticFunction.moebius d : ℝ)) k
      = taper x k * (finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
          (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
            (x ^ (ε / 12) / (2 : ℝ) ^ (j : ℕ))) k -
        finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
          (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
            (x ^ (ε / 12) / (2 : ℝ) ^ (j + 1))) k) := by rw [hconv]
    _ = taper x k * finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
          (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
            (x ^ (ε / 12) / (2 : ℝ) ^ (j : ℕ))) k -
        taper x k * finiteConvolution (x ^ m) (x ^ n) (a x) (b x)
          (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
            (x ^ (ε / 12) / (2 : ℝ) ^ (j + 1))) k := by ring

/-- Helper (tag k7q2): conjugation turns the negative-height sum into the positive-height
sum for the inverse character. -/
private theorem norm_piece_sum_neg_eq_pos_k7q2 (x : ℝ) (c : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (c k : ℂ) * (χ⁻¹) (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
  have : NeZero q := ⟨by omega⟩
  rw [← Complex.norm_conj]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : 1 ≤ k := by
    have h1 := (Finset.mem_Ioc.mp hk).1
    omega
  have hkne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkarg : ((k : ℂ)).arg ≠ Real.pi := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg k)]
    exact Real.pi_pos.ne
  have hcpow : (starRingEnd ℂ) ((k : ℂ) ^ Thm4.half (-t)) = (k : ℂ) ^ Thm4.half t := by
    have h1 := Complex.conj_cpow (k : ℂ) (Thm4.half t) hkarg
    rw [map_natCast] at h1
    have h2 : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
      simp [Thm4.half, map_ofNat]
    rw [h2] at h1
    exact h1.symm
  rw [map_div₀, map_mul, Complex.conj_ofReal, hcpow]
  congr 2
  exact MulChar.star_apply' χ (k : ZMod q)


/-- Helper (tag k7q2): critical line term factorization, copied from the imported
elementary development. -/
private theorem critical_line_term_k7q2 (n : ℕ) (hn : 0 < (n : ℝ)) (a b : ℂ) (t : ℝ) :
    (a / (n : ℂ) ^ (1 / 2 : ℂ)) * b *
      Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I) =
      a * b / (n : ℂ) ^ Thm4.half t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.cpow_def_of_ne_zero hn0, div_eq_mul_inv,
    ← Complex.exp_neg, Thm4.half, ← Complex.natCast_log]
  calc
    _ = a * b * (Complex.exp (-(Real.log n : ℂ) * (1 / 2)) *
        Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I)) := by
      push_cast
      ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Helper (tag k7q2): norm square of a coefficient divided by the square root of `n`. -/
private theorem critical_line_coefficient_norm_sq_k7q2 (n : ℕ) (hn : 0 < (n : ℝ)) (a : ℂ) :
    ‖a / (n : ℂ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖a‖ ^ 2 / (n : ℝ) := by
  have hr : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = n := by
    rw [pow_two, ← Real.rpow_add hn]
    norm_num
  simp only [norm_div,
    Complex.norm_natCast_cpow_of_re_ne_zero n (by norm_num : (1 / 2 : ℂ).re ≠ 0)]
  rw [show (1 / 2 : ℂ).re = (1 : ℝ) / 2 by norm_num]
  rw [div_pow, hr]

/-- Helper (tag k7q2): sum of `τ(n)^k` up to `N` is at most `N (1+log N)^(2^k)`. -/
private theorem divisor_power_sum_le_k7q2 (k N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (((n.divisors.card : ℕ) : ℝ) ^ k)) ≤
      (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := by
  have hH := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le k N
  have hsum : (∑ n ∈ Finset.Icc 1 N, (((n.divisors.card : ℕ) : ℝ) ^ k)) ≤
      (N : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment k N := by
    simp only [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hnonneg : 0 ≤ ((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ) := by positivity
    calc (((n.divisors.card : ℕ) : ℝ) ^ k)
        = (n : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) := by
          field_simp [hnpos.ne']
      _ ≤ (N : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ k / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hnonneg
  calc _ ≤ (N : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment k N := hsum
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N)

/-- Helper (tag k7q2): finite discrete Holder inequality with exponents `(2, 4, 4)`. -/
private theorem finset_holder_244_k7q2 (S : Finset ℝ) (a b c : ℝ → ℝ)
    (ha : ∀ t ∈ S, 0 ≤ a t) (hb : ∀ t ∈ S, 0 ≤ b t) (hc : ∀ t ∈ S, 0 ≤ c t) :
    (∑ t ∈ S, a t * b t * c t) ≤
      (∑ t ∈ S, a t ^ 2) ^ (1 / 2 : ℝ) *
        (∑ t ∈ S, b t ^ 4) ^ (1 / 4 : ℝ) *
        (∑ t ∈ S, c t ^ 4) ^ (1 / 4 : ℝ) := by
  have hA0 : 0 ≤ ∑ t ∈ S, a t ^ 2 := Finset.sum_nonneg (fun t ht => sq_nonneg _)
  have hB0 : 0 ≤ ∑ t ∈ S, b t ^ 4 := Finset.sum_nonneg (fun t ht => by positivity)
  have hC0 : 0 ≤ ∑ t ∈ S, c t ^ 4 := Finset.sum_nonneg (fun t ht => by positivity)
  have h1 : (∑ t ∈ S, a t * b t * c t) ≤
      Real.sqrt (∑ t ∈ S, a t ^ 2) * Real.sqrt (∑ t ∈ S, (b t * c t) ^ 2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt S (fun t => a t) (fun t => b t * c t)
    simpa only [mul_assoc] using this
  have h2 : (∑ t ∈ S, (b t * c t) ^ 2) ≤
      Real.sqrt (∑ t ∈ S, b t ^ 4) * Real.sqrt (∑ t ∈ S, c t ^ 4) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun t => b t ^ 2) (fun t => c t ^ 2)
    have e : (∑ t ∈ S, (b t * c t) ^ 2) = ∑ t ∈ S, b t ^ 2 * c t ^ 2 := by
      apply Finset.sum_congr rfl; intro t _; ring
    have eb : (∑ t ∈ S, (b t ^ 2) ^ 2) = ∑ t ∈ S, b t ^ 4 := by
      apply Finset.sum_congr rfl; intro t _; ring
    have ec : (∑ t ∈ S, (c t ^ 2) ^ 2) = ∑ t ∈ S, c t ^ 4 := by
      apply Finset.sum_congr rfl; intro t _; ring
    rw [← e, eb, ec] at h
    exact h
  have hsqrt : Real.sqrt (∑ t ∈ S, (b t * c t) ^ 2) ≤
      Real.sqrt (Real.sqrt (∑ t ∈ S, b t ^ 4) * Real.sqrt (∑ t ∈ S, c t ^ 4)) := by
    apply Real.sqrt_le_sqrt h2
  have h3 : Real.sqrt (Real.sqrt (∑ t ∈ S, b t ^ 4) * Real.sqrt (∑ t ∈ S, c t ^ 4)) =
      (∑ t ∈ S, b t ^ 4) ^ (1 / 4 : ℝ) * (∑ t ∈ S, c t ^ 4) ^ (1 / 4 : ℝ) := by
    simp only [Real.sqrt_eq_rpow]
    rw [Real.mul_rpow (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hC0 _)]
    rw [← Real.rpow_mul hB0, ← Real.rpow_mul hC0]
    have e1 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    simp only [e1]
  have hsqrtA : Real.sqrt (∑ t ∈ S, a t ^ 2) =
      (∑ t ∈ S, a t ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  calc (∑ t ∈ S, a t * b t * c t)
      ≤ Real.sqrt (∑ t ∈ S, a t ^ 2) * Real.sqrt (∑ t ∈ S, (b t * c t) ^ 2) := h1
    _ ≤ Real.sqrt (∑ t ∈ S, a t ^ 2) *
          Real.sqrt (Real.sqrt (∑ t ∈ S, b t ^ 4) * Real.sqrt (∑ t ∈ S, c t ^ 4)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = (∑ t ∈ S, a t ^ 2) ^ (1 / 2 : ℝ) *
          ((∑ t ∈ S, b t ^ 4) ^ (1 / 4 : ℝ) * (∑ t ∈ S, c t ^ 4) ^ (1 / 4 : ℝ)) := by
        rw [hsqrtA, h3]
    _ = _ := by ring

/-- Helper (tag k7q2): the character polynomial with coefficients `A n / sqrt n` is the
Dirichlet sum with coefficients `A n`. -/
private theorem characterPolynomial_eq_div_k7q2 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (A : ℕ → ℂ) (N : ℕ) (u : ℝ) :
    LeanLab.BHP1997.Gallagher605.characterPolynomial χ
        (fun n => A n / (n : ℂ) ^ (1 / 2 : ℂ)) N u =
      ∑ n ∈ Finset.Icc 1 N, A n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half u := by
  unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact critical_line_term_k7q2 n hnpos (A n) (χ (n : ZMod q)) u

/-- Helper (tag k7q2): discrete mean square for a Dirichlet polynomial over the square-root
weighted character polynomial, at shifted heights `v - t`. -/
private theorem sampled_dirichlet_L2_k7q2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ → ℂ) (N : ℕ) (S : Finset ℝ) (v T0 : ℝ) (hT0 : 0 ≤ T0)
    (hspace : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|)
    (hheight : ∀ t ∈ S, |v - t| ≤ T0) :
    (∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, A n * χ (n : ZMod q) /
        (n : ℂ) ^ Thm4.half (v - t)‖ ^ 2) ≤
      4 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ) := by
  classical
  let a : ℕ → ℂ := fun n => A n / (n : ℂ) ^ (1 / 2 : ℂ)
  let Sfun : DirichletCharacter ℂ q → Finset ℝ :=
    fun ψ => if ψ = χ then S.image (fun t : ℝ => v - t) else ∅
  have hsp : ∀ ψ, (↑(Sfun ψ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
    intro ψ
    by_cases hψ : ψ = χ
    · simp only [Sfun, if_pos hψ]
      intro s hs u hu hsu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have htw : t ≠ w := by
        intro h
        apply hsu
        rw [h]
      have h := hspace t ht w hw htw
      rw [show (v - t) - (v - w) = w - t by ring, abs_sub_comm]
      exact h
    · simp [Sfun, hψ]
  have hht : ∀ ψ t, t ∈ Sfun ψ → |t| ≤ T0 := by
    intro ψ t ht
    by_cases hψ : ψ = χ
    · simp only [Sfun, if_pos hψ] at ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      exact hheight w hw
    · simp [Sfun, hψ] at ht
  have hmain := LeanLab.BHP1997.SplitDecomp488a830.leaf_sampled_hybrid_mean_value q N a
    Sfun hT0 hsp hht
  have hterm : ∀ ψ : DirichletCharacter ℂ q,
      (∑ s ∈ Sfun ψ, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial ψ a N s‖ ^ 2) =
        if ψ = χ then
          (∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, A n * χ (n : ZMod q) /
            (n : ℂ) ^ Thm4.half (v - t)‖ ^ 2)
        else 0 := by
    intro ψ
    by_cases hψ : ψ = χ
    · subst hψ
      simp only [Sfun, if_pos rfl]
      rw [Finset.sum_image (by intro t _ w _ h; linarith)]
      apply Finset.sum_congr rfl
      intro t ht
      rw [characterPolynomial_eq_div_k7q2]
    · simp [Sfun, hψ]
  have hsel : (∑ ψ : DirichletCharacter ℂ q, ∑ s ∈ Sfun ψ,
      ‖LeanLab.BHP1997.Gallagher605.characterPolynomial ψ a N s‖ ^ 2) =
      ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, A n * χ (n : ZMod q) /
        (n : ℂ) ^ Thm4.half (v - t)‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ)]
    rw [Finset.sum_eq_single χ]
    · simp
    · intro ψ _ hψ; simp [hψ]
    · intro h; exact absurd (Finset.mem_univ χ) h
  have hrhs : (4 * Real.pi ^ 3) *
      (∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2) =
      4 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 N,
        ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ) := by
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnorm : ‖a n‖ ^ 2 = ‖A n‖ ^ 2 / (n : ℝ) :=
      critical_line_coefficient_norm_sq_k7q2 n hnpos (A n)
    dsimp only [a]
    rw [hnorm]
    ring
  rw [← hsel, ← hrhs]
  exact hmain

set_option Elab.async false in
set_option maxHeartbeats 1000000 in
/-- Helper (tag k7q2): discrete fourth moment of a single Dirichlet L-function on a
well-spaced set, with a polynomial factor `q^5`. -/
private theorem chi_fourth_discrete_k7q2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℝ) (T : ℝ), 3 ≤ T →
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
      (∀ t ∈ S, |t| ≤ T) →
      (∑ t ∈ S, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤
        C * (q : ℝ) ^ 5 * T * (1 + Real.log ((q : ℝ) * T)) ^ 50 := by
  classical
  obtain ⟨C0, hC0, hsamp⟩ :=
    LeanLab.BHP1997.SplitDecomp488a830.primitive_fourth_samples
  refine ⟨C0, hC0, ?_⟩
  intro q _ χ S T hT hspace hheight
  let d := χ.conductor
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdpos : 0 < d := by
    have hqpos : 0 < q := NeZero.pos q
    cases Nat.eq_zero_or_pos d with
    | inl h0 =>
      rw [h0] at hdvd
      exact absurd (Nat.eq_zero_of_zero_dvd hdvd) hqpos.ne'
    | inr h => exact h
  haveI : NeZero d := ⟨hdpos.ne'⟩
  let χp : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hprim : χp.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let Sfun : DirichletCharacter ℂ d → Finset ℝ := fun ψ => if ψ = χp then S else ∅
  have hsp : ∀ ψ, (↑(Sfun ψ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
    intro ψ
    by_cases hψ : ψ = χp
    · simp only [Sfun, if_pos hψ]
      intro s hs u hu hsu
      exact hspace s hs u hu hsu
    · simp [Sfun, hψ]
  have hht : ∀ ψ t, t ∈ Sfun ψ → |t| ≤ T := by
    intro ψ t ht
    by_cases hψ : ψ = χp
    · simp only [Sfun, if_pos hψ] at ht
      exact hheight t ht
    · simp [Sfun, hψ] at ht
  have hprim_sum := hsamp d T hT Sfun hsp hht
  have hχp_sum : (∑ t ∈ S, ‖χp.LFunction (Thm4.half t)‖ ^ 4) ≤
      C0 * (d : ℝ) * T * (1 + Real.log ((d : ℝ) * T)) ^ 50 := by
    have heq : (∑ ψ : DirichletCharacter ℂ d, ∑ t ∈ Sfun ψ,
        if ψ.IsPrimitive then ‖ψ.LFunction (Thm4.half t)‖ ^ 4 else 0) =
        ∑ t ∈ S, ‖χp.LFunction (Thm4.half t)‖ ^ 4 := by
      have hsingle : (∑ ψ : DirichletCharacter ℂ d, ∑ t ∈ Sfun ψ,
          if ψ.IsPrimitive then ‖ψ.LFunction (Thm4.half t)‖ ^ 4 else 0) =
          ∑ t ∈ Sfun χp,
            if χp.IsPrimitive then ‖χp.LFunction (Thm4.half t)‖ ^ 4 else 0 := by
        apply Finset.sum_eq_single χp
        · intro ψ _ hψ
          simp [Sfun, hψ]
        · intro h
          exact absurd (Finset.mem_univ χp) h
      rw [hsingle]
      simp [Sfun, hprim]
    rw [heq] at hprim_sum
    exact hprim_sum
  have hchange : χp.changeLevel hdvd = χ := χ.changeLevel_primitiveCharacter
  have hpt : ∀ t ∈ S,
      ‖χ.LFunction (Thm4.half t)‖ ^ 4 ≤
        (((q / d).divisors.card : ℕ) : ℝ) ^ 4 * ‖χp.LFunction (Thm4.half t)‖ ^ 4 := by
    intro t ht
    have h := LeanLab.BHP1997.SplitDecomp488a830.leaf_induced_critical_line hdvd χp t
    rw [hchange] at h
    calc ‖χ.LFunction (Thm4.half t)‖ ^ 4
        ≤ ((((q / d).divisors.card : ℕ) : ℝ) *
            ‖χp.LFunction (Thm4.half t)‖) ^ 4 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h 4
      _ = (((q / d).divisors.card : ℕ) : ℝ) ^ 4 * ‖χp.LFunction (Thm4.half t)‖ ^ 4 := by
          rw [mul_pow]
  have hsum_le : (∑ t ∈ S, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤
      (((q / d).divisors.card : ℕ) : ℝ) ^ 4 * ∑ t ∈ S, ‖χp.LFunction (Thm4.half t)‖ ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have hcard_le : (((q / d).divisors.card : ℕ) : ℝ) ≤ (q : ℝ) := by
    have h1 : (q / d).divisors.card ≤ q / d := Nat.card_divisors_le_self (q / d)
    have h2 : q / d ≤ q := Nat.div_le_self q d
    exact_mod_cast h1.trans h2
  have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hdvd
  have hlog_le : 1 + Real.log ((d : ℝ) * T) ≤ 1 + Real.log ((q : ℝ) * T) := by
    have hTpos : 0 < T := by linarith
    have hmul : (d : ℝ) * T ≤ (q : ℝ) * T :=
      mul_le_mul_of_nonneg_right hd_le_q hTpos.le
    have hdTpos : 0 < (d : ℝ) * T := mul_pos (by exact_mod_cast hdpos) hTpos
    exact add_le_add (le_refl 1) (Real.log_le_log hdTpos hmul)
  have hpow_le : (1 + Real.log ((d : ℝ) * T)) ^ 50 ≤
      (1 + Real.log ((q : ℝ) * T)) ^ 50 := by
    have hbase : 0 ≤ 1 + Real.log ((d : ℝ) * T) := by
      have hTpos : 0 < T := by linarith
      have hdTge : 1 ≤ (d : ℝ) * T := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        have hT1 : (1 : ℝ) ≤ T := by linarith
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (d : ℝ) * T := mul_le_mul hd1 hT1 (by norm_num) (by linarith)
      exact add_nonneg zero_le_one (Real.log_nonneg hdTge)
    exact pow_le_pow_left₀ hbase hlog_le 50
  have hcard4 : (((q / d).divisors.card : ℕ) : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hcard_le 4
  have hnonneg_prim : 0 ≤ ∑ t ∈ S, ‖χp.LFunction (Thm4.half t)‖ ^ 4 :=
    Finset.sum_nonneg (fun t _ => by positivity)
  have hnonneg_T : 0 ≤ C0 * (d : ℝ) * T * (1 + Real.log ((d : ℝ) * T)) ^ 50 := by
    have hTpos : 0 < T := by linarith
    have hlogbase : 0 ≤ 1 + Real.log ((d : ℝ) * T) := by
      have hdTge : 1 ≤ (d : ℝ) * T := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
        have hT1 : (1 : ℝ) ≤ T := by linarith
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (d : ℝ) * T := mul_le_mul hd1 hT1 (by norm_num) (by linarith)
      exact add_nonneg zero_le_one (Real.log_nonneg hdTge)
    positivity
  calc (∑ t ∈ S, ‖χ.LFunction (Thm4.half t)‖ ^ 4)
      ≤ (((q / d).divisors.card : ℕ) : ℝ) ^ 4 *
          ∑ t ∈ S, ‖χp.LFunction (Thm4.half t)‖ ^ 4 := hsum_le
    _ ≤ (q : ℝ) ^ 4 * (C0 * (d : ℝ) * T * (1 + Real.log ((d : ℝ) * T)) ^ 50) :=
        mul_le_mul hcard4 hχp_sum hnonneg_prim (by positivity)
    _ ≤ (q : ℝ) ^ 4 * (C0 * (q : ℝ) * T * (1 + Real.log ((q : ℝ) * T)) ^ 50) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hTpos : 0 < T := by linarith
        have hlogbase : 0 ≤ 1 + Real.log ((d : ℝ) * T) := by
          have hdTge : 1 ≤ (d : ℝ) * T := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
            have hT1 : (1 : ℝ) ≤ T := by linarith
            calc (1 : ℝ) = 1 * 1 := by norm_num
              _ ≤ (d : ℝ) * T := mul_le_mul hd1 hT1 (by norm_num) (by linarith)
          exact add_nonneg zero_le_one (Real.log_nonneg hdTge)
        have hlogbaseq : 0 ≤ 1 + Real.log ((q : ℝ) * T) := by
          have hdTge : 1 ≤ (d : ℝ) * T := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
            have hT1 : (1 : ℝ) ≤ T := by linarith
            calc (1 : ℝ) = 1 * 1 := by norm_num
              _ ≤ (d : ℝ) * T := mul_le_mul hd1 hT1 (by norm_num) (by linarith)
          have hqT : (d : ℝ) * T ≤ (q : ℝ) * T :=
            mul_le_mul_of_nonneg_right hd_le_q hTpos.le
          exact add_nonneg zero_le_one (Real.log_nonneg (le_trans hdTge hqT))
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_q hC0.le) hTpos.le
        · exact hpow_le
        · positivity
        · positivity
    _ = C0 * (q : ℝ) ^ 5 * T * (1 + Real.log ((q : ℝ) * T)) ^ 50 := by ring


/-- Helper (tag k7q2): reindex a double Dirichlet sum over a product of index sets by the
product index. -/
private theorem pair_sum_cpow_eq_k7q2 {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Mset Dset : Finset ℕ) (f g : ℕ → ℂ) (N : ℕ)
    (hposM : ∀ m ∈ Mset, 0 < m) (hposD : ∀ d ∈ Dset, 0 < d)
    (hN : ∀ m ∈ Mset, ∀ d ∈ Dset, m * d ≤ N) (u : ℂ) :
    (∑ m ∈ Mset, ∑ d ∈ Dset,
        f m * g d * ψ ((m * d : ℕ) : ZMod q) * (((m * d : ℕ) : ℂ) ^ (-u))) =
      ∑ n ∈ Finset.Icc 1 N,
        (∑ p ∈ (Mset ×ˢ Dset).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
          f p.1 * g p.2) * ψ (n : ZMod q) * ((n : ℂ) ^ (-u)) := by
  classical
  let S := Mset ×ˢ Dset
  have hlhs : (∑ m ∈ Mset, ∑ d ∈ Dset,
        f m * g d * ψ ((m * d : ℕ) : ZMod q) * (((m * d : ℕ) : ℂ) ^ (-u))) =
      ∑ p ∈ S, f p.1 * g p.2 * ψ (((p.1 * p.2 : ℕ) : ZMod q)) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-u)) := by
    dsimp only [S]
    rw [Finset.sum_product]
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨hm, hd⟩ := Finset.mem_product.mp hp
    have hmpos := hposM p.1 hm
    have hdpos := hposD p.2 hd
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hmpos hdpos, hN p.1 hm p.2 hd⟩
  rw [hlhs]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
  rw [hpn]

/-- Helper (tag k7q2): product of two Dirichlet sums as one double sum. -/
private theorem sum_mul_sum_dirichlet_k7q2 {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (S T : Finset ℕ) (f g : ℕ → ℂ) (s : ℂ) :
    (∑ a ∈ S, f a * ψ (a : ZMod q) * (a : ℂ) ^ (-s)) *
        (∑ b ∈ T, g b * ψ (b : ZMod q) * (b : ℂ) ^ (-s)) =
      ∑ p ∈ S ×ˢ T, f p.1 * g p.2 * ψ (((p.1 * p.2 : ℕ) : ZMod q)) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) := by
  classical
  rw [Finset.sum_mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hψ : ψ (a : ZMod q) * ψ (b : ZMod q) = ψ (((a * b : ℕ) : ZMod q)) := by
    rw [← map_mul]
    congr 1
    push_cast
    ring
  have hpow : ((a * b : ℕ) : ℂ) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) := by
    rw [Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow a b (-s)
  calc f a * ψ (a : ZMod q) * (a : ℂ) ^ (-s) *
        (g b * ψ (b : ZMod q) * (b : ℂ) ^ (-s))
      = f a * g b * (ψ (a : ZMod q) * ψ (b : ZMod q)) *
          ((a : ℂ) ^ (-s) * (b : ℂ) ^ (-s)) := by ring
    _ = f a * g b * ψ (((a * b : ℕ) : ZMod q)) *
          ((a * b : ℕ) : ℂ) ^ (-s) := by rw [hψ, ← hpow]

/-- Helper (tag k7q2): elementary logarithmic bound `1 + log y ≤ 33 y^(1/32)`. -/
private theorem one_add_log_le_rpow_k7q2 {y : ℝ} (hy : 1 ≤ y) :
    1 + Real.log y ≤ 33 * y ^ (1 / 32 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hlogeq : Real.log y = 32 * Real.log (y ^ (1 / 32 : ℝ)) := by
    rw [Real.log_rpow hy0]
    ring
  have hlog_le : Real.log (y ^ (1 / 32 : ℝ)) ≤ y ^ (1 / 32 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 _)
  have hone : 1 ≤ y ^ (1 / 32 : ℝ) := Real.one_le_rpow hy (by norm_num)
  calc 1 + Real.log y = 1 + 32 * Real.log (y ^ (1 / 32 : ℝ)) := by rw [hlogeq]
    _ ≤ 1 + 32 * (y ^ (1 / 32 : ℝ) - 1) := by linarith
    _ = 32 * y ^ (1 / 32 : ℝ) - 31 := by ring
    _ ≤ 33 * y ^ (1 / 32 : ℝ) := by nlinarith

/-- Helper (tag k7q2): eventual log-power absorption. -/
private theorem eventually_one_add_log_rpow_le_k7q2 (N δ : ℝ) (hN : 0 ≤ N) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 + Real.log x) ^ N ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 * N) hδ).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
  have hx0 : 0 < x := (Real.exp_pos 2).trans_le hx2
  have hl2 : 2 ≤ Real.log x := by
    have h' := Real.log_le_log (Real.exp_pos 2) hx2
    rwa [Real.log_exp] at h'
  have hl0 : 0 ≤ Real.log x := by linarith
  have h1 : Real.log x ^ (2 * N) ≤ x ^ δ := by
    have hx' := hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hl0 _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hx'
    exact hx'
  have hbase : 1 + Real.log x ≤ (Real.log x) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hsq : 0 ≤ (Real.log x - 2) * Real.log x := mul_nonneg (by linarith) hl0
    nlinarith
  have h2 : (1 + Real.log x) ^ N ≤ ((Real.log x) ^ (2 : ℝ)) ^ N :=
    Real.rpow_le_rpow (by positivity) hbase hN
  rw [← Real.rpow_mul hl0] at h2
  exact h2.trans h1


/-- Helper (tag k7q2): bound on the coefficient of a product of two divisor-bounded
finite Dirichlet polynomials. -/
private theorem pair_coeff_norm_bound_k7q2 {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (f g : ℕ → ℂ) (hf : ∀ m, 0 < m → ‖f m‖ ≤ ((m.divisors.card : ℕ) : ℝ) ^ Bf)
    (hg : ∀ d, 0 < d → ‖g d‖ ≤ ((d.divisors.card : ℕ) : ℝ) ^ Bg)
    (S T : Finset ℕ) (hSpos : ∀ a ∈ S, 0 < a) (hTpos : ∀ b ∈ T, 0 < b)
    {n : ℕ} (hn : n ≠ 0) :
    ‖∑ p ∈ (S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2‖ ≤
      ((n.divisors.card : ℕ) : ℝ) ^ (Bf + Bg + 1) := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hτ1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
  have hτ0 : (0 : ℝ) < ((n.divisors.card : ℕ) : ℝ) := by linarith
  have hterm : ∀ p ∈ (S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
      ‖f p.1 * g p.2‖ ≤
        ((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg := by
    intro p hp
    obtain ⟨hpST, hpn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hpST
    have hp1pos := hSpos p.1 hpa
    have hp2pos := hTpos p.2 hpb
    have h1div : p.1 ∣ n := ⟨p.2, hpn.symm⟩
    have h2div : p.2 ∣ n := ⟨p.1, by rw [mul_comm]; exact hpn.symm⟩
    have h1 : ((p.1.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn h1div)
    have h2 : ((p.2.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn h2div)
    rw [norm_mul]
    exact mul_le_mul ((hf p.1 hp1pos).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hBf))
      ((hg p.2 hp2pos).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hBg))
      (norm_nonneg _) (Real.rpow_nonneg hτ0.le _)
  have hcard : ((((S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℕ) : ℝ) ≤
      ((n.divisors.card : ℕ) : ℝ) := by
    have hc : ((S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card ≤ n.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, hn⟩
      · intro p hp p' hp' h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hp'
        have hp1 : p.1 = p'.1 := h
        have hp10 : p.1 ≠ 0 := (hSpos p.1 hp.1.1).ne'
        have h2 : p.2 = p'.2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp10)
          rw [hp.2, hp1, hp'.2]
        exact Prod.ext hp1 h2
    exact_mod_cast hc
  calc ‖∑ p ∈ (S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2‖
      ≤ ∑ p ∈ (S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), ‖f p.1 * g p.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ (S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
          ((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg :=
        Finset.sum_le_sum hterm
    _ = ((((S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℕ) : ℝ) *
          (((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n.divisors.card : ℕ) : ℝ) *
          (((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.rpow_nonneg hτ0.le _))
    _ = ((n.divisors.card : ℕ) : ℝ) ^ (Bf + Bg + 1) := by
        rw [Real.rpow_add hτ0, Real.rpow_add hτ0, Real.rpow_one]
        ring


/-- Helper (tag k7q2): discrete mean square bound for the `M` factor of the dyadic
piece, uniformly in the shift `v`. -/
private theorem Mfun_discrete_sq_bound_k7q2
    (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : 4 * B + 4 ≤ (KB : ℝ))
    (x : ℝ) (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (ε m : ℝ) (hε : 0 < ε) (hm : 0 ≤ m)
    (hMub2 : 2 * x ^ (m + ε / 12) ≤ x ^ 2)
    (a : ℝ → ℕ → ℝ) (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Mset Dset : Finset ℕ)
    (hMpos : ∀ m' ∈ Mset, 0 < m')
    (hMub : ∀ m' ∈ Mset, (m' : ℝ) ≤ 2 * x ^ m)
    (hDpos : ∀ d ∈ Dset, 0 < d)
    (hDub : ∀ d ∈ Dset, (d : ℝ) ≤ x ^ (ε / 12))
    (S : Finset ℝ) (v T0 : ℝ) (hT0 : 0 ≤ T0)
    (hspace : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|)
    (hheight : ∀ t ∈ S, |v - t| ≤ T0) :
    (∑ t ∈ S,
      ‖∑ m' ∈ Mset, ∑ d ∈ Dset,
        (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
          ψ ((m' * d : ℕ) : ZMod q) *
          (((m' * d : ℕ) : ℂ) ^ (-(Thm4.half (v - t))))‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * (2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) *
        (T0 + 1 + 2 * x ^ (m + ε / 12)) *
        (1 + Real.log x) ^ (2 ^ KB + 2) := by
  classical
  have hx0 : 0 < x := by linarith
  let N_M : ℕ := ⌊2 * x ^ (m + ε / 12)⌋₊
  have hxpow1 : 1 ≤ 2 * x ^ (m + ε / 12) := by
    have h1 : 1 ≤ x ^ (m + ε / 12) := Real.one_le_rpow hx (by positivity)
    linarith
  have hNM1 : 1 ≤ N_M := by
    dsimp only [N_M]
    exact Nat.le_floor (by exact_mod_cast hxpow1)
  have hNMpos : 0 < N_M := by omega
  have hNMle : (N_M : ℝ) ≤ 2 * x ^ (m + ε / 12) := Nat.floor_le (by positivity)
  have hMdm_le : ∀ m' ∈ Mset, ∀ d ∈ Dset, m' * d ≤ N_M := by
    intro m' hm' d hd
    apply Nat.le_floor
    have hm'R := hMub m' hm'
    have hdR := hDub d hd
    have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hMpos m' hm'
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hDpos d hd
    rw [Nat.cast_mul]
    calc (m' : ℝ) * (d : ℝ)
        ≤ (2 * x ^ m) * x ^ (ε / 12) :=
          mul_le_mul hm'R hdR hdpos.le (by positivity)
      _ = 2 * (x ^ m * x ^ (ε / 12)) := by ring
      _ = 2 * x ^ (m + ε / 12) := by rw [← Real.rpow_add hx0]
  let A : ℕ → ℂ := fun n =>
    ∑ p ∈ (Mset ×ˢ Dset).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
      (a x p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)
  have hMfun_eq : ∀ τ : ℝ,
      (∑ m' ∈ Mset, ∑ d ∈ Dset,
        (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
          ψ ((m' * d : ℕ) : ZMod q) *
          (((m' * d : ℕ) : ℂ) ^ (-(Thm4.half τ)))) =
      ∑ n ∈ Finset.Icc 1 N_M, A n * ψ (n : ZMod q) / (n : ℂ) ^ Thm4.half τ := by
    intro τ
    have hpair := pair_sum_cpow_eq_k7q2 ψ Mset Dset
      (fun m' : ℕ => (a x m' : ℂ))
      (fun d : ℕ => (ArithmeticFunction.moebius d : ℂ))
      N_M hMpos hDpos hMdm_le (Thm4.half τ)
    rw [hpair]
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnne : (n : ℂ) ≠ 0 := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have : n ≠ 0 := by omega
      exact_mod_cast this
    rw [show (n : ℂ) ^ (-(Thm4.half τ)) = ((n : ℂ) ^ Thm4.half τ)⁻¹ from
      Complex.cpow_neg _ _]
    rw [div_eq_mul_inv]
  have hMbound := sampled_dirichlet_L2_k7q2 ψ A N_M S v T0 hT0 hspace hheight
  have hA_bound : ∀ n ∈ Finset.Icc 1 N_M,
      ‖A n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ (B + 1) := by
    intro n hn
    have hnne : n ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    have hf : ∀ m' : ℕ, 0 < m' → ‖(a x m' : ℂ)‖ ≤ ((m'.divisors.card : ℕ) : ℝ) ^ B := by
      intro m' hm'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact ha x m'
    have hg : ∀ d : ℕ, 0 < d →
        ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ ((d.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
      intro d hd
      rw [Complex.norm_intCast, Real.rpow_zero]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hthis := pair_coeff_norm_bound_k7q2 hB le_rfl (fun m' : ℕ => (a x m' : ℂ))
      (fun d : ℕ => (ArithmeticFunction.moebius d : ℂ)) hf hg Mset Dset hMpos hDpos hnne
    have hthis' : ‖A n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ (B + 0 + 1) := hthis
    simpa only [add_zero] using hthis'
  have hKB' : 2 * (B + 1) ≤ (KB : ℝ) := by linarith
  have hA_sq : ∀ n ∈ Finset.Icc 1 N_M,
      ‖A n‖ ^ 2 ≤ ((n.divisors.card : ℕ) : ℝ) ^ KB := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hτ1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by
        have := (Finset.mem_Icc.mp hn).1; omega))
    have hsq := pow_le_pow_left₀ (norm_nonneg (A n)) (hA_bound n hn) 2
    have heq : (((n.divisors.card : ℕ) : ℝ) ^ (B + 1)) ^ 2 =
        ((n.divisors.card : ℕ) : ℝ) ^ (2 * (B + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hle : ((n.divisors.card : ℕ) : ℝ) ^ (2 * (B + 1)) ≤
        ((n.divisors.card : ℕ) : ℝ) ^ KB := by
      have hh := Real.rpow_le_rpow_of_exponent_le hτ1 hKB'
      rwa [Real.rpow_natCast] at hh
    exact hsq.trans (heq.le.trans hle)
  have hlogNM0 : 0 ≤ Real.log (N_M : ℝ) := Real.log_nonneg (by exact_mod_cast hNM1)
  have hlogNM_le : Real.log (N_M : ℝ) ≤ 2 * Real.log x := by
    have hNMposR : 0 < (N_M : ℝ) := by exact_mod_cast hNMpos
    have hle : (N_M : ℝ) ≤ x ^ 2 := hNMle.trans hMub2
    have h := Real.log_le_log hNMposR hle
    rwa [Real.log_pow] at h
  have hlogNM_two : 1 + Real.log (N_M : ℝ) ≤ 2 * (1 + Real.log x) := by
    linarith
  -- energy bound
  have hsum_term : ∀ n ∈ Finset.Icc 1 N_M,
      (1 + Real.log n ^ 2) ≤ (1 + Real.log (N_M : ℝ)) ^ 2 := by
    intro n hn
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnRle : (n : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hln0 : 0 ≤ Real.log n := Real.log_nonneg hnR1
    have hlnle : Real.log n ≤ Real.log (N_M : ℝ) := Real.log_le_log (by linarith) hnRle
    have hsq : (Real.log n) ^ 2 ≤ (Real.log (N_M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hln0 hlnle 2
    nlinarith
  have hτmoment := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le KB N_M
  have hsum_energy : (∑ n ∈ Finset.Icc 1 N_M,
      ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ)) ≤
      (1 + Real.log (N_M : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N_M) *
        (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB) := by
    have h1 : (∑ n ∈ Finset.Icc 1 N_M,
        ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N_M,
          ((q : ℝ) * (T0 + 1) + n) * ((1 + Real.log (N_M : ℝ)) ^ 2) *
            (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnpos : 0 < (n : ℝ) := by linarith
      have hfac := hsum_term n hn
      have hAsq := hA_sq n hn
      have hnonneg : 0 ≤ ((q : ℝ) * (T0 + 1) + n) := by positivity
      calc ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ)
          = ((q : ℝ) * (T0 + 1) + n) * ((1 + Real.log n ^ 2) * (‖A n‖ ^ 2 / (n : ℝ))) := by ring
        _ ≤ ((q : ℝ) * (T0 + 1) + n) *
              (((1 + Real.log (N_M : ℝ)) ^ 2) *
                (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hnonneg
            exact mul_le_mul hfac (div_le_div_of_nonneg_right hAsq (by positivity))
              (by positivity) (by positivity)
        _ = ((q : ℝ) * (T0 + 1) + n) * ((1 + Real.log (N_M : ℝ)) ^ 2) *
              (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) := by ring
    have h2 : (∑ n ∈ Finset.Icc 1 N_M,
          ((q : ℝ) * (T0 + 1) + n) * ((1 + Real.log (N_M : ℝ)) ^ 2) *
            (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ))) =
        ((1 + Real.log (N_M : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            (∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) +
           ∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB) := by
      have hterm : ∀ n ∈ Finset.Icc 1 N_M,
          ((q : ℝ) * (T0 + 1) + n) * ((1 + Real.log (N_M : ℝ)) ^ 2) *
              (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) =
          ((1 + Real.log (N_M : ℝ)) ^ 2) *
            (((q : ℝ) * (T0 + 1)) *
                (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) +
              ((n.divisors.card : ℕ) : ℝ) ^ KB) := by
        intro n hn
        have hnposR : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        field_simp [hnposR.ne']
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : (∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB) ≤
        (N_M : ℝ) * (∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hnposR : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hle : (n : ℝ) ≤ (N_M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hnn : 0 ≤ ((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ) := by positivity
      calc ((n.divisors.card : ℕ) : ℝ) ^ KB
          = (n : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) := by
            field_simp [hnposR.ne']
        _ ≤ (N_M : ℝ) * (((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hnn
    have h4 : ((∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ))) =
        LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N_M := by
      simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
    calc _ ≤ _ := h1
      _ = ((1 + Real.log (N_M : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            (∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB / (n : ℝ)) +
           ∑ n ∈ Finset.Icc 1 N_M, ((n.divisors.card : ℕ) : ℝ) ^ KB) := h2
      _ ≤ ((1 + Real.log (N_M : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N_M +
           (N_M : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N_M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [h4]
          · rw [← h4]
            exact h3
      _ = (1 + Real.log (N_M : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N_M) *
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N_M := by ring
      _ ≤ (1 + Real.log (N_M : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N_M) *
            (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB) := by
          apply mul_le_mul_of_nonneg_left hτmoment
          positivity
  have hlogpow : (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB + 2) ≤
      (2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2) := by
    have hbase0 : 0 ≤ 1 + Real.log (N_M : ℝ) := by linarith
    calc (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB + 2)
        ≤ (2 * (1 + Real.log x)) ^ (2 ^ KB + 2) :=
          pow_le_pow_left₀ hbase0 hlogNM_two (2 ^ KB + 2)
      _ = (2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2) := by rw [mul_pow]
  have hlin : (q : ℝ) * (T0 + 1) + (N_M : ℝ) ≤
      (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    nlinarith [hNMle]
  calc (∑ t ∈ S,
        ‖∑ m' ∈ Mset, ∑ d ∈ Dset,
          (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
            ψ ((m' * d : ℕ) : ZMod q) *
            (((m' * d : ℕ) : ℂ) ^ (-(Thm4.half (v - t))))‖ ^ 2)
      = ∑ t ∈ S,
          ‖∑ n ∈ Finset.Icc 1 N_M, A n * ψ (n : ZMod q) /
            (n : ℂ) ^ Thm4.half (v - t)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hMfun_eq (v - t)]
    _ ≤ 4 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 N_M,
          ((q : ℝ) * (T0 + 1) + n) * (1 + Real.log n ^ 2) * ‖A n‖ ^ 2 / (n : ℝ) := hMbound
    _ ≤ 4 * Real.pi ^ 3 *
          ((1 + Real.log (N_M : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N_M) *
            (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB)) := by
        apply mul_le_mul_of_nonneg_left hsum_energy (by positivity)
    _ ≤ 4 * Real.pi ^ 3 *
          ((2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
            (1 + Real.log x) ^ (2 ^ KB + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (1 + Real.log (N_M : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N_M) *
              (1 + Real.log (N_M : ℝ)) ^ (2 ^ KB)
            = ((1 + Real.log (N_M : ℝ)) ^ (2 ^ KB + 2)) *
                ((q : ℝ) * (T0 + 1) + N_M) := by
              rw [pow_add]; ring
          _ ≤ ((2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2)) *
                ((q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12))) :=
              mul_le_mul hlogpow hlin (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
                (1 + Real.log x) ^ (2 ^ KB + 2) := by ring
    _ = _ := by ring


/-- Helper (tag k7q2): discrete fourth moment bound for the `N` factor of the dyadic
piece, uniformly in the shift `v`. -/
private theorem Nfun_fourth_bound_k7q2
    (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : 4 * B + 4 ≤ (KB : ℝ))
    (x : ℝ) (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (ε n : ℝ) (hε : 0 < ε) (hn : 0 ≤ n)
    (hNub2 : 4 * x ^ (2 * n) ≤ x ^ 2)
    (b : ℝ → ℕ → ℝ) (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q)
    (Nset : Finset ℕ)
    (hNpos : ∀ n' ∈ Nset, 0 < n')
    (hNub : ∀ n' ∈ Nset, (n' : ℝ) ≤ 2 * x ^ n)
    (S : Finset ℝ) (v T0 : ℝ) (hT0 : 0 ≤ T0)
    (hspace : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|)
    (hheight : ∀ t ∈ S, |v - t| ≤ T0) :
    (∑ t ∈ S,
      ‖∑ n' ∈ Nset,
        (b x n' : ℂ) * ψ (n' : ZMod q) *
          (((n' : ℕ) : ℂ) ^ (-(Thm4.half (v - t))))‖ ^ 4) ≤
      (4 * Real.pi ^ 3) * (2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) *
        (T0 + 1 + 4 * x ^ (2 * n)) *
        (1 + Real.log x) ^ (2 ^ KB + 2) := by
  classical
  have hx0 : 0 < x := by linarith
  let N2 : ℕ := ⌊4 * x ^ (2 * n)⌋₊
  have hN2ge : 1 ≤ 4 * x ^ (2 * n) := by
    have h1 : 1 ≤ x ^ (2 * n) := Real.one_le_rpow hx (by positivity)
    linarith
  have hN21 : 1 ≤ N2 := by
    dsimp only [N2]
    exact Nat.le_floor (by exact_mod_cast hN2ge)
  have hN2pos : 0 < N2 := by omega
  have hN2le : (N2 : ℝ) ≤ 4 * x ^ (2 * n) := Nat.floor_le (by positivity)
  have hNprod_le : ∀ n1 ∈ Nset, ∀ n2 ∈ Nset, n1 * n2 ≤ N2 := by
    intro n1 h1 n2 h2
    apply Nat.le_floor
    have h1R := hNub n1 h1
    have h2R := hNub n2 h2
    have h1pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast hNpos n1 h1
    have h2pos : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast hNpos n2 h2
    rw [Nat.cast_mul]
    calc (n1 : ℝ) * (n2 : ℝ)
        ≤ (2 * x ^ n) * (2 * x ^ n) := mul_le_mul h1R h2R h2pos.le (by positivity)
      _ = 4 * (x ^ n * x ^ n) := by ring
      _ = 4 * x ^ (2 * n) := by rw [← Real.rpow_add hx0]; congr 2; ring
  let Cc : ℕ → ℂ := fun k =>
    ∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => p.1 * p.2 = k),
      (b x p.1 : ℂ) * (b x p.2 : ℂ)
  have hNpoly_eq : ∀ τ : ℝ,
      (∑ n' ∈ Nset, (b x n' : ℂ) * ψ (n' : ZMod q) *
        (((n' : ℕ) : ℂ) ^ (-(Thm4.half τ)))) ^ 2 =
      ∑ k ∈ Finset.Icc 1 N2, Cc k * ψ (k : ZMod q) / (k : ℂ) ^ Thm4.half τ := by
    intro τ
    have hmul := sum_mul_sum_dirichlet_k7q2 ψ Nset Nset
      (fun n' : ℕ => (b x n' : ℂ)) (fun n' : ℕ => (b x n' : ℂ)) (Thm4.half τ)
    rw [pow_two, hmul]
    have hmaps : ∀ p ∈ Nset ×ˢ Nset, p.1 * p.2 ∈ Finset.Icc 1 N2 := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hp1 := hNpos p.1 h1
      have hp2 := hNpos p.2 h2
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1 hp2, hNprod_le p.1 h1 p.2 h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkne : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hsub : (∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => p.1 * p.2 = k),
        (b x p.1 : ℂ) * (b x p.2 : ℂ) * ψ (((p.1 * p.2 : ℕ) : ZMod q)) *
          (((p.1 * p.2 : ℕ) : ℂ) ^ (-(Thm4.half τ)))) =
        Cc k * ψ (k : ZMod q) * (k : ℂ) ^ (-(Thm4.half τ)) := by
      have hcongr : (∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => p.1 * p.2 = k),
          (b x p.1 : ℂ) * (b x p.2 : ℂ) * ψ (((p.1 * p.2 : ℕ) : ZMod q)) *
            (((p.1 * p.2 : ℕ) : ℂ) ^ (-(Thm4.half τ)))) =
          ∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => p.1 * p.2 = k),
            ((b x p.1 : ℂ) * (b x p.2 : ℂ)) *
              (ψ (k : ZMod q) * (k : ℂ) ^ (-(Thm4.half τ))) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpk : p.1 * p.2 = k := (Finset.mem_filter.mp hp).2
        rw [hpk]
        ring
      rw [hcongr, ← Finset.sum_mul]
      dsimp only [Cc]
      ring
    rw [hsub]
    rw [show (k : ℂ) ^ (-(Thm4.half τ)) = ((k : ℂ) ^ Thm4.half τ)⁻¹ from
      Complex.cpow_neg _ _]
    rw [div_eq_mul_inv]
  have hNbound := sampled_dirichlet_L2_k7q2 ψ Cc N2 S v T0 hT0 hspace hheight
  have hC_bound : ∀ k ∈ Finset.Icc 1 N2,
      ‖Cc k‖ ≤ ((k.divisors.card : ℕ) : ℝ) ^ (B + B + 1) := by
    intro k hk
    have hkne : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hf : ∀ n' : ℕ, 0 < n' → ‖(b x n' : ℂ)‖ ≤ ((n'.divisors.card : ℕ) : ℝ) ^ B := by
      intro n' hn'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hb x n'
    exact pair_coeff_norm_bound_k7q2 hB hB
      (fun n' : ℕ => (b x n' : ℂ)) (fun n' : ℕ => (b x n' : ℂ))
      hf hf Nset Nset hNpos hNpos hkne
  have hKB' : 2 * (B + B + 1) ≤ (KB : ℝ) := by linarith
  have hC_sq : ∀ k ∈ Finset.Icc 1 N2,
      ‖Cc k‖ ^ 2 ≤ ((k.divisors.card : ℕ) : ℝ) ^ KB := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hτ1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hkpos.ne')
    have hsq := pow_le_pow_left₀ (norm_nonneg (Cc k)) (hC_bound k hk) 2
    have heq : (((k.divisors.card : ℕ) : ℝ) ^ (B + B + 1)) ^ 2 =
        ((k.divisors.card : ℕ) : ℝ) ^ (2 * (B + B + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hle : ((k.divisors.card : ℕ) : ℝ) ^ (2 * (B + B + 1)) ≤
        ((k.divisors.card : ℕ) : ℝ) ^ KB := by
      have hh := Real.rpow_le_rpow_of_exponent_le hτ1 hKB'
      rwa [Real.rpow_natCast] at hh
    exact hsq.trans (heq.le.trans hle)
  have hlogN20 : 0 ≤ Real.log (N2 : ℝ) := Real.log_nonneg (by exact_mod_cast hN21)
  have hlogN2_le : Real.log (N2 : ℝ) ≤ 2 * Real.log x := by
    have hpos : 0 < (N2 : ℝ) := by exact_mod_cast hN2pos
    have hle : (N2 : ℝ) ≤ x ^ 2 := hN2le.trans hNub2
    have h := Real.log_le_log hpos hle
    rwa [Real.log_pow] at h
  have hlogN2_two : 1 + Real.log (N2 : ℝ) ≤ 2 * (1 + Real.log x) := by linarith
  have hsum_term : ∀ k ∈ Finset.Icc 1 N2,
      (1 + Real.log k ^ 2) ≤ (1 + Real.log (N2 : ℝ)) ^ 2 := by
    intro k hk
    have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkRle : (k : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hl0 : 0 ≤ Real.log k := Real.log_nonneg hkR1
    have hl1 : Real.log k ≤ Real.log (N2 : ℝ) := Real.log_le_log (by linarith) hkRle
    have hsq : (Real.log k) ^ 2 ≤ (Real.log (N2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hl0 hl1 2
    nlinarith
  have hτmoment := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le KB N2
  have hsum_energy : (∑ k ∈ Finset.Icc 1 N2,
      ((q : ℝ) * (T0 + 1) + k) * (1 + Real.log k ^ 2) * ‖Cc k‖ ^ 2 / (k : ℝ)) ≤
      (1 + Real.log (N2 : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N2) *
        (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB) := by
    have h1 : (∑ k ∈ Finset.Icc 1 N2,
        ((q : ℝ) * (T0 + 1) + k) * (1 + Real.log k ^ 2) * ‖Cc k‖ ^ 2 / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 N2,
          ((q : ℝ) * (T0 + 1) + k) * ((1 + Real.log (N2 : ℝ)) ^ 2) *
            (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hpos : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hfac := hsum_term k hk
      have hCsq := hC_sq k hk
      have hnonneg : 0 ≤ ((q : ℝ) * (T0 + 1) + k) := by positivity
      calc ((q : ℝ) * (T0 + 1) + k) * (1 + Real.log k ^ 2) * ‖Cc k‖ ^ 2 / (k : ℝ)
          = ((q : ℝ) * (T0 + 1) + k) * ((1 + Real.log k ^ 2) * (‖Cc k‖ ^ 2 / (k : ℝ))) := by ring
        _ ≤ ((q : ℝ) * (T0 + 1) + k) *
              (((1 + Real.log (N2 : ℝ)) ^ 2) *
                (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hnonneg
            exact mul_le_mul hfac (div_le_div_of_nonneg_right hCsq (by positivity))
              (by positivity) (by positivity)
        _ = ((q : ℝ) * (T0 + 1) + k) * ((1 + Real.log (N2 : ℝ)) ^ 2) *
              (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) := by ring
    have h2 : (∑ k ∈ Finset.Icc 1 N2,
          ((q : ℝ) * (T0 + 1) + k) * ((1 + Real.log (N2 : ℝ)) ^ 2) *
            (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ))) =
        ((1 + Real.log (N2 : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            (∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) +
           ∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB) := by
      have hterm : ∀ k ∈ Finset.Icc 1 N2,
          ((q : ℝ) * (T0 + 1) + k) * ((1 + Real.log (N2 : ℝ)) ^ 2) *
              (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) =
          ((1 + Real.log (N2 : ℝ)) ^ 2) *
            (((q : ℝ) * (T0 + 1)) *
                (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) +
              ((k.divisors.card : ℕ) : ℝ) ^ KB) := by
        intro k hk
        have hkposR : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        field_simp [hkposR.ne']
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : (∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB) ≤
        (N2 : ℝ) * (∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkposR : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hle : (k : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hnn : 0 ≤ ((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ) := by positivity
      calc ((k.divisors.card : ℕ) : ℝ) ^ KB
          = (k : ℝ) * (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) := by
            field_simp [hkposR.ne']
        _ ≤ (N2 : ℝ) * (((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hnn
    have h4 : (∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) =
        LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N2 := by
      simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
    calc _ ≤ _ := h1
      _ = ((1 + Real.log (N2 : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            (∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB / (k : ℝ)) +
           ∑ k ∈ Finset.Icc 1 N2, ((k.divisors.card : ℕ) : ℝ) ^ KB) := h2
      _ ≤ ((1 + Real.log (N2 : ℝ)) ^ 2) *
          (((q : ℝ) * (T0 + 1)) *
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N2 +
           (N2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [h4]
          · rw [← h4]
            exact h3
      _ = (1 + Real.log (N2 : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N2) *
            LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment KB N2 := by ring
      _ ≤ (1 + Real.log (N2 : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N2) *
            (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB) := by
          apply mul_le_mul_of_nonneg_left hτmoment
          positivity
  have hlogpow : (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB + 2) ≤
      (2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2) := by
    have hbase0 : 0 ≤ 1 + Real.log (N2 : ℝ) := by linarith
    calc (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB + 2)
        ≤ (2 * (1 + Real.log x)) ^ (2 ^ KB + 2) :=
          pow_le_pow_left₀ hbase0 hlogN2_two (2 ^ KB + 2)
      _ = (2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2) := by rw [mul_pow]
  have hlin : (q : ℝ) * (T0 + 1) + (N2 : ℝ) ≤
      (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    nlinarith [hN2le]
  calc (∑ t ∈ S,
        ‖∑ n' ∈ Nset,
          (b x n' : ℂ) * ψ (n' : ZMod q) *
            (((n' : ℕ) : ℂ) ^ (-(Thm4.half (v - t))))‖ ^ 4)
      = ∑ t ∈ S,
          ‖(∑ n' ∈ Nset, (b x n' : ℂ) * ψ (n' : ZMod q) *
            (((n' : ℕ) : ℂ) ^ (-(Thm4.half (v - t))))) ^ 2‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [norm_pow]
        ring
    _ = ∑ t ∈ S,
          ‖∑ k ∈ Finset.Icc 1 N2, Cc k * ψ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (v - t)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hNpoly_eq (v - t)]
    _ ≤ 4 * Real.pi ^ 3 * ∑ k ∈ Finset.Icc 1 N2,
          ((q : ℝ) * (T0 + 1) + k) * (1 + Real.log k ^ 2) * ‖Cc k‖ ^ 2 / (k : ℝ) := hNbound
    _ ≤ 4 * Real.pi ^ 3 *
          ((1 + Real.log (N2 : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N2) *
            (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB)) := by
        apply mul_le_mul_of_nonneg_left hsum_energy (by positivity)
    _ ≤ 4 * Real.pi ^ 3 *
          ((2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
            (1 + Real.log x) ^ (2 ^ KB + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (1 + Real.log (N2 : ℝ)) ^ 2 * ((q : ℝ) * (T0 + 1) + N2) *
              (1 + Real.log (N2 : ℝ)) ^ (2 ^ KB)
            = ((1 + Real.log (N2 : ℝ)) ^ (2 ^ KB + 2)) *
                ((q : ℝ) * (T0 + 1) + N2) := by
              rw [pow_add]; ring
          _ ≤ ((2 : ℝ) ^ (2 ^ KB + 2) * (1 + Real.log x) ^ (2 ^ KB + 2)) *
                ((q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n))) :=
              mul_le_mul hlogpow hlin (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 ^ KB + 2) * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
                (1 + Real.log x) ^ (2 ^ KB + 2) := by ring
    _ = _ := by ring

/-- Helper (tag k7q2): elementary constant bound `3/2 ≤ 16^(2/5)`. -/
private theorem three_halves_le_16_rpow_k7q2 : (3 / 2 : ℝ) ≤ (16 : ℝ) ^ ((2 : ℝ) / 5) := by
  have h : ((3 / 2 : ℝ) ^ 5) ≤ ((16 : ℝ) ^ 2) := by norm_num
  have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have e1 : (((3 / 2 : ℝ) ^ 5) ^ (1 / 5 : ℝ)) = (3 / 2 : ℝ) := by
    have h5 : ((5 : ℕ) : ℝ) * (1 / 5) = 1 := by norm_num
    rw [← Real.rpow_natCast (3 / 2 : ℝ) 5, ← Real.rpow_mul (by norm_num), h5, Real.rpow_one]
  have e2 : (((16 : ℝ) ^ 2) ^ (1 / 5 : ℝ)) = (16 : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast (16 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rwa [e1, e2] at h2

/-- Helper (tag k7q2): wrapper for `chi_fourth_discrete_k7q2` at shifted heights `v - t`. -/
private theorem chi_fourth_shifted_k7q2 (C4 : ℝ)
    (hC4 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℝ) (T : ℝ), 3 ≤ T →
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
      (∀ t ∈ S, |t| ≤ T) →
      (∑ t ∈ S, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤
        C4 * (q : ℝ) ^ 5 * T * (1 + Real.log ((q : ℝ) * T)) ^ 50)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℝ) (v T0 : ℝ)
    (hT0 : 3 ≤ T0)
    (hspace : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|)
    (hheight : ∀ t ∈ S, |v - t| ≤ T0) :
    (∑ t ∈ S, ‖χ.LFunction (Thm4.half (v - t))‖ ^ 4) ≤
      C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
  classical
  have hsum : (∑ h ∈ S.image (fun t : ℝ => v - t), ‖χ.LFunction (Thm4.half h)‖ ^ 4) =
      ∑ t ∈ S, ‖χ.LFunction (Thm4.half (v - t))‖ ^ 4 :=
    Finset.sum_image (fun t _ u _ h => by linarith)
  rw [← hsum]
  refine hC4 q χ (S.image (fun t : ℝ => v - t)) T0 hT0 ?_ ?_
  · intro a' ha' b' hb' hab'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb'
    have htu : t ≠ u := by intro h; exact hab' (by rw [h])
    have h := hspace t ht u hu htu
    rw [show v - t - (v - u) = u - t by ring, abs_sub_comm]
    exact h
  · intro a' ha'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha'
    exact hheight t ht

/-- Helper (tag k7q2): a real divisor exponent bounded by a natural one. -/
private theorem coeff_tau_le_k7q2 {B : ℝ} {KB : ℕ} (hB : 0 ≤ B) (hKB : B ≤ (KB : ℝ))
    {n : ℕ} (hn : 0 < n) :
    (((n.divisors.card : ℕ) : ℝ) ^ B) ≤ (((n.divisors.card : ℕ) : ℝ) ^ KB) := by
  have hτ1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
    have hpos : 0 < n.divisors.card := Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn.ne')
    exact_mod_cast hpos
  calc (((n.divisors.card : ℕ) : ℝ) ^ B) ≤ (((n.divisors.card : ℕ) : ℝ) ^ (KB : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hτ1 hKB
    _ = (((n.divisors.card : ℕ) : ℝ) ^ KB) := Real.rpow_natCast _ _

/-- Helper (tag k7q2): harmonic divisor sum over a set of integers up to `x`. -/
private theorem sum_tau_div_le_k7q2 (k : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (hS : ∀ n ∈ S, (n : ℝ) ≤ x) :
    (∑ n ∈ S, (((n.divisors.card : ℕ) : ℝ) ^ k) / (n : ℝ)) ≤ (1 + Real.log x) ^ (2 ^ k) := by
  have hx0 : 0 < x := by linarith
  have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hpos n hn, Nat.le_floor (hS n hn)⟩
  calc (∑ n ∈ S, (((n.divisors.card : ℕ) : ℝ) ^ k) / (n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((n.divisors.card : ℕ) : ℝ) ^ k) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
    _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment k ⌊x⌋₊ := by
        simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
    _ ≤ (1 + Real.log (⌊x⌋₊ : ℝ)) ^ (2 ^ k) :=
        LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le k ⌊x⌋₊
    _ ≤ (1 + Real.log x) ^ (2 ^ k) := by
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
        have h2 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
        have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h2
        have hlog0' : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg h1
        apply pow_le_pow_left₀ (by linarith)
        have hpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
        have hle := Real.log_le_log hpos hfl
        linarith

/-- Helper (tag k7q2): Cauchy-Schwarz bound for `τ^k / sqrt n` over `n ≤ x^a`. -/
private theorem sum_rtau_le_k7q2 (k : ℕ) (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n) (hS : ∀ n ∈ S, (n : ℝ) ≤ x ^ a) :
    (∑ n ∈ S, (((n.divisors.card : ℕ) : ℝ) ^ k) / (n : ℝ) ^ (1 / 2 : ℝ))
      ≤ x ^ (a / 2) * (1 + Real.log x) ^ (2 ^ (2 * k)) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have hSx : ∀ n ∈ S, (n : ℝ) ≤ x := by
    intro n hn
    have hxa : x ^ a ≤ x := by
      calc x ^ a ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx ha1
        _ = x := Real.rpow_one x
    exact (hS n hn).trans hxa
  have hcard : (S.card : ℝ) ≤ x ^ a := by
    have hposxa : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le a
    have hsub : S ⊆ Finset.Icc 1 ⌊x ^ a⌋₊ := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨hpos n hn, Nat.le_floor (hS n hn)⟩
    have h1 : S.card ≤ ⌊x ^ a⌋₊ := by
      calc S.card ≤ (Finset.Icc 1 ⌊x ^ a⌋₊).card := Finset.card_le_card hsub
        _ = ⌊x ^ a⌋₊ := by rw [Nat.card_Icc]; simp
    have h1R : (S.card : ℝ) ≤ (⌊x ^ a⌋₊ : ℝ) := by exact_mod_cast h1
    have h2 : (⌊x ^ a⌋₊ : ℝ) ≤ x ^ a := Nat.floor_le hposxa
    exact h1R.trans h2
  let f : ℕ → ℝ := fun n => (((n.divisors.card : ℕ) : ℝ) ^ k) / (n : ℝ) ^ (1 / 2 : ℝ)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S f (fun _ : ℕ => (1 : ℝ))
  have hone : (∑ i ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
  have hcs' : (∑ n ∈ S, f n) ≤ Real.sqrt (∑ n ∈ S, f n ^ 2) * Real.sqrt (S.card : ℝ) := by
    have h1 : (∑ n ∈ S, f n * 1) = ∑ n ∈ S, f n := by simp
    rw [h1, hone] at hcs
    exact hcs
  have hf2 : (∑ n ∈ S, f n ^ 2) ≤ (1 + Real.log x) ^ (2 ^ (2 * k)) := by
    have heq : (∑ n ∈ S, f n ^ 2) =
        ∑ n ∈ S, (((n.divisors.card : ℕ) : ℝ) ^ (2 * k)) / (n : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos n hn
      dsimp only [f]
      rw [div_pow]
      have hsq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
        have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hnpos.le,
          h12, Real.rpow_one]
      have hpow : ((((n.divisors.card : ℕ) : ℝ) ^ k)) ^ 2 =
          (((n.divisors.card : ℕ) : ℝ) ^ (2 * k)) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [hsq, hpow]
    rw [heq]
    exact sum_tau_div_le_k7q2 (2 * k) x hx S hpos hSx
  have hf2nn : 0 ≤ ∑ n ∈ S, f n ^ 2 := Finset.sum_nonneg (fun n _ => by positivity)
  have hcardnn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  calc (∑ n ∈ S, f n)
      ≤ Real.sqrt (∑ n ∈ S, f n ^ 2) * Real.sqrt (S.card : ℝ) := hcs'
    _ = Real.sqrt ((∑ n ∈ S, f n ^ 2) * (S.card : ℝ)) :=
        (Real.sqrt_mul hf2nn _).symm
    _ ≤ Real.sqrt ((1 + Real.log x) ^ (2 ^ (2 * k)) * x ^ a) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hf2 hcard hcardnn (by positivity)
    _ = Real.sqrt ((1 + Real.log x) ^ (2 ^ (2 * k))) * Real.sqrt (x ^ a) :=
        Real.sqrt_mul (by positivity) _
    _ ≤ (1 + Real.log x) ^ (2 ^ (2 * k)) * x ^ (a / 2) := by
        have hY0 : 0 ≤ (1 + Real.log x) ^ (2 ^ (2 * k)) := by positivity
        have hY1 : 1 ≤ (1 + Real.log x) ^ (2 ^ (2 * k)) := one_le_pow₀ hL1
        have hYle : Real.sqrt ((1 + Real.log x) ^ (2 ^ (2 * k))) ≤
            (1 + Real.log x) ^ (2 ^ (2 * k)) := by
          rw [Real.sqrt_le_left hY0]
          have h1 : 0 ≤ (1 + Real.log x) ^ (2 ^ (2 * k)) *
              ((1 + Real.log x) ^ (2 ^ (2 * k)) - 1) :=
            mul_nonneg hY0 (by linarith)
          nlinarith [h1]
        have hXeq : Real.sqrt (x ^ a) = x ^ (a / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          congr 1
          ring
        rw [hXeq]
        exact mul_le_mul hYle (le_refl _) (Real.rpow_nonneg hx0.le _) hY0
    _ = x ^ (a / 2) * (1 + Real.log x) ^ (2 ^ (2 * k)) := by ring

/-- Helper (tag k7q2): pointwise bound for the `M` factor on the critical line. -/
private theorem Mfun_norm_le_k7q2 (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : B ≤ (KB : ℝ))
    (x ε m : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) (hε20 : ε < 1 / 20)
    (hx2 : (2 : ℝ) ≤ x ^ (ε / 12)) (hm0 : 0 ≤ m) (hm1 : m + ε / 12 ≤ 1)
    (a : ℝ → ℕ → ℝ) (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (Mset Dset : Finset ℕ) (hMpos : ∀ n ∈ Mset, 0 < n)
    (hMub : ∀ n ∈ Mset, (n : ℝ) ≤ 2 * x ^ m)
    (hDpos : ∀ d ∈ Dset, 0 < d) (hDub : ∀ d ∈ Dset, (d : ℝ) ≤ x ^ (ε / 12))
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (u : ℂ) (hu : u.re = 1 / 2) :
    ‖∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
        ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-u))‖
      ≤ x ^ (m / 2 + ε / 12) * (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : ∀ m' ∈ Mset, ∀ d ∈ Dset,
      ‖(a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
          ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-u))‖
      ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) ^ (1 / 2 : ℝ) /
          (d : ℝ) ^ (1 / 2 : ℝ) := by
    intro m' hm' d hd
    have hm'pos : 0 < m' := hMpos m' hm'
    have hdpos : 0 < d := hDpos d hd
    have hmdpos : 0 < m' * d := Nat.mul_pos hm'pos hdpos
    rw [norm_mul, norm_mul, norm_mul]
    have ha_le : ‖(a x m' : ℂ)‖ ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ha x m').trans (coeff_tau_le_k7q2 hB hKB hm'pos)
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hpsi : ‖ψ ((m' * d : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have hpow : ‖(((m' * d : ℕ) : ℂ) ^ (-u))‖ = ((m' * d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos hmdpos]
      have hre : (-u).re = -(1 / 2 : ℝ) := by rw [Complex.neg_re, hu]
      rw [hre]
    have hm'0 : (0 : ℝ) ≤ (m' : ℝ) := by positivity
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hsplit : ((m' * d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        (m' : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Nat.cast_mul, Real.mul_rpow hm'0 hd0]
    rw [hpow, hsplit, Real.rpow_neg hm'0, Real.rpow_neg hd0]
    have hY0 : 0 ≤ ((m' : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hm'0 _))
        (inv_nonneg.mpr (Real.rpow_nonneg hd0 _))
    calc ‖(a x m' : ℂ)‖ * ‖(ArithmeticFunction.moebius d : ℂ)‖ *
          ‖ψ ((m' * d : ℕ) : ZMod q)‖ *
          (((m' : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹)
        ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) * 1 * 1 *
            (((m' : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul ha_le hmu (norm_nonneg _) (by positivity)) hpsi
              (norm_nonneg _) (by positivity))
            (le_refl _) hY0 (by positivity)
      _ = (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) ^ (1 / 2 : ℝ) /
            (d : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_one, mul_one, div_eq_mul_inv, div_eq_mul_inv]
          ring
  calc ‖∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
        ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-u))‖
      ≤ ∑ m' ∈ Mset, ∑ d ∈ Dset,
          ‖(a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
            ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-u))‖ := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum (fun m' hm' => norm_sum_le _ _)
    _ ≤ ∑ m' ∈ Mset, ∑ d ∈ Dset,
          (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) ^ (1 / 2 : ℝ) /
            (d : ℝ) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum (fun m' hm' => Finset.sum_le_sum (fun d hd => hterm m' hm' d hd))
    _ = (∑ m' ∈ Mset, (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) ^ (1 / 2 : ℝ)) *
          (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro m' hm'
        apply Finset.sum_congr rfl
        intro d hd
        ring
    _ ≤ (x ^ ((m + ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * KB))) *
          (x ^ ((ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * 0))) := by
        apply mul_le_mul
        · apply sum_rtau_le_k7q2 KB x hx (m + ε / 12) (by positivity) hm1 Mset hMpos
          intro nn hnn
          have h1 := hMub nn hnn
          have h2 : (2 : ℝ) * x ^ m ≤ x ^ (ε / 12) * x ^ m :=
            mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx0.le m)
          have h3 : x ^ (ε / 12) * x ^ m = x ^ (m + ε / 12) := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
          linarith
        · apply sum_rtau_le_k7q2 0 x hx (ε / 12) (by positivity) (by linarith) Dset hDpos
          intro d hd
          exact hDub d hd
        · exact Finset.sum_nonneg (fun d hd => div_nonneg (by norm_num)
            (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ)) _))
        · exact mul_nonneg (Real.rpow_nonneg hx0.le _) (by positivity)
    _ ≤ x ^ (m / 2 + ε / 12) * (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) := by
        have hxadd : x ^ ((m + ε / 12) / 2) * x ^ ((ε / 12) / 2) = x ^ (m / 2 + ε / 12) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        have hlog : (1 + Real.log x) ^ (2 ^ (2 * KB)) * (1 + Real.log x) ^ (2 ^ (2 * 0)) =
            (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) := by
          have h20 : 2 ^ (2 * 0) = 1 := by norm_num
          rw [h20, pow_one]
          exact (pow_succ (1 + Real.log x) (2 ^ (2 * KB))).symm
        have heq : (x ^ ((m + ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * KB))) *
            (x ^ ((ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * 0))) =
            x ^ (m / 2 + ε / 12) * (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) := by
          calc (x ^ ((m + ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * KB))) *
                (x ^ ((ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * 0)))
              = (x ^ ((m + ε / 12) / 2) * x ^ ((ε / 12) / 2)) *
                  ((1 + Real.log x) ^ (2 ^ (2 * KB)) *
                    (1 + Real.log x) ^ (2 ^ (2 * 0))) := by ring
            _ = _ := by rw [hxadd, hlog]
        exact le_of_eq heq

/-- Helper (tag k7q2): pointwise bound for the `N` factor on the critical line. -/
private theorem Nfun_norm_le_k7q2 (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : B ≤ (KB : ℝ))
    (x ε n : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) (hε20 : ε < 1 / 20)
    (hx2 : (2 : ℝ) ≤ x ^ (ε / 12)) (hn0 : 0 ≤ n) (hn1 : n + ε / 12 ≤ 1)
    (b : ℝ → ℕ → ℝ) (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (Nset : Finset ℕ) (hNpos : ∀ n' ∈ Nset, 0 < n')
    (hNub : ∀ n' ∈ Nset, (n' : ℝ) ≤ 2 * x ^ n)
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (u : ℂ) (hu : u.re = 1 / 2) :
    ‖∑ n' ∈ Nset, (b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-u))‖
      ≤ x ^ (n / 2 + ε / 24) * (1 + Real.log x) ^ (2 ^ (2 * KB)) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : ∀ n' ∈ Nset,
      ‖(b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-u))‖
      ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) ^ (1 / 2 : ℝ) := by
    intro n' hn'
    have hn'pos : 0 < n' := hNpos n' hn'
    rw [norm_mul, norm_mul]
    have hb_le : ‖(b x n' : ℂ)‖ ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hb x n').trans (coeff_tau_le_k7q2 hB hKB hn'pos)
    have hpsi : ‖ψ ((n' : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have hpow : ‖(((n' : ℕ) : ℂ) ^ (-u))‖ = (n' : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos hn'pos]
      have hre : (-u).re = -(1 / 2 : ℝ) := by rw [Complex.neg_re, hu]
      rw [hre]
    have hn'0 : (0 : ℝ) ≤ (n' : ℝ) := by positivity
    rw [hpow, Real.rpow_neg hn'0]
    have hY0 : 0 ≤ ((n' : ℝ) ^ (1 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hn'0 _)
    calc ‖(b x n' : ℂ)‖ * ‖ψ ((n' : ℕ) : ZMod q)‖ * ((n' : ℝ) ^ (1 / 2 : ℝ))⁻¹
        ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) * 1 * ((n' : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          exact mul_le_mul
            (mul_le_mul hb_le hpsi (norm_nonneg _) (by positivity))
            (le_refl _) hY0 (by positivity)
      _ = (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_one]
          exact (div_eq_mul_inv _ _).symm
  calc ‖∑ n' ∈ Nset, (b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-u))‖
      ≤ ∑ n' ∈ Nset,
          ‖(b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-u))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n' ∈ Nset, (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum (fun n' hn' => hterm n' hn')
    _ ≤ x ^ ((n + ε / 12) / 2) * (1 + Real.log x) ^ (2 ^ (2 * KB)) := by
        apply sum_rtau_le_k7q2 KB x hx (n + ε / 12) (by positivity) hn1 Nset hNpos
        intro nn hnn
        have h1 := hNub nn hnn
        have h2 : (2 : ℝ) * x ^ n ≤ x ^ (ε / 12) * x ^ n :=
          mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx0.le n)
        have h3 : x ^ (ε / 12) * x ^ n = x ^ (n + ε / 12) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        linarith
    _ = x ^ (n / 2 + ε / 24) * (1 + Real.log x) ^ (2 ^ (2 * KB)) := by
        congr 1
        ring

/-- Helper (tag k7q2): value at `1` for the `M` factor. -/
private theorem Mfun_one_le_k7q2 (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : B ≤ (KB : ℝ))
    (x : ℝ) (hx : 1 ≤ x)
    (a : ℝ → ℕ → ℝ) (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (Mset Dset : Finset ℕ) (hMpos : ∀ n ∈ Mset, 0 < n)
    (hMx : ∀ n ∈ Mset, (n : ℝ) ≤ x)
    (hDpos : ∀ d ∈ Dset, 0 < d) (hDx : ∀ d ∈ Dset, (d : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
        ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ (1 + Real.log x) ^ (2 ^ KB + 1) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : ∀ m' ∈ Mset, ∀ d ∈ Dset,
      ‖(a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
          ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) / (d : ℝ) := by
    intro m' hm' d hd
    have hm'pos : 0 < m' := hMpos m' hm'
    have hdpos : 0 < d := hDpos d hd
    have hmdpos : 0 < m' * d := Nat.mul_pos hm'pos hdpos
    rw [norm_mul, norm_mul, norm_mul]
    have ha_le : ‖(a x m' : ℂ)‖ ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (ha x m').trans (coeff_tau_le_k7q2 hB hKB hm'pos)
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hpsi : ‖ψ ((m' * d : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have hpow : ‖(((m' * d : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ = ((m' * d : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos hmdpos]
      simp
    have hcast : ((m' * d : ℕ) : ℝ) = (m' : ℝ) * (d : ℝ) := by push_cast; ring
    have hm'0 : (0 : ℝ) ≤ (m' : ℝ) := by positivity
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    rw [hpow, hcast, Real.mul_rpow hm'0 hd0, Real.rpow_neg hm'0, Real.rpow_neg hd0]
    rw [Real.rpow_one, Real.rpow_one]
    have hY0 : 0 ≤ (m' : ℝ)⁻¹ * (d : ℝ)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr hm'0) (inv_nonneg.mpr hd0)
    calc ‖(a x m' : ℂ)‖ * ‖(ArithmeticFunction.moebius d : ℂ)‖ *
          ‖ψ ((m' * d : ℕ) : ZMod q)‖ * ((m' : ℝ)⁻¹ * (d : ℝ)⁻¹)
        ≤ (((m'.divisors.card : ℕ) : ℝ) ^ KB) * 1 * 1 * ((m' : ℝ)⁻¹ * (d : ℝ)⁻¹) := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul ha_le hmu (norm_nonneg _) (by positivity)) hpsi
              (norm_nonneg _) (by positivity))
            (le_refl _) hY0 (by positivity)
      _ = (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) / (d : ℝ) := by
          rw [mul_one, mul_one, div_eq_mul_inv, div_eq_mul_inv]
          ring
  calc ‖∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
        ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ ∑ m' ∈ Mset, ∑ d ∈ Dset,
          ‖(a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
            ψ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum (fun m' hm' => norm_sum_le _ _)
    _ ≤ ∑ m' ∈ Mset, ∑ d ∈ Dset,
          (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum (fun m' hm' => Finset.sum_le_sum (fun d hd => hterm m' hm' d hd))
    _ = (∑ m' ∈ Mset, (((m'.divisors.card : ℕ) : ℝ) ^ KB) / (m' : ℝ)) *
          (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro m' hm'
        apply Finset.sum_congr rfl
        intro d hd
        ring
    _ ≤ (1 + Real.log x) ^ (2 ^ KB) * (1 + Real.log x) ^ (2 ^ (0 : ℕ)) := by
        apply mul_le_mul
        · exact sum_tau_div_le_k7q2 KB x hx Mset hMpos hMx
        · exact sum_tau_div_le_k7q2 0 x hx Dset hDpos hDx
        · exact Finset.sum_nonneg (fun d _ => by positivity)
        · positivity
    _ ≤ (1 + Real.log x) ^ (2 ^ KB + 1) := by
        rw [pow_zero, ← pow_add]


/-- Helper (tag k7q2): value at `1` for the `N` factor. -/
private theorem Nfun_one_le_k7q2 (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : B ≤ (KB : ℝ))
    (x : ℝ) (hx : 1 ≤ x)
    (b : ℝ → ℕ → ℝ) (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (Nset : Finset ℕ) (hNpos : ∀ n' ∈ Nset, 0 < n')
    (hNx : ∀ n' ∈ Nset, (n' : ℝ) ≤ x)
    (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖∑ n' ∈ Nset, (b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ (1 + Real.log x) ^ (2 ^ KB) := by
  classical
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hterm : ∀ n' ∈ Nset,
      ‖(b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) := by
    intro n' hn'
    have hn'pos : 0 < n' := hNpos n' hn'
    rw [norm_mul, norm_mul]
    have hb_le : ‖(b x n' : ℂ)‖ ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hb x n').trans (coeff_tau_le_k7q2 hB hKB hn'pos)
    have hpsi : ‖ψ ((n' : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have hpow : ‖(((n' : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ = (n' : ℝ) ^ (-(1 : ℝ)) := by
      rw [Complex.norm_natCast_cpow_of_pos hn'pos]
      simp
    have hn'0 : (0 : ℝ) ≤ (n' : ℝ) := by positivity
    rw [hpow, Real.rpow_neg hn'0, Real.rpow_one]
    have hY0 : 0 ≤ ((n' : ℝ))⁻¹ := inv_nonneg.mpr hn'0
    calc ‖(b x n' : ℂ)‖ * ‖ψ ((n' : ℕ) : ZMod q)‖ * ((n' : ℝ))⁻¹
        ≤ (((n'.divisors.card : ℕ) : ℝ) ^ KB) * 1 * ((n' : ℝ))⁻¹ := by
          exact mul_le_mul (mul_le_mul hb_le hpsi (norm_nonneg _) (by positivity))
            (le_refl _) hY0 (by positivity)
      _ = (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) := by
          rw [mul_one, div_eq_mul_inv]
  calc ‖∑ n' ∈ Nset, (b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-(1 : ℂ)))‖
      ≤ ∑ n' ∈ Nset, ‖(b x n' : ℂ) * ψ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-(1 : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n' ∈ Nset, (((n'.divisors.card : ℕ) : ℝ) ^ KB) / (n' : ℝ) :=
        Finset.sum_le_sum (fun n' hn' => hterm n' hn')
    _ ≤ (1 + Real.log x) ^ (2 ^ KB) := sum_tau_div_le_k7q2 KB x hx Nset hNpos hNx

/-- Helper (tag k7q2): eventual absorption of logarithms and weaker power savings. -/
private theorem absorb_k7q2 {ε A N C δ x : ℝ} (hx1 : 1 < x) (hx0 : 0 < x)
    (hA : 0 < A) (hδ : ε / 16 ≤ δ) (hC : 0 ≤ C)
    (hx : (1 + Real.log x) ^ (N + A) ≤ x ^ (ε / 16)) :
    C * x ^ ((1 / 2 : ℝ) - δ) * (1 + Real.log x) ^ N
      ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hLpos : 0 < Real.log x := Real.log_pos hx1
  have hLApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos A
  have hxsplit : x ^ ((1 / 2 : ℝ) - δ) = x ^ (1 / 2 : ℝ) * x ^ (-δ) := by
    rw [← Real.rpow_add hx0]
    congr 1
  have hlineq : (1 + Real.log x) ^ N * Real.log x ^ A ≤ (1 + Real.log x) ^ (N + A) := by
    have h1 : Real.log x ^ A ≤ (1 + Real.log x) ^ A :=
      Real.rpow_le_rpow hL0 (by linarith) hA.le
    calc (1 + Real.log x) ^ N * Real.log x ^ A
        ≤ (1 + Real.log x) ^ N * (1 + Real.log x) ^ A :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log x) N)
      _ = (1 + Real.log x) ^ (N + A) := by rw [← Real.rpow_add (by linarith)]
  have hxneg : x ^ (-δ) ≤ x ^ (-(ε / 16)) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1.le
    linarith
  have hxmul : x ^ (ε / 16) * x ^ (-(ε / 16)) = 1 := by
    rw [← Real.rpow_add hx0]
    have hz : ε / 16 + -(ε / 16) = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hkey : (1 + Real.log x) ^ N * Real.log x ^ A * x ^ (-δ) ≤ 1 := by
    have h1 : (1 + Real.log x) ^ N * Real.log x ^ A * x ^ (-δ)
        ≤ (1 + Real.log x) ^ (N + A) * x ^ (-(ε / 16)) := by
      apply mul_le_mul hlineq hxneg (Real.rpow_nonneg hx0.le _)
        (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log x) _)
    have h2 : (1 + Real.log x) ^ (N + A) * x ^ (-(ε / 16)) ≤
        x ^ (ε / 16) * x ^ (-(ε / 16)) :=
      mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
    rw [hxmul] at h2
    exact h1.trans h2
  have hRHS : C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
      = C * x ^ (1 / 2 : ℝ) * (Real.log x ^ A)⁻¹ := by
    rw [Real.rpow_neg hL0 A]
  rw [hRHS, ← div_eq_mul_inv (C * x ^ (1 / 2 : ℝ)) (Real.log x ^ A), le_div_iff₀ hLApos]
  calc C * x ^ ((1 / 2 : ℝ) - δ) * (1 + Real.log x) ^ N * Real.log x ^ A
      = C * x ^ (1 / 2 : ℝ) * ((1 + Real.log x) ^ N * Real.log x ^ A * x ^ (-δ)) := by
        rw [hxsplit]
        ring
    _ ≤ C * x ^ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hC (Real.rpow_nonneg hx0.le _))
    _ = C * x ^ (1 / 2 : ℝ) := by ring

/-- Helper (tag k7q2): separation gives a cardinality bound in a shell. -/
private theorem sep_card_le_k7q2 {H : ℝ} (hH : 1 ≤ H) {S : Finset ℝ}
    (hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ H)
    (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) :
    (S.card : ℝ) ≤ H + 1 := by
  have himg : Set.MapsTo (fun t : ℝ => ⌊t⌋) (↑S : Set ℝ)
      (↑(Finset.Icc (0 : ℤ) ⌊H⌋) : Set ℤ) := by
    intro t ht
    have htS : t ∈ S := ht
    have h0 : 0 ≤ t := (hS t htS).1
    have hle : t ≤ H := (hS t htS).2
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨by rw [← Int.natCast_floor_eq_floor h0]; exact_mod_cast Nat.zero_le _,
      le_trans (Int.floor_le_floor hle) (by simp)⟩
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋) (↑S : Set ℝ) := by
    intro t ht u hu heq
    by_contra hne
    have h1 := hsep t ht u hu hne
    have h2 : |t - u| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor heq
    linarith
  have hcard := Finset.card_le_card_of_injOn (fun t : ℝ => ⌊t⌋) himg hinj
  have hcard' : (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊H⌋).card : ℝ) := by exact_mod_cast hcard
  have hIcc : (Finset.Icc (0 : ℤ) ⌊H⌋).card = (⌊H⌋ + 1).toNat := by
    rw [Int.card_Icc]; simp
  have hnn : (0 : ℤ) ≤ ⌊H⌋ + 1 := by
    have h := Int.floor_le_floor hH
    have h1 : (1 : ℤ) ≤ ⌊H⌋ := by simpa using h
    omega
  have htoNat : ((⌊H⌋ + 1).toNat : ℝ) ≤ H + 1 := by
    have hEq : ((⌊H⌋ + 1).toNat : ℝ) = (⌊H⌋ : ℝ) + 1 := by
      have h2 : (((⌊H⌋ + 1).toNat : ℤ) : ℝ) = ((⌊H⌋ + 1 : ℤ) : ℝ) :=
        congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hnn)
      have h3 : ((⌊H⌋ + 1 : ℤ) : ℝ) = (⌊H⌋ : ℝ) + 1 := by push_cast; ring
      exact h2.trans h3
    rw [hEq]
    have hle : (⌊H⌋ : ℝ) ≤ H := Int.floor_le H
    linarith
  calc (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊H⌋).card : ℝ) := hcard'
    _ = ((⌊H⌋ + 1).toNat : ℝ) := by rw [hIcc]
    _ ≤ H + 1 := htoNat

/-- Helper (tag k7q2): reciprocal square sum over a separated shell. -/
private theorem sep_sum_inv_sq_le_k7q2 {T : ℝ} (hT : 1 ≤ T) {S : Finset ℝ}
    (hS : ∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T)
    (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) :
    (∑ t ∈ S, 1 / t ^ 2) ≤ 8 / T := by
  have hT0 : 0 < T := by linarith
  have hcard : (S.card : ℝ) ≤ T + 1 :=
    sep_card_le_k7q2 hT (fun t ht => ⟨by linarith [(hS t ht).1], (hS t ht).2⟩) hsep
  have hterm : ∀ t ∈ S, 1 / t ^ 2 ≤ 4 / T ^ 2 := by
    intro t ht
    have ht1 : T / 2 ≤ t := (hS t ht).1
    have hsq : (T / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht1 2
    have h1 : 1 / t ^ 2 ≤ 1 / (T / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
    have h2 : (1 : ℝ) / (T / 2) ^ 2 = 4 / T ^ 2 := by
      field_simp [hT0.ne']; norm_num
    linarith
  calc (∑ t ∈ S, 1 / t ^ 2) ≤ ∑ t ∈ S, 4 / T ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (4 / T ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T + 1) * (4 / T ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 / T + 4 / T ^ 2 := by field_simp [hT0.ne']
    _ ≤ 8 / T := by
        have h1 : 4 / T ^ 2 ≤ 4 / T := by
          apply div_le_div_of_nonneg_left (by norm_num) hT0
          nlinarith
        have h2 : (4 : ℝ) / T + 4 / T = 8 / T := by ring
        linarith

/-- Helper (tag k7q2): kernel estimate `(1+|v|)^(1/2)/(1+v^2) ≤ 2(1+|v|)^(-(3/2))`. -/
private theorem ker_bound_k7q2 (v : ℝ) :
    (1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2) ≤ 2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have hy : 0 < 1 + |v| := by linarith
  have hsq : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
    have h1 : (1 + |v|) ^ 2 = 1 + 2 * |v| + v ^ 2 := by rw [sq, ← sq_abs v]; ring
    have h2 : 2 * (1 + v ^ 2) - (1 + 2 * |v| + v ^ 2) = (|v| - 1) ^ 2 := by rw [← sq_abs v]; ring
    nlinarith [sq_nonneg (|v| - 1)]
  have hpos : 0 < (1 + |v|) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy _
  have h1 : (1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) = (1 + |v|) ^ 2 := by
    rw [← Real.rpow_add hy, show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_natCast _ _
  have h2 : (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ) =
      2 * (1 + v ^ 2) := by
    have e : (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + |v|) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hy]
      have hzero : -(3 / 2 : ℝ) + 3 / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero]
    calc (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ)
        = 2 * (1 + v ^ 2) * ((1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + |v|) ^ (3 / 2 : ℝ)) := by ring
      _ = 2 * (1 + v ^ 2) := by rw [e]; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + v ^ 2)]
  have hgoal : (1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (3 / 2 : ℝ) ≤
      (2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) * (1 + v ^ 2)) * (1 + |v|) ^ (3 / 2 : ℝ) := by
    rw [h1, h2]
    exact hsq
  exact (mul_le_mul_iff_of_pos_right hpos).mp hgoal

/-- Helper (tag k7q2): sharp power comparison `a^(-(5/2)) ≤ 4(1+a)^(-(3/2))` for `a ≥ 3/2`. -/
private theorem five_half_le_k7q2 {a : ℝ} (ha : 3 / 2 ≤ a) :
    a ^ (-(5 / 2 : ℝ)) ≤ 4 * (1 + a) ^ (-(3 / 2 : ℝ)) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : 1 + a ≤ (5 / 3) * a := by linarith
  have hcube : (1 + a) ^ 3 ≤ ((5 / 3) * a) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
  have h16 : (1 + a) ^ 3 ≤ 16 * a ^ 5 := by
    have hstep : ((5 / 3) * a) ^ 3 = (125 / 27) * a ^ 3 := by ring
    have ha1 : 1 ≤ a := by linarith
    have ha3 : a ^ 3 ≤ a ^ 5 := by
      calc a ^ 3 = a ^ 3 * 1 := by ring
        _ ≤ a ^ 3 * a ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_le_pow₀ ha1
        _ = a ^ 5 := by ring
    have hcoef : (125 / 27 : ℝ) * a ^ 3 ≤ 16 * a ^ 3 := by
      have : (0 : ℝ) ≤ a ^ 3 := by positivity
      nlinarith
    calc (1 + a) ^ 3 ≤ ((5 / 3) * a) ^ 3 := hcube
      _ = (125 / 27) * a ^ 3 := hstep
      _ ≤ 16 * a ^ 3 := hcoef
      _ ≤ 16 * a ^ 5 := mul_le_mul_of_nonneg_left ha3 (by norm_num)
  have hsq : ((1 + a) ^ (3 / 2 : ℝ)) ^ 2 ≤ (4 * a ^ (5 / 2 : ℝ)) ^ 2 := by
    have e1 : ((1 + a) ^ (3 / 2 : ℝ)) ^ 2 = (1 + a) ^ 3 := by
      have h32 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_natCast ((1 + a) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith),
        h32, Real.rpow_natCast]
    have e2 : (4 * a ^ (5 / 2 : ℝ)) ^ 2 = 16 * a ^ 5 := by
      rw [mul_pow]
      have e3 : (a ^ (5 / 2 : ℝ)) ^ 2 = a ^ 5 := by
        have h52 : (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
        rw [← Real.rpow_natCast (a ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul ha0,
          h52, Real.rpow_natCast]
      rw [e3]
      ring
    rw [e1, e2]
    exact h16
  have hcomp : (1 + a) ^ (3 / 2 : ℝ) ≤ 4 * a ^ (5 / 2 : ℝ) := by
    rcases le_or_gt ((1 + a) ^ (3 / 2 : ℝ)) (4 * a ^ (5 / 2 : ℝ)) with h | h
    · exact h
    · exfalso
      have hp1 : 0 ≤ (1 + a) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hp2 : 0 ≤ 4 * a ^ (5 / 2 : ℝ) := by positivity
      nlinarith
  have hinv : (4 * a ^ (5 / 2 : ℝ))⁻¹ ≤ ((1 + a) ^ (3 / 2 : ℝ))⁻¹ := by
    have h := one_div_le_one_div_of_le
      (show (0 : ℝ) < (1 + a) ^ (3 / 2 : ℝ) from Real.rpow_pos_of_pos (by linarith) _) hcomp
    simpa only [one_div] using h
  have ha_pos : 0 < a ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h16pos : 0 < (1 + a) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  calc a ^ (-(5 / 2 : ℝ)) = (a ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg ha0 (5 / 2)
    _ = 4 * (4 * a ^ (5 / 2 : ℝ))⁻¹ := by
        have hne : a ^ (5 / 2 : ℝ) ≠ 0 := ha_pos.ne'
        field_simp [hne]
    _ ≤ 4 * ((1 + a) ^ (3 / 2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 4 * (1 + a) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + a) (3 / 2)]

set_option Elab.async false in
set_option maxHeartbeats 8000000 in
/-- Helper (tag k7q2): key bound for one full block at a real cutoff parameter
at most `ε`, on one separated shell of heights in the upper range. -/
private theorem block_sum_bound_k7q2
    (B : ℝ) (hB : 0 ≤ B) (KB : ℕ) (hKB : 4 * B + 4 ≤ (KB : ℝ))
    (ε : ℝ) (hε : 0 < ε) (hε20 : ε < 1 / 20)
    (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hlg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, δ ≤ ε → ∀ T : ℝ, ∀ S : Finset ℝ,
      (∀ t ∈ S, x ^ ((0.45 - 2 * ε / 3) / 2) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) ∧ T / 2 ≤ t ∧ t ≤ T) →
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  classical
  obtain ⟨CW, hCW0, hCW⟩ := taper1_mellin_bound_strip
  obtain ⟨CD, hCD0, hCD⟩ := taper1_mellin_decay3
  obtain ⟨CL, hCLpos, hCL⟩ := LFunction_half_bound
  obtain ⟨C4, hC40, hC4⟩ := chi_fourth_discrete_k7q2
  have hm55 : m ≤ 0.55 := by
    have h1 := le_max_right (0.45 : ℝ) m
    have h2 := le_max_left (0.225 : ℝ) n
    linarith only [h1, h2, hlg]
  have hn325 : n ≤ 0.325 := by
    have h1 := le_max_left (0.45 : ℝ) m
    have h2 := le_max_right (0.225 : ℝ) n
    linarith only [h1, h2, hlg]
  have hmn : m + n ≤ 0.775 := by
    have h1 := le_max_right (0.45 : ℝ) m
    have h2 := le_max_right (0.225 : ℝ) n
    linarith only [h1, h2, hlg]
  have hm1 : m + ε / 12 ≤ 1 := by linarith only [hm55, hε20]
  have hn1 : n + ε / 12 ≤ 1 := by linarith only [hn325, hε20]
  have hKBb : B ≤ (KB : ℝ) := by linarith only [hKB, hB]
  let K : ℕ := 2 ^ KB + 2
  let Ntot : ℝ := ((2 * 2 ^ (2 * KB) + 4 * 2 ^ KB + 100 : ℕ) : ℝ) + 7 * A + 50
  have hNtot0 : 0 ≤ Ntot := by
    dsimp only [Ntot]
    positivity
  have hEv := eventually_one_add_log_rpow_le_k7q2 (Ntot + A) (ε / 16)
    (by linarith only [hNtot0, hA]) (by positivity)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (hEv.and (Filter.eventually_ge_atTop (max (Real.exp 1) 16)))
  let Cmain : ℝ := (2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
    (A + 3) ^ (50 : ℕ) * max C4 1
  let K5 : ℝ := (5 / 3 : ℝ) ^ (5 / 2 : ℝ)
  let C : ℝ := 8 * CW + (2 * CW * Cmain) / Real.pi + (4 * K5 * CD * CL) / Real.pi
  let X1 : ℝ := max (Real.exp (24 / ε)) (max (Real.exp 1) 16)
  refine ⟨C, max X0 X1, ?_⟩
  intro x hx q hq hqlog χ δ hδ T S hS hsep
  have hxX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hxX1 : X1 ≤ x := le_trans (le_max_right _ _) hx
  have hxEv : (1 + Real.log x) ^ (Ntot + A) ≤ x ^ (ε / 16) := (hX0 x hxX0).1
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hxX1)
  have hxexp1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hxX1)
  have hxe : Real.exp (24 / ε) ≤ x := le_trans (le_max_left _ _) hxX1
  have hx0 : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hxgt1 : 1 < x := by linarith only [hx16]
  have hlog1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxexp1
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log x := by linarith only [hlog1]
  have h1L0 : 0 ≤ 1 + Real.log x := by linarith only [hlog0]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hxpow2 : (2 : ℝ) ≤ x ^ (ε / 12) := by
    have h1 : Real.log (Real.exp (24 / ε)) ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxe
    rw [Real.log_exp] at h1
    have h2 : (ε / 12) * (24 / ε) ≤ Real.log x * (ε / 12) := by
      rw [mul_comm (Real.log x)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (ε / 12) * (24 / ε) = 2 := by field_simp [hε.ne']; ring
    rw [h3] at h2
    have h4 : Real.exp 2 ≤ x ^ (ε / 12) := by
      rw [Real.rpow_def_of_pos hx0]
      exact Real.exp_le_exp.mpr h2
    have h5 : (2 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num) (Real.add_one_le_exp 2)
    exact h5.trans h4
  haveI : NeZero q := ⟨by omega⟩
  have hNq : (q : ℝ) ≤ (1 + Real.log x) ^ A := by
    have h1 : Real.log x ^ A ≤ (1 + Real.log x) ^ A :=
      Real.rpow_le_rpow hlog0 (by linarith only [hlog0]) hA.le
    exact hqlog.trans h1
  let hi : ℝ := x ^ (0.45 - 2 * ε / 3)
  let T0 : ℝ := 2 * x ^ (0.45 - 2 * ε / 3)
  have hhi1 : 1 ≤ hi := by
    apply Real.one_le_rpow hx1
    linarith only [hε20]
  have hhi32 : (3 / 2 : ℝ) ≤ hi := by
    have h1 : (16 : ℝ) ^ ((2 : ℝ) / 5) ≤ x ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
    have h2 : x ^ ((2 : ℝ) / 5) ≤ x ^ (0.45 - 2 * ε / 3) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      linarith only [hε20]
    exact le_trans three_halves_le_16_rpow_k7q2 (le_trans h1 (by dsimp only [hi]; exact h2))
  have hT0_3 : 3 ≤ T0 := by
    have h1 : (3 / 2 : ℝ) ≤ x ^ (0.45 - 2 * ε / 3) := hhi32
    dsimp only [T0]
    linarith only [h1]
  have hT0pos : 0 ≤ T0 := by linarith only [hT0_3]
  let Mset : Finset ℕ := Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊
  let Nset : Finset ℕ := Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊
  let Dset : Finset ℕ := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
    (fun d : ℕ => (d : ℝ) ≤ x ^ (δ / 12))
  have hMpos : ∀ m' ∈ Mset, 0 < m' := by
    intro m' hm'
    have h1 : ⌊x ^ m⌋₊ < m' := (Finset.mem_Ioc.mp hm').1
    omega
  have hNpos : ∀ n' ∈ Nset, 0 < n' := by
    intro n' hn'
    have h1 : ⌊x ^ n⌋₊ < n' := (Finset.mem_Ioc.mp hn').1
    omega
  have hDpos : ∀ d ∈ Dset, 0 < d := by
    intro d hd
    exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hMub : ∀ m' ∈ Mset, (m' : ℝ) ≤ 2 * x ^ m := by
    intro m' hm'
    have h2 : m' ≤ ⌊2 * x ^ m⌋₊ := (Finset.mem_Ioc.mp hm').2
    have h3 : (m' : ℝ) ≤ (⌊2 * x ^ m⌋₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌊2 * x ^ m⌋₊ : ℝ) ≤ 2 * x ^ m :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le m))
    exact h3.trans h4
  have hNub : ∀ n' ∈ Nset, (n' : ℝ) ≤ 2 * x ^ n := by
    intro n' hn'
    have h2 : n' ≤ ⌊2 * x ^ n⌋₊ := (Finset.mem_Ioc.mp hn').2
    have h3 : (n' : ℝ) ≤ (⌊2 * x ^ n⌋₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌊2 * x ^ n⌋₊ : ℝ) ≤ 2 * x ^ n :=
      Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le n))
    exact h3.trans h4
  have hDub : ∀ d ∈ Dset, (d : ℝ) ≤ x ^ (ε / 12) := by
    intro d hd
    have h1 : (d : ℝ) ≤ x ^ (δ / 12) := (Finset.mem_filter.mp hd).2
    have h2 : x ^ (δ / 12) ≤ x ^ (ε / 12) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      linarith only [hδ]
    exact h1.trans h2
  have hMx : ∀ m' ∈ Mset, (m' : ℝ) ≤ x := by
    intro m' hm'
    calc (m' : ℝ) ≤ 2 * x ^ m := hMub m' hm'
      _ ≤ x ^ (ε / 12) * x ^ m := mul_le_mul_of_nonneg_right hxpow2 (Real.rpow_nonneg hx0.le m)
      _ = x ^ (m + ε / 12) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hm1
      _ = x := Real.rpow_one x
  have hNx : ∀ n' ∈ Nset, (n' : ℝ) ≤ x := by
    intro n' hn'
    calc (n' : ℝ) ≤ 2 * x ^ n := hNub n' hn'
      _ ≤ x ^ (ε / 12) * x ^ n := mul_le_mul_of_nonneg_right hxpow2 (Real.rpow_nonneg hx0.le n)
      _ = x ^ (n + ε / 12) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hn1
      _ = x := Real.rpow_one x
  have hDx : ∀ d ∈ Dset, (d : ℝ) ≤ x := by
    intro d hd
    calc (d : ℝ) ≤ x ^ (ε / 12) := hDub d hd
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε20])
      _ = x := Real.rpow_one x
  have hhalf_le : ∀ y : ℝ, 1 ≤ y → y ^ (1 / 2 : ℝ) ≤ y := by
    intro y hy
    calc y ^ (1 / 2 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
      _ = y := Real.rpow_one y
  have hquart_le : ∀ y : ℝ, 1 ≤ y → y ^ (1 / 4 : ℝ) ≤ y := by
    intro y hy
    calc y ^ (1 / 4 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
      _ = y := Real.rpow_one y
  have hMub2 : 2 * x ^ (m + ε / 12) ≤ x ^ 2 := by
    have hxhalf : (2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h16half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        have h : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        have h2 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
        rw [h, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num),
          h2, Real.rpow_one]
      have h1 : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
      rw [h16half] at h1
      linarith only [h1]
    have h2 : x ^ (m + ε / 12) ≤ x ^ (0.6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hm55, hε20])
    calc 2 * x ^ (m + ε / 12) ≤ x ^ (1 / 2 : ℝ) * x ^ (0.6 : ℝ) :=
          mul_le_mul hxhalf h2 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (1.1 : ℝ) := by
          rw [← Real.rpow_add hx0]
          congr 1
          norm_num
      _ ≤ x ^ 2 := by
          have h : x ^ (1.1 : ℝ) ≤ x ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h
  have hNub2 : 4 * x ^ (2 * n) ≤ x ^ 2 := by
    have hxhalf : (4 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h16half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        have h : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        have h2 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
        rw [h, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num),
          h2, Real.rpow_one]
      have h1 : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
      linarith only [h1, h16half]
    have h2 : x ^ (2 * n) ≤ x ^ (0.65 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hn325])
    calc 4 * x ^ (2 * n) ≤ x ^ (1 / 2 : ℝ) * x ^ (0.65 : ℝ) :=
          mul_le_mul hxhalf h2 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (1.15 : ℝ) := by
          rw [← Real.rpow_add hx0]
          congr 1
          norm_num
      _ ≤ x ^ 2 := by
          have h : x ^ (1.15 : ℝ) ≤ x ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

  let Mfun : ℂ → ℂ := fun u => ∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) *
    (ArithmeticFunction.moebius d : ℂ) * χ ((m' * d : ℕ) : ZMod q) *
    (((m' * d : ℕ) : ℂ) ^ (-u))
  let Nfun : ℂ → ℂ := fun u => ∑ n' ∈ Nset, (b x n' : ℂ) * χ ((n' : ℕ) : ZMod q) *
    ((n' : ℕ) : ℂ) ^ (-u)
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  have hM_sup : ∀ u : ℂ, u.re = 1 / 2 →
      ‖Mfun u‖ ≤ x ^ (m / 2 + ε / 12) * (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) := by
    intro u hu
    exact Mfun_norm_le_k7q2 B hB KB hKBb x ε m hx1 hε hε20 hxpow2 hm hm1 a ha
      Mset Dset hMpos hMub hDpos hDub q χ u hu
  have hN_sup : ∀ u : ℂ, u.re = 1 / 2 →
      ‖Nfun u‖ ≤ x ^ (n / 2 + ε / 24) * (1 + Real.log x) ^ (2 ^ (2 * KB)) := by
    intro u hu
    exact Nfun_norm_le_k7q2 B hB KB hKBb x ε n hx1 hε hε20 hxpow2 hn hn1 b hb
      Nset hNpos hNub q χ u hu
  have hM1 : ‖Mfun 1‖ ≤ (1 + Real.log x) ^ (2 ^ KB + 1) :=
    Mfun_one_le_k7q2 B hB KB hKBb x hx1 a ha Mset Dset hMpos hMx hDpos hDx q χ
  have hN1 : ‖Nfun 1‖ ≤ (1 + Real.log x) ^ (2 ^ KB) :=
    Nfun_one_le_k7q2 B hB KB hKBb x hx1 b hb Nset hNpos hNx q χ
  have hPfun : ∀ u : ℂ,
      (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
          (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
            ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
              (fun d : ℕ => (d : ℝ) ≤ x ^ (δ / 12)))),
        (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
          χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q)) *
          (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-u)))
      = Mfun u * Nfun u := by
    intro u
    exact (LeanLab.BHP1997.Decomp528a.Pfun_factor q χ Mset Nset Dset
      (fun m' => (a x m' : ℂ)) (fun n' => (b x n' : ℂ))
      (fun d => (ArithmeticFunction.moebius d : ℂ)) u hMpos hNpos hDpos).symm
  let Rterm : ℝ → ℂ := fun t =>
    LeanLab.BHP1997.Decomp530a.poleResidue χ * W (1 - Thm4.half (-t)) *
      (x : ℂ) ^ (1 - Thm4.half (-t)) * (Mfun 1 * Nfun 1)
  let Gv : ℝ → ℝ → ℂ := fun t v =>
    W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) * χ.LFunction (Thm4.half (v - t)) *
      (Mfun (Thm4.half (v - t)) * Nfun (Thm4.half (v - t)))
  let F : ℝ → ℝ → ℝ := fun t v =>
    ‖W ((v : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half (v - t))‖ *
      ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖
  let Fsum : ℝ → ℝ := fun v => ∑ t ∈ S, F t v
  have hrep_t : ∀ t : ℝ,
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t))
      = Rterm t + (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v := by
    intro t
    have hs : (Thm4.half (-t)).re = 1 / 2 := by simp [Thm4.half]
    have hbr := block_sum_representation hxgt1 δ m n a b q χ (Thm4.half (-t)) hs
    have hL : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-(Thm4.half (-t))))
        = ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [div_eq_mul_inv, Complex.cpow_neg]
    rw [← hL, hbr]
    have hR := hPfun (1 : ℂ)
    have hI : (∫ v : ℝ, W ((v : ℂ) * Complex.I) * (x : ℂ) ^ ((v : ℂ) * Complex.I) *
          χ.LFunction (Thm4.half (-t) + (v : ℂ) * Complex.I) *
          (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
            (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
              ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                (fun d : ℕ => (d : ℝ) ≤ x ^ (δ / 12)))),
            (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
              χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q)) *
              (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-(Thm4.half (-t) + (v : ℂ) * Complex.I)))))
        = ∫ v : ℝ, Gv t v := by
      apply congrArg (fun f : ℝ → ℂ => ∫ v : ℝ, f v)
      funext v
      have hhalf : Thm4.half (-t) + (v : ℂ) * Complex.I = Thm4.half (v - t) := by
        unfold Thm4.half
        push_cast
        ring
      rw [hhalf, hPfun (Thm4.half (v - t))]
    rw [hR, hI]
  have hnorm_t : ∀ t ∈ S,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖
      ≤ ‖Rterm t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, F t v := by
    intro t ht
    rw [hrep_t t]
    have hG : ∀ v : ℝ, ‖Gv t v‖ = F t v := by
      intro v
      have hxnorm : ‖(x : ℂ) ^ ((v : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp
      dsimp only [Gv, F]
      simp only [norm_mul, hxnorm]
      ring
    have hpi : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    calc ‖Rterm t + (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v‖
        ≤ ‖Rterm t‖ + ‖(1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Gv t v‖ := norm_add_le _ _
      _ = ‖Rterm t‖ + (1 / (2 * Real.pi)) * ‖∫ v : ℝ, Gv t v‖ := by
          have habs : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hmul : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ v : ℝ, Gv t v‖ =
              ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ * ‖∫ v : ℝ, Gv t v‖ := norm_mul _ _
          rw [hpi, hmul, habs]
      _ ≤ ‖Rterm t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, F t v := by
          have h1 : ‖∫ v : ℝ, Gv t v‖ ≤ ∫ v : ℝ, F t v := by
            calc ‖∫ v : ℝ, Gv t v‖ ≤ ∫ v : ℝ, ‖Gv t v‖ :=
                  MeasureTheory.norm_integral_le_integral_norm (Gv t)
              _ = ∫ v : ℝ, F t v := by
                  congr 1
                  funext v
                  exact hG v
          have h2 : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 h2)
  have hRes_bound : (∑ t ∈ S, ‖Rterm t‖) ≤
      8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
        (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by
    have hle : ∀ t ∈ S, ‖Rterm t‖ ≤
        CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * (1 / t ^ 2) := by
      intro t ht
      have htS := hS t ht
      have htlo : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ t := htS.1
      have ht0 : 0 ≤ t := le_trans (Real.rpow_nonneg hx0.le _) htlo
      have htpos : 0 < t := by
        have h1 : 0 < x ^ ((0.45 - 2 * ε / 3) / 2) := Real.rpow_pos_of_pos hx0 _
        linarith only [h1, htlo]
      have hWt : ‖W (1 - Thm4.half (-t))‖ ≤ CW / (1 + t ^ 2) := by
        have hre0 : 0 ≤ (1 - Thm4.half (-t)).re := by
          simp [Thm4.half]
          norm_num
        have hre1 : (1 - Thm4.half (-t)).re ≤ 1 := by
          simp [Thm4.half]
        have hb := hCW (1 - Thm4.half (-t)) hre0 hre1
        have him : (1 - Thm4.half (-t)).im = t := by
          simp [Thm4.half]
        rw [him, sq_abs] at hb
        simpa using hb
      have hxnorm : ‖(x : ℂ) ^ (1 - Thm4.half (-t))‖ = x ^ (1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        congr 1
        unfold Thm4.half
        simp
        norm_num
      have hpole := LeanLab.BHP1997.Decomp530a.poleResidue_norm_le χ
      have hMN : ‖Mfun 1 * Nfun 1‖ ≤ (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by
        rw [norm_mul]
        have hpos1 : 0 ≤ (1 + Real.log x) ^ (2 ^ KB + 1) := by positivity
        have hpos2 : 0 ≤ (1 + Real.log x) ^ (2 ^ KB) := by positivity
        calc ‖Mfun 1‖ * ‖Nfun 1‖
            ≤ (1 + Real.log x) ^ (2 ^ KB + 1) * (1 + Real.log x) ^ (2 ^ KB) :=
              mul_le_mul hM1 hN1 (norm_nonneg _) hpos1
          _ = (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by
              rw [← pow_add]
              congr 1
              omega
      have hMn0 : 0 ≤ ‖Mfun 1 * Nfun 1‖ := norm_nonneg _
      have hLP0 : 0 ≤ (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by positivity
      have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hWdiv0 : 0 ≤ CW / (1 + t ^ 2) := div_nonneg hCW0 (by positivity)
      calc ‖Rterm t‖ = ‖LeanLab.BHP1997.Decomp530a.poleResidue χ‖ *
            ‖W (1 - Thm4.half (-t))‖ * ‖(x : ℂ) ^ (1 - Thm4.half (-t))‖ *
            ‖Mfun 1 * Nfun 1‖ := by
            dsimp only [Rterm]
            simp only [norm_mul]
        _ ≤ 1 * (CW / (1 + t ^ 2)) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by
            rw [hxnorm]
            apply mul_le_mul
            · apply mul_le_mul
              · exact mul_le_mul hpole hWt (norm_nonneg _) (by norm_num)
              · exact le_rfl
              · exact hx12
              · exact mul_nonneg (by norm_num) hWdiv0
            · exact hMN
            · exact norm_nonneg _
            · exact mul_nonneg (mul_nonneg (by norm_num) hWdiv0) hx12
        _ ≤ CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * (1 / t ^ 2) := by
            have hle2 : 1 / (1 + t ^ 2) ≤ 1 / t ^ 2 := by
              apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < t ^ 2)
              linarith only [sq_nonneg t]
            have hcoef2 : 0 ≤ CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) :=
              mul_nonneg (mul_nonneg hCW0 hx12) hLP0
            have heq3 : 1 * (CW / (1 + t ^ 2)) * x ^ (1 / 2 : ℝ) *
                (1 + Real.log x) ^ (2 * 2 ^ KB + 1) =
                (CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) *
                  (1 / (1 + t ^ 2)) := by
              rw [div_eq_mul_inv]
              ring
            rw [heq3]
            calc (CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) * (1 / (1 + t ^ 2))
                ≤ (CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) * (1 / t ^ 2) :=
                  mul_le_mul_of_nonneg_left hle2 hcoef2
              _ = CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * (1 / t ^ 2) := by
                  ring
    by_cases hSempty : S = ∅
    · subst hSempty
      simp only [Finset.sum_empty]
      have hxr0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hxr1 : 0 ≤ x ^ (-((0.45 - 2 * ε / 3) / 2)) := Real.rpow_nonneg hx0.le _
      have hl0 : 0 ≤ (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by positivity
      have h8 : 0 ≤ 8 * CW := by linarith only [hCW0]
      exact mul_nonneg (mul_nonneg (mul_nonneg h8 hxr0) hxr1) hl0
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hT1 : 1 ≤ T := by
        obtain ⟨t0, ht0⟩ := hne
        have h1 : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ t0 := (hS t0 ht0).1
        have h2 : t0 ≤ T := (hS t0 ht0).2.2.2
        have hxlo : 1 ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := Real.one_le_rpow hx1 (by linarith only [hε20])
        linarith only [hxlo, h1, h2]
      have hS_T : ∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T := fun t ht =>
        ⟨(hS t ht).2.2.1, (hS t ht).2.2.2⟩
      have hsum_le : (∑ t ∈ S, ‖Rterm t‖) ≤
          CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * ∑ t ∈ S, (1 / t ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hle
      have h1 := sep_sum_inv_sq_le_k7q2 hT1 hS_T hsep
      have hTlo : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ T := by
        obtain ⟨t0, ht0⟩ := hne
        exact le_trans (hS t0 ht0).1 (hS t0 ht0).2.2.2
      have hTinv : 8 / T ≤ 8 * x ^ (-((0.45 - 2 * ε / 3) / 2)) := by
        have hposT : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hTlo
        have hposlo : 0 < x ^ ((0.45 - 2 * ε / 3) / 2) := Real.rpow_pos_of_pos hx0 _
        calc 8 / T ≤ 8 / x ^ ((0.45 - 2 * ε / 3) / 2) :=
              div_le_div_of_nonneg_left (by norm_num) hposlo hTlo
          _ = 8 * x ^ (-((0.45 - 2 * ε / 3) / 2)) := by
              rw [Real.rpow_neg hx0.le]
              ring
      calc (∑ t ∈ S, ‖Rterm t‖)
          ≤ CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * ∑ t ∈ S, (1 / t ^ 2) :=
            hsum_le
        _ ≤ CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) * (8 / T) :=
            mul_le_mul_of_nonneg_left h1
              (mul_nonneg (mul_nonneg hCW0 (Real.rpow_nonneg hx0.le _)) (by positivity))
        _ ≤ CW * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ (2 * 2 ^ KB + 1) *
              (8 * x ^ (-((0.45 - 2 * ε / 3) / 2))) :=
            mul_le_mul_of_nonneg_left hTinv
              (mul_nonneg (mul_nonneg hCW0 (Real.rpow_nonneg hx0.le _)) (by positivity))
        _ = 8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
              (1 + Real.log x) ^ (2 * 2 ^ KB + 1) := by ring
  -- continuity of the factors
  have hhalf_cont : Continuous (fun y : ℝ => Thm4.half y) := by
    unfold Thm4.half
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hWcont : Continuous (fun v : ℝ => W ((v : ℂ) * Complex.I)) := by
    have h := Continuous.comp' (g := fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u)
      (f := fun v : ℝ => (v : ℂ) * Complex.I) taper1_mellin_differentiable.continuous
      (Complex.continuous_ofReal.mul continuous_const)
    exact h
  have hLfun_cont : Continuous (fun y : ℝ => χ.LFunction (Thm4.half y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hne : Thm4.half y ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      unfold Thm4.half at hre
      simp at hre
    have hd : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) (Thm4.half y) :=
      DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne)
    exact ContinuousAt.comp (g := DirichletCharacter.LFunction χ) (f := Thm4.half)
      hd.continuousAt (hhalf_cont.continuousAt)
  have hMfun_cont : Continuous (fun y : ℝ => Mfun (Thm4.half y)) := by
    have hlin : Continuous (fun y : ℝ => -(Thm4.half y)) := hhalf_cont.neg
    have hsum : (fun y : ℝ => Mfun (Thm4.half y)) = fun y : ℝ =>
        ∑ m' ∈ Mset, ∑ d ∈ Dset, (a x m' : ℂ) * (ArithmeticFunction.moebius d : ℂ) *
          χ ((m' * d : ℕ) : ZMod q) * (((m' * d : ℕ) : ℂ) ^ (-(Thm4.half y))) := by
      funext y
      rfl
    rw [hsum]
    apply continuous_finset_sum
    intro m' hm'
    apply continuous_finset_sum
    intro d hd
    refine Continuous.mul continuous_const ?_
    have hne : (((m' * d : ℕ) : ℂ)) ≠ 0 := by
      have hpos : 0 < m' * d := Nat.mul_pos (hMpos m' hm') (hDpos d hd)
      exact_mod_cast hpos.ne'
    exact Continuous.const_cpow (f := fun y : ℝ => -(Thm4.half y)) hlin (Or.inl hne)
  have hNfun_cont : Continuous (fun y : ℝ => Nfun (Thm4.half y)) := by
    have hlin : Continuous (fun y : ℝ => -(Thm4.half y)) := hhalf_cont.neg
    have hsum : (fun y : ℝ => Nfun (Thm4.half y)) = fun y : ℝ =>
        ∑ n' ∈ Nset, (b x n' : ℂ) * χ ((n' : ℕ) : ZMod q) * (((n' : ℕ) : ℂ) ^ (-(Thm4.half y))) := by
      funext y
      rfl
    rw [hsum]
    apply continuous_finset_sum
    intro n' hn'
    refine Continuous.mul continuous_const ?_
    have hne : (((n' : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (hNpos n' hn').ne'
    exact Continuous.const_cpow (f := fun y : ℝ => -(Thm4.half y)) hlin (Or.inl hne)
  have hFcont : ∀ t : ℝ, Continuous (fun v : ℝ => F t v) := by
    intro t
    have hsub : Continuous (fun v : ℝ => v - t) := continuous_id.sub continuous_const
    have hLc : Continuous (fun v : ℝ => ‖χ.LFunction (Thm4.half (v - t))‖) :=
      (hLfun_cont.comp hsub).norm
    have hMc : Continuous (fun v : ℝ => ‖Mfun (Thm4.half (v - t))‖) :=
      (hMfun_cont.comp hsub).norm
    have hNc : Continuous (fun v : ℝ => ‖Nfun (Thm4.half (v - t))‖) :=
      (hNfun_cont.comp hsub).norm
    have hWc : Continuous (fun v : ℝ => ‖W ((v : ℂ) * Complex.I)‖) := hWcont.norm
    exact ((hWc.mul hLc).mul hMc).mul hNc

  -- Holder in the main region
  have hHolder : ∀ v : ℝ, |v| ≤ hi →
      (∑ t ∈ S, ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖ *
          ‖χ.LFunction (Thm4.half (v - t))‖) ≤
        (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
            (1 + Real.log x) ^ K) ^ (1 / 2 : ℝ) *
        (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
            (1 + Real.log x) ^ K) ^ (1 / 4 : ℝ) *
        (C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) ^ (1 / 4 : ℝ) := by
    intro v hv
    have hheight : ∀ t ∈ S, |v - t| ≤ T0 := by
      intro t ht
      have htS := hS t ht
      have ht0 : 0 ≤ t := le_trans (Real.rpow_nonneg hx0.le _) htS.1
      have h1 : |v| ≤ x ^ (0.45 - 2 * ε / 3) := hv
      have h2 : |t| ≤ x ^ (0.45 - 2 * ε / 3) := by
        rw [abs_of_nonneg ht0]
        exact htS.2.1
      calc |v - t| ≤ |v| + |t| := abs_sub _ _
        _ ≤ x ^ (0.45 - 2 * ε / 3) + x ^ (0.45 - 2 * ε / 3) := add_le_add h1 h2
        _ = T0 := by dsimp only [T0]; ring
    have hBM := Mfun_discrete_sq_bound_k7q2 B hB KB hKB x hx1 hlog1 ε m hε hm hMub2 a ha
      q χ Mset Dset hMpos hMub hDpos hDub S v T0 hT0pos hsep hheight
    have hBN := Nfun_fourth_bound_k7q2 B hB KB hKB x hx1 hlog1 ε n hε hn hNub2 b hb
      q χ Nset hNpos hNub S v T0 hT0pos hsep hheight
    have hBL := chi_fourth_shifted_k7q2 C4 hC4 q χ S v T0 hT0_3 hsep hheight
    have hs2 : 0 ≤ ∑ t ∈ S, ‖Mfun (Thm4.half (v - t))‖ ^ 2 :=
      Finset.sum_nonneg (fun t _ => by positivity)
    have hs4 : 0 ≤ ∑ t ∈ S, ‖Nfun (Thm4.half (v - t))‖ ^ 4 :=
      Finset.sum_nonneg (fun t _ => by positivity)
    have hs4b : 0 ≤ ∑ t ∈ S, ‖χ.LFunction (Thm4.half (v - t))‖ ^ 4 :=
      Finset.sum_nonneg (fun t _ => by positivity)
    have hh := finset_holder_244_k7q2 S (fun t => ‖Mfun (Thm4.half (v - t))‖)
      (fun t => ‖Nfun (Thm4.half (v - t))‖) (fun t => ‖χ.LFunction (Thm4.half (v - t))‖)
      (fun t _ => norm_nonneg _) (fun t _ => norm_nonneg _) (fun t _ => norm_nonneg _)
    refine hh.trans ?_
    have h1 : (∑ t ∈ S, ‖Mfun (Thm4.half (v - t))‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
            (1 + Real.log x) ^ K) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hs2 hBM (by norm_num)
    have h2 : (∑ t ∈ S, ‖Nfun (Thm4.half (v - t))‖ ^ 4) ^ (1 / 4 : ℝ) ≤
        (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
            (1 + Real.log x) ^ K) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hs4 hBN (by norm_num)
    have h3 : (∑ t ∈ S, ‖χ.LFunction (Thm4.half (v - t))‖ ^ 4) ^ (1 / 4 : ℝ) ≤
        (C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hs4b hBL (by norm_num)
    have hbm_base0 : 0 ≤ 4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) *
        (T0 + 1 + 2 * x ^ (m + ε / 12)) * (1 + Real.log x) ^ K := by
      have h1' : 0 ≤ 4 * Real.pi ^ 3 := by positivity
      have h2' : 0 ≤ (2 : ℝ) ^ K := by positivity
      have h3' : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have h4' : 0 ≤ T0 + 1 + 2 * x ^ (m + ε / 12) :=
        add_nonneg (add_nonneg hT0pos (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
      have h5' : 0 ≤ (1 + Real.log x) ^ K := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1' h2') h3') h4') h5'
    have hbn_base0 : 0 ≤ 4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) *
        (T0 + 1 + 4 * x ^ (2 * n)) * (1 + Real.log x) ^ K := by
      have h1' : 0 ≤ 4 * Real.pi ^ 3 := by positivity
      have h2' : 0 ≤ (2 : ℝ) ^ K := by positivity
      have h3' : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have h4' : 0 ≤ T0 + 1 + 4 * x ^ (2 * n) :=
        add_nonneg (add_nonneg hT0pos (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
      have h5' : 0 ≤ (1 + Real.log x) ^ K := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1' h2') h3') h4') h5'
    have hbl_base0 : 0 ≤ C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
      have hqT1' : (1 : ℝ) ≤ (q : ℝ) * T0 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hT1 : (1 : ℝ) ≤ T0 := by linarith only [hT0_3]
        exact one_le_mul_of_one_le_of_one_le hq1 hT1
      have h1' : 0 ≤ C4 := hC40.le
      have h2' : 0 ≤ (q : ℝ) ^ 5 := by positivity
      have h3' : 0 ≤ T0 := hT0pos
      have h4' : 0 ≤ 1 + Real.log ((q : ℝ) * T0) := by
        have h := Real.log_nonneg hqT1'
        exact add_nonneg zero_le_one h
      have h5' : 0 ≤ (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg h1' h2') h3') h5'
    exact mul_le_mul
      (mul_le_mul h1 h2 (Real.rpow_nonneg hs4 _) (Real.rpow_nonneg hbm_base0 _))
      h3 (Real.rpow_nonneg hs4b _)
      (mul_nonneg (Real.rpow_nonneg hbm_base0 _) (Real.rpow_nonneg hbn_base0 _))

  have hplan : (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) *
      (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) * T0 ^ (1 / 4 : ℝ) ≤
      4 * x ^ (1 / 2 - ε / 8 : ℝ) := by
    have hT : T0 ≤ 2 * x ^ (0.45 - 2 * ε / 3) := by dsimp only [T0]; exact le_refl _
    exact plan_exponent_bound x ε m n T0 hx1 hε hε20 hm hn hlg hT0pos hT
  let P1 : ℝ := (4 * Real.pi ^ 3) * (2 : ℝ) ^ K * (q : ℝ) * (1 + Real.log x) ^ K
  have hP1_ge1 : 1 ≤ P1 := by
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 3 := by
      have h3 := Real.pi_gt_three
      have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith only [h3]
      have hπ3 : (1 : ℝ) ≤ Real.pi ^ 3 := one_le_pow₀ hπ1
      have hnn : (0 : ℝ) ≤ Real.pi ^ 3 := by positivity
      have hle : Real.pi ^ 3 ≤ 4 * Real.pi ^ 3 := by linarith only [hnn]
      exact le_trans hπ3 hle
    have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hl1 : (1 : ℝ) ≤ (1 + Real.log x) ^ K := one_le_pow₀ (by linarith only [hlog1])
    have hA1 : 1 ≤ (4 * Real.pi ^ 3) * (2 : ℝ) ^ K := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (4 * Real.pi ^ 3) * (2 : ℝ) ^ K :=
            mul_le_mul hpi hp2 (by norm_num) (by positivity)
    have hA2 : 1 ≤ (4 * Real.pi ^ 3) * (2 : ℝ) ^ K * (q : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ ((4 * Real.pi ^ 3) * (2 : ℝ) ^ K) * (q : ℝ) :=
            mul_le_mul hA1 hq1 (by norm_num) (by positivity)
    dsimp only [P1]
    simpa only [one_mul] using mul_le_mul hA2 hl1 (by norm_num) (by positivity)
  have hSlog_le : (1 + Real.log ((q : ℝ) * T0)) ^ 50 ≤
      (A + 3) ^ 50 * (1 + Real.log x) ^ 50 := by
    have hqT0pos : 0 < (q : ℝ) * T0 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hT03 : (3 : ℝ) ≤ T0 := hT0_3
      positivity
    have hlog_le : Real.log ((q : ℝ) * T0) ≤ A * (1 + Real.log x) + 2 * Real.log x := by
      rw [Real.log_mul (by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        positivity) (by linarith only [hT0_3])]
      have h1 : Real.log (q : ℝ) ≤ A * (1 + Real.log x) := by
        have h := Real.log_le_log (by
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          positivity) hNq
        rw [Real.log_rpow (by linarith only [hlog1])] at h
        have hL : Real.log (1 + Real.log x) ≤ 1 + Real.log x := by
          have hpos : (0 : ℝ) < 1 + Real.log x := by linarith only [hlog1]
          have := Real.log_le_sub_one_of_pos hpos
          linarith only [this]
        calc Real.log (q : ℝ) ≤ A * Real.log (1 + Real.log x) := h
          _ ≤ A * (1 + Real.log x) := mul_le_mul_of_nonneg_left hL hA.le
      have h2 : Real.log T0 ≤ 2 * Real.log x := by
        have hxpow : 0 < x ^ (0.45 - 2 * ε / 3) := Real.rpow_pos_of_pos hx0 _
        have : T0 = 2 * x ^ (0.45 - 2 * ε / 3) := rfl
        rw [this, Real.log_mul (by norm_num) hxpow.ne', Real.log_rpow hx0]
        have hl2 : Real.log 2 ≤ Real.log x :=
          le_trans (le_of_lt Real.log_two_lt_d9) (le_trans (by norm_num) hlog1)
        have hθ1 : 0.45 - 2 * ε / 3 ≤ 1 := by linarith only [hε20, hε]
        have hprod : (0.45 - 2 * ε / 3) * Real.log x ≤ 1 * Real.log x :=
          mul_le_mul_of_nonneg_right hθ1 hlog0
        linarith only [hl2, hprod]
      linarith only [h1, h2]
    have hbase : 1 + Real.log ((q : ℝ) * T0) ≤ (A + 3) * (1 + Real.log x) := by
      have h1 : A * (1 + Real.log x) + 2 * Real.log x ≤ (A + 3) * (1 + Real.log x) := by
        have hge : (0 : ℝ) ≤ 3 + Real.log x := by linarith only [hlog0]
        calc A * (1 + Real.log x) + 2 * Real.log x
            ≤ A * (1 + Real.log x) + 2 * Real.log x + (3 + Real.log x) := by
              linarith only [hge]
          _ = (A + 3) * (1 + Real.log x) := by ring
      linarith only [h1, hlog_le, hlog0]
    have hb0 : 0 ≤ 1 + Real.log ((q : ℝ) * T0) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hT1 : (1 : ℝ) ≤ T0 := by linarith only [hT0_3]
      have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T0 := one_le_mul_of_one_le_of_one_le hq1 hT1
      exact add_nonneg zero_le_one (Real.log_nonneg hqT1)
    calc (1 + Real.log ((q : ℝ) * T0)) ^ 50 ≤ ((A + 3) * (1 + Real.log x)) ^ 50 :=
          pow_le_pow_left₀ hb0 hbase 50
      _ = (A + 3) ^ 50 * (1 + Real.log x) ^ 50 := by rw [mul_pow]
  have hq7 : (q : ℝ) ^ 7 ≤ (1 + Real.log x) ^ (7 * A) := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hstep : ((1 + Real.log x) ^ A) ^ 7 =
        (1 + Real.log x) ^ (A * ((7 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + Real.log x) ^ A) 7, ← Real.rpow_mul (by linarith only [hlog0])]
    have hstep2 : (1 + Real.log x) ^ (A * ((7 : ℕ) : ℝ)) =
        (1 + Real.log x) ^ (7 * A) := by
      congr 1
      push_cast
      ring
    calc (q : ℝ) ^ 7 ≤ ((1 + Real.log x) ^ A) ^ 7 := pow_le_pow_left₀ hq0 hNq 7
      _ = (1 + Real.log x) ^ (A * ((7 : ℕ) : ℝ)) := hstep
      _ = (1 + Real.log x) ^ (7 * A) := hstep2
  have hBM_bound : (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
        (1 + Real.log x) ^ K) ^ (1 / 2 : ℝ) ≤
      P1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) := by
    have hsplit : (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
          (1 + Real.log x) ^ K) =
        P1 * (T0 + 1 + 2 * x ^ (m + ε / 12)) := by
      dsimp only [P1]
      ring
    have hTpos : 0 ≤ T0 + 1 + 2 * x ^ (m + ε / 12) :=
      add_nonneg (add_nonneg hT0pos (by norm_num))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    have hTpos2 : 0 ≤ T0 + 2 * x ^ (m + ε / 12) :=
      add_nonneg hT0pos (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    rw [hsplit, Real.mul_rpow (by linarith only [hP1_ge1]) hTpos]
    have hTle : T0 + 1 + 2 * x ^ (m + ε / 12) ≤ 2 * (T0 + 2 * x ^ (m + ε / 12)) := by
      have hxnn : 0 ≤ 2 * x ^ (m + ε / 12) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)
      linarith only [hT0_3, hxnn]
    have hr1 : (T0 + 1 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) ≤
        (2 * (T0 + 2 * x ^ (m + ε / 12))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hTpos hTle (by norm_num)
    have hr2 : (2 * (T0 + 2 * x ^ (m + ε / 12))) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hTpos2
    calc P1 ^ (1 / 2 : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ)
        ≤ P1 * (T0 + 1 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hhalf_le P1 hP1_ge1)
            (Real.rpow_nonneg hTpos _)
      _ ≤ P1 * (2 * (T0 + 2 * x ^ (m + ε / 12))) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hr1 (by linarith only [hP1_ge1])
      _ = P1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) := by
          rw [hr2]; ring
  have hBN_bound : (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
        (1 + Real.log x) ^ K) ^ (1 / 4 : ℝ) ≤
      P1 * (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) := by
    have hsplit : (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
          (1 + Real.log x) ^ K) =
        P1 * (T0 + 1 + 4 * x ^ (2 * n)) := by
      dsimp only [P1]
      ring
    have hTpos : 0 ≤ T0 + 1 + 4 * x ^ (2 * n) :=
      add_nonneg (add_nonneg hT0pos (by norm_num))
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    have hTpos2 : 0 ≤ T0 + 4 * x ^ (2 * n) :=
      add_nonneg hT0pos (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
    rw [hsplit, Real.mul_rpow (by linarith only [hP1_ge1]) hTpos]
    have hTle : T0 + 1 + 4 * x ^ (2 * n) ≤ 2 * (T0 + 4 * x ^ (2 * n)) := by
      have hxnn : 0 ≤ 4 * x ^ (2 * n) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)
      linarith only [hT0_3, hxnn]
    have hr1 : (T0 + 1 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) ≤
        (2 * (T0 + 4 * x ^ (2 * n))) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hTpos hTle (by norm_num)
    have hr2 : (2 * (T0 + 4 * x ^ (2 * n))) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) hTpos2
    calc P1 ^ (1 / 4 : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ)
        ≤ P1 * (T0 + 1 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hquart_le P1 hP1_ge1)
            (Real.rpow_nonneg hTpos _)
      _ ≤ P1 * (2 * (T0 + 4 * x ^ (2 * n))) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hr1 (by linarith only [hP1_ge1])
      _ = P1 * (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) := by
          rw [hr2]; ring
  have hBL_bound : (C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) ^ (1 / 4 : ℝ) ≤
      max C4 1 * (q : ℝ) ^ 5 * T0 ^ (1 / 4 : ℝ) * (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
    have hqT0pos : 0 < (q : ℝ) * T0 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hT03 : (3 : ℝ) ≤ T0 := hT0_3
      positivity
    have hS1 : 1 ≤ 1 + Real.log ((q : ℝ) * T0) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hT1 : (1 : ℝ) ≤ T0 := by linarith only [hT0_3]
      have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T0 := one_le_mul_of_one_le_of_one_le hq1 hT1
      have h := Real.log_nonneg hqT1
      linarith only [h]
    have hS0 : 0 ≤ 1 + Real.log ((q : ℝ) * T0) := by linarith only [hS1]
    have hsplit : (C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) =
        C4 * ((q : ℝ) ^ 5) * T0 * ((1 + Real.log ((q : ℝ) * T0)) ^ 50) := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hC4le : C4 ^ (1 / 4 : ℝ) ≤ max C4 1 := by
      rcases le_or_gt 1 C4 with h | h
      · exact (hquart_le C4 h).trans (le_max_left _ _)
      · have h1 : C4 ^ (1 / 4 : ℝ) ≤ (1 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hC40.le h.le (by norm_num)
        rw [Real.one_rpow] at h1
        exact h1.trans (le_max_right _ _)
    have hq5 : ((q : ℝ) ^ 5) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ 5 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact hquart_le ((q : ℝ) ^ 5) (one_le_pow₀ hq1)
    have hS50 : (((1 + Real.log ((q : ℝ) * T0)) ^ 50)) ^ (1 / 4 : ℝ) ≤
        (1 + Real.log ((q : ℝ) * T0)) ^ 50 :=
      hquart_le _ (one_le_pow₀ hS1)
    have hTX : 0 ≤ T0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0pos _
    have hq5X : 0 ≤ ((q : ℝ) ^ 5) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hSX : 0 ≤ (((1 + Real.log ((q : ℝ) * T0)) ^ 50)) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hmax0 : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
    have hA0 : 0 ≤ max C4 1 * (q : ℝ) ^ 5 := mul_nonneg hmax0 (by positivity)
    have hB0 : 0 ≤ max C4 1 * (q : ℝ) ^ 5 * T0 ^ (1 / 4 : ℝ) := mul_nonneg hA0 hTX
    exact mul_le_mul
      (mul_le_mul (mul_le_mul hC4le hq5 hq5X hmax0) (le_refl _) hTX hA0)
      hS50 hSX hB0

  have hProd_main : ∀ v : ℝ, |v| ≤ hi →
      (∑ t ∈ S, ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖ *
          ‖χ.LFunction (Thm4.half (v - t))‖) ≤
        Cmain * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + Real.log x) ^ Ntot := by
    intro v hv
    refine (hHolder v hv).trans ?_
    have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T0 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hT1 : (1 : ℝ) ≤ T0 := by linarith only [hT0_3]
      exact one_le_mul_of_one_le_of_one_le hq1 hT1
    have hS0g : 0 ≤ 1 + Real.log ((q : ℝ) * T0) := by
      have h := Real.log_nonneg hqT1
      linarith only [h]
    have hP12nn : 0 ≤ P1 := by linarith only [hP1_ge1]
    have hBMA_nn : 0 ≤ P1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg hP12nn (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (add_nonneg hT0pos (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))) _)
    have hBNA_nn : 0 ≤ P1 * (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg hP12nn (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (add_nonneg hT0pos (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))) _)
    have hbm_nn : 0 ≤ 4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) *
        (T0 + 1 + 2 * x ^ (m + ε / 12)) * (1 + Real.log x) ^ K := by
      have h1 : 0 ≤ 4 * Real.pi ^ 3 := by positivity
      have h2 : 0 ≤ (2 : ℝ) ^ K := by positivity
      have h3 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have h4 : 0 ≤ T0 + 1 + 2 * x ^ (m + ε / 12) :=
        add_nonneg (add_nonneg hT0pos (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
      have h5 : 0 ≤ (1 + Real.log x) ^ K := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5
    have hbn_nn : 0 ≤ 4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) *
        (T0 + 1 + 4 * x ^ (2 * n)) * (1 + Real.log x) ^ K := by
      have h1 : 0 ≤ 4 * Real.pi ^ 3 := by positivity
      have h2 : 0 ≤ (2 : ℝ) ^ K := by positivity
      have h3 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have h4 : 0 ≤ T0 + 1 + 4 * x ^ (2 * n) :=
        add_nonneg (add_nonneg hT0pos (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
      have h5 : 0 ≤ (1 + Real.log x) ^ K := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5
    have hbl_nn : 0 ≤ C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
      have h1 : 0 ≤ C4 := hC40.le
      have h2 : 0 ≤ (q : ℝ) ^ 5 := by positivity
      have h3 : 0 ≤ T0 := hT0pos
      have h5 : 0 ≤ (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h5
    have hBLA_nn : 0 ≤ max C4 1 * (q : ℝ) ^ 5 * T0 ^ (1 / 4 : ℝ) *
        (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
      have hmax0 : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
      exact mul_nonneg (mul_nonneg (mul_nonneg hmax0 (by positivity))
        (Real.rpow_nonneg hT0pos _)) (by positivity)
    calc (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 2 * x ^ (m + ε / 12)) *
            (1 + Real.log x) ^ K) ^ (1 / 2 : ℝ) *
          (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (T0 + 1 + 4 * x ^ (2 * n)) *
            (1 + Real.log x) ^ K) ^ (1 / 4 : ℝ) *
          (C4 * (q : ℝ) ^ 5 * T0 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) ^ (1 / 4 : ℝ)
        ≤ (P1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ)) *
          (P1 * (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ)) *
          (max C4 1 * (q : ℝ) ^ 5 * T0 ^ (1 / 4 : ℝ) *
            (1 + Real.log ((q : ℝ) * T0)) ^ 50) :=
          mul_le_mul
            (mul_le_mul hBM_bound hBN_bound (Real.rpow_nonneg hbn_nn _) hBMA_nn)
            hBL_bound
            (Real.rpow_nonneg hbl_nn _)
            (mul_nonneg hBMA_nn hBNA_nn)
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * P1 ^ 2 * max C4 1 * (q : ℝ) ^ 5 *
            (1 + Real.log ((q : ℝ) * T0)) ^ 50 *
            ((T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) *
              (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) * T0 ^ (1 / 4 : ℝ)) := by
          have h23 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            norm_num
          calc (P1 * (2 : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ)) *
                (P1 * (2 : ℝ) ^ (1 / 4 : ℝ) * (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ)) *
                (max C4 1 * (q : ℝ) ^ 5 * T0 ^ (1 / 4 : ℝ) *
                  (1 + Real.log ((q : ℝ) * T0)) ^ 50)
              = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * (P1 * P1) * max C4 1 *
                  (q : ℝ) ^ 5 * (1 + Real.log ((q : ℝ) * T0)) ^ 50 *
                  ((T0 + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) *
                    (T0 + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) * T0 ^ (1 / 4 : ℝ)) := by ac_rfl
            _ = _ := by rw [h23, sq]
      _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * P1 ^ 2 * max C4 1 * (q : ℝ) ^ 5 *
            (1 + Real.log ((q : ℝ) * T0)) ^ 50 * (4 * x ^ (1 / 2 - ε / 8 : ℝ)) := by
          have hcoef0 : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * P1 ^ 2 * max C4 1 * (q : ℝ) ^ 5 *
              (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by
            have hP10 : 0 ≤ P1 := by linarith only [hP1_ge1]
            have hmax : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
            have h2r : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
            have hP1sq0 : 0 ≤ P1 ^ 2 := sq_nonneg P1
            have hq50 : 0 ≤ (q : ℝ) ^ 5 := by positivity
            have hS50 : 0 ≤ (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by positivity
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2r hP1sq0) hmax) hq50) hS50
          exact mul_le_mul_of_nonneg_left hplan hcoef0
      _ = (2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
            (1 + Real.log x) ^ (2 * K) * max C4 1 * (q : ℝ) ^ 7 *
            (1 + Real.log ((q : ℝ) * T0)) ^ 50 * x ^ (1 / 2 - ε / 8 : ℝ) := by
          have hP1sq : P1 ^ 2 = (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 * (q : ℝ) ^ 2 *
              (1 + Real.log x) ^ (2 * K) := by
            have hlog : ((1 + Real.log x) ^ K) ^ 2 = (1 + Real.log x) ^ (2 * K) := by
              rw [← pow_mul]
              congr 1
              ring
            dsimp only [P1]
            calc (4 * Real.pi ^ 3 * (2 : ℝ) ^ K * (q : ℝ) * (1 + Real.log x) ^ K) ^ 2
                = (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 * (q : ℝ) ^ 2 *
                    ((1 + Real.log x) ^ K) ^ 2 := by rw [mul_pow, mul_pow, mul_pow]
              _ = (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 * (q : ℝ) ^ 2 *
                    (1 + Real.log x) ^ (2 * K) := by rw [hlog]
          have h2pow : (2 : ℝ) ^ (3 / 4 : ℝ) * 4 = (2 : ℝ) ^ (11 / 4 : ℝ) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              norm_num
            rw [h4, ← Real.rpow_add (by norm_num)]
            congr 1
            ring
          have hq : (q : ℝ) ^ 2 * (q : ℝ) ^ 5 = (q : ℝ) ^ 7 := by rw [← pow_add]
          calc (2 : ℝ) ^ (3 / 4 : ℝ) * P1 ^ 2 * max C4 1 * (q : ℝ) ^ 5 *
                (1 + Real.log ((q : ℝ) * T0)) ^ 50 * (4 * x ^ (1 / 2 - ε / 8 : ℝ))
              = ((2 : ℝ) ^ (3 / 4 : ℝ) * 4) * P1 ^ 2 * max C4 1 * (q : ℝ) ^ 5 *
                  (1 + Real.log ((q : ℝ) * T0)) ^ 50 * x ^ (1 / 2 - ε / 8 : ℝ) := by ac_rfl
            _ = _ := by
                rw [hP1sq, h2pow]
                have hmove :
                    (2 : ℝ) ^ (11 / 4 : ℝ) *
                        ((4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 * (q : ℝ) ^ 2 *
                          (1 + Real.log x) ^ (2 * K)) * max C4 1 * (q : ℝ) ^ 5 *
                        (1 + Real.log ((q : ℝ) * T0)) ^ 50 =
                      (2 : ℝ) ^ (11 / 4 : ℝ) *
                        ((4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
                          (1 + Real.log x) ^ (2 * K)) * max C4 1 *
                        ((q : ℝ) ^ 2 * (q : ℝ) ^ 5) *
                        (1 + Real.log ((q : ℝ) * T0)) ^ 50 := by ac_rfl
                rw [hmove, hq]
                ac_rfl
      _ ≤ (2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
            (1 + Real.log x) ^ (2 * K) * max C4 1 * (1 + Real.log x) ^ (7 * A) *
            ((A + 3) ^ 50 * (1 + Real.log x) ^ 50) * x ^ (1 / 2 - ε / 8 : ℝ) := by
          have h1 : (q : ℝ) ^ 7 *
              (1 + Real.log ((q : ℝ) * T0)) ^ 50 ≤
              (1 + Real.log x) ^ (7 * A) * ((A + 3) ^ 50 * (1 + Real.log x) ^ 50) := by
            apply mul_le_mul hq7 hSlog_le (by positivity)
              (Real.rpow_nonneg (by linarith only [h1L0]) _)
          have hcoef0 : 0 ≤ (2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
              (1 + Real.log x) ^ (2 * K) * max C4 1 * x ^ (1 / 2 - ε / 8 : ℝ) := by
            have hmax : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
            have h2r : 0 ≤ (2 : ℝ) ^ (11 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
            have h49 : 0 ≤ (4 * Real.pi ^ 3) ^ 2 := by positivity
            have h2K0 : 0 ≤ ((2 : ℝ) ^ K) ^ 2 := by positivity
            have hLK : 0 ≤ (1 + Real.log x) ^ (2 * K) := by positivity
            have hxr : 0 ≤ x ^ (1 / 2 - ε / 8 : ℝ) := Real.rpow_nonneg hx0.le _
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2r h49) h2K0) hLK) hmax) hxr
          calc (2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
                (1 + Real.log x) ^ (2 * K) * max C4 1 * (q : ℝ) ^ 7 *
                (1 + Real.log ((q : ℝ) * T0)) ^ 50 * x ^ (1 / 2 - ε / 8 : ℝ)
              = ((2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
                  (1 + Real.log x) ^ (2 * K) * max C4 1 * x ^ (1 / 2 - ε / 8 : ℝ)) *
                  ((q : ℝ) ^ 7 * (1 + Real.log ((q : ℝ) * T0)) ^ 50) := by ac_rfl
            _ ≤ ((2 : ℝ) ^ (11 / 4 : ℝ) * (4 * Real.pi ^ 3) ^ 2 * ((2 : ℝ) ^ K) ^ 2 *
                  (1 + Real.log x) ^ (2 * K) * max C4 1 * x ^ (1 / 2 - ε / 8 : ℝ)) *
                  ((1 + Real.log x) ^ (7 * A) * ((A + 3) ^ 50 * (1 + Real.log x) ^ 50)) :=
                mul_le_mul_of_nonneg_left h1 hcoef0
            _ = _ := by ac_rfl
      _ = Cmain * x ^ (1 / 2 - ε / 8 : ℝ) *
            ((1 + Real.log x) ^ (2 * K) * (1 + Real.log x) ^ (7 * A) *
              (1 + Real.log x) ^ 50) := by dsimp only [Cmain]; ac_rfl
      _ ≤ Cmain * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + Real.log x) ^ Ntot := by
          have hLe1 : 1 ≤ 1 + Real.log x := by linarith only [hlog1]
          have hexp : ((2 * K : ℕ) : ℝ) + 7 * A + 50 ≤ Ntot := by
            have h2K : (2 * K : ℕ) ≤ 2 * 2 ^ (2 * KB) + 4 * 2 ^ KB + 100 := by
              have hKpow : 2 ^ KB ≤ 2 ^ (2 * KB) := Nat.pow_le_pow_right (by norm_num) (by omega)
              dsimp only [K]
              omega
            have h2KR : ((2 * K : ℕ) : ℝ) ≤ ((2 * 2 ^ (2 * KB) + 4 * 2 ^ KB + 100 : ℕ) : ℝ) := by
              exact_mod_cast h2K
            dsimp only [Ntot]
            push_cast at h2KR
            push_cast
            linarith only [h2KR]
          have hpowle : (1 + Real.log x) ^ (2 * K) * (1 + Real.log x) ^ (7 * A) *
              (1 + Real.log x) ^ 50 ≤ (1 + Real.log x) ^ Ntot := by
            have e1 : (1 + Real.log x) ^ (2 * K) = (1 + Real.log x) ^ ((2 * K : ℕ) : ℝ) :=
              (Real.rpow_natCast (1 + Real.log x) (2 * K)).symm
            have e2 : (1 + Real.log x) ^ 50 = (1 + Real.log x) ^ (50 : ℝ) :=
              (Real.rpow_natCast (1 + Real.log x) 50).symm
            rw [e1, e2, ← Real.rpow_add (by linarith only [hlog1]),
              ← Real.rpow_add (by linarith only [hlog1])]
            exact Real.rpow_le_rpow_of_exponent_le hLe1 hexp
          exact mul_le_mul_of_nonneg_left hpowle (by
            have hxr : 0 ≤ x ^ (1 / 2 - ε / 8 : ℝ) := Real.rpow_nonneg hx0.le _
            have hCmain0 : 0 ≤ Cmain := by
              have hmax : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
              dsimp only [Cmain]
              have h2r : 0 ≤ (2 : ℝ) ^ (11 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
              have h49 : 0 ≤ (4 * Real.pi ^ 3) ^ 2 := by positivity
              have h2K0 : 0 ≤ ((2 : ℝ) ^ K) ^ 2 := by positivity
              have hA3 : 0 ≤ (A + 3) ^ 50 := by positivity
              exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2r h49) h2K0) hA3) hmax
            exact mul_nonneg hCmain0 hxr)

  let QP : ℝ := x ^ ((m + n) / 2 + ε / 8) * (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1)
  have hQP0 : 0 ≤ QP := mul_nonneg (Real.rpow_nonneg hx0.le _) (by positivity)
  have hQP : ∀ τ : ℝ, ‖Mfun (Thm4.half τ)‖ * ‖Nfun (Thm4.half τ)‖ ≤ QP := by
    intro τ
    have hre : (Thm4.half τ).re = 1 / 2 := by
      unfold Thm4.half
      simp
    calc ‖Mfun (Thm4.half τ)‖ * ‖Nfun (Thm4.half τ)‖
        ≤ (x ^ (m / 2 + ε / 12) * (1 + Real.log x) ^ (2 ^ (2 * KB) + 1)) *
            (x ^ (n / 2 + ε / 24) * (1 + Real.log x) ^ (2 ^ (2 * KB))) :=
          mul_le_mul (hM_sup _ hre) (hN_sup _ hre) (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hx0.le _) (by positivity))
      _ = QP := by
          dsimp only [QP]
          have hAC : x ^ (m / 2 + ε / 12) * x ^ (n / 2 + ε / 24) =
              x ^ ((m + n) / 2 + ε / 8) := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
          have hBD : (1 + Real.log x) ^ (2 ^ (2 * KB) + 1) *
              (1 + Real.log x) ^ (2 ^ (2 * KB)) =
              (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [mul_mul_mul_comm, hAC, hBD]
  let Ctail0 : ℝ := 6 * hi * CL * Real.sqrt (q : ℝ) * QP
  have hCtail00 : 0 ≤ Ctail0 := by
    have h1 : 0 ≤ 6 * hi := by linarith only [hhi1]
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 hCLpos.le) (Real.sqrt_nonneg (q : ℝ))) hQP0
  have htail_point : ∀ v : ℝ, hi < |v| → Fsum v ≤ CD * Ctail0 * |v| ^ (-(5 / 2 : ℝ)) := by
    intro v hv
    have hv1 : 1 ≤ |v| := by linarith only [hhi1, hv]
    have hvpos : 0 < |v| := by linarith only [hhi1, hv]
    have hScard : (S.card : ℝ) ≤ 3 * hi := by
      have hcard := sep_card_le_k7q2 hhi1
        (fun t ht => ⟨le_trans (Real.rpow_nonneg hx0.le _) (hS t ht).1,
          by dsimp only [hi]; exact (hS t ht).2.1⟩) hsep
      have h2 : hi + 1 ≤ 3 * hi := by linarith only [hhi1]
      exact hcard.trans h2
    have hWv : ‖W ((v : ℂ) * Complex.I)‖ ≤ CD / |v| ^ 3 := by
      have hb := hCD ((v : ℂ) * Complex.I) (by simp) (by simp) (by simpa using hv1)
      have him : (((v : ℂ) * Complex.I).im) = v := by simp
      rw [him] at hb
      exact hb
    have hterm : ∀ t ∈ S, F t v ≤ (CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP := by
      intro t ht
      have htS := hS t ht
      have ht0 : 0 ≤ t := le_trans (Real.rpow_nonneg hx0.le _) htS.1
      have htle : t ≤ hi := by dsimp only [hi]; exact htS.2.1
      have hvt : |v - t| + 1 ≤ 3 * |v| := by
        have h1 : |v - t| ≤ |v| + t := by
          calc |v - t| ≤ |v| + |t| := abs_sub _ _
            _ = |v| + t := by rw [abs_of_nonneg ht0]
        have h2 : |v| + hi + 1 ≤ 3 * |v| := by linarith only [hv, hv1]
        calc |v - t| + 1 ≤ (|v| + t) + 1 := by linarith only [h1]
          _ ≤ |v| + hi + 1 := by linarith only [htle]
          _ ≤ 3 * |v| := h2
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hLt : ‖χ.LFunction (Thm4.half (v - t))‖ ≤
          CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ) := by
        have h1 := hCL q χ (v - t) hq
        have h2 : (q : ℝ) * (|v - t| + 1) ≤ (q : ℝ) * (3 * |v|) :=
          mul_le_mul_of_nonneg_left hvt hq0
        have h3 : ((q : ℝ) * (3 * |v|)) ^ (1 / 2 : ℝ) =
            Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ) := by
          rw [show (q : ℝ) * (3 * |v|) = (3 * (q : ℝ)) * |v| by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow]
        calc ‖χ.LFunction (Thm4.half (v - t))‖ ≤ CL * ((q : ℝ) * (|v - t| + 1)) ^ (1 / 2 : ℝ) := h1
          _ ≤ CL * ((q : ℝ) * (3 * |v|)) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) hCLpos.le
          _ = CL * (Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) := by rw [h3]
          _ = CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ) := by ring
      have hMN := hQP (v - t)
      calc F t v = (‖W ((v : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half (v - t))‖) *
            (‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖) := by
            dsimp only [F]
            ring
        _ ≤ ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ))) * QP := by
            apply mul_le_mul (mul_le_mul hWv hLt (norm_nonneg _)
                (div_nonneg hCD0 (by positivity))) hMN
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (div_nonneg hCD0 (by positivity))
                (mul_nonneg (mul_nonneg hCLpos.le (Real.sqrt_nonneg _))
                  (Real.rpow_nonneg (by positivity) _)))
    have hsum : Fsum v ≤ (S.card : ℝ) *
        ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := by
      dsimp only [Fsum]
      calc ∑ t ∈ S, F t v ≤ ∑ t ∈ S, ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcoef0 : 0 ≤ (CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP := by
      have h1 : 0 ≤ CD / |v| ^ 3 := div_nonneg hCD0 (by positivity)
      exact mul_nonneg (mul_nonneg h1 (mul_nonneg (mul_nonneg hCLpos.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by positivity) _))) hQP0
    have hbig : Fsum v ≤ (3 * hi) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := by
      calc Fsum v ≤ (S.card : ℝ) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := hsum
        _ ≤ (3 * hi) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP) := mul_le_mul_of_nonneg_right hScard hcoef0
    have hfinal : (3 * hi) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP)
        ≤ CD * Ctail0 * |v| ^ (-(5 / 2 : ℝ)) := by
      have hre3 : (|v| ^ 3)⁻¹ = |v| ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast |v| 3]
        norm_num
      have hdivpow : (|v| ^ 3)⁻¹ * |v| ^ (1 / 2 : ℝ) = |v| ^ (-(5 / 2 : ℝ)) := by
        rw [hre3, ← Real.rpow_add hvpos]
        congr 1
        norm_num
      have hEq : (3 * hi) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP)
          = CD * (3 * hi * CL * Real.sqrt (3 * (q : ℝ)) * QP) * |v| ^ (-(5 / 2 : ℝ)) := by
        calc (3 * hi) * ((CD / |v| ^ 3) * (CL * Real.sqrt (3 * (q : ℝ)) * |v| ^ (1 / 2 : ℝ)) * QP)
            = CD * (3 * hi * CL * Real.sqrt (3 * (q : ℝ)) * QP) * ((|v| ^ 3)⁻¹ * |v| ^ (1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv]
                ring
          _ = CD * (3 * hi * CL * Real.sqrt (3 * (q : ℝ)) * QP) * |v| ^ (-(5 / 2 : ℝ)) := by
                rw [hdivpow]
      rw [hEq]
      have hsq_le : Real.sqrt (3 * (q : ℝ)) ≤ 2 * Real.sqrt (q : ℝ) := by
        calc Real.sqrt (3 * (q : ℝ)) ≤ Real.sqrt (4 * (q : ℝ)) := by
              apply Real.sqrt_le_sqrt
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              linarith only [hq0]
          _ = 2 * Real.sqrt (q : ℝ) := by
              rw [show (4 : ℝ) * (q : ℝ) = (2 : ℝ) ^ 2 * (q : ℝ) by ring,
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
                Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hle2 : 3 * hi * CL * Real.sqrt (3 * (q : ℝ)) * QP ≤
          6 * hi * CL * Real.sqrt (q : ℝ) * QP := by
        have hnn : 0 ≤ 3 * hi * CL * QP := by
          have h1 : 0 ≤ 3 * hi := by linarith only [hhi1]
          exact mul_nonneg (mul_nonneg h1 hCLpos.le) hQP0
        calc 3 * hi * CL * Real.sqrt (3 * (q : ℝ)) * QP
            = (3 * hi * CL * QP) * Real.sqrt (3 * (q : ℝ)) := by ring
          _ ≤ (3 * hi * CL * QP) * (2 * Real.sqrt (q : ℝ)) := mul_le_mul_of_nonneg_left hsq_le hnn
          _ = 6 * hi * CL * Real.sqrt (q : ℝ) * QP := by ring
      have hCtail0' : Ctail0 = 6 * hi * CL * Real.sqrt (q : ℝ) * QP := rfl
      rw [hCtail0']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hCD0)
        (Real.rpow_nonneg hvpos.le _)
    exact hbig.trans hfinal


  have hK50 : 0 ≤ K5 := Real.rpow_nonneg (by norm_num) _
  let Bmain0 : ℝ := Cmain * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + Real.log x) ^ Ntot
  let Hfun : ℝ → ℝ := fun v =>
    if |v| ≤ hi then (CW / (1 + v ^ 2)) * Bmain0
    else K5 * CD * Ctail0 * (1 + |v|) ^ (-(5 / 2 : ℝ))
  have hCmain0 : 0 ≤ Cmain := by
    have hmax : 0 ≤ max C4 1 := le_trans (by norm_num) (le_max_right C4 1)
    dsimp only [Cmain]
    have h2r : 0 ≤ (2 : ℝ) ^ (11 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h49 : 0 ≤ (4 * Real.pi ^ 3) ^ 2 := by positivity
    have h2K0 : 0 ≤ ((2 : ℝ) ^ K) ^ 2 := by positivity
    have hA3 : 0 ≤ (A + 3) ^ 50 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2r h49) h2K0) hA3) hmax
  have hBmain00 : 0 ≤ Bmain0 := by
    have h1 : 0 ≤ x ^ (1 / 2 - ε / 8 : ℝ) := Real.rpow_nonneg hx0.le _
    have h2 : 0 ≤ (1 + Real.log x) ^ Ntot := Real.rpow_nonneg (by linarith only [h1L0]) _
    exact mul_nonneg (mul_nonneg hCmain0 h1) h2
  have hHfun0 : ∀ v : ℝ, 0 ≤ Hfun v := by
    intro v
    dsimp only [Hfun]
    split_ifs with hv
    · exact mul_nonneg (div_nonneg hCW0 (by positivity)) hBmain00
    · have h1 : 0 ≤ K5 * CD * Ctail0 := mul_nonneg (mul_nonneg hK50 hCD0) hCtail00
      exact mul_nonneg h1 (Real.rpow_nonneg (by linarith only [abs_nonneg v]) _)
  have hHmain : ∀ v : ℝ, |v| ≤ hi → Hfun v = (CW / (1 + v ^ 2)) * Bmain0 := by
    intro v hv
    dsimp only [Hfun]
    rw [if_pos hv]
  have hHtail : ∀ v : ℝ, hi < |v| → Hfun v = K5 * CD * Ctail0 * (1 + |v|) ^ (-(5 / 2 : ℝ)) := by
    intro v hv
    dsimp only [Hfun]
    rw [if_neg (not_le.mpr hv)]
  have hFsum_le_Hfun : ∀ v : ℝ, Fsum v ≤ Hfun v := by
    intro v
    by_cases hv : |v| ≤ hi
    · rw [hHmain v hv]
      have hWv : ‖W ((v : ℂ) * Complex.I)‖ ≤ CW / (1 + v ^ 2) := by
        have hb := hCW ((v : ℂ) * Complex.I) (by simp) (by simp)
        have him : (((v : ℂ) * Complex.I).im) = v := by simp
        rw [him, sq_abs] at hb
        exact hb
      have hsum_eq : Fsum v = ∑ t ∈ S, ‖W ((v : ℂ) * Complex.I)‖ *
          (‖χ.LFunction (Thm4.half (v - t))‖ * ‖Mfun (Thm4.half (v - t))‖ *
            ‖Nfun (Thm4.half (v - t))‖) := by
        dsimp only [Fsum, F]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      rw [hsum_eq]
      have hinner_nonneg : ∀ t ∈ S, 0 ≤ ‖χ.LFunction (Thm4.half (v - t))‖ *
          ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖ :=
        fun t _ => by positivity
      calc ∑ t ∈ S, ‖W ((v : ℂ) * Complex.I)‖ * (‖χ.LFunction (Thm4.half (v - t))‖ *
              ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖)
          ≤ ∑ t ∈ S, (CW / (1 + v ^ 2)) * (‖χ.LFunction (Thm4.half (v - t))‖ *
              ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖) := by
            apply Finset.sum_le_sum
            intro t ht
            exact mul_le_mul_of_nonneg_right hWv (hinner_nonneg t ht)
        _ = (CW / (1 + v ^ 2)) * ∑ t ∈ S, (‖χ.LFunction (Thm4.half (v - t))‖ *
              ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖) := by
            rw [Finset.mul_sum]
        _ ≤ (CW / (1 + v ^ 2)) * (Cmain * x ^ (1 / 2 - ε / 8 : ℝ) * (1 + Real.log x) ^ Ntot) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hswap : (∑ t ∈ S, (‖χ.LFunction (Thm4.half (v - t))‖ *
                ‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖)) =
                ∑ t ∈ S, (‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖ *
                  ‖χ.LFunction (Thm4.half (v - t))‖) := by
              apply Finset.sum_congr rfl
              intro t ht
              ring
            rw [hswap]
            exact hProd_main v hv
        _ = (CW / (1 + v ^ 2)) * Bmain0 := rfl
    · push_neg at hv
      rw [hHtail v hv]
      have h5K : |v| ^ (-(5 / 2 : ℝ)) ≤ K5 * (1 + |v|) ^ (-(5 / 2 : ℝ)) := by
        have hv0 : 0 ≤ |v| := abs_nonneg v
        have hbase : 1 + |v| ≤ (5 / 3) * |v| := by linarith only [hhi32, hv]
        have h1 : ((5 / 3) * |v|) ^ (-(5 / 2 : ℝ)) ≤ (1 + |v|) ^ (-(5 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith only [abs_nonneg v]) hbase (by norm_num)
        have h2 : ((5 / 3) * |v|) ^ (-(5 / 2 : ℝ)) =
            ((5 / 3 : ℝ) ^ (-(5 / 2 : ℝ))) * |v| ^ (-(5 / 2 : ℝ)) :=
          Real.mul_rpow (by norm_num) hv0
        have h3 : ((5 / 3 : ℝ) ^ (-(5 / 2 : ℝ))) = K5⁻¹ := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5 / 3)]
        have hK5ne : K5 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have h4 : |v| ^ (-(5 / 2 : ℝ)) = K5 * ((5 / 3) * |v|) ^ (-(5 / 2 : ℝ)) := by
          rw [h2, h3, ← mul_assoc, mul_inv_cancel₀ hK5ne, one_mul]
        rw [h4]
        exact mul_le_mul_of_nonneg_left h1 hK50
      have hcoef : 0 ≤ CD * Ctail0 := mul_nonneg hCD0 hCtail00
      calc Fsum v ≤ CD * Ctail0 * |v| ^ (-(5 / 2 : ℝ)) := htail_point v hv
        _ ≤ CD * Ctail0 * (K5 * (1 + |v|) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h5K hcoef
        _ = K5 * CD * Ctail0 * (1 + |v|) ^ (-(5 / 2 : ℝ)) := by ring
  have hHint : MeasureTheory.Integrable Hfun := by
    have hcont1 : Continuous (fun v : ℝ => (CW / (1 + v ^ 2)) * Bmain0) := by
      apply Continuous.mul
      · apply Continuous.div continuous_const (continuous_const.add (continuous_id.pow 2)) (fun v => by
          have h : (0 : ℝ) < 1 + v ^ 2 := by linarith only [sq_nonneg v]
          exact h.ne')
      · exact continuous_const
    have hcont2 : Continuous (fun v : ℝ => (1 + |v|) ^ (-(5 / 2 : ℝ))) := by
      apply Continuous.rpow_const
      · exact continuous_const.add continuous_abs
      · intro v
        exact Or.inl (by positivity)
    have hmeas : Measurable Hfun := by
      dsimp only [Hfun]
      apply Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      · exact hcont1.measurable
      · exact (continuous_const.mul hcont2).measurable
    have hmaj : ∀ v : ℝ, Hfun v ≤
        (CW * Bmain0) * (1 + v ^ 2)⁻¹ +
          (K5 * CD * Ctail0) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
      intro v
      by_cases hv : |v| ≤ hi
      · rw [hHmain v hv]
        calc (CW / (1 + v ^ 2)) * Bmain0 = (CW * Bmain0) * (1 + v ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
              ring
          _ ≤ (CW * Bmain0) * (1 + v ^ 2)⁻¹ +
                (K5 * CD * Ctail0) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
              have h1 : 0 ≤ K5 * CD * Ctail0 := mul_nonneg (mul_nonneg hK50 hCD0) hCtail00
              have h2 : 0 ≤ (1 + |v|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
              linarith only [mul_nonneg h1 h2]
      · push_neg at hv
        rw [hHtail v hv]
        have hrle : (1 + |v|) ^ (-(5 / 2 : ℝ)) ≤ (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg v])
          norm_num
        have h1 : 0 ≤ K5 * CD * Ctail0 := mul_nonneg (mul_nonneg hK50 hCD0) hCtail00
        have hstep := mul_le_mul_of_nonneg_left hrle h1
        have hcw : 0 ≤ (CW * Bmain0) * (1 + v ^ 2)⁻¹ :=
          mul_nonneg (mul_nonneg hCW0 hBmain00) (by positivity)
        linarith only [hstep, hcw]
    refine ((integrable_inv_one_add_sq.const_mul (CW * Bmain0)).add
      (integrable_one_add_abs_rpow.const_mul (K5 * CD * Ctail0))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (hHfun0 v)]
    exact hmaj v

  -- integrability of `F t` and the sum/integral interchange
  have hFint : ∀ t ∈ S, MeasureTheory.Integrable (F t) := by
    intro t ht
    let KF : ℝ := 2 * CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) * QP
    have hKF0 : 0 ≤ KF := by
      have h1 : 0 ≤ 2 * CW := mul_nonneg (by norm_num) hCW0
      have h2 : 0 ≤ 2 * CW * CL := mul_nonneg h1 hCLpos.le
      have h3 : 0 ≤ 2 * CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) :=
        mul_nonneg h2 (Real.sqrt_nonneg _)
      exact mul_nonneg h3 hQP0
    have hpoint : ∀ v : ℝ, F t v ≤ KF * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
      intro v
      have htS := hS t ht
      have ht0 : 0 ≤ t := le_trans (Real.rpow_nonneg hx0.le _) htS.1
      have htle : t ≤ hi := by dsimp only [hi]; exact htS.2.1
      have hvt : |v - t| + 1 ≤ (hi + 1) * (1 + |v|) := by
        have h1 : |v - t| ≤ |v| + t := by
          calc |v - t| ≤ |v| + |t| := abs_sub _ _
            _ = |v| + t := by rw [abs_of_nonneg ht0]
        have hv0 : 0 ≤ |v| := abs_nonneg v
        have htle' : t ≤ hi := htle
        calc |v - t| + 1 ≤ (|v| + t) + 1 := by linarith only [h1]
          _ ≤ |v| + hi + 1 := by linarith only [htle']
          _ ≤ (hi + 1) * (1 + |v|) := by
              have h3 : 0 ≤ hi * |v| := mul_nonneg (by linarith only [hhi1]) hv0
              rw [show (hi + 1) * (1 + |v|) = |v| + hi + 1 + hi * |v| by ring]
              linarith only [h3]
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hLt : ‖χ.LFunction (Thm4.half (v - t))‖ ≤
          CL * Real.sqrt ((q : ℝ) * (hi + 1)) * (1 + |v|) ^ (1 / 2 : ℝ) := by
        have h1 := hCL q χ (v - t) hq
        have h2 : (q : ℝ) * (|v - t| + 1) ≤ (q : ℝ) * ((hi + 1) * (1 + |v|)) :=
          mul_le_mul_of_nonneg_left hvt hq0
        have h3 : ((q : ℝ) * ((hi + 1) * (1 + |v|))) ^ (1 / 2 : ℝ) =
            Real.sqrt ((q : ℝ) * (hi + 1)) * (1 + |v|) ^ (1 / 2 : ℝ) := by
          rw [show (q : ℝ) * ((hi + 1) * (1 + |v|)) = ((q : ℝ) * (hi + 1)) * (1 + |v|) by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow]
        calc ‖χ.LFunction (Thm4.half (v - t))‖ ≤ CL * ((q : ℝ) * (|v - t| + 1)) ^ (1 / 2 : ℝ) := h1
          _ ≤ CL * ((q : ℝ) * ((hi + 1) * (1 + |v|))) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) hCLpos.le
          _ = CL * (Real.sqrt ((q : ℝ) * (hi + 1)) * (1 + |v|) ^ (1 / 2 : ℝ)) := by rw [h3]
          _ = CL * Real.sqrt ((q : ℝ) * (hi + 1)) * (1 + |v|) ^ (1 / 2 : ℝ) := by ring
      have hWv : ‖W ((v : ℂ) * Complex.I)‖ ≤ CW / (1 + v ^ 2) := by
        have hb := hCW ((v : ℂ) * Complex.I) (by simp) (by simp)
        have him : (((v : ℂ) * Complex.I).im) = v := by simp
        rw [him, sq_abs] at hb
        exact hb
      have hMN := hQP (v - t)
      have hker := ker_bound_k7q2 v
      have hstep1 : F t v ≤ (CW / (1 + v ^ 2)) *
          (CL * Real.sqrt ((q : ℝ) * (hi + 1)) * (1 + |v|) ^ (1 / 2 : ℝ)) * QP := by
        calc F t v = (‖W ((v : ℂ) * Complex.I)‖ * ‖χ.LFunction (Thm4.half (v - t))‖) *
              (‖Mfun (Thm4.half (v - t))‖ * ‖Nfun (Thm4.half (v - t))‖) := by
              dsimp only [F]
              ring
          _ ≤ ((CW / (1 + v ^ 2)) * (CL * Real.sqrt ((q : ℝ) * (hi + 1)) *
                (1 + |v|) ^ (1 / 2 : ℝ))) * QP :=
              mul_le_mul (mul_le_mul hWv hLt (norm_nonneg _)
                  (div_nonneg hCW0 (by positivity))) hMN
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (div_nonneg hCW0 (by positivity))
                  (mul_nonneg (mul_nonneg hCLpos.le (Real.sqrt_nonneg _))
                    (Real.rpow_nonneg (by linarith only [abs_nonneg v] : (0 : ℝ) ≤ 1 + |v|) _)))
      have hstep2 : (CW / (1 + v ^ 2)) * (CL * Real.sqrt ((q : ℝ) * (hi + 1)) *
            (1 + |v|) ^ (1 / 2 : ℝ)) * QP =
          (CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) * QP) *
            ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2)) := by
        have hv2 : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
        field_simp [hv2]
      have hcoefker : 0 ≤ CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) * QP := by
        have h1 : 0 ≤ CW * CL := mul_nonneg hCW0 hCLpos.le
        exact mul_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _)) hQP0
      calc F t v ≤ (CW / (1 + v ^ 2)) * (CL * Real.sqrt ((q : ℝ) * (hi + 1)) *
              (1 + |v|) ^ (1 / 2 : ℝ)) * QP := hstep1
        _ = (CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) * QP) *
              ((1 + |v|) ^ (1 / 2 : ℝ) / (1 + v ^ 2)) := hstep2
        _ ≤ (CW * CL * Real.sqrt ((q : ℝ) * (hi + 1)) * QP) *
              (2 * (1 + |v|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hker hcoefker
        _ = KF * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by dsimp only [KF]; ring
    refine (integrable_one_add_abs_rpow.const_mul KF).mono' (hFcont t).aestronglyMeasurable ?_
    filter_upwards with v
    have hnn : 0 ≤ F t v := by
      dsimp only [F]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpoint v
  have hFsum_eq : (∫ v : ℝ, Fsum v) = ∑ t ∈ S, ∫ v : ℝ, F t v :=
    MeasureTheory.integral_finsetSum S (f := fun t => F t) hFint
  have hnonneg_Fsum : ∀ v : ℝ, 0 ≤ Fsum v := by
    intro v
    dsimp only [Fsum]
    apply Finset.sum_nonneg
    intro t ht
    dsimp only [F]
    positivity
  have hIntF_le_H : (∫ v : ℝ, Fsum v) ≤ ∫ v : ℝ, Hfun v :=
    MeasureTheory.integral_mono_of_nonneg (f := Fsum) (g := Hfun)
      (Filter.Eventually.of_forall hnonneg_Fsum) hHint
      (Filter.Eventually.of_forall hFsum_le_Hfun)
  have hHfun_int : (∫ v : ℝ, Hfun v) ≤
      4 * CW * Bmain0 + (4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ)) := by
    have hsplit := MeasureTheory.integral_add_compl (μ := MeasureTheory.volume) (s := Set.Icc (-hi) hi)
      measurableSet_Icc hHint
    rw [← hsplit]
    apply add_le_add
    · have hmain_eq : (∫ v in Set.Icc (-hi) hi, Hfun v) =
          (CW * Bmain0) * ∫ v in (-hi)..hi, (1 + v ^ 2)⁻¹ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith only [hhi1] : -hi ≤ hi)]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le (by linarith only [hhi1] : -hi ≤ hi)] at hv
        have habs : |v| ≤ hi := abs_le.mpr ⟨by linarith only [hv.1], hv.2⟩
        rw [hHmain v habs, div_eq_mul_inv]
        ring
      rw [hmain_eq, integral_inv_one_add_sq]
      have hle : Real.arctan hi - Real.arctan (-hi) ≤ 4 := by
        rw [Real.arctan_neg]
        have h1 := Real.arctan_lt_pi_div_two hi
        have h2 := Real.pi_lt_four
        linarith only [h1, h2]
      have hnn : 0 ≤ CW * Bmain0 := mul_nonneg hCW0 hBmain00
      calc (CW * Bmain0) * (Real.arctan hi - Real.arctan (-hi))
          ≤ (CW * Bmain0) * 4 := mul_le_mul_of_nonneg_left hle hnn
        _ = 4 * CW * Bmain0 := by ring
    · have hcomp_sub : (Set.Icc (-hi) hi)ᶜ ⊆ Set.Iic (-hi) ∪ Set.Ioi hi := by
        intro v hvv
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hvv
        rcases hvv with h | h
        · left
          simp only [Set.mem_Iic]
          linarith only [h]
        · right
          exact h
      have hmono : (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v) ≤
          ∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v := by
        apply MeasureTheory.setIntegral_mono_set hHint.integrableOn
        · exact Filter.Eventually.of_forall hHfun0
        · exact Filter.Eventually.of_forall (fun v hvv => hcomp_sub hvv)
      have hdisj : Disjoint (Set.Iic (-hi)) (Set.Ioi hi) := by
        rw [Set.disjoint_left]
        intro x hx hy
        simp only [Set.mem_Iic] at hx
        simp only [Set.mem_Ioi] at hy
        linarith only [hx, hy, hhi1]
      have hunion : (∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v) =
          (∫ v in Set.Iic (-hi), Hfun v) + (∫ v in Set.Ioi hi, Hfun v) :=
        MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hHint.integrableOn hHint.integrableOn
      have heven : ∀ v : ℝ, Hfun (-v) = Hfun v := by
        intro v
        dsimp only [Hfun]
        rw [abs_neg, show (-v) ^ 2 = v ^ 2 by ring]
      have hIic_eq : (∫ v in Set.Iic (-hi), Hfun v) = ∫ v in Set.Ioi hi, Hfun v := by
        have h := integral_comp_neg_Ioi hi Hfun
        rw [show (fun x : ℝ => Hfun (-x)) = Hfun from funext heven] at h
        exact h.symm
      have hIoi_bound : (∫ v in Set.Ioi hi, Hfun v) ≤
          K5 * CD * Ctail0 * ((2 / 3) * hi ^ (-(3 / 2 : ℝ))) := by
        have hEqOn : Set.EqOn Hfun (fun v : ℝ => K5 * CD * Ctail0 * (1 + v) ^ (-(5 / 2 : ℝ)))
            (Set.Ioi hi) := by
          intro v hv
          have hv' : hi < v := by simpa using hv
          have hvpos : 0 < v := by linarith only [hhi1, hv']
          rw [hHtail v (by rw [abs_of_pos hvpos]; exact hv'), abs_of_pos hvpos]
        have hEq := MeasureTheory.setIntegral_congr_fun (μ := MeasureTheory.volume) measurableSet_Ioi hEqOn
        rw [hEq]
        have hc0 : 0 ≤ K5 * CD * Ctail0 := mul_nonneg (mul_nonneg hK50 hCD0) hCtail00
        have hpoint : ∀ v ∈ Set.Ioi hi, (1 + v) ^ (-(5 / 2 : ℝ)) ≤ v ^ (-(5 / 2 : ℝ)) := by
          intro v hv
          have hv' : hi < v := by simpa using hv
          have hv0 : 0 < v := by linarith only [hhi1, hv']
          exact Real.rpow_le_rpow_of_nonpos hv0 (by linarith only [abs_nonneg v]) (by norm_num)
        have hint_v : MeasureTheory.IntegrableOn (fun v : ℝ => K5 * CD * Ctail0 * v ^ (-(5 / 2 : ℝ)))
            (Set.Ioi hi) :=
          (integrableOn_Ioi_rpow_of_lt (a := -(5 / 2 : ℝ)) (by norm_num) (c := hi) (by linarith only [hhi1])).const_mul _
        have hf_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi hi)]
            (fun v : ℝ => K5 * CD * Ctail0 * (1 + v) ^ (-(5 / 2 : ℝ))) := by
          filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with v hv
          have hv' : hi < v := by simpa using hv
          have hvpos : 0 < v := by linarith only [hhi1, hv']
          exact mul_nonneg hc0 (Real.rpow_nonneg (by linarith only [hvpos.le]) _)
        have hle := MeasureTheory.integral_mono_of_nonneg
          (μ := MeasureTheory.volume.restrict (Set.Ioi hi))
          (f := fun v : ℝ => K5 * CD * Ctail0 * (1 + v) ^ (-(5 / 2 : ℝ)))
          (g := fun v : ℝ => K5 * CD * Ctail0 * v ^ (-(5 / 2 : ℝ)))
          hf_ae
          hint_v
          (by
            filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with v hv
            exact mul_le_mul_of_nonneg_left (hpoint v hv) hc0)
        refine hle.trans ?_
        rw [MeasureTheory.integral_const_mul]
        have hval : (∫ v in Set.Ioi hi, v ^ (-(5 / 2 : ℝ))) = (2 / 3) * hi ^ (-(3 / 2 : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (a := -(5 / 2 : ℝ)) (by norm_num) (c := hi) (by linarith only [hhi1])]
          have hexp : (-(5 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) := by ring
          rw [hexp]
          field_simp
        rw [hval]
      calc (∫ v in (Set.Icc (-hi) hi)ᶜ, Hfun v)
          ≤ ∫ v in (Set.Iic (-hi) ∪ Set.Ioi hi), Hfun v := hmono
        _ = (∫ v in Set.Iic (-hi), Hfun v) + (∫ v in Set.Ioi hi, Hfun v) := hunion
        _ = 2 * ∫ v in Set.Ioi hi, Hfun v := by rw [hIic_eq]; ring
        _ ≤ 2 * (K5 * CD * Ctail0 * ((2 / 3) * hi ^ (-(3 / 2 : ℝ)))) := by linarith only [hIoi_bound]
        _ = (4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ)) := by ring

  have hsum_bound : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      (∑ t ∈ S, ‖Rterm t‖) + (1 / (2 * Real.pi)) * ∫ v : ℝ, Fsum v := by
    have h1 : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
        ∑ t ∈ S, (‖Rterm t‖ + (1 / (2 * Real.pi)) * ∫ v : ℝ, F t v) :=
      Finset.sum_le_sum hnorm_t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hFsum_eq] at h1
    exact h1
  have hTermA : 8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
        (1 + Real.log x) ^ (2 * 2 ^ KB + 1) ≤
      8 * CW * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
    have hEvA : (1 + Real.log x) ^ (((2 * 2 ^ KB + 1 : ℕ) : ℝ) + A) ≤ x ^ (ε / 16) := by
      refine le_trans ?_ hxEv
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1] : (1 : ℝ) ≤ 1 + Real.log x)
      have h1 : ((2 * 2 ^ KB + 1 : ℕ) : ℝ) ≤
          ((2 * 2 ^ (2 * KB) + 4 * 2 ^ KB + 100 : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        have hKpow : 2 ^ KB ≤ 2 ^ (2 * KB) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      dsimp only [Ntot]
      linarith only [h1, hA]
    have hterm_eq : 8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1) =
        (8 * CW) * x ^ ((1 / 2 : ℝ) - ((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (((2 * 2 ^ KB + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (1 + Real.log x) (2 * 2 ^ KB + 1)]
      have hxd : x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) =
          x ^ ((1 / 2 : ℝ) - ((0.45 - 2 * ε / 3) / 2)) := by
        rw [← Real.rpow_add hx0]
        congr 1
      calc 8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
            (1 + Real.log x) ^ (((2 * 2 ^ KB + 1 : ℕ) : ℝ))
          = 8 * CW * (x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2))) *
              (1 + Real.log x) ^ (((2 * 2 ^ KB + 1 : ℕ) : ℝ)) := by ac_rfl
        _ = (8 * CW) * x ^ ((1 / 2 : ℝ) - ((0.45 - 2 * ε / 3) / 2)) *
              (1 + Real.log x) ^ (((2 * 2 ^ KB + 1 : ℕ) : ℝ)) := by rw [hxd]
    rw [hterm_eq]
    have hC0 : 0 ≤ 8 * CW := by linarith only [hCW0]
    have hδ : ε / 16 ≤ (0.45 - 2 * ε / 3) / 2 := by linarith only [hε20]
    exact absorb_k7q2 hxgt1 hx0 hA hδ hC0 hEvA
  have hTermB : (1 / (2 * Real.pi)) * (4 * CW * Bmain0) ≤
      (2 * CW * Cmain) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
    have heq : (1 / (2 * Real.pi)) * (4 * CW * Bmain0) =
        ((2 * CW * Cmain) / Real.pi) * x ^ ((1 / 2 : ℝ) - ε / 8) *
          (1 + Real.log x) ^ Ntot := by
      dsimp only [Bmain0]
      have hpi : (1 / (2 * Real.pi)) * 4 = 2 / Real.pi := by
        field_simp [Real.pi_pos.ne']
        ring
      have hdiv : (2 * CW * Cmain) / Real.pi = (2 / Real.pi) * CW * Cmain := by ring
      rw [hdiv]
      calc (1 / (2 * Real.pi)) *
            (4 * CW * (Cmain * x ^ ((1 / 2 : ℝ) - ε / 8) * (1 + Real.log x) ^ Ntot))
          = ((1 / (2 * Real.pi)) * 4) * CW * Cmain * x ^ ((1 / 2 : ℝ) - ε / 8) *
              (1 + Real.log x) ^ Ntot := by ac_rfl
        _ = (2 / Real.pi) * CW * Cmain * x ^ ((1 / 2 : ℝ) - ε / 8) *
              (1 + Real.log x) ^ Ntot := by rw [hpi]
    rw [heq]
    have hC0 : 0 ≤ 2 * CW * Cmain / Real.pi := by
      have h2CW : 0 ≤ 2 * CW := mul_nonneg (by norm_num) hCW0
      have h2CWC : 0 ≤ 2 * CW * Cmain := mul_nonneg h2CW hCmain0
      exact div_nonneg h2CWC (Real.pi_pos.le)
    exact absorb_k7q2 hxgt1 hx0 hA (by linarith only [hε] : ε / 16 ≤ ε / 8) hC0 hxEv
  have hTermC : (1 / (2 * Real.pi)) * ((4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) ≤
      (4 * K5 * CD * CL) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
    have hhi : hi * hi ^ (-(3 / 2 : ℝ)) = hi ^ (-(1 / 2 : ℝ)) := by
      have hstep : hi * hi ^ (-(3 / 2 : ℝ)) = hi ^ (1 : ℝ) * hi ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_one]
      rw [hstep, ← Real.rpow_add (by linarith only [hhi1] : (0 : ℝ) < hi)]
      congr 1
      norm_num
    have heq1 : (1 / (2 * Real.pi)) * ((4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) =
        ((4 * K5 * CD * CL) / Real.pi) * (Real.sqrt (q : ℝ) * QP * hi ^ (-(1 / 2 : ℝ))) := by
      have hCtail0' : Ctail0 = 6 * hi * CL * Real.sqrt (q : ℝ) * QP := rfl
      rw [hCtail0']
      have hcoef : (1 / (2 * Real.pi)) * ((4 / 3 : ℝ) * 6) = 4 / Real.pi := by
        field_simp [Real.pi_pos.ne']
        ring
      have hdiv : (4 * K5 * CD * CL) / Real.pi = (4 / Real.pi) * K5 * CD * CL := by ring
      rw [hdiv]
      calc (1 / (2 * Real.pi)) *
            ((4 / 3) * K5 * CD * (6 * hi * CL * Real.sqrt (q : ℝ) * QP) * hi ^ (-(3 / 2 : ℝ)))
          = ((1 / (2 * Real.pi)) * ((4 / 3 : ℝ) * 6)) * K5 * CD * CL *
              (Real.sqrt (q : ℝ) * QP) * (hi * hi ^ (-(3 / 2 : ℝ))) := by ac_rfl
        _ = (4 / Real.pi) * K5 * CD * CL * (Real.sqrt (q : ℝ) * QP) *
              (hi * hi ^ (-(3 / 2 : ℝ))) := by rw [hcoef]
        _ = (4 / Real.pi) * K5 * CD * CL * (Real.sqrt (q : ℝ) * QP * hi ^ (-(1 / 2 : ℝ))) := by rw [hhi]; ac_rfl
    rw [heq1]
    have hqhalf : Real.sqrt (q : ℝ) ≤ (1 + Real.log x) ^ A := by
      rw [Real.sqrt_eq_rpow]
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by norm_num)
        _ = (q : ℝ) := Real.rpow_one _
        _ ≤ (1 + Real.log x) ^ A := hNq
    have hhi_rewrite : hi ^ (-(1 / 2 : ℝ)) = x ^ (-((0.45 - 2 * ε / 3) / 2)) := by
      dsimp only [hi]
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    have hbound : Real.sqrt (q : ℝ) * QP * hi ^ (-(1 / 2 : ℝ)) ≤
        x ^ (1 / 2 - ε / 16 : ℝ) *
          (1 + Real.log x) ^ (((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A) := by
      have hsqQP : Real.sqrt (q : ℝ) * QP * hi ^ (-(1 / 2 : ℝ)) ≤
          (1 + Real.log x) ^ A * QP * hi ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.rpow_nonneg hx0.le _) _)
        exact mul_le_mul_of_nonneg_right hqhalf hQP0
      refine hsqQP.trans ?_
      have hxle : x ^ ((m + n) / 2 + ε / 8) * hi ^ (-(1 / 2 : ℝ)) ≤
          x ^ (1 / 2 - ε / 16 : ℝ) := by
        rw [hhi_rewrite, ← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        linarith only [hmn, hε20]
      have hlogeq : (1 + Real.log x) ^ A * (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1) =
          (1 + Real.log x) ^ (((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A) := by
        rw [← Real.rpow_natCast (1 + Real.log x) (2 * 2 ^ (2 * KB) + 1),
          ← Real.rpow_add (by linarith only [hlog1] : (0 : ℝ) < 1 + Real.log x)]
        congr 1
        ring
      dsimp only [QP]
      calc (1 + Real.log x) ^ A * (x ^ ((m + n) / 2 + ε / 8) *
              (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1)) * hi ^ (-(1 / 2 : ℝ))
          = ((1 + Real.log x) ^ A * (x ^ ((m + n) / 2 + ε / 8) * hi ^ (-(1 / 2 : ℝ)))) *
              (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1) := by ring
        _ ≤ ((1 + Real.log x) ^ A * x ^ (1 / 2 - ε / 16 : ℝ)) *
              (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hxle (Real.rpow_nonneg (by linarith only [h1L0]) _)
        _ = x ^ (1 / 2 - ε / 16 : ℝ) *
              (1 + Real.log x) ^ (((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A) := by
            calc ((1 + Real.log x) ^ A * x ^ (1 / 2 - ε / 16 : ℝ)) *
                  (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1)
                = ((1 + Real.log x) ^ A * (1 + Real.log x) ^ (2 * 2 ^ (2 * KB) + 1)) *
                    x ^ (1 / 2 - ε / 16 : ℝ) := by ring
              _ = x ^ (1 / 2 - ε / 16 : ℝ) *
                    (1 + Real.log x) ^ (((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A) := by
                  rw [hlogeq]
                  ring
    have hEvC : (1 + Real.log x) ^ ((((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A) + A) ≤
        x ^ (ε / 16) := by
      refine le_trans ?_ hxEv
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1] : (1 : ℝ) ≤ 1 + Real.log x)
      have h1 : ((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) ≤
          ((2 * 2 ^ (2 * KB) + 4 * 2 ^ KB + 100 : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        omega
      dsimp only [Ntot]
      linarith only [h1, hA]
    have hcoefC : 0 ≤ (4 * K5 * CD * CL) / Real.pi := by
      have h4 : 0 ≤ 4 * K5 := mul_nonneg (by norm_num) hK50
      have h5 : 0 ≤ 4 * K5 * CD := mul_nonneg h4 hCD0
      have h6 : 0 ≤ 4 * K5 * CD * CL := mul_nonneg h5 hCLpos.le
      exact div_nonneg h6 (Real.pi_pos.le)
    calc ((4 * K5 * CD * CL) / Real.pi) * (Real.sqrt (q : ℝ) * QP * hi ^ (-(1 / 2 : ℝ)))
        ≤ ((4 * K5 * CD * CL) / Real.pi) * (x ^ (1 / 2 - ε / 16 : ℝ) *
            (1 + Real.log x) ^ (((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A)) :=
          mul_le_mul_of_nonneg_left hbound hcoefC
      _ = ((4 * K5 * CD * CL) / Real.pi) * x ^ (1 / 2 - ε / 16 : ℝ) *
            (1 + Real.log x) ^ ((((2 * 2 ^ (2 * KB) + 1 : ℕ) : ℝ) + A)) := by ac_rfl
      _ ≤ ((4 * K5 * CD * CL) / Real.pi) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
          exact absorb_k7q2 hxgt1 hx0 hA (le_refl _) hcoefC hEvC
  have hCeq : (8 * CW * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
      ((2 * CW * Cmain) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
      ((4 * K5 * CD * CL) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) =
      C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
    have hCdef : C = 8 * CW + (2 * CW * Cmain) / Real.pi + (4 * K5 * CD * CL) / Real.pi := rfl
    rw [hCdef]
    ring
  have hsum1 : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block δ m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      (∑ t ∈ S, ‖Rterm t‖) + (1 / (2 * Real.pi)) * ∫ v : ℝ, Fsum v := hsum_bound
  have hsum2 : (∑ t ∈ S, ‖Rterm t‖) + (1 / (2 * Real.pi)) * ∫ v : ℝ, Fsum v ≤
      (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (∫ v : ℝ, Hfun v) := by
    apply add_le_add hRes_bound
    exact mul_le_mul_of_nonneg_left hIntF_le_H (by positivity)
  have hsum3 : (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (∫ v : ℝ, Hfun v) ≤
      (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (4 * CW * Bmain0 +
          (4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) := by
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hHfun_int (by positivity))
  have hsum4 : (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (4 * CW * Bmain0 +
          (4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) ≤
      (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (4 * CW * Bmain0) +
        (1 / (2 * Real.pi)) * ((4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) :=
    le_of_eq (by ring)
  have hsum5 : (8 * CW * x ^ (1 / 2 : ℝ) * x ^ (-((0.45 - 2 * ε / 3) / 2)) *
          (1 + Real.log x) ^ (2 * 2 ^ KB + 1)) +
        (1 / (2 * Real.pi)) * (4 * CW * Bmain0) +
        (1 / (2 * Real.pi)) * ((4 / 3) * K5 * CD * Ctail0 * hi ^ (-(3 / 2 : ℝ))) ≤
      (8 * CW * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
        ((2 * CW * Cmain) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
        ((4 * K5 * CD * CL) / Real.pi * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
    linarith only [hTermA, hTermB, hTermC]
  have hmain := hsum1.trans (hsum2.trans (hsum3.trans (hsum4.trans hsum5)))
  exact hmain.trans (le_of_eq hCeq)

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
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro ε hε hε20 m n hm hn hlg a b ha hb A hA
  let KB : ℕ := ⌈4 * B + 4⌉₊
  have hKB : 4 * B + 4 ≤ (KB : ℝ) := Nat.le_ceil (4 * B + 4)
  obtain ⟨C, X, hC⟩ :=
    block_sum_bound_k7q2 B hB KB hKB ε hε hε20 m n hm hn hlg a b ha hb A hA
  refine ⟨2 * |C|, max (max X (Real.exp 1)) 4, ?_⟩
  intro x hx q hq hqlog χ j T S hS hsep
  have hxX : X ≤ x :=
    le_trans (le_trans (le_max_left X (Real.exp 1)) (le_max_left (max X (Real.exp 1)) 4)) hx
  have hxexp1 : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right X (Real.exp 1)) (le_max_left (max X (Real.exp 1)) 4)) hx
  have hxgt1 : 1 < x := by
    have h2 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith only [this]
    linarith only [h2, hxexp1]
  have hlogpos : 0 < Real.log x := Real.log_pos hxgt1
  have hδ2 : ε - 12 * (j : ℝ) * Real.log 2 / Real.log x ≤ ε := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h1 : 0 ≤ 12 * (j : ℝ) * Real.log 2 / Real.log x := by
      apply div_nonneg
      · have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        positivity
      · exact hlogpos.le
    linarith only [h1]
  have hδ2' : ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x ≤ ε := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h1 : 0 ≤ 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x := by
      apply div_nonneg
      · have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        positivity
      · exact hlogpos.le
    linarith only [h1]
  have h1 := hC x hxX q hq hqlog χ
    (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) hδ2 T S hS hsep
  have h2 := hC x hxX q hq hqlog χ
    (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) hδ2' T S hS hsep
  have hstep : ∀ t ∈ S,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖
      ≤ ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ +
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ := by
    intro t ht
    have hsub : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) =
        (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) -
        (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [upperTDyadicPiece_eq_sub_k7q2 ε m n a b x hxgt1 j k]
      push_cast
      ring
    rw [hsub]
    exact norm_sub_le _ _
  have hsum_le : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) +
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep
  have hP : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hlogpos.le _)
  calc (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (upperTDyadicPiece ε m n a b j x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖)
      ≤ (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * (j : ℝ) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) +
        (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block (ε - 12 * ((j : ℝ) + 1) * Real.log 2 / Real.log x) m n a b x k : ℂ) *
            χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) := hsum_le
    _ ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := add_le_add h1 h2
    _ ≤ |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) +
          |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
        have hx12 : (0 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
        have hlA : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogpos.le _
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hx12) hlA
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hx12) hlA
    _ = 2 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by ring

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

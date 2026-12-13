/-
Split of the MEDIUM LEAF `leaf_wu_R2_case_one_coprime_removal`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 119, the removal of (n, m) = 1 in case I by
relation 3.5. ROUTE BURST burst-20261211, session S1, KEEP GOING on target Cai2002, part p4 of
claude/Cai2002-S1-b1211.

* LEAF `leaf_wu_R2_removal_count`, class MEDIUM: the character free count behind relation 3.5,
  the sum over l at most L and n with z < l n at most z + h and (n, m) > 1 of Lambda(n) is
  O(log^3 x (h L / x + 1)).
* PROVED `wu_char_card_le`: at most phi(f) characters mod f.
* PROVED `wu_R2_removal_pointwise`: |E_m| at most |E'_m| plus that count, for every chi.
* PROVED `wu_R2_case_one_coprime_removal_of_count`, part p8: the same with the count as a
  hypothesis.
* PROVED `wu_R2_case_one_coprime_removal_of_parts`: the exact statement of
  `leaf_wu_R2_case_one_coprime_removal` from the LEAF: at most 4 Q'^2 pairs f, chi in the block,
  H at most x^theta, Q' L at most x^(9/10) in case I with epsilon at most 1/100, and
  log x ^ (A + 8) at most x^(1/10) / (8 C) for large x.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2CaseOne

open Filter Finset Real Asymptotics
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 119, the count behind relation 3.5 in case I: for x at least 2, m at least
1 and at most x, L at most x, x/2 < z at most x and 0 at most h at most x, the sum over l at most
L and n with z < l n at most z + h and (n, m) > 1 of Lambda(n) is O(log^3 x (h L / x + 1)).
Proof plan: Lambda(n) > 0 with (n, m) > 1 forces n = p^k with p | m; there are at most
omega(m) log_2 (2x) such p^k up to 2x, Lambda(p^k) at most log (2x), and p^k > z / l at least
x / (2L), so each p^k has at most h / p^k + 1, at most 2 h L / x + 1, values of l. Class MEDIUM. -/
theorem leaf_wu_R2_removal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (L : ℝ) ≤ x →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n ≤ C * Real.log x ^ 3 * (h * L / x + 1) := by
  sorry

/-- The number of characters mod f in a filter is at most phi(f), as `wu_prim_card_le` of
Split118WuR2Small.lean. -/
theorem wu_char_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop)
    [DecidablePred P] :
    (((univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

/-- Wu 1993 page 119, relation 3.5 pointwise: |E_m(z, h, chi)| is at most |E'_m(z, h, chi)|,
the sum without (n, m) = 1, plus the sum over l at most L and n with (n, m) > 1 of Lambda(n). -/
theorem wu_R2_removal_pointwise (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L m χ z h‖ ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  set W : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with ha
  set T := (Icc 1 L).filter (fun l => l.Coprime m) with hT
  have hE : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n := by
    unfold wuEm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hW, Finset.filter_filter]
    simp only [and_assoc]
    rfl
  have hsplit : ∀ l, ∑ n ∈ W l, a n = ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n +
      ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n :=
    fun l => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n
  have hE' : ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n = wuEm g L m χ z h + R := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsplit l, mul_add]
  have hR : ‖R‖ ≤ ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L)) ?_).trans' ?_
    · intro l _ _
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    · refine Finset.sum_le_sum (fun l _ => ?_)
      rw [norm_mul, norm_mul]
      have hgl : ‖(g l : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg l
      have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hin : ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ ≤
          ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ _)
      have h0 : 0 ≤ ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := norm_nonneg _
      calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖
          ≤ 1 * 1 * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hin
  have : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n - R := by
    rw [hE']; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hR)

open Classical in
/-- Wu 1993 page 119: the exact statement of `leaf_wu_R2_case_one_coprime_removal` from the count
of `leaf_wu_R2_removal_count` taken as a hypothesis, summed over the at most 4 Q'^2 pairs f, chi
of the block. Added in part p8 so that a proof of the count closes the removal. -/
theorem wu_R2_case_one_coprime_removal_of_count
    (hcount : type_of% leaf_wu_R2_removal_count) :
    type_of% leaf_wu_R2_case_one_coprime_removal := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA B hB
  obtain ⟨C, hC, HC⟩ := hcount
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 8) (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (8 * C) by positivity)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨1, one_pos, max x1 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ'1 hQQ
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1' : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2 : 2 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); have := Real.exp_one_gt_d9; linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x)
  have hQx : Q' ≤ x ^ (θ - 1 / 2) := hQQ.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  set Blk := (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
    (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q') with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set D : ℝ := C * Real.log x ^ 3 * (x ^ θ * LL / x + 1) with hD
  -- the count for each pair
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
              (fun n => ¬ n.Coprime (M f χ)),
            ArithmeticFunction.vonMangoldt n ≤ D := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hθ1
        _ = x := Real.rpow_one x)
    refine (HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx).trans ?_
    rw [hD]
    have : H f χ * LL / x ≤ x ^ θ * LL / x := by
      gcongr
    have h3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  -- the number of pairs is at most 4 Q'^2
  have hpairs : ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ 4 * Q' ^ 2 := by
    have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
      intro f hf
      rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
      rw [Finset.mem_Icc]
      refine ⟨by omega, Nat.le_floor hf.2.2⟩
    have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by linarith)
    calc ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ ∑ f ∈ Blk, 2 * Q' := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
          refine (wu_char_card_le f (by omega) _).trans ?_
          exact (Nat.cast_le.mpr (Nat.totient_le f)).trans hf.2.2
      _ = Blk.card * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Q' * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 4 * Q' ^ 2 := by ring
  -- the pointwise removal summed
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      ∑ f ∈ Blk, ((Prim f).card : ℝ) * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    exact (wu_R2_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)).trans
      (add_le_add le_rfl (hcount f hf χ hχ))
  -- the error is at most Q' x^theta / log x ^ (A + 5)
  have hD0 : 0 ≤ D := by positivity
  have hQLL : Q' * LL ≤ x ^ ((9 : ℝ) / 10) := by
    calc Q' * LL ≤ x ^ (θ - 1 / 2) * x ^ ((5 * θ - 3) / 2 - ε) :=
          mul_le_mul hQx hLLle (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((θ - 1 / 2) + ((5 * θ - 3) / 2 - ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hsplit10 : x ^ ((9 : ℝ) / 10) = x * x ^ (-(1 : ℝ) / 10) := by
    rw [← Real.rpow_one_add' hxpos.le (by norm_num)]; norm_num
  have hpos10 : 0 < x ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
  have hinv10 : x ^ (-(1 : ℝ) / 10) = 1 / x ^ ((1 : ℝ) / 10) := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hxpos.le]
    exact (one_div _).symm
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
  have hQ'x : Q' ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    refine hQx.trans ?_
    rw [← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hkey : Q' * (x ^ θ * LL / x + 1) ≤ 2 * x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    have h1 : Q' * (x ^ θ * LL / x) ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
      rw [show Q' * (x ^ θ * LL / x) = x ^ θ * (Q' * LL) / x by ring]
      rw [div_le_iff₀ hxpos]
      calc x ^ θ * (Q' * LL) ≤ x ^ θ * x ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hQLL hxθ.le
        _ = x ^ θ * x ^ (-(1 : ℝ) / 10) * x := by rw [hsplit10]; ring
    nlinarith
  have hlog : Real.log x ^ (A + 8) ≤ 1 / (8 * C) * x ^ ((1 : ℝ) / 10) := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg hpos10.le] at this
    exact this
  have hpow : Real.log x ^ (A + 8) = Real.log x ^ 3 * Real.log x ^ (A + 5) := by
    rw [show A + 8 = ((3 : ℕ) : ℝ) + (A + 5) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hP5 : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have herr : ∑ f ∈ Blk, ((Prim f).card : ℝ) * D ≤ 1 * Q' * x ^ θ / log x ^ (A + 5) := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hpairs hD0).trans ?_
    rw [hD, one_mul, le_div_iff₀ hP5]
    have hQ0 : 0 ≤ Q' := by linarith
    calc 4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * LL / x + 1)) * Real.log x ^ (A + 5)
        = 4 * C * Q' * (Q' * (x ^ θ * LL / x + 1)) * (Real.log x ^ 3 * Real.log x ^ (A + 5)) := by
          ring
      _ ≤ 4 * C * Q' * (2 * x ^ θ * x ^ (-(1 : ℝ) / 10)) *
            (1 / (8 * C) * x ^ ((1 : ℝ) / 10)) := by
          rw [← hpow]
          gcongr
      _ = Q' * x ^ θ * (x ^ (-(1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by
          field_simp
          norm_num
      _ = Q' * x ^ θ := by
          rw [hinv10, one_div, inv_mul_cancel₀ hpos10.ne', mul_one]
  exact hsum.trans (add_le_add le_rfl herr)

open Classical in
/-- Wu 1993 page 119: the exact statement of `leaf_wu_R2_case_one_coprime_removal` from
`leaf_wu_R2_removal_count`. -/
theorem wu_R2_case_one_coprime_removal_of_parts :
    type_of% leaf_wu_R2_case_one_coprime_removal :=
  wu_R2_case_one_coprime_removal_of_count leaf_wu_R2_removal_count

#print axioms leaf_wu_R2_removal_count
#print axioms wu_char_card_le
#print axioms wu_R2_removal_pointwise
#print axioms wu_R2_case_one_coprime_removal_of_count
#print axioms wu_R2_case_one_coprime_removal_of_parts

end LeanLab.Cai2002

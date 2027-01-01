import LeanLab.Cai2002.SPLIT_leaf_wu_R2_case1_general_coprime_removal
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_pps

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: pointwise removal of the coprimality condition on the inner von Mangoldt index.
The norm of the restricted sum is at most the norm of the sum with the inner restriction
removed, plus the nonnegative sum of von Mangoldt weights over non-coprime inner indices. -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal_pointwise
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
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
  exact _root_.LeanLab.Cai2002.leaf_wu_R2_case1_general_removal_pointwise g hg L m χ z h

open Classical in
/-- LEAF: the character-free count for the removal error. For x at least 2, m and L
bounded by x, and a short window (z, z + h] inside (x/2, x], the sum over l at most L
and non-coprime n in the window of the von Mangoldt weight is at most a constant times
log x cubed times (h L / x + 1). -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (L : ℝ) ≤ x →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n ≤ C * Real.log x ^ 3 * (h * L / x + 1) := by
  exact _root_.LeanLab.Cai2002.leaf_wu_R2_case1_general_removal_count

open Classical in
/-- LEAF: the block cardinality bound. The sum over f in (Q', 2 Q'] of the number of
primitive characters modulo f is at most 4 Q'^2. -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal_block_card :
    ∀ Q' : ℝ, 1 ≤ Q' →
      ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        (((univ : Finset (DirichletCharacter ℂ f)).filter
          (fun χ => χ.IsPrimitive)).card : ℝ) ≤ 4 * Q' ^ 2 := by
  exact _root_.LeanLab.Cai2002.leaf_wu_R2_case1_general_block_card

/-- LEAF: the scalar bookkeeping that turns the block cardinality bound and the removal
count into the logarithmic saving. The product of the block error and the explicit
count bound is at most K Q' x^theta / log x^(A + 5) for large x. -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal_error_algebra
    (θ ε A C B : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
      Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      4 * Q' ^ 2 * (C * Real.log x ^ 3 *
          (x ^ θ * ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
        K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  exact _root_.LeanLab.Cai2002.leaf_wu_R2_case1_general_error_algebra θ ε A C B hε hθ1 hθ2 hA hC hB

open Classical in
/-- ASSEMBLY: combine the pointwise removal, the character-free count, the block
cardinality bound and the logarithmic bookkeeping to obtain the target estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hle B hB
  obtain ⟨C, hC, HC⟩ := leaf_wu_R2_large_dyadic_pps_coprime_removal_count
  obtain ⟨K, hK, xk, HK⟩ :=
    leaf_wu_R2_large_dyadic_pps_coprime_removal_error_algebra θ ε A C B hε hθ1 hθ2 hA hC hB
  refine ⟨K, hK, max xk (Real.exp 1), ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ'1 hQQ
  have hxk : xk ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    have := Real.exp_one_gt_d9
    linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x)
  set Blk := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)
    with hPrim
  set D0 : ℝ := C * Real.log x ^ 3 * (x ^ θ * (LL : ℝ) / x + 1) with hD0
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + D0 := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
        _ = x := Real.rpow_one x)
    have hpt := leaf_wu_R2_large_dyadic_pps_coprime_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)
    have hraw := HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx
    have hmono : H f χ * (LL : ℝ) / x + 1 ≤ x ^ θ * (LL : ℝ) / x + 1 := by
      have : H f χ * (LL : ℝ) / x ≤ x ^ θ * (LL : ℝ) / x := by gcongr
      linarith
    have hC3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    have hD := mul_le_mul_of_nonneg_left hmono hC3
    exact hpt.trans (add_le_add le_rfl (hraw.trans hD))
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      (∑ f ∈ Blk, ((Prim f).card : ℝ)) * D0 := by
    calc ∑ f ∈ Blk, ∑ χ ∈ Prim f,
          ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖
        ≤ ∑ f ∈ Blk, ∑ χ ∈ Prim f,
            (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + D0) :=
          Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ hχ => hcount f hf χ hχ))
      _ = (∑ f ∈ Blk, ∑ χ ∈ Prim f,
            ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          ∑ f ∈ Blk, ∑ χ ∈ Prim f, D0 := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard := leaf_wu_R2_large_dyadic_pps_coprime_removal_block_card Q' hQ'1
  have hD0 : 0 ≤ D0 := by positivity
  have herr : (∑ f ∈ Blk, ((Prim f).card : ℝ)) * D0 ≤ K * Q' * x ^ θ / Real.log x ^ (A + 5) :=
    (mul_le_mul_of_nonneg_right hcard hD0).trans (HK x hxk Q' hQ'1 hQQ)
  exact hsum.trans (add_le_add le_rfl herr)

#print axioms leaf_wu_R2_large_dyadic_pps_coprime_removal_split

end LeanLab.Cai2002

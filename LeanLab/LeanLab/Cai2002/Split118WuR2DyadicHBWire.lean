/-
Wiring of the split of `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 120 and 121. ROUTE BURST burst-20261212,
session S2, unit S2-01, target Cai2002, branch claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212.md.

* PROVED `wu_R2_case_one_dyadic_l_of_parts`: the exact statement of
  `leaf_wu_R2_case_one_dyadic_l` from `wu_hb_box_reduction`, the page 120 reduction of E''_m to
  the sums S_j over dyadic boxes, and `wu_hb_S_bound_of_cases`, relation 3.11. The number of
  boxes is at most (log_2 (2x) + 1)^8, at most (c log x)^8 with c = 2 + 1 / log 2, absorbed by
  the saving log x^(-A-14) of 3.11 against the log x^(-A-6) required; the constant is
  15 c^8 K1, 15 being the sum of binom(4, j) for j = 1 to 4.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBReduce
import LeanLab.Cai2002.Split118WuR2DyadicHBS

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- The sum over f, chi, j, i exchanged, so that the bound of relation 3.11 applies box by box. -/
theorem wu_hb_sum_swap (Fs : Finset ℕ) (P : (f : ℕ) → Finset (DirichletCharacter ℂ f)) (J : ℕ)
    (T : (f : ℕ) → DirichletCharacter ℂ f → (j : ℕ) → (Fin (2 * j) → ℕ) → ℝ) (C : ℕ → ℝ) :
    ∑ f ∈ Fs, ∑ χ ∈ P f, ∑ j ∈ Icc 1 4,
        C j * ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J), T f χ j i =
      ∑ j ∈ Icc 1 4, C j *
        ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J),
          ∑ f ∈ Fs, ∑ χ ∈ P f, T f χ j i := by
  calc _ = ∑ f ∈ Fs, ∑ j ∈ Icc 1 4, ∑ χ ∈ P f,
        C j * ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J), T f χ j i :=
        Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
    _ = ∑ j ∈ Icc 1 4, ∑ f ∈ Fs, ∑ χ ∈ P f,
        C j * ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J), T f χ j i :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [← Finset.mul_sum]
        congr 1
        calc ∑ f ∈ Fs, ∑ χ ∈ P f, ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J),
              T f χ j i
            = ∑ f ∈ Fs, ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J),
                ∑ χ ∈ P f, T f χ j i := Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm

open Classical in
/-- Wu 1993 pages 120 and 121: the exact statement of `leaf_wu_R2_case_one_dyadic_l` from the
reduction of E''_m to the sums S_j over at most (log_2 (2x) + 1)^(2j) dyadic boxes, j = 1 to 4,
with binom(4, j) as coefficient, and relation 3.11 for each box. -/
theorem wu_R2_case_one_dyadic_l_of_parts : type_of% leaf_wu_R2_case_one_dyadic_l := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, H1⟩ :=
    wu_hb_S_bound_of_cases θ ε A hε hε1 hθ hθc hθ1 hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 2 + 1 / Real.log 2 with hc
  have hc1 : 1 ≤ c := by
    have : 0 < 1 / Real.log 2 := by positivity
    linarith
  have hc0 : 0 < c := by linarith
  refine ⟨B, hB, r, hr, 15 * c ^ 8 * K1, by positivity, max x1 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hFQ' hQQ jl hjl
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hL1 hr.le).trans hFQ'
  have hQ'0 : 0 < Q' := by linarith
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 ⌊2 * x⌋₊ + 1 with hJ
  -- the number of exponents is at most c log x
  have hJle : (J : ℝ) ≤ c * Real.log x := by
    have h2x : 1 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hpow : (2 : ℕ) ^ Nat.log 2 ⌊2 * x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hpow' : ((2 : ℝ)) ^ Nat.log 2 ⌊2 * x⌋₊ ≤ 2 * x :=
      calc ((2 : ℝ)) ^ Nat.log 2 ⌊2 * x⌋₊ = (((2 : ℕ) ^ Nat.log 2 ⌊2 * x⌋₊ : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hpow
        _ ≤ 2 * x := Nat.floor_le (by linarith)
    have hlogpow : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log x := by
      have := Real.log_le_log (by positivity) hpow'
      rw [Real.log_pow, Real.log_mul (by norm_num) hxpos.ne'] at this
      exact this
    have hdiv : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) ≤ 1 + Real.log x / Real.log 2 := by
      rw [← sub_nonneg]
      have : 1 + Real.log x / Real.log 2 - (Nat.log 2 ⌊2 * x⌋₊ : ℝ) =
          (Real.log 2 + Real.log x - (Nat.log 2 ⌊2 * x⌋₊ : ℝ) * Real.log 2) / Real.log 2 := by
        field_simp
      rw [this]
      exact div_nonneg (by linarith) hlog2.le
    have hJ' : (J : ℝ) = (Nat.log 2 ⌊2 * x⌋₊ : ℝ) + 1 := by rw [hJ]; push_cast; ring
    rw [hJ', hc]
    have : 1 / Real.log 2 ≤ 1 / Real.log 2 * Real.log x := by
      calc 1 / Real.log 2 = 1 / Real.log 2 * 1 := by ring
        _ ≤ 1 / Real.log 2 * Real.log x := by gcongr
    have e : (2 + 1 / Real.log 2) * Real.log x = 2 * Real.log x + 1 / Real.log 2 * Real.log x := by
      ring
    have e2 : Real.log x / Real.log 2 = 1 / Real.log 2 * Real.log x := by ring
    rw [e2] at hdiv
    nlinarith
  -- the pointwise reduction at each f, chi
  have hpt : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = jl),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ∑ j ∈ Icc 1 4, (Nat.choose 4 j : ℝ) *
        ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J),
          ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
              (fun l => if l.Coprime (M f χ) ∧ l ≤ LL then g l else 0) χ (Z f χ) (H f χ)
              (wuBoxN j jl i)‖ := by
    intro f χ
    obtain ⟨_, _, hH0, hHx, hZ0, hZx⟩ := hMHZ f χ
    have hxθ : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
        _ = x := Real.rpow_one x
    exact wu_hb_box_reduction x hx1 g LL (M f χ) jl χ (Z f χ) (H f χ)
      (by linarith) hH0 (by linarith)
  -- sum over f, chi
  refine le_trans (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun χ _ => hpt f χ) ?_
  have hb := fun j hj i => H1 x hx1' g hg M H Z hMHZ Q' hFQ' hQQ jl hjl j hj i
  rw [wu_hb_sum_swap _ (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter
    (fun χ => χ.IsPrimitive)) J
    (fun f χ j i => ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
      (fun l => if l.Coprime (M f χ) ∧ l ≤ LL then g l else 0) χ (Z f χ) (H f χ)
      (wuBoxN j jl i)‖) (fun j => (Nat.choose 4 j : ℝ))]
  set W : ℝ := K1 * Q' * x ^ θ / Real.log x ^ (A + 14) with hW
  have hW0 : 0 ≤ W := by
    have : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
    positivity
  have hcard : ∀ j ∈ Icc 1 4, ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J),
      ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j
            (fun l => if l.Coprime (M f χ) ∧ l ≤ LL then g l else 0) χ (Z f χ) (H f χ)
            (wuBoxN j jl i)‖ ≤ (c * Real.log x) ^ 8 * W := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    calc _ ≤ ∑ i ∈ Fintype.piFinset (fun _ : Fin (2 * j) => range J), W :=
          Finset.sum_le_sum (fun i _ => hb j hj i)
      _ = (J : ℝ) ^ (2 * j) * W := by
          rw [Finset.sum_const, Fintype.card_piFinset]
          simp
      _ ≤ (c * Real.log x) ^ (2 * j) * W :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJle _) hW0
      _ ≤ (c * Real.log x) ^ 8 * W := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ (by omega)) hW0
          nlinarith
  have hsum15 : ∑ j ∈ Icc 1 4, (Nat.choose 4 j : ℝ) = 15 := by
    simp [Finset.sum_Icc_succ_top, Nat.choose]
    norm_num
  calc _ ≤ ∑ j ∈ Icc 1 4, (Nat.choose 4 j : ℝ) * ((c * Real.log x) ^ 8 * W) :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hcard j hj) (Nat.cast_nonneg _))
    _ = 15 * ((c * Real.log x) ^ 8 * W) := by rw [← Finset.sum_mul, hsum15]
    _ = 15 * c ^ 8 * K1 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
        have h8 : Real.log x ^ (8 : ℝ) = Real.log x ^ 8 := by
          exact_mod_cast Real.rpow_natCast (Real.log x) 8
        have hL14 : Real.log x ^ (A + 14) = Real.log x ^ 8 * Real.log x ^ (A + 6) := by
          rw [show A + 14 = 8 + (A + 6) by ring, Real.rpow_add hLpos, h8]
        have hne : Real.log x ^ (A + 6) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        have hne8 : Real.log x ^ 8 ≠ 0 := by positivity
        rw [hW, hL14]
        field_simp

#print axioms wu_hb_sum_swap
#print axioms wu_R2_case_one_dyadic_l_of_parts

end LeanLab.Cai2002

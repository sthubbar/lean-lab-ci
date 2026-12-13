/-
The long variable is among the first j.
Split of the MEDIUM LEAF `leaf_wu_hb_S_long_variable`, Split118WuR2DyadicHBS.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121, the case "il existe au moins un k' tel
que N_k' at least y log^(-6A - lambda - 68) x". ROUTE BURST burst-20261212, session S2, KEEP GOING
on target Cai2002, branch claude/Cai2002-S2-b1212-p2, stacked on claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212-p2.md.

* `wu_hb_long_vacuous`: Wu "on a necessairement 1 at most k' at most j": for x large, a box
  variable N_k at least T = x^theta / log^c x with k at least j gives an empty sum for k a mu
  variable, since N_k at most X = (2x/L')^(1/4) below T, and is excluded for the variable l by
  2^jl at most x^((5 theta - 3)/2 - epsilon) below T.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBDefs

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Helper: a power of log is eventually below any positive power of x. -/
theorem wu_hb_long_aux_log_lt (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ c < x ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop c hε).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
  have hxpos : 0 < x ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hlp : 0 < Real.log x ^ c := Real.rpow_pos_of_pos hl c
  rw [Real.norm_of_nonneg hlp.le, Real.norm_of_nonneg hxpos.le] at hx
  linarith

open Classical in
/-- PROVED: Wu 1993 page 121, "on a necessairement 1 at most k' at most j": for x large, if
N_k is at least T = x^theta / log^c x, then k is below j or the sum S_j is 0, for every cut g.
Here theta is at least 3/5 + epsilon, at most 1, and 2^jl is at most
x^((5 theta - 3)/2 - epsilon). Class EASY. -/
theorem wu_hb_long_vacuous (θ ε c : ℝ) (hε : 0 < ε) (hθ : 3 / 5 + ε ≤ θ) (hθ1 : θ ≤ 1) :
    ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (g : ℕ → ℝ) {f : ℕ}
      (χ : DirichletCharacter ℂ f) (z h : ℝ) (jl : ℕ),
      2 ^ jl ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
      ∀ j ∈ Icc 1 4, ∀ i : Fin (2 * j) → ℕ, ∀ k : Fin (2 * j + 1),
        x ^ θ / Real.log x ^ c ≤ wuBoxN j jl i k →
        k.val < j ∨
          wuHBSum ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j g χ z h (wuBoxN j jl i) = 0 := by
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 (wu_hb_long_aux_log_lt c ε hε)
  refine ⟨max 3 x1, le_max_left _ _, ?_⟩
  intro x hx g f χ z h jl hjl j hj i k hk
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hlt := hx1 x (le_trans (le_max_right _ _) hx)
  have hxpos : 0 < x := by linarith
  have hx1' : (1 : ℝ) ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogc : 0 < Real.log x ^ c := Real.rpow_pos_of_pos hlog c
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  by_cases hkj : k.val < j
  · exact Or.inl hkj
  right
  by_cases hk2 : k.val < 2 * j
  · -- the mu variables: N_k at least T above the cut
    have hNk : wuBoxN j jl i k = 2 ^ (i ⟨k.val, hk2⟩) := by simp [wuBoxN, hk2]
    -- T above x^(1/2)
    have hT1 : x ^ (1 / 2 : ℝ) < x ^ θ / Real.log x ^ c := by
      rw [lt_div_iff₀ hlogc]
      calc x ^ (1 / 2 : ℝ) * Real.log x ^ c < x ^ (1 / 2 : ℝ) * x ^ ε :=
            mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hxpos _)
        _ = x ^ (1 / 2 + ε : ℝ) := (Real.rpow_add hxpos _ _).symm
        _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
    have h2x : (2 * x) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      calc (2 * x) ^ (1 / 4 : ℝ) ≤ (x * x) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = x ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow hxpos.le hxpos.le, ← Real.rpow_add hxpos]; norm_num
    have hXle : (2 * x / 2 ^ jl) ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      apply div_le_self (by positivity)
      exact one_le_pow₀ (by norm_num)
    unfold wuHBSum
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_filter] at hn
    have hn1 := hn.1
    rw [Fintype.mem_piFinset] at hn1
    have hnk := hn1 k
    rw [Finset.mem_filter] at hnk
    have hge : wuBoxN j jl i k ≤ (n k : ℝ) := hnk.2.1
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    have hcoef : wuHBCoeff ((2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) j g k.val (n k) = 0 := by
      have hn0 : ¬ ((n k : ℝ) ≤ (2 * x / 2 ^ jl) ^ (1 / 4 : ℝ)) := by
        refine not_le.2 ?_
        calc (2 * x / 2 ^ jl) ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) := hXle
          _ ≤ x ^ (1 / 2 : ℝ) := h2x
          _ < x ^ θ / Real.log x ^ c := hT1
          _ ≤ wuBoxN j jl i k := hk
          _ ≤ (n k : ℝ) := hge
      have hk0 : k.val ≠ 0 := by omega
      simp only [wuHBCoeff, hk0, hkj, hk2, hn0, ite_false, ite_true]
    rw [hcoef, mul_zero]
  · exfalso
    have hkeq : k.val = 2 * j := by have := k.is_lt; omega
    have hNk : wuBoxN j jl i k = 2 ^ jl := by simp [wuBoxN, hk2]
    rw [hNk] at hk
    set y : ℝ := x ^ ((5 * θ - 3) / 2 - ε) with hy
    have hy0 : 0 ≤ y := (Real.rpow_pos_of_pos hxpos _).le
    have h2 : ((2 : ℝ) ^ jl) ≤ y := by
      have h3 : (((2 ^ jl : ℕ)) : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast hjl
      have h4 : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le hy0
      push_cast at h3
      linarith
    have hy1 : y ≤ x ^ (θ - ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
    have h5 : x ^ θ ≤ y * Real.log x ^ c := by
      have := (div_le_iff₀ hlogc).1 (hk.trans h2)
      exact this
    have h6 : x ^ (θ - ε) * Real.log x ^ c < x ^ θ := by
      calc x ^ (θ - ε) * Real.log x ^ c < x ^ (θ - ε) * x ^ ε :=
            mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hxpos _)
        _ = x ^ θ := by rw [← Real.rpow_add hxpos]; ring_nf
    have h7 : y * Real.log x ^ c ≤ x ^ (θ - ε) * Real.log x ^ c :=
      mul_le_mul_of_nonneg_right hy1 hlogc.le
    linarith

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.wu_hb_long_vacuous

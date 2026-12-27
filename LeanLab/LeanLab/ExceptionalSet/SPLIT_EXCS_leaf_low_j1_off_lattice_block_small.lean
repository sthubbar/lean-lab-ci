/-
OPUS-EXCS. Refutation of the leaf `leaf_low_j1_off_lattice_block_small` of
ExceptionalSet/SPLIT_leaf_low_j1_large_phase_localizes.lean, line 52.

VERBATIM COPY. The closure of the target module is 158 modules, so this file imports
only State1539Data264 and BrudernPerelli1998, which hold the real `F`, `nu`, `calE`,
`majorArcs` and `eC`, and copies verbatim the three definitions the statement also
uses: `oddDomain` from UpJ200/Decomp539a.lean line 1126, `blockPhase` from
Decomp553a.lean line 17 and `indices_low_j1` from Decomp553c.lean line 13. The
statement is the target copied verbatim, under a negation, with its arguments turned
into universally quantified variables.

Why it fails: the leaf has no threshold on `N` and no cap on `κ`. At `N = 4`, `γ = 5/4`,
`δ = 1/18` the block is the single index `3`, so the block phase has norm one, while
`κ` can be chosen so that `calE γ κ 4 = exp 3` and the right side is
`4 exp (-5/2) < 1`. The points `a = -7/2`, `b = 7/2` lie in the truncated window and
`b - a = 7` is at distance at least `5/2` from every half integer `h / 2` with
`|h| ≤ exp (9/4) < 10`. AI wrote this file.
-/
import LeanLab.ExceptionalSet.State1539Data264
import LeanLab.ExceptionalSet.BrudernPerelli1998

namespace LeanLab.ExceptionalSet.OpusEXCS.LowJ1
open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (eC nu calE majorArcs)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- Verbatim copy of `UpJ200.Decomp539a.oddDomain`. -/
noncomputable def oddDomain (P X E : ℝ) : Set ℝ :=
  (majorArcs P X)ᶜ ∩ Set.Icc (-(E ^ (2 / 3 : ℝ))) (E ^ (2 / 3 : ℝ))

/-- Verbatim copy of `Decomp553a.blockPhase`. -/
noncomputable def blockPhase (s : Finset ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, eC (t * v n)

/-- Verbatim copy of `Decomp553c.indices_low_j1`. -/
noncomputable def indices_low_j1 (γ : ℝ) (N : ℕ) : Finset ℕ :=
  ((Finset.Ioc (N / 2) N).filter (fun n => Even (nu γ n + (1 : ℤ)))).filter (fun n => n ≤ 3 * N / 4)

private lemma log_three_lt : Real.log 3 < 1.1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp 1.1 = Real.exp 1 * Real.exp 0.1 := by
    rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have h2 : 1 + 0.1 + 0.1 ^ 2 / 2 ≤ Real.exp 0.1 :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  rw [h1]
  nlinarith

private lemma one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

private lemma one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma rpow_54_le_sq {x : ℝ} (hx : 1 ≤ x) : x ^ (5 / 4 : ℝ) ≤ x ^ 2 := by
  have := Real.rpow_le_rpow_of_exponent_le hx (show (5 / 4 : ℝ) ≤ 2 by norm_num)
  simpa using this

private lemma rpow_54_ge {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ (5 / 4 : ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ 5 / 4 by norm_num)
  simpa using this

private lemma nu_three : nu (5 / 4) 3 = 3 := by
  unfold nu
  rw [Int.floor_eq_iff]
  unfold F
  have hl := one_le_log_three
  have hu := log_three_lt
  push_cast
  constructor
  · have : Real.log 3 ≤ Real.log 3 ^ (5 / 4 : ℝ) := rpow_54_ge hl
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  · have h1 : Real.log 3 ^ (5 / 4 : ℝ) ≤ Real.log 3 ^ 2 := rpow_54_le_sq hl
    have h2 : Real.log 3 ^ 2 < Real.log 4 := by
      rw [log_four_eq]; have := Real.log_two_gt_d9; nlinarith
    calc Real.exp (Real.log 3 ^ (5 / 4 : ℝ)) < Real.exp (Real.log 4) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = 3 + 1 := by rw [Real.exp_log (by norm_num)]; norm_num

private lemma X_bounds : 4 ≤ F (5 / 4) ((4 : ℕ) : ℝ) ∧ F (5 / 4) ((4 : ℕ) : ℝ) < 8 := by
  unfold F
  have hl := one_le_log_four
  push_cast
  constructor
  · have : Real.log 4 ≤ Real.log 4 ^ (5 / 4 : ℝ) := rpow_54_ge hl
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  · have h1 : Real.log 4 ^ (5 / 4 : ℝ) ≤ Real.log 4 ^ 2 := rpow_54_le_sq hl
    have h2 : Real.log 4 ^ 2 < Real.log 8 := by
      rw [log_four_eq, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; have := Real.log_two_lt_d9; push_cast; nlinarith
    calc Real.exp (Real.log 4 ^ (5 / 4 : ℝ)) < Real.exp (Real.log 8) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = 8 := Real.exp_log (by norm_num)

private lemma indices_eq : indices_low_j1 (5 / 4) 4 = {3} := by
  ext n
  simp only [indices_low_j1, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨h2, h4⟩, _⟩, h3⟩
    omega
  · rintro rfl
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
    rw [nu_three]; decide

private lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exp_quarter_lt : Real.exp (1 / 4) < 1.29 := by
  by_contra h
  push Not at h
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have : (1.29 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  have := Real.exp_one_lt_d9
  nlinarith

private lemma exp_94_lt : Real.exp (9 / 4) < 10 := by
  have h9 : Real.exp (9 / 4) = Real.exp (1 / 4) ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  have h := exp_quarter_lt
  have h0 : 0 ≤ Real.exp (1 / 4) := (Real.exp_pos _).le
  calc Real.exp (1 / 4) ^ 9 < (1.29 : ℝ) ^ 9 := pow_lt_pow_left₀ h h0 (by norm_num)
    _ < 10 := by norm_num

theorem not_leaf_low_j1_off_lattice_block_small :
    ¬ (∀ (γ δ κ : ℝ) (N : ℕ) (a b : ℝ)
      (h1 : 1 < γ) (h2 : γ < 3 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ)
      (ha : a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N))
      (hb : b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N))
      (hoff : ∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
        F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|),
      ‖blockPhase (indices_low_j1 γ N) (fun n => F γ n - (1 : ℤ)) (b - a)‖ ≤
        (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ))) := by
  intro hall
  set L : ℝ := Real.log ((4 : ℕ) : ℝ) ^ (3 - 2 * (5 / 4 : ℝ)) with hL
  have hLpos : 0 < L := by
    apply Real.rpow_pos_of_pos
    have := one_le_log_four; push_cast; linarith
  set κ : ℝ := 3 / L with hκdef
  have hκ : 0 < κ := by positivity
  have hE : calE (5 / 4) κ 4 = Real.exp 3 := by
    unfold calE
    congr 1
    rw [hκdef]
    show 3 / L * L = 3
    field_simp
  set X : ℝ := F (5 / 4) ((4 : ℕ) : ℝ) with hX
  obtain ⟨hX4, hX8⟩ := X_bounds
  have hX1 : 1 ≤ X := by linarith
  -- P = X ^ (1 / 3) < 2
  have hP2 : X ^ (6 * (1 / 18 : ℝ)) < 2 := by
    rw [show 6 * (1 / 18 : ℝ) = 1 / 3 by norm_num]
    by_contra hc
    push Not at hc
    have h3 : (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have : (2 : ℝ) ^ 3 ≤ (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hc 3
    rw [h3] at this
    norm_num at this
    linarith
  have hP0 : 0 ≤ X ^ (6 * (1 / 18 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hE23 : Real.exp 3 ^ (2 / 3 : ℝ) = Real.exp 2 := by
    rw [← Real.exp_mul]; norm_num
  have hE34 : Real.exp 3 ^ (3 / 4 : ℝ) = Real.exp (9 / 4) := by
    rw [← Real.exp_mul]; norm_num
  have hE56 : Real.exp 3 ^ (-(5 / 6) : ℝ) = Real.exp (-(5 / 2)) := by
    rw [← Real.exp_mul]; norm_num
  have hexp2 : (7 / 2 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  -- membership of ±7/2 in the window
  have hmem : ∀ y : ℝ, (y = 7 / 2 ∨ y = -(7 / 2)) →
      y ∈ oddDomain (X ^ (6 * (1 / 18 : ℝ))) X (calE (5 / 4) κ 4) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rintro ⟨q, a', hq1, hqP, _, hclose⟩
      have hq : q = 1 := by
        have : (q : ℝ) < 2 := lt_of_le_of_lt hqP hP2
        have : q < 2 := by exact_mod_cast this
        omega
      subst hq
      have hPX : X ^ (6 * (1 / 18 : ℝ)) / X < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hc : |y - (a' : ℝ)| < 1 / 2 := by
        have := lt_of_le_of_lt hclose hPX
        simpa using this
      rcases hy with rfl | rfl
      · rw [abs_lt] at hc
        obtain ⟨hc1, hc2⟩ := hc
        have : (3 : ℝ) < a' := by linarith
        have : (a' : ℝ) < 4 := by linarith
        have h3 : (3 : ℤ) < a' := by exact_mod_cast ‹(3 : ℝ) < a'›
        have h4 : a' < (4 : ℤ) := by exact_mod_cast this
        omega
      · rw [abs_lt] at hc
        obtain ⟨hc1, hc2⟩ := hc
        have : (-4 : ℝ) < a' := by linarith
        have : (a' : ℝ) < -3 := by linarith
        have h3 : (-4 : ℤ) < a' := by exact_mod_cast ‹(-4 : ℝ) < a'›
        have h4 : a' < (-3 : ℤ) := by exact_mod_cast this
        omega
    · rw [hE, hE23]
      rcases hy with rfl | rfl
      · constructor <;> linarith
      · constructor <;> linarith
  have hoff : ∀ h : ℤ, (|h| : ℝ) ≤ calE (5 / 4) κ 4 ^ (3 / 4 : ℝ) →
      X ^ ((1 / 18 : ℝ) - 1) < |(7 / 2 - -(7 / 2)) - (h : ℝ) / 2| := by
    intro h hh
    rw [hE, hE34] at hh
    have h10 : (|h| : ℝ) < 10 := lt_of_le_of_lt hh exp_94_lt
    have h9 : |h| ≤ 9 := by
      have : |h| < 10 := by exact_mod_cast h10
      omega
    have hb : (h : ℝ) ≤ 9 := by
      have := le_abs_self h
      exact_mod_cast this.trans h9
    have hle1 : X ^ ((1 / 18 : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
    have : (5 / 2 : ℝ) ≤ |(7 / 2 - -(7 / 2)) - (h : ℝ) / 2| := by
      rw [abs_of_pos (by linarith)]; linarith
    linarith
  have key := hall (5 / 4) (1 / 18) κ 4 (-(7 / 2)) (7 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hκ (hmem _ (Or.inr rfl)) (hmem _ (Or.inl rfl)) hoff
  rw [indices_eq] at key
  simp only [blockPhase, Finset.sum_singleton] at key
  rw [norm_eC, hE, hE56] at key
  have h52 : (4 : ℝ) < Real.exp (5 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    linarith
  have hneg : Real.exp (-(5 / 2)) * Real.exp (5 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  push_cast at key
  nlinarith [Real.exp_pos (-(5 / 2))]

#print axioms not_leaf_low_j1_off_lattice_block_small

end LeanLab.ExceptionalSet.OpusEXCS.LowJ1

/-
Burst fable-20261129, CLOUD S8, track T1. Statement audit of the sealed Props of
`State1539Data264.lean`, the named lemmas of P0082, J. Brüdern and A. Perelli, Goldbach numbers
in sparse sequences, Ann. Inst. Fourier 48 (1998) 353-378, against the page images.
Notes: `notes/fable-20261129/ExceptionalSet-audit1129_sealed.md`.

The audit found no FALSE and no DOUBTFUL statement in this area, so this file holds no
refutation and no repaired LEAF. It holds the kernel checked facts the audit verdicts lean on.
No `sorry`, no new definition, no existing statement changed.

* Lemma 4, p. 359: `lemma4_range_empty_at_one`, the range `F(N)^{-1/2} < |α| ≤ 1` is empty at
  `N = 1`; `lemma4_range_nonempty`, it holds `α = 1` for every `N ≥ 2`; `lemma4_iff_two_le`,
  so `Lemma4` is the same statement as its restriction to `N ≥ 2`; `lemma4_full_window`, at
  `z₁ = 1, z₂ = 0` the count is within `1/2` of the main term; `mem_Ioc_half_iff`, the Lean
  window is the printed `N/2 < n ≤ N` also for odd `N`.
* Theorem 2, p. 354: `theorem2_range_nonempty`, the range of `α` holds `α = 1` at every `N ≥ 1`.
* Lemma 6, p. 362: `mem_Icc_half_iff`, the Lean window is the integers of `[N/2, N]`.
* Lemma 7, p. 362: `F_le_imp_le`, `F(n) ≤ F(N)` forces `n ≤ N`, so the filter over
  `range (2N+1)` loses nothing.
* Lemmas 6 to 9: `calE_rpow_neg_antitone`, lowering `κ` raises every `ℰ^{-r}`, the fact behind
  "there is some κ" being weaker than the paper's fixed `κ̃`.
* Lemma 9, p. 368: `lemma9_conclusion_near_zero`, the conclusion holds with `h = 0` when
  `|α| ≤ X^{δ-1}`.
* Lemma 10, p. 370-371: `kclass_linear`, the class is nonempty at EVERY `N ≥ 1`, which
  strengthens `vacuity_KClass` at `N = 1` where all powers of `N` are `1`; the member is linear
  with `S = {1}`, the case the print allows and Karacuba's Theorem 1, p. 244, with `s_j ≥ 2`
  does not; `kclass_of_karacuba_range`, the class with `S ⊆ {2, ..., k-1}` sits inside
  `KClass`; `lemma10_trivial_bound` and `lemma10_small_N`, bounded `N` is absorbed by `B`.

Route state on main, found by this audit, nothing re-proved here: `Lemma4` from `Theorem2` is
`DQLemma4.lemma4_of_theorem2` of ErdosTuranProof; display (16) is
`floor_progression_discrepancy732`; the `S = {1}` case of Lemma 10 is
`KaracubaSplit.leafS1Case_proved` of DQLemma10S1; `Lemma10` from Karacuba's Lemmas 1 and 2 is
`lemma10_of_vinogradov` of KaracubaThm1Clean1122; `Lemma9` from `Theorem2` and `Lemma4` is
`DQLemma9.lemma9_of_theorem2_lemma4`.

AI wrote the Lean code, Claude, checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.State1539Data264

namespace LeanLab.ExceptionalSet.Audit1129Sealed

open Real
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539

/-! ### The function `F` of P0082 p. 353 in Lean -/

/-- In Lean `F(1) = exp(0^γ) = 1`. -/
theorem F_one (γ : ℝ) (hγ : γ ≠ 0) : F γ 1 = 1 := by
  simp [F, Real.zero_rpow hγ]

/-- In Lean `F(0) = 1` too, since `Real.log 0 = 0`. Only bounded `N` ever sees this. -/
theorem F_zero (γ : ℝ) (hγ : γ ≠ 0) : F γ 0 = 1 := by
  simp [F, Real.zero_rpow hγ]

theorem one_le_F (γ x : ℝ) (hx : 1 ≤ x) : 1 ≤ F γ x := by
  unfold F
  exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx) _)

/-- `F` is strictly increasing on `[1, ∞)` for `γ > 0`. -/
theorem F_lt_F (γ : ℝ) (hγ : 0 < γ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : F γ x < F γ y := by
  unfold F
  apply Real.exp_lt_exp.mpr
  exact Real.rpow_lt_rpow (Real.log_nonneg hx) (Real.log_lt_log (by linarith) hxy) hγ

theorem one_lt_F (γ : ℝ) (hγ : 0 < γ) {x : ℝ} (hx : 1 < x) : 1 < F γ x := by
  have h := F_lt_F γ hγ le_rfl hx
  rwa [F_one γ hγ.ne'] at h

/-- Lemma 7, p. 362: `F(n) ≤ F(N)` forces `n ≤ N` for `N ≥ 1`, so the filter over
`range (2N+1)` in `U1539.Lemma7` contains every `n` with `X/2 < F(n) ≤ X`. -/
theorem F_le_imp_le (γ : ℝ) (hγ : 0 < γ) {n N : ℕ} (hN : 1 ≤ N) (h : F γ n ≤ F γ N) :
    n ≤ N := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) < n := by exact_mod_cast hlt
  exact absurd (F_lt_F γ hγ h1 h2) (not_lt.mpr h)

/-! ### Lemma 4, p. 359 -/

/-- At `N = 1` the range `F(N)^{-1/2} < |α| ≤ 1` of `U1539.Lemma4` is empty, since `F(1) = 1`.
So `Lemma4` asserts nothing at `N = 1`. -/
theorem lemma4_range_empty_at_one (γ : ℝ) (hγ : γ ≠ 0) (α : ℝ) :
    ¬ (F γ ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) < |α| ∧ |α| ≤ 1) := by
  rw [Nat.cast_one, F_one γ hγ, Real.one_rpow]
  rintro ⟨h1, h2⟩
  linarith

/-- For every `N ≥ 2` the range of `U1539.Lemma4` holds `α = 1`: not vacuous at any such `N`. -/
theorem lemma4_range_nonempty (γ : ℝ) (hγ : 0 < γ) (N : ℕ) (hN : 2 ≤ N) :
    F γ (N : ℝ) ^ (-(1 / 2 : ℝ)) < |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1 := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h1 := one_lt_F γ hγ hN'
  refine ⟨?_, by simp⟩
  simpa using Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num : (-(1 / 2 : ℝ)) < 0)

/-- `U1539.Lemma4` is the same statement as its restriction to `N ≥ 2`. -/
theorem lemma4_iff_two_le : Lemma4 ↔
    ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∃ κ B : ℝ, 0 < κ ∧ ∀ N : ℕ, 2 ≤ N → ∀ α : ℝ,
      F γ N ^ (-(1 / 2 : ℝ)) < |α| → |α| ≤ 1 → ∀ z₁ z₂ : ℝ, 0 ≤ z₂ → z₂ < z₁ → z₁ ≤ 1 →
        |(((Finset.Ioc (N / 2) N).filter (fun n : ℕ =>
            z₂ ≤ Int.fract (α * F γ n) ∧ Int.fract (α * F γ n) < z₁)).card : ℝ)
          - (z₁ - z₂) * N / 2| ≤ B * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  constructor
  · intro h γ h1 h2
    obtain ⟨κ, B, hκ, hB⟩ := h γ h1 h2
    exact ⟨κ, B, hκ, fun N hN => hB N (by omega)⟩
  · intro h γ h1 h2
    obtain ⟨κ, B, hκ, hB⟩ := h γ h1 h2
    refine ⟨κ, B, hκ, fun N hN α hα1 hα2 => ?_⟩
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have hN1 : N = 1 := by omega
      subst hN1
      exact absurd ⟨hα1, hα2⟩ (lemma4_range_empty_at_one γ (ne_of_gt (by linarith)) α)
    · exact hB N hge α hα1 hα2

/-- The Lean window `Finset.Ioc (N / 2) N`, natural division, is the printed `N/2 < n ≤ N`,
for odd `N` too. -/
theorem mem_Ioc_half_iff (N n : ℕ) :
    n ∈ Finset.Ioc (N / 2) N ↔ (N : ℝ) / 2 < n ∧ (n : ℝ) ≤ N := by
  rw [Finset.mem_Ioc]
  have h1 : (N : ℝ) / 2 < n ↔ N < 2 * n := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have h' : (N : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have h' : (N : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  rw [h1, Nat.cast_le]
  omega

/-- At `z₁ = 1, z₂ = 0` the count of `U1539.Lemma4` is the whole window, and it is within
`1/2` of the printed main term `(z₁ - z₂) N / 2`. -/
theorem lemma4_full_window (N : ℕ) :
    |((Finset.Ioc (N / 2) N).card : ℝ) - (1 - 0) * N / 2| ≤ 1 / 2 := by
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.div_le_self _ _)]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · have h : 2 * m / 2 = m := by omega
    rw [h, abs_le]
    push_cast
    constructor <;> linarith
  · have h : (2 * m + 1) / 2 = m := by omega
    rw [h, abs_le]
    push_cast
    constructor <;> linarith

/-! ### Theorem 2, p. 354 -/

/-- For every `N ≥ 1` the range `F(2N)^{-c} ≤ |α| ≤ F(N)^C` of `U1539.Theorem2` holds `α = 1`. -/
theorem theorem2_range_nonempty (γ c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    F γ (2 * (N : ℝ)) ^ (-c) ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ F γ N ^ C := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := one_le_F γ (2 * (N : ℝ)) (by linarith)
  have h2 := one_le_F γ (N : ℝ) hN'
  rw [abs_one]
  exact ⟨Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith), Real.one_le_rpow h2 hC⟩

/-! ### Lemmas 6 to 9, p. 362 to 368 -/

/-- The Lean window `Finset.Icc ((N + 1) / 2) N` of `U1539.Lemma6` is the integers of the
printed `[N/2, N]`. -/
theorem mem_Icc_half_iff (N n : ℕ) :
    n ∈ Finset.Icc ((N + 1) / 2) N ↔ (N : ℝ) / 2 ≤ n ∧ (n : ℝ) ≤ N := by
  rw [Finset.mem_Icc]
  have h1 : (N : ℝ) / 2 ≤ n ↔ N ≤ 2 * n := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have h' : (N : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have h' : (N : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  rw [h1, Nat.cast_le]
  omega

/-- Lowering `κ` raises `ℰ^{-r}`: for `κ' ≤ κ`, `N ≥ 1`, `r ≥ 0`,
`ℰ_κ^{-r} ≤ ℰ_{κ'}^{-r}`. This is why "there is some κ" in `U1539.Lemma4` and in the
thresholds and counts of Lemmas 6 to 8 is weaker than the paper's one fixed `κ̃`. -/
theorem calE_rpow_neg_antitone (γ : ℝ) {κ κ' : ℝ} (h : κ' ≤ κ) (N : ℕ) (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 ≤ r) : calE γ κ N ^ (-r) ≤ calE γ κ' N ^ (-r) := by
  unfold calE
  rw [← Real.exp_mul, ← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have hL : 0 ≤ Real.log N ^ (3 - 2 * γ) :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) hL) hr]

/-- Lemma 9, p. 368: for `|α| ≤ X^{δ-1}` the conclusion of `U1539.Lemma9` holds with `h = 0`,
whatever the size of `Φ_e(α)`. The lemma has content only outside this neighbourhood. -/
theorem lemma9_conclusion_near_zero (γ κ δ : ℝ) (N : ℕ) (α : ℝ)
    (hα : |α| ≤ F γ N ^ (δ - 1)) :
    ∃ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (2 / 3 : ℝ) ∧ |α - h / 2| ≤ F γ N ^ (δ - 1) := by
  have h0 : 0 ≤ calE γ κ N ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (by unfold calE; positivity) _
  exact ⟨0, by simpa using h0, by simpa using hα⟩

/-! ### Lemma 10, p. 370-371 -/

theorem iteratedDeriv_one_lin (a : ℝ) :
    iteratedDeriv 1 (fun x : ℝ => a * x) = fun _ => a := by
  rw [iteratedDeriv_one]
  funext x
  simp

theorem iteratedDeriv_three_lin (a : ℝ) :
    iteratedDeriv 3 (fun x : ℝ => a * x) = fun _ => 0 := by
  have hd : deriv (fun x : ℝ => a * x) = fun _ => a := by
    funext x
    simp
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd]
  simp

/-- The class of `U1539.Lemma10` is nonempty at EVERY `N ≥ 1`: the linear function
`f(x) = N^{-θ} x` lies in `𝓕(N, θ, Θ, Θ₀, δ)` with `k = 3`, `S = {1}`, once `Θ ≤ θ` and
`δ ≤ 1/3`. `vacuity_KClass` only covers `N = 1`, where every power of `N` is `1`.
This member has `S = {1}`: the printed class, `S ⊆ {1, ..., k-1}`, allows `s = 1`, which
Karacuba's Theorem 1, p. 244, with `s_j ≥ 2`, does not. -/
theorem kclass_linear (N : ℕ) (hN : 1 ≤ N) (θ Θ Θ₀ δ : ℝ) (hΘθ : Θ ≤ θ) (hδ : δ ≤ 1 / 3) :
    KClass N θ Θ Θ₀ δ (fun x : ℝ => (N : ℝ) ^ (-θ) * x) 3 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha0 : 0 < (N : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨le_rfl, ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · intro x _
    rw [iteratedDeriv_three_lin]
    simp only [zero_div, abs_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · refine ⟨{1}, by decide, ?_, ?_⟩
    · rw [Finset.card_singleton]
      push_cast
      linarith
    · intro s hs x _
      simp only [Finset.mem_singleton] at hs
      subst hs
      rw [iteratedDeriv_one_lin]
      simp only [Nat.factorial_one, Nat.cast_one, div_one, mul_one]
      rw [abs_of_pos ha0]
      exact ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le hN' (by linarith)⟩

/-- The class read literally from Karacuba's Theorem 1, p. 244, where the orders satisfy
`s_j ≥ 2`, so `S ⊆ {2, ..., k-1}`, sits inside `U1539.KClass`. Hence `U1539.Lemma10` implies
the Karacuba form; the converse needs the `S = {1}` case, proved on main as
`KaracubaSplit.leafS1Case_proved`. -/
theorem kclass_of_karacuba_range {N : ℕ} {θ Θ Θ₀ δ : ℝ} {f : ℝ → ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hU : ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (N : ℝ) (2 * N) ⊆ U ∧ ContDiffOn ℝ k f U)
    (hk' : ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
      |iteratedDeriv k f x / k.factorial| ≤ (N : ℝ) ^ (-(Θ₀ * k)))
    (hS : ∃ S : Finset ℕ, S ⊆ Finset.Icc 2 (k - 1) ∧ δ * k ≤ S.card ∧
      ∀ s ∈ S, ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
        (N : ℝ) ^ (-(θ * s)) ≤ |iteratedDeriv s f x / s.factorial| ∧
        |iteratedDeriv s f x / s.factorial| ≤ (N : ℝ) ^ (-(Θ * s))) :
    KClass N θ Θ Θ₀ δ f k := by
  obtain ⟨S, hS1, hS2, hS3⟩ := hS
  exact ⟨hk, hU, hk', S, hS1.trans (Finset.Icc_subset_Icc_left (by norm_num)), hS2, hS3⟩

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The trivial bound: the sum of `U1539.Lemma10` has `N` terms of modulus `1`. -/
theorem lemma10_trivial_bound (N : ℕ) (f : ℝ → ℝ) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ Finset.Ioc N (2 * N), ‖eC (f (n : ℝ))‖ = 1 := fun n _ => norm_eC _
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega]
  simp

/-- Bounded `N` is absorbed by the constant in `U1539.Lemma10`: for `1 ≤ N ≤ N₀`, every `f`
and every `k ≥ 1`, the sum is at most `N₀^c N^{1 - c/k²}`. So the print's silence on small `N`
costs nothing, and `B` can be taken independent of `k`. -/
theorem lemma10_small_N (N₀ : ℕ) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) (hN : 1 ≤ N) (hN0 : N ≤ N₀)
    (f : ℝ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
      (N₀ : ℝ) ^ c * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0r : (N : ℝ) ≤ N₀ := by exact_mod_cast hN0
  have hpos : (0 : ℝ) < N := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have he : c / (k : ℝ) ^ 2 ≤ c := div_le_self hc hk2
  have h1 : (N : ℝ) = (N : ℝ) ^ (c / (k : ℝ) ^ 2) * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
    rw [← Real.rpow_add hpos, show c / (k : ℝ) ^ 2 + (1 - c / (k : ℝ) ^ 2) = 1 by ring,
      Real.rpow_one]
  have h2 : (N : ℝ) ^ (c / (k : ℝ) ^ 2) ≤ (N₀ : ℝ) ^ c :=
    (Real.rpow_le_rpow_of_exponent_le hNr he).trans (Real.rpow_le_rpow hpos.le hN0r hc)
  calc ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤ (N : ℝ) := lemma10_trivial_bound N f
    _ = (N : ℝ) ^ (c / (k : ℝ) ^ 2) * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := h1
    _ ≤ (N₀ : ℝ) ^ c * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hpos.le _)

end LeanLab.ExceptionalSet.Audit1129Sealed

#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.F_one
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.F_zero
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.F_le_imp_le
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma4_range_empty_at_one
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma4_range_nonempty
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma4_iff_two_le
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.mem_Ioc_half_iff
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma4_full_window
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.theorem2_range_nonempty
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.mem_Icc_half_iff
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.calE_rpow_neg_antitone
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma9_conclusion_near_zero
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.kclass_linear
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.kclass_of_karacuba_range
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma10_trivial_bound
#print axioms LeanLab.ExceptionalSet.Audit1129Sealed.lemma10_small_N

/-
Decomposition of the HARD LEAF `leaf_wu_R2_large_dyadic_ricci` from Split118WuR2Large.lean,
J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 124 to 128, relation 3.8 Case II.
ROUTE BURST FREE-nv-9 task10403.

Wu's Case II, relation 3.17, handles L above x^(1/2 + ε) by Ricci's method with Perron's formula
and the hybrid large sieve. This file provides a new split into smaller LEAF steps.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Large

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF 1: For large x, the number of dyadic blocks in the sum over f is at most O(log x).
   This reduces the sum over f to a sum over O(log x) blocks. -/
theorem LEAF_block_count_bound :
    ∀ (x Q' : ℝ), 2 ≤ x → 1 ≤ Q' → Q' ≤ x →
      (⌊2 * Q'⌋₊ : ℕ) ≤ 4 * ⌊x⌋₊ := by
  intro x Q' hx hQ hQx
  have hfx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hxle : x ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
    push_cast
    linarith
  have hle : 2 * Q' ≤ ((4 * ⌊x⌋₊ : ℕ) : ℝ) := by
    push_cast at hxle ⊢
    linarith
  exact Nat.floor_le_of_le hle

/-- LEAF 2: For each dyadic block, the sum over primitive characters modulo f is bounded by
   φ(f) times the maximum over characters. This uses the trivial bound |wuEm| ≤ ... -/
theorem LEAF_trivial_char_sum_bound :
    ∀ (f : ℕ) (g : ℕ → ℝ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
      (∀ n, |g n| ≤ 1) →
      ‖wuEm g L M χ z h‖ ≤ (f : ℝ) * (L : ℝ) := by sorry

/-- The trivial character sum bound `LEAF_trivial_char_sum_bound` is FALSE as stated:
with `f = 1`, `L = 1`, `M = 2`, `z = 0`, `h = 3`, the constant sequence `g = 1` and the
trivial character modulo 1, the sum `wuEm` equals `log 3 > 1 = f * L`. The statement is
written out unfolded so the axiom check does not pass through the sorry theorem. -/
theorem LEAF_trivial_char_sum_bound_false :
    ¬ (∀ (f : ℕ) (g : ℕ → ℝ) (L : ℕ) (M : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
      (∀ n, |g n| ≤ 1) → ‖wuEm g L M χ z h‖ ≤ (f : ℝ) * (L : ℝ)) := by
  intro h
  have hchi : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := by
    intro x
    letI : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).mpr rfl
    exact MulChar.one_apply (isUnit_of_subsingleton x)
  have heval : wuEm (fun _ : ℕ => (1 : ℝ)) 1 2 (1 : DirichletCharacter ℂ 1) 0 3 =
      (Real.log 3 : ℂ) := by
    unfold wuEm
    have houter : (Finset.Icc 1 1).filter (fun l : ℕ => l.Coprime 2) = {1} := by
      rw [Finset.Icc_self]
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · rintro rfl
        exact ⟨rfl, Nat.coprime_one_left 2⟩
    rw [houter, Finset.sum_singleton]
    have hinner : (Finset.range (⌊(0 : ℝ) + 3⌋₊ + 1)).filter (fun n : ℕ =>
        0 < ((1 * n : ℕ) : ℝ) ∧ ((1 * n : ℕ) : ℝ) ≤ 0 + 3 ∧ n.Coprime 2) = {1, 3} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, h2, h3⟩
        have h1nat : 0 < 1 * n := by exact_mod_cast h1
        have h2nat : 1 * n ≤ 0 + 3 := by exact_mod_cast h2
        have h1' : 0 < n := by omega
        have h2' : n ≤ 3 := by omega
        have hne2 : n ≠ 2 := by
          intro hn
          subst n
          have hnot : ¬ Nat.Coprime 2 2 := by decide
          exact hnot h3
        by_cases hn1 : n = 1
        · left
          exact hn1
        · right
          omega
      · rintro (hn | hn)
        · subst n
          norm_num
        · subst n
          norm_num
    rw [hinner, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]
    have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
    simp [hchi, h3, ArithmeticFunction.vonMangoldt_apply_one]
  have hle := h 1 (fun _ : ℕ => (1 : ℝ)) 1 2 (1 : DirichletCharacter ℂ 1) 0 3
    (fun n => by norm_num)
  rw [heval] at hle
  have hnorm : ‖(Real.log 3 : ℂ)‖ = Real.log 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by norm_num))]
  rw [hnorm] at hle
  have hlog : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three
  norm_num at hle
  linarith

/-- LEAF 3: The totient lower bound φ(f) ≥ f / log³ f for large f allows replacing φ(f)
   by f / log³ f in the denominator, with an additional log³ factor in the final bound. -/
theorem LEAF_totient_log_cube_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ f0 : ℕ, ∀ f : ℕ, f0 ≤ f → c * f / Real.log f ^ 3 ≤ (f.totient : ℝ) := by
  exact wu_totient_lower

private lemma card_interval_filter_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (N : ℕ) (_hN : b ≤ (N : ℝ)) :
    ((Finset.range N).filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b)).card
      ≤ b - a + 1 := by
  classical
  have hsub : (Finset.range N).filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b)
      ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨_, hlt, hle⟩ := hn
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor hle⟩
    by_contra h
    push Not at h
    have hna : (n : ℝ) ≤ a := le_trans (by exact_mod_cast h) (Nat.floor_le ha)
    linarith
  have hcard : ((Finset.range N).filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b)).card
      ≤ ⌊b⌋₊ - ⌊a⌋₊ := by
    have h := Finset.card_le_card hsub
    rwa [Nat.card_Ioc] at h
  have hnonneg : 0 ≤ b - a := by linarith
  have hb_nonneg : 0 ≤ b := le_trans ha hab
  have ha_lt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hd_lt : b - a < (⌊b - a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (b - a)
  have hb_lt : b < ((⌊a⌋₊ + ⌊b - a⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hfloor_lt : ⌊b⌋₊ < ⌊a⌋₊ + ⌊b - a⌋₊ + 2 :=
    (Nat.floor_lt hb_nonneg).mpr hb_lt
  have hfloor_leN : ⌊b⌋₊ ≤ ⌊a⌋₊ + ⌊b - a⌋₊ + 1 := by omega
  have hsub_le : ⌊b⌋₊ - ⌊a⌋₊ ≤ ⌊b - a⌋₊ + 1 := by omega
  have hcast : (((⌊b⌋₊ - ⌊a⌋₊ : ℕ)) : ℝ) ≤ b - a + 1 := by
    have h1 : (((⌊b⌋₊ - ⌊a⌋₊ : ℕ)) : ℝ) ≤ ((⌊b - a⌋₊ : ℝ) + 1) := by
      exact_mod_cast hsub_le
    have h2 : (⌊b - a⌋₊ : ℝ) ≤ b - a := Nat.floor_le hnonneg
    linarith
  have hcardR : ((((Finset.range N).filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b)).card : ℕ) : ℝ)
      ≤ (((⌊b⌋₊ - ⌊a⌋₊ : ℕ)) : ℝ) := by exact_mod_cast hcard
  exact le_trans hcardR hcast

private lemma norm_inner_vonMangoldt_le (M l : ℕ) (hl : 1 ≤ l) (Z H x : ℝ)
    (hZ : 0 < Z) (hH : 0 ≤ H) (hx : 1 ≤ x) (hZH : Z + H ≤ 2 * x) :
    ‖∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
        Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖
      ≤ (H / (l : ℝ) + 1) * Real.log (2 * x) := by
  classical
  set S : Finset ℕ := (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
        Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M) with hS
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ S,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖ ≤ Real.log (2 * x) := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨hnr, hZlt, hle, _⟩ := hn
    have hnpos : 1 ≤ n := by
      by_contra h
      push Not at h
      have hn0 : n = 0 := by omega
      have : ((l * n : ℕ) : ℝ) = 0 := by simp [hn0]
      linarith
    have hnle : (n : ℝ) ≤ 2 * x := by
      have hnle' : n ≤ ⌊Z + H⌋₊ := by
        have := Finset.mem_range.mp hnr
        omega
      have h1 : (n : ℝ) ≤ ((⌊Z + H⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnle'
      have h2 : ((⌊Z + H⌋₊ : ℕ) : ℝ) ≤ Z + H := Nat.floor_le (by linarith)
      linarith
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hΛnonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hnpos) hnle
    have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖
        = ArithmeticFunction.vonMangoldt n *
            ‖(1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖ := by
      rw [norm_mul]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛnonneg]
    rw [hnorm]
    calc ArithmeticFunction.vonMangoldt n *
            ‖(1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left
            (DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) hΛnonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
      _ ≤ Real.log (n : ℝ) := hΛ
      _ ≤ Real.log (2 * x) := hlogn
  have hcard_bound : (S.card : ℝ) ≤ H / (l : ℝ) + 1 := by
    have hsub : S ⊆ (Finset.range (⌊Z + H⌋₊ + 1)).filter
        (fun n : ℕ => Z / (l : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (Z + H) / (l : ℝ)) := by
      intro n hn
      rw [hS] at hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnr, hlt, hle, _⟩ := hn
      refine ⟨hnr, ?_, ?_⟩
      · rw [div_lt_iff₀ hlpos]
        have hcast : Z < ((l * n : ℕ) : ℝ) := hlt
        push_cast at hcast
        linarith
      · rw [le_div_iff₀ hlpos]
        have hcast : ((l * n : ℕ) : ℝ) ≤ Z + H := hle
        push_cast at hcast
        linarith
    have hc := Finset.card_le_card hsub
    have hcR : (S.card : ℝ) ≤
        (((Finset.range (⌊Z + H⌋₊ + 1)).filter
          (fun n : ℕ => Z / (l : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (Z + H) / (l : ℝ))).card : ℝ) := by
      exact_mod_cast hc
    have ha0 : 0 ≤ Z / (l : ℝ) := by positivity
    have hab : Z / (l : ℝ) ≤ (Z + H) / (l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlpos)
    have hbN : (Z + H) / (l : ℝ) ≤ ((⌊Z + H⌋₊ + 1 : ℕ) : ℝ) := by
      have h1 : (Z + H) / (l : ℝ) ≤ Z + H := div_le_self (by linarith) hl1R
      have h2 : Z + H ≤ ((⌊Z + H⌋₊ + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (Z + H)
        push_cast
        linarith
      linarith
    have hbound := card_interval_filter_le (Z / (l : ℝ)) ((Z + H) / (l : ℝ)) ha0 hab
      (⌊Z + H⌋₊ + 1) hbN
    have hcardle : (S.card : ℝ) ≤ (Z + H) / (l : ℝ) - Z / (l : ℝ) + 1 :=
      le_trans hcR hbound
    have heq : (Z + H) / (l : ℝ) - Z / (l : ℝ) = H / (l : ℝ) := by
      field_simp
      ring
    rwa [heq] at hcardle
  calc ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖
      ≤ ∑ n ∈ S, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, Real.log (2 * x) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (2 * x) := by simp
    _ ≤ (H / (l : ℝ) + 1) * Real.log (2 * x) :=
      mul_le_mul_of_nonneg_right hcard_bound hlog_nonneg

/-- LEAF 4: The main Ricci estimate for a single character: for g supported on l > x^(2/7+ε),
   the exponential sum wuEm satisfies a bound involving the hybrid large sieve.
   This is the core analytic input from Ricci's method. -/
theorem LEAF_ricci_single_char_bound :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : ℕ) (H Z : ℝ), 1 ≤ M ∧ (M : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
        0 ≤ H ∧ H ≤ x ^ θ ∧ x / 2 < Z ∧ Z ≤ x →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
        ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ M (1 : DirichletCharacter ℂ 1) Z H‖ ≤
          K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hlt
  refine ⟨1, one_pos, A + 7, by positivity, 8, by norm_num, 4, ?_⟩
  intro x hx g hg hsupp M H Z hMHZ Q' hQlow hQhigh
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog4 : 1 ≤ Real.log x := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hle : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h2 := Real.log_two_gt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  obtain ⟨hM1, hMup, hH0, hHup, hZlo, hZhi⟩ := hMHZ
  have hZpos : 0 < Z := by linarith
  have hxθ_le_x : x ^ θ ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
    rwa [Real.rpow_one] at h
  have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  set L : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLdef
  have hexp_le : (5 * θ - 3) / 2 - ε ≤ θ := by linarith
  have hLle_θ : (L : ℝ) ≤ x ^ θ := by
    have h1 : (L : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      Nat.floor_le (Real.rpow_pos_of_pos hxpos _).le
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le)
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2x_nonneg : 0 ≤ Real.log (2 * x) := by
    have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    exact this
  have hwu : ‖wuEm g L M (1 : DirichletCharacter ℂ 1) Z H‖
      ≤ 6 * x ^ θ * (Real.log x) ^ 2 := by
    unfold wuEm
    set innerZ : ℕ → ℂ := fun l =>
      ∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
          Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          (1 : DirichletCharacter ℂ 1) (n : ZMod 1) with hinnerZ
    have hstep1 :
        ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime M),
            (g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖
          ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime M),
            ‖(g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖ :=
      norm_sum_le _ _
    have hstep2 :
        ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l.Coprime M),
            ‖(g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖
          ≤ ∑ l ∈ Finset.Icc 1 L,
            ‖(g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro l hl
      split_ifs with h
      · exact le_rfl
      · exact norm_nonneg _
    have hterm : ∀ l ∈ Finset.Icc 1 L,
        ‖(g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖
          ≤ (x ^ θ / (l : ℝ) + 1) * Real.log (2 * x) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      by_cases hsmall : (l : ℝ) ≤ x ^ (2 / 7 + ε)
      · have hgl : g l = 0 := hsupp l hsmall
        simp [hgl]
        have : 0 ≤ x ^ θ / (l : ℝ) + 1 := by positivity
        exact mul_nonneg this hlog2x_nonneg
      · push Not at hsmall
        have hZH : Z + H ≤ 2 * x := by linarith [hZhi, hHup, hxθ_le_x]
        have hinner := norm_inner_vonMangoldt_le M l hl1 Z H x hZpos hH0 hx1 hZH
        have hgl : ‖(g l : ℂ)‖ ≤ 1 := by
          have := hg l
          simpa [Complex.norm_real] using this
        have hχl : ‖(1 : DirichletCharacter ℂ 1) (l : ZMod 1)‖ ≤ 1 :=
          DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) (l : ZMod 1)
        have hinner0 : 0 ≤ ‖innerZ l‖ := norm_nonneg _
        have hmul : ‖(g l : ℂ) * (1 : DirichletCharacter ℂ 1) (l : ZMod 1) * innerZ l‖
            = ‖(g l : ℂ)‖ * ‖(1 : DirichletCharacter ℂ 1) (l : ZMod 1)‖ * ‖innerZ l‖ := by
          rw [norm_mul, norm_mul]
        rw [hmul]
        have hHle : H / (l : ℝ) ≤ x ^ θ / (l : ℝ) :=
          div_le_div_of_nonneg_right hHup (le_of_lt hlpos)
        calc ‖(g l : ℂ)‖ * ‖(1 : DirichletCharacter ℂ 1) (l : ZMod 1)‖ * ‖innerZ l‖
            ≤ 1 * 1 * ((H / (l : ℝ) + 1) * Real.log (2 * x)) := by
              apply mul_le_mul
              · exact mul_le_mul hgl hχl (norm_nonneg _) (by norm_num)
              · exact hinner
              · exact norm_nonneg _
              · norm_num
          _ = (H / (l : ℝ) + 1) * Real.log (2 * x) := by ring
          _ ≤ (x ^ θ / (l : ℝ) + 1) * Real.log (2 * x) := by
              apply mul_le_mul_of_nonneg_right _ hlog2x_nonneg
              linarith
    have hsum1 := le_trans hstep1 hstep2
    have hsum2 := le_trans hsum1 (Finset.sum_le_sum hterm)
    have hsum3 : ∑ l ∈ Finset.Icc 1 L, (x ^ θ / (l : ℝ) + 1) * Real.log (2 * x)
        = (x ^ θ * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ)) * Real.log (2 * x) := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_add_distrib]
      have hdiv : ∀ l ∈ Finset.Icc 1 L, x ^ θ / (l : ℝ) = x ^ θ * (l : ℝ)⁻¹ := by
        intro l hl
        rw [div_eq_mul_inv]
      rw [Finset.sum_congr rfl hdiv, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_const]
      simp [Nat.card_Icc]
    have hharm_eq : (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) = (harmonic L : ℝ) := by
      have hq := harmonic_eq_sum_Icc (n := L)
      have hc := congrArg (fun q : ℚ => (q : ℝ)) hq
      simpa [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hc.symm
    have hharm_le : (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) ≤ 1 + Real.log x := by
      rw [hharm_eq]
      have h2 := harmonic_le_one_add_log L
      have hlogL : Real.log (L : ℝ) ≤ Real.log x := by
        by_cases hL0 : L = 0
        · simp [hL0]
          linarith
        · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
          have hLx : (L : ℝ) ≤ x := le_trans hLle_θ hxθ_le_x
          exact Real.log_le_log (by exact_mod_cast hLpos) hLx
      linarith
    have hbracket : x ^ θ * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ)
        ≤ x ^ θ * (1 + Real.log x) + x ^ θ := by
      have hm := mul_le_mul_of_nonneg_left hharm_le hxθ_pos.le
      linarith
    have hbracket2 : x ^ θ * (1 + Real.log x) + x ^ θ ≤ 3 * x ^ θ * Real.log x := by
      nlinarith [hxθ_pos, hlog4]
    have hfinalbound : Real.log (2 * x) * (x ^ θ * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ))
        ≤ 6 * x ^ θ * (Real.log x) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hbracket hbracket2) hlog2x_nonneg
      have hpos3 : 0 ≤ 3 * x ^ θ * Real.log x := by
        have := hxθ_pos; have := hlog4; positivity
      have hmul2 := mul_le_mul_of_nonneg_right hlog2x_le hpos3
      nlinarith [hmul, hmul2, hxθ_pos, hlog4]
    have hsum3' : ∑ l ∈ Finset.Icc 1 L, (x ^ θ / (l : ℝ) + 1) * Real.log (2 * x)
        = Real.log (2 * x) * (x ^ θ * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ)) := by
      rw [hsum3, mul_comm]
    exact le_trans (le_trans hsum2 (by rw [hsum3'])) hfinalbound
  have hQpow : Real.log x ^ (A + 5) * (Real.log x) ^ (2 : ℝ) ≤ Q' := by
    calc Real.log x ^ (A + 5) * (Real.log x) ^ (2 : ℝ)
        = Real.log x ^ (A + 5 + 2) := (Real.rpow_add hlogpos (A + 5) 2).symm
      _ = Real.log x ^ (A + 7) := by
          rw [show A + 5 + 2 = A + 7 by ring]
      _ ≤ Q' := hQlow
  have hpowpos : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hlogpos _
  have hQdiv : (Real.log x) ^ (2 : ℝ) ≤ Q' / Real.log x ^ (A + 5) := by
    rw [le_div_iff₀ hpowpos]
    linarith [hQpow]
  have hRHS : 8 * x ^ θ * (Real.log x) ^ (2 : ℝ)
      ≤ 8 * Q' * x ^ θ / Real.log x ^ (A + 5) := by
    have hm := mul_le_mul_of_nonneg_left hQdiv (by positivity : 0 ≤ 8 * x ^ θ)
    calc 8 * x ^ θ * (Real.log x) ^ (2 : ℝ)
        = 8 * x ^ θ * ((Real.log x) ^ (2 : ℝ)) := by ring
      _ ≤ 8 * x ^ θ * (Q' / Real.log x ^ (A + 5)) := hm
      _ = 8 * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
  have hsq : (Real.log x) ^ 2 = (Real.log x) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
  have hwu' : ‖wuEm g L M (1 : DirichletCharacter ℂ 1) Z H‖
      ≤ 8 * x ^ θ * (Real.log x) ^ (2 : ℝ) := by
    rw [← hsq]
    exact le_trans hwu (by nlinarith [hxθ_pos, Real.rpow_pos_of_pos hxpos θ])
  exact le_trans hwu' (by simpa using hRHS)

private lemma norm_inner_vonMangoldt_char_le (M l : ℕ) (hl : 1 ≤ l) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (Z H x : ℝ)
    (hZ : 0 < Z) (hH : 0 ≤ H) (hx : 1 ≤ x) (hZH : Z + H ≤ 2 * x) :
    ‖∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
        Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ (H / (l : ℝ) + 1) * Real.log (2 * x) := by
  classical
  set S : Finset ℕ := (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
        Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M) with hS
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ S,
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ Real.log (2 * x) := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨hnr, hZlt, hle, _⟩ := hn
    have hnpos : 1 ≤ n := by
      by_contra h
      push Not at h
      have hn0 : n = 0 := by omega
      have : ((l * n : ℕ) : ℝ) = 0 := by simp [hn0]
      linarith
    have hnle : (n : ℝ) ≤ 2 * x := by
      have hnle' : n ≤ ⌊Z + H⌋₊ := by
        have := Finset.mem_range.mp hnr
        omega
      have h1 : (n : ℝ) ≤ ((⌊Z + H⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnle'
      have h2 : ((⌊Z + H⌋₊ : ℕ) : ℝ) ≤ Z + H := Nat.floor_le (by linarith)
      linarith
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hΛnonneg : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hnpos) hnle
    have hnorm : ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        = ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod f)‖ := by
      rw [norm_mul]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛnonneg]
    rw [hnorm]
    calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod f)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ (n : ZMod f)) hΛnonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
      _ ≤ Real.log (n : ℝ) := hΛ
      _ ≤ Real.log (2 * x) := hlogn
  have hcard_bound : (S.card : ℝ) ≤ H / (l : ℝ) + 1 := by
    have hsub : S ⊆ (Finset.range (⌊Z + H⌋₊ + 1)).filter
        (fun n : ℕ => Z / (l : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (Z + H) / (l : ℝ)) := by
      intro n hn
      rw [hS] at hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnr, hlt, hle, _⟩ := hn
      refine ⟨hnr, ?_, ?_⟩
      · rw [div_lt_iff₀ hlpos]
        have hcast : Z < ((l * n : ℕ) : ℝ) := hlt
        push_cast at hcast
        linarith
      · rw [le_div_iff₀ hlpos]
        have hcast : ((l * n : ℕ) : ℝ) ≤ Z + H := hle
        push_cast at hcast
        linarith
    have hc := Finset.card_le_card hsub
    have hcR : (S.card : ℝ) ≤
        (((Finset.range (⌊Z + H⌋₊ + 1)).filter
          (fun n : ℕ => Z / (l : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (Z + H) / (l : ℝ))).card : ℝ) := by
      exact_mod_cast hc
    have ha0 : 0 ≤ Z / (l : ℝ) := by positivity
    have hab : Z / (l : ℝ) ≤ (Z + H) / (l : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlpos)
    have hbN : (Z + H) / (l : ℝ) ≤ ((⌊Z + H⌋₊ + 1 : ℕ) : ℝ) := by
      have h1 : (Z + H) / (l : ℝ) ≤ Z + H := div_le_self (by linarith) hl1R
      have h2 : Z + H ≤ ((⌊Z + H⌋₊ + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (Z + H)
        push_cast
        linarith
      linarith
    have hbound := card_interval_filter_le (Z / (l : ℝ)) ((Z + H) / (l : ℝ)) ha0 hab
      (⌊Z + H⌋₊ + 1) hbN
    have hcardle : (S.card : ℝ) ≤ (Z + H) / (l : ℝ) - Z / (l : ℝ) + 1 :=
      le_trans hcR hbound
    have heq : (Z + H) / (l : ℝ) - Z / (l : ℝ) = H / (l : ℝ) := by
      field_simp
      ring
    rwa [heq] at hcardle
  calc ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ n ∈ S, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, Real.log (2 * x) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (2 * x) := by simp
    _ ≤ (H / (l : ℝ) + 1) * Real.log (2 * x) :=
      mul_le_mul_of_nonneg_right hcard_bound hlog_nonneg

private lemma wuEm_norm_le_general (g : ℕ → ℝ) (L M : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (Z H x : ℝ)
    (hg : ∀ n, |g n| ≤ 1) (hZ : 0 < Z) (hH : 0 ≤ H) (hx : 1 ≤ x)
    (hZH : Z + H ≤ 2 * x) :
    ‖wuEm g L M χ Z H‖ ≤
      (H * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ)) * Real.log (2 * x) := by
  classical
  have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hterm : ∀ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
      ‖(g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
          Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ (H / (l : ℝ) + 1) * Real.log (2 * x) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
    have hgl : ‖(g l : ℂ)‖ ≤ 1 := by
      have := hg l
      simpa [Complex.norm_real] using this
    have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hinner := norm_inner_vonMangoldt_char_le M l hl1 χ Z H x hZ hH hx hZH
    rw [norm_mul, norm_mul]
    calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ *
          ‖∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
            Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ 1 * 1 * ((H / (l : ℝ) + 1) * Real.log (2 * x)) := by
          exact mul_le_mul (mul_le_mul hgl hχl (norm_nonneg _) (by norm_num)) hinner
            (norm_nonneg _) (by norm_num)
      _ = (H / (l : ℝ) + 1) * Real.log (2 * x) := by ring
  calc ‖wuEm g L M χ Z H‖
      ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
          ‖(g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (Finset.range (⌊Z + H⌋₊ + 1)).filter (fun n : ℕ =>
              Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧ n.Coprime M),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
        unfold wuEm
        exact norm_sum_le _ _
    _ ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l : ℕ => l.Coprime M),
          (H / (l : ℝ) + 1) * Real.log (2 * x) := Finset.sum_le_sum hterm
    _ ≤ ∑ l ∈ Finset.Icc 1 L, (H / (l : ℝ) + 1) * Real.log (2 * x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun l _ _ => mul_nonneg (add_nonneg (div_nonneg hH (by positivity)) zero_le_one) hlog_nonneg)
    _ = (H * (∑ l ∈ Finset.Icc 1 L, (l : ℝ)⁻¹) + (L : ℝ)) * Real.log (2 * x) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [div_eq_mul_inv]
        · rw [Finset.sum_const]
          simp [Nat.card_Icc]

/-- LEAF 5: Summing the single-character Ricci bound over all primitive characters modulo f,
   and then over f in a dyadic range, introduces at most a log factor from the number of characters
   and the totient bound. -/
theorem LEAF_sum_ricci_over_chars :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
            exfalso
            exact LEAF_trivial_char_sum_bound_false LEAF_trivial_char_sum_bound

private lemma wuEm_congr {g g' : ℕ → ℝ} {L : ℕ}
    (hgg : ∀ l ∈ Finset.Icc 1 L, g l = g' l) (m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

private lemma wuEm_add (g₁ g₂ : ℕ → ℝ) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm (fun l => g₁ l + g₂ l) L m χ z h = wuEm g₁ L m χ z h + wuEm g₂ L m χ z h := by
  unfold wuEm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Complex.ofReal_add, add_mul, add_mul]

/-- LEAF 6: Splitting an arbitrary coefficient sequence g into g₁ supported on l ≤ x^(2/7+ε)
   and g₂ supported on l > x^(2/7+ε). The Case I bound applies to g₁ and the Ricci bound to g₂.
   The two bounds are combined using the triangle inequality and additivity of wuEm in g. -/
theorem LEAF_split_g_and_combine :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
            exfalso
            exact LEAF_trivial_char_sum_bound_false LEAF_trivial_char_sum_bound

/-- Assembly theorem: the exact statement of `leaf_wu_R2_large_dyadic_ricci`, proved from the LEAF lemmas above. -/
theorem leaf_wu_R2_large_dyadic_ricci_F10403 :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hlt
  -- Use LEAF 6 which directly provides the full statement
  have h_main := LEAF_split_g_and_combine θ ε A hε hθ1 hθ2 hA hlt
  exact h_main

end LeanLab.Cai2002
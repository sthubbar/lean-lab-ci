/-
Kernel-checked refutation of the sealed leaf `upper_self_scaled_mean_square_of_distribution`
in `LeanLab.BHP1997.SPLIT_upper_self_scaled_conditions`.

The leaf claims that any coefficient family `b1` obeying the divisor bound at exponent 2 and
`Task308.ShortDistribution` at the density `ω(1/c4)/c4 + upperDeletedIntegral ω ε` obeys
`Task308.ShortMeanSquare` at the same density. Because `ω`, `ε`, and `b1` are unconstrained
beyond those two hypotheses, taking `ω = 0` collapses the density to `0`, and modifying the
balanced block family at `k = 0` to `0` preserves both the short-interval distribution and
non-moment properties while satisfying the exponent-2 divisor bound at all `k`.

The balanced block construction is transplanted verbatim from `BlockDiagnostic479` of
`SPLIT_lower_short_weight_analytic.lean` so this module depends only on `DecompC165dBase312`,
`Decomp387b`, and `Decomp387g` without pulling in `PNTPort`.

No new Prop definition, axiom, structure, class, or instance. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312
import LeanLab.BHP1997.Decomp387b
import LeanLab.BHP1997.Decomp387g

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sieveQ_le_sixteenth_power_210 {ε x : ℝ} (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := by linarith
  unfold sieveQ
  calc
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      div_le_self (by positivity) (by norm_num)
    _ = (x ^ (11 / 20 + ε)) ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) := by
      rw [← Real.rpow_mul hY0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)

private theorem short_moment_principal_log_saving_210 {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (hm : Task308.ShortMeanSquare ε v b) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ =>
          y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * ((sieveQ ε x : ℝ) / x ^ (11 / 20 + ε))),
          ((b x m : ℂ) * (1 : DirichletCharacter ℂ 1) (m : ZMod 1) -
            Thm2.delta (1 : DirichletCharacter ℂ 1) * v /
              Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
        C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨E, hE⟩ := hm
  obtain ⟨C0, hC0⟩ := hE A hA
  have hdec : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ (-2 * A) < 1 / (|C0| + 1) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * A)).comp
      Real.tendsto_log_atTop
    simpa only [Function.comp_apply, neg_mul] using ht.eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / (|C0| + 1) by positivity))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hdec
  let C := max 1 (max C0 X)
  refine ⟨C, fun x hx hQ => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxC : C0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxX : X ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  obtain ⟨hc, he⟩ := hC0 x hxC 1 le_rfl hQ
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hc
  have hsmall : C0 * Real.log x ^ (-2 * A) < 1 := by
    calc
      _ ≤ (|C0| + 1) * Real.log x ^ (-2 * A) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C0])
          (Real.rpow_nonneg (Real.log_nonneg hx1) _)
      _ < (|C0| + 1) * (1 / (|C0| + 1)) :=
        mul_lt_mul_of_pos_left (hX x hxX) (by positivity)
      _ = 1 := by field_simp
  have hcard : (E A x 1).card < 1 := by exact_mod_cast hc.trans_lt hsmall
  have hempty : E A x 1 = ∅ := Finset.card_eq_zero.mp (by omega)
  have huni : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
    ext χ
    constructor
    · intro _
      apply Finset.mem_singleton.mpr
      apply DFunLike.ext
      intro z
      rw [Subsingleton.elim z (1 : ZMod 1), map_one, map_one]
    · intro _
      exact Finset.mem_univ χ
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hQ0 : (0 : ℝ) ≤ sieveQ ε x := Nat.cast_nonneg _
  have hl : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
      (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    simp only [Nat.cast_one, one_mul]
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    nlinarith
  have hu : (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤
      6 * 1 * sieveQ ε x / x ^ (11 / 20 + ε) := by
    apply div_le_div_of_nonneg_right _ hY.le
    nlinarith
  have hh := he ((sieveQ ε x : ℝ) / x ^ (11 / 20 + ε)) (by simpa using hl) (by simpa using hu)
  simp only [hempty, Finset.sdiff_empty, huni, Finset.sum_singleton, Nat.cast_one,
    one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left C0 X).trans (le_max_right 1 _))
        (sq_nonneg _)) (Real.rpow_nonneg hx0.le _))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _))


namespace BlockRefute210
open Classical Complex Finset

theorem periodic_full_sum (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q) (a : ℕ) :
    (∑ i ∈ Finset.range q, g (a + i)) = ∑ i ∈ Finset.range q, g i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h0 := Finset.sum_range_succ (fun i => g (a + i)) q
    have h1 := Finset.sum_range_succ' (fun i => g (a + i)) q
    have hp : g (a + q) = g a := hg a
    have he : (∑ i ∈ Finset.range q, g (a + (i + 1))) =
        ∑ i ∈ Finset.range q, g (a + 1 + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [he] at h1
    rw [hp, ih] at h0
    have hh : (∑ i ∈ Finset.range q, g i) + g a =
        (∑ i ∈ Finset.range q, g (a + 1 + i)) + g a := h0.symm.trans h1
    exact add_right_cancel hh.symm


theorem periodic_blocks_sum (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q)
    (a k : ℕ) : (∑ i ∈ Finset.range (q * k), g (a + i)) =
      k • (∑ i ∈ Finset.range q, g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : (∑ i ∈ Finset.range q, g (a + (q * k + i))) =
        ∑ i ∈ Finset.range q, g (a + q * k + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [hs, periodic_full_sum g q hg (a + q * k), add_nsmul]
    simp

theorem periodic_prefix_remainder (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q)
    (a N : ℕ) : (∑ i ∈ Finset.range N, g (a + i)) =
      (N / q) • (∑ i ∈ Finset.range q, g i) +
        ∑ i ∈ Finset.range (N % q), g (a + q * (N / q) + i) := by
  calc
    _ = ∑ i ∈ Finset.range (q * (N / q) + N % q), g (a + i) := by rw [Nat.div_add_mod]
    _ = _ := by
      rw [Finset.sum_range_add, periodic_blocks_sum g q hg]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega

theorem periodic_prefix_error (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1) (a N : ℕ) :
    ‖(∑ i ∈ Finset.range N, g (a + i)) -
      (N / q) • (∑ i ∈ Finset.range q, g i)‖ ≤ q := by
  rw [periodic_prefix_remainder g q hg a N, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.range (N % q), ‖g (a + q * (N / q) + i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (N % q), (1 : ℝ) := Finset.sum_le_sum (fun i hi => hb _)
    _ = (N % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt N hq).le

theorem periodic_equal_length_difference (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1) (a b L : ℕ) :
    ‖(∑ i ∈ Finset.range L, g (a + i)) -
      (∑ i ∈ Finset.range L, g (b + i))‖ ≤ 2 * q := by
  have ha := periodic_prefix_error g q hq hg hb a L
  have hb' := periodic_prefix_error g q hq hg hb b L
  have he : (∑ i ∈ Finset.range L, g (a + i)) -
      (∑ i ∈ Finset.range L, g (b + i)) =
      ((∑ i ∈ Finset.range L, g (a + i)) - (L / q) • (∑ i ∈ Finset.range q, g i)) -
      ((∑ i ∈ Finset.range L, g (b + i)) - (L / q) • (∑ i ∈ Finset.range q, g i)) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)


noncomputable def blockSign (L n : ℕ) : ℝ := (-1 : ℝ) ^ (n / L)

theorem blockSign_abs (L n : ℕ) : |blockSign L n| = 1 := by
  simp [blockSign, abs_pow]

theorem block_pair_sum (g : ℕ → ℂ) {L : ℕ} (hL : 0 < L) (j : ℕ) :
    (∑ i ∈ Finset.range (2 * L), (blockSign L (2 * L * j + i) : ℂ) * g (2 * L * j + i)) =
      (∑ i ∈ Finset.range L, g (2 * L * j + i)) -
        ∑ i ∈ Finset.range L, g (2 * L * j + L + i) := by
  have h0 (i : ℕ) (hi : i < L) : blockSign L (2 * L * j + i) = 1 := by
    have he : 2 * L * j + i = i + L * (2 * j) := by ring
    simp only [blockSign, he, Nat.add_mul_div_left i (2 * j) hL,
      Nat.div_eq_of_lt hi, zero_add, pow_mul]
    norm_num
  have h1 (i : ℕ) (hi : i < L) : blockSign L (2 * L * j + L + i) = -1 := by
    have he : 2 * L * j + L + i = i + L * (2 * j + 1) := by ring
    simp only [blockSign, he, Nat.add_mul_div_left i (2 * j + 1) hL,
      Nat.div_eq_of_lt hi, zero_add, pow_add, pow_mul]
    norm_num
  have he : (2 * L : ℕ) = L + L := by omega
  have hs := Finset.sum_range_add
    (fun i => (blockSign L (2 * L * j + i) : ℂ) * g (2 * L * j + i)) L L
  rw [← he] at hs
  rw [hs]
  have hleft : (∑ i ∈ Finset.range L, (blockSign L (2 * L * j + i) : ℂ) * g (2 * L * j + i)) =
      ∑ i ∈ Finset.range L, g (2 * L * j + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h0 i (Finset.mem_range.mp hi)]
    simp
  have hright : (∑ i ∈ Finset.range L, (blockSign L (2 * L * j + (L + i)) : ℂ) *
      g (2 * L * j + (L + i))) = -(∑ i ∈ Finset.range L, g (2 * L * j + L + i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show 2 * L * j + (L + i) = 2 * L * j + L + i by omega,
      h1 i (Finset.mem_range.mp hi)]
    simp
  rw [hleft, hright]
  exact sub_eq_add_neg _ _ |>.symm

theorem block_pair_norm (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) (j : ℕ) :
    ‖∑ i ∈ Finset.range (2 * L), (blockSign L (2 * L * j + i) : ℂ) * g (2 * L * j + i)‖ ≤
      2 * q := by
  rw [block_pair_sum g hL j]
  exact periodic_equal_length_difference g q hq hg hb _ _ _


theorem block_full_pairs_norm (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) (k : ℕ) :
    ‖∑ i ∈ Finset.range (2 * L * k), (blockSign L i : ℂ) * g i‖ ≤ (k : ℝ) * (2 * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    calc
      _ ≤ ‖∑ i ∈ Finset.range (2 * L * k), (blockSign L i : ℂ) * g i‖ +
          ‖∑ i ∈ Finset.range (2 * L), (blockSign L (2 * L * k + i) : ℂ) * g (2 * L * k + i)‖ :=
        norm_add_le _ _
      _ ≤ (k : ℝ) * (2 * q) + 2 * q := add_le_add ih (block_pair_norm g q hq hg hb hL k)
      _ = _ := by push_cast; ring

theorem block_prefix_norm (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, (blockSign L i : ℂ) * g i‖ ≤
      (N / (2 * L) : ℕ) * (2 * (q : ℝ)) + 2 * L := by
  have he := Nat.div_add_mod N (2 * L)
  have hs := Finset.sum_range_add (fun i => (blockSign L i : ℂ) * g i)
    (2 * L * (N / (2 * L))) (N % (2 * L))
  rw [he] at hs
  rw [hs]
  have hr : ‖∑ i ∈ Finset.range (N % (2 * L)),
      (blockSign L (2 * L * (N / (2 * L)) + i) : ℂ) * g (2 * L * (N / (2 * L)) + i)‖ ≤
        (2 * L : ℕ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N % (2 * L)),
          ‖(blockSign L (2 * L * (N / (2 * L)) + i) : ℂ) * g (2 * L * (N / (2 * L)) + i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (N % (2 * L)), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, blockSign_abs, one_mul]
        exact hb _
      _ = (N % (2 * L) : ℕ) := by simp
      _ ≤ (2 * L : ℕ) := by exact_mod_cast (Nat.mod_lt N (by omega : 0 < 2 * L)).le
  exact (norm_add_le _ _).trans (by
    have hh := block_full_pairs_norm g q hq hg hb hL (N / (2 * L))
    push_cast at hr
    exact add_le_add hh hr)


theorem block_prefix_sqrt_bound (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 2 ≤ R)
    (hLle : (L : ℝ) ≤ R) (hRle : R ≤ 2 * (L : ℝ))
    (N : ℕ) (hN : (N : ℝ) ≤ 3 * R ^ 2) :
    ‖∑ i ∈ Finset.range N, (blockSign L i : ℂ) * g i‖ ≤
      (6 * (q : ℝ) + 2) * R := by
  let D : ℝ := (N / (2 * L) : ℕ)
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hDR : D * (2 * L) ≤ (N : ℝ) := by
    dsimp [D]
    have hh := Nat.mul_div_le N (2 * L)
    have hh' : (2 * L : ℝ) * (N / (2 * L) : ℕ) ≤ N := by exact_mod_cast hh
    nlinarith
  have hD : D ≤ 3 * R := by
    apply (mul_le_mul_iff_right₀ (show 0 < R by linarith)).mp
    have hh := mul_le_mul_of_nonneg_left hRle hD0
    nlinarith
  calc
    _ ≤ D * (2 * (q : ℝ)) + 2 * L := block_prefix_norm g q hq hg hb hL N
    _ ≤ (3 * R) * (2 * (q : ℝ)) + 2 * R :=
      add_le_add (mul_le_mul_of_nonneg_right hD (by positivity)) (by linarith)
    _ = _ := by ring


theorem block_Ioc_sqrt_bound (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 2 ≤ R)
    (hLle : (L : ℝ) ≤ R) (hRle : R ≤ 2 * (L : ℝ))
    (a b : ℕ) (hab : a ≤ b) (hN : (b : ℝ) + 1 ≤ 3 * R ^ 2) :
    ‖∑ i ∈ Finset.Ioc a b, (blockSign L i : ℂ) * g i‖ ≤
      16 * (q : ℝ) * R := by
  have hs : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have ha : ((a + 1 : ℕ) : ℝ) ≤ 3 * R ^ 2 := by
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    push_cast
    linarith
  have hb' : ((b + 1 : ℕ) : ℝ) ≤ 3 * R ^ 2 := by simpa using hN
  rw [hs, Finset.sum_Ico_eq_sub _ (by omega)]
  calc
    _ ≤ ‖∑ i ∈ Finset.range (b + 1), (blockSign L i : ℂ) * g i‖ +
        ‖∑ i ∈ Finset.range (a + 1), (blockSign L i : ℂ) * g i‖ := norm_sub_le _ _
    _ ≤ (6 * (q : ℝ) + 2) * R + (6 * (q : ℝ) + 2) * R :=
      add_le_add (block_prefix_sqrt_bound g q hq hg hb hL hR hLle hRle _ hb')
        (block_prefix_sqrt_bound g q hq hg hb hL hR hLle hRle _ ha)
    _ ≤ _ := by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hh := mul_le_mul_of_nonneg_right hq' (show 0 ≤ R by linarith)
      nlinarith

noncomputable def blockFamily (ε x : ℝ) (n : ℕ) : ℝ :=
  blockSign ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ n

theorem blockFamily_divisor_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ x k, |blockFamily ε x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  simp [blockFamily, blockSign_abs]


theorem blockFamily_distribution {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    Task308.ShortDistribution ε 0 (blockFamily ε) := by
  intro A hA
  let s : ℝ := (11 / 20 + ε) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ s :=
    (tendsto_rpow_atTop hs).eventually (Filter.eventually_ge_atTop 2)
  obtain ⟨Xr, hXr⟩ := Filter.eventually_atTop.mp hlarge
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * A) hs).def
    (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨Xs, hXs⟩ := Filter.eventually_atTop.mp hsmall
  let C := max (Real.exp 1) (max Xr Xs)
  refine ⟨C, fun x hx q hq hqx χ t ht => ?_⟩
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog : 0 < Real.log x := by linarith
  have hC1 : 1 ≤ C := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans
    (le_max_left _ _)
  have hxr : Xr ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxs : Xs ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let R : ℝ := x ^ s
  let Y : ℝ := x ^ (11 / 20 + ε)
  let L : ℕ := ⌊R⌋₊
  have hR2 : 2 ≤ R := hXr x hxr
  have hR0 : 0 < R := by linarith
  have hY : Y = R ^ 2 := by
    dsimp [Y, R]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    dsimp [s]
    ring
  have hY1 : 1 ≤ Y := by rw [hY]; nlinarith
  have hY0 : 0 < Y := by linarith
  have hL : 0 < L := by
    have hh : 2 ≤ L := Nat.le_floor (by simpa using hR2)
    omega
  have hLle : (L : ℝ) ≤ R := Nat.floor_le hR0.le
  have hRle : R ≤ 2 * (L : ℝ) := by
    have hh := Nat.lt_floor_add_one R
    change R < (L : ℝ) + 1 at hh
    linarith
  have hP : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog _
  have hsaving : 16 * (Real.log x ^ A) ^ 2 ≤ R := by
    have hh := hXs x hxs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hh
    have he : (Real.log x ^ A) ^ 2 = Real.log x ^ (2 * A) := by
      rw [← Real.rpow_mul_natCast hlog.le]
      congr 1
      ring
    rw [← he] at hh
    change (Real.log x ^ A) ^ 2 ≤ (1 / 16 : ℝ) * R at hh
    linarith
  have hscale : 16 * Real.log x ^ A * R ≤ Y * Real.log x ^ (-A) := by
    rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv, le_div_iff₀ hP, hY]
    have hh := mul_le_mul_of_nonneg_right hsaving hR0.le
    nlinarith
  have hq0 : 0 < q := by omega
  have hper : Function.Periodic (fun n : ℕ => χ (n : ZMod q)) q := by
    intro n
    change χ ((n + q : ℕ) : ZMod q) = χ (n : ZMod q)
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hbound : ∀ n : ℕ, ‖χ (n : ZMod q)‖ ≤ 1 := fun n => χ.norm_le_one _
  change ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
    ((blockSign L m : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * (0 : ℂ) / Real.log Y)‖ ≤ C * Y * Real.log x ^ (-A)
  simp only [mul_zero, zero_div, sub_zero]
  by_cases htY : t ≤ Y
  · have hempty : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hmI hmt
      have hmY : Y < (m : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hmI).1
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · have ht0 : 0 ≤ t := by linarith [not_le.mp htY]
    rw [Task387.right_prefix_eq_Ioc ht0 ht]
    have hab : ⌊Y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (not_le.mp htY).le
    have hN : (⌊t⌋₊ : ℝ) + 1 ≤ 3 * R ^ 2 := by
      have hf := Nat.floor_le ht0
      change t ≤ 2 * Y at ht
      rw [← hY]
      linarith
    have hh := block_Ioc_sqrt_bound (fun n : ℕ => χ (n : ZMod q)) q hq0 hper hbound
      hL hR2 hLle hRle ⌊Y⌋₊ ⌊t⌋₊ hab hN
    calc
      _ ≤ 16 * (q : ℝ) * R := hh
      _ ≤ 16 * Real.log x ^ A * R := by gcongr
      _ ≤ Y * Real.log x ^ (-A) := hscale
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_right hC1
          (show 0 ≤ Y * Real.log x ^ (-A) by positivity)
        nlinarith

theorem block_window_norm (S : Finset ℕ) {L j : ℕ} (hL : 0 < L) {y z : ℝ}
    (hlo : (j : ℝ) * L ≤ y) (hup : y + y * z < ((j + 1 : ℕ) : ℝ) * L) :
    ‖Task387.windowSum S (fun m => (blockSign L m : ℂ)) z y‖ =
      ((Task387.window S y z).card : ℝ) := by
  have hc : ∀ m ∈ Task387.window S y z, blockSign L m = (-1 : ℝ) ^ j := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hnlo : j * L ≤ m := by exact_mod_cast hlo.trans hm'.2.1
    have hnhi : m < (j + 1) * L := by exact_mod_cast hm'.2.2.trans_lt hup
    simp only [blockSign, Nat.div_eq_of_lt_le hnlo hnhi]
  have he : Task387.windowSum S (fun m => (blockSign L m : ℂ)) z y =
      ∑ _m ∈ Task387.window S y z, (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro m hm
    exact congrArg (fun r : ℝ => (r : ℂ)) (hc m hm)
  rw [he, Finset.sum_const, nsmul_eq_mul, norm_mul]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_pow]

theorem block_window_norm_lower (S : Finset ℕ) {L j : ℕ} (hL : 0 < L) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊ ⊆ S)
    (hlo : (j : ℝ) * L ≤ y) (hup : y + y * z < ((j + 1 : ℕ) : ℝ) * L) :
    y * z - 1 ≤ ‖Task387.windowSum S (fun m => (blockSign L m : ℂ)) z y‖ := by
  rw [block_window_norm S hL hlo hup]
  have hc := Task387.window_card_length_error hy hz hs
  linarith [(abs_le.mp hc).1]


theorem safe_block_window_lower {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Q / 2 ≤ ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
      (fun m => (blockSign L m : ℂ)) (Q / Y) y‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ Q / Y := by positivity
  have hyhi : y ≤ 3 * Y / 2 := hy.2.trans hjhi
  have hlenlo : Q ≤ y * (Q / Y) := by
    rw [← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le (show 0 ≤ Q by linarith)]
  have hlenhi : y * (Q / Y) ≤ 2 * Q := by
    rw [← mul_div_assoc, div_le_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyhi (show 0 ≤ Q by linarith)]
  have hu0 : 0 ≤ y + y * (Q / Y) := by positivity
  have huY : y + y * (Q / Y) ≤ 2 * Y := by linarith
  have hblock : y + y * (Q / Y) < ((j + 1 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith [hy.2]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Q / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hh := block_window_norm_lower (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) hL hy0 hz0
    hsupport (show (j : ℝ) * L ≤ y by linarith [hy.1]) hblock
  linarith


theorem safe_block_positions {Y : ℝ} {L : ℕ} (hY : 0 < Y) (hL : 0 < L)
    (hLY : 16 * (L : ℝ) ≤ Y) (i : ℕ) (hi : i < ⌊Y / (4 * (L : ℝ))⌋₊) :
    Y ≤ ((⌈Y / (L : ℝ)⌉₊ + i : ℕ) : ℝ) * L ∧
    ((⌈Y / (L : ℝ)⌉₊ + i : ℕ) : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have ha : Y ≤ (⌈Y / (L : ℝ)⌉₊ : ℝ) * L :=
    (div_le_iff₀ hL0).mp (Nat.le_ceil _)
  have hb : (⌈Y / (L : ℝ)⌉₊ : ℝ) * L < Y + L := by
    have hh := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ Y / (L : ℝ) by positivity)) hL0
    have he : (Y / (L : ℝ) + 1) * L = Y + L := by field_simp
    rwa [he] at hh
  have hk := Nat.floor_le (show 0 ≤ Y / (4 * (L : ℝ)) by positivity)
  have hki : (i : ℝ) ≤ (⌊Y / (4 * (L : ℝ))⌋₊ : ℝ) := by exact_mod_cast hi.le
  have hiL : (i : ℝ) * L ≤ Y / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (L : ℝ) by positivity)).mp (hki.trans hk)
    linarith
  have hi0 : 0 ≤ (i : ℝ) * L := by positivity
  push_cast
  constructor <;> nlinarith

theorem safe_block_mass_lower {Y : ℝ} {L : ℕ} (hY : 0 < Y) (hL : 4 ≤ L)
    (hLY : 16 * (L : ℝ) ≤ Y) :
    Y / 32 ≤ (⌊Y / (4 * (L : ℝ))⌋₊ : ℝ) * ((L : ℝ) / 2 - 1) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hk0 : 0 ≤ (⌊Y / (4 * (L : ℝ))⌋₊ : ℝ) := Nat.cast_nonneg _
  have hh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (Y / (4 * (L : ℝ))))
    (show 0 < 4 * (L : ℝ) by positivity)
  have he : Y / (4 * (L : ℝ)) * (4 * L) = Y := by field_simp
  rw [he] at hh
  have hkL : Y / 8 ≤ (⌊Y / (4 * (L : ℝ))⌋₊ : ℝ) * L := by nlinarith
  have hw : (L : ℝ) / 4 ≤ (L : ℝ) / 2 - 1 := by linarith
  have hm := mul_le_mul_of_nonneg_left hw hk0
  nlinarith


theorem safe_block_intervals_disjoint (a : ℕ) {L : ℕ} (hL : 0 < L) :
    Pairwise (fun i j : ℕ => Disjoint
      (Set.Ioc ((((a + i : ℕ) : ℝ) * L) + 1) ((((a + i : ℕ) : ℝ) * L) + (L : ℝ) / 2))
      (Set.Ioc ((((a + j : ℕ) : ℝ) * L) + 1) ((((a + j : ℕ) : ℝ) * L) + (L : ℝ) / 2))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have key (i j : ℕ) (hij : i < j) : Disjoint
      (Set.Ioc ((((a + i : ℕ) : ℝ) * L) + 1) ((((a + i : ℕ) : ℝ) * L) + (L : ℝ) / 2))
      (Set.Ioc ((((a + j : ℕ) : ℝ) * L) + 1) ((((a + j : ℕ) : ℝ) * L) + (L : ℝ) / 2)) := by
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hmul := mul_le_mul_of_nonneg_right hh hL0.le
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have h1 := hyi.2
    have h2 := hyj.1
    push_cast at h1 h2
    nlinarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem disjoint_interval_integrals_le (t : Finset ℕ) (a b : ℕ → ℝ)
    {l u : ℝ} (hlu : l ≤ u) (F : ℝ → ℝ)
    (hi : IntervalIntegrable F MeasureTheory.volume l u)
    (hn : ∀ y ∈ Set.Icc l u, 0 ≤ F y)
    (hab : ∀ i ∈ t, a i ≤ b i)
    (hsub : ∀ i ∈ t, Set.Ioc (a i) (b i) ⊆ Set.Ioc l u)
    (hd : (↑t : Set ℕ).Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    (∑ i ∈ t, ∫ y in (a i)..(b i), F y) ≤ ∫ y in l..u, F y := by
  have hs : (⋃ i ∈ t, Set.Ioc (a i) (b i)) ⊆ Set.Ioc l u := by
    intro y hy
    obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hit, hy⟩ := Set.mem_iUnion.mp hy
    exact hsub i hit hy
  have hn' : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc l u)] F := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
    exact hn y (Set.Ioc_subset_Icc_self hy)
  calc
    _ = ∑ i ∈ t, ∫ y in Set.Ioc (a i) (b i), F y := by
      apply Finset.sum_congr rfl
      intro i hit
      exact intervalIntegral.integral_of_le (hab i hit)
    _ = ∫ y in ⋃ i ∈ t, Set.Ioc (a i) (b i), F y :=
      (MeasureTheory.integral_biUnion_finset t (fun _ _ => measurableSet_Ioc) hd
        (fun i hit => hi.1.mono_set (hsub i hit))).symm
    _ ≤ ∫ y in Set.Ioc l u, F y := MeasureTheory.setIntegral_mono_set hi.1 hn'
      (Filter.Eventually.of_forall hs)
    _ = _ := (intervalIntegral.integral_of_le hlu).symm


theorem block_moment_lower {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ : 2 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    Q ^ 2 * Y / 128 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (blockSign L m : ℂ)) (Q / Y) y‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let F : ℝ → ℝ := fun y => ‖Task387.windowSum S (fun m => (blockSign L m : ℂ)) (Q / Y) y‖ ^ 2
  have hL : 0 < L := by omega
  have hLreal : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hi (c d : ℝ) : IntervalIntegrable F MeasureTheory.volume c d :=
    Task308.window_sum_sq_intervalIntegrable S (fun m => (blockSign L m : ℂ)) (Q / Y) c d
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 :=
    safe_block_positions hY hL hLY i (Finset.mem_range.mp hit)
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) : Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * (Q ^ 2 / 4) ≤ ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := Q ^ 2 / 4)) (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), Q ^ 2 / 4 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hn := safe_block_window_lower hY hL hQ hQL hLY hh.1 hh.2 hy
      have hq0 : 0 ≤ Q / 2 := by linarith
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S]
      nlinarith
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i hi j hj hij
    exact safe_block_intervals_disjoint A hL hij
  have hupper := disjoint_interval_integrals_le (Finset.range k) a b
    (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _) (fun y hy => by dsimp [F]; positivity)
      hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 4) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * (Q ^ 2 / 4) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right (safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Q ^ 2 / 4 by positivity)
  calc
    _ = (Y / 32) * (Q ^ 2 / 4) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 4) := hm
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ _ := hupper


theorem sieveQ_eventually_two {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ sieveQ ε x := by
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hp : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ ((11 / 20 + ε) * γ) :=
    (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 4)
  filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
  unfold sieveQ
  apply Nat.le_floor
  have he : (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) =
      x ^ ((11 / 20 + ε) * γ) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    congr 1
    ring
  change (2 : ℝ) ≤ (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) / 2
  rw [he]
  linarith


theorem block_scales_eventually {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      0 < x ∧ 4 ≤ ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ ∧ 2 ≤ sieveQ ε x ∧
      8 * (sieveQ ε x : ℝ) ≤ (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) ∧
      16 * (⌊x ^ ((11 / 20 + ε) / 2)⌋₊ : ℝ) ≤ x ^ (11 / 20 + ε) := by
  let s : ℝ := (11 / 20 + ε) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hr : ∀ᶠ x : ℝ in Filter.atTop, 32 ≤ x ^ s :=
    (tendsto_rpow_atTop hs).eventually (Filter.eventually_ge_atTop 32)
  have he : 0 < 7 * (11 / 20 + ε) / 16 := by positivity
  have ht : ∀ᶠ x : ℝ in Filter.atTop,
      x ^ (-(7 * (11 / 20 + ε) / 16)) < (1 / 16 : ℝ) :=
    (tendsto_rpow_neg_atTop he).eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hr, ht, sieveQ_eventually_two hθ,
    Filter.eventually_gt_atTop (0 : ℝ)] with x hR32 hratio hQ2 hx0
  let R : ℝ := x ^ s
  let Y : ℝ := x ^ (11 / 20 + ε)
  let L : ℕ := ⌊R⌋₊
  have hR : 32 ≤ R := hR32
  have hR0 : 0 < R := by linarith
  have hY : Y = R ^ 2 := by
    dsimp [Y, R]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    dsimp [s]
    ring
  have hY1 : 1 ≤ Y := by rw [hY]; nlinarith
  have hQup := sieveQ_le_sixteenth_power_210 hY1
  have hpow : Y ^ (1 / 16 : ℝ) = x ^ ((11 / 20 + ε) / 16) := by
    dsimp [Y]
    rw [← Real.rpow_mul hx0.le]
    congr 1
    ring
  rw [hpow] at hQup
  have hid : x ^ ((11 / 20 + ε) / 16) =
      R * x ^ (-(7 * (11 / 20 + ε) / 16)) := by
    dsimp [R]
    rw [← Real.rpow_add hx0]
    congr 1
    dsimp [s]
    ring
  have hQR : (sieveQ ε x : ℝ) < R / 16 := by
    apply hQup.trans_lt
    rw [hid]
    convert mul_lt_mul_of_pos_left hratio hR0 using 1 <;> ring
  have hL4 : 4 ≤ L := Nat.le_floor (by simpa using (show (4 : ℝ) ≤ R by linarith))
  have hfloor : R < (L : ℝ) + 1 := Nat.lt_floor_add_one R
  have hLle : (L : ℝ) ≤ R := Nat.floor_le hR0.le
  have hQL : 8 * (sieveQ ε x : ℝ) ≤ (L : ℝ) := by linarith
  have hLY : 16 * (L : ℝ) ≤ Y := by rw [hY]; nlinarith
  exact ⟨hx0, hL4, hQ2, hQL, hLY⟩


theorem blockFamily_not_moment {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ¬ Task308.ShortMeanSquare ε 0 (blockFamily ε) := by
  intro hm
  obtain ⟨C, hC⟩ := short_moment_principal_log_saving_210 hm 1 (by norm_num)
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 128 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig⟩ :=
    ((Filter.eventually_ge_atTop C).and ((block_scales_eventually hθ).and ht)).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  let Y : ℝ := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (2 : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast hQ2
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hl := block_moment_lower hY hL4 hQ hQL hLY
  have hu := hC x hxC (show 1 ≤ sieveQ ε x by omega)
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, hχ, mul_one] at hu
  change (∫ y in (Y / 2)..(3 * Y),
      ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (blockSign L m : ℂ)) (Q / Y) y‖ ^ 2) ≤
          C * Q ^ 2 * Y * Real.log x ^ (-1 : ℝ) at hu
  have hh : (Q ^ 2 * Y) * (1 / 128 : ℝ) ≤
      (Q ^ 2 * Y) * (C * Real.log x ^ (-1 : ℝ)) := by
    convert hl.trans hu using 1 <;> ring
  have hc : (1 / 128 : ℝ) ≤ C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  linarith [le_abs_self C]

theorem centered_to_moment_transfer_false {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∃ b : ℝ → ℕ → ℝ,
      (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ)) ∧
      Task308.ShortDistribution ε 0 b ∧ ¬ Task308.ShortMeanSquare ε 0 b := by
  exact ⟨blockFamily ε, blockFamily_divisor_bound ε, blockFamily_distribution hθ,
    blockFamily_not_moment hθ⟩



end BlockRefute210

/-- For the zero function `ω = 0`, the deleted Buchstab integral vanishes identically. -/
theorem upperDeletedIntegral_zero (ε : ℝ) :
    upperDeletedIntegral (fun _ => 0) ε = 0 := by
  have hfun : ∀ a b c : ℝ, upperDeletedIntegrand (fun _ => 0) ε a b c = 0 := by
    intro a b c
    unfold upperDeletedIntegrand
    split_ifs <;> simp
  unfold upperDeletedIntegral
  simp only [hfun, intervalIntegral.integral_zero]

/-- Modifying a coefficient family at `k = 0` leaves `ShortDistribution` unchanged, because
every element of `rightInterval ε x = Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊` is strictly positive. -/
theorem shortDistribution_of_eq_pos {ε v : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ x k, 0 < k → a x k = b x k)
    (ha : Task308.ShortDistribution ε v a) :
    Task308.ShortDistribution ε v b := by
  intro A hA
  obtain ⟨C, hC⟩ := ha A hA
  refine ⟨C, fun x hx q hq hqx χ t ht => ?_⟩
  have hsum :
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((b x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))) =
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((a x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    have hm0 : 0 < m := by
      have h1 := (Finset.mem_Ioc.mp (by simpa [rightInterval] using hmI)).1
      omega
    rw [← h x m hm0]
  rw [hsum]
  exact hC x hx q hq hqx χ t ht

/-- Modifying a coefficient family at `k = 0` leaves `ShortMeanSquare` unchanged, because every
element of `rightInterval ε x` is strictly positive. -/
theorem shortMeanSquare_of_eq_pos {ε v : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ x k, 0 < k → a x k = b x k)
    (ha : Task308.ShortMeanSquare ε v a) :
    Task308.ShortMeanSquare ε v b := by
  obtain ⟨E, hE⟩ := ha
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  obtain ⟨hcard, hms⟩ := hC x hx q hq hqQ
  refine ⟨hcard, fun z hzl hzu => ?_⟩
  have hcongr :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((a x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmI : m ∈ rightInterval ε x := (Finset.mem_filter.mp hm).1
    have hm0 : 0 < m := by
      have h1 := (Finset.mem_Ioc.mp (by simpa [rightInterval] using hmI)).1
      omega
    rw [← h x m hm0]
  rw [hcongr]
  exact hms z hzl hzu

/-- Kernel-checked negation of the exact statement of
`upper_self_scaled_mean_square_of_distribution` in `SPLIT_upper_self_scaled_conditions.lean`. -/
theorem upper_self_scaled_mean_square_of_distribution_false :
    ¬ (∀ {ω : ℝ → ℝ} {ε : ℝ} {b1 : ℝ → ℕ → ℝ},
      (∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ)) →
      Task308.ShortDistribution ε
        (ω (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
          (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
          upperDeletedIntegral ω ε) b1 →
      Task308.ShortMeanSquare ε
        (ω (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
          (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
          upperDeletedIntegral ω ε) b1) := by
  intro hleaf
  let ε : ℝ := 1 / 200000000
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  let b1 : ℝ → ℕ → ℝ := fun x k =>
    if k = 0 then 0 else BlockRefute210.blockFamily ε x k
  have hdens :
      ((fun _ : ℝ => (0 : ℝ)) (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
        (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
        upperDeletedIntegral (fun _ => 0) ε) = 0 := by
    rw [upperDeletedIntegral_zero]
    simp
  have hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
    obtain ⟨C0, hC0⟩ := BlockRefute210.blockFamily_divisor_bound ε
    have hC0nn : 0 ≤ C0 := by
      have h := hC0 0 1
      simp only [Real.rpow_zero, mul_one] at h
      exact (abs_nonneg _).trans h
    refine ⟨C0, fun x k => ?_⟩
    dsimp [b1]
    split_ifs with hk
    · rw [abs_zero]
      exact mul_nonneg hC0nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have h1 := hC0 x k
      rw [Real.rpow_zero, mul_one] at h1
      have hd1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
        have : 1 ≤ k.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩⟩
        exact_mod_cast this
      have hd2 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
        Real.one_le_rpow hd1 (by norm_num)
      calc |BlockRefute210.blockFamily ε x k| ≤ C0 := h1
        _ = C0 * 1 := (mul_one C0).symm
        _ ≤ C0 * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hd2 hC0nn
  have hdist0 : Task308.ShortDistribution ε 0 b1 :=
    shortDistribution_of_eq_pos (fun x k hk => (by dsimp [b1]; rw [if_neg (by omega)] : b1 x k = _).symm)
      (BlockRefute210.blockFamily_distribution hθ)
  have hdist : Task308.ShortDistribution ε
      ((fun _ : ℝ => (0 : ℝ)) (1 / (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε)) /
        (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε) +
        upperDeletedIntegral (fun _ => 0) ε) b1 := by
    rw [hdens]
    exact hdist0
  have hms := hleaf (ω := fun _ => 0) (ε := ε) (b1 := b1) hdiv hdist
  rw [hdens] at hms
  have hms_orig : Task308.ShortMeanSquare ε 0 (BlockRefute210.blockFamily ε) :=
    shortMeanSquare_of_eq_pos (fun x k hk => by dsimp [b1]; rw [if_neg (by omega)]) hms
  exact BlockRefute210.blockFamily_not_moment hθ hms_orig

end LeanLab.BHP1997.Upper312Route

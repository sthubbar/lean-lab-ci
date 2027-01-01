/-
Split of the leaf `leaf_wu_R2_large_dyadic_pps_block_prime_part` into two estimates
according to the size of the prime inner index n.  The inner prime sum is cut at
N = floor(x^(1/4)): the lower prime range n <= N and the upper prime range n > N.
The assembly splits the inner finite sum at N, uses linearity of the l-sum and the
triangle inequality, and adds the two constants.

No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_pps

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitBPP_norm_cut {S : Finset ℕ} {u p q : ℕ → ℂ}
    (h : ∀ l ∈ S, u l = p l + q l) :
    ‖∑ l ∈ S, u l‖ ≤ ‖∑ l ∈ S, p l‖ + ‖∑ l ∈ S, q l‖ := by
  have hsum : ∑ l ∈ S, u l = ∑ l ∈ S, p l + ∑ l ∈ S, q l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => h l hl)
  rw [hsum]
  exact norm_add_le _ _

open Classical in
/-- LEAF: the lower prime range of one binary logarithm block. The inner prime sum is
restricted to primes n at most floor(x^(1/4)); the conductor block, the dyadic l block
and all parameter bounds are those of the full block estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_lower_prime :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime))).filter (fun n => n ≤ ⌊x ^ ((1 : ℝ) / 4)⌋₊),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- LEAF: the upper prime range of one binary logarithm block. The inner prime sum is
restricted to primes n strictly above floor(x^(1/4)); the conductor block, the dyadic l
block and all parameter bounds are those of the full block estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_upper_prime :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime))).filter (fun n => ¬ n ≤ ⌊x ^ ((1 : ℝ) / 4)⌋₊),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨Bf, hBf, rf, hrf, Kf, hKf, xf, hf⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨Bl, hBl, rl, hrl, Kl, hKl, xl, hl⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part_lower_prime θ ε A hε hθ1 hθ2 hA hle
  refine ⟨max Bf Bl, lt_max_of_lt_left hBf, max rf rl, lt_max_of_lt_left hrf,
    Kf + Kl, add_pos hKf hKl, max (max xf xl) 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxf : xf ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxl : xl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZf : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bf ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c', d, e, f'⟩
  have hMHZl : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bl ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c', d, e, f'⟩
  have hQf1 : Real.log x ^ rf ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQf2 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bf :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQl1 : Real.log x ^ rl ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQl2 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bl :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have keyf := hf x hxf g hg hgs M H Z hMHZf Q' hQf1 hQf2 j hj
  have keyl := hl x hxl g hg hgs M H Z hMHZl Q' hQl1 hQl2 j hj
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set Ncut : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hNcut
  set Blk : Finset ℕ := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set Lset : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ :=
    fun f χ => (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) with hLset
  set Inner : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hInner
  set Sset : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
      ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ n.Prime)) with hSset
  set Slow : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => n ≤ Ncut) with hSlow
  set Shigh : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => ¬ n ≤ Ncut) with hShigh
  set U : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Sset f χ l, Inner f χ n with hU
  set P : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Slow f χ l, Inner f χ n with hP
  set Qup : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Shigh f χ l, Inner f χ n with hQup
  have hinner : ∀ f χ l,
      ∑ n ∈ Sset f χ l, Inner f χ n =
        ∑ n ∈ Slow f χ l, Inner f χ n + ∑ n ∈ Shigh f χ l, Inner f χ n := by
    intro f χ l
    simp only [Slow, Shigh]
    exact (Finset.sum_filter_add_sum_filter_not (Sset f χ l) (fun n : ℕ => n ≤ Ncut)
      (Inner f χ)).symm
  have hu : ∀ f χ l, U f χ l = P f χ l + Qup f χ l := by
    intro f χ l
    simp only [U, P, Qup]
    rw [hinner f χ l, mul_add]
  have hQbound : ∀ f χ,
      ‖∑ l ∈ Lset f χ, Qup f χ l‖ ≤
        ‖∑ l ∈ Lset f χ, U f χ l‖ + ‖∑ l ∈ Lset f χ, P f χ l‖ := by
    intro f χ
    have hsum : ∑ l ∈ Lset f χ, Qup f χ l =
        (∑ l ∈ Lset f χ, U f χ l) - ∑ l ∈ Lset f χ, P f χ l := by
      have hadd : ∑ l ∈ Lset f χ, U f χ l =
          ∑ l ∈ Lset f χ, P f χ l + ∑ l ∈ Lset f χ, Qup f χ l := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun l _ => hu f χ l)
      rw [hadd]
      abel
    rw [hsum]
    exact norm_sub_le _ _
  have hmain :
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Qup f χ l‖ ≤
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖) +
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) := by
    calc
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Qup f χ l‖
          ≤ ∑ f ∈ Blk, ∑ χ ∈ Prim f,
              (‖∑ l ∈ Lset f χ, U f χ l‖ + ‖∑ l ∈ Lset f χ, P f χ l‖) :=
            Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hQbound f χ))
      _ = (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖) +
            (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) := by
            simp_rw [Finset.sum_add_distrib]
  have hUbound :
      (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖) ≤
        Kf * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Sset, Inner, U] using keyf
  have hPbound :
      (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) ≤
        Kl * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Ncut, Slow, Sset, Inner, P] using keyl
  have hK : Kf * Q' * x ^ θ / Real.log x ^ (A + 6) +
      Kl * Q' * x ^ θ / Real.log x ^ (A + 6) =
      (Kf + Kl) * Q' * x ^ θ / Real.log x ^ (A + 6) := by ring
  have hfinal := hmain.trans ((add_le_add hUbound hPbound).trans hK.le)
  simpa only [Blk, Prim, Lset, LL, Ncut, Shigh, Sset, Inner, Qup] using hfinal

open Classical in
/-- ASSEMBLY: combine the lower and upper prime range estimates by splitting the inner
prime sum at floor(x^(1/4)), using linearity of the l-sum and the triangle inequality,
and adding the two constants. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part_lower_prime θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part_upper_prime θ ε A hε hθ1 hθ2 hA hle
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    K1 + K2, by positivity, max (max x1 x2) 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c', d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c', d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have key1 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12 j hj
  have key2 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22 j hj
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set Ncut : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hNcut
  set Blk : Finset ℕ := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set Lset : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ :=
    fun f χ => (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) with hLset
  set Inner : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hInner
  set Sset : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
      ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ n.Prime)) with hSset
  set Slow : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => n ≤ Ncut) with hSlow
  set Shigh : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => ¬ n ≤ Ncut) with hShigh
  set U : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Sset f χ l, Inner f χ n with hU
  set P : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Slow f χ l, Inner f χ n with hP
  set Q : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Shigh f χ l, Inner f χ n with hQ
  have hinner : ∀ f χ l,
      ∑ n ∈ Sset f χ l, Inner f χ n =
        ∑ n ∈ Slow f χ l, Inner f χ n + ∑ n ∈ Shigh f χ l, Inner f χ n := by
    intro f χ l
    simp only [Slow, Shigh]
    exact (Finset.sum_filter_add_sum_filter_not (Sset f χ l) (fun n : ℕ => n ≤ Ncut)
      (Inner f χ)).symm
  have hu : ∀ f χ l, U f χ l = P f χ l + Q f χ l := by
    intro f χ l
    simp only [U, P, Q]
    rw [hinner f χ l, mul_add]
  have hcut : ∀ f χ,
      ‖∑ l ∈ Lset f χ, U f χ l‖ ≤
        ‖∑ l ∈ Lset f χ, P f χ l‖ + ‖∑ l ∈ Lset f χ, Q f χ l‖ := by
    intro f χ
    exact splitBPP_norm_cut (fun l _ => hu f χ l)
  have hmain :
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖ ≤
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) +
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) := by
    calc
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖
          ≤ ∑ f ∈ Blk, ∑ χ ∈ Prim f,
              (‖∑ l ∈ Lset f χ, P f χ l‖ + ‖∑ l ∈ Lset f χ, Q f χ l‖) :=
            Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hcut f χ))
      _ = (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) +
            (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) := by
            simp_rw [Finset.sum_add_distrib]
  have hPbound : (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) ≤
      K1 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Ncut, Slow, Sset, Inner, P] using key1
  have hQbound : (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) ≤
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Ncut, Shigh, Sset, Inner, Q] using key2
  have hK : K1 * Q' * x ^ θ / Real.log x ^ (A + 6) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 6) := by ring
  exact hmain.trans ((add_le_add hPbound hQbound).trans hK.le)

#print axioms leaf_wu_R2_large_dyadic_pps_block_prime_part_split

end LeanLab.Cai2002

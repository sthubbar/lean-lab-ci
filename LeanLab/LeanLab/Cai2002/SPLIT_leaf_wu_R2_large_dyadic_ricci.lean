/-
Split of the leaf `leaf_wu_R2_large_dyadic_ricci` of Cai2002/Split118WuR2Large.lean.

The dyadic sum over primitive characters is estimated for coefficients g supported on
l at most x^(1/2 + eps), and on l above x^(2/7 + eps) with theta above 4/5 + 4 eps / 5.
The two bounds are combined by the additivity and locality of wuEm in g, choosing the
larger log powers B and r and the larger threshold x0.

No definitions added.
-/
import LeanLab.Cai2002.Split118WuR2Large

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitRicci_wuEm_congr {g g' : ℕ → ℝ} {L : ℕ} (hgg : ∀ l ∈ Icc 1 L, g l = g' l) (m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) : wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

private lemma splitRicci_wuEm_add (g1 g2 : ℕ → ℝ) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm (fun l => g1 l + g2 l) L m χ z h = wuEm g1 L m χ z h + wuEm g2 L m χ z h := by
  unfold wuEm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Complex.ofReal_add, add_mul, add_mul]

open Classical in
/-- LEAF: Case I part of the split, with coefficients supported on l at most x^(1/2 + eps):
the dyadic sum over primitive characters is at most K Q' x^theta / log x^(A + 5), uniformly
for the whole theta range, by the large-sieve method. -/
theorem leaf_wu_R2_large_dyadic_ricci_case1_general :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- LEAF: Case II tail of the split, with coefficients supported on l above x^(2/7 + eps)
and theta above 4/5 + 4 eps / 5: the dyadic sum over primitive characters is at most
K Q' x^theta / log x^(A + 5), by the Ricci method with Perron's formula and the hybrid
large sieve. -/
theorem leaf_wu_R2_large_dyadic_ricci_tail :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- Assembly of the split from the two leaves by cutting g at x^(2/7 + eps) and using
additivity and locality of wuEm. -/
theorem leaf_wu_R2_large_dyadic_ricci_split :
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
  have hθ' : 4 / 5 + 4 * ε / 5 < θ := by linarith
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_large_dyadic_ricci_case1_general θ ε A hε hθ1 hθ2 hA
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_large_dyadic_ricci_tail θ ε A hε hθ1 hθ2 hA hθ'
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1, K1 + K2,
    by positivity, max (max x1 x2) 3, fun x hx g hg M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c, d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c, d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  set g1 : ℕ → ℝ := fun l => if (l : ℝ) ≤ x ^ (2 / 7 + ε) then g l else 0 with hg1
  set g2 : ℕ → ℝ := fun l => if (l : ℝ) ≤ x ^ (2 / 7 + ε) then 0 else g l with hg2
  have hg1b : ∀ n, |g1 n| ≤ 1 := by
    intro n
    simp only [hg1]
    split_ifs
    · exact hg n
    · simp
  have hg2b : ∀ n, |g2 n| ≤ 1 := by
    intro n
    simp only [hg2]
    split_ifs
    · simp
    · exact hg n
  have hexp : x ^ (2 / 7 + ε) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hg1v : ∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g1 l = 0 := by
    intro l hl
    simp only [hg1]
    rw [if_neg (not_le.mpr (lt_of_le_of_lt hexp hl))]
  have hg2v : ∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g2 l = 0 := by
    intro l hl
    simp only [hg2]
    rw [if_pos hl]
  have key1 := h1 x hxa g1 hg1b hg1v M H Z hMHZ1 Q' hQ11 hQ12
  have key2 := h2 x hxb g2 hg2b hg2v M H Z hMHZ2 Q' hQ21 hQ22
  have hsum : ∀ l : ℕ, g l = g1 l + g2 l := by
    intro l
    simp only [hg1, hg2]
    split_ifs <;> simp
  have hsplit : ∀ (m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ),
      wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ m χ z h =
        wuEm g1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ m χ z h +
        wuEm g2 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ m χ z h := by
    intro m f χ z h
    rw [splitRicci_wuEm_congr (g' := fun l => g1 l + g2 l) (fun l _ => hsum l), splitRicci_wuEm_add]
  calc _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              (‖wuEm g1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ +
               ‖wuEm g2 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun χ _ => ?_
        rw [hsplit]
        exact norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ K1 * Q' * x ^ θ / Real.log x ^ (A + 5) + K2 * Q' * x ^ θ / Real.log x ^ (A + 5) :=
        add_le_add key1 key2
    _ = _ := by ring

end LeanLab.Cai2002

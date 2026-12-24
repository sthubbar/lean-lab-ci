/-
Split of the two HARD LEAFs of Split118WuR2Large.lean, `leaf_wu_R2_large_dyadic_pps` and
`leaf_wu_R2_large_dyadic_ricci`, J. Wu, Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 119 to 127.
ROUTE BURST burst-20261211, session S2, KEEP GOING on target Cai2002, part p4 of
claude/Cai2002-S2-b1211.

Wu's Case II, page 126, writes R3 as R3' plus R3'': the part l at most x^(2/7 + epsilon), handled by
Case I as the text says, and the part x^(2/7 + epsilon) below l at most L, by Ricci. The linearity in g
turns this into a split of coefficients, no new definition.

* LEAF `leaf_wu_R2_large_dyadic_case1_general`, class HARD, a CITED wall: the Case I bound for g
  supported on l at most x^(1/2 + epsilon).
* LEAF `leaf_wu_R2_large_dyadic_ricci_tail`, class HARD, a CITED wall: the Case II bound for g
  supported on l above x^(2/7 + epsilon), theta above 4/5 + 4 epsilon / 5, relation 3.17.
* PROVED `wu_pps_of_general`: the exact statement of `leaf_wu_R2_large_dyadic_pps`, from the
  general Case I LEAF, since l at most L at most x^(1/2 + epsilon) in Case I.
* PROVED `wu_ricci_of_split`: the exact statement of `leaf_wu_R2_large_dyadic_ricci`, by splitting g
  at x^(2/7 + epsilon), additivity of wuEm in g, and taking the larger B and r.

The same QUESTION as in Split118WuR2Large.lean applies: m, h, z are chosen per (f, chi).
No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Large

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Wu 1993 pages 119 to 124, relation 3.8, Case I in the form Wu uses again on page 126: the bound of the dyadic range for coefficients g supported on l at most x^(1/2 + epsilon), whatever the size of x^((5 theta - 3)/2 - epsilon), because the proof of Case I uses only that the length of the l sum is at most x^(1/2 + epsilon). Same bound K Q' y log x ^ (-A - 5), m, h, z chosen for each f and chi. Class HARD, a CITED wall. -/
theorem leaf_wu_R2_large_dyadic_case1_general :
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
/-- LEAF: Wu 1993 pages 126 to 127, relation R3'' of Case II, theta above 4/5 + 4 epsilon / 5, relation 3.17: the same bound for coefficients g supported on l above x^(2/7 + epsilon), by Ricci's method with Perron's formula, T = x^4, the hybrid large sieve of Lemma 2.6. The n sum in Wu carries (n, m) = 1, as in wuEm. Same bound K Q' y log x ^ (-A - 5), m, h, z chosen for each f and chi. Class HARD, a CITED wall. -/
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
  intro θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B, hB, r, hr, K, hK, x0, h⟩ :=
    leaf_wu_R2_large_dyadic_ricci θ ε A hε hθ1 hθ2 hA (by linarith)
  exact ⟨B, hB, r, hr, K, hK, x0,
    fun x hx g hg _hgzero M H Z hMHZ Q' hQ1 hQ2 =>
      h x hx g hg M H Z hMHZ Q' hQ1 hQ2⟩



lemma wuL_wuEm_congr {g g' : ℕ → ℝ} {L : ℕ} (hgg : ∀ l ∈ Icc 1 L, g l = g' l) (m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) : wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

lemma wuL_wuEm_add (g1 g2 : ℕ → ℝ) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm (fun l => g1 l + g2 l) L m χ z h = wuEm g1 L m χ z h + wuEm g2 L m χ z h := by
  unfold wuEm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Complex.ofReal_add, add_mul, add_mul]

open Classical in
theorem wu_pps_of_general : type_of% leaf_wu_R2_large_dyadic_pps := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B, hB, r, hr, K, hK, x0, h⟩ :=
    leaf_wu_R2_large_dyadic_case1_general θ ε A hε hθ1 hθ2 hA
  refine ⟨B, hB, r, hr, K, hK, max x0 1, fun x hx g hg M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  set g' : ℕ → ℝ := fun l => if (l : ℝ) ≤ x ^ (1 / 2 + ε) then g l else 0 with hg'
  have hg'1 : ∀ n, |g' n| ≤ 1 := by
    intro n
    simp only [hg']
    split_ifs
    · exact hg n
    · simp
  have hg'2 : ∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g' l = 0 := by
    intro l hl
    simp only [hg']
    rw [if_neg (not_le.mpr hl)]
  have key := h x hx0 g' hg'1 hg'2 M H Z hMHZ Q' hQ1 hQ2
  have hgg : ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, g l = g' l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have h1 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      le_trans (Nat.cast_le.mpr hl.2) (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h2 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hle
    simp only [hg']
    rw [if_pos (le_trans h1 h2)]
  simp only [wuL_wuEm_congr hgg]
  exact key

open Classical in
theorem wu_ricci_of_split : type_of% leaf_wu_R2_large_dyadic_ricci := by
  intro θ ε A hε hθ1 hθ2 hA hlt
  have hθ' : 4 / 5 + 4 * ε / 5 < θ := by linarith
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_large_dyadic_case1_general θ ε A hε hθ1 hθ2 hA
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
    rw [wuL_wuEm_congr (g' := fun l => g1 l + g2 l) (fun l _ => hsum l), wuL_wuEm_add]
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

#print axioms wu_pps_of_general
#print axioms wu_ricci_of_split

end LeanLab.Cai2002

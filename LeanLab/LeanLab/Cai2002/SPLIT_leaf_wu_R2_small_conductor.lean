/-
Split of the small-conductor step of the second moment bound for nonprincipal characters of
W. Wu's short-interval prime number theorem in arithmetic progressions. The conductor range
f at most log x ^ r is reduced to the unrestricted inner sum, the pointwise removal of the
coprimality condition on n, and the summed removal budget.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the small-conductor sum with the inner von Mangoldt sum left unrestricted, that is,
with the condition that n is coprime to m dropped from the inner sum: for every choice of
M, H and Z the weighted sum over primitive characters of conductors f at most log x ^ r of
the norms of these unrestricted sums is at most K x ^ theta / log x ^ (A + 1). This is the
short-interval estimate for primitive characters of small conductor. -/
theorem leaf_wu_R2_small_unrestricted_sum :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- LEAF: pointwise removal of the condition that n is coprime to m. For x at least x0, any
bounded g, any modulus f and character chi, and any m at most x ^ (theta - 1 / 2) / log x ^ B,
dropping the coprimality condition on n from the inner sum changes the norm of the expression
by at most L times 2 log ^ 2 (2 x). -/
theorem leaf_wu_R2_small_removal_pointwise :
    ∀ θ B : ℝ, 3 / 5 ≤ θ → θ ≤ 1 → 0 < B → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → ∀ (L m f : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
        1 ≤ m → (m : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B → 0 ≤ h → h ≤ x ^ θ →
        x / 2 < z → z ≤ x →
        ‖wuEm g L m χ z h -
          ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          (L : ℝ) * (2 * log (2 * x) ^ 2) := by
  sorry

open Classical in
/-- LEAF: the summed cost of the pointwise removal estimate over all conductors f at most
log x ^ r and all primitive characters mod f, weighted by 1 / phi(f), is at most
K x ^ theta / log x ^ (A + 1). -/
theorem leaf_wu_R2_small_removal_budget :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) * (2 * log (2 * x) ^ 2) ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

open Classical in
/-- Assembly of the small-conductor step from the unrestricted small-conductor estimate, the
pointwise removal estimate and the summed removal budget. -/
theorem leaf_wu_R2_small_conductor_split :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_unrestricted_sum θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_wu_R2_small_removal_budget θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨x3, H3⟩ := leaf_wu_R2_small_removal_pointwise θ B (by linarith) hθ1 hB
  refine ⟨K1 + K2, by positivity, max x1 (max x2 x3), fun x hx g hg M H Z hMHZ => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hx3 : x3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  set Lr := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLr
  set c : ℝ := (Lr : ℝ) * (2 * log (2 * x) ^ 2) with hc
  have hpt : ∀ f (χ : DirichletCharacter ℂ f),
      ‖wuEm g Lr (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + c := by
    intro f χ
    obtain ⟨hm1, hmQ, hh0, hh, hz1, hz2⟩ := hMHZ f χ
    have := H3 x hx3 g hg Lr (M f χ) f χ (Z f χ) (H f χ) hm1 hmQ hh0 hh hz1 hz2
    have t := norm_sub_norm_le (wuEm g Lr (M f χ) χ (Z f χ) (H f χ))
      (∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    linarith
  calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
        (1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
         1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hpt f χ)) (by positivity)
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ (A + 1) := by ring

#print axioms leaf_wu_R2_small_conductor_split

end LeanLab.Cai2002

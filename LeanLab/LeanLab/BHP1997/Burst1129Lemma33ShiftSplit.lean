/-
P0069 Baker Harman Pintz 1997, pages 12 and 48, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-05 part 2, on the two LEAFs kept52_lemma33_R and
kept52_lemma33_P1 of Burst1129Lemma33BlockSplit.lean.

Page 48 ends the proof of Lemma 33 with "if t is in [T, T + T2]": the bound is for a block of
length T2 at any height, while Theorem 4 on page 12 has its well-spaced set inside [-T, T]. This
file carries out that step once for both regions. Each LEAF is split into
1. its centred form, a LEAF, HARD, CONDITIONAL on Theorem 4: the same bound for a well-spaced set
   inside [-h, h] with 2h at most T2 = Y / (q Q). This is the shape Theorem 4 has, with T2 in
   place of T as the paper says.
2. the move of the block, PROVED here: the set is translated by the midpoint of the block and
   the coefficients are twisted by n^(-i T0), by kept52_dirPoly_shift and
   kept52_coeffBound_shift of Prep1122KeptLemma33Pieces52. The twist keeps (3.1) and (3.2) and
   the modulus of the product.
kept52_lemma33_R_of_centred and kept52_lemma33_P1_of_centred have the exact statements of
kept52_lemma33_R and kept52_lemma33_P1.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129Lemma33BlockSplit
import LeanLab.BHP1997.Prep1122KeptLemma33Pieces52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 48, "if t is in [T, T + T2]": a set inside the block [a, b], translated by the
midpoint, lies inside [-(b - a)/2, (b - a)/2]. PROVED. -/
theorem shift_image_abs {a b T0 : ℝ} {S : Finset ℝ} (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ b)
    (hT0 : T0 = (a + b) / 2) : ∀ s ∈ S.image (fun t => t - T0), |s| ≤ (b - a) / 2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rw [abs_le]
  constructor <;> linarith [(hS t ht).1, (hS t ht).2]

/-- P0069 page 11, a translate of a well-spaced set is well-spaced. PROVED. -/
theorem shift_image_spaced (T0 : ℝ) {S : Finset ℝ}
    (hsp : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∀ s ∈ S.image (fun t => t - T0), ∀ s' ∈ S.image (fun t => t - T0), s ≠ s' →
      1 ≤ |s - s'| := by
  intro s hs s' hs' hne
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
  have h := hsp t ht t' ht' (fun h => hne (by rw [h]))
  have e : t - T0 - (t' - T0) = t - t' := by ring
  rw [e]
  exact h

/-- P0069 page 48, "if t is in [T, T + T2]": the mean square of a product LMN over a set S
equals the mean square of the product of the twisted polynomials over the translate of S, by
kept52_dirPoly_shift for each factor. PROVED. -/
theorem shift_sum {q : ℕ} (S : Finset ℝ) (T0 : ℝ) (eL eM eN : ℕ → ℂ)
    (c₁ c₂ FL FM FN : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ s ∈ S.image (fun t => t - T0),
      ‖Thm4.dirPoly (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FL χ (Thm4.half s) *
        Thm4.dirPoly (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FM χ (Thm4.half s) *
        Thm4.dirPoly (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FN χ (Thm4.half s)‖ ^ 2 =
    ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ FL χ (Thm4.half t) * Thm4.dirPoly eM c₁ c₂ FM χ (Thm4.half t) *
        Thm4.dirPoly eN c₁ c₂ FN χ (Thm4.half t)‖ ^ 2 := by
  rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← kept52_dirPoly_shift eL, ← kept52_dirPoly_shift eM, ← kept52_dirPoly_shift eN,
    sub_add_cancel]

/-- LEAF: P0069 page 48, proof of Lemma 33, the region R, centred: "for (beta1, beta2) in R we
apply Theorem 4 with N^2 L, LM, M, T2 in place of M, N, L, T. Thus (3.5) holds with X = Y^2",
for the principal character and a well-spaced set inside [-h, h] with 2h <= T2 = Y / (q Q), the
shape of Theorem 4 on page 12. Here alpha1 = (1 + beta2 - beta1)/2, alpha2 = (1 - beta2)/2;
(3.6) follows from (5.14) and (3.7) from beta1 <= c2, for theta just below 1/2 + theta2/4. Only
M needs (3.2). CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_R_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ h) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 48, proof of Lemma 33, the region P1, centred: "to get P1 we use M^2 N,
L^2, N in place of M, N, L", with X = Y^2 and T2 in place of T, for the principal character and
a well-spaced set inside [-h, h] with 2h <= T2 = Y / (q Q), the shape of Theorem 4 on page 12.
Here alpha1 = (2 beta1 + beta2)/2, alpha2 = 1 - beta1 - beta2; (3.6) is the P1 inequality and
(3.7) follows from beta2 <= c2. Only N needs (3.2). CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_P1_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ h) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- P0069 page 48, "if t is in [T, T + T2]": the exact statement of the LEAF kept52_lemma33_R
of Burst1129Lemma33BlockSplit, from its centred form kept52_lemma33_R_centred by the move of the
block to the origin. PROVED from that LEAF, so CONDITIONAL on it and on the cited Theorem 4. -/
theorem kept52_lemma33_R_of_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := kept52_lemma33_R_centred h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 h5 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3 h5
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eM, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

/-- P0069 page 48, "if t is in [T, T + T2]": the exact statement of the LEAF kept52_lemma33_P1
of Burst1129Lemma33BlockSplit, from its centred form kept52_lemma33_P1_centred by the move of
the block to the origin. PROVED from that LEAF, so CONDITIONAL on it and on the cited
Theorem 4. -/
theorem kept52_lemma33_P1_of_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := kept52_lemma33_P1_centred h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eN, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

end LeanLab.BHP1997.DecompC165d

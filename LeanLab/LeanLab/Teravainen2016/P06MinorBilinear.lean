/-
Matomäki and Shao, arXiv:1512.03213v2, Lemma B.4, pages 36 to 38.
Teräväinen, arXiv:1611.08585v2, Lemma 8.2 and display 8.1, pages 31 to 32.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorOffDiagonal

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e dist0)

namespace LeanLab.Teravainen2016.P06

/-- At a fixed primary modulus, Cauchy Schwarz gives the diagonal
least-common-multiple sum and the off-diagonal quadratic kernel. -/
theorem typeII_fixed_primary_bilinear_sq_le {A B c c' : ℤ} (hAB : A ≤ B)
    {D : ℕ} (hD : 0 < D) (hc : IsCoprime c (D : ℤ)) (R : ℕ)
    (S : Finset ℤ) (l u : ℤ → ℤ) (a b : ℤ → ℂ)
    {M X : ℝ} (hM : 0 < M) (hlen : (B : ℝ) - A ≤ M)
    (hMR : (D : ℝ) * R ^ 2 ≤ M)
    (hspan : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |(n₁ : ℝ) - n₂| * M ≤ X) (hX : 0 ≤ X)
    (J : ℕ) (hJ : X * (R : ℝ) ^ 2 / ((D : ℝ) * M) < J + 1) (α : ℝ) :
    let V := (Icc 1 R).filter (fun r : ℕ => IsCoprime (D : ℤ) (r : ℤ) ∧ IsCoprime c' (r : ℤ))
    let W (j : ℕ) := G (2 * X / ((D : ℝ) ^ 2 * j)) (((D : ℝ) ^ 2 * α) * j)
    (∑ r ∈ V, ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ S.filter (fun n => l n < m ∧ m ≤ u n ∧
        m * n ≡ c [ZMOD (D : ℤ)] ∧ m * n ≡ c' [ZMOD (r : ℤ)]),
          b n * e ((m : ℝ) * ((n : ℝ) * α))‖) ^ 2 ≤
      ((∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * (∑ n ∈ S, ‖b n‖ ^ 2)) *
        (2 * M / D * (1 + Real.log R) ^ 3 + 2 * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * W j) := by
  intro V W
  let U := Icc 1 R
  let P (r : ℕ) (m n : ℤ) := l n < m ∧ m ≤ u n ∧
    m * n ≡ c [ZMOD (D : ℤ)] ∧ m * n ≡ c' [ZMOD (r : ℤ)]
  let Z (r : ℕ) := ∑ m ∈ Ioc A B, a m * ∑ n ∈ S.filter (P r m),
    b n * e ((m : ℝ) * ((n : ℝ) * α))
  let z (r : ℕ) := if Z r = 0 then 0 else (‖Z r‖ : ℂ) / Z r
  let F (r s : ℕ) (n₁ n₂ : ℤ) :=
    let L := (D : ℝ) * (r.lcm s : ℝ)
    ‖b n₁‖ * ‖b n₂‖ * G (1 + M / L) (L * (((n₁ : ℝ) - n₂) * α))
  let C := ∑ n ∈ S, ‖b n‖ ^ 2
  let E := ∑ m ∈ Ioc A B, ‖a m‖ ^ 2
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hz (r : ℕ) : z r * Z r = (‖Z r‖ : ℂ) := by
    by_cases hr : Z r = 0
    · simp [z, hr]
    · simp [z, hr]
  have hz₁ (r : ℕ) : ‖z r‖ ≤ 1 := by
    by_cases hr : Z r = 0
    · simp [z, hr]
    · simp [z, hr, (norm_pos_iff.mpr hr).ne']
  have hrewrite :
      (∑ r ∈ V, z r * Z r) =
        ∑ m ∈ Ioc A B, a m *
          ∑ p ∈ (V ×ˢ S).filter (fun p : ℕ × ℤ => P p.1 m p.2),
            (z p.1 * b p.2) * e ((m : ℝ) * ((p.2 : ℝ) * α)) := by
    simp only [Z, sum_filter, sum_product, mul_sum]
    rw [sum_comm (s := V)]
    refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
    split_ifs
    · ring
    · simp
  have hmass : (∑ r ∈ V, ‖Z r‖) = ‖∑ r ∈ V, z r * Z r‖ := by
    simp only [hz, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  have hprops (p : ℕ × ℤ) (hp : p ∈ V ×ˢ S) :
      0 < (p.1 : ℤ) ∧ IsCoprime (D : ℤ) (p.1 : ℤ) ∧ IsCoprime c' (p.1 : ℤ) := by
    have hd := mem_filter.mp (mem_product.mp hp).1
    exact ⟨by exact_mod_cast (mem_Icc.mp hd.1).1, hd.2⟩
  have hbox := typeII_cauchy_geometric_box_bound hAB
    (show (0 : ℤ) < D by exact_mod_cast hD) hc (V ×ˢ S)
    (fun p => l p.2) (fun p => u p.2) (fun p => p.2) (fun p => (p.1 : ℤ))
    (fun p hp => (hprops p hp).1) (fun p hp => (hprops p hp).2.1) (fun p hp => (hprops p hp).2.2)
    a (fun p => z p.1 * b p.2) α
  have hF (r s : ℕ) (n₁ n₂ : ℤ) : 0 ≤ F r s n₁ n₂ := by
    dsimp [F]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (G_nonneg (by positivity) _)
  have hbound :
      (∑ r ∈ V, ‖Z r‖) ^ 2 ≤ E *
        ∑ r ∈ U, ∑ s ∈ U, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          if n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)] then F r s n₁ n₂ else 0 := by
    rw [hmass, hrewrite]
    refine hbox.trans (mul_le_mul_of_nonneg_left ?_ hE)
    let G' (p q : ℕ × ℤ) :=
      if p.2 ≡ q.2 [ZMOD (D : ℤ) * (p.1.gcd q.1 : ℤ)] then F p.1 q.1 p.2 q.2 else 0
    have hG (p q : ℕ × ℤ) : 0 ≤ G' p q := by
      dsimp [G']
      split_ifs
      · exact hF _ _ _ _
      · exact le_rfl
    have hVU : V ×ˢ S ⊆ U ×ˢ S := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨(mem_filter.mp hp₁).1, hp₂⟩
    have hprod : (∑ p ∈ U ×ˢ S, ∑ q ∈ U ×ˢ S, G' p q) =
        ∑ r ∈ U, ∑ s ∈ U, ∑ n₁ ∈ S, ∑ n₂ ∈ S, G' (r, n₁) (s, n₂) := by
      simp only [sum_product]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm (s := S)]
    change _ ≤ ∑ r ∈ U, ∑ s ∈ U, ∑ n₁ ∈ S, ∑ n₂ ∈ S, G' (r, n₁) (s, n₂)
    rw [← hprod]
    refine (sum_le_sum (fun p hp => sum_le_sum fun q hq => ?_)).trans
      ((sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hVU (fun q _ _ => hG p q)).trans
        (sum_le_sum_of_subset_of_nonneg hVU (fun p _ _ => sum_nonneg fun q _ => hG p q)))
    have hp₀ := (hprops p hp).1
    have hq₀ := (hprops q hq).1
    have hL : 0 < (D : ℝ) * (p.1.lcm q.1 : ℝ) := by
      refine mul_pos hDr ?_
      exact_mod_cast Nat.lcm_pos (by exact_mod_cast hp₀) (by exact_mod_cast hq₀)
    simp only [Int.gcd_natCast_natCast, Int.lcm_natCast_natCast, Int.cast_mul, Int.cast_natCast]
    split_ifs with h
    · change _ ≤ G' p q
      rw [show G' p q = F p.1 q.1 p.2 q.2 from ite_eq_left h.2.2]
      rw [norm_mul, norm_mul]
      unfold F
      have hn₁ := mul_le_of_le_one_left (norm_nonneg (b p.2)) (hz₁ p.1)
      have hn₂ := mul_le_of_le_one_left (norm_nonneg (b q.2)) (hz₁ q.1)
      have habr : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (by exact_mod_cast hAB)
      apply mul_le_mul _ (G_mono ?_ _) (G_nonneg (by positivity) _) (by positivity)
      · exact mul_le_mul hn₁ hn₂ (by positivity) (norm_nonneg _)
      · exact add_le_add le_rfl (div_le_div_of_nonneg_right hlen hL.le)
    · simpa only [mul_zero] using hG p q
  have hdiag :
      (∑ r ∈ U, ∑ s ∈ U, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
        if n₁ = n₂ then F r s n₁ n₂ else 0) ≤ C * (2 * M / D * (1 + Real.log R) ^ 3) := by
    have hkernel (r : ℕ) (hr : r ∈ U) (s : ℕ) (hs : s ∈ U) :
        1 + M / ((D : ℝ) * (r.lcm s : ℝ)) ≤ (2 * M / D) * (1 / (r.lcm s : ℝ)) := by
      have hr₀ := (mem_Icc.mp hr).1
      have hs₀ := (mem_Icc.mp hs).1
      have hrR : (r : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
      have hsR : (s : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hs).2
      have hlcm : (r.lcm s : ℝ) ≤ (r : ℝ) * s := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hr₀ hs₀) (Nat.lcm_dvd_mul r s)
      have hp : 0 < (D : ℝ) * (r.lcm s : ℝ) := by
        exact mul_pos hDr (by exact_mod_cast Nat.lcm_pos hr₀ hs₀)
      have hl : (D : ℝ) * (r.lcm s : ℝ) ≤ M := by
        refine (mul_le_mul_of_nonneg_left hlcm hDr.le).trans ?_
        rw [pow_two] at hMR
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul hrR hsR (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hDr.le).trans hMR
      have ht := (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hl : 1 * ((D : ℝ) * (r.lcm s : ℝ)) ≤ M)
      calc
        _ ≤ 2 * (M / ((D : ℝ) * (r.lcm s : ℝ))) := by linarith only [ht]
        _ = _ := by ring
    calc
      _ ≤ ∑ r ∈ U, ∑ s ∈ U, C * ((2 * M / D) * (1 / (r.lcm s : ℝ))) := by
        refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
        have hd (n : ℤ) (hn : n ∈ S) :
            (∑ k ∈ S, if n = k then F r s n k else 0) = F r s n n := by simp [hn]
        rw [sum_congr rfl hd]
        simp [F, G, dist0, ← pow_two, ← sum_mul]
        simpa only [one_div] using mul_le_mul_of_nonneg_left (hkernel r hr s hs) hC
      _ = C * ((2 * M / D) * (∑ r ∈ U, ∑ s ∈ U, 1 / (r.lcm s : ℝ))) := by
        simp only [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (typeII_diagonal_lcm_sum_le R) (by positivity)) hC
  have hsplit (r s : ℕ) (n₁ n₂ : ℤ) :
      (if n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)] then F r s n₁ n₂ else 0) =
        (if n₁ = n₂ then F r s n₁ n₂ else 0) +
          (if n₁ ≠ n₂ ∧ n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)] then F r s n₁ n₂ else 0) := by
    by_cases h : n₁ = n₂
    · subst n₂
      simp [Int.ModEq.refl]
    · simp [h]
  have hoff := typeII_off_diagonal_regroup_le S b hD R hM hMR hspan hX J hJ α
  change _ ≤ E * C * (2 * M / D * (1 + Real.log R) ^ 3 +
    2 * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * W j)
  refine hbound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hE
  simp_rw [hsplit, sum_add_distrib]
  rw [mul_add]
  exact add_le_add hdiag hoff

end LeanLab.Teravainen2016.P06

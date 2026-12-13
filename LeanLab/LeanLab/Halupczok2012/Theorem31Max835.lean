import LeanLab.Halupczok2012.Decomp598Theorem6
import LeanLab.Halupczok2012.Max398

/-!
Halupczok page 340, the maximum supplement to Theorem 3.1.
Source https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Theorem31Max835

open Finset
open scoped Classical

/-- Halupczok page 340, the maximum supplement to Theorem 3.1.
For each first modulus, maximize over its residue classes before summing.
CONDITIONAL ON Theorem 2.2 display 2.4. -/
theorem theorem31_max_of_display24
    (h24 : type_of% Decomp598Theorem6.kawada_thm22_display24) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ c1 c2 c3 : ℝ, 0 < c1 → 0 < c2 → 0 < c3 → ∀ a2 : ℤ, ∃ C Y0 : ℝ,
      ∀ X1 X2 Y Q1 Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q1 → Q1 ≤ c2 * Y ^ (1 / 2 : ℝ) →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q1 ∈ Icc 1 ⌊Q1⌋₊,
        (Icc 0 (q1 - 1)).sup' ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
          (fun a1 => ∑ k ∈ (kRange X1 Y).filter (fun k => 2 * k ≡ a1 [MOD q1]),
            ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y|) ≤
        C * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨B₁, hB₁, hfirst⟩ := h24 (2 * A + 7) ε (by linarith) hε
  obtain ⟨B₂, _, hpoint⟩ := Decomp598Theorem6.inner_error_pointwise ε hε
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), ?_⟩
  intro c1 c2 c3 hc1 hc2 hc3 a2
  obtain ⟨E, YE, hE⟩ := hfirst c1 c3 hc1 hc3 a2
  obtain ⟨D, YD, hD, hP⟩ := hpoint c1 c3 hc1 hc3 a2
  let F := 2 * (|Real.log (c2 ^ 2)| + 2) ^ 3 + c2 ^ 2
  let C := Real.sqrt (F * D * max E 0)
  refine ⟨C, max (Real.exp 1) (max YE YD), ?_⟩
  intro X1 X2 Y Q1 Q2 hY hlo hYX1 hYX2 hX2 hQ11 hQ1 hQ21 hQ2
  let residues (q : ℕ) := Icc 0 (q - 1)
  have hresidues (q : ℕ) : (residues q).Nonempty := ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  let residueError (q r : ℕ) :=
    ∑ k ∈ (kRange X1 Y).filter (fun k => 2 * k ≡ r [MOD q]),
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y|
  have hchoices (q : ℕ) : ∃ r, (residues q).sup' (hresidues q) (residueError q) =
      residueError q r := by
    obtain ⟨r, _, hr⟩ := exists_mem_eq_sup' (hresidues q) (residueError q)
    exact ⟨r, hr⟩
  choose a1 ha1 using hchoices
  change (∑ q ∈ Icc 1 ⌊Q1⌋₊, (residues q).sup' (hresidues q) (residueError q)) ≤ _
  simp_rw [ha1]
  unfold residueError
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  let L := Real.log Y
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hLp : 0 < L := by linarith
  have hlevel (b : ℝ) (hb : b ≤ max B₁ B₂) :
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * L ^ (-b) :=
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hb))
      (by positivity [hYp.le, hYp.le.trans hYX2]))
  let w (k : ℕ) := ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y|
  have hw (k : ℕ) : 0 ≤ w k := sum_nonneg fun _ _ => abs_nonneg _
  have hweights : (∑ k ∈ kRange X1 Y, w k) ≤ max E 0 * Y ^ 2 * L ^ (-(2 * A + 7)) := by
    have ht := hE X1 X2 Y Q2 ((le_max_left _ _).trans ((le_max_right _ _).trans hY))
      hlo hYX1 hYX2 hX2 hQ21 (hlevel B₁ (le_max_left _ _))
    unfold w
    rw [sum_comm]
    exact ht.trans (by gcongr; exact le_max_left _ _)
  have hms : (∑ k ∈ kRange X1 Y, w k ^ 2) ≤
      (D * Y * L ^ 4) * (max E 0 * Y ^ 2 * L ^ (-(2 * A + 7))) := by
    calc
      _ ≤ ∑ k ∈ kRange X1 Y, (D * Y * L ^ 4) * w k := by
        refine sum_le_sum fun k hk => ?_
        have hpk := hP X1 X2 Y Q2 ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
          hlo hYX1 hYX2 hX2 hQ21 (hlevel B₂ (le_max_right _ _)) k hk
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hpk (hw k)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hweights (by positivity)
  have hP₀ := Max398.progression_factor hc2 hYe hYp.le le_rfl hQ11 hQ1
  have hCS := Progression398.even_large_sieve X1 Y hYp.le w ⌊Q1⌋₊ a1
  simp_rw [abs_of_nonneg (sum_nonneg fun k _ => hw k)] at hCS
  have hbound := hCS.trans (mul_le_mul hms hP₀ (by positivity [one_add_log_nonneg ⌊Q1⌋₊])
    (by positivity))
  have hlog : L ^ 3 * L ^ 4 * L ^ (-(2 * A + 7)) = (L ^ (-A)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hLp, ← Real.rpow_add hLp,
      ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
    congr 1
    push_cast
    ring
  have hright : ((D * Y * L ^ 4) * (max E 0 * Y ^ 2 * L ^ (-(2 * A + 7)))) *
      (Y * F * L ^ 3) = (C * Y ^ 2 * L ^ (-A)) ^ 2 := by
    calc
      _ = (F * D * max E 0) * (Y ^ 2) ^ 2 * (L ^ 3 * L ^ 4 * L ^ (-(2 * A + 7))) := by ring
      _ = _ := by rw [hlog, mul_pow, mul_pow, show C ^ 2 = F * D * max E 0 from
        Real.sq_sqrt (by positivity)]
  change _ ≤ _ * (Y * F * L ^ 3) at hbound
  rw [hright] at hbound
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hbound

end LeanLab.Halupczok2012.Theorem31Max835

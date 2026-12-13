import LeanLab.Halupczok2012.U1495PPS
import LeanLab.PNTPort.BVMax.Uncond

/-!
The PPS small modulus estimate for logarithmically long windows.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SmallModuli

open Finset
open scoped Classical

/-- The near-full length case of the small modulus error in PPS1984
pages 529 to 531, from the maximal full interval Bombieri Vinogradov
theorem at both endpoints. The window must have length at least x
divided by a fixed power of log x. -/
theorem small_moduli_near_full_length
    (A D : ℝ) (hA : 0 < A) (hD : 0 ≤ D) :
    ∃ C x₀ : ℝ, ∀ x y : ℝ, x₀ ≤ x → x ≤ y * Real.log x ^ D → y ≤ x →
      ∀ (a : ℕ → ℤ) (h z : ℕ → ℝ), (∀ q, Int.gcd (a q) q = 1) →
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 ≤ z q ∧ z q ≤ x) →
      ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊x ^ (1 / 100 : ℝ)⌋₊ →
      ∑ q ∈ S, ppsTerm (z q) (h q) q (a q) ≤ C * y * Real.log x ^ (-A) := by
  obtain ⟨B, _, K, hK⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax (A + D) (by linarith)
  obtain ⟨x₁, hlogs⟩ := eventually_log_rpow_le B (by norm_num : (0 : ℝ) < 49 / 100)
  refine ⟨4 * |K|, max x₁ 3, ?_⟩
  intro x y hx hxy hyx a h z ha hh hz S hS
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx₂ : 0 < 2 * x := by positivity
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog₂ : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hL₂ : 0 < Real.log (2 * x) := hlog.trans_le hlog₂
  have hlogbound := hlogs (2 * x) (by linarith [(le_max_left x₁ (3 : ℝ)).trans hx])
  have hcut : x ^ (1 / 100 : ℝ) ≤ Real.sqrt (2 * x) / Real.log (2 * x) ^ B := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL₂ _), Real.sqrt_eq_rpow]
    calc
      _ ≤ (2 * x) ^ (1 / 100 : ℝ) * (2 * x) ^ (49 / 100 : ℝ) := by
        gcongr
        linarith
      _ = _ := by rw [← Real.rpow_add hx₂]; norm_num
  have hS' := hS.trans (Icc_subset_Icc_right (Nat.floor_mono hcut))
  let b (q : ℕ) := if q = 0 then 1 else (a q % (q : ℤ)).toNat
  have hb (q : ℕ) (hq : q ≠ 0) : (b q : ℤ) = a q % q := by
    rw [show b q = (a q % (q : ℤ)).toNat from ite_eq_right hq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq))
  have hcop (q : ℕ) : Nat.Coprime (b q) q := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [b]
    · rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, hb q hq, Int.gcd_emod]
      exact ha q
  have hsame (t : ℝ) {q : ℕ} (hq : q ≠ 0) : psiAP t q (a q) = LeanLab.HeathBrown1985.psi t q (b q) := by
    unfold psiAP LeanLab.HeathBrown1985.psi
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Ioc, mem_Icc]
    have hm : (b q : ℤ) ≡ a q [ZMOD q] := by
      rw [hb q hq]
      exact Int.mod_modEq _ _
    have hn : ((n : ℤ) ≡ a q [ZMOD q]) ↔ n % q = b q % q :=
      ⟨fun h => Int.natCast_modEq_iff.mp (h.trans hm.symm),
       fun h => (Int.natCast_modEq_iff.mpr h).trans hm⟩
    rw [hn]
    omega
  let E (t : ℝ) (q : ℕ) := LeanLab.HeathBrown1985.psi t q (b q) - t / q.totient
  have hend (t : ℕ → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 2 * x) :
      ∑ q ∈ S, |E (t q) q| ≤ |K| * (2 * x) / Real.log (2 * x) ^ (A + D) := by
    refine (sum_le_sum_of_subset_of_nonneg hS' (fun _ _ _ => abs_nonneg _)).trans ?_
    refine (hK (2 * x) (by linarith) b hcop t ht).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hx₂.le)
      (Real.rpow_nonneg hL₂.le _)
  have hz' (q : ℕ) : 0 ≤ z q ∧ z q ≤ 2 * x := by
    constructor <;> linarith [(hz q).1, (hz q).2]
  have hzplus (q : ℕ) : 0 ≤ z q + h q ∧ z q + h q ≤ 2 * x := by
    constructor <;> linarith [(hz q).1, (hz q).2, (hh q).1, (hh q).2]
  have hscale : x / Real.log (2 * x) ^ (A + D) ≤ y * Real.log x ^ (-A) := by
    calc
      _ ≤ x / Real.log x ^ (A + D) :=
        div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos hlog _)
          (Real.rpow_le_rpow hlog.le hlog₂ (by linarith))
      _ ≤ _ := by
        rw [Real.rpow_neg hlog.le, ← div_eq_mul_inv]
        apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hlog _)).2
        rw [Real.rpow_add hlog]
        calc
          _ ≤ (y * Real.log x ^ D) * Real.log x ^ A :=
            mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg hlog.le _)
          _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ S, (|E (z q + h q) q| + |E (z q) q|) := by
      apply sum_le_sum
      intro q hq
      have hq0 : q ≠ 0 := by
        have := (mem_Icc.mp (hS hq)).1
        omega
      have he : psiAP (z q + h q) q (a q) - psiAP (z q) q (a q) - h q / q.totient =
          E (z q + h q) q - E (z q) q := by
        dsimp only [E]
        rw [hsame _ hq0, hsame _ hq0, add_div]
        ring
      rw [ppsTerm, he]
      exact abs_sub _ _
    _ ≤ 2 * (|K| * (2 * x) / Real.log (2 * x) ^ (A + D)) := by
      rw [sum_add_distrib]
      linarith [hend z hz', hend (fun q => z q + h q) hzplus]
    _ = 4 * |K| * (x / Real.log (2 * x) ^ (A + D)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (4 * |K|)]
      exact mul_le_mul_of_nonneg_left hscale (by positivity)
end LeanLab.Halupczok2012.Feed1122SmallModuli

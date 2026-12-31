/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, displays 10.11 and 10.12.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Amenable

namespace LeanLab.Teravainen2016.P06

/-- Merge the base residue and the first sieve factor into one reduced
product class. The second sieve factor retains residue one. -/
theorem semilinear_typeII_product_residues {v d₁ d₂ b : ℤ}
    (hdv : IsCoprime d₁ v) (hdd : IsCoprime d₁ d₂) (hbv : IsCoprime b v) :
    ∃ c : ℤ, IsCoprime c (d₁ * v) ∧ ∀ n : ℤ,
      (n ≡ b [ZMOD v] ∧ d₁ * d₂ ∣ n - 1) ↔
        n ≡ c [ZMOD d₁ * v] ∧ n ≡ 1 [ZMOD d₂] := by
  obtain ⟨c, hc₁, hcv⟩ := crt2 hdv 1 b
  have hcop {a b m : ℤ} (h : a ≡ b [ZMOD m]) (hb : IsCoprime b m) : IsCoprime a m := by
    obtain ⟨k, hk⟩ := h.symm.dvd
    rw [show a = b + k * m by linear_combination hk]
    exact hb.add_mul_right_left _
  refine ⟨c, (hcop hc₁ isCoprime_one_left).mul_right (hcop hcv hbv), fun n => ?_⟩
  constructor
  · rintro ⟨hnv, hn⟩
    have h₁ : n ≡ 1 [ZMOD d₁] :=
      (Int.modEq_of_dvd ((dvd_mul_right d₁ d₂).trans hn)).symm
    have h₂ : n ≡ 1 [ZMOD d₂] :=
      (Int.modEq_of_dvd ((dvd_mul_left d₂ d₁).trans hn)).symm
    exact ⟨Int.modEq_of_dvd (hdv.mul_dvd (h₁.trans hc₁.symm).dvd (hnv.trans hcv.symm).dvd), h₂⟩
  · rintro ⟨hn, hn₂⟩
    have hn₁ := (Int.ModEq.of_mul_right v hn).trans hc₁
    exact ⟨(Int.ModEq.of_mul_left d₁ hn).trans hcv, hdd.mul_dvd hn₁.symm.dvd hn₂.symm.dvd⟩

end LeanLab.Teravainen2016.P06

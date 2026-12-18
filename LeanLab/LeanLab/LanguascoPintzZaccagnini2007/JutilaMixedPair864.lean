import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129

namespace LeanLab.LPZ2007

open Complex
open scoped ComplexConjugate

noncomputable section

/-- The mixed character in Jutila page 54 takes the product of the first
character and the complex conjugate of the second at every integer.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_mixed_eval864 {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    (DirichletCharacter.changeLevel (Nat.dvd_lcm_left r q) χ *
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right r q) ψ)⁻¹) (n : ZMod (Nat.lcm r q)) =
      χ (n : ZMod r) * conj (ψ (n : ZMod q)) := by
  have hinv {m : ℕ} (φ : DirichletCharacter ℂ m) (a : ZMod m) :
      (φ a)⁻¹ = conj (φ a) := by
    by_cases ha : IsUnit a
    · exact Complex.inv_eq_conj (φ.unit_norm_eq_one ha.unit)
    · simp [φ.map_nonunit ha]
  by_cases h : n.Coprime (Nat.lcm r q)
  · obtain ⟨a, ha⟩ := (ZMod.isUnit_iff_coprime n (Nat.lcm r q)).mpr h
    have hchange {m : ℕ} (hm : m ∣ Nat.lcm r q) (φ : DirichletCharacter ℂ m) :
        DirichletCharacter.changeLevel hm φ (n : ZMod (Nat.lcm r q)) = φ (n : ZMod m) := by
      rw [← ha, DirichletCharacter.changeLevel_eq_cast_of_dvd, ha, ZMod.cast_natCast hm]
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', hchange _ χ, hchange _ ψ, hinv]
  · have h0 : ¬IsUnit (n : ZMod (Nat.lcm r q)) := fun hu =>
      h ((ZMod.isUnit_iff_coprime n (Nat.lcm r q)).mp hu)
    rw [MulChar.map_nonunit _ h0]
    by_cases hr : n.Coprime r
    · have hq : ¬n.Coprime q := fun hq =>
        h ((Nat.coprime_mul_iff_right.mpr ⟨hr, hq⟩).coprime_dvd_right (Nat.lcm_dvd_mul r q))
      simp [ψ.map_nonunit (fun h => hq ((ZMod.isUnit_iff_coprime n q).mp h))]
    · simp [χ.map_nonunit (fun h => hr ((ZMod.isUnit_iff_coprime n r).mp h))]

/-- A coefficient pair in Jutila display 3.7 is one term of the smoothed
Dirichlet series for the mixed character. -/
theorem jutila_smoothed_pair_term864 (ε D α M N : ℝ)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) :
    let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left j.1 k.1) j.2.1 *
      (DirichletCharacter.changeLevel (Nat.dvd_lcm_right j.1 k.1) k.2.1)⁻¹
    let s := (j.2.2 - (α : ℂ)) + conj (k.2.2 - (α : ℂ))
    (jutB1129 M N n : ℂ) * (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) =
      ((jutC1129 (jutR1129 ε D) j.1 n * jutC1129 (jutR1129 ε D) k.1 n : ℝ) : ℂ) *
        (LSeries.term (fun n : ℕ => χ n) (1 + s) n *
          ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ))) := by
  intro χ s
  by_cases hn : n = 0
  · simp [hn, jutB1129]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have hpow (t : ℂ) : conj ((n : ℂ) ^ (-t)) = (n : ℂ) ^ (-conj t) := by
    have h := Complex.cpow_conj (n : ℂ) (-t) harg
    simpa only [map_neg, Complex.conj_natCast] using h.symm
  have hχ : χ (n : ZMod (Nat.lcm j.1 k.1)) =
      j.2.1 (n : ZMod j.1) * conj (k.2.1 (n : ZMod k.1)) :=
    jutila_mixed_eval864 _ _ n
  rw [LSeries.term_of_ne_zero hn, hχ]
  unfold jutB1129 jutV1129
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast, hpow]
  simp only [cpow_neg]
  rw [cpow_add 1 s hnC, cpow_one]
  dsimp only [s]
  rw [cpow_add _ _ hnC]
  field_simp [cpow_ne_zero_iff.mpr (Or.inl hnC)]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_mixed_eval864
#print axioms LeanLab.LPZ2007.jutila_smoothed_pair_term864

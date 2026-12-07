/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Lemma3MajorCharacters786
import LeanLab.Song2020.Lemma3MajorPartition786
import LeanLab.Song2020.Lemma3RationalAssembly786

namespace LeanLab.Song2020.Lemma3CharacterAssembly786

open LeanLab.Song2020.State1562 LeanLab.Zhan1991

noncomputable section

/-- Song page 3, Lemma 3. CONDITIONAL ON Zhan Theorems 2 and 3 and the
uniform short-interval twisted prime estimate for the rational major arcs. -/
theorem lemma3_of_uniform_character_estimates786 (h2 : Theorem2) (h3 : Theorem3)
    (hchar : ∀ d A : ℝ, 0 < d → 0 < A → ∃ K : ℝ, ∃ N : ℕ,
      ∀ n ≥ N, ∀ y : ℝ, (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log (n : ℝ) ^ d →
          ∀ β : ℝ, |β| ≤ Real.log (n : ℝ) ^ 8 / y → ∀ χ : DirichletCharacter ℂ q,
            ‖(∑ p ∈ (windowPrimes n y).filter (fun p => Nat.Coprime p q),
              χ (p : ZMod q) * eC (β * p)) - (if χ = 1 then vSum n y β else 0)‖ ≤
              K * (y / Real.log (n : ℝ) ^ A)) : Lemma3 (7 / 8) := by
  apply Lemma3RationalAssembly786.lemma3_of_rational_arc_model786 h2 h3
  refine ⟨1, one_pos, fun d hd => ?_⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨K, N₁, hK⟩ := hchar d (12 + 3 * d) hd0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := Lemma3MinorArcs786.seven_eighths_log_budget786 0 0
  obtain ⟨Y, hY⟩ := sitail_eventually (8 + 2 * d) (7 / 8) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Z, hZ⟩ := sitail_eventually (12 + 3 * d) (7 / 8) 1 (by norm_num) one_pos
  let N := max (max N₁ N₂) (max ⌈Y⌉₊ ⌈Z⌉₊)
  refine ⟨216 * (|K| + 1), N, fun n hn _hnodd y hy hy3 => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hY' : ⌈Y⌉₊ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hZ' : ⌈Z⌉₊ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hn2, hL1, _, _, _⟩ := hN₂ n hn₂
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hy1 : 1 ≤ y := (Real.one_le_rpow hn1' (by norm_num)).trans hy
  have hy0 : 0 < y := by linarith
  let L := Real.log (n : ℝ)
  let X := L ^ d
  let w := L ^ 8 / y
  let V := L ^ 12 * X ^ 2
  let E := (|K| + 1) * (y / V)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hX : 1 ≤ X := Real.one_le_rpow hL1 hd0.le
  have hX0 : 0 < X := by linarith
  have hV : 0 < V := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hw : w = L ^ (4 : ℝ) / (y / L ^ 4) := by
    rw [show L ^ (4 : ℝ) = L ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast L 4]
    dsimp [w]
    field_simp
  have h8 : L ^ 8 * X ^ 2 = L ^ (8 + 2 * d) := by
    have hX2 : X ^ 2 = L ^ (2 * d) := by
      dsimp [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    rw [hX2, ← Real.rpow_natCast, ← Real.rpow_add hL]
    norm_num
  have h12 : V * X = L ^ (12 + 3 * d) := by
    have hX3 : X ^ 3 = L ^ (3 * d) := by
      dsimp [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    change L ^ 12 * X ^ 2 * X = _
    rw [mul_assoc, ← pow_succ, hX3, ← Real.rpow_natCast, ← Real.rpow_add hL]
    norm_num
  have hsep : 2 * w < 1 / X ^ 2 := by
    have hYn : Y ≤ (n : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast hY')
    have hb : L ^ 8 * X ^ 2 ≤ (1 / 4) * y := by
      rw [h8]
      exact (hY n hYn hn1').trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    apply (lt_div_iff₀ (pow_pos hX0 _)).mpr
    calc
      _ = 2 * (L ^ 8 * X ^ 2) / y := by dsimp [w]; ring
      _ < 1 := (div_lt_iff₀ hy0).mpr (by linarith)
  have hXbudget : X ≤ y / V := by
    have hZn : Z ≤ (n : ℝ) := (Nat.le_ceil Z).trans (by exact_mod_cast hZ')
    apply (le_div_iff₀ hV).mpr
    rw [mul_comm, h12]
    simpa only [one_mul] using (hZ n hZn hn1').trans (by simpa using hy)
  have hlocal (q a : ℕ) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X)
      (hcop : Nat.Coprime a q) (β : ℝ) (hβ : |β| ≤ w) :
      ‖gS n y ((a : ℝ) / q + β) -
        (((ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ) : ℂ)) * vSum n y β‖ ≤ E := by
    have hq0 : q ≠ 0 := by omega
    let : NeZero q := ⟨hq0⟩
    have hg : Int.gcd (a : ℤ) q = 1 := by simpa only [Int.gcd_natCast_natCast] using hcop
    have hprimeFactors : (q.primeFactors.card : ℝ) ≤ q := by
      have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_Icc.mpr ⟨hp'.one_lt.le,
          Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
    have ht : (q.totient : ℝ) ≤ X := (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ q).trans hqX
    have he := Lemma3MajorCharacters786.major_value_of_character_errors786 q (a : ℤ) hg n y β
      (|K| * (y / (V * X))) (by positivity) (fun χ => by
        rw [h12]
        exact (hK n hn₁ y hy hy3 q hqX β hβ χ).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
    simp only [Int.cast_natCast, Complex.ofReal_natCast,
      Complex.ofReal_intCast] at he ⊢
    calc
      _ ≤ (q.primeFactors.card : ℝ) + (q.totient : ℝ) * (|K| * (y / (V * X))) := he
      _ ≤ y / V + X * (|K| * (y / (V * X))) :=
        add_le_add ((hprimeFactors.trans hqX).trans hXbudget)
          (mul_le_mul_of_nonneg_right ht (by positivity))
      _ = E := by dsimp [E]; field_simp; ring
  have hv := Lemma3MajorPartition786.rational_major_error_of_local786 n y (y / L ^ 4) d w E
    hy1 (by positivity) hw hw0 hX hsep hlocal
  refine hv.trans_eq ?_
  change 216 * X ^ 2 * w * y ^ 2 * E = 216 * (|K| + 1) * (y ^ 2 / L ^ 4)
  dsimp [w, E, V]
  field_simp

end

end LeanLab.Song2020.Lemma3CharacterAssembly786

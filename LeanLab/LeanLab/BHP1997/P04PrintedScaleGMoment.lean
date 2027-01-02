/-
P0069 pages 3, 43, 49, 50 and 53. The weighted moment for the g coefficient.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122Lemma34Split51
import LeanLab.BHP1997.P04Lemma30UnitRough
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The exponent bound of Lemma 34 on page 49 is nonnegative for eps at most 10^-8. PROVED. -/
theorem route1207_exp_nonneg_k983 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
  norm_num at hε8 ⊢
  linarith

/-- P0069 page 53: g_m = psi(m, Y^c1) is the Lemma 34 coefficient `sum_{n l = m} a_n psi(l, Y^c1)`
with `a_n` the indicator of `n = 1`. PROVED. -/
theorem route1207_g_convolution_k983 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperG ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  rw [Finset.sum_eq_single 1]
  · simp [upperG]
  · intro n _ hn
    simp [hn]
  · intro h1
    exfalso
    apply h1
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd k, hk0⟩, ?_⟩
    have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x ^ (11 / 20 + ε))
      (route1207_exp_nonneg_k983 hε8)
    simpa using this

/-- P0069 pages 3, 43, 49, 50 and 53. Specialize Lemma 34 to the outer coefficient supported at one.
CONDITIONAL on Theorem 4, Lemma 9, `l34s_g_big_lemma33` and `l34s_g_small_iterate`. -/
theorem p04_g_printed_51_k983 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperG ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  let a (_ : ℝ) (n : ℕ) := if n = 1 then (1 : ℝ) else 0
  let N (x : ℝ) (m : ℕ) := m.divisors.filter fun n : ℕ =>
    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  let w (x : ℝ) := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let z (x : ℝ) := (x ^ (11 / 20 + ε)) ^ ε
  let y (x : ℝ) := (x ^ (11 / 20 + ε)) ^ upperC1 ε
  let f (x : ℝ) (m : ℕ) := ∑ n ∈ N x m, a x n * upperRough (m / n) (w x)
  let gb (x : ℝ) (m : ℕ) :=
    ∑ n ∈ N x m, a x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => z x ≤ (p : ℝ) ∧ (p : ℝ) < y x),
        upperRough (m / n / p) (p : ℝ)
  let gs (x : ℝ) (m : ℕ) :=
    ∑ n ∈ N x m, a x n *
      ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ => w x ≤ (p : ℝ) ∧ (p : ℝ) < z x),
        upperRough (m / n / p) (p : ℝ)
  have ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * (n.divisors.card : ℝ) ^ (0 : ℝ) := by
    refine ⟨1, fun x n => ?_⟩
    rw [Real.rpow_zero, mul_one]
    unfold a
    split_ifs <;> simp
  have hg := l34s_add (ε := ε) gb gs (fun x m => gb x m + gs x m)
    ⟨0, fun _ _ _ _ => rfl⟩
    (l34s_g_big_lemma33 h4 h9 hε hε8 a ha)
    (l34s_g_small_iterate h4 h9 hε hε8 a ha)
  obtain ⟨Cw, hCw⟩ := l34s_w_le (c := (11 / 20 + ε) * ε) (by positivity)
  refine l34s_add (ε := ε) f _ _ ⟨max 4 Cw, fun x hx m hm => ?_⟩
    (p04_lemma30_unit_outer_51 h9 hε hε8) (l34s_neg _ hg)
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hY := l34s_two_le hε hx4
  have hw : w x ≤ z x := by
    unfold w z
    rw [← Real.rpow_mul (by linarith)]
    exact hCw x ((le_max_right _ _).trans hx)
  have hεc1 : ε ≤ upperC1 ε := by norm_num [upperC1]; linarith
  have hz : z x ≤ y x := Real.rpow_le_rpow_of_exponent_le (by linarith) hεc1
  rw [route1207_g_convolution_k983 hε8 x hY m hm]
  change (∑ n ∈ N x m, a x n * upperRough (m / n) (y x)) =
    f x m + -(gb x m + gs x m)
  unfold f gb gs
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [l34s_buchstab (m / n) hw hz]
  ring


/-- P0069 pages 3 and 43, display 5.1 for the moduli with only a principal character. -/
theorem p04_g_printed_51_small_moduli (ε : ℝ) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ 2 →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperG ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  refine ⟨fun _ _ _ => ∅, fun A _ A' _ => ⟨1, fun x hx q hq hq2 => ?_⟩⟩
  let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hφ : q.totient = 1 := Nat.totient_eq_one_iff.mpr (by omega)
  have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card, hφ] at hcard
  let _ : Subsingleton (DirichletCharacter ℂ q) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  simp only [Finset.card_empty, Nat.cast_zero, one_mul, Finset.sdiff_empty]
  refine ⟨mul_nonneg (by positivity) (Real.rpow_nonneg hlog _), ?_⟩
  calc
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro χ hχ
      have hχ₁ : χ = 1 := Subsingleton.elim _ _
      subst χ
      simp at hχ
    _ ≤ _ := mul_nonneg (div_nonneg (Real.rpow_nonneg hx0 _) (sq_nonneg _)) (Real.rpow_nonneg hlog _)

end LeanLab.BHP1997.DecompC165d

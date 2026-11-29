import LeanLab.ExceptionalSet.PrimeProductArcTail731
import LeanLab.ExceptionalSet.PrimeProductWeights731
import LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
import LeanLab.ExceptionalSet.Decomp465a

/-!
Montgomery and Vaughan 1975, pages 363 to 365.
Brüdern and Perelli 1998, pages 358 and 359, Lemma 3.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open Decomp559b (SelectedRealZero)
open Decomp527a (divisorError)
open DQLeafAbsentSelected (singularSeries)
open DQLeafCoprimeSelected (singSeries)
open DQDisplay21P0082 (twistedSing Itilde)
open Lemma3MVSplit (mvWtilde Ttilde)
open Lemma2MVSplit (mainWeight arcIntegral norm_sum_sub_tsum_le)
open Lemma3MV617Integral (excWeight arcTt ItildeInt)

/-- P0015 pages 363 and 365, displays 6.12 and 6.12 tilde. Replacing each
arc integral by its full-period value and extending the coefficient
series costs the sum of the replacement and truncation errors. -/
theorem norm_weighted_arc_error731 (s : Finset ℕ) (w a : ℕ → ℂ) (I S : ℂ)
    (habs : Summable (fun q => ‖w q‖)) (hs : HasSum w S) :
    ‖(∑ q ∈ s, w q * a q) - S * I‖ ≤
      (∑ q ∈ s, ‖w q‖ * ‖a q - I‖) + ‖I‖ * (∑' q : ℕ, if q ∈ s then 0 else ‖w q‖) := by
  have hsplit : (∑ q ∈ s, w q * a q) - S * I =
      (∑ q ∈ s, w q * (a q - I)) + ((∑ q ∈ s, w q) - S) * I := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul] using (norm_sum_le s (fun q => w q * (a q - I)))
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_sum_sub_tsum_le habs hs s) (norm_nonneg _)

set_option maxHeartbeats 500000 in
/-- P0015 page 365 display 6.17 tilde for a shared conductor factor.
The ordinary truncation from page 363 stays explicit. The two
exceptional truncations use P0082 page 359 displays 14 and 15.
CONDITIONAL ON the finite arc remainder of display 6.8 and the
exceptional Euler identity of display 6.16 tilde. -/
theorem prime_product_mv_remainder_of_steps731
    (hR : type_of% @Lemma3MV617Integral.mv_64_tilde_remainder)
    (hE : type_of% @Lemma3MV617Integral.mv_616_tilde) :
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
        ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ (6 * δ) →
          SelectedRealZero b (X ^ (6 * δ)) r →
          ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
            χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
            1 - b / Real.log (X ^ (6 * δ)) ≤ β → β < 1 → χ.LFunction β = 0 →
            ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
              |(R1 (X ^ (6 * δ)) X m).re -
                (m * singSeries m + Itilde β (X ^ (6 * δ)) m * twistedSing χ m)| ≤
                C * X * divisorError r (X ^ (6 * δ)) m +
                C * (X ^ (1 + δ) / X ^ (6 * δ)) +
                C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
                  (mvWtilde β (X ^ (6 * δ)) X χ * Real.sqrt X +
                    mvWtilde β (X ^ (6 * δ)) X χ ^ 2) := by
  intro b hb
  obtain ⟨C₁, hC₁, hR⟩ := hR b hb
  obtain ⟨C₂, hC₂, hArc⟩ := Lemma2MVSplit.mv_arc_main_611
  obtain ⟨C₃, hC₃, hTrunc⟩ := Lemma2MVSplit.mv_truncation_613
  obtain ⟨C₄, hC₄, hTail⟩ := Lemma2MVSplit.mv_tail_614
  let C := 1 + C₁ + C₂ * C₃ + C₄
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun δ hδ hδ₁ => ?_⟩
  obtain ⟨P₀, hR⟩ := hR (6 * δ) (by positivity) (by linarith)
  obtain ⟨XR, hXR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < 6 * δ by positivity)).eventually_ge_atTop P₀)
  obtain ⟨XA, hArc⟩ := hArc δ hδ hδ₁
  obtain ⟨XF, hTrunc⟩ := hTrunc δ hδ hδ₁
  obtain ⟨XT, hTail⟩ := hTail δ hδ hδ₁
  refine ⟨max (max XR XA) (max (max XF XT) 16), ?_⟩
  intro X hXB hX₁ r hr hrne hrP hs hrz χ β hp hχ hne _ hbcut hβ hz m hm hmX _ hg
  letI : NeZero r := hrz
  simp only [max_le_iff] at hXB
  obtain ⟨⟨hXR', hXA⟩, ⟨⟨hXF, hXT⟩, hX16⟩⟩ := hXB
  have hX : 0 < X := by linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hmX
  simp only [Int.cast_natCast, Int.toNat_natCast]
  set P := X ^ (6 * δ)
  have hP : 0 < P := Real.rpow_pos_of_pos hX _
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX₁.le (by norm_num; linarith)
      _ = _ := Real.rpow_one X
  have h2P : 2 * P ≤ X := by nlinarith
  set S := Icc 1 ⌊P⌋₊
  set I := ItildeInt β P X n
  set E := X ^ (1 + δ) / P
  set D := divisorError r P (n : ℤ)
  set M := (n : ℝ) / (n.totient : ℝ)
  set W := mvWtilde β P X χ
  set V := M * (W * Real.sqrt X + W ^ 2)
  have hq (q : ℕ) (hq : q ∈ S) : 0 < q ∧ (q : ℝ) ≤ P :=
    ⟨(mem_Icc.mp hq).1, (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP.le)⟩
  have hR := hR X hX (hXR X hXR') r hr hrne hrP hs hrz χ β hp hχ hne hbcut hβ hz n hn hnX
  simp only [crossWeight_eq_zero731 χ hp n hg, mul_zero, zero_mul, add_zero, sum_add_distrib] at hR
  have hR' : ‖R1 P X (n : ℤ) - ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) +
      (∑ q ∈ S, excWeight χ q n * arcTt β P X q n))‖ ≤ C₁ * V := by
    simpa only [V, mul_assoc] using hR
  have hV : 0 ≤ V := (mul_nonneg_iff_of_pos_left hC₁).mp ((norm_nonneg _).trans hR')
  have hE₀ : 0 ≤ E := by positivity
  have hD₀ : 0 ≤ D := Supply465.divisorError_nonneg r P (n : ℤ) hP.le
  obtain ⟨hOrdAbs, hOrdSum⟩ := Lemma2MVSplit.mv_singular_series_616 n hn
  have hOrd := norm_weighted_arc_error731 S (fun q => mainWeight q n) (fun q => arcIntegral P X q n)
    (n : ℂ) (singularSeries n : ℂ) hOrdAbs hOrdSum
  have hOrdFin : (∑ q ∈ S, ‖mainWeight q n‖ * ‖arcIntegral P X q n - (n : ℂ)‖) ≤ C₂ * (C₃ * E) := by
    calc
      _ ≤ ∑ q ∈ S, ‖mainWeight q n‖ * (C₂ * q * (X / P)) := by
        exact sum_le_sum fun q hs => mul_le_mul_of_nonneg_left
          (hArc X hXA q (hq q hs).1 (hq q hs).2 n hn hnX) (norm_nonneg _)
      _ = C₂ * ((X / P) * ∑ q ∈ S, ‖mainWeight q n‖ * q) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl (fun q _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTrunc X hXF n hn hnX) hC₂.le
  have hOrdTail : ‖(n : ℂ)‖ * ∑' q : ℕ, (if q ∈ S then 0 else ‖mainWeight q n‖) ≤ C₄ * E := by
    rw [Complex.norm_natCast]
    have hEq : ∑' q : ℕ, (if q ∈ S then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      apply tsum_congr
      intro q
      rcases Nat.eq_zero_or_pos q with rfl | hq₀
      · simp [Lemma2MVSplit.mainWeight_zero]
      · have hmem : q ∈ S ↔ (q : ℝ) ≤ P :=
          ⟨fun h => (hq q h).2, fun h => mem_Icc.mpr ⟨hq₀, Nat.le_floor h⟩⟩
        by_cases hh : (q : ℝ) ≤ P
        · simp [hmem, hh]
        · simp [hmem, hh, lt_of_not_ge hh]
    rw [hEq]
    exact hTail X hXT n hn hnX
  obtain ⟨hExcAbs, hExcSum⟩ := hE r hrz χ hp hχ hne n hn
  have hExc := norm_weighted_arc_error731 S (fun q => excWeight χ q n)
    (fun q => arcTt β P X q n) I (twistedSing χ (n : ℤ) : ℂ) hExcAbs hExcSum
  have hArcExc (q : ℕ) (hs : q ∈ S) : ‖arcTt β P X q n - I‖ ≤ q * (X / P) := by
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (hq q hs).1
    have ht : 0 < P / (q * X) := by positivity
    have ht₂ : P / (q * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (hq q hs).1
      have h := mul_le_mul_of_nonneg_right hq₁ hX.le
      nlinarith
    have heq : 1 / (2 * (P / (q * X))) = (q : ℝ) * (X / P) / 2 := by
      field_simp
    exact (by
      simpa only [arcTt, I, ItildeInt, pow_two] using
        model_product_arc_error731 β β P X hβ.le hβ.le n ht ht₂ :
      ‖arcTt β P X q n - I‖ ≤ 1 / (2 * (P / (q * X)))).trans
      (by rw [heq]; linarith [show 0 ≤ (q : ℝ) * (X / P) by positivity])
  let z := fun q => excWeight χ q n
  have hzoff (q : ℕ) (h : ¬ r ∣ q) : z q = 0 :=
    Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ h)
  have hzb (q : ℕ) (h : 1 ≤ q) (hd : r ∣ q) :
      ‖z q‖ ≤ 1 * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
    simpa only [one_mul, mul_one_div] using excWeight_norm_le731 χ hp h hd n
  have hExcFin := Lemma3MV617Integral.fin_weight_le (fun q => ‖z q‖) r P X hP.le hX.le n 1
    (fun q _ h => by simp [hzoff q h]) (fun q hs hd => hzb q (hq q hs).1 hd)
  have hExcTail := Lemma3MV617Integral.tail_weight_le z r P hP.le n hn 1 zero_le_one
    (Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_zero χ)) hzoff hzb hExcAbs
  have hExcBD : ‖(∑ q ∈ S, z q * arcTt β P X q n) - (twistedSing χ (n : ℤ) : ℂ) * I‖ ≤ X * D := by
    have h1 : (∑ q ∈ S, ‖z q‖ * ‖arcTt β P X q n - I‖) ≤
        (X / P) * ∑ q ∈ S, ‖z q‖ * q := by
      rw [mul_sum]
      refine sum_le_sum fun q hs => ?_
      exact (mul_le_mul_of_nonneg_left (hArcExc q hs) (norm_nonneg _)).trans_eq (by ring)
    have hI := (Lemma3MV617Integral.mv_618_tilde β P X hβ.le hX.le n).1
    have h2 := mul_le_mul hI hExcTail (tsum_nonneg (fun q => by split_ifs <;> positivity)) hX.le
    refine hExc.trans ((add_le_add (h1.trans hExcFin) h2).trans_eq ?_)
    simp only [D, divisorError, S, one_mul, mul_add]
  have hI := Lemma3MVItildeEval.mv_Itilde_eval_proved β P X hP.le (n : ℤ)
    (by exact_mod_cast hn) (by exact_mod_cast hnX)
  change I = (Itilde β P (n : ℤ) : ℂ) at hI
  rw [hI] at hExcBD
  have hEq : R1 P X (n : ℤ) -
      (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) +
        (∑ q ∈ S, z q * arcTt β P X q n))) +
      ((∑ q ∈ S, mainWeight q n * arcIntegral P X q n) - (singularSeries n : ℂ) * n) +
      ((∑ q ∈ S, z q * arcTt β P X q n) - (twistedSing χ (n : ℤ) : ℂ) * (Itilde β P (n : ℤ) : ℂ)) := by
    rw [Lemma3MV617Integral.singSeries_natCast]
    push_cast
    ring
  have hbound : ‖R1 P X (n : ℤ) -
      (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ)‖ ≤
        C * X * D + C * E + C * V := by
    rw [hEq]
    refine norm_add₃_le.trans ((add_le_add (add_le_add hR'
      (hOrd.trans (add_le_add hOrdFin hOrdTail))) hExcBD).trans ?_)
    have hXD : 0 ≤ X * D := mul_nonneg hX.le hD₀
    have hdist : X * D ≤ C * X * D := by
      simpa only [mul_assoc, one_mul] using
        (mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; nlinarith [mul_pos hC₂ hC₃]) hXD)
    have hOrdC : C₂ * (C₃ * E) + C₄ * E ≤ C * E := by
      rw [← mul_assoc C₂, ← add_mul]
      exact mul_le_mul_of_nonneg_right (show C₂ * C₃ + C₄ ≤ C by dsimp [C]; linarith) hE₀
    have hVC : C₁ * V ≤ C * V :=
      mul_le_mul_of_nonneg_right (show C₁ ≤ C by dsimp [C]; nlinarith) hV
    exact (add_le_add (add_le_add hVC hOrdC) hdist).trans_eq (by ring)
  have hre := Complex.abs_re_le_norm (R1 P X (n : ℤ) -
    (((n : ℝ) * singSeries (n : ℤ) + Itilde β P (n : ℤ) * twistedSing χ (n : ℤ) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  exact hre.trans (by simpa only [V, mul_assoc] using hbound)

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

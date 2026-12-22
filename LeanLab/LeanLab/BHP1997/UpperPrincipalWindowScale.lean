import LeanLab.BHP1997.PrincipalWindowScale
import LeanLab.BHP1997.Prep1121UpslackPrincipal
import LeanLab.BHP1997.S64PerronBase

/-!
P0069 page 3, display 1.9, and pages 52 and 53. The principal character
acts trivially on the raw upper support at each permitted modulus. The
modulus-one estimate then gives the principal estimate at every scale.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open Classical DecompC165b

/-- The modulus-one window estimate suffices for the principal character
at every admissible modulus of the normalized upper coefficient. -/
theorem upslack_principal_window_of_modulus_one
    {ε v c A : ℝ} {D : ℝ → ℕ → ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hbase : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) -
              (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
                (1 : DirichletCharacter ℂ q) (m : ZMod q) -
              Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) /
                Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  classical
  obtain ⟨C₀, hC₀⟩ := hbase
  have hθ : 0 < 11 / 20 + ε := by linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp <|
    (tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (36 : ℝ))
  let C := max (max C₀ X) 4
  refine ⟨C, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  let Y := x ^ (11 / 20 + ε)
  let Q : ℝ := sieveQ ε x
  let J := rightInterval ε x
  let a (m : ℕ) := (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) - (v : ℂ) / Real.log Y
  let M := C * Q ^ 2 * Y * Real.log x ^ (-A)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hCx : C₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hY36 : 36 ≤ Y := hX x (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  have hY0 : 0 < Y := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have hQ : 0 < Q := by
    change (0 : ℝ) < ↑(sieveQ ε x)
    exact_mod_cast (show 0 < sieveQ ε x from (show 0 < q by omega).trans_le hqQ)
  have hqQ' : (q : ℝ) ≤ Q := by
    change (q : ℝ) ≤ ↑(sieveQ ε x)
    exact_mod_cast hqQ
  have hQ16 := S64LowExcCharNP.sieveQ_le_sixteenth (show 1 ≤ Y by linarith)
  have hrough : (q : ℝ) < Y ^ upperC1 ε := by
    have hc1 := upperC1_ge hε8
    exact (hqQ'.trans hQ16).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith))
  have hQ4 : Q ≤ Y ^ (1 / 4 : ℝ) := hQ16.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hQ2 : Q ^ 2 ≤ Real.sqrt Y := by
    refine (pow_le_pow_left₀ hQ.le hQ4 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hY0.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : 6 ≤ Real.sqrt Y := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1 (by
    rw [Real.sq_sqrt hY0.le]
    linarith)
  have hz1 : z ≤ 1 := by
    refine hzhi.trans ((div_le_one hY0).2 ?_)
    calc
      6 * (q : ℝ) * Q ≤ 6 * Q ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hqQ' hQ.le]
      _ ≤ 6 * Real.sqrt Y := by gcongr
      _ ≤ Real.sqrt Y * Real.sqrt Y :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = Y := Real.mul_self_sqrt hY0.le
  have hJ (m : ℕ) (hm : m ∈ J) : (m : ℝ) ≤ 2 * Y :=
    (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
  have hbase' (w : ℝ) (hw₁ : (Q / Y) / 6 ≤ w) (hw₂ : w ≤ 6 * (Q / Y)) :
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * w), a m‖ ^ 2 ≤ M := by
    have hwlo : Q / (6 * Y) ≤ w := by convert hw₁ using 1; ring
    have hwhi : w ≤ 6 * Q / Y := by convert hw₂ using 1; ring
    refine (hC₀ x hCx (hq.trans hqQ) w hwlo hwhi).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg Q))
      hY0.le) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hM : 0 ≤ M := by
    have hC : 0 ≤ C := (show (0 : ℝ) ≤ 4 by norm_num).trans (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg Q)) hY0.le)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hwindow := Task308.short_window_bound_of_base_scale hY0 (div_pos hQ hY0) hq
    (show (q : ℝ) * (Q / Y) / 6 ≤ z by convert hzlo using 1; ring)
    (show z ≤ 6 * (q : ℝ) * (Q / Y) by convert hzhi using 1; ring)
    hz1 hM J hJ a hbase'
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  have hterm (m : ℕ) (hm : m ∈ J) :
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) -
        Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) / Real.log Y = a m := by
    rw [upslack_principal_term hc hD hY2 hq hrough hm]
    have hrough1 : (1 : ℝ) < Y ^ upperC1 ε :=
      (show (1 : ℝ) ≤ q by exact_mod_cast hq).trans_lt hrough
    have hδ : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by simp [Thm2.delta]
    have ht := upslack_principal_term (v := v) hc hD hY2 (q := 1) le_rfl (by simpa using hrough1) hm
    rw [hχ, hδ, mul_one, one_mul] at ht
    exact ht.symm
  have hsum (y : ℝ) :
      (∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) * (v : ℂ) / Real.log Y)) =
        ∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), a m :=
    Finset.sum_congr rfl fun m hm => hterm m (Finset.mem_filter.mp hm).1
  change (∫ y in (Y / 2)..(3 * Y), _) ≤ C * ((q : ℝ) * Q) ^ 2 * Y * Real.log x ^ (-A)
  simp only [J, Y] at hsum
  simp_rw [hsum]
  refine hwindow.trans_eq ?_
  dsimp [M]
  ring

/-- Display 1.9 for the normalized upper coefficient follows from the
modulus-one centered estimate and the nonprincipal estimate with its
exceptional set. -/
theorem upper_slack_window_of_modulus_one_and_nonprincipal
    {ε v c : ℝ} {D : ℝ → ℕ → ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hbase : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) -
              (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hnonprincipal : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  classical
  obtain ⟨E, hE⟩ := hnonprincipal
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C₁, h₁⟩ := hE A hA
  obtain ⟨C₂, h₂⟩ := upslack_principal_window_of_modulus_one hε hε8 hc hD (hbase A hA)
  let C := max (max C₁ C₂) 1
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨2 * C, fun x hx q hq hqQ => ?_⟩
  have hxC : C ≤ x := by linarith
  have hx1 := hC.trans hxC
  obtain ⟨hcard, hwindow⟩ := h₁ x (hC₁.trans hxC) q hq hqQ
  have hlog := Real.log_nonneg hx1
  refine ⟨hcard.trans ?_, fun z hzlo hzhi => ?_⟩
  · have hC' : C₁ ≤ 2 * C := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hlog _)
  let R := ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h₃ := hwindow z hzlo hzhi
  have h₄ := h₂ x (hC₂.trans hxC) q hq hqQ z hzlo hzhi
  have e (c' : ℝ) : c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
      Real.log x ^ (-A) = c' * R := by dsimp [R]; ring
  rw [e] at h₃ h₄ ⊢
  have hc₁ := mul_le_mul_of_nonneg_right hC₁ hR
  have hc₂ := mul_le_mul_of_nonneg_right hC₂ hR
  by_cases hmem : (1 : DirichletCharacter ℂ q) ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q
  · rw [← Finset.add_sum_erase _ _ hmem]
    linarith only [h₃, h₄, hc₁, hc₂]
  · rw [Finset.erase_eq_of_notMem hmem] at h₃
    have hCr : 0 ≤ C * R := mul_nonneg (zero_le_one.trans hC) hR
    linarith only [h₃, hc₁, hCr]

end LeanLab.BHP1997.DecompC165d

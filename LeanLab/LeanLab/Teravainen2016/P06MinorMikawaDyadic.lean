/-
Mikawa, DOI 10.21099/tkbjm/1496164156, pages 356 and 358 to 360.
Teräväinen, arXiv:1611.08585v2, page 33, display 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorQuadratic
import LeanLab.Teravainen2016.P06MinorQuadraticAverage

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e)

namespace LeanLab.Teravainen2016.P06

/-- A finite dyadic form of the Mikawa kernel bound with an explicit
second moment for the coefficient and a common rational denominator. -/
theorem typeII_mikawa_dyadic_kernel_le (D J : ℕ) (hD : 0 < D) (hJ : 0 < J)
    {X : ℝ} (hX : 0 ≤ X) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw₀ : ∀ j < J, w j = 0)
    {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (ha : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let Y := max 1 (X / ((D : ℝ) ^ 2 * J))
    let H := ⌊Y⌋₊
    let L := 1 + (D : ℝ)
    let T := 2 * D * (2 * J) * H
    let K := Real.sqrt (((T : ℝ) * (1 + Real.log T) ^ 16) *
      (L * ((T : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q))))
    (D : ℝ) * (∑ j ∈ Icc 1 (2 * J), w j *
      ∑ d ∈ Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1),
        G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤
      (64 * Real.pi * D * (Nat.log 2 H + 1 : ℕ)) *
        (D * (∑ j ∈ Icc 1 (2 * J), w j) + 2 *
          Real.sqrt (((H : ℝ) * ∑ j ∈ Icc 1 (2 * J), w j ^ 2) *
            ((2 * (J : ℝ)) * H * L + 2 * K))) := by
  intro Y H L T K
  let A : ℤ := (D : ℤ) - 1
  let B : ℤ := 2 * (D : ℤ) - 1
  let P := Ioc A B
  let S := Icc 1 (2 * J)
  let U := range (Nat.log 2 H + 1)
  let F (k j : ℕ) (d : ℤ) :=
    ‖∑ n ∈ range (2 ^ k), e ((n : ℝ) * (α * j * (d : ℝ) ^ 2))‖ ^ 2 / ((2 ^ k : ℕ) : ℝ)
  let V (h : ℕ) :=
    let t := 2 * D * (2 * J) * h
    Real.sqrt (((t : ℝ) * (1 + Real.log t) ^ 16) *
      (L * ((t : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q))))
  let R (h : ℕ) := D * (∑ j ∈ S, w j) + 2 *
    Real.sqrt (((h : ℝ) * ∑ j ∈ S, w j ^ 2) * ((2 * (J : ℝ)) * h * L + 2 * V h))
  have hY : 1 ≤ Y := le_max_left _ _
  have hH : 1 ≤ H := Nat.le_floor (by exact_mod_cast hY)
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hdiff : (B - A).toNat = D := by dsimp [A, B]; omega
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq := Real.log_natCast_nonneg q
  have he (x : ℝ) : eC x = e x := by
    unfold eC e
    push_cast
    congr 1
    ring
  have hmajor (j : ℕ) (hj : j ∈ S) : w j *
      (∑ d ∈ P, G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤
      64 * Real.pi * ∑ d ∈ P, ∑ k ∈ U, w j * F k j d := by
    by_cases hj₀ : j < J
    · simp [hw₀ j hj₀]
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hj₀)
    have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hdD : (D : ℝ) ≤ d := by
      have hd' := (mem_Ioc.mp hd).1
      exact_mod_cast (show (D : ℤ) ≤ d by dsimp [A] at hd'; omega)
    have hcap : X / ((d : ℝ) ^ 2 * j) ≤ Y := by
      refine (div_le_div_of_nonneg_left hX (by positivity) ?_).trans (le_max_right _ _)
      gcongr
    have hm := (G_mono hcap (α * j * (d : ℝ) ^ 2)).trans
      (dyadic_fejer_majorizes_minor_kernel hY (α * j * (d : ℝ) ^ 2))
    have hm' : G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2) ≤
        64 * Real.pi * ∑ k ∈ U, F k j d := by simpa only [F, U, H, he] using hm
    calc
      _ ≤ w j * (64 * Real.pi * ∑ k ∈ U, F k j d) := mul_le_mul_of_nonneg_left hm' (hw j)
      _ = _ := by rw [← mul_assoc, mul_comm (w j), mul_assoc, mul_sum]
  have hV (h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) : V h ≤ V H := by
    let t := 2 * D * (2 * J) * h
    have htp : 0 < t := by dsimp [t]; positivity
    have ht : t ≤ T := Nat.mul_le_mul_left _ hhH
    have htR : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hlog := Real.log_le_log (by exact_mod_cast htp) htR
    have hlogt := Real.log_natCast_nonneg t
    change Real.sqrt (((t : ℝ) * (1 + Real.log t) ^ 16) *
      (L * ((t : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q)))) ≤ K
    dsimp [K]
    gcongr
  have hR (h : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) : R h ≤ R H := by
    have hr : (h : ℝ) ≤ H := by exact_mod_cast hhH
    have hVh := hV h hh hhH
    dsimp only [R]
    gcongr
  have havg (k : ℕ) (hk : k ∈ U) :
      (∑ j ∈ S, ∑ d ∈ P, w j * F k j d) ≤ R H := by
    have hkH : 2 ^ k ≤ H := by
      have hk' : k ≤ Nat.log 2 H := by
        have hs := mem_range.mp hk
        omega
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans
        (Nat.pow_log_le_self 2 (by omega))
    have hk₀ : 0 < (2 ^ k : ℕ) := by positivity
    have had := typeII_quadratic_fejer_average_le hAB (2 * J) (2 ^ k) hk₀ w
      (fun j _ => hw j) hq ha hα
    simp only [hdiff, Nat.cast_mul, Nat.cast_ofNat] at had
    have had' : (∑ j ∈ S, w j * ∑ d ∈ P, F k j d) ≤ R (2 ^ k) := by
      simpa only [S, P, F, R, V, L, Nat.cast_mul, Nat.cast_ofNat] using had
    simp only [mul_sum] at had'
    exact had'.trans (hR (2 ^ k) hk₀ hkH)
  have hcard : U.card = Nat.log 2 H + 1 := card_range _
  rw [← hcard]
  change (D : ℝ) * (∑ j ∈ S, w j *
      ∑ d ∈ P, G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤
    (64 * Real.pi * D * (U.card : ℝ)) * R H
  calc
    _ ≤ (D : ℝ) * (∑ j ∈ S, 64 * Real.pi * ∑ d ∈ P, ∑ k ∈ U, w j * F k j d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hmajor) (Nat.cast_nonneg _)
    _ = 64 * Real.pi * D * ∑ k ∈ U, ∑ j ∈ S, ∑ d ∈ P, w j * F k j d := by
      rw [← mul_sum]
      simp_rw [sum_comm (s := P) (t := U)]
      rw [sum_comm (s := S) (t := U)]
      ring
    _ ≤ 64 * Real.pi * D * ∑ k ∈ U, R H :=
      mul_le_mul_of_nonneg_left (sum_le_sum havg) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- The bound of display 8.2 with finite first and second moments for
the coefficient and an explicit logarithmic factor. -/
theorem typeII_mikawa_dyadic_saving_le (D J : ℕ) (hD : 0 < D) (hJ : 0 < J)
    {X M₁ M₂ : ℝ} (hX : 1 ≤ X) (hM₂ : 0 ≤ M₂)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (hw₀ : ∀ j < J, w j = 0)
    (hw₁ : (∑ j ∈ Icc 1 (2 * J), w j) ≤ M₁ * J)
    (hw₂ : (∑ j ∈ Icc 1 (2 * J), w j ^ 2) ≤ M₂ * J)
    {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X)
    (ha : IsCoprime a (q : ℤ)) (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let H := ⌊max 1 (X / ((D : ℝ) ^ 2 * J))⌋₊
    let t := 1 + Real.log (4 * X)
    let Q := 1 / (q : ℝ) + 1 / (D : ℝ) + (q : ℝ) / X
    (D : ℝ) * (∑ j ∈ Icc 1 (2 * J), w j *
      ∑ d ∈ Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1),
        G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤
      (64 * Real.pi * (Nat.log 2 H + 1 : ℕ)) *
        (M₁ * (D : ℝ) ^ 2 * J + 12 * X * Real.sqrt M₂ * t ^ 5 * Real.sqrt (Real.sqrt Q)) := by
  intro H t Q
  let S := Icc 1 (2 * J)
  let P := Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hmain : (D : ℝ) * (∑ j ∈ S, w j * D) ≤ M₁ * (D : ℝ) ^ 2 * J := by
    rw [← sum_mul]
    calc
      _ ≤ (D : ℝ) * (M₁ * J * D) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw₁ hDr.le) hDr.le
      _ = _ := by ring
  have hC : 1 ≤ 64 * Real.pi * (Nat.log 2 H + 1 : ℕ) := by
    have hc : (1 : ℝ) ≤ (Nat.log 2 H + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    calc
      _ ≤ 64 * Real.pi * 1 := by linarith only [Real.pi_gt_three]
      _ ≤ _ := by gcongr
  have hdiag : 0 ≤ M₁ * (D : ℝ) ^ 2 * J := by
    exact (mul_nonneg hDr.le (sum_nonneg fun j _ => mul_nonneg (hw j) hDr.le)).trans hmain
  by_cases hsize : (D : ℝ) ^ 2 * J ≤ X
  rotate_left
  · have hP : P.card = D := by dsimp [P]; rw [Int.card_Ioc]; omega
    have htriv (j : ℕ) : w j *
        (∑ d ∈ P, G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤ w j * D := by
      by_cases hj₀ : j < J
      · simp [hw₀ j hj₀]
      have hjJ : (J : ℝ) ≤ j := by exact_mod_cast (le_of_not_gt hj₀)
      apply mul_le_mul_of_nonneg_left _ (hw j)
      calc
        _ ≤ ∑ _d ∈ P, (1 : ℝ) := by
          refine sum_le_sum fun d hd => (G_le _ _).trans ?_
          have hdD : (D : ℝ) ≤ d := by
            have hn := (mem_Ioc.mp hd).1
            exact_mod_cast (show (D : ℤ) ≤ d by omega)
          have hh : (D : ℝ) ^ 2 * J ≤ (d : ℝ) ^ 2 * j := by gcongr
          have hdp := hDr.trans_le hdD
          have hjp := hJr.trans_le hjJ
          exact (div_le_one (mul_pos (sq_pos_of_pos hdp) hjp)).mpr ((le_of_not_ge hsize).trans hh)
        _ = _ := by simp [hP]
    calc
      _ ≤ (D : ℝ) * ∑ j ∈ S, w j * D :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => htriv j) hDr.le
      _ ≤ M₁ * (D : ℝ) ^ 2 * J := hmain
      _ ≤ _ := by
        refine (le_mul_of_one_le_left hdiag hC).trans ?_
        apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
        exact le_add_of_nonneg_right (by positivity)
  let L := 1 + (D : ℝ)
  let T := 2 * D * (2 * J) * H
  let K := Real.sqrt (((T : ℝ) * (1 + Real.log T) ^ 16) *
    (L * ((T : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q))))
  have hY : 1 ≤ X / ((D : ℝ) ^ 2 * J) := (le_div_iff₀ (by positivity)).mpr (by simpa using hsize)
  have hH : 1 ≤ H := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ max 1 (X / ((D : ℝ) ^ 2 * J)) by
    rw [Nat.cast_one]
    exact le_max_left _ _)
  have hHcap : (H : ℝ) * ((D : ℝ) ^ 2 * J) ≤ X := by
    apply (le_div_iff₀ (by positivity)).mp
    have hfloor := Nat.floor_le (show 0 ≤ max 1 (X / ((D : ℝ) ^ 2 * J)) by positivity)
    simpa only [H, max_eq_right hY] using hfloor
  have hTD : (T : ℝ) ≤ 4 * X / D := by
    apply (le_div_iff₀ hDr).mpr
    dsimp [T]
    push_cast
    nlinarith only [hHcap]
  have hLp : 0 ≤ L := by dsimp [L]; positivity
  have hL : L ≤ 2 * (D : ℝ) := by dsimp [L]; linarith
  have hTp : 0 < (T : ℝ) := by dsimp [T]; positivity
  have hTr : (T : ℝ) ≤ 4 * X := hTD.trans (div_le_self (by positivity) hD₁)
  have hlogT : 1 + Real.log T ≤ t := add_le_add_right (Real.log_le_log hTp hTr) 1
  have hlogq : 1 + Real.log q ≤ t := add_le_add_right
    (Real.log_le_log hqr (hqX.trans (show X ≤ 4 * X by linarith))) 1
  have hDX : (D : ℝ) ≤ X / D := by
    apply (le_div_iff₀ hDr).mpr
    exact (by simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left hJ₁ (sq_nonneg (D : ℝ)) : (D : ℝ) * D ≤ (D : ℝ) ^ 2 * J).trans hsize
  have hTL : (T : ℝ) * L ≤ 8 * X := by
    calc
      _ ≤ (4 * X / D) * (2 * (D : ℝ)) := mul_le_mul hTD hL hLp (by positivity)
      _ = _ := by field_simp; ring
  have hbracket : ((T : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q)) ≤ 32 * X * t * Q := by
    have hqp : 0 ≤ 1 + Real.log (q : ℝ) := by linarith only [Real.log_natCast_nonneg q]
    have h32q : 32 * X / q ≤ 32 * X * t / q :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) ht) hqr.le
    have h8D : 8 * (D : ℝ) ≤ 8 * (X / D) :=
      mul_le_mul_of_nonneg_left hDX (by norm_num)
    calc
      _ ≤ (4 * X / D / q + 1) * (8 * D + q * t) :=
        mul_le_mul (add_le_add (div_le_div_of_nonneg_right hTD hqr.le) le_rfl)
          (add_le_add (show 4 * L ≤ 8 * D by linarith) (mul_le_mul_of_nonneg_left hlogq hqr.le))
          (by positivity) (by positivity)
      _ = 32 * X / q + 4 * X * t / D + 8 * D + q * t := by field_simp; ring
      _ ≤ 32 * X * t * Q := by
        have h8 : X / D ≤ X * t / D :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right hXp.le ht) hDr.le
        dsimp [Q]
        have htq : 0 ≤ (q : ℝ) * t := by positivity
        have htD : 0 ≤ X * t / D := by positivity
        have he : 32 * X * t * (1 / (q : ℝ) + 1 / (D : ℝ) + (q : ℝ) / X) =
            32 * X * t / q + 32 * (X * t / D) + 32 * ((q : ℝ) * t) := by field_simp
        rw [he, show 4 * X * t / D = 4 * (X * t / D) by ring]
        linarith only [h32q, h8D, h8, htq, htD]
  have hK : K ≤ 16 * X * t ^ 9 * Real.sqrt Q := by
    have hpow : (1 + Real.log (T : ℝ)) ^ 16 ≤ t ^ 16 :=
      pow_le_pow_left₀ (by linarith only [Real.log_natCast_nonneg T]) hlogT _
    have hpow' : t ^ 17 ≤ t ^ 18 := pow_le_pow_right₀ ht (by decide)
    have hs : K ^ 2 ≤ (16 * X * t ^ 9 * Real.sqrt Q) ^ 2 := by
      dsimp [K]
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hQ]
      calc
        _ = ((T : ℝ) * L) * (1 + Real.log T) ^ 16 *
            (((T : ℝ) / q + 1) * (4 * L + q * (1 + Real.log q))) := by ring
        _ ≤ (8 * X) * t ^ 16 * (32 * X * t * Q) := by
          apply mul_le_mul _ hbracket (by positivity) (by positivity)
          exact mul_le_mul hTL hpow (by positivity) (by positivity)
        _ = 256 * X ^ 2 * Q * t ^ 17 := by ring
        _ ≤ 256 * X ^ 2 * Q * t ^ 18 := mul_le_mul_of_nonneg_left hpow' (by positivity)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hs
  have hQsmall : 1 / (D : ℝ) ≤ Real.sqrt Q := by
    apply Real.le_sqrt_of_sq_le
    have htD : 1 / (D : ℝ) ≤ 1 := (div_le_one hDr).mpr hD₁
    calc
      _ ≤ 1 / (D : ℝ) := by
        rw [pow_two]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right htD (by positivity : 0 ≤ 1 / (D : ℝ))
      _ ≤ Q := by dsimp [Q]; linarith only [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ (q : ℝ) / X by positivity]
  have hdiag' : (2 * (J : ℝ)) * H * L ≤ 4 * X / D := by
    calc
      _ ≤ (2 * (J : ℝ)) * H * (2 * D) := by gcongr
      _ = 4 * ((H : ℝ) * ((D : ℝ) ^ 2 * J)) / D := by field_simp; ring
      _ ≤ _ := by gcongr
  have hbr : (2 * (J : ℝ)) * H * L + 2 * K ≤ 36 * X * t ^ 9 * Real.sqrt Q := by
    have hpow : 1 ≤ t ^ 9 := one_le_pow₀ ht
    have hterm : 4 * X / D ≤ 4 * X * t ^ 9 * Real.sqrt Q := by
      calc
        _ = 4 * X * (1 / (D : ℝ)) := by ring
        _ ≤ 4 * X * Real.sqrt Q := mul_le_mul_of_nonneg_left hQsmall (by positivity)
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow)
            (Real.sqrt_nonneg _)
    linarith only [hdiag', hK, hterm]
  have hmom : (H : ℝ) * (∑ j ∈ S, w j ^ 2) ≤ M₂ * X / (D : ℝ) ^ 2 := by
    calc
      _ ≤ (H : ℝ) * (M₂ * J) := mul_le_mul_of_nonneg_left hw₂ (Nat.cast_nonneg _)
      _ = M₂ * ((H : ℝ) * ((D : ℝ) ^ 2 * J)) / (D : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have hroot : (D : ℝ) * (2 * Real.sqrt
      (((H : ℝ) * ∑ j ∈ S, w j ^ 2) * ((2 * (J : ℝ)) * H * L + 2 * K))) ≤
      12 * X * Real.sqrt M₂ * t ^ 5 * Real.sqrt (Real.sqrt Q) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM₂, Real.sq_sqrt (Real.sqrt_nonneg _)]
    calc
      _ = ((D : ℝ) ^ 2 * 2 ^ 2) *
          (((H : ℝ) * ∑ j ∈ S, w j ^ 2) * ((2 * (J : ℝ)) * H * L + 2 * K)) := by ring
      _ ≤ (D : ℝ) ^ 2 * 2 ^ 2 * ((M₂ * X / (D : ℝ) ^ 2) * (36 * X * t ^ 9 * Real.sqrt Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hmom hbr (by positivity) (by positivity)) (by positivity)
      _ = 144 * X ^ 2 * M₂ * Real.sqrt Q * t ^ 9 := by field_simp; ring
      _ ≤ 144 * X ^ 2 * M₂ * Real.sqrt Q * t ^ 10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by positivity)
      _ = _ := by ring
  refine (typeII_mikawa_dyadic_kernel_le D J hD hJ hXp.le w hw hw₀ hq ha hα).trans ?_
  change (64 * Real.pi * D * (Nat.log 2 H + 1 : ℕ)) *
      (D * (∑ j ∈ S, w j) + 2 * Real.sqrt
        (((H : ℝ) * ∑ j ∈ S, w j ^ 2) * ((2 * (J : ℝ)) * H * L + 2 * K))) ≤ _
  have he : (64 * Real.pi * D * (Nat.log 2 H + 1 : ℕ)) =
      (64 * Real.pi * (Nat.log 2 H + 1 : ℕ)) * D := by ring
  rw [he, mul_assoc, mul_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  refine add_le_add ?_ hroot
  calc
    _ = (D : ℝ) * ∑ j ∈ S, w j * D := by rw [← sum_mul]; ring
    _ ≤ _ := hmain

end LeanLab.Teravainen2016.P06

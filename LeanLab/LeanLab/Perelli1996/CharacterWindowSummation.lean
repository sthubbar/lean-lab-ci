import LeanLab.Perelli1996.CharacterEdges784
import LeanLab.Perelli1996.Char1122
import LeanLab.Perelli1996.CharacterScales
import LeanLab.Perelli1996.CharacterSubdivision

/-!
The discrete mean square over good characters in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterWindowSummation
open Finset Real Filter Polynomial
open LeanLab.Perelli1996.Decomp88
open LeanLab.Perelli1996.Char1122
open LeanLab.PNTPort
open scoped ArithmeticFunction.vonMangoldt

open scoped Classical

set_option maxHeartbeats 600000 in
/-- Page 485 equation 25. Sum the interior dyadic estimates, account for
the ends of the truncated sum, and extend the length band by subdivision.
CONDITIONAL ON the dyadic interior bound. -/
theorem good_variance_eventually_of_dyadic_bound (c ε B : ℝ)
    (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3) (hB0 : 0 < B)
    (hdyadic :
      ∃ K T₀ : ℝ, 0 < K ∧ 5 ≤ T₀ ∧ ∀ N : ℝ, Real.exp 2 ≤ N →
        ∀ (q : ℕ) [NeZero q] (L a b M : ℕ),
          N ^ (99 / 100 : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ (c + 1) * N → (a : ℝ) ≤ N ^ 2 →
          T₀ ≤ min (a : ℝ) N / 2 → 12 * (c + 1) ≤ (L : ℝ) → 6 * (L : ℝ) ≤ a →
          (q : ℝ) ≤ a → (q : ℝ) ≤ ((a : ℝ) / (3 * L)) ^ 3 →
          (q : ℝ) * (6 * (a : ℝ) / L) ≤ (a : ℝ) ^ (5 / 6 - ε / 5) →
          a ≤ b → b ≤ 2 * a → b + L ≤ M →
          (∑ n ∈ Ico a b, (q : ℝ) / q.totient *
            ∑ χ : DirichletCharacter ℂ q, if goodCharacter B ε N χ then
              ‖Gallagher.win (fun k => (Λ k : ℂ) * χ (k : ZMod q) - (if χ = 1 then 1 else 0))
                M L (n + L)‖ ^ 2 else 0) ≤
            K * ((L : ℝ) ^ 2 * a * Real.log N ^ (-B) + (q : ℝ) * a * Real.log N ^ (4 : ℕ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N ^ (1 / 6 + ε / 3) ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ N ^ (1 / 2 : ℝ) →
      ∀ L : ℕ, (q : ℝ) * Q / 4 ≤ L → (L : ℝ) ≤ (q : ℝ) * Q / 2 →
        (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
          (if goodCharacter B ε N χ then
            (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
              ∑ m ∈ range (⌊c * N⌋₊ + 1 + L),
                ‖Gallagher.win (fun n => (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0))
                  (⌊c * N⌋₊ + 1) L m‖ ^ 2
          else 0) ≤ K * N * Real.log N ^ (-B) := by
  classical
  let J := c + 1
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hJ0 : 0 < J := by linarith
  obtain ⟨K, T₀, hK, hT₀, hblock⟩ := hdyadic
  let G := 2 + Real.log J
  have hG : 0 < G := by dsimp [G]; linarith [Real.log_nonneg hJ]
  let K₀ := 48 * G ^ 2 + 4 * K * J
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨Real.pi ^ 2 * K₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 2), eventually_ge_atTop J,
    CharacterScales.subdivided_lengths J ε hJ hε hε',
    (isLittleO_log_rpow_rpow_atTop (B + 2) (by norm_num : (0 : ℝ) < 1 / 100)).bound
      (by norm_num : (0 : ℝ) < 1),
    (isLittleO_log_rpow_rpow_atTop (B + 4) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (3 / c),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).eventually_ge_atTop (2 * T₀)]
    with N hN hJN hscales hedge herr hcut hheight Q hQlo q _ hqhalf L hLlo hLQ
  let D := ⌊N ^ (81 / 100 : ℝ) / 2⌋₊
  let M := ⌊c * N⌋₊ + 1
  let A := ⌈N ^ (99 / 100 : ℝ)⌉₊
  let R := Real.log N
  let P := (q : ℝ) / q.totient
  let S := N * R ^ (-B)
  let f (χ : DirichletCharacter ℂ q) (n : ℕ) := (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0)
  let w (χ : DirichletCharacter ℂ q) := if goodCharacter B ε N χ then P else 0
  let energy (l m : ℕ) := P * ∑ χ : DirichletCharacter ℂ q,
    if goodCharacter B ε N χ then ‖Gallagher.win (f χ) M l m‖ ^ 2 else 0
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hN
  have hN0 : 0 < N := by linarith
  have hR : 1 ≤ R := by
    have hh : 2 ≤ R := by simpa [R] using Real.log_le_log (Real.exp_pos 2) hN
    linarith
  have hR0 : 0 < R := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hw (χ : DirichletCharacter ℂ q) : 0 ≤ w χ := by
    dsimp [w]
    split_ifs <;> positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQ0 : 0 < Q := (Real.rpow_pos_of_pos hN0 _).trans_le hQlo
  obtain ⟨hD, hlength⟩ := hscales Q hQlo q (NeZero.pos q) hqhalf
  have hMlo : c * N ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    exact (Nat.lt_floor_add_one (c * N)).le
  have hMhi : (M : ℝ) ≤ J * N := by
    dsimp [M, J]
    push_cast
    nlinarith only [Nat.floor_le (show 0 ≤ c * N by positivity), hN1]
  have hM0 : (0 : ℝ) < M := (mul_pos hc hN0).trans_le hMlo
  have hAlo : N ^ (99 / 100 : ℝ) ≤ (A : ℝ) := Nat.le_ceil _
  have h99 : 1 ≤ N ^ (99 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hAhi : (A : ℝ) ≤ 2 * N ^ (99 / 100 : ℝ) := by
    dsimp [A]
    linarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le (99 / 100 : ℝ)), h99]
  have hA0 : 0 < A := by exact_mod_cast (show (0 : ℝ) < A by linarith)
  have hcut' : 3 * N ^ (99 / 100 : ℝ) ≤ c * N := by
    have h := (div_le_iff₀ hc).1 hcut
    calc
      _ ≤ (N ^ (1 / 100 : ℝ) * c) * N ^ (99 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = c * N := by
        rw [mul_comm _ c, mul_assoc, ← Real.rpow_add hN0]
        norm_num
  have hlogM : 1 + Real.log M ≤ G * R := by
    have hh := Real.log_le_log hM0 hMhi
    rw [Real.log_mul hJ0.ne' hN0.ne'] at hh
    change Real.log M ≤ Real.log J + R at hh
    have hlogJ := Real.log_nonneg hJ
    dsimp only [G]
    nlinarith only [hh, hR, le_mul_of_one_le_right hlogJ hR]
  have hedge' : N ^ (99 / 100 : ℝ) * R ^ (2 : ℕ) ≤ S := by
    have hpos : 0 ≤ Real.log N ^ (B + 2) := Real.rpow_nonneg hR0.le _
    simp only [Real.norm_eq_abs, abs_of_nonneg hpos,
      abs_of_nonneg (Real.rpow_nonneg hN0.le _), one_mul] at hedge
    dsimp [S]
    change N ^ (99 / 100 : ℝ) * (Real.log N) ^ (2 : ℕ) ≤ N * Real.log N ^ (-B)
    rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hR0 _),
      mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR0]
    calc
      _ ≤ N ^ (99 / 100 : ℝ) * N ^ (1 / 100 : ℝ) := by
        gcongr
        simpa only [R, Nat.cast_ofNat, add_comm (2 : ℝ) B] using hedge
      _ = N := by rw [← Real.rpow_add hN0]; norm_num
  have herr' : R ^ (B + 4) ≤ N ^ (1 / 4 : ℝ) := by
    simpa only [R, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR0.le _),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _), one_mul] using herr
  have hidentity (l : ℕ) :
      (∑ χ, w χ * ∑ m ∈ range (M + l), ‖Gallagher.win (f χ) M l m‖ ^ 2) =
        ∑ m ∈ range (M + l), energy l m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold energy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases hg : goodCharacter B ε N χ <;> simp [w, hg]
  have hshort (l : ℕ) (hl : ((q : ℝ) * Q / 4 ≤ l ∧ l < 2 * D) ∨ (D ≤ l ∧ l < 2 * D)) :
      (∑ χ, w χ * ∑ m ∈ range (M + l), ‖Gallagher.win (f χ) M l m‖ ^ 2) ≤ (K₀ * S) * (l : ℝ) ^ 2 := by
    obtain ⟨hql, hl12, hlhi, hlsq, hgeom⟩ := hlength l hl
    have hl99 : (l : ℝ) ≤ N ^ (99 / 100 : ℝ) := hlhi.trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hAMR : (A : ℝ) + l ≤ M := by linarith only [hAhi, hl99, hcut'.trans hMlo]
    have hAM : A + l ≤ M := by exact_mod_cast hAMR
    have hlM : l ≤ M := by omega
    have hAM' : A ≤ M - l := by omega
    have hl0 : (0 : ℝ) < l := by linarith
    have hqlR : (q : ℝ) ≤ l := by exact_mod_cast hql
    have hcount : (A : ℝ) + 2 * l ≤ 4 * N ^ (99 / 100 : ℝ) := by linarith
    have hlogM0 : 0 ≤ 1 + Real.log M := by
      have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast (NeZero.pos q).trans_le (hql.trans hlM)
      linarith [Real.log_nonneg hm1]
    let E := 12 * (l : ℝ) ^ 2 * (G * R) ^ 2
    have hpoint (m : ℕ) : energy l m ≤ E := by
      have h := CharacterEdges784.centered_character_window_energy_le M l m q (hql.trans hlM)
        (goodCharacter B ε N)
      refine h.trans ?_
      have hscale : 6 * ((q : ℝ) + l) * l ≤ 12 * (l : ℝ) ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hqlR hl0.le]
      dsimp [E]
      exact mul_le_mul hscale (pow_le_pow_left₀ hlogM0 hlogM 2) (by positivity) (by positivity)
    have hsum (r t : ℕ) : ∑ m ∈ range r, energy l (t + m) ≤ (r : ℝ) * E := by
      calc
        _ ≤ ∑ _m ∈ range r, E := Finset.sum_le_sum fun m _ => hpoint (t + m)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hends :
        (∑ m ∈ range (A + l), energy l m) + (∑ m ∈ range l, energy l (M + m)) ≤
          48 * G ^ 2 * (l : ℝ) ^ 2 * S := by
      have hfirst : (∑ m ∈ range (A + l), energy l m) ≤ ((A : ℝ) + l) * E := by
        simpa only [zero_add, Nat.cast_add] using hsum (A + l) 0
      calc
        _ ≤ ((A : ℝ) + l) * E + (l : ℝ) * E := add_le_add hfirst (hsum l M)
        _ = ((A : ℝ) + 2 * l) * E := by ring
        _ ≤ (4 * N ^ (99 / 100 : ℝ)) * E := mul_le_mul_of_nonneg_right hcount (by dsimp [E]; positivity)
        _ = (48 * G ^ 2 * (l : ℝ) ^ 2) * (N ^ (99 / 100 : ℝ) * R ^ (2 : ℕ)) := by dsimp [E]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hedge' (by positivity)
    have herror : (q : ℝ) * R ^ (4 : ℕ) ≤ (l : ℝ) ^ 2 * R ^ (-B) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hR0 _),
        mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR0, show (↑(4 : ℕ) : ℝ) + B = B + 4 by ring]
      exact (mul_le_mul_of_nonneg_left herr' hq0.le).trans hlsq
    let K₁ := 2 * K * (l : ℝ) ^ 2 * R ^ (-B)
    have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
    have hpart (a b : ℕ) (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ M - l) (hba : b ≤ 2 * a) :
        (∑ n ∈ Ico a b, energy l (l + n)) ≤ K₁ * a := by
      have haR : (A : ℝ) ≤ a := by exact_mod_cast ha
      have hax := hAlo.trans haR
      have haM : (a : ℝ) ≤ M := by exact_mod_cast (show a ≤ M by omega)
      have haJ := haM.trans hMhi
      have ha2 : (a : ℝ) ≤ N ^ 2 :=
        haJ.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hJN hN0.le)
      have hNN : N ^ (99 / 100 : ℝ) ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le hN1 (show (99 / 100 : ℝ) ≤ 1 by norm_num)
      have hTa : T₀ ≤ min (a : ℝ) N / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [mul_comm T₀ 2]
        exact le_min (hheight.trans hax) (hheight.trans hNN)
      have hqa : (q : ℝ) ≤ a := hqhalf.trans
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hax)
      obtain ⟨hl6, hqc, hcrit⟩ := hgeom a hax haJ
      have hbM : b + l ≤ M := by omega
      have hh := hblock N hN q l a b M hax haJ ha2 hTa hl12 hl6 hqa hqc hcrit hab hba hbM
      simp only [energy, f, P, Nat.add_comm l]
      refine hh.trans ?_
      have hh' := mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg (α := ℝ) a)
      dsimp only [K₁, R] at *
      nlinarith only [mul_le_mul_of_nonneg_left hh' hK.le]
    have hint :
        (∑ m ∈ Ico (A + l) M, energy l m) ≤ 4 * K * J * (l : ℝ) ^ 2 * S := by
      have heq := Finset.sum_Ico_add (energy l) A (M - l) l
      rw [Nat.sub_add_cancel hlM] at heq
      rw [← heq]
      have hh := CharacterSubdivision.sum_Ico_le_of_dyadic _ K₁ hK₁ A (M - l) hA0 hpart
        A (M - l) le_rfl hAM' le_rfl
      refine hh.trans ?_
      have hMsub : ((M - l : ℕ) : ℝ) ≤ J * N := by
        exact (Nat.cast_le.mpr (Nat.sub_le M l)).trans hMhi
      calc
        _ ≤ K₁ * (2 * (J * N)) := mul_le_mul_of_nonneg_left
          (by linarith [Nat.cast_nonneg (α := ℝ) A]) hK₁
        _ = _ := by dsimp [K₁, S]; ring
    rw [hidentity, Finset.sum_range_add, ← Finset.sum_range_add_sum_Ico _ hAM]
    dsimp only [K₀]
    nlinarith only [hends, hint]
  have hfull :
      (∑ χ, w χ * ∑ m ∈ range (M + L), ‖Gallagher.win (f χ) M L m‖ ^ 2) ≤ (K₀ * S) * (L : ℝ) ^ 2 := by
    by_cases ht : L < 2 * D
    · exact hshort L (Or.inl ⟨hLlo, ht⟩)
    · exact CharacterSubdivision.weighted_window_square_sum_le_of_band
        (ι := DirichletCharacter ℂ q) f w hw M D hD
        (K₀ * S) (fun l hDl hlD => hshort l (Or.inr ⟨hDl, hlD⟩)) L (by omega)
  let E := 4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hsq : E * (L : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    have hsqQ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hLQ 2
    calc
      _ ≤ E * (((q : ℝ) * Q) / 2) ^ 2 := mul_le_mul_of_nonneg_left hsqQ hE0
      _ = _ := by dsimp [E]; field_simp; ring
  change P * (∑ χ, if goodCharacter B ε N χ then E *
    ∑ m ∈ range (M + L), ‖Gallagher.win (f χ) M L m‖ ^ 2 else 0) ≤ Real.pi ^ 2 * K₀ * N * R ^ (-B)
  have heq :
      P * (∑ χ, if goodCharacter B ε N χ then E *
        ∑ m ∈ range (M + L), ‖Gallagher.win (f χ) M L m‖ ^ 2 else 0) =
        E * ∑ χ, w χ * ∑ m ∈ range (M + L), ‖Gallagher.win (f χ) M L m‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    by_cases hg : goodCharacter B ε N χ <;> simp [w, hg, mul_left_comm]
  rw [heq]
  calc
    _ ≤ E * ((K₀ * S) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hfull hE0
    _ = (K₀ * S) * (E * (L : ℝ) ^ 2) := by ring
    _ ≤ K₀ * S * Real.pi ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by dsimp [S]; ring

/-- Pages 480, 483 and 485. The normalized window estimate at an
arbitrary eligible length applies to the Gallagher length at the
square root Farey order. CONDITIONAL ON the normalized window estimate. -/
theorem farey_variance_of_window_variance (F : ℤ[X]) (hF : Admissible F)
    (c ε B K : ℝ) (hε : 0 < ε) (hB : 0 < B) (hK : 0 < K)
    (hvariance : ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N ^ (1 / 6 + ε / 3) ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ N ^ (1 / 2 : ℝ) →
      ∀ L : ℕ, (q : ℝ) * Q / 4 ≤ L → (L : ℝ) ≤ (q : ℝ) * Q / 2 →
        (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
          (if goodCharacter B ε N χ then
            (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
              ∑ m ∈ range (⌊c * N⌋₊ + 1 + L),
                ‖Gallagher.win (fun n => (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0))
                  (⌊c * N⌋₊ + 1) L m‖ ^ 2
          else 0) ≤ K * N * Real.log N ^ (-B)) :
    ∃ K' N₀ : ℝ, 0 < K' ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ fareyOrder F N H B →
        (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
          (if goodCharacter B ε N χ then
            (4 * Real.pi ^ 2 / ((q : ℝ) * fareyOrder F N H B) ^ 2) *
              ∑ m ∈ range (⌊c * N⌋₊ + 1 + ⌊(q : ℝ) * fareyOrder F N H B / 2⌋₊),
                ‖Gallagher.win (fun n => (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0)) (⌊c * N⌋₊ + 1)
                  ⌊(q : ℝ) * fareyOrder F N H B / 2⌋₊ m‖ ^ 2
          else 0) ≤ K' * N * Real.log N ^ (-B) := by
  have hgeometry := CharacterScales.farey_order_between_powers F hF hε hB
  have hfour := (tendsto_rpow_atTop (show 0 < 1 / 6 + ε / 3 by positivity)).eventually_ge_atTop
    (4 : ℝ)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hvariance.and (hgeometry.and hfour))
  refine ⟨K, max 3 N₁, hK, le_max_left _ _, ?_⟩
  intro N H hN hHlo hHhi q _ hq
  obtain ⟨hbound, hgeometry, hfour⟩ := hN₁ N ((le_max_right _ _).trans hN)
  obtain ⟨_, hQlo, hQhi⟩ := hgeometry H hHlo hHhi
  let Q := fareyOrder F N H B
  let L := ⌊(q : ℝ) * Q / 2⌋₊
  have hQ4 : 4 ≤ Q := hfour.trans hQlo
  have hQ0 : 0 < Q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqQ : 4 ≤ (q : ℝ) * Q := hQ4.trans (le_mul_of_one_le_left hQ0.le hq₁)
  have hLlo : (q : ℝ) * Q / 4 ≤ (L : ℝ) := by
    have hh := Nat.lt_floor_add_one ((q : ℝ) * Q / 2)
    change (q : ℝ) * Q / 2 < (L : ℝ) + 1 at hh
    linarith only [hh, hqQ]
  have hLhi : (L : ℝ) ≤ (q : ℝ) * Q / 2 := Nat.floor_le (by positivity)
  exact hbound Q hQlo q (hq.trans hQhi) L hLlo hLhi

end LeanLab.Perelli1996.CharacterWindowSummation

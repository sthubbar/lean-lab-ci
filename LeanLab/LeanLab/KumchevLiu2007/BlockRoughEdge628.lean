/-
The upper edge of the square window in Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.Task628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology

/-- Page 15 Lemma 3.4 parameter margin, derived block step. The lower
block length eventually exceeds square root Y. Its power gap is seven
seventy seconds plus three quarters of epsilon. -/
theorem block_root_eventually (B ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        Real.sqrt (windowY X ε) ≤ H := by
  have hd : 0 < 7 / 72 + 3 * ε / 4 := by linarith
  have ht := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound one_pos
  obtain ⟨X0, ht⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 3 X0, le_max_left _ _, ?_⟩
  intro X H hX hH
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h := ht X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have he : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  refine le_trans ?_ hH
  rw [hroot, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), he]
  calc X ^ (7 / 24 + ε / 4) * Real.log X ^ (4 * B) ≤
      X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 + 3 * ε / 4) := by gcongr
    _ = X ^ (7 / 18 + ε) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

end LeanLab.KumchevLiu2007.Task628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 11 Lemma 3.4. Reuse the square count from Split1122KLLemma34M1
on the independent side of the BlockInputs628 import. -/
private theorem card_short_squares_le (S : Finset ℕ) (Y t H : ℝ) (hY : 0 < Y)
    (ht : Y / 4 ≤ t) (hH : 0 ≤ H) :
    (((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)).card : ℕ) : ℝ) ≤
      H / Real.sqrt Y + 1 := by
  have ht0 : 0 < t := by linarith
  have hsub : S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) ⊆
      Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + H)⌋₊ := by
    intro m hm
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlt : Real.sqrt t < m := by
      have := Real.sqrt_lt_sqrt ht0.le h1
      rwa [Real.sqrt_sq hm0] at this
    have hle : (m : ℝ) ≤ Real.sqrt (t + H) := Real.le_sqrt_of_sq_le h2
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · have := Nat.floor_le (Real.sqrt_nonneg t)
      exact_mod_cast (lt_of_le_of_lt this hlt)
    · exact Nat.le_floor hle
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hmono : ⌊Real.sqrt t⌋₊ ≤ ⌊Real.sqrt (t + H)⌋₊ :=
    Nat.floor_le_floor (Real.sqrt_le_sqrt (by linarith))
  have hcast : (((⌊Real.sqrt (t + H)⌋₊ - ⌊Real.sqrt t⌋₊ : ℕ)) : ℝ) ≤
      Real.sqrt (t + H) - Real.sqrt t + 1 := by
    rw [Nat.cast_sub hmono]
    have a1 := Nat.floor_le (Real.sqrt_nonneg (t + H))
    have a2 := Nat.lt_floor_add_one (Real.sqrt t)
    linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsY : Real.sqrt Y ≤ 2 * Real.sqrt t := by
    have : Real.sqrt Y = 2 * Real.sqrt (Y / 4) := by
      rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [this]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num)
  have hdiff : Real.sqrt (t + H) - Real.sqrt t ≤ H / Real.sqrt Y := by
    have hsY0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
    have hsH : Real.sqrt t ≤ Real.sqrt (t + H) := Real.sqrt_le_sqrt (by linarith)
    have hprod : (Real.sqrt (t + H) - Real.sqrt t) * (Real.sqrt (t + H) + Real.sqrt t) = H := by
      have e1 := Real.sq_sqrt (show (0:ℝ) ≤ t + H by linarith)
      have e2 := Real.sq_sqrt ht0.le
      nlinarith
    rw [le_div_iff₀ hsY0]
    have hd0 : 0 ≤ Real.sqrt (t + H) - Real.sqrt t := by linarith
    calc (Real.sqrt (t + H) - Real.sqrt t) * Real.sqrt Y
        ≤ (Real.sqrt (t + H) - Real.sqrt t) * (Real.sqrt (t + H) + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (by linarith) hd0
      _ = H := hprod
  have : ((S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)).card : ℝ) ≤
      (((⌊Real.sqrt (t + H)⌋₊ - ⌊Real.sqrt t⌋₊ : ℕ)) : ℝ) := by exact_mod_cast hcard
  linarith

/-- P0088 page 15. The edge length and the fourth logarithmic power absorb
the cancellation free bound with the retained cutoff margin. -/
private theorem tail_arith (H Y L A B : ℝ) (hY : 0 < Y) (hsY : Real.sqrt Y ≤ H)
    (hHP : H * (L ^ B) ^ 4 ≤ Y) (hL1 : 1 ≤ L) (hBA : A / 4 ≤ B) :
    (Y - (Y - 2 * H)) * (H / Real.sqrt Y + 1) ^ 2 ≤ 8 * H ^ 2 / L ^ A := by
  have hs0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hH0 : 0 < H := lt_of_lt_of_le hs0 hsY
  have hL0 : 0 ≤ L := by linarith
  have hone : 1 ≤ H / Real.sqrt Y := by rw [le_div_iff₀ hs0]; linarith
  have hb : H / Real.sqrt Y + 1 ≤ 2 * (H / Real.sqrt Y) := by linarith
  have hsq : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hY.le
  have hP4 : (L ^ B) ^ 4 = L ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
  have hLA : L ^ A ≤ (L ^ B) ^ 4 := by
    rw [hP4]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLA0 : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) A
  have step1 : (Y - (Y - 2 * H)) * (H / Real.sqrt Y + 1) ^ 2 ≤ 8 * H ^ 3 / Y := by
    have : (H / Real.sqrt Y + 1) ^ 2 ≤ (2 * (H / Real.sqrt Y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    have e : (Y - (Y - 2 * H)) * (2 * (H / Real.sqrt Y)) ^ 2 = 8 * H ^ 3 / Y := by
      have h4 : (2 * (H / Real.sqrt Y)) ^ 2 = 4 * H ^ 2 / Y := by
        rw [mul_pow, div_pow, hsq]; ring
      rw [h4]; field_simp; ring
    calc (Y - (Y - 2 * H)) * (H / Real.sqrt Y + 1) ^ 2
        ≤ (Y - (Y - 2 * H)) * (2 * (H / Real.sqrt Y)) ^ 2 :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 8 * H ^ 3 / Y := e
  have step2 : 8 * H ^ 3 / Y ≤ 8 * H ^ 2 / L ^ A := by
    rw [div_le_div_iff₀ hY hLA0]
    have : H * L ^ A ≤ Y := (mul_le_mul_of_nonneg_left hLA hH0.le).trans hHP
    nlinarith [sq_nonneg H]
  exact step1.trans step2

/-- P0088 pages 11 and 15, display 52. The upper interval of length H
uses only the term count and a uniform bound for the coefficients. -/
theorem square_upper_edge (S : Finset ℕ) (c : ℕ → ℂ) {Y H L A B K : ℝ}
    (hY : 0 < Y) (hroot : Real.sqrt Y ≤ H) (hH2 : H ≤ Y / 2)
    (hsmall : H * (L ^ B) ^ 4 ≤ Y) (hL : 1 ≤ L) (hBA : A / 4 ≤ B)
    (hK : 0 ≤ K) (hc : ∀ m ∈ S, ‖c m‖ ≤ K) :
    (∫ t in Y - H..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      4 * K ^ 2 * H ^ 2 / L ^ A := by
  have hH : 0 ≤ H := (Real.sqrt_nonneg _).trans hroot
  have hi := short_sum_sq_intervalIntegrable S c H (Y - H) Y
  have h := intervalIntegral.integral_mono_on (show Y - H ≤ Y by linarith) hi
    (intervalIntegrable_const (c := ((H / Real.sqrt Y + 1) * K) ^ 2))
    (fun t ht => by
      have ht' : Y / 4 ≤ t := by linarith [ht.1]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le_of_le _ fun m hm => hc m (Finset.mem_filter.mp hm).1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_short_squares_le S Y t H hY ht' hH) hK)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans ?_
  have htail := tail_arith H Y L A B hY hroot hsmall hL hBA
  have hscaled := mul_le_mul_of_nonneg_left htail (sq_nonneg K)
  have hscaled' : 2 * ((Y - (Y - H)) * ((H / Real.sqrt Y + 1) * K) ^ 2) ≤
      2 * (4 * K ^ 2 * H ^ 2 / L ^ A) := by
    convert hscaled using 1 <;> ring
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hscaled'

/-- P0088 page 15 display 52, upper edge parameters.
The block upper bound gives both H at most Y / 2 and H times P to the
fourth at most Y once B is at least one and log X is at least two. -/
theorem upper_edge_parameters {X Y H B : ℝ} (hX : Real.exp 2 ≤ X) (hY : 0 ≤ Y)
    (hB : 1 ≤ B) (hhi : H ≤ Y * (Real.log X ^ B) ^ (-4 : ℤ)) :
    1 ≤ Real.log X ∧ H ≤ Y / 2 ∧ H * (Real.log X ^ B) ^ 4 ≤ Y := by
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  have hL : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr hX
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP : 2 ≤ Real.log X ^ B := hL.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL1 hB)
  have hP4 : 2 ≤ (Real.log X ^ B) ^ (4 : ℕ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4
    norm_num at h
    linarith
  have hp : 0 < (Real.log X ^ B) ^ (4 : ℕ) := by linarith
  have hh : H ≤ Y / (Real.log X ^ B) ^ (4 : ℕ) := by
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hhi
  exact ⟨hL1, hh.trans (div_le_div_of_nonneg_left hY (by norm_num) hP4),
    (le_div_iff₀ hp).mp hh⟩

/-- P0088 pages 11 and 15, display 52. Join an interior estimate to the
upper edge. The coefficient bound costs four times its square. -/
theorem square_energy_with_upper_edge (S : Finset ℕ) (c : ℕ → ℂ)
    {a Y H L A B K C : ℝ} (hY : 0 < Y) (hroot : Real.sqrt Y ≤ H)
    (hH2 : H ≤ Y / 2) (hsmall : H * (L ^ B) ^ 4 ≤ Y) (hL : 1 ≤ L) (hBA : A / 4 ≤ B)
    (hK : 0 ≤ K) (hc : ∀ m ∈ S, ‖c m‖ ≤ K)
    (hcore : (∫ t in a..(Y - H),
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      C * H ^ 2 / L ^ A) :
    (∫ t in a..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      (C + 4 * K ^ 2) * H ^ 2 / L ^ A := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (short_sum_sq_intervalIntegrable S c H a (Y - H))
    (short_sum_sq_intervalIntegrable S c H (Y - H) Y)]
  calc
    _ ≤ C * H ^ 2 / L ^ A + 4 * K ^ 2 * H ^ 2 / L ^ A :=
      add_le_add hcore (square_upper_edge S c hY hroot hH2 hsmall hL hBA hK hc)
    _ = _ := by ring

#print axioms card_short_squares_le
#print axioms tail_arith

end LeanLab.KumchevLiu2007.BlockSplit628

import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves
import LeanLab.Halupczok2012.ShortSWPPS1985

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
The fixed window power permits a direct use of the progression estimate.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Recut914

open Task556a Finset
open LeanLab.Halupczok2012
open LeanLab.Halupczok2012.ShortSiegelWalfisz
open scoped Classical

/-- LEAF: HARD. CITED. A. Perelli, J. Pintz and S. Salerno,
Bombieri's theorem in short intervals. II. Inventiones Mathematicae 79,
1985, pages 1 to 9. Theorem on page 2 with display 1.1 on page 1.
https://doi.org/10.1007/BF01388653
Re-cut q12 2027-01-01: the one cited copy now lives in
PrimeShortIntervalCharacter_Leaves as `Task556a.psc_leaf_pps1985`. -/
theorem pps1985 : PPS1985Printed :=
  LeanLab.KumchevLiu2007.Task556a.psc_leaf_pps1985

/-- LEAF: EASY. P0088 pages 5 and 15, interval conventions.
Translate both endpoints by the same small amount to retain every integer
in the half open subinterval and preserve its length. -/
theorem shifted_window_interval (X Y u v : ℝ) (hX : 6 ≤ X) (hY : 4 * Y ≤ X)
    (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    ∃ z : ℝ, X / 2 < z ∧ z ≤ X ∧
      (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
        kRange z (v - u) := by
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := hu0.trans huv
  let δ := min (u + 1 - (⌈u⌉₊ : ℝ)) (v + 1 - (⌈v⌉₊ : ℝ)) / 2
  have hδ0 : 0 < δ := by
    exact half_pos (lt_min (sub_pos.mpr (Nat.ceil_lt_add_one hu0))
      (sub_pos.mpr (Nat.ceil_lt_add_one hv0)))
  have hδu : δ < u + 1 - (⌈u⌉₊ : ℝ) := by
    dsimp only [δ] at hδ0 ⊢
    linarith [min_le_left (u + 1 - (⌈u⌉₊ : ℝ)) (v + 1 - (⌈v⌉₊ : ℝ))]
  have hδv : δ < v + 1 - (⌈v⌉₊ : ℝ) := by
    dsimp only [δ] at hδ0 ⊢
    linarith [min_le_right (u + 1 - (⌈u⌉₊ : ℝ)) (v + 1 - (⌈v⌉₊ : ℝ))]
  have hδ1 : δ ≤ 1 := by linarith [Nat.le_ceil u]
  refine ⟨u - δ, by linarith, by linarith, ?_⟩
  have hcut (t : ℝ) (ht : δ < t + 1 - (⌈t⌉₊ : ℝ)) (m : ℕ) :
      t - δ < (m : ℝ) ↔ t ≤ (m : ℝ) := by
    constructor
    · intro hm
      by_contra! hmt
      have hceil := Nat.lt_ceil.mpr hmt
      have hsucc : ((m + 1 : ℕ) : ℝ) ≤ (⌈t⌉₊ : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hceil)
      push_cast at hsucc
      linarith
    · intro hm
      linarith
  have hright (m : ℕ) : (m : ℝ) ≤ v - δ ↔ (m : ℝ) < v := by
    simpa only [not_lt, not_le] using not_congr (hcut v hδv m)
  have hend : u - δ + (v - u) = v - δ := by ring
  rw [Task556d.primeWindow_eq_Ico]
  ext m
  simp only [mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, kRange, hend, mem_Icc,
    zero_le, true_and, hcut u hδu m, hright m]
  constructor
  · rintro ⟨_, hmu, hmv⟩
    have hmz := (hright m).mpr hmv
    exact ⟨by exact_mod_cast hmz.trans (Nat.le_ceil (v - δ)), hmu, hmv⟩
  · rintro ⟨_, hmu, hmv⟩
    exact ⟨⟨hu.trans hmu, hmv.trans_le hv⟩, hmu, hmv⟩

/-- LEAF: EASY. P0088 page 15, from the progression errors in PPS1985
page 1 display 1.1 to the nonprincipal character estimate.
The norm costs at most one copy of the bound per residue class. -/
theorem character_norm_le_of_progressions {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {z h E : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hE : 0 ≤ E)
    (hAP : ∀ a : ℤ, Int.gcd a q = 1 → ppsTerm z h q a ≤ E) :
    ‖∑ n ∈ kRange z h, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n‖ ≤
      (q : ℝ) * E := by
  rw [Split398aMajorLeaves.kRange_eq_floor_Ioc hz hh]
  have hid := character_interval_eq_sum_pps_errors χ (z := z) hh
  rw [Split398aMajor.deltaChi, ite_eq_right hχ, zero_mul, sub_zero] at hid
  rw [hid]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, E := by
      apply sum_le_sum
      intro a _
      by_cases ha : IsUnit a
      · have hacop : a.val.Coprime q :=
          (ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)
        have hgc : Int.gcd (a.val : ℤ) q = 1 := by exact hacop
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one a)).trans (hAP _ hgc)
      · rw [MulChar.map_nonunit χ ha, zero_mul, norm_zero]
        exact hE
    _ = (q : ℝ) * E := by rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]

/-- CONDITIONAL on the cited PPS1985 theorem in `pps1985`.
P0088 page 15. Work at the fixed window exponent and spend one log power
of size B on the finite sum over the residue classes. -/
theorem psc_leaf_siegel_walfisz_short (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 7 / 12 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  obtain ⟨C, hC, hPPS⟩ := pps1985_one_progression pps1985 hθ hθ1
    (by positivity : 0 < 6 * B)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hPPS
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp
    (psc_eventually_logpow_le (1 / 40) B 1 (by norm_num))
  obtain ⟨W, hW, hwindow⟩ := psc_window_facts B ε hB hε hε1
  refine ⟨C, max W (max T Q), hC, (by norm_num : (2 : ℝ) ≤ 6).trans
    (hW.trans (le_max_left _ _)), ?_⟩
  intro X hX q hq hqB χ hχ u v hu huv hv
  obtain ⟨hXW, hXTQ⟩ := max_le_iff.mp hX
  obtain ⟨hXT, hXQ⟩ := max_le_iff.mp hXTQ
  obtain ⟨hY, hY4, hL, -, -⟩ := hwindow X hXW
  have hX6 := hW.trans hXW
  have hLp : 0 < Real.log X := zero_lt_one.trans_le hL
  have hqX : (q : ℝ) ≤ X ^ (1 / 40 : ℝ) := hqB.trans (by simpa using hQ X hXQ)
  have hlen : v - u ≤ X ^ θ := by
    change v - u ≤ windowY X ε
    linarith
  obtain ⟨z, hz, hzX, hinterval⟩ :=
    shifted_window_interval X (windowY X ε) u v hX6 hY4 hu huv hv
  let : NeZero q := ⟨by omega⟩
  have hAP (a : ℤ) (ha : Int.gcd a q = 1) :
      ppsTerm z (v - u) q a ≤ C * windowY X ε * Real.log X ^ (-(6 * B)) :=
    hT X hXT q hq hqX a ha z hz hzX (v - u) (sub_nonneg.mpr huv) hlen
  have hE : 0 ≤ C * windowY X ε * Real.log X ^ (-(6 * B)) :=
    mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hY)) (Real.rpow_nonneg hLp.le _)
  have hnorm := character_norm_le_of_progressions χ hχ (by linarith : 0 ≤ z)
    (sub_nonneg.mpr huv) hE hAP
  have hlog : (Real.log X ^ B) ^ (-5 : ℤ) = Real.log X ^ (-(5 * B)) := by
    rw [← Real.rpow_mul_intCast hLp.le, show B * ((-5 : ℤ) : ℝ) = -(5 * B) by norm_num; ring]
  rw [hinterval]
  calc
    _ ≤ (q : ℝ) * (C * windowY X ε * Real.log X ^ (-(6 * B))) := hnorm
    _ ≤ Real.log X ^ B * (C * windowY X ε * Real.log X ^ (-(6 * B))) :=
      mul_le_mul_of_nonneg_right hqB hE
    _ = C * windowY X ε * (Real.log X ^ B * Real.log X ^ (-(6 * B))) := by ring
    _ = _ := by rw [hlog, ← Real.rpow_add hLp, show B + -(6 * B) = -(5 * B) by ring]

end LeanLab.KumchevLiu2007.Recut914

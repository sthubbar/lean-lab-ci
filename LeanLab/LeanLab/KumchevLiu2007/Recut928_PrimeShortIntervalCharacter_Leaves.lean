import LeanLab.KumchevLiu2007.Recut914_PrimeShortIntervalCharacter_Leaves

/-!
P0088 pages 5 and 15. Apply the maximal progression estimate at modulus one.
A common translation of the endpoints retains every integer and preserves
the real length. Counting integers in place of real length costs at most one.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Recut928

open Filter Finset Task556a
open LeanLab.Halupczok2012
open LeanLab.Halupczok2012.ShortSiegelWalfisz
open scoped Classical

/-- LEAF: HARD. CONDITIONAL on the existing cited PPS1985 theorem.
A. Perelli, J. Pintz and S. Salerno, Bombieri's theorem in short intervals. II.
Inventiones Mathematicae 79, 1985, pages 1 to 9. Theorem on page 2 and display
1.1 on page 1, restricted to modulus one.
https://doi.org/10.1007/BF01388653 -/
theorem pps1985_mod_one {θ A : ℝ} (hθ : 7 / 12 < θ) (hθ1 : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, ∀ z : ℝ, X / 2 < z → z ≤ X →
      ∀ h : ℝ, 0 ≤ h → h ≤ X ^ θ →
        ppsTerm z h 1 0 ≤ C * X ^ θ * Real.log X ^ (-A) := by
  obtain ⟨C, hC, hbound⟩ := pps1985_one_progression Recut914.pps1985 hθ hθ1.le hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbound] with X hX hP z hz hzX h hh hhX
  have hmod : (↑(1 : ℕ) : ℝ) ≤ X ^ (1 / 40 : ℝ) := by
    simpa using Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1 / 40)
  exact hP 1 le_rfl hmod 0 (by decide) z hz hzX h hh hhX

/-- LEAF: EASY. P0088 page 5 hypothesis A1.2 and page 15 Section 4.
The half-open window sum of von Mangoldt weights is a modulus one progression
sum on an interval of the same length with translated endpoints. -/
theorem window_sum_eq_mod_one_progression {X Y u v : ℝ}
    (hX : 6 ≤ X) (hY : 4 * Y ≤ X)
    (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    ∃ z : ℝ, X / 2 < z ∧ z ≤ X ∧
      (∑ n ∈ (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v),
        (ArithmeticFunction.vonMangoldt n : ℝ)) = psiAP (z + (v - u)) 1 0 - psiAP z 1 0 := by
  obtain ⟨z, hz, hzX, hset⟩ := Recut914.shifted_window_interval X Y u v hX hY hu huv hv
  refine ⟨z, hz, hzX, ?_⟩
  have hz0 : 0 ≤ z := by linarith
  have hh := sub_nonneg.mpr huv
  rw [hset, Split398aMajorLeaves.kRange_eq_floor_Ioc hz0 hh,
    Resplit398c.psiAP_add_sub (z := z) hh 1 0]
  simp only [Nat.cast_one, Int.modEq_one, Finset.filter_true]

/-- LEAF: EASY. P0088 page 5 hypothesis A1.2 and PPS1985 page 1 display 1.1.
For the half-open subinterval, its integer count differs from its real length
by at most one. -/
theorem window_count_error_le_one {X Y u v : ℝ}
    (hstart : 0 ≤ X - Y) (hu : X - Y ≤ u) (huv : u ≤ v) (hv : v ≤ X) :
    |(((primeWindow X Y).filter
        (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v)).card : ℝ) - (v - u)| ≤ 1 := by
  have hinterval :
      (primeWindow X Y).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) =
        Ico ⌈u⌉₊ ⌈v⌉₊ := by
    rw [Task556d.primeWindow_eq_Ico]
    ext n
    simp only [mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    exact ⟨And.right, fun h => ⟨⟨hu.trans h.1, h.2.trans_le hv⟩, h⟩⟩
  rw [hinterval, Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono huv)]
  apply abs_le.mpr
  have hu0 := hstart.trans hu
  constructor
  · linarith [Nat.ceil_lt_add_one hu0, Nat.le_ceil v]
  · linarith [Nat.ceil_lt_add_one (hu0.trans huv), Nat.le_ceil u]

/-- CONDITIONAL on the cited PPS1985 theorem in the modulus one leaf.
P0088 page 15. Exact Huxley leaf assembled at the fixed window exponent. -/
theorem psc_leaf_huxley_short (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  let θ : ℝ := 7 / 12 + ε / 2
  have hθ : 7 / 12 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  obtain ⟨C, hC, hPPS⟩ := pps1985_mod_one hθ hθ1 (by positivity : 0 < 5 * B)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hPPS
  obtain ⟨W, hW, hwindow⟩ := psc_window_facts B ε hB hε hε1
  refine ⟨C + 1, max W T, by positivity, by linarith [le_max_left W T], ?_⟩
  intro X hX u v hu huv hv
  obtain ⟨hXW, hXT⟩ := max_le_iff.mp hX
  obtain ⟨_, hY4, hL, _, hsave⟩ := hwindow X hXW
  have hX6 := hW.trans hXW
  have hstart : 0 ≤ X - windowY X ε := by linarith
  have hh : v - u ≤ X ^ θ := by
    change v - u ≤ windowY X ε
    linarith
  obtain ⟨z, hz, hzX, hsum⟩ := window_sum_eq_mod_one_progression hX6 hY4 hu huv hv
  have hlog : (Real.log X ^ B) ^ (-5 : ℤ) = Real.log X ^ (-(5 * B)) := by
    rw [← Real.rpow_mul_intCast (zero_le_one.trans hL),
      show B * ((-5 : ℤ) : ℝ) = -(5 * B) by norm_num; ring]
  have hmain := hT X hXT z hz hzX (v - u) (sub_nonneg.mpr huv) hh
  have hprog : |psiAP (z + (v - u)) 1 0 - psiAP z 1 0 - (v - u)| ≤
      C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
    rw [show windowY X ε = X ^ θ from rfl, hlog]
    simpa only [ppsTerm, Nat.totient_one, Nat.cast_one, div_one] using hmain
  have hM : 1 ≤ windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := calc
    1 ≤ 6 * Real.sqrt X := by linarith [Real.one_le_sqrt.mpr (show 1 ≤ X by linarith)]
    _ ≤ 6 * Real.sqrt X * Real.log X ^ (2 : ℕ) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
    _ ≤ _ := hsave
  let S := (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hcard : |v - u - (S.card : ℝ)| ≤ 1 := by
    rw [abs_sub_comm]
    exact window_count_error_le_one hstart hu huv hv
  change |∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
  change |(∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℝ)) - (S.card : ℝ)| ≤ _
  change (∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℝ)) = _ at hsum
  rw [hsum]
  calc
    _ = |(psiAP (z + (v - u)) 1 0 - psiAP z 1 0 - (v - u)) + (v - u - (S.card : ℝ))| := by
      congr 1
      ring
    _ ≤ C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) + 1 :=
      (abs_add_le ..).trans (add_le_add hprog hcard)
    _ ≤ C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) +
        windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := add_le_add_right hM _
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Recut928

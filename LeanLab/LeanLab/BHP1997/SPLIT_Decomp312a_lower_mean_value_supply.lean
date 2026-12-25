/-
P0069, pages 24 to 41. The lower sieve supply at the Section 4 cutoffs.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Regions1209
import LeanLab.BHP1997.Decomp528g
import LeanLab.BHP1997.Route512Moment
import LeanLab.BHP1997.Decomp312aSupplyAdd
import LeanLab.BHP1997.PrimeDensity_t12475

namespace LeanLab.BHP1997.LowerSupply795

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

/-- P0069 pages 32 and 33, display 4.25. The coefficient before the outer sift
is rho minus the discarded sums of depths four and six. Extend it by zero at zero. -/
noncomputable def lowerCoefficient (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else lowerMinorant D4 lowerCut4 D6 z6 x k

/-- LEAF. P0069 pages 32 and 33, displays 4.24 and 4.25. Class EASY.
Removing the nonnegative discarded terms and applying the outer sift yields
a minorant of the prime indicator on the short interval. -/
theorem leaf_lower_sifted_minorant (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {ε : ℝ}
    (hε : ε < 9 / 20) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ k ∈ leftInterval ε x,
      section4SiftedFamily (lowerCoefficient D4 D6 z6) x k ≤ primeWeight k := by
  refine eventually_atTop.mp ?_
  filter_upwards [Decomp528a.short_width_eventually hε, eventually_ge_atTop (4 : ℝ)]
    with x hwidth hx k hk
  have hk' := Finset.mem_Ioc.mp hk
  have hkpos : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hkpos).mp hk'.1
  have hhi := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hk'.2
  have hk2 : 2 ≤ k := by
    have h : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  unfold section4SiftedFamily siftedWeight
  split_ifs
  · simpa only [mul_one, lowerCoefficient, ite_eq_right hkpos] using
      lowerMinorant_le_primeWeight D4 lowerCut4 D6 z6 hk2 hhi
  · rw [mul_zero]
    unfold primeWeight
    split_ifs <;> norm_num

/-- LEAF. P0069 page 26 condition 3.1 and page 32 display 4.25. Class EASY.
The sifted lower coefficient is bounded by three times the divisor count
to the seventh power. -/
theorem leaf_lower_sifted_divisor_bound (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) :
    |section4SiftedFamily (lowerCoefficient D4 D6 z6) x k| ≤
      3 * (k.divisors.card : ℝ) ^ (7 : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp [section4SiftedFamily, lowerCoefficient]
  have hcard : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
  have h5 : (k.divisors.card : ℝ) ^ (5 : ℕ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) :=
    pow_le_pow_right₀ hcard (by decide)
  have h7 : (1 : ℝ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) := one_le_pow₀ hcard
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold section4SiftedFamily siftedWeight
  split_ifs
  · rw [mul_one, lowerCoefficient, ite_eq_right hk]
    have h := lowerMinorant_abs_le D4 lowerCut4 D6 z6 x k
    norm_num at h
    linarith
  · rw [mul_zero, abs_zero]
    positivity

/-- LEAF. P0069 pages 33 and 41, the discarded integrals. Class EASY.
A mass of at most 1 is reduced by the nonnegative four and six dimensional
losses. The five strict numerical upper bounds on page 41 give the margin. -/
theorem leaf_lower_density_margin {d2 d3 d4 gamma d6 : ℝ}
    (h2 : 0 ≤ d2 ∧ d2 < 0.0003) (h3 : 0 ≤ d3 ∧ d3 < 0.002)
    (h4 : 0 ≤ d4 ∧ d4 < 0.002) (hg : 0 ≤ gamma ∧ gamma < 0.0003)
    (h6 : 0 ≤ d6 ∧ d6 < 0.0001) :
    0.9953 < 1 - (d2 + d3 + d4 + gamma + d6) ∧ 1 - (d2 + d3 + d4 + gamma + d6) ≤ 1 :=
  ⟨by linarith [h2.2, h3.2, h4.2, hg.2, h6.2], by linarith [h2.1, h3.1, h4.1, hg.1, h6.1]⟩

/-- P0069 page 32 display 4.25 and page 26 display 4.7.
A retained region contributes one factor for every coordinate of a product equal to k.
The last coordinate takes a supplied rough weight. This permits exact or truncated
sifting of that coordinate. The sign is supplied when adding the regions. -/
noncomputable def buchstabPiece (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
      (fun n => (∏ i, n i) = k ∧ R x n),
    (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
      weight x (n (Fin.last j)) (z x n (Fin.last j))

/-- LEAF. P0069 page 26 condition 3.1 and page 32 display 4.25. Class EASY.
A single retained region with a divisor bounded last factor is bounded
by the divisor count to the power j plus two. -/
theorem leaf_buchstab_piece_divisor_bound (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (hweight : ∀ x n t, |weight x n t| ≤ n.divisors.card)
    (x : ℝ) (k : ℕ) :
    |buchstabPiece j R z weight x k| ≤ (k.divisors.card : ℝ) ^ (j + 2) := by
  classical
  let S := (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ R x n)
  have ht (n : Fin (j + 1) → ℕ) (hn : n ∈ S) :
      |(∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
        weight x (n (Fin.last j)) (z x n (Fin.last j))| ≤ k.divisors.card := by
    have hd : n (Fin.last j) ∈ k.divisors :=
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1 (Fin.last j)
    have hk : k ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hcard : ((n (Fin.last j)).divisors.card : ℝ) ≤ k.divisors.card := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hk (Nat.dvd_of_mem_divisors hd))
    rw [abs_mul, Finset.abs_prod]
    have hp : (∏ i : Fin j, |siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊|) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        unfold siftedWeight
        split_ifs <;> norm_num
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans ((hweight _ _ _).trans hcard)
  have hcard : (S.card : ℝ) ≤ (k.divisors.card : ℝ) ^ (j + 1) := by
    have h := Finset.card_filter_le (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors)
      (fun n => (∏ i, n i) = k ∧ R x n)
    rw [Fintype.card_piFinset_const] at h
    exact_mod_cast h
  unfold buchstabPiece
  calc
    _ ≤ ∑ n ∈ S, |(∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
        weight x (n (Fin.last j)) (z x n (Fin.last j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (k.divisors.card : ℝ) := Finset.sum_le_sum ht
    _ = (S.card : ℝ) * k.divisors.card := by simp
    _ ≤ (k.divisors.card : ℝ) ^ (j + 2) := by
      rw [show j + 2 = j + 1 + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- LEAF. P0069 page 26, the Möbius truncation before displays 4.11 and 4.12.
Class EASY. Replacing the last rough factor costs at most the sum over the
intermediate divisor band for that factor. -/
theorem leaf_buchstab_piece_band (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    |buchstabPiece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k -
        buchstabPiece j R z (fun _ n t => Decomp528a.truncatedRough n t γ) x k| ≤
      buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t γ) x k := by
  unfold buchstabPiece
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro n hn
  have hd : n (Fin.last j) ∈ k.divisors :=
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1 (Fin.last j)
  have hp : 0 ≤ ∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊ := by
    apply Finset.prod_nonneg
    intro i _
    unfold siftedWeight
    split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left
    (Decomp528a.rough_truncation_band (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) _ hγ) hp

section ShortBand

open Decomp528a Decomp528f

private theorem rough_band_mono_dvd {n k : ℕ} (hnk : n ∣ k) (z γ : ℝ) :
    roughBand n z γ ≤ roughBand k z γ := by
  rw [Decomp528g.roughBand_eq_sum, Decomp528g.roughBand_eq_sum]
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d ∣ n
  · rw [ite_eq_left hd, ite_eq_left (hd.trans hnk)]
  · rw [ite_eq_right hd]
    split_ifs <;> norm_num

private theorem rough_band_le_divisor_count {k : ℕ} (hk : k ≠ 0) (z γ : ℝ) :
    |roughBand k z γ| ≤ (k.divisors.card : ℝ) := by
  have hg : Nat.gcd k (Thm2.primorialBelow z) ∣ k := Nat.gcd_dvd_left _ _
  unfold roughBand
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (Finset.card_le_card (Nat.divisors_subset_of_dvd hk hg))

set_option maxHeartbeats 650000 in
/-- LEAF. P0069 page 9 divisor moment and page 24 reference interval. Class MEDIUM.
Tile the reference interval by intervals of the form in the short divisor moment. -/
theorem reference_divisor_moment (B : ℝ) :
    ∃ c C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B)) ≤
          C * referenceWidth x * Real.log x ^ c := by
  obtain ⟨c, K, hK⟩ := Route512.short_divisor_moment512 B (1 / 5) (by norm_num)
  let C := max K 1
  let D := max c 0
  let X₀ := max 3 (2 * max K (Real.exp 1))
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hD : 0 ≤ D := le_max_right _ _
  have hall : ∀ᶠ x : ℝ in atTop,
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B)) ≤
          2 * C * referenceWidth x * Real.log x ^ D := by
    filter_upwards [eventually_ge_atTop X₀,
      referenceWidth_eventually_ge_power (show (3 / 4 : ℝ) < 1 by norm_num)]
      with x hx hwidth
    let W := referenceWidth x
    let L := x ^ (3 / 4 : ℝ)
    let I := Finset.Ioc ⌊x - W⌋₊ ⌊x⌋₊
    let J := Finset.range ⌈W / L⌉₊
    let y (j : ℕ) := x - (j : ℝ) * L
    let F (j : ℕ) := Finset.Ioc ⌊y j - 2 * y j ^ (3 / 4 : ℝ)⌋₊ ⌊y j⌋₊
    let f (k : ℕ) := (k.divisors.card : ℝ) ^ (2 * B)
    have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hxL : 0 < L := Real.rpow_pos_of_pos hx0 _
    have hW0 : 0 < W := referenceWidth_pos hx0
    have hW : W < x / 4 := referenceWidth_lt_quarter hx3
    have hxK : 2 * max K (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
    have hf (k : ℕ) : 0 ≤ f k := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hy (j : ℕ) (hj : j ∈ J) : x / 2 ≤ y j ∧ y j ≤ x := by
      have hj' : (j : ℝ) < W / L := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      have hjL := (lt_div_iff₀ hxL).mp hj'
      have hj0 : 0 ≤ (j : ℝ) * L := by positivity
      dsimp only [y]
      constructor <;> linarith
    have hlen (j : ℕ) (hj : j ∈ J) : L ≤ 2 * y j ^ (3 / 4 : ℝ) := by
      have htwo : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        nth_rw 2 [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hhalf : L ≤ 2 * (x / 2) ^ (3 / 4 : ℝ) := by
        rw [Real.div_rpow hx0.le (by norm_num), ← mul_div_assoc]
        apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        simpa only [L, mul_comm] using mul_le_mul_of_nonneg_left htwo hxL.le
      exact hhalf.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hy j hj).1 (by norm_num)) (by norm_num))
    have hcover (k : ℕ) (hk : k ∈ I) : ∃ j ∈ J, k ∈ F j := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
      have hk0 : k ≠ 0 := by omega
      have hlo' := (Nat.floor_lt' hk0).mp hlo
      have hhi' := (Nat.le_floor_iff hx0.le).mp hhi
      let t := (x - (k : ℝ)) / L
      let j := ⌊t⌋₊
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi') hxL.le
      have htW : t < W / L := div_lt_div_of_pos_right (by linarith) hxL
      have hj : j ∈ J := Finset.mem_range.mpr (Nat.floor_lt_ceil_of_lt_of_pos htW (by positivity))
      have hfloor := (le_div_iff₀ hxL).mp (Nat.floor_le ht)
      have hceil := (div_lt_iff₀ hxL).mp (Nat.lt_floor_add_one t)
      have hleft : y j - L < (k : ℝ) := by
        change x - (j : ℝ) * L - L < (k : ℝ)
        change x - (k : ℝ) < ((j : ℝ) + 1) * L at hceil
        linarith
      have hright : (k : ℝ) ≤ y j := by
        change (j : ℝ) * L ≤ x - (k : ℝ) at hfloor
        dsimp only [y]
        linarith
      refine ⟨j, hj, Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' hk0).mpr ?_,
        (Nat.le_floor_iff (by linarith [(hy j hj).1])).mpr hright⟩⟩
      exact (sub_le_sub_left (hlen j hj) _).trans_lt hleft
    have hsum : (∑ k ∈ I, f k) ≤ ∑ j ∈ J, ∑ k ∈ F j, f k := by
      calc
        _ ≤ ∑ k ∈ I, ∑ j ∈ J, if k ∈ F j then f k else 0 := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨j, hj, h⟩ := hcover k hk
          calc
            f k = (if k ∈ F j then f k else 0) := (ite_eq_left h).symm
            _ ≤ _ := Finset.single_le_sum (f := fun i => if k ∈ F i then f k else 0)
              (fun i _ => ite_nonneg (hf k) le_rfl) hj
        _ = ∑ j ∈ J, ∑ k ∈ I.filter (fun k => k ∈ F j), f k := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_filter]
        _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hk => (Finset.mem_filter.mp hk).2) (fun k _ _ => hf k)
    have hlocal (j : ℕ) (hj : j ∈ J) :
        (∑ k ∈ F j, f k) ≤ C * L * Real.log x ^ D := by
      have hy0 : 0 < y j := by linarith [(hy j hj).1]
      have hyK : K ≤ y j := by linarith [(hy j hj).1, le_max_left K (Real.exp 1)]
      have hye : Real.exp 1 ≤ y j := by linarith [(hy j hj).1, le_max_right K (Real.exp 1)]
      have hlog1 : 1 ≤ Real.log (y j) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hye
      have hl : Real.log (y j) ≤ Real.log x := Real.log_le_log hy0 (hy j hj).2
      have hL : y j ^ (3 / 4 : ℝ) ≤ L :=
        Real.rpow_le_rpow hy0.le (hy j hj).2 (by norm_num)
      have hp : Real.log (y j) ^ c ≤ Real.log x ^ D :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) hl hD)
      have hK' := hK (y j) hyK
      norm_num at hK'
      calc
        _ ≤ K * y j ^ (3 / 4 : ℝ) * Real.log (y j) ^ c := hK'
        _ ≤ _ := by
          apply mul_le_mul _ hp (Real.rpow_nonneg (by linarith) _) (by positivity)
          exact mul_le_mul (le_max_left _ _) hL (Real.rpow_nonneg hy0.le _) hC
    have hjcard : (J.card : ℝ) ≤ 2 * W / L := by
      have hu : 1 ≤ W / L := (le_div_iff₀ hxL).mpr (by simpa using hwidth)
      have hc := Nat.ceil_lt_add_one (show 0 ≤ W / L by positivity)
      dsimp only [J]
      rw [Finset.card_range, mul_div_assoc]
      linarith
    change (∑ k ∈ I, f k) ≤ 2 * C * W * Real.log x ^ D
    calc
      _ ≤ ∑ j ∈ J, ∑ k ∈ F j, f k := hsum
      _ ≤ ∑ _ ∈ J, C * L * Real.log x ^ D := Finset.sum_le_sum hlocal
      _ = (J.card : ℝ) * (C * L * Real.log x ^ D) := by simp
      _ ≤ 2 * W / L * (C * L * Real.log x ^ D) :=
        mul_le_mul_of_nonneg_right hjcard (mul_nonneg (mul_nonneg hC hxL.le)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
      _ = _ := by field_simp
  obtain ⟨X, hX⟩ := eventually_atTop.mp hall
  exact ⟨D, 2 * C, X, hX⟩


private theorem rough_band_supported_sum_of_moment (B ε A : ℝ) (hA : 0 < A)
    (I : ℝ → Finset ℕ) (W : ℝ → ℝ) (hW : ∀ᶠ x : ℝ in atTop, 0 ≤ W x)
    (hMoment : ∃ c K X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ I x, (k.divisors.card : ℝ) ^ (2 * B)) ≤ K * W x * Real.log x ^ c)
    (hBand : ∀ A : ℝ, 0 < A → ∀ᶠ x : ℝ in atTop,
      (∑ k ∈ I x, roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) ≤
        3 * W x * Real.log x ^ (-A)) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℝ,
      (∀ k ∈ I x, a k ≤ (k.divisors.card : ℝ) ^ B) →
      (∀ k ∈ I x,
        roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) = 0 → a k = 0) →
      (∑ k ∈ I x, a k) ≤ C * W x * Real.log x ^ (-A) := by
  obtain ⟨c, K, X, hK⟩ := hMoment
  let C := max K 1
  let A' := max c 0 + 2 * A
  have hC : 1 ≤ C := le_max_right _ _
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hfar := hBand A' hA'
  have hall : ∀ᶠ x : ℝ in Filter.atTop, ∀ a : ℕ → ℝ,
      (∀ k ∈ I x, a k ≤ (k.divisors.card : ℝ) ^ B) →
      (∀ k ∈ I x,
        roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) = 0 → a k = 0) →
      (∑ k ∈ I x, a k) ≤ 3 * C * W x * Real.log x ^ (-A) := by
    filter_upwards [hfar, Filter.eventually_ge_atTop X, hW,
      Filter.eventually_ge_atTop (Real.exp 1)] with x hfar hxK hW hxe
    intro a ha hs
    let I₀ := I x
    let r (k : ℕ) := roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))
    let T := I₀.filter (fun k => r k ≠ 0)
    let f (k : ℕ) := (k.divisors.card : ℝ) ^ B
    let Y := W x
    let L := Real.log x
    have hL1 : 1 ≤ L := by dsimp [L]; simpa using Real.log_le_log (Real.exp_pos 1) hxe
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hY : 0 ≤ Y := hW
    have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
    have hr (k : ℕ) : 0 ≤ r k := by dsimp [r, roughBand]; positivity
    have hc : (T.card : ℝ) ≤ 3 * Y * L ^ (-A') := by
      refine le_trans ?_ hfar
      simp only [T, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro k _
      split_ifs with hk
      · norm_num
        change 1 ≤ r k
        dsimp only [r, roughBand] at hk ⊢
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hk)
      · simpa only [Nat.cast_zero] using hr k
    have hm : ∑ k ∈ T, f k ^ 2 ≤ C * Y * L ^ c := by
      calc
        _ ≤ ∑ k ∈ I₀, f k ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun k _ _ => sq_nonneg _)
        _ = ∑ k ∈ I₀, (k.divisors.card : ℝ) ^ (2 * B) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [f]
          rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B]
        _ ≤ K * Y * L ^ c := hK x hxK
        _ ≤ _ := by
          have hKL : K ≤ C := le_max_left _ _
          gcongr
    have hsum : (∑ k ∈ I₀, a k) ≤ ∑ k ∈ T, f k := by
      rw [show (∑ k ∈ I₀, a k) = ∑ k ∈ T, a k by
        change (∑ k ∈ I₀, a k) = ∑ k ∈ I₀.filter (fun k => r k ≠ 0), a k
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hrk : r k = 0
        · rw [hs k hk hrk]
          simp [hrk]
        · simp [hrk]]
      exact Finset.sum_le_sum fun k hk => ha k (Finset.mem_filter.mp hk).1
    apply hsum.trans
    apply (sq_le_sq₀ (Finset.sum_nonneg fun k _ => hf k) (by positivity)).mp
    calc
      (∑ k ∈ T, f k) ^ 2 ≤ (T.card : ℝ) * ∑ k ∈ T, f k ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (3 * Y * L ^ (-A')) * (C * Y * L ^ c) :=
        mul_le_mul hc hm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 3 * C * Y ^ 2 * L ^ (c - A') := by
        rw [sub_eq_add_neg, Real.rpow_add hL]
        ring
      _ ≤ (3 * C * Y * L ^ (-A)) ^ 2 := by
        have hpow : L ^ (c - A') ≤ (L ^ (-A)) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
          apply Real.rpow_le_rpow_of_exponent_le hL1
          dsimp [A']
          linarith [le_max_left c (0 : ℝ)]
        have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 3 * C * Y ^ 2 by positivity)
        have hC' : 3 * C ≤ (3 * C) ^ 2 := by nlinarith
        calc
          _ ≤ 3 * C * Y ^ 2 * (L ^ (-A)) ^ 2 := hmul
          _ ≤ _ := by
            convert mul_le_mul_of_nonneg_right hC' (show 0 ≤ Y ^ 2 * (L ^ (-A)) ^ 2 by positivity)
              using 1 <;> ring
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hall
  exact ⟨3 * C, X, hX⟩

theorem short_rough_band_supported_sum (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℝ,
      (∀ k ∈ leftInterval ε x, a k ≤ (k.divisors.card : ℝ) ^ B) →
      (∀ k ∈ leftInterval ε x,
        roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) = 0 → a k = 0) →
      (∑ k ∈ leftInterval ε x, a k) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨c, K, hK⟩ := Route512.short_divisor_moment512 B ε hε
  have hW : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ (11 / 20 + ε) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx => Real.rpow_nonneg hx _
  exact rough_band_supported_sum_of_moment B ε A hA _ _ hW ⟨c, K, K, hK⟩
    (fun a ha => roughBand_short_bound hε hεu ha)

/-- LEAF. P0069 page 24 reference interval and pages 26 and 27 displays 4.12 and 4.13. Class MEDIUM.
A divisor bounded family supported on the reference divisor band has every logarithmic saving. -/
theorem reference_rough_band_supported_sum (B : ℝ) {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℝ,
      (∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a k ≤ (k.divisors.card : ℝ) ^ B) →
      (∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) = 0 → a k = 0) →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a k) ≤
        C * referenceWidth x * Real.log x ^ (-A) := by
  have hW : ∀ᶠ x : ℝ in atTop, 0 ≤ referenceWidth x :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => (referenceWidth_pos hx).le
  apply rough_band_supported_sum_of_moment B ε A hA _ _ hW (reference_divisor_moment B)
  intro a ha
  filter_upwards [roughBand_reference_bound hε hεu ha, hW, eventually_gt_atTop (1 : ℝ)]
    with x hx hw hx1
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hw)
    (Real.rpow_nonneg (Real.log_nonneg hx1.le) _))

/-- LEAF. P0069 pages 26 and 27. Class MEDIUM. The weighted short divisor band of display 4.11
has every logarithmic saving for the cutoffs of Lemma 12 and all outer
dyadic scales. The logarithmic exponent in the divisor moment is free. -/
theorem weighted_short_band_bound (B : ℝ) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε)
    (hεu : ε < 1 / 10) (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ M N : ℝ, ∀ a b : ℕ → ℝ,
      (∀ k, |a k| ≤ (k.divisors.card : ℝ) ^ B) →
      (∀ k, |b k| ≤ (k.divisors.card : ℝ) ^ B) →
      (∑ k ∈ leftInterval ε x, bandConvolution M N a b
        (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) k) ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, X, h⟩ := short_rough_band_supported_sum (2 * B + 3) hε hεu A hA
  refine ⟨C, X, fun x hx M N a b ha hb => ?_⟩
  let z := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ := x ^ (ε / 12)
  apply h x hx (bandConvolution M N a b z γ)
  · intro k hk
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    let r (n : ℕ) := if n = 0 then 0 else roughBand n z γ
    have hbd (n : ℕ) : |r n| ≤ (n.divisors.card : ℝ) := by
      by_cases hn : n = 0
      · simp [r, hn]
      · simpa [r, hn] using rough_band_le_divisor_count hn z γ
    have he : bandConvolution M N a b z γ k =
        finiteConvolution M N (fun m => |a m|) (fun n => |b n|) r k := by
      unfold bandConvolution finiteConvolution
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      split_ifs with hmn
      · have hn : k / (m * n) ≠ 0 := by
          intro hz
          have hd := Nat.div_dvd_of_dvd hmn.2.2.2.2
          rw [hz, zero_dvd_iff] at hd
          exact hk0 hd
        simp only [r, ite_eq_right hn]
      · rfl
    rw [he]
    exact (le_abs_self _).trans (finiteConvolution_bound_general M N _ _ _ hB
      (fun k => by simpa only [abs_abs] using ha k)
      (fun k => by simpa only [abs_abs] using hb k) hbd k)
  · intro k hk hkz
    unfold bandConvolution finiteConvolution
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro n _
    split_ifs with hmn
    · change |a m| * |b n| * roughBand (k / (m * n)) z γ = 0
      have hrk := rough_band_mono_dvd (Nat.div_dvd_of_dvd hmn.2.2.2.2) z γ
      have hr0 : 0 ≤ roughBand (k / (m * n)) z γ := by unfold roughBand; positivity
      have hn : roughBand (k / (m * n)) z γ = 0 := le_antisymm (hrk.trans_eq hkz) hr0
      rw [hn, mul_zero]
    · rfl

private theorem rough_band_mono_cutoff {n k : ℕ} (hnk : n ∣ k) {z w γ : ℝ}
    (hzw : z ≤ w) (hγ : 0 ≤ γ) : roughBand n z γ ≤ roughBand k w γ := by
  have hp : Thm2.primorialBelow z ∣ Thm2.primorialBelow w := by
    unfold Thm2.primorialBelow
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hr, hprime, hz⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hr).trans_le (Nat.ceil_mono hzw)), hprime, hz.trans_le hzw⟩
  have hg : Nat.gcd n (Thm2.primorialBelow z) ∣ Nat.gcd k (Thm2.primorialBelow w) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hnk) ((Nat.gcd_dvd_right _ _).trans hp)
  have hg0 : Nat.gcd k (Thm2.primorialBelow w) ≠ 0 := by
    intro hz
    exact (Decomp312c.primorial_squarefree w).ne_zero (Nat.gcd_eq_zero_iff.mp hz).2
  unfold roughBand
  exact_mod_cast Finset.card_le_card (fun d hd => by
    obtain ⟨hd', hlo, hhi⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hg0 hg hd',
      hlo, hhi.trans_le (mul_le_mul_of_nonneg_left hzw hγ)⟩)

private theorem buchstab_piece_band_of_supported_sum (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (ε A : ℝ) (I : ℝ → Finset ℕ) (W : ℝ → ℝ)
    (hcut : ∀ᶠ x : ℝ in atTop, ∀ n, R x n →
      z x n (Fin.last j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)))
    (hSupported : ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a : ℕ → ℝ,
      (∀ k ∈ I x, a k ≤ (k.divisors.card : ℝ) ^ ((j + 2 : ℕ) : ℝ)) →
      (∀ k ∈ I x,
        roughBand k (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12)) = 0 → a k = 0) →
      (∑ k ∈ I x, a k) ≤ C * W x * Real.log x ^ (-A)) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ I x, buchstabPiece j R z (fun y n t => roughBand n t (y ^ (ε / 12))) x k) ≤
        C * W x * Real.log x ^ (-A) := by
  obtain ⟨C, X, h⟩ := hSupported
  have hall : ∀ᶠ x : ℝ in atTop,
      (∑ k ∈ I x, buchstabPiece j R z
        (fun y n t => roughBand n t (y ^ (ε / 12))) x k) ≤
          C * W x * Real.log x ^ (-A) := by
    filter_upwards [hcut, eventually_ge_atTop X, eventually_ge_atTop (0 : ℝ)] with x hcut hx h0
    apply h x hx
    · intro k _
      let w (y : ℝ) (n : ℕ) (t : ℝ) := if n = 0 then 0 else roughBand n t (y ^ (ε / 12))
      have hw (y : ℝ) (n : ℕ) (t : ℝ) : |w y n t| ≤ n.divisors.card := by
        by_cases hn : n = 0
        · simp [w, hn]
        · simpa only [w, ite_eq_right hn] using rough_band_le_divisor_count hn t (y ^ (ε / 12))
      have he : buchstabPiece j R z (fun y n t => roughBand n t (y ^ (ε / 12))) x k =
          buchstabPiece j R z w x k := by
        unfold buchstabPiece
        apply Finset.sum_congr rfl
        intro n hn
        have hd : n (Fin.last j) ∈ k.divisors :=
          Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1 (Fin.last j)
        have hn0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
        simp only [w, ite_eq_right hn0]
      rw [he, Real.rpow_natCast]
      exact (le_abs_self _).trans (leaf_buchstab_piece_divisor_bound j R z w hw x k)
    · intro k _ hk
      unfold buchstabPiece
      apply Finset.sum_eq_zero
      intro n hn
      have hd : n (Fin.last j) ∈ k.divisors :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1 (Fin.last j)
      have hzw := hcut n (Finset.mem_filter.mp hn).2.2
      have hle := rough_band_mono_cutoff (Nat.dvd_of_mem_divisors hd) hzw
        (Real.rpow_nonneg h0 (ε / 12))
      have hge : 0 ≤ roughBand (n (Fin.last j)) (z x n (Fin.last j)) (x ^ (ε / 12)) := by
        unfold roughBand
        positivity
      have hzero := le_antisymm (hle.trans_eq hk) hge
      change _ * roughBand (n (Fin.last j)) (z x n (Fin.last j)) (x ^ (ε / 12)) = 0
      rw [hzero, mul_zero]
  obtain ⟨X, hX⟩ := eventually_atTop.mp hall
  exact ⟨C, X, hX⟩

/-- LEAF. P0069 pages 26 and 27 displays 4.11 to 4.13, and page 32 display 4.25.
Class MEDIUM. A retained product with final cutoff at most the Lemma 12
roughness parameter has every logarithmic saving for its short band sum. -/
theorem leaf_buchstab_piece_short_band (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (hcut : ∀ᶠ x : ℝ in atTop, ∀ n, R x n →
      z x n (Fin.last j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ leftInterval ε x, buchstabPiece j R z
        (fun y n t => roughBand n t (y ^ (ε / 12))) x k) ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  exact buchstab_piece_band_of_supported_sum j R z ε A _ _ hcut
    (short_rough_band_supported_sum ((j + 2 : ℕ) : ℝ) hε hεu A hA)

/-- LEAF. P0069 pages 26 and 27 displays 4.12 and 4.13, and page 32 display 4.25.
Class MEDIUM. A retained product with final cutoff at most the Lemma 12
roughness parameter has every logarithmic saving for its reference band sum. -/
theorem leaf_buchstab_piece_reference_band (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hεu : ε < 1 / 10)
    (hcut : ∀ᶠ x : ℝ in atTop, ∀ n, R x n →
      z x n (Fin.last j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, buchstabPiece j R z
        (fun y n t => roughBand n t (y ^ (ε / 12))) x k) ≤
          C * referenceWidth x * Real.log x ^ (-A) := by
  intro A hA
  exact buchstab_piece_band_of_supported_sum j R z ε A _ _ hcut
    (reference_rough_band_supported_sum ((j + 2 : ℕ) : ℝ) hε hεu A hA)

end ShortBand

/-- LEAF. P0069 pages 24 and 32, displays 4.1 and 4.25. Class EASY.
The height integral bound survives a finite sum of signed retained pieces. -/
theorem leaf_lower_meanValue_sum {ι : Type*} (S : Finset ι) {ε : ℝ} (hε : ε < 9 / 20)
    (b : ι → ℝ → ℕ → ℝ) (h : ∀ i ∈ S, MeanValue41 ε (b i)) :
    MeanValue41 ε (fun x k => ∑ i ∈ S, b i x k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro A hA
      refine ⟨0, 1, ?_⟩
      simp
  | @insert i S hi ih =>
      simpa only [Finset.sum_insert hi] using Decomp312aSupplyAdd.meanValue41_add
        (show ε < 0.675 by linarith) (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Empty discarded regions leave the top sieve coefficient. P0069 pages 32 and 33. -/
theorem lowerCoefficient_empty_discards_t12475 (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ)
    (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    lowerCoefficient (fun _ => False) (fun _ => False) z6 x k = lowerRho x k := by
  simp [lowerCoefficient, hk, lowerMinorant, buchstabSum]

/-- Between the square root of x and x, the top sieve is the prime indicator. -/
theorem lowerRho_eq_primeWeight_t12475 {x : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hsqrt : Real.sqrt x < (k : ℝ)) (hx : (k : ℝ) ≤ x) :
    lowerRho x k = Decomp132.primeWeight k := by
  by_cases hp : k.Prime
  · have hcut : topCut x ≤ k := Nat.succ_le_iff.mpr ((Nat.floor_lt' hp.ne_zero).mpr hsqrt)
    simp [lowerRho, Task308.roughIndicator, Decomp132.primeWeight, hp, hcut]
  · have hprime : Decomp132.primeWeight k = 0 := by simp [Decomp132.primeWeight, hp]
    refine le_antisymm (lowerRho_le_primeWeight hk hx) ?_
    rw [hprime]
    exact (roughIndicator_mem k (topCut x)).1

/-- With empty discards, the sifted lower coefficient is the prime indicator on I. -/
theorem lowerCoefficient_empty_sifted_on_left_t12475
    (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {ε : ℝ} (hε : ε < 9 / 20) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
      section4SiftedFamily (lowerCoefficient (fun _ => False) (fun _ => False) z6) x k =
        Decomp132.primeWeight k := by
  filter_upwards [Decomp528a.short_width_eventually hε, eventually_ge_atTop (4 : ℝ),
    Decomp528f.roughness_eventually_le_power (show (0 : ℝ) < 1 / 2 by norm_num)]
    with x hwidth hx hcut k hk
  have hk' := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hk0).mp hk'.1
  have hhi := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hk'.2
  have hs : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 4 by linarith)]
  have hsqrt : Real.sqrt x < (k : ℝ) := by linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  rw [← Real.sqrt_eq_rpow] at hcut
  have hc : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k :=
    Nat.ceil_le.mpr (hcut.trans hsqrt.le)
  unfold section4SiftedFamily
  rw [lowerCoefficient_empty_discards_t12475 z6 x hk0, lowerRho_eq_primeWeight_t12475 hk2 hsqrt hhi]
  by_cases hp : k.Prime
  · simp [siftedWeight, hp, hc]
  · simp [Decomp132.primeWeight, hp]

/-- Depth zero prime region with unit cutoff recovers the prime indicator. -/
theorem buchstabPiece_prime_raw_t12475 (x : ℝ) (k : ℕ) :
    buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
      (fun _ n t => siftedWeight n ⌈t⌉₊) x k = Decomp132.primeWeight k := by
  by_cases hk : k = 0
  · subst k
    simp [buchstabPiece, Decomp132.primeWeight, Nat.divisors_zero, Nat.not_prime_zero]
  · have hsw : siftedWeight k 1 = 1 := by
      unfold siftedWeight
      rw [ite_eq_left (Or.inr (Nat.succ_le_of_lt (Nat.minFac_pos k)))]
    unfold buchstabPiece Decomp132.primeWeight
    by_cases hp : k.Prime
    · rw [ite_eq_left hp]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
      · simp [hsw]
      · intro n hn hnne
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        have hprod : n 0 = k := by
          have h := hn.2.1
          rw [Fin.prod_univ_succ] at h
          simpa using h
        exact (hnne (funext fun i => by fin_cases i; exact hprod)).elim
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, hp⟩
        · intro i
          fin_cases i
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · rw [Fin.prod_univ_succ]
          simp
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
      have hprod : n 0 = k := by
        have h := hn.2.1
        rw [Fin.prod_univ_succ] at h
        simpa using h
      exact (hp (by simpa [hprod] using hn.2.2)).elim

/-- Unit last cutoff and truncation length at least one leave the prime piece unchanged. -/
theorem buchstabPiece_prime_truncated_t12475 (x : ℝ) (k : ℕ) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
      (fun _ n t => Decomp528a.truncatedRough n t γ) x k =
        Decomp132.primeWeight k := by
  by_cases hk : k = 0
  · subst k
    simp [buchstabPiece, Decomp132.primeWeight, Nat.divisors_zero, Nat.not_prime_zero]
  · have hprim : Thm2.primorialBelow (1 : ℝ) = 1 := by
      norm_num [Thm2.primorialBelow]
    have hrough : Decomp528a.truncatedRough k 1 γ = 1 := by
      have he : k.divisors.filter
          (fun d : ℕ => d ∣ Thm2.primorialBelow (1 : ℝ) ∧ (d : ℝ) ≤ γ) = {1} := by
        rw [hprim]
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdvd, hdle⟩
          have hpos := Nat.pos_of_mem_divisors hd
          have hle : d ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
          omega
        · intro hd
          subst d
          exact ⟨Nat.one_mem_divisors.mpr hk, one_dvd 1, by simpa using hγ⟩
      rw [Decomp528a.truncatedRough, he]
      simp
    unfold buchstabPiece Decomp132.primeWeight
    by_cases hp : k.Prime
    · rw [ite_eq_left hp]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => k)]
      · simp [hrough]
      · intro n hn hnne
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        have hprod : n 0 = k := by
          have h := hn.2.1
          rw [Fin.prod_univ_succ] at h
          simpa using h
        exact (hnne (funext fun i => by fin_cases i; exact hprod)).elim
      · intro hnot
        exfalso
        apply hnot
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, hp⟩
        · intro i
          fin_cases i
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
        · rw [Fin.prod_univ_succ]
          simp
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
      have hprod : n 0 = k := by
        have h := hn.2.1
        rw [Fin.prod_univ_succ] at h
        simpa using h
      exact (hp (by simpa [hprod] using hn.2.2)).elim

/-- The dummy depth zero prime family is the prime indicator. P0069 page 32. -/
theorem raw_prime_sum_eq_primeWeight_t12475 (x : ℝ) (k : ℕ) :
    ∑ _i : Fin 1, (-1 : ℝ) ^ (0 : ℕ) *
      buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k =
      Decomp132.primeWeight k := by
  simp only [Fin.sum_univ_one, pow_zero, one_mul]
  exact buchstabPiece_prime_raw_t12475 x k

/-- For x at least one the truncated dummy piece is the prime indicator. -/
theorem trunc_prime_eq_primeWeight_t12475 {ε x : ℝ} (_hε : 0 < ε) (hx : 1 ≤ x) (k : ℕ) :
    buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
      (fun y n t => Decomp528a.truncatedRough n t (y ^ (ε / 12))) x k =
      Decomp132.primeWeight k :=
  buchstabPiece_prime_truncated_t12475 x k (Real.one_le_rpow hx (by positivity))

/-- Display 4.1 depends on the coefficients only through the dyadic window of the sum. -/
theorem meanValue41_of_eventually_eq_t12475 {ε : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, a x k = b x k)
    (hb : MeanValue41 ε b) : MeanValue41 ε a := by
  intro A hA
  obtain ⟨C, X, hC⟩ := hb A hA
  obtain ⟨Xeq, hXeq⟩ := eventually_atTop.mp h
  refine ⟨C, max X (max Xeq 1), fun x hx q hq hqA χ σ hσ => ?_⟩
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hxE : Xeq ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hsum (t : ℝ) :
      (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)) =
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hXeq x hxE k hk]
  have hint :
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖) =
      ∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖ := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hsum t]
  rw [hint]
  exact hC x hxX q hq hqA χ σ hσ

/-- LEAF. P0069 pages 24 and 26 to 41, displays 4.1, 4.7, 4.11, 4.12 and 4.25.
Class MEDIUM. Supply the retained regions and the five discarded masses jointly.
Every signed tapered piece has the mean value. The untruncated sum has the reference
density from page 33. Each piece supplies the Lemma 12 cutoffs or its own
band savings on both intervals. The short interval identity includes the outer sift
in the sealed target. -/
theorem leaf_selected_lower_buchstab_data (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
    ∃ (w : ℝ) (D4 : (Fin 4 → ℝ) → Prop) (D6 : (Fin 6 → ℝ) → Prop)
      (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (J : ℕ) (j : Fin J → ℕ)
      (R : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Prop)
      (z : (i : Fin J) → ℝ → (Fin (j i + 1) → ℕ) → Fin (j i + 1) → ℝ)
      (γ : Fin J → ℝ → ℝ) (d2 d3 d4 gamma d6 : ℝ),
      let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
      let trunc i := buchstabPiece (j i) (R i) (z i)
        (fun x n t => Decomp528a.truncatedRough n t (γ i x))
      let band i := buchstabPiece (j i) (R i) (z i)
        (fun x n t => Decomp528a.roughBand n t (γ i x))
      (∀ a, D4 a → lowerDiscard4 w a) ∧ (∀ i, j i ≤ 6) ∧
      (0 ≤ d2 ∧ d2 < 0.0003) ∧ (0 ≤ d3 ∧ d3 < 0.002) ∧
      (0 ≤ d4 ∧ d4 < 0.002) ∧ (0 ≤ gamma ∧ gamma < 0.0003) ∧
      (0 ≤ d6 ∧ d6 < 0.0001) ∧
      (∀ᶠ x : ℝ in atTop, ∀ i, 1 ≤ γ i x) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        section4SiftedFamily (lowerCoefficient D4 D6 z6) x k =
          ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) x k)) ∧
      ReferenceDensity (1 - (d2 + d3 + d4 + gamma + d6))
        (fun x k => ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k) ∧
      (∀ i, ((∀ᶠ x : ℝ in atTop, ∀ n, R i x n →
          z i x n (Fin.last (j i)) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
          (∀ᶠ x : ℝ in atTop, γ i x = x ^ (ε / 12))) ∨
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, band i x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, band i x k) ≤
            C * referenceWidth x * Real.log x ^ (-A))) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro ε hε hεη
  refine ⟨0, (fun _ => False), (fun _ => False), (fun _ _ => (0 : ℝ)),
    1, (fun _ => 0), (fun _ _ n => (n 0).Prime), (fun _ _ _ _ => (1 : ℝ)),
    (fun _ x => x ^ (ε / 12)), 0, 0, 0, 0, 0, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact ha.elim
  · intro i
    simp
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨le_rfl, by norm_num⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx i
    exact Real.one_le_rpow hx (by positivity)
  · filter_upwards [lowerCoefficient_empty_sifted_on_left_t12475 (fun _ _ => (0 : ℝ))
      (show ε < 9 / 20 by linarith)] with x hx k hk
    rw [hx k hk]
    simp only [Fin.sum_univ_one, pow_zero, one_mul]
    exact (buchstabPiece_prime_raw_t12475 x k).symm
  · intro i
    -- Dummy witness: the truncated tapered piece is the tapered prime indicator
    -- once x is at least 1. Display 4.1 for that family is the remaining analytic step.
    apply meanValue41_of_eventually_eq_t12475
      (b := fun x k => Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx k hk
      have hγ : 1 ≤ x ^ (ε / 12) := Real.one_le_rpow hx (by positivity)
      simp only [pow_zero, one_mul, Decomp528a.tapered]
      have hpiece :
          buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
            (fun y n t => Decomp528a.truncatedRough n t (y ^ (ε / 12))) x k =
          buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
            (fun _ n t => Decomp528a.truncatedRough n t (x ^ (ε / 12))) x k :=
        rfl
      rw [hpiece, buchstabPiece_prime_truncated_t12475 x k hγ]
    · -- Display 4.1 for the tapered prime indicator. Remaining analytic step.
      sorry
  · -- Reference density one of the raw prime piece, from Siegel Walfisz on I1.
    have hfun :
        (fun x k =>
          buchstabPiece 0 (fun _ n => (n 0).Prime) (fun _ _ _ => (1 : ℝ))
            (fun _ n t => siftedWeight n ⌈t⌉₊) x k) =
          fun _ k => Decomp132.primeWeight k := by
      funext x k
      exact buchstabPiece_prime_raw_t12475 x k
    simpa [hfun] using prime_density_I1_t12475
  · intro i
    left
    constructor
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx n hn
      exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx) _)
    · exact Eventually.of_forall fun _ => rfl

/-- P0069 pages 24 to 41, the lower supply from the selected Buchstab regions.
CONDITIONAL on Theorem 4 and the selected region estimates. -/
theorem lower_mean_value_supply_split (h4 : Thm4.Theorem4Paper) :
    ∃ B0 η : ℝ, 0 < B0 ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (u0 : ℝ) (c0 b : ℝ → ℕ → ℝ),
        0.9953 < u0 ∧ u0 ≤ 1 ∧
        (∃ C : ℝ, ∀ x k, |section4SiftedFamily c0 x k| ≤
          C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        MeanValue41 ε b ∧ ReferenceDensity u0 b ∧
        ShortApproximation ε (section4SiftedFamily c0) b ∧
        ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ k ∈ leftInterval ε x, section4SiftedFamily c0 x k ≤ primeWeight k := by
  obtain ⟨η, hη, supply⟩ := leaf_selected_lower_buchstab_data h4
  refine ⟨8, min η (1 / 10), by norm_num, lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη
  have hεband : ε < 1 / 10 := hεη.trans_le (min_le_right _ _)
  have hεsmall : ε < 9 / 20 := hεband.trans (by norm_num)
  obtain ⟨w, D4, D6, z6, J, j, R, z, γ, d2, d3, d4, gamma, d6, _, hj,
    h2, h3, h4loss, hg, h6, hγ, hraw, hmv, hd, hband_piece⟩ :=
    supply ε hε (hεη.trans_le (min_le_left _ _))
  let c := lowerCoefficient D4 D6 z6
  let raw i := buchstabPiece (j i) (R i) (z i) (fun _ n t => siftedWeight n ⌈t⌉₊)
  let trunc i := buchstabPiece (j i) (R i) (z i)
    (fun x n t => Decomp528a.truncatedRough n t (γ i x))
  let band i := buchstabPiece (j i) (R i) (z i)
    (fun x n t => Decomp528a.roughBand n t (γ i x))
  let a x k := ∑ i : Fin J, (-1 : ℝ) ^ j i * raw i x k
  let b x k := ∑ i : Fin J, (-1 : ℝ) ^ j i * trunc i x k
  let u := 1 - (d2 + d3 + d4 + gamma + d6)
  have hm := leaf_lower_density_margin h2 h3 h4loss hg h6
  let I₁ (x : ℝ) := Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊
  have gather (I : ℝ → Finset ℕ) (W : ℝ → ℝ) (A : ℝ)
      (hpieces : ∀ i : Fin J, ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ I x, band i x k) ≤ C * W x * Real.log x ^ (-A)) :
      ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ I x, ∑ i : Fin J, band i x k) ≤ C * W x * Real.log x ^ (-A) := by
    choose C X hC using hpieces
    have hEv : ∀ᶠ x : ℝ in atTop, ∀ i : Fin J,
        (∑ k ∈ I x, band i x k) ≤ C i * W x * Real.log x ^ (-A) :=
      eventually_all.mpr (fun i => eventually_atTop.mpr ⟨X i, hC i⟩)
    obtain ⟨X₀, hX⟩ := eventually_atTop.mp hEv
    refine ⟨∑ i, C i, X₀, fun x hx => ?_⟩
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Fin J, C i * W x * Real.log x ^ (-A) :=
        Finset.sum_le_sum fun i _ => hX x hx i
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
  have hpieces (i : Fin J) :
      (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ leftInterval ε x, band i x k) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
      (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        (∑ k ∈ I₁ x, band i x k) ≤ C * referenceWidth x * Real.log x ^ (-A)) := by
    rcases hband_piece i with ⟨hcut, hsize⟩ | hbound
    · constructor <;> intro A hA
      · obtain ⟨C, X, hX⟩ := leaf_buchstab_piece_short_band (j i) (R i) (z i)
          hε hεband hcut A hA
        refine ⟨C, eventually_atTop.mp ?_⟩
        filter_upwards [hsize, eventually_ge_atTop X] with x hsize hx
        simpa only [band, buchstabPiece, hsize] using hX x hx
      · obtain ⟨C, X, hX⟩ := leaf_buchstab_piece_reference_band (j i) (R i) (z i)
          hε hεband hcut A hA
        refine ⟨C, eventually_atTop.mp ?_⟩
        filter_upwards [hsize, eventually_ge_atTop X] with x hsize hx
        simpa only [I₁, band, buchstabPiece, hsize] using hX x hx
    · exact hbound
  have hshort (A : ℝ) (hA : 0 < A) :=
    gather (leftInterval ε) (fun x => x ^ (11 / 20 + ε)) A (fun i => (hpieces i).1 A hA)
  have href (A : ℝ) (hA : 0 < A) :=
    gather I₁ referenceWidth A (fun i => (hpieces i).2 A hA)
  have hp : ∀ᶠ x : ℝ in atTop, ∀ k, |a x k - b x k| ≤ ∑ i : Fin J, band i x k := by
    filter_upwards [hγ] with x hx k
    dsimp only [a, b]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact leaf_buchstab_piece_band (j i) (R i) (z i) x k (hx i)
  obtain ⟨Xp, hXp⟩ := eventually_atTop.mp hp
  obtain ⟨Xa, hXa⟩ := eventually_atTop.mp hraw
  have hsb : ShortApproximation ε (section4SiftedFamily c) b := by
    intro A hA
    obtain ⟨C, X, hX⟩ := hshort A hA
    refine ⟨C, max X (max Xa Xp), ?_⟩
    intro x hx
    have htail := (le_max_right X (max Xa Xp)).trans hx
    refine (Finset.sum_le_sum (fun k hk => ?_)).trans (hX x ((le_max_left _ _).trans hx))
    change |section4SiftedFamily c x k - b x k| ≤ ∑ i : Fin J, band i x k
    rw [hXa x ((le_max_left _ _).trans htail) k hk]
    exact hXp x ((le_max_right _ _).trans htail) k
  have hdb : ReferenceDensity u (Decomp528a.tapered b) := by
    apply Decomp528a.referenceDensity_tapered
    apply Decomp528a.referenceDensity_of_error (a := a) hd
    intro A hA
    obtain ⟨C, X, hX⟩ := href A hA
    refine ⟨C, max X Xp, fun x hx => ?_⟩
    exact (Finset.sum_le_sum (fun k _ => hXp x ((le_max_right _ _).trans hx) k)).trans
      (hX x ((le_max_left _ _).trans hx))
  have hv : MeanValue41 ε (Decomp528a.tapered b) := by
    have he : Decomp528a.tapered b = fun x k =>
        ∑ i : Fin J, (-1 : ℝ) ^ j i * Decomp528a.tapered (trunc i) x k := by
      funext x k
      simp only [Decomp528a.tapered, b, Finset.mul_sum, mul_left_comm]
    rw [he]
    exact leaf_lower_meanValue_sum Finset.univ hεsmall _ fun i _ => hmv i
  have hb : ∀ x k, |b x k| ≤ (J : ℝ) * (k.divisors.card : ℝ) ^ (8 : ℝ) := by
    intro x k
    change |∑ i : Fin J, (-1 : ℝ) ^ j i * trunc i x k| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin J, (k.divisors.card : ℝ) ^ (8 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hi := leaf_buchstab_piece_divisor_bound (j i) (R i) (z i)
          (fun x n t => Decomp528a.truncatedRough n t (γ i x))
          (fun x n t => Decomp528a.truncatedRough_bound n t (γ i x)) x k
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        by_cases hk : k = 0
        · subst k
          simp [trunc, buchstabPiece]
        · have hcard : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
          exact hi.trans (pow_le_pow_right₀ hcard (by have := hj i; omega))
      _ = _ := by simp
  have hc : ∃ C : ℝ, ∀ x k, |section4SiftedFamily c x k| ≤ C * (k.divisors.card : ℝ) ^ (8 : ℝ) := by
    refine ⟨3, fun x k => ?_⟩
    have h := leaf_lower_sifted_divisor_bound D4 D6 z6 x k
    by_cases hk : k = 0
    · subst k
      simp [c, section4SiftedFamily, lowerCoefficient]
    have hcard : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hcard (by norm_num)) (by norm_num))
  refine ⟨u, c, Decomp528a.tapered b, hm.1, hm.2, hc,
    ⟨J, Decomp528a.tapered_divisor_bound hb⟩, hv, hdb, ?_,
    leaf_lower_sifted_minorant D4 D6 z6 hεsmall⟩
  intro A hA
  obtain ⟨C, X, hX⟩ := hsb A hA
  obtain ⟨Xt, ht⟩ := eventually_atTop.mp (Decomp528a.taper_one_left hεsmall)
  refine ⟨C, max X Xt, fun x hx => ?_⟩
  refine Eq.trans_le ?_ (hX x ((le_max_left _ _).trans hx))
  apply Finset.sum_congr rfl
  intro k hk
  rw [Decomp528a.tapered, ht x ((le_max_right _ _).trans hx) k hk, one_mul]

end LeanLab.BHP1997.LowerSupply795

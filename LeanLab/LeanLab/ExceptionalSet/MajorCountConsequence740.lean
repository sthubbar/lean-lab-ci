import LeanLab.ExceptionalSet.Feed1122MajorArcCountPower

/-!
Bhowmik and Grimmelt pages 4 and 17. Comparison of the finite prime convolution
with the paper's weighted representation function on the natural numbers.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Finset ArithmeticFunction LeanLab.ExceptionalSet.MV

/-- On n at most x the cyclic convolution counts each ordered prime pair exactly
once. Allowing prime powers in both positions increases its norm bound to r2. -/
theorem prime_convolution_le_r2 {n x : ℕ} (hn : n ≤ x) :
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖ ≤ r2 n := by
  classical
  let M := Mx x
  have hM : 2 * x < M := by dsimp [M, Mx]; omega
  have hnM : n < M := by omega
  let S := (range (n + 1)).image (fun k : ℕ => (k : ZMod M))
  have hsupport (j : ZMod M) (hj : j ∉ S) :
      logPrimes x j * logPrimes x ((n : ZMod M) - j) = 0 := by
    by_contra h
    have hxj : j.val ≤ x := by
      by_contra hc
      exact h (by simp [logPrimes, hc])
    have hxk : ((n : ZMod M) - j).val ≤ x := by
      by_contra hc
      exact h (by simp [logPrimes, hc])
    have hlt : j.val + ((n : ZMod M) - j).val < M := by omega
    have he := ZMod.val_add_of_lt (a := j) (b := (n : ZMod M) - j) hlt
    rw [add_sub_cancel, ZMod.val_natCast_of_lt hnM] at he
    exact hj (mem_image.mpr ⟨j.val, mem_range.mpr (by omega), ZMod.natCast_zmod_val _⟩)
  rw [← Finset.sum_subset (subset_univ S) (fun j _ hj => hsupport j hj)]
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod M)) (range (n + 1)) := by
    intro a ha b hb hab
    have hav : a < M := by have := mem_range.mp ha; omega
    have hbv : b < M := by have := mem_range.mp hb; omega
    simpa [ZMod.val_natCast_of_lt hav, ZMod.val_natCast_of_lt hbv] using congrArg ZMod.val hab
  rw [show S = _ from rfl, sum_image hinj]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := by have := mem_range.mp hk; omega
  have h1 : k < M := by omega
  have h2 : n - k < M := by omega
  have hterm (u : ℕ) (hu : u < M) : ‖logPrimes x (u : ZMod M)‖ ≤ vonMangoldt u := by
    simp only [logPrimes, ZMod.val_natCast_of_lt hu]
    split_ifs with hp
    · rw [vonMangoldt_apply_prime hp.1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_natCast_nonneg _)]
    · simp
  rw [← Nat.cast_sub hkn, norm_mul]
  exact mul_le_mul (hterm k h1) (hterm (n-k) h2) (norm_nonneg _) vonMangoldt_nonneg

open Filter ZMod LeanLab.Routes.R0001

/-- The number of even arguments with weighted convolution at most x over eight
exceeds the fixed quarter major arc count by at most a sublinear power. -/
theorem small_convolution_count_le_major_count_add_power :
    ∃ (θ C : ℝ) (X0 : ℕ), 0 < θ ∧ θ < 1 ∧ 0 ≤ C ∧ 1 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        let W := Icc (x / 2 + 1) x
        let m := minorArcs x ((x : ℝ) ^ (1 / 10 : ℝ))
        ((W.filter (fun n : ℕ => Even n ∧
          ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
            ≤ (x : ℝ) / 8)).card : ℝ) ≤
        ((W.filter (fun n : ℕ => Even n ∧ ‖majorPart (logPrimes x) m (n : ZMod (Mx x))‖
          ≤ (Mx x : ℝ) * x / 4)).card : ℝ) + C * (x : ℝ) ^ θ := by
  classical
  obtain ⟨θ, C, X0, hθ, hθ', hC, hX0, hcount⟩ := minor_large_count_power
  refine ⟨θ, C, X0, hθ, hθ', hC, hX0, ?_⟩
  intro x hx
  dsimp only
  let m := minorArcs x ((x : ℝ) ^ (1 / 10 : ℝ))
  let W := Icc (x / 2 + 1) x
  let Φ := logPrimes x
  let R (n : ℕ) := ∑ j : ZMod (Mx x), Φ j * Φ ((n : ZMod (Mx x)) - j)
  let A := W.filter (fun n : ℕ => Even n ∧ ‖R n‖ ≤ (x : ℝ) / 8)
  let B := W.filter (fun n : ℕ => Even n ∧ ‖majorPart Φ m (n : ZMod (Mx x))‖ ≤ (Mx x : ℝ) * x / 4)
  let D := W.filter (fun n : ℕ => (Mx x : ℝ) * x / 8 ≤ ‖minorPart Φ m (n : ZMod (Mx x))‖)
  have hsub : A ⊆ B ∪ D := by
    intro n hn
    obtain ⟨hnW, he, hR⟩ := mem_filter.mp hn
    by_cases hd : (Mx x : ℝ) * x / 8 ≤ ‖minorPart Φ m (n : ZMod (Mx x))‖
    · exact mem_union_right _ (mem_filter.mpr ⟨hnW, hd⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨hnW, he, ?_⟩
    have hid : majorPart Φ m (n : ZMod (Mx x)) + minorPart Φ m (n : ZMod (Mx x)) =
        (Mx x : ℂ) * R n := by
      unfold majorPart minorPart R
      rw [add_comm, sum_add_sum_compl, sum_dft_sq]
    have hnorm := norm_sub_le ((Mx x : ℂ) * R n) (minorPart Φ m (n : ZMod (Mx x)))
    rw [← hid, add_sub_cancel_right, hid, norm_mul, Complex.norm_natCast] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (Mx x) (α := ℝ))
    push Not at hd
    linarith only [hnorm, hmul, hd]
  have hcard : A.card ≤ B.card + D.card := (card_le_card hsub).trans (card_union_le B D)
  have hcard' : (A.card : ℝ) ≤ (B.card : ℝ) + D.card := by exact_mod_cast hcard
  exact hcard'.trans (add_le_add le_rfl (hcount x hx))

/-- On each late window and for every small modulus, the multiples with large weighted
representation and the small major arc arguments together number at least x over 8q. -/
theorem progression_count_le_large_r2_add_small_major :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ (x:ℝ)^σ →
      (x:ℝ)/(8*q) ≤ (((Icc (x/2+1) x).filter (fun n => 2*q ∣ n ∧ (x:ℝ)/8 < r2 n)).card : ℝ) + (((Icc (x/2+1) x).filter (fun n : ℕ => Even n ∧
        ‖majorPart (logPrimes x) (minorArcs x ((x:ℝ)^(1/10:ℝ))) (n : ZMod (Mx x))‖
          ≤ (Mx x : ℝ)*x/4)).card : ℝ) := by
  classical
  obtain ⟨θ, C, X₀, hθ₀, hθ, hC, hX₀, hconv⟩ := small_convolution_count_le_major_count_add_power
  let σ := (1-θ)/2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ' : 0 < 1 - (θ + σ) := by dsimp [σ]; linarith
  have ht := ((tendsto_rpow_atTop hσ').comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (8*(C+1))
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [ht, eventually_ge_atTop X₀] with x hx hx₀
  intro q hq hqσ
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hX₀.trans hx₀
  have hx0 : (0 : ℝ) < x := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let k := x / (4*q)
  have hlow : 4*q*k ≤ x := by rw [mul_comm]; exact Nat.div_mul_le_self x (4*q)
  have hhigh : x < 4*q*(k+1) := by
    have hh := Nat.lt_mul_div_succ x (show 0 < 4*q by omega)
    simpa [k, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh
  let W := Icc (x/2+1) x
  let good := W.filter (fun n => 2*q ∣ n ∧ (x:ℝ)/8 < r2 n)
  let small := W.filter (fun n : ℕ => Even n ∧
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x))-j)‖ ≤ (x:ℝ)/8)
  have hk : k ≤ (good ∪ small).card := by
    calc k = (range k).card := (card_range k).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun i => 2*q*(k+i+1))
        · intro i hi
          have hi' := mem_range.mp hi
          have h₁ := Nat.mul_le_mul_left (2*q) (show k+1 ≤ k+i+1 by omega)
          have h₂ := Nat.mul_le_mul_left (2*q) (show k+i+1 ≤ 2*k by omega)
          have hm : 2*q*(k+i+1) ∈ Icc (x/2+1) x := by
            apply mem_Icc.mpr
            constructor
            · have hlt : x < 2*(2*q*(k+i+1)) := by linarith only [hhigh,h₁]
              omega
            · linarith only [hlow,h₂]
          by_cases hr : (x:ℝ)/8 < r2 (2*q*(k+i+1))
          · exact mem_union_left _ (mem_filter.mpr ⟨hm, dvd_mul_right _ _, hr⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hm, ⟨q*(k+i+1), by ring⟩,
              (prime_convolution_le_r2 (mem_Icc.mp hm).2).trans (le_of_not_gt hr)⟩)
        · intro i _ j _ heq
          have he := Nat.eq_of_mul_eq_mul_left (show 0 < 2*q by omega) heq
          omega
  have hcount := hconv x hx₀
  dsimp only at hcount
  have hk' : (k : ℝ) ≤ (good.card : ℝ) + small.card := by exact_mod_cast hk.trans (card_union_le good small)
  change (small.card : ℝ) ≤ _ at hcount
  change (x:ℝ)/(8*q) ≤ (good.card:ℝ) + _
  change 8*(C+1) < (x:ℝ)^(1-(θ+σ)) at hx
  rw [Real.rpow_sub hx0, Real.rpow_one, lt_div_iff₀ (Real.rpow_pos_of_pos hx0 _),
    Real.rpow_add hx0] at hx
  have hpow := Real.one_le_rpow hx1 hθ₀.le
  have hsmall : 8*(q:ℝ)*(1+C*(x:ℝ)^θ) ≤ x := by
    calc _ ≤ (8*(x:ℝ)^σ)*((C+1)*(x:ℝ)^θ) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hqσ (by norm_num))
                  (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [hx]
  have hfloor : (x:ℝ)/(4*q) < k+1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (by simpa only [mul_comm (4*q)] using hhigh : x < (k+1)*(4*q))
  have hminor : 1+C*(x:ℝ)^θ ≤ x/(8*q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hsmall]
  have htwice : (x:ℝ)/(4*q) = 2*(x/(8*q)) := by ring
  linarith only [hfloor, htwice, hminor, hk', hcount]

end LeanLab.ExceptionalSet.BG2026

/-
P0069, pages 26, 27 and 32, displays 4.14 and 4.25.
Algebra of a retained Buchstab product and its final factor.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_Decomp312a_lower_mean_value_supply

namespace LeanLab.BHP1997.LowerSupply795

open Classical Filter
open DecompC165b Decomp312c MinorantDefs1208 Task308
open scoped BigOperators

/-- P0069 page 32, display 4.25. A signed raw piece over logarithmic
coordinates is the Buchstab sum with the same region and cutoffs. -/
theorem signed_raw_piece_eq_buchstabSum (j : ℕ) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ j *
      buchstabPiece j (fun y n => R (fun i => Real.log (n i.castSucc : ℝ) / Real.log y))
        (fun _ => z) (fun _ n t => siftedWeight n ⌈t⌉₊) x k =
      buchstabSum j R z x k := by
  unfold buchstabPiece buchstabSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Fin.prod_univ_castSucc (fun i => roughIndicator (n i) ⌈z n i⌉₊)]
  rfl

/-- P0069 pages 27 and 32, displays 4.14 and 4.25. Lowering the final
cutoff subtracts the sum over removed prime divisors of the final factor. -/
theorem buchstabPiece_last_buchstab (j : ℕ) (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin j → ℝ)
    (w Z : (Fin (j + 1) → ℕ) → ℕ) (x : ℝ) (k : ℕ)
    (hle : ∀ n, R x n → w n ≤ Z n) :
    buchstabPiece j R (fun y n => Fin.snoc (z y n) (Z n : ℝ))
      (fun _ n t => siftedWeight n ⌈t⌉₊) x k =
      buchstabPiece j R (fun y n => Fin.snoc (z y n) (w n : ℝ))
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k -
      ∑ n ∈ (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
          (fun n => (∏ i, n i) = k ∧ R x n),
        (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i⌉₊) *
          ∑ p ∈ (Z n).primesBelow.filter (fun p => w n ≤ p ∧ p ∣ n (Fin.last j)),
            siftedWeight (n (Fin.last j) / p) p := by
  unfold buchstabPiece
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.ceil_natCast]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← mul_sub]
  exact congrArg (fun a : ℝ => (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i⌉₊) * a)
    (rough_buchstab_finite _ _ _ (hle n (Finset.mem_filter.mp hn).2.2))

/-- P0069 page 26 and page 32 display 4.25. If the final cutoff is at
most one throughout the piece, its divisor band is empty and truncation
leaves the raw coefficient unchanged. -/
theorem buchstabPiece_truncation_of_last_cutoff_le_one (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ)
    {γ : ℝ} (hγ : 1 ≤ γ) (hz : ∀ n, R x n → z x n (Fin.last j) ≤ 1) :
    buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t γ) x k = 0 ∧
    buchstabPiece j R z (fun _ n t => Decomp528a.truncatedRough n t γ) x k =
      buchstabPiece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k := by
  have hband : buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t γ) x k = 0 := by
    unfold buchstabPiece
    apply Finset.sum_eq_zero
    intro n hn
    have hupper :=
      mul_le_of_le_one_right (show 0 ≤ γ by linarith) (hz n (Finset.mem_filter.mp hn).2.2)
    have hempty :
        ((Nat.gcd (n (Fin.last j)) (Thm2.primorialBelow (z x n (Fin.last j)))).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z x n (Fin.last j))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d _ hd
      exact (not_lt_of_ge (hupper.trans hd.1)) hd.2
    dsimp only
    simp only [Decomp528a.roughBand, hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  refine ⟨hband, ?_⟩
  have h := leaf_buchstab_piece_band j R z x k hγ
  rw [hband] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm

/-- Audit of the unit factors suggested for the page 32 product. The
first factor still carries its original sift when the final factor is
truncated. -/
theorem buchstabPiece_two_unit_factors (t : ℝ → ℕ) (v : ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    buchstabPiece 2 (fun _ n => n 1 = 1 ∧ n 2 = 1)
      (fun y _ i => if i = 0 then (t y : ℝ) else v) weight x k =
      siftedWeight k (t x) * weight x 1 v := by
  let n : Fin 3 → ℕ := ![k, 1, 1]
  have hk_mem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
  have h1_mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk
  unfold buchstabPiece
  refine (Finset.sum_eq_single n ?_ ?_).trans ?_
  · intro m hm hmn
    simp only [Finset.mem_filter] at hm
    obtain ⟨_, hp, hm1, hm2⟩ := hm
    rw [Fin.prod_univ_three, hm1, hm2, mul_one, mul_one] at hp
    exact (hmn (funext (fun i => by fin_cases i <;> simp [n, hp, hm1, hm2]))).elim
  · intro hn
    exfalso
    apply hn
    simp only [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [n, hk_mem, h1_mem]
    · simp [n, Fin.prod_univ_three]
  · rw [Fin.prod_univ_two]
    simp [n, siftedWeight, show (0 : Fin 2).castSucc = 0 by decide,
      show (1 : Fin 2).castSucc = 1 by decide, show Fin.last 2 = (2 : Fin 3) by decide]

/-- P0069 pages 32 and 33, display 4.25. Empty discarded regions
leave the raw prime sieve coefficient at every positive index. -/
theorem lowerCoefficient_empty_discards (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ)
    (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    lowerCoefficient (fun _ => False) (fun _ => False) z6 x k = lowerRho x k := by
  simp [lowerCoefficient, hk, lowerMinorant, buchstabSum]

/-- P0069 page 32, display 4.24. Between the square root of x and x,
at indices at least two, the top sieve is the prime indicator. -/
theorem lowerRho_eq_primeWeight {x : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hsqrt : Real.sqrt x < (k : ℝ)) (hx : (k : ℝ) ≤ x) :
    lowerRho x k = Decomp132.primeWeight k := by
  by_cases hp : k.Prime
  · have hcut : topCut x ≤ k := Nat.succ_le_iff.mpr ((Nat.floor_lt' hp.ne_zero).mpr hsqrt)
    simp [lowerRho, roughIndicator, Decomp132.primeWeight, hp, hcut]
  · have hprime : Decomp132.primeWeight k = 0 := by simp [Decomp132.primeWeight, hp]
    refine le_antisymm (lowerRho_le_primeWeight hk hx) ?_
    rw [hprime]
    exact (roughIndicator_mem k (topCut x)).1

/-- The unit factor witness proposed for display 4.25 has a truncated
coefficient equal to zero at x equal to 16 and k equal to 4. -/
theorem proposed_unit_factor_truncation_at_four :
    buchstabPiece 2 (fun _ n => n 1 = 1 ∧ n 2 = 1)
      (fun x _ i => if i = 0 then (topCut x : ℝ) else 1 / 2)
      (fun _ n t => Decomp528a.truncatedRough n t 1) 16 4 = 0 := by
  have h := buchstabPiece_truncation_of_last_cutoff_le_one 2
    (fun _ n => n 1 = 1 ∧ n 2 = 1)
    (fun x _ i => if i = 0 then (topCut x : ℝ) else 1 / 2) 16 4
    (by norm_num : (1 : ℝ) ≤ 1) (by
      intro n _
      rw [ite_eq_right (show Fin.last 2 ≠ (0 : Fin 3) by decide)]
      norm_num)
  rw [h.2, buchstabPiece_two_unit_factors _ _ _ _ (by decide)]
  have hs : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hm : Nat.minFac 4 = 2 := by decide
  norm_num [topCut, hs, siftedWeight, hm]

/-- P0069 pages 25 to 27 and 32 to 33. With empty discarded regions,
the lower coefficient after the outer sieve is the prime indicator on
the short interval for all sufficiently large x. -/
theorem lowerCoefficient_empty_discards_sifted_on_left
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
  rw [lowerCoefficient_empty_discards z6 x hk0, lowerRho_eq_primeWeight hk2 hsqrt hhi]
  by_cases hp : k.Prime
  · simp [siftedWeight, hp, hc]
  · simp [Decomp132.primeWeight, hp]

/-- P0069 page 26, the band before display 4.11. With truncation length
one and last cutoff greater than one, the unit divisor is counted in every
summand's band. The band therefore bounds the whole truncated piece. -/
theorem buchstabPiece_truncation_at_one_le_band (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ)
    (hz : ∀ n, R x n → 1 < z x n (Fin.last j)) :
    buchstabPiece j R z (fun _ n t => Decomp528a.truncatedRough n t 1) x k ≤
      buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t 1) x k := by
  unfold buchstabPiece
  apply Finset.sum_le_sum
  intro n hn
  have hd : n (Fin.last j) ∈ k.divisors :=
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1 (Fin.last j)
  have hn0 := (Nat.pos_of_mem_divisors hd).ne'
  have hg : Nat.gcd (n (Fin.last j)) (Thm2.primorialBelow (z x n (Fin.last j))) ≠ 0 :=
    fun h => hn0 (Nat.gcd_eq_zero_iff.mp h).1
  have hp : 0 ≤ ∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊ := by
    apply Finset.prod_nonneg
    intro i _
    unfold siftedWeight
    split_ifs <;> norm_num
  dsimp only
  rw [Decomp528a.truncatedRough_at_one hn0]
  apply mul_le_mul_of_nonneg_left _ hp
  unfold Decomp528a.roughBand
  have hm := hz n (Finset.mem_filter.mp hn).2.2
  have hc : 0 < ((Nat.gcd (n (Fin.last j))
      (Thm2.primorialBelow (z x n (Fin.last j)))).divisors.filter
        (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 1 * z x n (Fin.last j))).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
      ⟨Nat.one_mem_divisors.mpr hg, by simpa using hm⟩⟩
  exact_mod_cast hc

/-- P0069 pages 24, 32 and 33. The top sieve has density one on the
reference interval conditional on the corresponding prime density. -/
theorem lowerRho_referenceDensity_of_prime
    (hprime : ReferenceDensity 1 (fun _ k => Decomp132.primeWeight k)) :
    ReferenceDensity 1 lowerRho := by
  apply Decomp528a.referenceDensity_of_error hprime
  intro A hA
  refine ⟨0, 4, fun x hx => ?_⟩
  rw [zero_mul, zero_mul]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hk0).mp hk'.1
  have hhi := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hk'.2
  have hwidth := Decomp528a.referenceWidth_lt_quarter (show 3 ≤ x by linarith)
  have hs : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_left (by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 4 by linarith)]
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  rw [lowerRho_eq_primeWeight hk2 (by linarith) hhi, sub_self, abs_zero]

/-- P0069 pages 27 and 32, displays 4.14 and 4.25. A Buchstab step on
the last coordinate gives a shallow term and a piece with one more
coordinate. The new prime is recorded before its sifted cofactor. -/
theorem buchstabPiece_lower_last_cutoff (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin j → ℝ)
    (w Z : (Fin (j + 1) → ℕ) → ℕ) (x : ℝ) (k : ℕ)
    (hle : ∀ n, R x n → w n ≤ Z n) :
    let p (m : Fin (j + 2) → ℕ) := m (Fin.last j).castSucc
    let merge (m : Fin (j + 2) → ℕ) :=
      Fin.snoc (fun i : Fin j => m i.castSucc.castSucc) (p m * m (Fin.last (j + 1)))
    buchstabPiece j R (fun y n => Fin.snoc (z y n) (Z n : ℝ))
      (fun _ n t => siftedWeight n ⌈t⌉₊) x k =
      buchstabPiece j R (fun y n => Fin.snoc (z y n) (w n : ℝ))
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k -
      buchstabPiece (j + 1)
        (fun y m => R y (merge m) ∧ (p m).Prime ∧ w (merge m) ≤ p m ∧ p m < Z (merge m))
        (fun y m => Fin.snoc (Fin.snoc (z y (merge m)) (1 : ℝ)) (p m : ℝ))
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k := by
  intro p merge
  rw [buchstabPiece_last_buchstab j R z w Z x k hle]
  congr 1
  let S := (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ R x n)
  let P (n : Fin (j + 1) → ℕ) :=
    (Z n).primesBelow.filter (fun q => w n ≤ q ∧ q ∣ n (Fin.last j))
  let split (n : Fin (j + 1) → ℕ) (q : ℕ) : Fin (j + 2) → ℕ :=
    Fin.snoc (Fin.snoc (Fin.init n) q) (n (Fin.last j) / q)
  have product_merge (m : Fin (j + 2) → ℕ) : (∏ i, merge m i) = ∏ i, m i := by
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [Fin.prod_univ_castSucc (fun i : Fin (j + 1) => m i.castSucc),
      Fin.prod_univ_castSucc (merge m)]
    simp [merge, p, mul_assoc]
  have divisors_of_product {r : ℕ} (n : Fin r → ℕ) (hk : k ≠ 0)
      (hn : (∏ i, n i) = k) : n ∈ Fintype.piFinset (fun _ => k.divisors) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_divisors.mpr ⟨hn ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i), hk⟩
  have split_merge (m : Fin (j + 2) → ℕ) (hp : (p m).Prime) :
      split (merge m) (p m) = m := by
    funext i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [split, merge, Nat.mul_div_cancel_left _ hp.pos]
    · refine Fin.lastCases ?_ (fun a => ?_) l
      · simp [split, p]
      · simp [split, merge]
  have merge_split (n : Fin (j + 1) → ℕ) {q : ℕ} (hq : q ∣ n (Fin.last j)) :
      merge (split n q) = n := by
    funext i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [merge, p, split]
      rw [mul_comm, Nat.div_mul_cancel hq]
    · simp [merge, split, Fin.init]
  have p_split (n : Fin (j + 1) → ℕ) (q : ℕ) : p (split n q) = q := by
    simp [p, split]
  unfold buchstabPiece
  change (∑ n ∈ S, (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i⌉₊) *
      (∑ q ∈ P n, siftedWeight (n (Fin.last j) / q) q)) = _
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma S P
    (fun a => (∏ i : Fin j, siftedWeight (a.1 i.castSucc) ⌈z x a.1 i⌉₊) *
      siftedWeight (a.1 (Fin.last j) / a.2) a.2)]
  symm
  refine Finset.sum_bij (fun m _ => ⟨merge m, p m⟩) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm
    obtain ⟨hd, hprod, hR, hprime, hw, hZ⟩ := hm
    have hk := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd (Fin.last (j + 1)))).2
    have hmerged := (product_merge m).trans hprod
    simp only [Finset.mem_sigma, S, P, Finset.mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨divisors_of_product _ hk hmerged, hmerged, hR⟩,
      ⟨⟨hZ, hprime⟩, hw,
        by simp [merge]⟩⟩
  · intro m hm n hn he
    simp only [Finset.mem_filter] at hm hn
    have hm' := split_merge m hm.2.2.2.1
    have hn' := split_merge n hn.2.2.2.1
    have hmerged : merge m = merge n := congrArg Sigma.fst he
    have hprime : p m = p n := congrArg (fun a : Σ _ : Fin (j + 1) → ℕ, ℕ => a.2) he
    exact hm'.symm.trans ((congrArg₂ split hmerged hprime).trans hn')
  · rintro ⟨n, q⟩ hn
    simp only [Finset.mem_sigma, S, P, Finset.mem_filter, Nat.mem_primesBelow] at hn
    obtain ⟨⟨hd, hprod, hR⟩, ⟨⟨hZ, hprime⟩, hw, hq⟩⟩ := hn
    have hk := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd (Fin.last j))).2
    have hmerge := merge_split n hq
    have hprime' := p_split n q
    have hprod' : (∏ i, split n q i) = k := by
      rw [← product_merge, hmerge, hprod]
    refine ⟨split n q, ?_, Sigma.ext hmerge ?_⟩
    · simp only [Finset.mem_filter, hmerge, hprime']
      exact ⟨divisors_of_product _ hk hprod', hprod', hR, hprime, hw, hZ⟩
    · simpa using hprime'
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hp := hm.2.2.2.1
    have hone : siftedWeight (p m) 1 = 1 := by
      simp [siftedWeight, hp, hp.one_lt.le]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.ceil_natCast]
    rw [Fin.prod_univ_castSucc]
    simp [merge, p, hone, Nat.mul_div_cancel_left _ hp.pos]

/-- P0069 page 32, display 4.25 at depth zero. The only factor is the
index itself. -/
theorem buchstabPiece_zero_depth (t : ℝ) (weight : ℝ → ℕ → ℝ → ℝ)
    (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    buchstabPiece 0 (fun _ _ => True) (fun _ _ _ => t) weight x k = weight x k t := by
  let n : Fin 1 → ℕ := fun _ => k
  unfold buchstabPiece
  refine (Finset.sum_eq_single n ?_ ?_).trans ?_
  · intro m hm hmn
    simp only [Finset.mem_filter] at hm
    have hp : m 0 = k := (Fin.prod_univ_one m).symm.trans hm.2.1
    exact (hmn (funext fun i => by fin_cases i; exact hp)).elim
  · intro hn
    exfalso
    apply hn
    simp only [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr ?_, by simp [n]⟩
    intro i
    exact Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩
  · simp [n]

/-- P0069 page 32, display 4.24. The two initial Buchstab decompositions
give the three raw pieces in the product representation of display 4.25. -/
theorem lowerRho_eq_three_raw_pieces (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (hle : lowCut x ≤ topCut x) :
    let region1 (n : Fin 2 → ℕ) :=
      (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x
    let region2 (n : Fin 3 → ℕ) :=
      (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x ∧
      (n 1).Prime ∧ lowCut x ≤ n 1 ∧ n 1 < n 0
    let raw (j : ℕ) (R : (Fin (j + 1) → ℕ) → Prop)
        (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) :=
      buchstabPiece j (fun _ => R) (fun _ => z)
        (fun _ n t => siftedWeight n ⌈t⌉₊) x k
    lowerRho x k =
      raw 0 (fun _ => True) (fun _ _ => (lowCut x : ℝ)) -
        raw 1 region1 (fun _ => ![1, (lowCut x : ℝ)]) +
        raw 2 region2 (fun n => ![1, 1, (n 1 : ℝ)]) := by
  intro region1 region2 raw
  have snoc0 (t : ℝ) : Fin.snoc (fun _ : Fin 0 => 0) t = fun _ => t := by
    funext i
    fin_cases i
    rfl
  have snoc1 (t : ℝ) : Fin.snoc (fun _ : Fin 1 => 1) t = ![1, t] := by
    funext i
    fin_cases i <;> rfl
  have snoc2 (t : ℝ) : Fin.snoc (![1, 1] : Fin 2 → ℝ) t = ![1, 1, t] := by
    funext i
    fin_cases i <;> rfl
  have hp0 : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
  have hp1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have hm0 (m : Fin 3 → ℕ) :
      @Fin.snoc 1 (fun _ : Fin 2 => ℕ) (fun i => m i.castSucc.castSucc)
        (m 1 * m (Fin.last 2)) 0 = m 0 := rfl
  have h₀ (t : ℕ) :
      raw 0 (fun _ => True) (fun _ _ => (t : ℝ)) = siftedWeight k t := by
    dsimp only [raw]
    rw [buchstabPiece_zero_depth _ _ _ hk, Nat.ceil_natCast]
  have h₁ := buchstabPiece_lower_last_cutoff 0 (fun _ _ => True) (fun _ _ _ => 0)
    (fun _ => lowCut x) (fun _ => topCut x) x k (fun _ _ => hle)
  have first : lowerRho x k =
      raw 0 (fun _ => True) (fun _ _ => (lowCut x : ℝ)) -
        raw 1 region1 (fun n => ![1, (n 0 : ℝ)]) := by
    rw [show lowerRho x k = siftedWeight k (topCut x) from rfl, ← h₀ (topCut x)]
    dsimp only [raw, region1]
    dsimp only at h₁
    simpa only [true_and, snoc0, snoc1, hp0] using h₁
  have h₂ := buchstabPiece_lower_last_cutoff 1 (fun _ => region1) (fun _ _ _ => 1)
    (fun _ => lowCut x) (fun n => n 0) x k (fun _ h => h.2.1)
  have second : raw 1 region1 (fun n => ![1, (n 0 : ℝ)]) =
      raw 1 region1 (fun _ => ![1, (lowCut x : ℝ)]) -
        raw 2 region2 (fun n => ![1, 1, (n 1 : ℝ)]) := by
    dsimp only [raw, region1, region2]
    dsimp only [region1] at h₂
    simpa only [and_assoc, hm0, hp1, snoc1, snoc2] using h₂
  rw [first, second]
  ring

/-- P0069 page 32, choosing a coordinate to decompose in display 4.25.
A permutation of the factors preserves the raw piece when it carries the
region and all cutoffs along with the indices. -/
theorem buchstabPiece_raw_reindex (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (π : Equiv.Perm (Fin (j + 1))) (x : ℝ) (k : ℕ) :
    buchstabPiece j (fun y n => R y (n ∘ π))
      (fun y n i => z y (n ∘ π) (π.symm i))
      (fun _ n t => siftedWeight n ⌈t⌉₊) x k =
      buchstabPiece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k := by
  unfold buchstabPiece
  refine Finset.sum_bij (fun n _ => n ∘ π) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn ⊢
    exact ⟨fun i => hn.1 (π i), (Equiv.prod_comp π n).trans hn.2.1, hn.2.2⟩
  · intro n _ m _ h
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (π.symm i)
  · intro m hm
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hm
    have h : (m ∘ π.symm) ∘ π = m := by
      funext i
      simp
    refine ⟨m ∘ π.symm, ?_, h⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, h]
    exact ⟨fun i => hm.1 (π.symm i), (Equiv.prod_comp π.symm m).trans hm.2.1, hm.2.2⟩
  · intro n _
    dsimp only
    rw [← Fin.prod_univ_castSucc (fun i => siftedWeight (n i) ⌈z x (n ∘ π) (π.symm i)⌉₊),
      ← Fin.prod_univ_castSucc (fun i => siftedWeight ((n ∘ π) i) ⌈z x (n ∘ π) i⌉₊)]
    calc
      _ = ∏ i, siftedWeight (n (π i)) ⌈z x (n ∘ π) (π.symm (π i))⌉₊ :=
        (Equiv.prod_comp π (fun i => siftedWeight (n i) ⌈z x (n ∘ π) (π.symm i)⌉₊)).symm
      _ = _ := by simp

/-- P0069 pages 12 and 34, the short final factor in Lemma 17a.
For the prescribed subproduct and final factor lengths, the three grouped
exponents obey the numerical conditions 3.6 and 3.7 of Theorem 4. -/
theorem lemma17a_short_final_factor_exponents {a r θ ε : ℝ}
    (ha : 0.4 ≤ a ∧ a ≤ 0.46) (hr : 0.1 ≤ r ∧ r ≤ 0.14)
    (hε : 0 < ε) (hθ : 0.55 + ε ≤ θ) (hθu : θ < 7 / 12) :
    0.4 ≤ 1 - a - r ∧ 1 - a - r ≤ 0.5 ∧
      1 / 2 + ε < θ ∧ θ < 7 / 12 ∧
      |a - (1 - a - r)| < 2 * θ - 1 - ε ∧
      1 - (a + (1 - a - r)) < Thm4.gam θ - ε := by
  refine ⟨by linarith [ha.2, hr.2], by linarith [ha.1, hr.1], by linarith, hθu,
    abs_lt.mpr ⟨by linarith [ha.1, hr.1], by linarith [ha.2, hr.2]⟩, ?_⟩
  rw [show 1 - (a + (1 - a - r)) = r by ring, lt_sub_iff_add_lt,
    Thm4.gam, lt_min_iff, lt_min_iff]
  exact ⟨by linarith [hr.2], by linarith [hr.2], by linarith [hr.2]⟩

/-- P0069 page 26, display 4.7, and page 32, display 4.25. A raw,
truncated or band weight over a two-factor dyadic box is the finite
convolution with the corresponding last weight. -/
theorem buchstabPiece_eq_finiteConvolution_of_box (M N : ℝ)
    (u v : ℕ → ℝ) (t : ℝ) (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) (k : ℕ) :
    buchstabPiece 2
      (fun _ n => M < (n 0 : ℝ) ∧ (n 0 : ℝ) ≤ 2 * M ∧
        N < (n 1 : ℝ) ∧ (n 1 : ℝ) ≤ 2 * N)
      (fun _ n => ![u (n 0), v (n 1), t]) weight x k =
      Decomp528a.finiteConvolution M N
        (fun m => siftedWeight m ⌈u m⌉₊) (fun n => siftedWeight n ⌈v n⌉₊)
        (fun l => weight x l t) k := by
  let S := (k.divisors ×ˢ k.divisors).filter
    (fun p => M < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * M ∧
      N < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * N ∧ p.1 * p.2 ∣ k)
  have quotient (n : Fin 3 → ℕ) (hd : ∀ i, n i ∈ k.divisors)
      (hp : (∏ i : Fin (2 + 1), n i) = k) : k / (n 0 * n 1) = n 2 := by
    have hp' := (Fin.prod_univ_three n).symm.trans hp
    rw [← hp', Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_mem_divisors (hd 0))
      (Nat.pos_of_mem_divisors (hd 1)))]
  calc
    _ = ∑ p ∈ S, siftedWeight p.1 ⌈u p.1⌉₊ * siftedWeight p.2 ⌈v p.2⌉₊ *
        weight x (k / (p.1 * p.2)) t := by
      unfold buchstabPiece
      refine Finset.sum_bij (fun n _ => (n 0, n 1)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        rcases hn with ⟨hd, hprod, hrest⟩
        simp only [S, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hd 0, hd 1⟩, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2, ⟨n 2, hprod.symm.trans (Fin.prod_univ_three n)⟩⟩
      · intro n hn m hm h
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn hm
        have h₀ : n 0 = m 0 := congrArg Prod.fst h
        have h₁ : n 1 = m 1 := congrArg Prod.snd h
        have h₂ : n 2 = m 2 := by
          rw [← quotient n hn.1 hn.2.1, ← quotient m hm.1 hm.2.1, h₀, h₁]
        funext i
        fin_cases i <;> assumption
      · rintro ⟨m, n⟩ h
        simp only [S, Finset.mem_filter, Finset.mem_product] at h
        rcases h with ⟨⟨hm, hn⟩, hM, hM', hN, hN', hd⟩
        refine ⟨![m, n, k / (m * n)], ?_, rfl⟩
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_, hM, hM', hN, hN'⟩
        · intro i
          fin_cases i
          · exact hm
          · exact hn
          · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, (Nat.mem_divisors.mp hm).2⟩
        · exact (Fin.prod_univ_three _).trans ((mul_comm (m * n) _).trans (Nat.div_mul_cancel hd))
      · intro n hn
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
        rw [Fin.prod_univ_two]
        change siftedWeight (n 0) ⌈u (n 0)⌉₊ * siftedWeight (n 1) ⌈v (n 1)⌉₊ *
          weight x (n 2) t = _
        rw [quotient n hn.1 hn.2.1]
    _ = _ := by
      simp only [S, Finset.sum_filter, Finset.sum_product, Decomp528a.finiteConvolution]

/-- P0069 pages 28 and 32, displays 4.17 through 4.21 and 4.25.
Partitioning the admissible tuples by a finite label preserves their
total coefficient with every tuple counted once. -/
theorem buchstabPiece_partition {ι : Type*} (S : Finset ι) (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (weight : ℝ → ℕ → ℝ → ℝ) (x : ℝ) (k : ℕ)
    (label : (Fin (j + 1) → ℕ) → ι)
    (hlabel : ∀ n, (∏ i, n i) = k → R x n → label n ∈ S) :
    buchstabPiece j R z weight x k =
      ∑ a ∈ S, buchstabPiece j (fun y n => R y n ∧ label n = a) z weight x k := by
  classical
  let T := (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ R x n)
  let f (n : Fin (j + 1) → ℕ) :=
    (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
      weight x (n (Fin.last j)) (z x n (Fin.last j))
  have hmaps : ∀ n ∈ T, label n ∈ S := by
    intro n hn
    obtain ⟨_, hprod, hR⟩ := Finset.mem_filter.mp hn
    exact hlabel n hprod hR
  calc
    buchstabPiece j R z weight x k = ∑ n ∈ T, f n := rfl
    _ = ∑ a ∈ S, ∑ n ∈ T.filter (fun n => label n = a), f n :=
      (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    _ = _ := by
      unfold buchstabPiece
      apply Finset.sum_congr rfl
      intro a _
      simp only [T, Finset.filter_filter, and_assoc]
      rfl

/-- P0069 page 26, display 4.7 and the divisor band preceding display 4.11.
If every admissible final factor is below the truncation level, the band
is empty and the truncated piece equals the raw piece. -/
theorem buchstabPiece_truncation_of_last_factor_lt (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ)
    {γ : ℝ} (hγ : 1 ≤ γ) (hsize : ∀ n, R x n → (n (Fin.last j) : ℝ) < γ) :
    buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t γ) x k = 0 ∧
    buchstabPiece j R z (fun _ n t => Decomp528a.truncatedRough n t γ) x k =
      buchstabPiece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k := by
  have hband : buchstabPiece j R z (fun _ n t => Decomp528a.roughBand n t γ) x k = 0 := by
    unfold buchstabPiece
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hmem, _, hR⟩ := Finset.mem_filter.mp hn
    have hpos := Nat.pos_of_mem_divisors (Fintype.mem_piFinset.mp hmem (Fin.last j))
    have hempty :
        ((Nat.gcd (n (Fin.last j)) (Thm2.primorialBelow (z x n (Fin.last j)))).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * z x n (Fin.last j))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro d hd hcut
      have hle : (d : ℝ) ≤ (n (Fin.last j) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hpos ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left _ _))
      exact (not_lt_of_ge (hcut.1.trans hle)) (hsize n hR)
    simp only [Decomp528a.roughBand, hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  refine ⟨hband, ?_⟩
  have h := leaf_buchstab_piece_band j R z x k hγ
  rw [hband] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm

/-- P0069 page 26, display 4.7. The finite product sum is Dirichlet
convolution once each outer factor is restricted to its dyadic range. -/
theorem finiteConvolution_eq_arithmeticFunction_mul (M N : ℝ) (a b : ℕ → ℝ)
    (A B r : ArithmeticFunction ℝ)
    (hA : ∀ m : ℕ, 0 < m →
      A m = if M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M then a m else 0)
    (hB : ∀ n : ℕ, 0 < n →
      B n = if N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N then b n else 0)
    (k : ℕ) :
    Decomp528a.finiteConvolution M N a b r k = (A * (B * r)) k := by
  classical
  symm
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun m l => A m * (B * r) l), Decomp528a.finiteConvolution]
  apply Finset.sum_congr rfl
  intro m hm
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun n l => B n * r l),
    Finset.mul_sum]
  have hmd := Nat.mem_divisors.mp hm
  have hmem (n : ℕ) : n ∈ (k / m).divisors ↔ m * n ∣ k := by
    rw [Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hmd.1]
    have hkdiv : k / m ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨(Nat.pos_of_mem_divisors hm).ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hmd.2) hmd.1⟩
    exact and_iff_left hkdiv
  let f (n : ℕ) := if m * n ∣ k then A m * (B n * r (k / (m * n))) else 0
  calc
    _ = ∑ n ∈ (k / m).divisors, f n := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp only [f]
      rw [ite_eq_left ((hmem n).mp hn), Nat.div_div_eq_div_mul]
    _ = ∑ n ∈ k.divisors, f n := Finset.sum_subset
      (Nat.divisors_subset_of_dvd hmd.2 (Nat.div_dvd_of_dvd hmd.1))
      (fun n _ hn => ite_eq_right (mt (hmem n).mpr hn))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      unfold f
      rw [hA m (Nat.pos_of_mem_divisors hm), hB n (Nat.pos_of_mem_divisors hn)]
      by_cases hmBox : M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M <;>
        by_cases hnBox : N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N <;>
        by_cases hmn : m * n ∣ k <;>
        simp [hmBox, hnBox, hmn, mul_assoc]

/-- P0069 pages 26 and 27, display 4.7 and the factorization after
display 4.12. The truncated Möbius divisor can be absorbed into the
first dyadic factor using Dirichlet convolution. -/
theorem finiteConvolution_truncatedRough_eq_grouped (M N z γ : ℝ) (a b : ℕ → ℝ)
    (A B D : ArithmeticFunction ℝ)
    (hA : ∀ m : ℕ, 0 < m →
      A m = if M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M then a m else 0)
    (hB : ∀ n : ℕ, 0 < n →
      B n = if N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N then b n else 0)
    (hD : ∀ d : ℕ, 0 < d →
      D d = if d ∣ Thm2.primorialBelow z ∧ (d : ℝ) ≤ γ then
        (ArithmeticFunction.moebius d : ℝ) else 0)
    (k : ℕ) :
    Decomp528a.finiteConvolution M N a b (fun l => Decomp528a.truncatedRough l z γ) k =
      (((A * D) * B) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k := by
  classical
  have hrough :
      (fun l => Decomp528a.truncatedRough l z γ) =
        ((D * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) : ℕ → ℝ) := by
    funext l
    rw [← ArithmeticFunction.coe_zeta_mul_comm, ArithmeticFunction.coe_zeta_mul_apply,
      Decomp528a.truncatedRough, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun d hd => (hD d (Nat.pos_of_mem_divisors hd)).symm)
  rw [hrough, finiteConvolution_eq_arithmeticFunction_mul M N a b A B _ hA hB]
  simp only [mul_assoc, mul_left_comm B D]

/-- A depth-zero piece covering all indices with unit truncation and
final cutoff above one has no short-band saving even at log exponent one.
The unit divisor in the band gives at least the number of integers in
the short interval. This checks the truncation alternative against the
band condition of P0069 page 26, display 4.11. -/
theorem depth_zero_unit_truncation_has_no_short_band_saving {ε : ℝ}
    (hε : 0 < ε) (hεu : ε < 1 / 10) (z : ℝ → ℝ)
    (hz : ∀ᶠ x : ℝ in atTop, 1 < z x) :
    ¬ ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ leftInterval ε x, buchstabPiece 0 (fun _ _ => True) (fun _ _ _ => z x)
        (fun _ n t => Decomp528a.roughBand n t 1) x k) ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) := by
  rintro ⟨C, X, h⟩
  have hθ : (0 : ℝ) < 11 / 20 + ε := by linarith
  have hlarge : ∀ᶠ x : ℝ in atTop,
      1 < z x ∧ 2 * x ^ (11 / 20 + ε) ≤ x / 4 ∧
      1 ≤ x ^ (11 / 20 + ε) ∧ X ≤ x ∧ max C 0 + 1 ≤ Real.log x ∧ 1 ≤ x := by
    filter_upwards [hz, Decomp528a.short_width_eventually (show ε < 9 / 20 by linarith),
      (tendsto_rpow_atTop hθ).eventually_ge_atTop 1, eventually_ge_atTop X,
      Real.tendsto_log_atTop.eventually_ge_atTop (max C 0 + 1), eventually_ge_atTop (1 : ℝ)]
      with x hz hxw hY hX hL hx
    exact ⟨hz, hxw, hY, hX, hL, hx⟩
  obtain ⟨x, hzx, hxw, hY, hX, hL, hx⟩ := hlarge.exists
  let Y := x ^ (11 / 20 + ε)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hL0 : 0 < Real.log x := by linarith [le_max_right C 0]
  have hcard : Y ≤ ((leftInterval ε x).card : ℝ) := by
    have hz0 : 0 ≤ x - 2 * Y := by change 2 * Y ≤ x / 4 at hxw; linarith
    have hlo : ⌊x - 2 * Y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    change Y ≤ ((Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊).card : ℝ)
    rw [Nat.card_Ioc, Nat.cast_sub hlo]
    have hY1 : 1 ≤ Y := hY
    linarith [Nat.floor_le hz0, Nat.lt_floor_add_one x]
  have hsum : ((leftInterval ε x).card : ℝ) ≤
      ∑ k ∈ leftInterval ε x, buchstabPiece 0 (fun _ _ => True) (fun _ _ _ => z x)
        (fun _ n t => Decomp528a.roughBand n t 1) x k := by
    rw [show ((leftInterval ε x).card : ℝ) = ∑ _ ∈ leftInterval ε x, (1 : ℝ) by simp]
    apply Finset.sum_le_sum
    intro k hk
    have hpos : 0 < k := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hk).1
    have hband := buchstabPiece_truncation_at_one_le_band 0
      (fun _ _ => True) (fun _ _ _ => z x) x k (fun _ _ => hzx)
    rw [buchstabPiece_zero_depth _ _ _ hpos.ne', Decomp528a.truncatedRough_at_one hpos.ne'] at hband
    exact hband
  have hfinal := hcard.trans (hsum.trans (h x hX))
  change Y ≤ C * Y * Real.log x ^ (-1 : ℝ) at hfinal
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hfinal
  have hle := (le_div_iff₀ hL0).mp hfinal
  have hlt : C < Real.log x := by linarith [le_max_left C 0]
  exact (not_lt_of_ge hle) (by simpa only [mul_comm C Y] using mul_lt_mul_of_pos_left hlt hY0)

/-- Grouping the whole depth-two product loses multiplicity in the
first Buchstab decomposition. The prime pairs 5 and 3, and 7 and 3,
both contribute at index 105. P0069 page 32, display 4.24. -/
theorem lowerC3_product_multiplicity_at_105 : lowerC3 121 105 = 2 := by
  have hsqrt : Real.sqrt 121 = 11 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have htop : topCut 121 = 12 := by norm_num [topCut, hsqrt]
  have hupper : (121 : ℝ) ^ (11 / 90 : ℝ) ≤ 2 := calc
    _ ≤ ((2 : ℝ) ^ (8 : ℝ)) ^ (11 / 90 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num [Real.rpow_ofNat]) (by norm_num)
    _ = (2 : ℝ) ^ (44 / 45 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show (44 / 45 : ℝ) ≤ 1 by norm_num)
  have hlow : lowCut 121 = 2 := by
    unfold lowCut
    have hlo : 1 < ⌈(121 : ℝ) ^ (11 / 90 : ℝ)⌉₊ := Nat.lt_ceil.mpr (by
      rw [Nat.cast_one]
      exact Real.one_lt_rpow (by norm_num) (by norm_num))
    have hhi : ⌈(121 : ℝ) ^ (11 / 90 : ℝ)⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
      simpa using hupper)
    omega
  have h12 : (12 : ℕ).primesBelow.filter (fun p => 2 ≤ p ∧ p ∣ 105) = {3, 5, 7} := by decide
  have h3 : (3 : ℕ).primesBelow.filter (fun q => 2 ≤ q ∧ q ∣ 105 / 3) = ∅ := by decide
  have h5 : (5 : ℕ).primesBelow.filter (fun q => 2 ≤ q ∧ q ∣ 105 / 5) = {3} := by decide
  have h7 : (7 : ℕ).primesBelow.filter (fun q => 2 ≤ q ∧ q ∣ 105 / 7) = {3, 5} := by decide
  have hmin7 : Nat.minFac 7 = 7 := (by decide : Nat.Prime 7).minFac_eq
  have hmin5 : Nat.minFac 5 = 5 := (by decide : Nat.Prime 5).minFac_eq
  have hmin3 : Nat.minFac 3 = 3 := (by decide : Nat.Prime 3).minFac_eq
  rw [lowerC3, htop, hlow, h12]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h3, h5, h7, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [Task308.roughIndicator, hmin7, hmin5, hmin3]

end LeanLab.BHP1997.LowerSupply795

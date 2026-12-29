/-
Split of the second term residual statement in the schedule module.
The ordered Buchstab decomposition of the second term minus the discarded depth
four sum is separated from the height integral estimate and the cutoff or band
saving estimate for each retained region.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c2_c3_schedule_with_integrals

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

/-- LEAF: Step 1, the ordered Buchstab decomposition. Expanding the second term and
removing the discarded depth four sum leaves, for all large x and every index k in the
reference window, a fixed finite signed sum of retained regions of depth at most six,
each with truncation level eventually at least one. This is the algebraic decomposition
step before any height integral estimate. -/

private lemma piece_one_c8w4z (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (1 + 1) → ℕ) → Fin (1 + 1) → ℝ) (w : ℝ → ℕ → ℝ → ℝ) (x : ℝ)
    (k : ℕ) :
    piece 1 R z w x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) ⌈z x n (Fin.castSucc (0 : Fin 1))⌉₊ *
          w x (n (Fin.last (1 : ℕ))) (z x n (Fin.last (1 : ℕ))) := by
  unfold piece
  apply Finset.sum_congr rfl
  intro n _
  rw [Fin.prod_univ_one]
  have h0 : (Fin.castSucc (0 : Fin 1)) = (0 : Fin (1 + 1)) := by decide
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  rw [h0, h1]

private lemma coord_one_eq_div_c8w4z {k n₀ n₁ : ℕ} (hn₀ : n₀ ≠ 0) (h : n₀ * n₁ = k) :
    n₁ = k / n₀ :=
  (Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hn₀)).mp (by rw [h]; exact (Nat.mul_div_cancel' (h ▸ dvd_mul_right n₀ n₁)).symm)

private theorem tuple_sum_eq_prime_sum_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0)
    (R : ℝ → (Fin (1 + 1) → ℕ) → Prop)
    (hRsub : ∀ n, R x n → (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x)
    (hRmk : ∀ p : ℕ, p.Prime → lowCut x ≤ p → p < topCut x →
      R x (fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p)) :
    ∑ n ∈ (Fintype.piFinset fun _ : Fin (1 + 1) => k.divisors).filter
        (fun n => (∏ i, n i) = k ∧ R x n),
        siftedWeight (n 0) (n 0) * siftedWeight (n 1) (lowCut x) =
      ∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        LeanLab.BHP1997.Task308.roughIndicator (k / p) (lowCut x) := by
  have hfirst : ∀ m : ℕ, m.Prime → siftedWeight m m = 1 := by
    intro m hm
    unfold siftedWeight
    rw [ite_eq_left (Or.inr (le_of_eq (Nat.Prime.minFac_eq hm).symm))]
  refine Finset.sum_bij (fun n _ => n 0) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0dvd : n 0 ∣ k := by
      rw [← hprod]
      exact dvd_mul_right (n 0) (n 1)
    refine Finset.mem_filter.mpr ⟨?_, hR.2.1, hn0dvd⟩
    exact Nat.mem_primesBelow.mpr ⟨hR.2.2, hR.1⟩
  · intro n hn m hm hnm
    have hn' := Finset.mem_filter.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hprod_n := hn'.2.1
    have hprod_m := hm'.2.1
    rw [Fin.prod_univ_two] at hprod_n hprod_m
    have hn0 : n 0 ≠ 0 := fun h => (hRsub n hn'.2.2).1.ne_zero h
    have hm0 : m 0 ≠ 0 := fun h => (hRsub m hm'.2.2).1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_c8w4z hn0 hprod_n
    have e2 : m 1 = k / m 0 := coord_one_eq_div_c8w4z hm0 hprod_m
    funext i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with h | h
    · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
      exact hnm
    · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h, e1, e2, hnm]
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpp : p ∈ (topCut x).primesBelow := hpf.1
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hpp).2
    have hlt : p < topCut x := (Nat.mem_primesBelow.mp hpp).1
    have hdvd : p ∣ k := hpf.2.2
    refine ⟨fun i : Fin (1 + 1) => if i = (0 : Fin (1 + 1)) then p else k / p, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
      · intro i
        have hiv : i.val = 0 ∨ i.val = 1 := by omega
        rcases hiv with h | h
        · rw [show i = (0 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨hdvd, hk⟩
        · rw [show i = (1 : Fin (1 + 1)) from Fin.ext h]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hk⟩
      · have hprod : (∏ i : Fin (1 + 1),
            (if i = (0 : Fin (1 + 1)) then p else k / p)) =
            (if (0 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) *
              (if (1 : Fin (1 + 1)) = (0 : Fin (1 + 1)) then p else k / p) :=
          Fin.prod_univ_two _
        rw [hprod]
        rw [ite_eq_left rfl, ite_eq_right (by decide)]
        exact Nat.mul_div_cancel' hdvd
      · exact hRmk p hprime hpf.2.1 hlt
    · exact ite_eq_left rfl
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hR := hRsub n hnf.2.2
    have hprod := hnf.2.1
    rw [Fin.prod_univ_two] at hprod
    have hn0 : n 0 ≠ 0 := fun h => hR.1.ne_zero h
    have e1 : n 1 = k / n 0 := coord_one_eq_div_c8w4z hn0 hprod
    rw [hfirst _ hR.1, one_mul, e1]
    rfl

private lemma raw_prime_piece_eq_neg_lowerC2_c8w4z (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((⟨1, fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x,
      fun x n i => if i = (0 : Fin (1 + 1)) then (n 0 : ℝ) else (lowCut x : ℝ),
      fun _ => 1⟩ : Piece).raw) x k = - lowerC2 x k := by
  have hceil : ∀ m : ℕ, (⌈(m : ℝ)⌉₊ : ℕ) = m := fun m => Nat.ceil_natCast m
  simp only [Piece.raw]
  rw [piece_one_c8w4z]
  have h1 : (Fin.last (1 : ℕ) : Fin (1 + 1)) = (1 : Fin (1 + 1)) := by decide
  have h0 : (Fin.castSucc (0 : Fin 1) : Fin (1 + 1)) = (0 : Fin (1 + 1)) := by decide
  rw [h0, h1]
  simp only [if_true, show ((1 : Fin (1 + 1)) = (0 : Fin (1 + 1))) = False by decide,
    if_false, hceil]
  rw [tuple_sum_eq_prime_sum_c8w4z x hk
    (fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x)
    (fun _ h => h) (fun _ hp hle hlt => ⟨hp, hle, hlt⟩)]
  unfold lowerC2
  rw [neg_neg]

private lemma siftedWeight_eq_rough_c8w4z (n z : ℕ) :
    siftedWeight n z = LeanLab.BHP1997.Task308.roughIndicator n z := by
  unfold siftedWeight LeanLab.BHP1997.Task308.roughIndicator
  rfl

private theorem raw_depth_five_eq_buchstabSum_four_c8w4z
    (D4 : (Fin 4 → ℝ) → Prop) (x : ℝ) (k : ℕ) :
    ((⟨5,
       fun x n => n (Fin.last 5) = 1 ∧
         D4 (fun i : Fin 4 =>
           Real.log (n (Fin.castSucc (Fin.castSucc i)) : ℝ) / Real.log x),
       fun _ n i =>
         if i = (4 : Fin 6) then (n (3 : Fin 6) : ℝ)
         else if i = (5 : Fin 6) then (0 : ℝ) else (n i : ℝ),
       fun _ => 1⟩ : Piece).raw) x k
    = buchstabSum 4 D4 lowerCut4 x k := by
  classical
  let zf : (Fin 6 → ℕ) → Fin 6 → ℝ := fun n i =>
    if i = (4 : Fin 6) then (n (3 : Fin 6) : ℝ)
    else if i = (5 : Fin 6) then (0 : ℝ) else (n i : ℝ)
  have hzfc : ∀ (n : Fin 6 → ℕ) (i : Fin 6), zf n i =
      if i = (4 : Fin 6) then (n (3 : Fin 6) : ℝ)
      else if i = (5 : Fin 6) then (0 : ℝ) else (n i : ℝ) := fun _ _ => rfl
  let mf : (Fin 6 → ℕ) → Fin 5 → ℕ := fun n i => n i.castSucc
  have hsign : (-1 : ℝ) ^ (4 : ℕ) = 1 := by norm_num
  unfold Piece.raw buchstabSum piece
  dsimp only
  simp only [hsign, one_mul]
  refine Finset.sum_bij (fun n _ => mf n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn ⊢
    obtain ⟨hdiv, hprod, hlast, hD⟩ := hn
    refine ⟨fun i => hdiv i.castSucc, ?_, ?_⟩
    · calc (∏ i : Fin 5, mf n i) = (∏ i : Fin 5, n i.castSucc) * n (Fin.last 5) := by
            rw [hlast, mul_one]
        _ = ∏ i : Fin 6, n i := (Fin.prod_univ_castSucc n).symm
        _ = k := hprod
    · simpa [mf] using hD
  · intro n hn n' hn' hnm
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn hn'
    obtain ⟨_, _, hlast, _⟩ := hn
    obtain ⟨_, _, hlast', _⟩ := hn'
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last (5 : ℕ) = (Fin.last 5) by rfl, hlast, hlast']
    · have := congrFun hnm j
      simpa [mf] using this
  · intro m hm
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hm
    obtain ⟨hmdiv, hmprod, hmD⟩ := hm
    have hk0 : k ≠ 0 := by
      have h := Nat.mem_divisors.mp (hmdiv (0 : Fin 5))
      exact h.2
    refine ⟨Fin.snoc m (1 : ℕ), ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [show Fin.last (5 : ℕ) = (Fin.last 5) by rfl, Fin.snoc_last]
          exact Nat.one_mem_divisors.mpr hk0
        · rw [Fin.snoc_castSucc]
          exact hmdiv j
      · rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hmprod, mul_one]
      · rw [Fin.snoc_last]
      · simpa [Fin.snoc_castSucc] using hmD
    · funext j
      simp [mf, Fin.snoc_castSucc]
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn
    obtain ⟨hdiv, hprod, hlast, hD⟩ := hn
    have hlast' : n (Fin.last (5 : ℕ)) = 1 := hlast
    have hzprod : (∏ i : Fin 5,
        siftedWeight (n i.castSucc) ⌈zf n i.castSucc⌉₊) =
        (∏ i : Fin 5,
          LeanLab.BHP1997.Task308.roughIndicator (mf n i) ⌈lowerCut4 (mf n) i⌉₊) := by
      apply Finset.prod_congr rfl
      intro i _
      have hzi : zf n i.castSucc = lowerCut4 (mf n) i := by
        fin_cases i <;> simp [zf, mf, lowerCut4]
      rw [hzi, siftedWeight_eq_rough_c8w4z]
    have hlastfac : siftedWeight (n (Fin.last 5)) ⌈zf n (Fin.last 5)⌉₊ = 1 := by
      rw [hlast']
      simp [zf, siftedWeight]
    rw [hzprod, hlastfac, mul_one]

theorem leaf_c2_second_term_decomposition (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    ∃ (J : ℕ) (P : Fin J → Piece),
      (∀ i, (P i).j ≤ 6) ∧
      (∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x) ∧
      ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
          ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
  let P0 : Piece :=
    ⟨1, fun x n => (n 0).Prime ∧ lowCut x ≤ n 0 ∧ n 0 < topCut x,
      fun x n i => if i = (0 : Fin (1 + 1)) then (n 0 : ℝ) else (lowCut x : ℝ),
      fun _ => 1⟩
  let P5 : Piece :=
    ⟨5,
      fun x n => n (Fin.last 5) = 1 ∧
        D4 (fun i : Fin 4 =>
          Real.log (n (Fin.castSucc (Fin.castSucc i)) : ℝ) / Real.log x),
      fun _ n i =>
        if i = (4 : Fin 6) then (n (3 : Fin 6) : ℝ)
        else if i = (5 : Fin 6) then (0 : ℝ) else (n i : ℝ),
      fun _ => 1⟩
  let P : Fin 2 → Piece := fun i => if i = 0 then P0 else P5
  refine ⟨2, P, ?_, ?_, ?_⟩
  · intro i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with hi | hi
    · have hie : i = (0 : Fin 2) := Fin.ext hi
      simp [P, P0, hie]
    · have hie : i = (1 : Fin 2) := Fin.ext hi
      simp [P, P5, hie]
  · intro i
    have hiv : i.val = 0 ∨ i.val = 1 := by omega
    rcases hiv with hi | hi
    · have hie : i = (0 : Fin 2) := Fin.ext hi
      simp [P, P0, hie]
    · have hie : i = (1 : Fin 2) := Fin.ext hi
      simp [P, P5, hie]
  · filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16 k hk
    have hk' := Finset.mem_Ioc.mp hk
    have hkgt : ((⌊x - referenceWidth x⌋₊ : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk'.1
    have hk0 : k ≠ 0 := by
      have hfloor0 : (0 : ℕ) ≤ ⌊x - referenceWidth x⌋₊ := Nat.zero_le _
      have hpos : 0 < k := by omega
      exact ne_of_gt hpos
    rw [Fin.sum_univ_two]
    have hP0val : P 0 = P0 := by simp [P]
    have hP1val : P 1 = P5 := by
      have : (1 : Fin 2) ≠ 0 := by decide
      simp [P, this]
    rw [hP0val, hP1val]
    have hsign0 : (-1 : ℝ) ^ P0.j = -1 := by simp [P0]
    have hsign1 : (-1 : ℝ) ^ P5.j = -1 := by norm_num [P5]
    rw [hsign0, hsign1]
    have hraw0 : P0.raw x k = - lowerC2 x k := by
      simpa [P0] using raw_prime_piece_eq_neg_lowerC2_c8w4z x hk0
    have hraw5 : P5.raw x k = buchstabSum 4 D4 lowerCut4 x k := by
      simpa [P5] using raw_depth_five_eq_buchstabSum_four_c8w4z D4 x k
    rw [hraw0, hraw5]
    ring

/-- LEAF: Step 2, the height integral estimate. Every retained region coming from the
second term decomposition satisfies the height integral estimate after truncation: its
signed tapered truncated coefficient has the mean value bound. -/
theorem leaf_c2_second_term_region_mean_value (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a)
    (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
        ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ (P i).j *
      Decomp528a.tapered (P i).trunc x k) := by
  sorry

/-- LEAF: Step 3, the cutoff or band saving. Every retained region coming from the
second term decomposition either satisfies the outer cutoff with last cutoff at most the
exponential power and truncation level equal to x to the power ε over twelve, or has the
band savings on the short interval and on the reference window. -/
theorem leaf_c2_second_term_region_cutoff_or_band (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a)
    (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k =
        ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i,
      (((∀ᶠ x : ℝ in atTop, ∀ n, (P i).R x n →
          (P i).z x n (Fin.last (P i).j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ᶠ x : ℝ in atTop, (P i).γ x = x ^ (ε / 12))) ∨
      ((∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, (P i).band x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (P i).band x k) ≤
            C * referenceWidth x * Real.log x ^ (-A)))) := by
  sorry

/-- Assembly of the split target: the decomposition leaf gives a fixed finite signed sum
of retained regions with the truncation bound, and the two region leaves give the two
good region properties, hence the supplied certificate for the second term minus the
discarded depth four sum. -/
theorem leaf_c2_c3_second_term_supplied_split (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ} {D4 : (Fin 4 → ℝ) → Prop} (hD4 : ∀ a, D4 a → lowerDiscard4 w a) :
    Supplied ε (fun x k => lowerC2 x k - buchstabSum 4 D4 lowerCut4 x k) := by
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ := leaf_c2_second_term_decomposition h4 hε hD4
  refine ⟨J, P, ?_, hexact⟩
  intro i
  exact ⟨hdepth i, hgamma i,
    leaf_c2_second_term_region_mean_value h4 hε hD4 J P hdepth hgamma hexact i,
    leaf_c2_second_term_region_cutoff_or_band h4 hε hD4 J P hdepth hgamma hexact i⟩

end LeanLab.BHP1997.P02Buchstab.Task915

/-
Split of the LEAF `lifted_bound_of_allLevels` of SPLIT_fixedKappa_of_allLevels into two leaves,
with an assembly that has the leaf's statement verbatim and uses no sorry.

The leaf holds steps 1 to 7 of the U-1611 hand proof of `fixedKappa_of_allLevels`, in the doc comment
of that theorem in SieveAllLevels1611, plus one use of `LinearSieveAllLevels`. The split separates:

Leaf A, HARD, steps 1 to 6: for each δ there is a lifted system at z' = exp(M (1 + εF) log z),
D' = (D(1 - δ))^M, whose new primes outside Q' lie above a level y₀ with log z' ≤ K log y₀, with
density at most (1 + η)/p', and with S' = S, X' = X, R' ≤ Rκ.
Leaf B, HARD, step 7: any system whose primes outside Q' lie above a large y₀, with log z' ≤ K log y₀
and density at most (1 + η)/p for small η, satisfies `AllLevelsPremise` with ε. This is explicit
Mertens on all primes of a range.

The assembly applies `LinearSieveAllLevels` once at z', D' and checks, PROVED here, that the level
log D' / log z' equals sδ for every M and that the conditions z' ≤ D', z'² ≤ D', 2 ≤ z' hold.
The lifted system is not a new definition: Leaf A states its existence, with the sieve quantities of
the lifted system written out exactly as `LinearSieveAllLevels` writes them.

This file adds no definition, changes no existing file, and leaves the sealed statements untouched.
The assembly declares neither the parent nor any leaf as a hypothesis.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BS2022GRH.SPLIT_fixedKappa_of_allLevels
import LeanLab.AlmostPrimes.Decomp1528b

namespace LeanLab.BS2022GRH.SieveAllLevels1611
open Real Finset Classical Filter Topology
open LeanLab.BS2022GRH LeanLab.BS2022GRH.ChenThresholdGRH

/-- LEAF: steps 1 to 6 of the hand proof of `fixedKappa_of_allLevels`: blocks B_i of new primes with
g'(p') = c_i/p', c_i → 1 by Mertens; lifts q' ≥ q^M of Q; image mass a'; S' = S, X' = X and
R' ≤ Rκ by `block_kappa_le` and `size_lift`. K = W_k + 1, y₀ the least new prime outside Q'.
HARD: Mertens on the primes of a range and the construction of the new integers. Strictly easier
than the parent: no sieve, no all levels premise. Non-vacuity: the system of
`fixedPremise_instance` meets every hypothesis. -/
theorem lift_exists {εF : ℝ} :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ K : ℝ, ∀ η : ℝ, 0 < η → ∀ Y : ℝ,
    ∃ (M : ℕ) (supp' : Finset ℕ) (a' : ℕ → ℝ) (P' : Set ℕ) (Q' : Finset ℕ) (g' : ℕ → ℕ → ℝ)
      (y₀ : ℝ),
      0 < M ∧
      (∀ n, 0 ≤ a' n) ∧ (∀ n, n ∉ supp' → a' n = 0) ∧ (∀ p ∈ P', p.Prime) ∧ (↑Q' ⊆ P') ∧
      (∀ n, ∀ p ∈ P', 0 ≤ g' n p ∧ g' n p < 1) ∧
      Y ≤ y₀ ∧ log (exp (M * ((1 + εF) * log z))) ≤ K * log y₀ ∧
      (∀ p ∈ P', p ∉ Q' → y₀ ≤ (p : ℝ)) ∧
      (∀ n, ∀ p ∈ P', p ∉ Q' → g' n p ≤ (1 + η) / (p : ℝ)) ∧
      ∑ n ∈ supp'.filter (fun n => ∀ p ∈ (range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z))), ¬ p ∣ n), a' n = S ∧
      ∑ n ∈ supp', a' n * ∏ p ∈ (range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z))), (1 - g' n p) = X ∧
      ∑ T ∈ ((range ⌈exp (M * ((1 + εF) * log z))⌉₊).filter
          (fun p => p ∈ P' ∧ (p : ℝ) < exp (M * ((1 + εF) * log z)))).powerset.filter
          (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q', p : ℕ) * (D * (1 - δ)) ^ M),
        |(∑ n ∈ supp'.filter (fun n => (∏ p ∈ T, p) ∣ n), a' n)
          - ∑ n ∈ supp', a' n * ∏ p ∈ (∏ p ∈ T, p).primeFactors, g' n p| ≤ Rκ := by
  sorry

/-- Mertens' second theorem on a range, in the index form of this file: for `2 ≤ u < w`,
`∑_{u ≤ p < w} 1/p ≤ log (log w / log u) + 5/log u`. From the in-tree explicit Mertens estimate
`AlmostPrimes.Decomp1528b.mertens2_block` (error `4/log u`, proved without cited inputs) plus the
bookkeeping between the two index conventions `u ≤ p < w` and `⌊u⌋ < p ≤ ⌊w⌋`, which differ in at
most the two endpoints. -/
private theorem mertens_range_sum_1611 {u w : ℝ} (hu : 2 ≤ u) (huw : u < w) :
    ∑ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w), (1 : ℝ) / p
      ≤ log (log w / log u) + 5 / log u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have huw' : u ≤ w := huw.le
  have hlu : 0 < log u := log_pos (by linarith)
  have hlw : 0 < log w := log_pos (by linarith)
  set T := (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) with hT
  set S := (Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime with hS
  have hmemT : ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w := by
    intro p
    simp only [hT, mem_filter, mem_range, Nat.lt_ceil]
    tauto
  have hmemS : ∀ p : ℕ, p ∈ S ↔ ⌊u⌋₊ < p ∧ p ≤ ⌊w⌋₊ ∧ p.Prime := by
    intro p
    simp only [hS, mem_filter, mem_Ioc]
    tauto
  have hd : ∀ p ∈ T \ S, (p : ℝ) = u := by
    intro p hp
    obtain ⟨hpT, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hup, hpw⟩ := (hmemT p).mp hpT
    by_contra hne
    apply hpS
    rw [hmemS p]
    refine ⟨?_, ?_, hpr⟩
    · exact (Nat.floor_lt hu0.le).mpr (lt_of_le_of_ne hup (Ne.symm hne))
    · exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ w)).mpr hpw.le
  have hpart : ∑ p ∈ T \ S, (1 : ℝ) / p ≤ 1 / u := by
    have h1 : ∑ p ∈ T \ S, (1 : ℝ) / p ≤ ∑ p ∈ T \ S, (1 / u) := by
      apply sum_le_sum
      intro p hp
      rw [hd p hp]
    have h2 : ∑ _p ∈ T \ S, (1 / u) = #(T \ S) * (1 / u) := by simp
    have h3 : #(T \ S) ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      have h4 := hd p hp
      have h5 := hd q hq
      exact_mod_cast h4.trans h5.symm
    have h4 : ((#(T \ S) : ℕ) : ℝ) * (1 / u) ≤ 1 * (1 / u) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast h3
    calc ∑ p ∈ T \ S, (1 : ℝ) / p ≤ ∑ _p ∈ T \ S, (1 / u) := h1
      _ = #(T \ S) * (1 / u) := h2
      _ ≤ 1 * (1 / u) := h4
      _ = 1 / u := one_mul _
  have hssplit : ∑ p ∈ T \ S, (1 : ℝ) / p + ∑ p ∈ T ∩ S, (1 : ℝ) / p = ∑ p ∈ T, (1 : ℝ) / p := by
    have h2 := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p)
      (s₁ := T ∩ S) (s₂ := T) inter_subset_left
    have h3 : T \ (T ∩ S) = T \ S := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hp, hq⟩
        exact ⟨hp, fun hS => hq ⟨hp, hS⟩⟩
      · rintro ⟨hp, hS⟩
        exact ⟨hp, fun h => hS h.2⟩
    rwa [h3] at h2
  have hTS : ∑ p ∈ T ∩ S, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hu huw'
  have hMle : ∑ p ∈ S, (1 : ℝ) / p ≤ (log (log w) - log (log u)) + 4 / log u := by
    have := (abs_le.mp hM).2
    linarith
  have hinv : 1 / u ≤ 1 / log u :=
    one_div_le_one_div_of_le hlu (by linarith [Real.log_le_self hu0.le])
  have hlogid : log (log w / log u) = log (log w) - log (log u) :=
    Real.log_div hlw.ne' hlu.ne'
  rw [hlogid]
  calc ∑ p ∈ T, (1 : ℝ) / p
      = ∑ p ∈ T \ S, (1 : ℝ) / p + ∑ p ∈ T ∩ S, (1 : ℝ) / p := hssplit.symm
    _ ≤ 1 / u + ∑ p ∈ S, (1 : ℝ) / p := add_le_add hpart hTS
    _ ≤ 1 / log u + (log (log w) - log (log u) + 4 / log u) := add_le_add hinv hMle
    _ = log (log w) - log (log u) + 5 / log u := by ring

/-- PROVED: (1 - x)⁻¹ ≤ exp (x (1 + 2x)) for 0 ≤ x ≤ 1/2. -/
private theorem inv_one_sub_le_exp_1611 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ exp (x * (1 + 2 * x)) := by
  have hpos : 0 < 1 - x := by linarith
  have he : 1 + x * (1 + 2 * x) ≤ exp (x * (1 + 2 * x)) := by
    have := add_one_le_exp (x * (1 + 2 * x)); linarith
  have hk : 1 ≤ (1 + x * (1 + 2 * x)) * (1 - x) := by nlinarith [mul_nonneg h0 h0]
  rw [inv_le_iff_one_le_mul₀' hpos]
  calc (1 : ℝ) ≤ (1 + x * (1 + 2 * x)) * (1 - x) := hk
    _ ≤ exp (x * (1 + 2 * x)) * (1 - x) := by gcongr
    _ = (1 - x) * exp (x * (1 + 2 * x)) := by ring

set_option maxHeartbeats 2000000 in
/-- **Assembly**, CONDITIONAL ON `mertens_range_sum_1611`: the statement of `mertens_range_product`
verbatim. -/
private theorem mertens_range_product_1611 {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ Y : ℝ, 2 ≤ Y ∧ ∀ u w : ℝ, Y ≤ u → u < w → log w ≤ K * log u →
      ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 - (1 + η) / (p : ℝ))⁻¹ ≤ (1 + ε) * (log w / log u) := by
  set C : ℝ := 5 with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; norm_num
  have hC : ∀ u w : ℝ, 2 ≤ u → u < w →
      ∑ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 : ℝ) / p ≤ log (log w / log u) + C / log u := by
    intro u w hu huw
    rw [hCdef]
    exact mertens_range_sum_1611 hu huw
  set K₁ := max K 2 with hK₁
  have hK₁2 : (2 : ℝ) ≤ K₁ := le_max_right K 2
  set L := log K₁ with hL
  have hL0 : 0 < L := log_pos (by linarith)
  set t := log (1 + ε) with ht
  have ht0 : 0 < t := log_pos (by linarith)
  set η := min (1 / 2) (t / (4 * L)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hηh : η ≤ 1 / 2 := min_le_left _ _
  have hηL : η * L ≤ t / 4 := by
    have : η ≤ t / (4 * L) := min_le_right _ _
    calc η * L ≤ t / (4 * L) * L := by gcongr
      _ = t / 4 := by field_simp
  set Y := max (max 4 (24 * L / t + 1)) (exp (6 * C / t + 1)) with hY
  have hY4 : (4 : ℝ) ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hYL : 24 * L / t ≤ Y := by
    have : 24 * L / t + 1 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hYe : exp (6 * C / t + 1) ≤ Y := le_max_right _ _
  have hlogY : 6 * C / t + 1 ≤ log Y := by
    rw [← log_exp (6 * C / t + 1)]; exact log_le_log (exp_pos _) hYe
  refine ⟨η, hη0, by linarith, Y, by linarith, ?_⟩
  intro u w hYu huw hK
  have hu4 : (4 : ℝ) ≤ u := le_trans hY4 hYu
  have hlogu : 0 < log u := log_pos (by linarith)
  have hlogw : log u < log w := log_lt_log (by linarith) huw
  set R := log w / log u with hR
  have hR1 : 1 < R := (one_lt_div hlogu).2 hlogw
  have hRK : R ≤ K := by rw [hR, div_le_iff₀ hlogu]; exact hK
  have hlogR : log R ≤ L := log_le_log (by linarith) (le_trans hRK (le_max_left K 2))
  set c := 2 * (1 + η) / Y with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  set β := (1 + c) * (1 + η) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ3 : β ≤ 3 := by nlinarith
  set F := (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) with hF
  -- factorwise bound
  have hfac : ∀ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹ ≤ exp ((1 + η) / (p : ℝ) * (1 + c)) := by
    intro p hp
    simp only [hF, mem_filter] at hp
    have hpu : u ≤ (p : ℝ) := hp.2.2.1
    have hpY : Y ≤ (p : ℝ) := le_trans hYu hpu
    have hp0 : (0 : ℝ) < p := by linarith
    have hx0 : 0 ≤ (1 + η) / (p : ℝ) := by positivity
    have hxY : (1 + η) / (p : ℝ) ≤ (1 + η) / Y := div_le_div_of_nonneg_left (by linarith)
      (by linarith) hpY
    have hxh : (1 + η) / Y ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    refine le_trans (inv_one_sub_le_exp_1611 _ hx0 (by linarith)) (exp_le_exp.2 ?_)
    apply mul_le_mul_of_nonneg_left _ hx0
    have : 2 * ((1 + η) / (p : ℝ)) ≤ c := by
      rw [hc, mul_div_assoc]; linarith
    linarith
  have hprod : ∏ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹ ≤ exp (β * ∑ p ∈ F, (1 : ℝ) / p) := by
    calc ∏ p ∈ F, (1 - (1 + η) / (p : ℝ))⁻¹
        ≤ ∏ p ∈ F, exp ((1 + η) / (p : ℝ) * (1 + c)) := by
          apply prod_le_prod₀ _ hfac
          intro p hp
          simp only [hF, mem_filter] at hp
          have hpY : Y ≤ (p : ℝ) := le_trans hYu hp.2.2.1
          have : (1 + η) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          exact inv_nonneg.2 (by linarith)
      _ = exp (β * ∑ p ∈ F, (1 : ℝ) / p) := by
          rw [← exp_sum, mul_sum]
          congr 1
          apply sum_congr rfl
          intro p _
          rw [hβ]; ring
  have hsum := hC u w (by linarith) huw
  have hexp : β * ∑ p ∈ F, (1 : ℝ) / p ≤ log R + (t / 4 + t / 4 + t / 2) := by
    have h1 : β * ∑ p ∈ F, (1 : ℝ) / p ≤ β * (log R + C / log u) :=
      mul_le_mul_of_nonneg_left hsum hβ0
    have hlogR0 : 0 ≤ log R := log_nonneg hR1.le
    -- (β - 1) log R ≤ η L + 2 c L
    have hb1 : β - 1 ≤ η + 2 * c := by rw [hβ]; nlinarith
    have hcL : 2 * c * L ≤ t / 4 := by
      have : c ≤ 3 / Y := by
        rw [hc]; apply div_le_div_of_nonneg_right _ (by linarith); linarith
      have hY0 : 0 < Y := by linarith
      have h24 : 24 * L ≤ Y * t := by
        have := hYL; rw [div_le_iff₀ ht0] at this; linarith
      calc 2 * c * L ≤ 2 * (3 / Y) * L := by gcongr
        _ = 6 * L / Y := by ring
        _ ≤ t / 4 := by rw [div_le_iff₀ hY0]; linarith
    have hpart1 : (β - 1) * log R ≤ t / 4 + t / 4 := by
      have hb0 : 0 ≤ β - 1 := by rw [hβ]; nlinarith
      calc (β - 1) * log R ≤ (η + 2 * c) * L := by
            apply mul_le_mul hb1 hlogR hlogR0 (by positivity)
        _ = η * L + 2 * c * L := by ring
        _ ≤ t / 4 + t / 4 := by linarith
    have hpart2 : β * (C / log u) ≤ t / 2 := by
      have hlogYu : log Y ≤ log u := log_le_log (by linarith) hYu
      have hlu : 6 * C / t + 1 ≤ log u := le_trans hlogY hlogYu
      have hCt : 6 * C ≤ t * (log u - 1) := by
        have h6 : 6 * C / t ≤ log u - 1 := by linarith
        rw [div_le_iff₀ ht0] at h6; linarith
      have : C / log u ≤ t / 6 := by
        rw [div_le_iff₀ hlogu]; nlinarith
      have hCu : 0 ≤ C / log u := div_nonneg hC0 hlogu.le
      calc β * (C / log u) ≤ 3 * (C / log u) := mul_le_mul_of_nonneg_right hβ3 hCu
        _ ≤ 3 * (t / 6) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = t / 2 := by ring
    have hexpand : β * (log R + C / log u) = log R + (β - 1) * log R + β * (C / log u) := by ring
    calc β * ∑ p ∈ F, (1 : ℝ) / p ≤ β * (log R + C / log u) := h1
      _ = log R + (β - 1) * log R + β * (C / log u) := hexpand
      _ ≤ log R + (t / 4 + t / 4) + t / 2 := add_le_add (add_le_add le_rfl hpart1) hpart2
      _ = log R + (t / 4 + t / 4 + t / 2) := by ring
  have hfin : exp (β * ∑ p ∈ F, (1 : ℝ) / p) ≤ (1 + ε) * R := by
    have hR0 : 0 < R := by linarith
    have e1 : exp t = 1 + ε := exp_log (by linarith)
    have e2 : exp (log R) = R := exp_log hR0
    have hle : β * ∑ p ∈ F, (1 : ℝ) / p ≤ log R + t := by
      have : t / 4 + t / 4 + t / 2 = t := by ring
      rw [this] at hexp; exact hexp
    calc exp (β * ∑ p ∈ F, (1 : ℝ) / p) ≤ exp (log R + t) := exp_le_exp.2 hle
      _ = R * (1 + ε) := by rw [exp_add, e1, e2]
      _ = (1 + ε) * R := mul_comm _ _
  exact le_trans hprod hfin


set_option maxHeartbeats 2000000 in
/-- LEAF: step 7 of the hand proof of `fixedKappa_of_allLevels`: the new system is all primes of a
range at density near 1/p', so it satisfies `AllLevelsPremise` with ε. Levels u below y₀ reduce to
y₀, levels with w ≤ y₀ give the empty product. For y₀ ≤ u < w ≤ z' the ratio log w / log u is at most
K, so ∏ (1 - (1 + η)/p)⁻¹ ≤ (log w / log u)^{1+η} (1 + O(1/log² u)) ≤ (1 + ε) log w / log u once
K^η and the Mertens error are small. HARD: explicit Mertens, Rosser and Schoenfeld type, not in
Mathlib. Strictly easier than the parent: no construction and no sieve. Non-vacuity: P' = Q' = ∅
meets every hypothesis, and so does P' the primes of [y₀, z') with g' = 1/p. -/
theorem premise_of_range {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ Y : ℝ, ∀ (P' : Set ℕ) (Q' : Finset ℕ) (g' : ℕ → ℕ → ℝ) (z' y₀ : ℝ),
      (∀ p ∈ P', p.Prime) → (∀ n, ∀ p ∈ P', 0 ≤ g' n p ∧ g' n p < 1) →
      Y ≤ y₀ → log z' ≤ K * log y₀ →
      (∀ p ∈ P', p ∉ Q' → y₀ ≤ (p : ℝ)) →
      (∀ n, ∀ p ∈ P', p ∉ Q' → g' n p ≤ (1 + η) / (p : ℝ)) →
      AllLevelsPremise P' Q' g' ε z' := by
  obtain ⟨η, hη0, hη1, Y, hY2, hM⟩ := mertens_range_product_1611 hε K
  refine ⟨η, hη0, Y, ?_⟩
  intro P' Q' g' z' y₀ hP hg hY hK hlarge hgη n u w hu huw hwz
  have hy₀2 : (2 : ℝ) ≤ y₀ := le_trans hY2 hY
  have hlogu : 0 < log u := log_pos hu
  have hlogw : log u < log w := log_lt_log (by linarith) huw
  have hratio : 1 < log w / log u := (one_lt_div hlogu).2 hlogw
  set u₁ := max u y₀ with hu₁
  have hFsub : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w ∧ p ∈ P' ∧ p ∉ Q' := by
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨_, hpP, hpQ, hup, hpw⟩ := hp
    exact ⟨hP p hpP, max_le hup (hlarge p hpP hpQ), hpw, hpP, hpQ⟩
  -- each factor
  have hfac : ∀ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
      0 ≤ (1 - g' n p)⁻¹ ∧ (1 - g' n p)⁻¹ ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
    intro p hp
    obtain ⟨_, hpu, _, hpP, hpQ⟩ := hFsub p hp
    have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hpu)
    have hlt : (1 + η) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hg1 := hg n p hpP
    have hgle := hgη n p hpP hpQ
    refine ⟨inv_nonneg.2 (by linarith [hg1.2]), ?_⟩
    exact inv_anti₀ (by linarith) (by linarith)
  by_cases hcase : w ≤ u₁
  · have hempty : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w)
        = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨_, hpu, hpw, _⟩ := hFsub p hp
      linarith
    rw [hempty, prod_empty]
    nlinarith
  · replace hcase := not_le.1 hcase
    have hYu₁ : Y ≤ u₁ := le_trans hY (le_max_right u y₀)
    have hlogy₀ : 0 < log y₀ := log_pos (by linarith)
    have hlogwz : log w ≤ log z' := log_le_log (by linarith) hwz
    have hKpos : 0 < K := by
      by_contra hn
      replace hn := not_lt.1 hn
      have : K * log y₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hlogy₀.le
      linarith
    have hlogu₁ : log y₀ ≤ log u₁ := log_le_log (by linarith) (le_max_right u y₀)
    have hrange : log w ≤ K * log u₁ := by
      have := mul_le_mul_of_nonneg_left hlogu₁ hKpos.le
      linarith
    have hMer := hM u₁ w hYu₁ hcase hrange
    have hsub : (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w) ⊆
        (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
      intro p hp
      have h1 := hFsub p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, h1.1, h1.2.1, h1.2.2.1⟩
    have hone : ∀ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
        1 ≤ (1 - (1 + η) / (p : ℝ))⁻¹ := by
      intro p hp
      simp only [mem_filter] at hp
      have hp2 : (2 : ℝ) ≤ p := le_trans hy₀2 (le_trans (le_max_right u y₀) hp.2.2.1)
      have hpos : 0 < (1 + η) / (p : ℝ) := div_pos (by linarith) (by linarith)
      have hlt : (1 + η) / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      exact one_le_inv₀ (by linarith) |>.2 (by linarith)
    calc ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - g' n p)⁻¹
        ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p => p ∈ P' ∧ p ∉ Q' ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod₀ (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2)
      _ ≤ ∏ p ∈ (range ⌈w⌉₊).filter (fun p : ℕ => p.Prime ∧ u₁ ≤ (p : ℝ) ∧ (p : ℝ) < w),
          (1 - (1 + η) / (p : ℝ))⁻¹ :=
          prod_le_prod_of_subset_of_one_le₀ hsub
            (fun p hp => le_trans zero_le_one (hone p (hsub hp)))
            (fun p hp _ => hone p hp)
      _ ≤ (1 + ε) * (log w / log u₁) := hMer
      _ ≤ (1 + ε) * (log w / log u) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_left (by linarith) hlogu
            (log_le_log (by linarith) (le_max_left u y₀))

/-- The level of the lifted system, PROVED: log D' / log z' = sδ for every M ≥ 1. -/
theorem lifted_level (z D εF δ : ℝ) (M : ℕ) (hM : 0 < M) (hlogz : 0 < log z) (h1 : 0 < 1 + εF) :
    log ((D * (1 - δ)) ^ M) / log (exp (M * ((1 + εF) * log z)))
      = log (D * (1 - δ)) / log z / (1 + εF) := by
  rw [Real.log_pow, Real.log_exp]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp

/-- The size conditions of the lifted system, PROVED: z^c < D(1 - δ) gives exp(M c log z) ≤ D'. -/
theorem lifted_size (z D δ c : ℝ) (M : ℕ) (hz : 0 < z) (h : z ^ c < D * (1 - δ)) :
    exp (M * (c * log z)) ≤ (D * (1 - δ)) ^ M := by
  have e : exp (M * (c * log z)) = (z ^ c) ^ M := by
    rw [rpow_def_of_pos hz, ← Real.exp_nat_mul]; ring_nf
  rw [e]
  exact pow_le_pow_left₀ (rpow_pos_of_pos hz _).le h.le M

/-- **Assembly**, CONDITIONAL ON `lift_exists` and `premise_of_range`: the leaf statement verbatim. -/
theorem lifted_bound_of_allLevels_split {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
  ∀ (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ),
    (∀ n, 0 ≤ a n) → (∀ n, n ∉ supp → a n = 0) → (∀ p ∈ P, p.Prime) → (↑Q ⊆ P) →
    (∀ q ∈ Q, (q : ℝ) < z) → (∀ p ∈ P, 0 < g p ∧ g p < 1) →
    0 < εF → 0 < ε → ε < 1 / 63 → 2 ≤ z →
    FixedPremise P Q g εF z →
    let Pz := (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z)
    let S := ∑ n ∈ supp.filter (fun n => ∀ p ∈ Pz, ¬ p ∣ n), a n
    let X := ∑ n ∈ supp, a n * ∏ p ∈ Pz, (1 - g p)
    let r := fun d : ℕ => (∑ n ∈ supp.filter (fun n => d ∣ n), a n)
      - ∑ n ∈ supp, a n * ∏ p ∈ d.primeFactors, g p
    let Rκ := ∑ T ∈ Pz.powerset.filter (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < (∏ p ∈ Q, p : ℕ) * D),
      kappaT Q g T * |r (∏ p ∈ T, p)|
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    let sδ := log (D * (1 - δ)) / log z / (1 + εF)
    (z ^ (1 + εF) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 3 →
      S ≤ (2 * exp eulerMascheroniConstant / sδ + ε * C₁ * exp 2 * hS sδ) * X + Rκ) ∧
    (z ^ (2 * (1 + εF)) < D * (1 - δ) → log D / log z / (1 + εF) ≤ 4 →
      (2 * exp eulerMascheroniConstant * log (sδ - 1) / sδ - ε * C₂ * exp 2 * hS sδ) * X - Rκ
        ≤ S) := by
  intro supp a P Q g z D ha hs hP hQ hQz hg hεF hε hε63 hz hfix
  intro Pz S X r Rκ δ hδ0 hδ1 sδ
  have hzpos : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith : 1 < z)
  have h1εF : 0 < 1 + εF := by linarith
  obtain ⟨K, hK⟩ := lift_exists (εF := εF) supp a P Q g z D ha hs hP hQ hQz hg hεF hz hfix
    δ hδ0 hδ1
  obtain ⟨η, hη, Y, hY⟩ := premise_of_range hε K
  obtain ⟨M, supp', a', P', Q', g', y₀, hM, ha', hs', hP', hQ', hg', hY0, hK0, hlarge, hgη,
    hSeq, hXeq, hReq⟩ := hK η hη Y
  have hprem := hY P' Q' g' _ y₀ hP' hg' hY0 hK0 hlarge hgη
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hz' : 2 ≤ exp (M * ((1 + εF) * log z)) := by
    have hl2 : log 2 ≤ log z := log_le_log (by norm_num) hz
    have : log 2 ≤ M * ((1 + εF) * log z) := by
      have : log z ≤ (1 + εF) * log z := by nlinarith
      have : (1 + εF) * log z ≤ M * ((1 + εF) * log z) := by nlinarith
      linarith
    calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.2 this
  have H := h supp' a' P' Q' g' _ ((D * (1 - δ)) ^ M) ha' hs' hP' hQ' hg' hε hε63 hz' hprem
  dsimp only at H
  rw [lifted_level z D εF δ M hM hlogz h1εF] at H
  simp only [hSeq, hXeq] at H
  have hsδle : ∀ c : ℝ, 0 < D * (1 - δ) → sδ ≤ log D / log z / (1 + εF) := by
    intro _ hDδ
    have hD0 : 0 < D := by
      by_contra hn; have hn2 := not_lt.1 hn; nlinarith
    have : log (D * (1 - δ)) ≤ log D := log_le_log hDδ (by nlinarith)
    show log (D * (1 - δ)) / log z / (1 + εF) ≤ log D / log z / (1 + εF)
    apply div_le_div_of_nonneg_right _ h1εF.le
    exact div_le_div_of_nonneg_right this hlogz.le
  refine ⟨fun hD hs3 => ?_, fun hD hs4 => ?_⟩
  · have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsz : exp (M * ((1 + εF) * log z)) ≤ (D * (1 - δ)) ^ M :=
      lifted_size z D δ (1 + εF) M hzpos hD
    have := (H.1 hsz (le_trans (hsδle 0 hDδ) hs3))
    refine le_trans (le_of_eq ?_) (le_trans this ?_)
    · convert hSeq.symm
    · refine add_le_add le_rfl ?_
      convert hReq using 1
  · have hDδ : 0 < D * (1 - δ) := lt_trans (rpow_pos_of_pos hzpos _) hD
    have hsz : exp (M * ((1 + εF) * log z)) ^ 2 ≤ (D * (1 - δ)) ^ M := by
      have := lifted_size z D δ (2 * (1 + εF)) M hzpos hD
      rw [← Real.exp_nat_mul] at *
      convert this using 2; push_cast; ring
    have := (H.2 hsz (le_trans (hsδle 0 hDδ) hs4))
    refine le_trans ?_ (le_trans this (le_of_eq ?_))
    · refine sub_le_sub le_rfl ?_
      convert hReq using 1
    · convert hSeq

end LeanLab.BS2022GRH.SieveAllLevels1611

#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lift_exists
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.premise_of_range
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lifted_level
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lifted_size
#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.lifted_bound_of_allLevels_split

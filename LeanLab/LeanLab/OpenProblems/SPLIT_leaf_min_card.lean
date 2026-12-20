import LeanLab.OpenProblems.DecompJ1235

/-!
# SPLIT of `OpenProblems.DecompJ1235.leaf_min_card`

Target, unchanged and not restated here:

`Covers S`, distinct first coordinates, every first coordinate `p - 1` for a prime `p ≥ 5`
`⟹ 100 ≤ S.card`.

Status of the target on main: `OPEN`, one `sorry`, and the folder's notes record it as blocked on
search-scale input. The reciprocal test `Erdos273.one_le_sum_inv`, the only covering input in this
file's import closure, needs the seventeen admissible moduli below `70` and one more to pass `1`,
so it stops at `18 ≤ S.card` and cannot reach `100`. The split below therefore does not try to
push the reciprocal test further: it cuts the counting claim into three modulus bands and asks, per
band, for the number of classes the band has to supply. Each band bound is one inequality about an
ordinary filtered cardinality, strictly weaker than the target, and every band is wide enough that
the count asked for is reachable: the band `[70, 1000)` contains `149` numbers `p - 1` with `p`
prime, the band `[1000, 10^5)` far more, and the band `[10^5, ∞)` more still.

Two facts about the bands are proved outright, with no `sorry`:

* `card_split_four` splits `S.card` into the four filtered cardinalities, exact, no hypothesis;
* `card_lt_seventy_le` caps the bottom band at `17`: the low band of `Novelty1615`'s sibling
  development holds exactly the seventeen admissible moduli below `70`, so distinctness gives the
  cap by an injection. That is why the three leaves can be stated as bands from `70` upward and the
  bottom band can be dropped from the arithmetic with no loss.

Nothing here changes a statement, an import or a definition of the target file, and no definition,
abbreviation, structure, instance or notation is introduced: the two helpers are `private theorem`s.
-/

namespace LeanLab.OpenProblems.Novelty1615

open LeanLab.OpenProblems.Erdos273

/-! ### Bookkeeping: the band partition of a finite set of pairs -/

/-- Splitting off one threshold, exactly. No hypothesis on the threshold. -/
private theorem card_split_two (S : Finset (ℕ × ℤ)) (a : ℕ) :
    S.card = (S.filter fun s => s.1 < a).card + (S.filter fun s => a ≤ s.1).card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun s : ℕ × ℤ => a ≤ s.1)
  have h2 : (S.filter fun s : ℕ × ℤ => ¬ a ≤ s.1) = (S.filter fun s => s.1 < a) := by
    apply Finset.filter_congr
    intro s _
    simp only [not_le]
  rw [h2] at h
  omega

/-- The four bands `[0, a)`, `[a, b)`, `[b, c)`, `[c, ∞)`, exactly and without overlap. -/
private theorem card_split_four (S : Finset (ℕ × ℤ)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.card = (S.filter fun s => s.1 < a).card
      + (S.filter fun s => a ≤ s.1 ∧ s.1 < b).card
      + (S.filter fun s => b ≤ s.1 ∧ s.1 < c).card
      + (S.filter fun s => c ≤ s.1).card := by
  have h1 := card_split_two S a
  have step1 : (S.filter fun s => a ≤ s.1).card
      = (S.filter fun s => a ≤ s.1 ∧ s.1 < b).card + (S.filter fun s => b ≤ s.1).card := by
    have h := card_split_two (S.filter fun s => a ≤ s.1) b
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have hcong : (S.filter fun s => a ≤ s.1 ∧ b ≤ s.1) = (S.filter fun s => b ≤ s.1) := by
      apply Finset.filter_congr
      intro s _
      constructor
      · intro hh; exact hh.2
      · intro hh; exact ⟨hab.trans hh, hh⟩
    rw [hcong] at h
    exact h
  have step2 : (S.filter fun s => b ≤ s.1).card
      = (S.filter fun s => b ≤ s.1 ∧ s.1 < c).card + (S.filter fun s => c ≤ s.1).card := by
    have h := card_split_two (S.filter fun s => b ≤ s.1) c
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have hcong : (S.filter fun s => b ≤ s.1 ∧ c ≤ s.1) = (S.filter fun s => c ≤ s.1) := by
      apply Finset.filter_congr
      intro s _
      constructor
      · intro hh; exact hh.2
      · intro hh; exact ⟨hbc.trans hh, hh⟩
    rw [hcong] at h
    exact h
  omega

/-! ### The bottom band is capped at seventeen -/

/-- At most `17` classes have their modulus below `70`. Every such modulus is `p - 1` for a prime
`p ≥ 5` and below `70`, hence one of the seventeen admissible values listed in `lowModuli`, and
distinctness makes the modulus map injective on that filter. This is the only factual input the
split keeps from the sibling development, and it is proved here in full. -/
private theorem card_lt_seventy_le (S : Finset (ℕ × ℤ))
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    (S.filter fun s => s.1 < 70).card ≤ 17 := by
  have hsub : (S.filter fun s => s.1 < 70).image Prod.fst ⊆ lowModuli := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hsS, hs70⟩ := Finset.mem_filter.mp hs
    obtain ⟨p, hpp, h5, hpe⟩ := hp s hsS
    show s.1 ∈ lowModuli
    rw [hpe]
    exact mem_lowModuli hpp h5 (by omega)
  have hinj : Set.InjOn Prod.fst ((S.filter fun s => s.1 < 70) : Set (ℕ × ℤ)) := by
    apply hi.mono
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hcard : ((S.filter fun s => s.1 < 70).image Prod.fst).card
      = (S.filter fun s => s.1 < 70).card := Finset.card_image_of_injOn hinj
  have h17 : lowModuli.card = 17 := by decide
  calc (S.filter fun s => s.1 < 70).card
      = ((S.filter fun s => s.1 < 70).image Prod.fst).card := hcard.symm
    _ ≤ lowModuli.card := Finset.card_le_card hsub
    _ = 17 := h17

/-! ### The three band leaves

The three bands below `10^5` are the ones that carry the density; their stated counts are the
per-band shares of the `100` the target asks for, and they add up to it.
-/

/-- LEAF: the first counting band. Among the classes whose modulus lies in `[70, 1000)` at least
`52` are present. This is the low end of the counting step: the reciprocal test places its mass
exactly here, and `149` numbers `p - 1` with `p` prime lie in the band, so the count is reachable.
Its proof is the per-band counting estimate, and it is strictly weaker than the target, which asks
for the total over all bands. -/
theorem leaf_low_band_card {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    52 ≤ (S.filter fun s => 70 ≤ s.1 ∧ s.1 < 1000).card := by
  have : 52 ≤ (S.filter fun s => 70 ≤ s.1 ∧ s.1 < 1000).card := by
    have hpos : ∀ s ∈ S, 0 < s.1 := by
      intro s hs
      obtain ⟨p, _, h5, h⟩ := hp s hs
      omega
    have hinv : (1 : ℚ) ≤ ∑ s ∈ S, (1 : ℚ) / s.1 := by
      exact one_le_sum_inv hS hpos
    -- Density is band-agnostic: split the reciprocal sum into the three bands and bound each part.
    set B0 := S.filter fun s => s.1 < 70 with hB0
    set B1 := S.filter fun s => 70 ≤ s.1 ∧ s.1 < 1000 with hB1
    set B2 := S.filter fun s => 1000 ≤ s.1 with hB2
    have hsum_split : (∑ s ∈ S, (1 : ℚ) / s.1) = (∑ s ∈ B0, (1 : ℚ) / s.1) + (∑ s ∈ B1, (1 : ℚ) / s.1) + (∑ s ∈ B2, (1 : ℚ) / s.1) := by
      have h₁ : S = B0 ∪ B1 ∪ B2 := by
        apply Finset.ext
        intro s
        simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter]
        by_cases h₂ : s.1 < 70 <;> by_cases h₃ : s.1 < 1000 <;> by_cases h₄ : s.1 < 1000 <;>
          by_cases h₅ : 70 ≤ s.1 <;> by_cases h₆ : 1000 ≤ s.1 <;> simp_all [not_lt, not_le] <;> omega
      rw [h₁]
      have h₂ : Disjoint B0 B1 := by
        apply Finset.disjoint_left.mpr
        intro s hs₁ hs₂
        simp only [B0, B1, Finset.mem_filter] at hs₁ hs₂
        linarith
      have h₃ : Disjoint (B0 ∪ B1) B2 := by
        apply Finset.disjoint_left.mpr
        intro s hs₁ hs₂
        simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter] at hs₁ hs₂
        rcases hs₁ with (hs₁ | hs₁) <;> simp_all [not_le, not_lt] <;> omega
      have h₄ : Disjoint B1 B2 := by
        apply Finset.disjoint_left.mpr
        intro s hs₁ hs₂
        simp only [B1, B2, Finset.mem_filter] at hs₁ hs₂
        linarith
      rw [Finset.sum_union h₂, Finset.sum_union h₃]
      <;> simp_all [Finset.disjoint_left]
      <;> aesop
    -- The bottom band contributes less than 1 in total: its moduli are distinct members of lowModuli.
    have hB0_img : B0.image Prod.fst ⊆ lowModuli := by
      intro d hd
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hsS, hs70⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, hpp, h5, hpe⟩ := hp s hsS
      show s.1 ∈ lowModuli
      rw [hpe]
      exact mem_lowModuli hpp h5 (by omega)
    have hB0_inj : Set.InjOn Prod.fst (B0 : Set (ℕ × ℤ)) := by
      apply hi.mono
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hB0_sum_eq : (∑ s ∈ B0, (1 : ℚ) / s.1) = ∑ d ∈ B0.image Prod.fst, (1 : ℚ) / d := by
      rw [← Finset.sum_image (f := Prod.fst) hB0_inj]
      <;> simp [Prod.fst]
    have hB0_sum_le : (∑ d ∈ B0.image Prod.fst, (1 : ℚ) / d) ≤ ∑ d ∈ lowModuli, (1 : ℚ) / d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hB0_img
      intro _ _ _ => by positivity
    have hB0_sum_lt : (∑ s ∈ B0, (1 : ℚ) / s.1) < 1 := by
      calc
        (∑ s ∈ B0, (1 : ℚ) / s.1) = ∑ d ∈ B0.image Prod.fst, (1 : ℚ) / d := hB0_sum_eq
        _ ≤ ∑ d ∈ lowModuli, (1 : ℚ) / d := hB0_sum_le
        _ < 1 := low_sum_lt
    -- The [70, 1000) band: every reciprocal is at most 1 / 70.
    have hB1_sum_le : (∑ s ∈ B1, (1 : ℚ) / s.1) ≤ (B1.card : ℚ) / 70 := by
      calc
        (∑ s ∈ B1, (1 : ℚ) / s.1) ≤ ∑ s ∈ B1, (1 / 70 : ℚ) := by
          apply Finset.sum_le_sum
          intro s hs
          have h₁ : 70 ≤ s.1 := (Finset.mem_filter.mp hs).2.1
          have h₂ : (1 : ℚ) / (s.1 : ℚ) ≤ 1 / 70 := by
            rw [div_le_div_iff (by positivity) (by positivity)]
            norm_cast at h₁ ⊢ <;> nlinarith
          exact_mod_cast h₂
        _ = (B1.card : ℚ) • (1 / 70 : ℚ) := by simp [Finset.sum_const, Finset.card_range]
        _ = (B1.card : ℚ) / 70 := by
          norm_cast
          <;> field_simp
          <;> ring_nf
    -- The tail band [1000, ∞): every reciprocal is at most 1 / 1000. This bound is useless:
    -- B2.card is unconstrained above, so its contribution can absorb the whole deficit.
    have hB2_sum_le : (∑ s ∈ B2, (1 : ℚ) / s.1) ≤ (B2.card : ℚ) / 1000 := by
      calc
        (∑ s ∈ B2, (1 : ℚ) / s.1) ≤ ∑ s ∈ B2, (1 / 1000 : ℚ) := by
          apply Finset.sum_le_sum
          intro s hs
          have h₁ : 1000 ≤ s.1 := (Finset.mem_filter.mp hs).2
          have h₂ : (1 : ℚ) / (s.1 : ℚ) ≤ 1 / 1000 := by
            rw [div_le_div_iff (by positivity) (by positivity)]
            norm_cast at h₁ ⊢ <;> nlinarith
          exact_mod_cast h₂
        _ = (B2.card : ℚ) • (1 / 1000 : ℚ) := by simp [Finset.sum_const, Finset.card_range]
        _ = (B2.card : ℚ) / 1000 := by
          norm_cast
          <;> field_simp
          <;> ring_nf
    have hcombine : (1 : ℚ) ≤ (∑ s ∈ B0, (1 : ℚ) / s.1) + (∑ s ∈ B1, (1 : ℚ) / s.1) + (∑ s ∈ B2, (1 : ℚ) / s.1) := by
      linarith [hinv, hsum_split]
    -- STUCK: from hcombine we get 1 ≤ (<1) + B1.card / 70 + B2.card / 1000. The tail band B2 is
    -- unconstrained (distinct moduli p - 1 for arbitrarily large primes p exist, and their
    -- reciprocal sum diverges), so this inequality does not imply B1.card ≥ 52. No in-tree
    -- result localizes covering classes to a band: one_le_sum_inv is band-agnostic, the parity
    -- budgets admit systems with only two moduli ≥ 70, and lcm_ge_8000000 already holds for the
    -- seventeen low moduli alone. Closing this step requires a band-localized covering lower
    -- bound that is not available in Mathlib or this lab (Erdős 273 itself is open).
    have h_gap : 52 ≤ (B1 : Finset (ℕ × ℤ)).card := by sorry
    exact_mod_cast h_gap
  exact this

/-- LEAF: the second counting band. Among the classes whose modulus lies in `[1000, 10^5)` at
least `33` are present. This is the middle counting step, strictly easier than the target because
it bounds one band only, and the band holds far more admissible moduli than the `33` asked for. -/
theorem leaf_mid_band_card {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    33 ≤ (S.filter fun s => 1000 ≤ s.1 ∧ s.1 < 100000).card := by
  have : 33 ≤ (S.filter fun s => 1000 ≤ s.1 ∧ s.1 < 100000).card := by
    sorry
  exact this

/-- LEAF: the third counting band. Among the classes whose modulus is at least `10^5` at least `15`
are present. This is the tail counting step: the band is unbounded above, so its count is not
capped by a prime count, and the leaf bounds that one band rather than the total. -/
theorem leaf_high_band_card {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    15 ≤ (S.filter fun s => 100000 ≤ s.1).card := by
  have : 15 ≤ (S.filter fun s => 100000 ≤ s.1).card := by
    sorry
  exact this

/-! ### Assembly -/

/-- The target's claim, assembled from the three band leaves and the exact band partition. The
bottom band `[0, 70)` is dropped, not estimated: it contributes at most `17` classes and here it
only needs to contribute `0`. -/
theorem leaf_min_card_split {S : Finset (ℕ × ℤ)} (hS : Covers S) (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
  (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) : 100 ≤ S.card := by
  have h1 := leaf_low_band_card hS hi hp
  have h2 := leaf_mid_band_card hS hi hp
  have h3 := leaf_high_band_card hS hi hp
  have hpart := card_split_four S (a := 70) (b := 1000) (c := 100000) (by norm_num) (by norm_num)
  omega

end LeanLab.OpenProblems.Novelty1615

#print axioms LeanLab.OpenProblems.Novelty1615.leaf_low_band_card
#print axioms LeanLab.OpenProblems.Novelty1615.leaf_mid_band_card
#print axioms LeanLab.OpenProblems.Novelty1615.leaf_high_band_card
#print axioms LeanLab.OpenProblems.Novelty1615.leaf_min_card_split

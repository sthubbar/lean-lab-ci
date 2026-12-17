import LeanLab.OpenProblems.Erdos273

/-!
# Limits of the parity reciprocal budgets for Erdős 273

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

The public search reduces a covering with even moduli to two coverings on the two parity
classes. Each half must meet the reciprocal budget after the moduli are halved. The
example from the task841 arithmetic check satisfies those two necessary budgets, with
only 19 moduli in total and only two at least 70.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Novelty1615

open Finset

theorem parity_reciprocal_budgets_below_card_and_bands :
    ∃ E O : Finset ℕ, Disjoint E O ∧
      (∀ d ∈ E ∪ O, 4 ≤ d ∧ (d + 1).Prime) ∧
      (1 : ℚ) ≤ (∑ d ∈ E, (2 : ℚ) / d) ∧
      (1 : ℚ) ≤ (∑ d ∈ O, (2 : ℚ) / d) ∧
      (E ∪ O).card = 19 ∧
      ((E ∪ O).filter (fun d => 70 ≤ d)).card = 2 ∧
      (∀ d ∈ E ∪ O, d < 1000) := by
  refine ⟨{4, 12, 22, 28, 36, 42, 58, 60, 72}, {6, 10, 16, 18, 30, 40, 46, 52, 66, 70}, ?_⟩
  decide +kernel

open LeanLab.OpenProblems.Erdos273

/-- Select the residue classes of the given parity and renormalize their moduli and residues. -/
def parityHalf (S : Finset (ℕ × ℤ)) (r : ℤ) : Finset (ℕ × ℤ) :=
  (S.filter fun s => s.2 % 2 = r).image (fun s => (s.1 / 2, s.2 / 2))

theorem parityHalf_covers {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hEven : ∀ s ∈ S, 2 ∣ s.1) {r : ℤ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    Covers (parityHalf S r) := by
  intro x
  obtain ⟨s, hs, hdiv⟩ := hS (2 * x + r)
  obtain ⟨m, hm⟩ := hEven s hs
  obtain ⟨k, hk⟩ := hdiv
  have hmInt : (s.1 : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [hmInt, mul_assoc] at hk
  have hrem : s.2 % 2 = r := by omega
  have hhalf : s.1 / 2 = m := by omega
  have hquot : 2 * (s.2 / 2) + r = s.2 := by
    rw [← hrem]
    exact Int.mul_ediv_add_emod _ _
  refine ⟨(s.1 / 2, s.2 / 2), Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hrem⟩, rfl⟩,
    k, ?_⟩
  change x - s.2 / 2 = (↑(s.1 / 2) : ℤ) * k
  rw [hhalf]
  omega

private theorem parityHalf_injOn {S : Finset (ℕ × ℤ)} {r : ℤ}
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ))) (hEven : ∀ s ∈ S, 2 ∣ s.1) :
    Set.InjOn Prod.fst (parityHalf S r : Set (ℕ × ℤ)) := by
  intro a ha b hb hab
  have ha' : a ∈ parityHalf S r := ha
  have hb' : b ∈ parityHalf S r := hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨hs, _⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht, _⟩ := Finset.mem_filter.mp ht
  have hse := hEven s hs
  have hte := hEven t ht
  have hfst : s.1 / 2 = t.1 / 2 := hab
  have heq : s = t := hinj hs ht (by omega)
  rw [heq]

private theorem parityHalf_disjoint_moduli {S : Finset (ℕ × ℤ)} {r t : ℤ}
    (hrt : r ≠ t) (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hEven : ∀ s ∈ S, 2 ∣ s.1) :
    Disjoint ((parityHalf S r).image Prod.fst) ((parityHalf S t).image Prod.fst) := by
  apply Finset.disjoint_left.mpr
  intro m hm hn
  obtain ⟨a, ha, ham⟩ := Finset.mem_image.mp hm
  obtain ⟨b, hb, hbm⟩ := Finset.mem_image.mp hn
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hs, hsr⟩ := Finset.mem_filter.mp hs
  obtain ⟨hu, hut⟩ := Finset.mem_filter.mp hu
  have hse := hEven s hs
  have hue := hEven u hu
  change s.1 / 2 = m at ham
  change u.1 / 2 = m at hbm
  have heq : s = u := hinj hs hu (by omega)
  exact hrt (hsr.symm.trans (heq.symm ▸ hut))

private theorem even_of_prime_predecessor_family {S : Finset (ℕ × ℤ)}
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    ∀ s ∈ S, 2 ∣ s.1 := by
  intro s hs
  obtain ⟨p, hpp, hp5, hform⟩ := hp s hs
  have hodd := hpp.eq_two_or_odd.resolve_left (by omega)
  omega

private theorem exists_eligible_parityHalf {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1)
    (hEven : ∀ s ∈ S, 2 ∣ s.1) :
    ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ Covers (parityHalf S r) ∧
      Set.InjOn Prod.fst (parityHalf S r : Set (ℕ × ℤ)) ∧
      ∀ t ∈ parityHalf S r, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime := by
  have hshape : ∀ r : ℤ, 2 ∉ (parityHalf S r).image Prod.fst →
      ∀ t ∈ parityHalf S r, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime := by
    intro r htwo t ht
    have hne : t.1 ≠ 2 := fun he => htwo (Finset.mem_image.mpr ⟨t, ht, he⟩)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hs' := (Finset.mem_filter.mp hs).1
    obtain ⟨p, hpp, h5, hform⟩ := hp s hs'
    have he := hEven s hs'
    change s.1 / 2 ≠ 2 at hne
    have hprime : 2 * (s.1 / 2) + 1 = p := by omega
    exact ⟨by change 3 ≤ s.1 / 2; omega, hprime.symm ▸ hpp⟩
  by_cases htwo : 2 ∈ (parityHalf S 0).image Prod.fst
  · have hd := parityHalf_disjoint_moduli (r := 0) (t := 1) (by decide) hinj hEven
    exact ⟨1, Or.inr rfl, parityHalf_covers hS hEven (by decide) (by decide),
      parityHalf_injOn hinj hEven, hshape 1 (fun hn => Finset.disjoint_left.mp hd htwo hn)⟩
  · exact ⟨0, Or.inl rfl, parityHalf_covers hS hEven (by decide) (by decide),
      parityHalf_injOn hinj hEven, hshape 0 htwo⟩

/-- In the prime-predecessor setting one parity half is covered with distinct eligible halved
moduli of size at least three. The two halves can share no modulus. -/
theorem exists_cover_without_two_after_halving {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    ∃ T : Finset (ℕ × ℤ), Covers T ∧ Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) ∧
      ∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime := by
  obtain ⟨r, _, hC, hi, hshape⟩ := exists_eligible_parityHalf hS hinj hp (even_of_prime_predecessor_family hp)
  exact ⟨parityHalf S r, hC, hi, hshape⟩

theorem covers_iff_parityHalves {S : Finset (ℕ × ℤ)} (hEven : ∀ s ∈ S, 2 ∣ s.1) :
    Covers S ↔ Covers (parityHalf S 0) ∧ Covers (parityHalf S 1) := by
  constructor
  · intro hS
    exact ⟨parityHalf_covers hS hEven (by decide) (by decide),
      parityHalf_covers hS hEven (by decide) (by decide)⟩
  · rintro ⟨hZero, hOne⟩ z
    have hparity : z % 2 = 0 ∨ z % 2 = 1 := by omega
    have hcover : Covers (parityHalf S (z % 2)) := by
      rcases hparity with h | h
      · simpa only [h] using hZero
      · simpa only [h] using hOne
    obtain ⟨t, ht, k, hk⟩ := hcover (z / 2)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hs
    have hmul : 2 * (s.1 / 2) = s.1 := Nat.mul_div_cancel' (hEven s hs)
    have hmulInt : 2 * ((s.1 / 2 : ℕ) : ℤ) = s.1 := by exact_mod_cast hmul
    refine ⟨s, hs, k, ?_⟩
    change z / 2 - s.2 / 2 = (↑(s.1 / 2) : ℤ) * k at hk
    rw [← hmulInt, mul_assoc, ← hk]
    omega

theorem lcm_eq_two_mul_lcm_parityHalves {S : Finset (ℕ × ℤ)}
    (hS : S.Nonempty) (hEven : ∀ s ∈ S, 2 ∣ s.1) :
    S.lcm Prod.fst = 2 * ((parityHalf S 0) ∪ (parityHalf S 1)).lcm Prod.fst := by
  let T := parityHalf S 0 ∪ parityHalf S 1
  let L := S.lcm Prod.fst
  change L = 2 * T.lcm Prod.fst
  have hEvenL : 2 ∣ L := by
    obtain ⟨s, hs⟩ := hS
    exact (hEven s hs).trans (Finset.dvd_lcm hs)
  have hscale : 2 * (L / 2) = L := Nat.mul_div_cancel' hEvenL
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro s hs
    let t : ℕ × ℤ := (s.1 / 2, s.2 / 2)
    have hparity : s.2 % 2 = 0 ∨ s.2 % 2 = 1 := by omega
    have ht : t ∈ T := by
      rcases hparity with hr | hr
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hr⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hr⟩, rfl⟩)
    have hdiv : s.1 / 2 ∣ T.lcm Prod.fst := Finset.dvd_lcm ht
    simpa only [Nat.mul_div_cancel' (hEven s hs)] using Nat.mul_dvd_mul_left 2 hdiv
  · rw [← hscale]
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro t ht
    obtain ⟨r, hr⟩ : ∃ r : ℤ, t ∈ parityHalf S r := by
      rcases Finset.mem_union.mp ht with ht | ht
      · exact ⟨0, ht⟩
      · exact ⟨1, ht⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    have hs' := (Finset.mem_filter.mp hs).1
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [Nat.mul_div_cancel' (hEven s hs'), hscale]
    exact Finset.dvd_lcm hs'

/-- The earlier finite search reported in the unpaginated Computation section.
https://github.com/veljjanoski/erdos273 -/
def HalvedPoolLcmBound15120 : Prop :=
  ∀ T : Finset (ℕ × ℤ), Covers T → Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) →
    (∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime) → 15120 < T.lcm Prod.fst

theorem lcm_gt_30240_of_halvedPoolBound (hBound : HalvedPoolLcmBound15120)
    {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    30240 < S.lcm Prod.fst := by
  have hEven := even_of_prime_predecessor_family hp
  obtain ⟨r, hr, hCover, hInj, hForm⟩ := exists_eligible_parityHalf hS hinj hp hEven
  have hLarge := hBound (parityHalf S r) hCover hInj hForm
  let halves := parityHalf S 0 ∪ parityHalf S 1
  have hDvd : (parityHalf S r).lcm Prod.fst ∣ halves.lcm Prod.fst := by
    apply Finset.lcm_dvd
    intro t ht
    apply Finset.dvd_lcm
    rcases hr with rfl | rfl
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ ht
  obtain ⟨s, hs, _⟩ := hS 0
  have hWhole : S.lcm Prod.fst = 2 * halves.lcm Prod.fst :=
    lcm_eq_two_mul_lcm_parityHalves ⟨s, hs⟩ hEven
  have hNonzero : S.lcm Prod.fst ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro t ht
    obtain ⟨p, hpp, h5, hform⟩ := hp t ht
    omega
  have hLe := Nat.le_of_dvd (by omega : 0 < halves.lcm Prod.fst) hDvd
  omega

end LeanLab.OpenProblems.Novelty1615

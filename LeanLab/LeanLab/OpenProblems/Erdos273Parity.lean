import LeanLab.OpenProblems.Erdos273

/-!
# Parity reduction for Erdős problem 273

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The source is the parity reduction in the public search notes.
https://github.com/veljjanoski/erdos273
-/
namespace LeanLab.OpenProblems.Erdos273

/-- Dividing by two within a parity gives a covering on that half. -/
theorem parity_half_covers {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (heven : ∀ s ∈ S, 2 ∣ s.1) (r : Fin 2) :
    Covers ((S.filter (fun s => s.2 % 2 = (r.val : ℤ))).image
      (fun s => (s.1 / 2, s.2 / 2))) := by
  intro y
  obtain ⟨s, hs, hdiv⟩ := hS (2 * y + (r.val : ℤ))
  obtain ⟨k, hk⟩ := heven s hs
  have hkZ : (s.1 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  have hdiv2 : (2 : ℤ) ∣ 2 * y + (r.val : ℤ) - s.2 := by
    exact (show (2 : ℤ) ∣ (s.1 : ℤ) from ⟨k, hkZ⟩).trans hdiv
  have hrange : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
  have hparity : s.2 % 2 = (r.val : ℤ) := by
    obtain ⟨z, hz⟩ := hdiv2
    omega
  refine ⟨(s.1 / 2, s.2 / 2),
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hparity⟩, rfl⟩, ?_⟩
  obtain ⟨t, ht⟩ := hdiv
  have hhalf : s.1 / 2 = k := by omega
  have heq : 2 * (y - s.2 / 2) = 2 * ((k : ℤ) * t) := by
    rw [hkZ, mul_assoc] at ht
    have hd := Int.emod_add_mul_ediv s.2 2
    omega
  refine ⟨t, ?_⟩
  change y - s.2 / 2 = (↑(s.1 / 2) : ℤ) * t
  rw [hhalf]
  omega

/-- Distinct even moduli give disjoint halved modulus sets across the two parities. -/
theorem parity_half_moduli_disjoint {S : Finset (ℕ × ℤ)}
    (heven : ∀ s ∈ S, 2 ∣ s.1) (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ))) :
    Disjoint ((S.filter (fun s => s.2 % 2 = 0)).image (fun s => s.1 / 2))
      ((S.filter (fun s => s.2 % 2 = 1)).image (fun s => s.1 / 2)) := by
  apply Finset.disjoint_left.mpr
  intro d h0 h1
  obtain ⟨s, hs, hsD⟩ := Finset.mem_image.mp h0
  obtain ⟨t, ht, htD⟩ := Finset.mem_image.mp h1
  obtain ⟨hsS, hs0⟩ := Finset.mem_filter.mp hs
  obtain ⟨htS, ht1⟩ := Finset.mem_filter.mp ht
  have heq : s.1 = t.1 := by
    have hsEven := heven s hsS
    have htEven := heven t htS
    omega
  have hst : s = t := hi hsS htS heq
  simp [hst, ht1] at hs0

#print axioms parity_half_covers
#print axioms parity_half_moduli_disjoint

/-- Combining coverings on the even and odd halves covers every integer. -/
theorem covers_of_parity_halves {A B : Finset (ℕ × ℤ)} (hA : Covers A) (hB : Covers B) :
    Covers (A.image (fun s => (2 * s.1, 2 * s.2)) ∪
      B.image (fun s => (2 * s.1, 2 * s.2 + 1))) := by
  intro x
  have hdiv (s : ℕ × ℤ) (r : ℤ) (hr : x % 2 = r) (hs : (s.1 : ℤ) ∣ x / 2 - s.2) :
      ((2 * s.1 : ℕ) : ℤ) ∣ x - (2 * s.2 + r) := by
    have he := Int.emod_add_mul_ediv x 2
    rw [show x - (2 * s.2 + r) = 2 * (x / 2 - s.2) by omega]
    push_cast
    exact mul_dvd_mul_left 2 hs
  by_cases h0 : x % 2 = 0
  · obtain ⟨s, hs, hhit⟩ := hA (x / 2)
    exact ⟨(2 * s.1, 2 * s.2), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩),
      by simpa using hdiv s 0 h0 hhit⟩
  · have h1 : x % 2 = 1 := by omega
    obtain ⟨s, hs, hhit⟩ := hB (x / 2)
    exact ⟨(2 * s.1, 2 * s.2 + 1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩),
      hdiv s 1 h1 hhit⟩

#print axioms covers_of_parity_halves


/-- Each parity half inherits distinct moduli. -/
theorem parity_half_moduli_injective {S : Finset (ℕ × ℤ)}
    (heven : ∀ s ∈ S, 2 ∣ s.1) (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ))) (r : Fin 2) :
    Set.InjOn Prod.fst (((S.filter (fun s => s.2 % 2 = (r.val : ℤ))).image
      (fun s => (s.1 / 2, s.2 / 2))) : Set (ℕ × ℤ)) := by
  intro a ha b hb he
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  have hsS := (Finset.mem_filter.mp hs).1
  have htS := (Finset.mem_filter.mp ht).1
  have hEvenS := heven s hsS
  have hEvenT := heven t htS
  have hst : s.1 = t.1 := by
    change s.1 / 2 = t.1 / 2 at he
    omega
  exact congrArg (fun q : ℕ × ℤ => (q.1 / 2, q.2 / 2)) (hi hsS htS hst)

#print axioms parity_half_moduli_injective

/-- Twice the least common multiple of a half divides the original period. -/
theorem parity_half_lcm_dvd {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (heven : ∀ s ∈ S, 2 ∣ s.1) (r : Fin 2) :
    2 * (((S.filter (fun s => s.2 % 2 = (r.val : ℤ))).image
      (fun s => (s.1 / 2, s.2 / 2))).lcm Prod.fst) ∣ S.lcm Prod.fst := by
  obtain ⟨s, hs, _⟩ := hS 0
  have hL : 2 ∣ S.lcm Prod.fst := (heven s hs).trans (Finset.dvd_lcm hs)
  have hd : (((S.filter (fun s => s.2 % 2 = (r.val : ℤ))).image
      (fun s => (s.1 / 2, s.2 / 2))).lcm Prod.fst) ∣ S.lcm Prod.fst / 2 := by
    apply Finset.lcm_dvd
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have huS := (Finset.mem_filter.mp hu).1
    obtain ⟨a, ha⟩ := heven u huS
    obtain ⟨b, hb⟩ := Finset.dvd_lcm (f := Prod.fst) huS
    refine ⟨b, ?_⟩
    change S.lcm Prod.fst / 2 = u.1 / 2 * b
    rw [hb, ha, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  simpa only [Nat.mul_div_cancel' hL] using Nat.mul_dvd_mul_left 2 hd

#print axioms parity_half_lcm_dvd

private theorem prime_parity_half_with_period {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    ∃ T : Finset (ℕ × ℤ), Covers T ∧ Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) ∧
      (∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime) ∧ 2 * T.lcm Prod.fst ∣ S.lcm Prod.fst := by
  have heven : ∀ s ∈ S, 2 ∣ s.1 := by
    intro s hs
    obtain ⟨p, hprime, h5, he⟩ := hp s hs
    have ho := hprime.eq_two_or_odd.resolve_left (by omega)
    omega
  have finish (r : Fin 2)
      (hr : 2 ∉ (S.filter (fun s => s.2 % 2 = (r.val : ℤ))).image
        (fun s => s.1 / 2)) :
      ∃ T : Finset (ℕ × ℤ), Covers T ∧ Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) ∧
        (∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime) ∧ 2 * T.lcm Prod.fst ∣ S.lcm Prod.fst := by
    refine ⟨_, parity_half_covers hS heven r, parity_half_moduli_injective heven hi r, ?_, parity_half_lcm_dvd hS heven r⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hsS := (Finset.mem_filter.mp hs).1
    obtain ⟨p, hprime, h5, he⟩ := hp s hsS
    have hEven := heven s hsS
    have hne : s.1 / 2 ≠ 2 := fun h => hr (Finset.mem_image.mpr ⟨s, hs, h⟩)
    have hshape : 2 * (s.1 / 2) + 1 = p := by omega
    exact ⟨by omega, hshape ▸ hprime⟩
  by_cases h0 : 2 ∈ (S.filter (fun s => s.2 % 2 = 0)).image (fun s => s.1 / 2)
  · refine finish 1 ?_
    exact fun h1 => Finset.disjoint_left.mp (parity_half_moduli_disjoint heven hi) h0 h1
  · exact finish 0 h0

/-- One of the two halves is a distinct covering by moduli at least three with prime doubles plus one. -/
theorem exists_prime_parity_half_ge_three {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    ∃ T : Finset (ℕ × ℤ), Covers T ∧ Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) ∧
      ∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime := by
  obtain ⟨T, hT, hiT, hpT, _⟩ := prime_parity_half_with_period hS hi hp
  exact ⟨T, hT, hiT, hpT⟩

#print axioms exists_prime_parity_half_ge_three

/-- Exclusion through 15120 in the prime half gives the earlier period bound. -/
theorem lcm_gt_30240_of_prime_half_exclusion
    (hexclude : ∀ T : Finset (ℕ × ℤ), Covers T → Set.InjOn Prod.fst (T : Set (ℕ × ℤ)) →
      (∀ t ∈ T, 3 ≤ t.1 ∧ (2 * t.1 + 1).Prime) → 15120 < T.lcm Prod.fst)
    {S : Finset (ℕ × ℤ)} (hS : Covers S) (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) :
    30240 < S.lcm Prod.fst := by
  obtain ⟨T, hT, hiT, hpT, hdiv⟩ := prime_parity_half_with_period hS hi hp
  have hL : 0 < S.lcm Prod.fst := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨s, hs, hs0⟩ := (Set.mem_image _ _ _).1 (Finset.lcm_eq_zero_iff.1 h0)
    obtain ⟨p, _, h5, he⟩ := hp s hs
    omega
  have hsmall := hexclude T hT hiT hpT
  have hle := Nat.le_of_dvd hL hdiv
  omega

#print axioms lcm_gt_30240_of_prime_half_exclusion

/-- Lifting two distinct coverings with disjoint moduli preserves distinctness. -/
theorem parity_lift_moduli_injective {A B : Finset (ℕ × ℤ)}
    (hA : Set.InjOn Prod.fst (A : Set (ℕ × ℤ)))
    (hB : Set.InjOn Prod.fst (B : Set (ℕ × ℤ)))
    (hAB : Disjoint (A.image Prod.fst) (B.image Prod.fst)) :
    Set.InjOn Prod.fst ((A.image (fun s => (2 * s.1, 2 * s.2)) ∪
      B.image (fun s => (2 * s.1, 2 * s.2 + 1))) : Set (ℕ × ℤ)) := by
  have base_eq {s t : ℕ × ℤ} (h : 2 * s.1 = 2 * t.1) : s.1 = t.1 := by omega
  have cross {s t : ℕ × ℤ} (hs : s ∈ A) (ht : t ∈ B) (h : s.1 = t.1) : False := by
    exact Finset.disjoint_left.mp hAB (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      (Finset.mem_image.mpr ⟨t, ht, h.symm⟩)
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx) <;>
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  · exact congrArg (fun s : ℕ × ℤ => (2 * s.1, 2 * s.2)) (hA hs ht (base_eq hxy))
  · exact (cross hs ht (base_eq hxy)).elim
  · exact (cross ht hs (base_eq hxy.symm)).elim
  · exact congrArg (fun s : ℕ × ℤ => (2 * s.1, 2 * s.2 + 1)) (hB hs ht (base_eq hxy))

#print axioms parity_lift_moduli_injective

end LeanLab.OpenProblems.Erdos273

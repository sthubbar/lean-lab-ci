import LeanLab.OpenProblems.Erdos273Quotient

/-!
# A lower bound of twenty classes in Erdős problem 273

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The three smallest admissible moduli must occur if there are at most nineteen classes.
Their residue classes overlap and lower the total coverage bound below one.
-/

namespace LeanLab.OpenProblems.Erdos273

open LeanLab.OpenProblems.Erdos273Quotient (countBlocks)

private def smallestNineteen : Finset ℕ := insert 72 (insert 70 lowModuli)

private theorem smallestNineteen_pos (d : ℕ) (hd : d ∈ smallestNineteen) : 0 < d ∧ d ≤ 72 := by
  have hall : ∀ m ∈ smallestNineteen, 0 < m ∧ m ≤ 72 := by decide +kernel
  exact hall _ hd

private theorem all_small_mem (d : ℕ) (hform : ∃ p, Nat.Prime p ∧ 5 ≤ p ∧ d = p - 1)
    (hd : d < 72) : d ∈ smallestNineteen := by
  obtain ⟨p, hp, hp5, rfl⟩ := hform
  by_cases h70 : p - 1 < 70
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_lowModuli hp hp5 h70))
  · have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    have hd70 : p - 1 = 70 := by omega
    simp [smallestNineteen, hd70]

private theorem budget (T D : Finset ℕ) (hc : T.card ≤ 19)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ 72)
    (hlarge : ∀ d ∈ T, d ∉ D → 72 ≤ d) :
    (∑ d ∈ T, (1 : ℚ) / d) ≤ (19 : ℚ) / 72 + ∑ d ∈ D, ((1 : ℚ) / d - 1 / 72) := by
  let w := fun d : ℕ => (1 : ℚ) / d - 1 / 72
  have hnonpos : ∑ d ∈ T \ D, w d ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hd
    have hbig : (72 : ℚ) ≤ d := by exact_mod_cast hlarge d ht hn
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by norm_num) hbig)
  have hnonneg : ∀ d ∈ D, 0 ≤ w d := by
    intro d hd
    obtain ⟨hp, hh⟩ := hD d hd
    have hp' : (0 : ℚ) < d := by exact_mod_cast hp
    have hh' : (d : ℚ) ≤ 72 := by exact_mod_cast hh
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp' hh')
  have hle : ∑ d ∈ T ∩ D, w d ≤ ∑ d ∈ D, w d :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun d hd _ => hnonneg d hd)
  have hsplit : (T \ D) ∪ (T ∩ D) = T := by
    ext d
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdis : Disjoint (T \ D) (T ∩ D) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hs := Finset.sum_union (f := w) hdis
  rw [hsplit] at hs
  have h := hs.le.trans (add_le_add hnonpos hle)
  simp only [zero_add, w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h ⊢
  have hc' : (T.card : ℚ) ≤ 19 := by exact_mod_cast hc
  linarith

private theorem budget_full :
    (19 : ℚ) / 72 + ∑ d ∈ smallestNineteen, ((1 : ℚ) / d - 1 / 72) < 1 + 1 / 30 := by
  decide +kernel

private theorem budget_missing (d : ℕ) (hd : d ∈ ({4, 6, 10} : Finset ℕ)) :
    (19 : ℚ) / 72 + ∑ m ∈ smallestNineteen.erase d, ((1 : ℚ) / m - 1 / 72) < 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem three_classes_at_most (a : Fin 4) (b : Fin 6) (c : Fin 10) :
    (List.range 60).countP (fun x => x % 4 == a.val || x % 6 == b.val || x % 10 == c.val) ≤ 29 := by
  revert a b c
  decide +kernel




private theorem mod_of_hit (x m : ℕ) (a : ℤ) (hm : 0 < m)
    (h : (m : ℤ) ∣ (x : ℤ) - a) : x % m = (a % (m : ℤ)).toNat := by
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hEq : (x : ℤ) % (m : ℤ) = a % (m : ℤ) := (Int.modEq_iff_dvd.mpr h).symm
  exact_mod_cast (by rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')]; exact hEq :
    ((x % m : ℕ) : ℤ) = ↑(a % (m : ℤ)).toNat)

private theorem inv_sum_with_three {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hpos : ∀ s ∈ S, 0 < s.1)
    {A B C : ℕ × ℤ} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (h4 : A.1 = 4) (h6 : B.1 = 6) (h10 : C.1 = 10) :
    (1 : ℚ) + 1 / 30 ≤ ∑ s ∈ S, (1 : ℚ) / s.1 := by
  let P : Finset (ℕ × ℤ) := {A, B, C}
  let T := S \ P
  have hP : P ⊆ S := by
    intro s hs
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  let N := ∏ s ∈ S, s.1
  let M := N * 60
  have hN : 0 < N := Finset.prod_pos hpos
  have hM : 0 < M := by dsimp [M]; positivity
  have hmDiv (s : ℕ × ℤ) (hs : s ∈ S) : s.1 ∣ M :=
    (Finset.dvd_prod_of_mem Prod.fst hs).trans (Nat.dvd_mul_right N 60)
  let a : Fin 4 := ⟨(A.2 % 4).toNat, by omega⟩
  let b : Fin 6 := ⟨(B.2 % 6).toNat, by omega⟩
  let c : Fin 10 := ⟨(C.2 % 10).toNat, by omega⟩
  let p := fun x : ℕ => x % 4 == a.val || x % 6 == b.val || x % 10 == c.val
  let F := (Finset.range M).filter (fun x => p (x % 60) = true)
  let G := fun s : ℕ × ℤ => (Finset.range M).filter fun x : ℕ => (s.1 : ℤ) ∣ (x : ℤ) - s.2
  have hF : F.card ≤ N * 29 := by
    have hlen : F.card = (List.range M).countP (fun x => p (x % 60)) := by
      rw [List.countP_eq_length_filter]
      simpa only [F, List.toFinset_filter, List.toFinset_range] using
        (List.toFinset_card_of_nodup ((List.nodup_range (n := M)).filter (fun x => p (x % 60))))
    rw [hlen, show M = N * 60 from rfl, countBlocks]
    exact Nat.mul_le_mul_left N (three_classes_at_most a b c)
  have hAll : Finset.range M ⊆ F ∪ T.biUnion G := by
    intro x hx
    obtain ⟨s, hs, hsHit⟩ := hS (x : ℤ)
    rw [Finset.mem_union]
    by_cases hSP : s ∈ P
    · left
      apply Finset.mem_filter.mpr
      refine ⟨hx, ?_⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hSP
      rcases hSP with rfl | rfl | rfl
      · have hh : x % 4 = (s.2 % 4).toNat := by
          simpa [h4] using mod_of_hit x s.1 s.2 (hpos s hs) hsHit
        simp [p, a, Nat.mod_mod_of_dvd x (by decide : 4 ∣ 60), hh]
      · have hh : x % 6 = (s.2 % 6).toNat := by
          simpa [h6] using mod_of_hit x s.1 s.2 (hpos s hs) hsHit
        simp [p, b, Nat.mod_mod_of_dvd x (by decide : 6 ∣ 60), hh]
      · have hh : x % 10 = (s.2 % 10).toNat := by
          simpa [h10] using mod_of_hit x s.1 s.2 (hpos s hs) hsHit
        simp [p, c, Nat.mod_mod_of_dvd x (by decide : 10 ∣ 60), hh]
    · right
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hs, hSP⟩,
        Finset.mem_filter.mpr ⟨hx, hsHit⟩⟩
  have hNat : M ≤ N * 29 + ∑ s ∈ T, M / s.1 := by
    calc
      M = (Finset.range M).card := (Finset.card_range M).symm
      _ ≤ (F ∪ T.biUnion G).card := Finset.card_le_card hAll
      _ ≤ F.card + (T.biUnion G).card := Finset.card_union_le _ _
      _ ≤ N * 29 + ∑ s ∈ T, (G s).card :=
        add_le_add hF Finset.card_biUnion_le
      _ ≤ _ := by
        gcongr with s hs
        have hs' := (Finset.mem_sdiff.mp hs).1
        exact card_class_le (hpos s hs') (hmDiv s hs') s.2
  have hRat : (M : ℚ) ≤ (N : ℚ) * 29 + ∑ s ∈ T, (M : ℚ) / s.1 := by
    calc
      (M : ℚ) ≤ ((N * 29 + ∑ s ∈ T, M / s.1 : ℕ) : ℚ) := by exact_mod_cast hNat
      _ = (N : ℚ) * 29 + ∑ s ∈ T, ((M / s.1 : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ _ := add_le_add_right (Finset.sum_le_sum fun _ _ => Nat.cast_div_le) _
  have hMrat : 0 < (M : ℚ) := by exact_mod_cast hM
  have htail : (1 : ℚ) ≤ 29 / 60 + ∑ s ∈ T, (1 : ℚ) / s.1 := by
    apply le_of_mul_le_mul_left ?_ hMrat
    have hf : (M : ℚ) * (29 / 60) = (N : ℚ) * 29 := by simp [M]; ring
    rw [mul_add, hf, Finset.mul_sum, mul_one]
    simpa only [one_div, div_eq_mul_inv, one_mul] using hRat
  have hAB : A ≠ B := by intro h; rw [h, h6] at h4; omega
  have hAC : A ≠ C := by intro h; rw [h, h10] at h4; omega
  have hBC : B ≠ C := by intro h; rw [h, h10] at h6; omega
  have hPsum : (∑ s ∈ P, (1 : ℚ) / s.1) = 31 / 60 := by
    simp only [P, Finset.sum_insert (by simp [hAB, hAC] : A ∉ ({B, C} : Finset (ℕ × ℤ))),
      Finset.sum_insert (by simpa using hBC : B ∉ ({C} : Finset (ℕ × ℤ))),
      Finset.sum_singleton, h4, h6, h10]
    norm_num
  have hsum := Finset.sum_sdiff (f := fun s : ℕ × ℤ => (1 : ℚ) / s.1) hP
  rw [hPsum] at hsum
  linarith

/-- The overlap of the first three admissible moduli rules out nineteen congruences. -/
theorem card_ge_20 {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1) : 20 ≤ S.card := by
  by_contra! hcard
  have hpos : ∀ s ∈ S, 0 < s.1 := by
    intro s hs
    obtain ⟨p, _, hp5, he⟩ := hp s hs
    omega
  let T := S.image Prod.fst
  have hc : T.card ≤ 19 := by
    rw [Finset.card_image_of_injOn hi]
    omega
  have hsmall (d : ℕ) (hd : d ∈ T) (hlt : d < 72) : d ∈ smallestNineteen := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    exact all_small_mem _ (hp s hs) hlt
  have he : ∑ s ∈ S, (1 : ℚ) / s.1 = ∑ d ∈ T, (1 : ℚ) / d :=
    (Finset.sum_image (f := fun d : ℕ => (1 : ℚ) / d) hi).symm
  have hAll (d : ℕ) (hd : d ∈ ({4, 6, 10} : Finset ℕ)) : d ∈ T := by
    by_contra hnot
    have hlarge (m : ℕ) (hm : m ∈ T) (hn : m ∉ smallestNineteen.erase d) : 72 ≤ m := by
      by_contra! hl
      exact hn (Finset.mem_erase.mpr ⟨fun he' => hnot (he' ▸ hm), hsmall m hm hl⟩)
    have hb := budget _ _ hc (fun m hm => smallestNineteen_pos m ((Finset.mem_erase.mp hm).2)) hlarge
    have hsum := one_le_sum_inv hS hpos
    rw [he] at hsum
    linarith [budget_missing d hd]
  obtain ⟨A, hA, h4⟩ := Finset.mem_image.mp (hAll 4 (by decide))
  obtain ⟨B, hB, h6⟩ := Finset.mem_image.mp (hAll 6 (by decide))
  obtain ⟨C, hC, h10⟩ := Finset.mem_image.mp (hAll 10 (by decide))
  have hLower := inv_sum_with_three hS hpos hA hB hC h4 h6 h10
  rw [he] at hLower
  have hUpper := budget T smallestNineteen hc smallestNineteen_pos
    (fun m hm hn => Nat.le_of_not_gt (fun hl => hn (hsmall m hm hl)))
  linarith [budget_full]

#print axioms card_ge_20

/-- The overlap-adjusted reciprocal sum and the period bound allow fewer than 100 moduli. -/
theorem necessary_cardinality_tests_insufficient :
    ∃ T : Finset ℕ,
      (∀ d ∈ T, 4 ≤ d ∧ (d + 1).Prime) ∧
      (1 : ℚ) + 1 / 30 ≤ (∑ d ∈ T, (1 : ℚ) / d) ∧
      8000000 ≤ T.lcm id ∧ T.card = 20 ∧
      (T.filter fun d => 70 ≤ d ∧ d < 1000).card = 3 ∧
      (T.filter fun d => 1000 ≤ d ∧ d < 100000).card = 0 ∧
      (T.filter fun d => 100000 ≤ d).card = 0 := by
  let T : Finset ℕ := {4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78}
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · norm_num [T, Finset.sum_insert, Finset.sum_singleton]
  all_goals decide +kernel

#print axioms necessary_cardinality_tests_insufficient

end LeanLab.OpenProblems.Erdos273

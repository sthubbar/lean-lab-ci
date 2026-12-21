theorem cray_pointwise_cover_to_bool (B : ℕ) (qs : List ℕ)
    (hprim : ∀ q ∈ qs, q.Prime)
    (hcover : ∀ j < (10 ^ 9) / 2 + 1, ∃ q ∈ qs,
      q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime) :
    ∃ qs' : List ℕ, (∀ q ∈ qs', q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs'.any (fun q => decide
          (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime))) = true := by
  refine ⟨qs, hprim, List.all_eq_true.mpr fun j hj => ?_⟩
  have hjr := List.mem_range.mp hj
  obtain ⟨q, hqm, hle, hp⟩ := hcover j hjr
  exact List.any_eq_true.mpr ⟨q, hqm, by exact decide_eq_true ⟨hle, hp⟩⟩

#print axioms cray_pointwise_cover_to_bool

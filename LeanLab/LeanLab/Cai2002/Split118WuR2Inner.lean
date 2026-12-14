/-
Split of the MEDIUM LEAF `leaf_wu_R2_inner_primitive`, Split118WuR2Reduce.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 117. ROUTE BURST burst-20261210, session S1,
KEEP GOING on target Cai2002, part p9 of claude/Cai2002-S1-b1210.

* PROVED `wu_R2_inner_triangle`: wuR2Inner at most the sum over non principal chi mod q of the
  norm of the sum over l of g(l) chi(l) times the sum of Lambda(n) chi(n).
* PROVED `leaf_wu_R2_induced_sum`, formerly a LEAF of class MEDIUM, proved in burst-20261211
  session S1: that sum is at most the sum over f | q, f at least 2, and primitive chi* mod f of
  |E_q(z, h, chi*)|, by chi to its primitive inducing character.
* PROVED `wu_R2_inner_primitive_of_parts`: the exact statement of `leaf_wu_R2_inner_primitive`.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Reduce

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- Wu 1993 page 117, the first step of the passage to primitive characters: the sum over l and
over non principal chi mod q swapped, the triangle inequality over chi, and |conj chi(a)| = 1 for
a prime to q. -/
theorem wu_R2_inner_triangle (g : ℕ → ℝ) (L q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (z h : ℝ) :
    wuR2Inner g L z h q a ≤
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := by
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  unfold wuR2Inner
  rw [dif_neg hq0]
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  set T := (Icc 1 L).filter (fun l => l.Coprime q) with hT
  set S : ℕ → DirichletCharacter ℂ q → ℂ := fun l χ =>
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hS
  have hswap : ∑ l ∈ T, (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) * S l χ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        conj (χ (a : ZMod q)) * ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod q) * S l χ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    by_cases h1 : χ = 1
    · simp [h1]
    · rw [if_pos h1]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [if_neg h1]
      ring
  rw [hswap]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  congr 1
  · ext χ; simp
  funext χ
  have hn : ‖χ (a : ZMod q)‖ = 1 := by
    have := DirichletCharacter.unit_norm_eq_one χ hunit.unit
    rwa [IsUnit.unit_spec] at this
  rw [norm_mul, Complex.norm_conj, hn, one_mul]

open Classical in
/-- Proved here, formerly a LEAF: Wu 1993 page 117, each non principal chi mod q, q at least 1,
is induced by its primitive character chi* mod f, f the conductor, f | q and f at least 2 since chi is not
principal, and chi to the pair f, chi* is injective. For l prime to q, chi(l) = chi*(l); for
every n, chi(n) = chi*(n) when (n, q) = 1 and chi(n) = 0 otherwise, so the inner sum for chi is
E_q(z, h, chi*), the n sum of `wuEm` with (n, q) = 1. Formerly class MEDIUM. -/
theorem leaf_wu_R2_induced_sum :
    ∀ (g : ℕ → ℝ) (L q : ℕ), 1 ≤ q → ∀ z h : ℝ,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖wuEm g L q χ z h‖ := by
  intro g L q hq z h
  -- the inner sum for chi is E_q(z, h, chi*) with chi* the primitive character inducing chi
  have heq : ∀ χ : DirichletCharacter ℂ q,
      ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
        wuEm g L q χ.primitiveCharacter z h := by
    intro χ
    have hcop : ∀ m : ℕ, m.Coprime q →
        χ (m : ZMod q) = χ.primitiveCharacter (m : ZMod χ.conductor) := by
      intro m hm
      have hm' : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hm
      have := χ.primitiveCharacter_apply_of_isCoprime hm'
      simpa using this.symm
    unfold wuEm
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hlq : l.Coprime q := (Finset.mem_filter.mp hl).2
    rw [hcop l hlq]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hnq : n.Coprime q
    · rw [hcop n hnq]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · have hnu : ¬ IsUnit (n : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact hnq
      simp [hnq, χ.map_nonunit hnu]
  -- chi to the pair (conductor, primitive character) is injective, with left inverse changeLevel
  let σ : DirichletCharacter ℂ q → (Σ f : ℕ, DirichletCharacter ℂ f) :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  let τ : (Σ f : ℕ, DirichletCharacter ℂ f) → DirichletCharacter ℂ q :=
    fun s => if hs : s.1 ∣ q then DirichletCharacter.changeLevel hs s.2 else 1
  have hleft : Function.LeftInverse τ σ := by
    intro χ
    simp only [τ, σ, dif_pos χ.conductor_dvd_level]
    exact χ.changeLevel_primitiveCharacter
  have hinj : ∀ s : Finset (DirichletCharacter ℂ q), Set.InjOn σ (s : Set _) :=
    fun _ _ _ _ _ e => hleft.injective e
  calc _ = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖wuEm g L q (σ χ).2 z h‖ := by
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [heq χ]
    _ = ∑ s ∈ ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).image σ,
          ‖wuEm g L q s.2 z h‖ := (Finset.sum_image
            (f := fun s : (Σ f : ℕ, DirichletCharacter ℂ f) => ‖wuEm g L q s.2 z h‖) (hinj _)).symm
    _ ≤ ∑ s ∈ (q.divisors.filter (fun f => 2 ≤ f)).sigma
          (fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)),
          ‖wuEm g L q s.2 z h‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro s hs
          obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hs
          have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          haveI : NeZero q := ⟨by omega⟩
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨⟨χ.conductor_dvd_level, NeZero.ne q⟩, ?_⟩, Finset.mem_univ _,
            χ.primitiveCharacter_isPrimitive⟩
          have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
          have h1 : χ.conductor ≠ 1 := fun e =>
            hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr e)
          show 2 ≤ χ.conductor
          omega
    _ = _ := Finset.sum_sigma _ _ _

/-- The exact statement of `leaf_wu_R2_inner_primitive` from `wu_R2_inner_triangle` and
`leaf_wu_R2_induced_sum`, both proved. -/
theorem wu_R2_inner_primitive_of_parts : type_of% leaf_wu_R2_inner_primitive := by
  intro g L q a hq ha z h
  exact (wu_R2_inner_triangle g L q a hq ha z h).trans (leaf_wu_R2_induced_sum g L q hq z h)

#print axioms wu_R2_inner_triangle
#print axioms leaf_wu_R2_induced_sum
#print axioms wu_R2_inner_primitive_of_parts

end LeanLab.Cai2002

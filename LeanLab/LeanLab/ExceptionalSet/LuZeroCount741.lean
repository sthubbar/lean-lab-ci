/-
Lu 2010, page 2369, the zero count used below the critical line in display 39.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Lu2010Formula63
import LeanLab.Linnik.ExplicitFormula.ZeroSum

namespace LeanLab.ExceptionalSet.LuZeroCount741

open Finset Lu2010Formula63 LeanLab.Linnik.ExplicitFormula

/-- The count at a fixed modulus in Lu's sum, with multiplicities encoded by labels.
This supplies the Davenport count used in the lower half of display 39. -/
theorem zero_count_modulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 ≤ T → ∀ s : Finset Exponent,
      (∀ x ∈ s, x.modulus = q ∧ 0 < x.rho.re ∧ x.rho.re < 1 ∧ |x.rho.im| ≤ T ∧
        ((x.label : ℕ∞) < analyticOrderAt (DirichletCharacter.LFunction x.character) x.rho)) →
      (s.card : ℝ) ≤ C * q * (T + 1) * Real.log (q * (T + 2)) := by
  classical
  obtain ⟨C, hC, hcount⟩ := zero_mult_up_to
  refine ⟨C, hC, ?_⟩
  intro q hq T hT s hs
  have : NeZero q := ⟨by omega⟩
  let key (x : Exponent) : Σ n : ℕ, DirichletCharacter ℂ n := ⟨x.modulus, x.character⟩
  let chars := s.image key
  have hc : chars.card ≤ q := by
    have hsub : chars ⊆ (univ : Finset (DirichletCharacter ℂ q)).image (Sigma.mk q) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      obtain ⟨l, n, hn, χ, hp, ρ, h0, h1⟩ := x
      obtain rfl := (hs _ hx).1
      exact mem_image.mpr ⟨χ, mem_univ _, rfl⟩
    apply ((card_le_card hsub).trans card_image_le).trans
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact Nat.totient_le q
  let B := C * (T + 1) * Real.log (q * (T + 2))
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (T + 2)) := Real.log_nonneg (by nlinarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfiber (k) (hk : k ∈ chars) :
      ((s.filter (fun y => key y = k)).card : ℝ) ≤ B := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    let F := s.filter (fun y => key y = key x)
    let R := F.image Exponent.rho
    have hsame {y : Exponent} (hy : y ∈ F) :
        DirichletCharacter.LFunction y.character = DirichletCharacter.LFunction x.character := by
      have he := (mem_filter.mp hy).2
      cases y
      cases x
      simp only [key, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, hχ⟩ := he
      cases hχ
      rfl
    have hlabel {y : Exponent} (hy : y ∈ F) :
        y.label < mult x.character y.rho := by
      obtain ⟨_, _, h1, _, hl⟩ := hs y (mem_filter.mp hy).1
      rw [hsame hy] at hl
      have hne : y.rho ≠ 1 := by intro he; simp [he] at h1
      have hprim : x.modulus = 1 ∨ x.character ≠ 1 := by
        by_cases hn : x.modulus = 1
        · exact Or.inl hn
        · right
          intro he
          have hp := x.primitive
          rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hp
          exact hn hp.symm
      have ho := LeanLab.HardyLittlewood1923.U1482.L_ord_ne_top x.character hprim hne
      rw [← ENat.natCast_toNat ho] at hl
      exact_mod_cast hl
    have hsum (ρ : ℂ) (hρ : ρ ∈ R) :
        ((F.filter (fun y => y.rho = ρ)).card : ℝ) ≤ (mult x.character ρ : ℝ) := by
      have hinj : Set.InjOn Exponent.label (F.filter (fun y => y.rho = ρ) : Finset _) := by
        intro y hy z hz he
        obtain ⟨hyF, hyr⟩ := mem_filter.mp hy
        obtain ⟨hzF, hzr⟩ := mem_filter.mp hz
        have hkey := (mem_filter.mp hyF).2.trans (mem_filter.mp hzF).2.symm
        have hr := hyr.trans hzr.symm
        cases y
        cases z
        simp only [key, Sigma.mk.inj_iff] at hkey
        obtain ⟨rfl, hχ⟩ := hkey
        cases hχ
        cases hr
        cases he
        rfl
      have hcard := card_le_card_of_injOn (t := range (mult x.character ρ)) Exponent.label (by
        intro y hy
        obtain ⟨hyF, hyr⟩ := mem_filter.mp hy
        exact mem_range.mpr (hyr ▸ hlabel hyF)) hinj
      rw [card_range] at hcard
      exact_mod_cast hcard
    have hmem (ρ) (hρ : ρ ∈ R) : ρ ∈ Zall x.character ∧ |ρ.im| ≤ T := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hρ
      obtain ⟨_, hre, hre1, him, hl⟩ := hs y (mem_filter.mp hy).1
      rw [hsame hy] at hl
      have hz : x.character.LFunction y.rho = 0 := by
        by_contra hn
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hn)] at hl
        exact (not_lt_of_ge bot_le) hl
      exact ⟨⟨hz, by linarith, by intro he; simp [he] at hre1⟩, him⟩
    have hm := hcount x.modulus x.character x.primitive T hT R hmem
    have hrq : (x.modulus : ℝ) = q := by exact_mod_cast (hs x hx).1
    rw [hrq] at hm
    change (F.card : ℝ) ≤ _
    rw [card_eq_sum_card_fiberwise (fun y hy => mem_image_of_mem Exponent.rho hy : ∀ y ∈ F, y.rho ∈ R),
      Nat.cast_sum]
    exact (sum_le_sum hsum).trans hm
  rw [card_eq_sum_card_fiberwise (fun y hy => mem_image_of_mem key hy : ∀ y ∈ s, key y ∈ chars),
    Nat.cast_sum]
  calc _ ≤ ∑ _k ∈ chars, B := sum_le_sum hfiber
    _ = (chars.card : ℝ) * B := by simp
    _ ≤ (q : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hB
    _ = _ := by dsimp [B]; ring

#print axioms zero_count_modulus

end LeanLab.ExceptionalSet.LuZeroCount741

/-
AI wrote the Lean code.
Shared conductor sector definitions and reductions for Yamada 2015 pages 22 to 24.
Binary Goldbach is open.
-/
import LeanLab.ChenExplicit.Decomp1552a
import LeanLab.PNTPort.BV.Characters
import LeanLab.PNTPort.LargeSieve.Bilinear

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.D1552

/-- (46): `q₁` is the largest prime factor of the exceptional modulus `k₁`, and
`q₁ ≥ max{59, 2 + log log N}`; `q₁ = 0` codes `k₁ = 0`, no exceptional modulus. -/
def Adm (N q₁ : ℕ) : Prop := q₁ = 0 ∨ (q₁.Prime ∧ max 59 (2 + log (log N)) ≤ (q₁ : ℝ))

/-- Vacuity instance for `Adm`: `q₁ = 0` is admissible. -/
theorem adm_zero (N : ℕ) : Adm N 0 := Or.inl rfl

/-- Lemma 7.2, (99), its conclusion at one choice of residues: for `c : ℕ → ℝ` and residues
`res d` coprime to `d`, `Σ_{d < D*, q₁ ∤ d} |Σ_{n<X} Σ_{Z≤p<Y, np ≡ res d (d)} c(n)
- (1/φ(d)) Σ_{n<X} Σ_{Z≤p<Y, (np,d)=1} c(n)| ≤ e^{-144} XY / log⁴ Y`, `D* = (XY)^{1/2}/log^{10} Y`.
Over all `res` this is the printed `max_{(a,d)=1}` form. -/
def Lemma72At (q₁ : ℕ) (c : ℕ → ℝ) (res : ℕ → ℕ) (X Y Z : ℝ) : Prop :=
  ∑ d ∈ (range ⌈√(X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
      |∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if (n * p : ℕ) ≡ res d [MOD d] then c n else 0) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if Nat.Coprime (n * p) d then c n else 0)| ≤
    exp (-144) * X * Y / log Y ^ 4

end LeanLab.ChenExplicit.D1552

namespace LeanLab.ChenExplicit.Decomp324
open D1552

/-- Weighted finite character sum for the products in Yamada page 23 eq 99. -/
def productCharSum {d : ℕ} (χ : DirichletCharacter ℂ d) (c : ℕ → ℝ)
    (X Y Z : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y, (c n : ℂ) * χ (n * p : ℕ)

/-- The bilinear character sum factors into the two sums in Yamada page 23 eq 100. -/
theorem productCharSum_factor {d : ℕ} (χ : DirichletCharacter ℂ d) (c : ℕ → ℝ)
    (X Y Z : ℝ) :
    productCharSum χ c X Y Z =
      (∑ n ∈ Ico 1 ⌈X⌉₊, (c n : ℂ) * χ (n : ZMod d)) *
        ∑ p ∈ primesIco Z Y, χ (p : ZMod d) := by
  unfold productCharSum
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_mul, map_mul]
  ring

/-- Primitive character factorization for Yamada page 23 eq 100.
The exact identity retains the modulus coprimality filters. -/
theorem productCharSum_primitive {d : ℕ} (χ : DirichletCharacter ℂ d) (c : ℕ → ℝ)
    (X Y Z : ℝ) :
    productCharSum χ c X Y Z =
      (∑ n ∈ Ico 1 ⌈X⌉₊,
        if Nat.Coprime n d then (c n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) else 0) *
      ∑ p ∈ primesIco Z Y,
        if Nat.Coprime p d then χ.primitiveCharacter (p : ZMod χ.conductor) else 0 := by
  have hχ (n : ℕ) : χ (n : ZMod d) =
      if Nat.Coprime n d then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
    by_cases h : Nat.Coprime n d
    · rw [ite_eq_left h]
      have he := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
      push_cast at he
      exact he.symm
    · rw [ite_eq_right h]
      exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n d).mp hu))
  rw [productCharSum_factor]
  congr 1
  · apply sum_congr rfl
    intro n hn
    rw [hχ]
    split_ifs <;> simp
  · apply sum_congr rfl
    intro p hp
    exact hχ p

/-- Removing primes dividing s costs at most the number of distinct prime divisors of s. -/
theorem prime_sum_remove_divisors {d : ℕ} (χ : DirichletCharacter ℂ d)
    (s : ℕ) (hs : s ≠ 0) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ‖(∑ p ∈ P.filter (fun p => ¬ p ∣ s), χ (p : ZMod d)) -
      ∑ p ∈ P, χ (p : ZMod d)‖ ≤ (s.primeFactors.card : ℝ) := by
  have he := sum_filter_add_sum_filter_not P (fun p => p ∣ s)
    (fun p => χ (p : ZMod d))
  have hid : (∑ p ∈ P.filter (fun p => ¬ p ∣ s), χ (p : ZMod d)) -
      ∑ p ∈ P, χ (p : ZMod d) = -∑ p ∈ P.filter (fun p => p ∣ s), χ (p : ZMod d) := by
    rw [← he]
    ring
  rw [hid, norm_neg]
  have hsub : P.filter (fun p => p ∣ s) ⊆ s.primeFactors := by
    intro p hp
    obtain ⟨hpP, hps⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hpP, hps, hs⟩
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => p ∣ s), (1 : ℝ) :=
      norm_sum_le_of_le _ (fun p hp => DirichletCharacter.norm_le_one χ _)
    _ = ((P.filter (fun p => p ∣ s)).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hsub

/-- Yamada page 23 eq 101: the deleted prime error over any set of characters
is at most phi of d times the number of distinct prime divisors of s. -/
theorem prime_sum_remove_divisors_sum {d : ℕ} [NeZero d]
    (A : Finset (DirichletCharacter ℂ d)) (s : ℕ) (hs : s ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ χ ∈ A, ‖(∑ p ∈ P.filter (fun p => ¬ p ∣ s), χ (p : ZMod d)) -
      ∑ p ∈ P, χ (p : ZMod d)‖ ≤ (d.totient : ℝ) * s.primeFactors.card := by
  have hcard : A.card ≤ d.totient := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ d) := card_le_univ _
      _ = _ := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  calc
    _ ≤ ∑ χ ∈ A, (s.primeFactors.card : ℝ) :=
      sum_le_sum (fun χ hχ => prime_sum_remove_divisors χ s hs P hP)
    _ = (A.card : ℝ) * s.primeFactors.card := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

open LeanLab.PNTPort.LargeSieve

/-- A conductor block bound for Yamada page 24 eq 103.
This uses the existing library constant twice Q squared and a lower bound R on the conductor. -/
theorem conductor_block_le {Q : ℕ} (hQ : 1 ≤ Q) (R : ℝ) (hR : 0 < R)
    (a b : ℤ → ℂ) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ) :
    (∑ i ∈ (primIdx Q).filter (fun i => R ≤ ((i.1 + 1 : ℕ) : ℝ)),
      (1 / ((i.1 + 1).totient : ℝ)) *
        ‖∑ m ∈ Ioc M₁ (M₁ + N₁), ∑ n ∈ Ioc M₂ (M₂ + N₂),
          a m * b n * i.2 ((m * n : ℤ))‖) ≤
      sqrt (((N₁ + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        ((N₂ + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2)) / R := by
  let f : (Σ k : ℕ, DirichletCharacter ℂ (k + 1)) → ℝ := fun i =>
    ‖∑ m ∈ Ioc M₁ (M₁ + N₁), ∑ n ∈ Ioc M₂ (M₂ + N₂), a m * b n * i.2 ((m * n : ℤ))‖
  let S := (primIdx Q).filter (fun i => R ≤ ((i.1 + 1 : ℕ) : ℝ))
  have hf (i) : 0 ≤ f i := norm_nonneg _
  change (∑ i ∈ S, (1 / ((i.1 + 1).totient : ℝ)) * f i) ≤ _
  apply (le_div_iff₀ hR).mpr
  calc
    _ = ∑ i ∈ S, (R / ((i.1 + 1).totient : ℝ)) * f i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ S, (((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient) * f i := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (hf i)
      exact div_le_div_of_nonneg_right (mem_filter.mp hi).2 (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ primIdx Q, (((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient) * f i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi hnot => by positivity)
    _ ≤ _ := le_sqrt_of_sq_le (bilinear_large_sieve hQ a b M₁ M₂ N₁ N₂)

/-- Yamada page 23 eq 100: group one conductor fiber by unique primitive induction. -/
theorem conductor_fiber_sum {d r : ℕ} [NeZero d] (hr : r ∣ d)
    (f : DirichletCharacter ℂ d → ℝ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor = r), f χ) =
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        f (DirichletCharacter.changeLevel hr ψ) := by
  symm
  apply sum_bij (fun ψ hψ => DirichletCharacter.changeLevel hr ψ)
  · intro ψ hψ
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def ψ).mp (mem_filter.mp hψ).2
  · intro ψ₁ h₁ ψ₂ h₂ he
    exact DirichletCharacter.changeLevel_injective hr he
  · intro χ hχ
    have hc := (mem_filter.mp hχ).2
    have hfact := χ.factorsThrough_conductor
    rw [hc] at hfact
    obtain ⟨hr', ψ, hψ⟩ := hfact
    have hprim : ψ.IsPrimitive := by
      change ψ.conductor = r
      rw [← DirichletCharacter.conductor_changeLevel ψ hr, ← hψ]
      exact hc
    exact ⟨ψ, mem_filter.mpr ⟨mem_univ _, hprim⟩, hψ.symm⟩
  · intro ψ hψ
    rfl

/-- Yamada page 23 eq 100: group the nonprincipal characters by conductors other than one. -/
theorem nonprincipal_sum_by_conductor (d : ℕ) [NeZero d]
    (f : DirichletCharacter ℂ d → ℝ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1, f χ) =
      ∑ r ∈ d.divisors.filter (fun r => r ≠ 1),
        if hr : r ∣ d then
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
            f (DirichletCharacter.changeLevel hr ψ)
        else 0 := by
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
      χ.conductor ∈ d.divisors.filter (fun r => r ≠ 1) := by
    intro χ hχ
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne d⟩, ?_⟩
    intro hc
    exact (mem_erase.mp hχ).1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)
  rw [← sum_fiberwise_of_maps_to hmaps f]
  apply sum_congr rfl
  intro r hr
  have hrd := (Nat.mem_divisors.mp (mem_filter.mp hr).1).1
  have hr1 := (mem_filter.mp hr).2
  rw [dite_eq_left hrd]
  have hfiber : ((univ : Finset (DirichletCharacter ℂ d)).erase 1).filter
      (fun χ => χ.conductor = r) = univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = r) := by
    ext χ
    by_cases hc : χ.conductor = r
    · have hχ1 : χ ≠ 1 := by
        intro hχ
        rw [hχ, DirichletCharacter.conductor_one] at hc
        exact hr1 hc.symm
      simp [hc, hχ1]
    · simp [hc]
  rw [hfiber]
  exact conductor_fiber_sum hrd f

/-- The contribution from one conductor sector in Yamada eq 100.
The zero modulus contributes zero. The Boolean flag selects conductors below log to the tenth Y. -/
def sectorMass (small : Bool) (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) : ℝ :=
  ∑ d ∈ (range ⌈√(X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
    if hd : d = 0 then 0 else
      letI : NeZero d := ⟨hd⟩
      (1 / (d.totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
          if (decide ((χ.conductor : ℝ) < log Y ^ 10) == small) then
            ‖productCharSum χ c X Y Z‖ else 0

/-- The zero coefficient instance has zero mass in either conductor sector. -/
theorem sectorMass_zero (small : Bool) (q₁ : ℕ) (X Y Z : ℝ) :
    sectorMass small q₁ (fun _ => 0) X Y Z = 0 := by
  unfold sectorMass
  apply sum_eq_zero
  intro d hd
  split_ifs <;> simp [productCharSum]

/-- Character orthogonality bounds a weighted residue discrepancy.
This is the finite reduction used before Yamada page 23 eq 100. -/
theorem weighted_residue_error_le {α : Type*} (s : Finset α) (m : α → ℕ) (w : α → ℝ)
    (d : ℕ) [NeZero d] (a : ℕ) (ha : Nat.Coprime a d) :
    |(∑ i ∈ s, if m i ≡ a [MOD d] then w i else 0) -
      (1 / (d.totient : ℝ)) * ∑ i ∈ s, if Nat.Coprime (m i) d then w i else 0| ≤
      (1 / (d.totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖∑ i ∈ s, (w i : ℂ) * χ (m i : ZMod d)‖ := by
  have hφ : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hu : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr ha
  have horth :
      ((∑ i ∈ s, if m i ≡ a [MOD d] then w i else 0 : ℝ) : ℂ) * d.totient =
        ∑ χ : DirichletCharacter ℂ d, (starRingEnd ℂ) (χ a) *
          ∑ i ∈ s, (w i : ℂ) * χ (m i : ZMod d) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have hterm (i : α) :
        (∑ χ : DirichletCharacter ℂ d,
          (starRingEnd ℂ) (χ a) * ((w i : ℂ) * χ (m i : ZMod d))) =
        if m i ≡ a [MOD d] then (w i : ℂ) * d.totient else 0 := by
      have hrew (χ : DirichletCharacter ℂ d) :
          (starRingEnd ℂ) (χ a) * ((w i : ℂ) * χ (m i : ZMod d)) =
            (w i : ℂ) * (χ (a : ZMod d)⁻¹ * χ (m i : ZMod d)) := by
        rw [LeanLab.PNTPort.LargeSieve.conj_char_of_isUnit χ hu]
        ring
      rw [sum_congr rfl (fun χ _ => hrew χ), ← mul_sum,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      by_cases hi : m i ≡ a [MOD d]
      · have he : (a : ZMod d) = m i :=
          (ZMod.natCast_eq_natCast_iff' a (m i) d).mpr hi.symm
        rw [ite_eq_left he, ite_eq_left hi]
      · have he : ¬ (a : ZMod d) = m i := by
          intro he
          exact hi ((ZMod.natCast_eq_natCast_iff' a (m i) d).mp he).symm
        rw [ite_eq_right he, ite_eq_right hi, mul_zero]
    rw [sum_congr rfl (fun i _ => hterm i)]
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp
  have hprincipal : (∑ i ∈ s, (w i : ℂ) * (1 : DirichletCharacter ℂ d) (m i : ZMod d)) =
      ((∑ i ∈ s, if Nat.Coprime (m i) d then w i else 0 : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    by_cases h : Nat.Coprime (m i) d
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime (m i) d).mpr h), ite_eq_left h, mul_one]
    · rw [MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime (m i) d).mp hu)),
        ite_eq_right h, mul_zero]
      simp
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ d)),
    MulChar.one_apply hu, map_one, one_mul, hprincipal] at horth
  have hkey :
      (((∑ i ∈ s, if m i ≡ a [MOD d] then w i else 0) -
        (1 / (d.totient : ℝ)) * ∑ i ∈ s, if Nat.Coprime (m i) d then w i else 0 : ℝ) : ℂ) *
        d.totient =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
        (starRingEnd ℂ) (χ a) * ∑ i ∈ s, (w i : ℂ) * χ (m i : ZMod d) := by
    push_cast only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
    have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    have hcancel : ((1 : ℂ) / d.totient *
        ((∑ i ∈ s, if Nat.Coprime (m i) d then w i else 0 : ℝ) : ℂ)) * d.totient =
        ((∑ i ∈ s, if Nat.Coprime (m i) d then w i else 0 : ℝ) : ℂ) := by
      field_simp
    rw [sub_mul, hcancel, horth]
    ring
  have hn := congrArg norm hkey
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at hn
  conv_rhs => rw [one_div_mul_eq_div]
  rw [le_div_iff₀ hφ, hn]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro χ hχ
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

/-- Both conductor sectors together bound the residue discrepancy in Yamada eq 99. -/
theorem discrepancy_le_sectors (q₁ : ℕ) (c : ℕ → ℝ) (res : ℕ → ℕ)
    (X Y Z : ℝ) (hres : ∀ d, 0 < d → Nat.Coprime (res d) d) :
    (∑ d ∈ (range ⌈√(X * Y) / log Y ^ 10⌉₊).filter (fun d => 0 < d ∧ ¬ q₁ ∣ d),
      |∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if (n * p : ℕ) ≡ res d [MOD d] then c n else 0) -
        (1 / (d.totient : ℝ)) * ∑ n ∈ Ico 1 ⌈X⌉₊, ∑ p ∈ primesIco Z Y,
          (if Nat.Coprime (n * p) d then c n else 0)|) ≤
      sectorMass true q₁ c X Y Z + sectorMass false q₁ c X Y Z := by
  unfold sectorMass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hdpos := (mem_filter.mp hd).2.1
  have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
  haveI : NeZero d := ⟨hd0⟩
  simp only [dite_eq_right hd0]
  rw [← mul_add, ← sum_add_distrib]
  have hsplit (χ : DirichletCharacter ℂ d) :
      (if (decide ((χ.conductor : ℝ) < log Y ^ 10) == true) then
        ‖productCharSum χ c X Y Z‖ else 0) +
      (if (decide ((χ.conductor : ℝ) < log Y ^ 10) == false) then
        ‖productCharSum χ c X Y Z‖ else 0) = ‖productCharSum χ c X Y Z‖ := by
    by_cases h : (χ.conductor : ℝ) < log Y ^ 10 <;> simp [h]
  simp_rw [hsplit]
  have hb := weighted_residue_error_le ((Ico 1 ⌈X⌉₊).product (primesIco Z Y))
    (fun t : ℕ × ℕ => t.1 * t.2) (fun t => c t.1) d (res d) (hres d hdpos)
  simpa only [Finset.product_eq_sprod, sum_product, productCharSum] using hb

end LeanLab.ChenExplicit.Decomp324

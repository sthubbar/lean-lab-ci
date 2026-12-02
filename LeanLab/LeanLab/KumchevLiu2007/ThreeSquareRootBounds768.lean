/-
Local root counts for the prime pair energy on page 21 of P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ThreeSquareEnergy768
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Factorization.Induction

namespace LeanLab.KumchevLiu2007.Task768

open Real Complex MeasureTheory Filter Finset Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 21 before display 77, the local bound used in the
prime pair energy estimate. For a modulus with cyclic unit group,
there are at most two square roots of minus one. -/
theorem minus_one_roots_cyclic (m : ℕ) [NeZero m] [IsCyclic (ZMod m)ˣ] :
    (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card ≤ 2 := by
  let S := Finset.univ.filter (fun r : ZMod m => r^2 = -1)
  by_cases h : S.Nonempty
  · obtain ⟨r,hr⟩ := h
    have hr' : r^2 = -1 := (Finset.mem_filter.mp hr).2
    have hrunit : IsUnit r := ⟨⟨r,-r,by linear_combination -hr',by linear_combination -hr'⟩,rfl⟩
    let f := fun a : ZMod m => if ha : a ∈ S then
      (⟨a*r, a*r, by
        have hh : a^2 = -1 := (Finset.mem_filter.mp ha).2
        calc
          _ = a^2*r^2 := by ring
          _ = 1 := by rw [hh,hr']; ring
        , by
        have hh : a^2 = -1 := (Finset.mem_filter.mp ha).2
        calc
          _ = a^2*r^2 := by ring
          _ = 1 := by rw [hh,hr']; ring⟩ : (ZMod m)ˣ) else 1
    have hf (a : ZMod m) (ha : a ∈ S) : ((f a : (ZMod m)ˣ) : ZMod m) = a*r := by
      simp only [f, dite_eq_left ha, Units.val_mk]
    apply le_trans _ (IsCyclic.card_pow_eq_one_le (α := (ZMod m)ˣ) (by decide : 0 < 2))
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, hf a ha, mul_pow, (Finset.mem_filter.mp ha).2, hr']
      simp
    · intro a ha b hb he
      have hval := congrArg Units.val he
      rw [hf a ha, hf b hb] at hval
      exact hrunit.mul_left_inj.mp hval
  · change S.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- P0088 page 21 before display 77. The Chinese remainder map bounds
the number of square roots of minus one for coprime moduli by the
product of the two local root counts. -/
theorem minus_one_roots_product (a b : ℕ) [NeZero a] [NeZero b]
    (hc : a.Coprime b) :
    (Finset.univ.filter (fun r : ZMod (a*b) => r^2 = -1)).card ≤
      (Finset.univ.filter (fun r : ZMod a => r^2 = -1)).card *
      (Finset.univ.filter (fun r : ZMod b => r^2 = -1)).card := by
  let e := ZMod.chineseRemainder hc
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn e
  · intro r hr
    have he : (e r)^2 = -1 := by
      rw [← map_pow, (Finset.mem_filter.mp hr).2, map_neg, map_one]
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd he⟩⟩
  · exact e.injective.injOn

/-- P0088 page 21 before display 77. For every positive m, the number
of square roots of minus one modulo m is at most the divisor count.
The prime two contributes no roots when its square divides m. -/
theorem minus_one_roots_le_divisors (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card ≤ m.divisors.card := by
  suffices h : ∀ m : ℕ, ∀ [NeZero m],
      (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card ≤ m.divisors.card from h m
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    have hd : 2 ≤ (p^k).divisors.card := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      omega
    apply le_trans _ hd
    by_cases htwo : p = 2
    · subst p
      by_cases hk1 : k = 1
      · subst k
        exact (Finset.card_filter_le _ _).trans (by simp)
      · have hdvd : 4 ∣ 2^k := pow_dvd_pow (2:ℕ) (by omega : 2 ≤ k)
        let f := ZMod.castHom hdvd (ZMod 4)
        have hnone : ∀ x : ZMod 4, x^2 ≠ -1 := by decide
        have hem : Finset.univ.filter (fun r : ZMod (2^k) => r^2 = -1) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro r hr
          have hcast := congrArg f (Finset.mem_filter.mp hr).2
          exact hnone (f r) (by simpa using hcast)
        simp [hem]
    · haveI := ZMod.isCyclic_units_of_prime_pow p hp htwo k
      exact minus_one_roots_cyclic (p^k)
  | zero =>
    intro h
    exact ((NeZero.ne 0) rfl).elim
  | one =>
    intro _
    exact (Finset.card_filter_le _ _).trans (by simp)
  | coprime a b ha hb hc ia ib =>
    intro _
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    exact (minus_one_roots_product a b hc).trans
      ((Nat.mul_le_mul ia ib).trans_eq hc.card_divisors_mul.symm)

/-- P0088 page 21 before display 77. The exact prime pair energy is at
most four times the sum of the squared divisor counts over I1. This
finite inequality needs no asymptotic input. -/
theorem three_square_energy_le_divisor_sum (X Y : ℝ) :
    let U := Finset.range (⌊X⌋₊+1)
    let S := (U.product U).filter (fun v => Nat.Prime v.1 ∧ Nat.Prime v.2 ∧
      v.1^2 + v.2^2 ∈ primeWindow X Y)
    (∫ α in (0:ℝ)..1, ‖∑ v ∈ S,
      fourier ((v.1^2 + v.2^2 : ℕ) : ℤ) (α : AddCircle (1:ℝ))‖ ^ 2) ≤
      4 * ∑ m ∈ primeWindow X Y, (m.divisors.card : ℝ)^2 := by
  let U := Finset.range (⌊X⌋₊+1)
  let S := (U.product U).filter (fun v => Nat.Prime v.1 ∧ Nat.Prime v.2 ∧
    v.1^2 + v.2^2 ∈ primeWindow X Y)
  apply (le_of_eq (three_square_prime_pair_energy X Y)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  let D := S.filter (fun v => v.1^2+v.2^2 = m)
  have hs (v : ℕ × ℕ) (hv : v ∈ D) : v.1.Prime ∧ v.2.Prime ∧ v.1^2+v.2^2 = m := by
    obtain ⟨hS, he⟩ := Finset.mem_filter.mp hv
    exact ⟨(Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.1, he⟩
  change (D.card : ℝ)^2 ≤ 4 * (m.divisors.card : ℝ)^2
  by_cases h : m = 0
  · have hem : D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨ha, _, he⟩ := hs v hv
      have hpos := Nat.pow_pos ha.pos (n := 2)
      omega
    simp [hem,h]
  · haveI : NeZero m := ⟨h⟩
    have hdiv : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h⟩
    have hc := (prime_square_fiber_le_roots m D hs).trans (Nat.add_le_add_left (minus_one_roots_le_divisors m) 1)
    have hb : (D.card : ℝ) ≤ 2 * (m.divisors.card : ℝ) := by exact_mod_cast (show D.card ≤ 2*m.divisors.card by omega)
    calc
      _ ≤ (2 * (m.divisors.card : ℝ))^2 := by gcongr
      _ = _ := by ring

/-- P0088 page 21 before display 77. The paper's prime pair energy
bound follows from Shiu's short interval estimate for the square of
the divisor function. The estimate is an explicit input. -/
theorem three_square_energy_of_shiu
    (hShiu : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → x ≤ y^3 →
      ∑ n ∈ Finset.Ioc (x-y) x, (n.divisors.card : ℝ)^2 ≤ C * y * Real.log x ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 4 ≤ X → Real.sqrt X ≤ Y →
      let U := Finset.range (⌊X⌋₊+1)
      let S := (U.product U).filter (fun v => Nat.Prime v.1 ∧ Nat.Prime v.2 ∧
        v.1^2 + v.2^2 ∈ primeWindow X Y)
      (∫ α in (0:ℝ)..1, ‖∑ v ∈ S,
        fourier ((v.1^2 + v.2^2 : ℕ) : ℤ) (α : AddCircle (1:ℝ))‖ ^ 2) ≤
        C * Y * Real.log X ^ 3 := by
  obtain ⟨C,hC,hS⟩ := hShiu
  refine ⟨12*C, by positivity, ?_⟩
  intro X Y hX hY
  let x := ⌊X⌋₊
  let y := ⌈Y⌉₊+1
  have hX0 : 0 ≤ X := by linarith
  have hx : 2 ≤ x := Nat.le_floor (by linarith : (2:ℝ) ≤ X)
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hxX : (x : ℝ) ≤ X := Nat.floor_le hX0
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hlog := Real.log_le_log hx0 hxX
  have hY1 : 1 ≤ Y := (Real.one_le_sqrt.mpr (by linarith)).trans hY
  have hy0 : (y : ℝ) = (⌈Y⌉₊ : ℝ)+1 := by dsimp [y]; push_cast; rfl
  have hylo : Y+1 ≤ (y:ℝ) := by rw [hy0]; gcongr; exact Nat.le_ceil _
  have hyhi : (y:ℝ) ≤ 3*Y := by
    rw [hy0]
    linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)).le]
  have hxy : x ≤ y^3 := by
    have hh : Real.sqrt X ≤ (y:ℝ) := by linarith
    have hs := sq_le_sq₀ (Real.sqrt_nonneg X) (Nat.cast_nonneg y) |>.mpr hh
    rw [Real.sq_sqrt hX0] at hs
    have h2 : x ≤ y^2 := by exact_mod_cast hxX.trans hs
    exact h2.trans (Nat.pow_le_pow_right (by dsimp [y]; omega) (by decide : 2 ≤ 3))
  have hw : primeWindow X Y ⊆ insert 0 (Finset.Ioc (x-y) x) := by
    intro n hn
    obtain ⟨hr,hl,_⟩ := Finset.mem_filter.mp hn
    by_cases h : n=0
    · simp [h]
    · apply Finset.mem_insert_of_mem
      have hh : (x:ℝ) < (n:ℝ) + y := by linarith
      have hlt : x < n+y := by exact_mod_cast hh
      exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n.divisors.card : ℝ)^2)
    hw (by intros; positivity)
  rw [Finset.sum_insert (by simp)] at hsum
  simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add] at hsum
  apply (three_square_energy_le_divisor_sum X Y).trans
  calc
    _ ≤ 4 * (C * y * Real.log x ^ 3) := mul_le_mul_of_nonneg_left
      (hsum.trans (hS x y hx hxy)) (by norm_num)
    _ ≤ 4 * (C * (3*Y) * Real.log X ^ 3) := by gcongr
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.minus_one_roots_cyclic

#print axioms LeanLab.KumchevLiu2007.Task768.minus_one_roots_product

#print axioms LeanLab.KumchevLiu2007.Task768.minus_one_roots_le_divisors

#print axioms LeanLab.KumchevLiu2007.Task768.three_square_energy_le_divisor_sum

#print axioms LeanLab.KumchevLiu2007.Task768.three_square_energy_of_shiu

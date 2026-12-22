import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Factorization.Defs

/-!
Huxley 1972 displays 4.1 to 4.4. Expansion of the polynomial and the divisor square comparison.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

/-- Huxley 1972 page 167, displays 4.1 and 4.2. Expand a power of the smoothed
Dirichlet polynomial and collect the terms with the same product. -/
theorem huxley_display41_901 (U a : ℕ) (ha : 0 < a) (Y : ℝ) (s : ℂ) (b : ℕ → ℂ) :
    (∑ n ∈ Ioc U (2 * U),
        b n * (Real.exp (-(n : ℝ) / Y) : ℂ) * (n : ℂ) ^ (-s)) ^ a =
      ∑ m ∈ Ioc (U ^ a) ((2 * U) ^ a),
        (∑ f ∈ (Fintype.piFinset fun _ : Fin a => Ioc U (2 * U)).filter
          (fun f => (∏ i, f i) = m), ∏ i, b (f i) * (Real.exp (-(f i : ℝ) / Y) : ℂ)) *
           (m : ℂ) ^ (-s) := by
  classical
  let I := Ioc U (2 * U)
  let F := Fintype.piFinset fun _ : Fin a => I
  let product (f : Fin a → ℕ) := ∏ i, f i
  let w (n : ℕ) := b n * (Real.exp (-(n : ℝ) / Y) : ℂ)
  let term (f : Fin a → ℕ) := ∏ i, w (f i)
  let J := Ioc (U ^ a) ((2 * U) ^ a)
  have hmap (f : Fin a → ℕ) (hf : f ∈ F) : product f ∈ J := by
    have hfi (i : Fin a) : f i ∈ I := (Fintype.mem_piFinset.mp hf) i
    have hlo : (U + 1) ^ a ≤ product f := by
      simpa [product] using Finset.prod_le_prod (s := univ)
        (f := fun _ : Fin a => U + 1) (g := f)
        (fun i _ => Nat.succ_le_of_lt (mem_Ioc.mp (hfi i)).1)
    have hhi : product f ≤ (2 * U) ^ a := by
      simpa [product] using Finset.prod_le_prod (s := univ)
        (f := f) (g := fun _ : Fin a => 2 * U) (fun i _ => (mem_Ioc.mp (hfi i)).2)
    exact mem_Ioc.mpr ⟨(Nat.pow_lt_pow_left (Nat.lt_succ_self U) ha.ne').trans_le hlo, hhi⟩
  let power : ℕ →* ℂ :=
    { toFun := fun m => (m : ℂ) ^ (-s)
      map_one' := by simp
      map_mul' := fun x y => by simp only [Nat.cast_mul, Complex.natCast_mul_natCast_cpow] }
  change (∑ n ∈ I, w n * (n : ℂ) ^ (-s)) ^ a =
    ∑ m ∈ J, (∑ f ∈ F.filter (fun f => product f = m), term f) * (m : ℂ) ^ (-s)
  rw [Finset.sum_pow']
  change (∑ f ∈ F, ∏ i, w (f i) * power (f i)) =
    ∑ m ∈ J, (∑ f ∈ F.filter (fun f => product f = m), term f) * power m
  simp_rw [Finset.prod_mul_distrib, ← map_prod]
  change (∑ f ∈ F, term f * power (product f)) =
    ∑ m ∈ J, (∑ f ∈ F.filter (fun f => product f = m), term f) * power m
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun f => term f * power (product f))]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  rw [(mem_filter.mp hf).2]

#print axioms huxley_display41_901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset

/-- Huxley 1972 page 168, display 4.4. Pair two multisets of prime factor positions.
Both projections recover the original multisets, so the pairing bounds the divisor square. -/
theorem huxley_divisor_square901 (k n : ℕ) :
    (∏ p ∈ n.primeFactors, Nat.multichoose k (n.factorization p)) ^ 2 ≤
      ∏ p ∈ n.primeFactors, Nat.multichoose (k ^ 2) (n.factorization p) := by
  classical
  have hcard (v : ℕ) : Nat.multichoose k v * Nat.multichoose k v ≤
      Nat.multichoose (k ^ 2) v := by
    let join (x : Sym (Fin k) v × Sym (Fin k) v) : Sym (Fin k × Fin k) v :=
      ⟨(x.1.1.toList.zip x.2.1.toList : Multiset (Fin k × Fin k)), by
        simp [Multiset.length_toList]⟩
    have hleft (x : Sym (Fin k) v × Sym (Fin k) v) :
        Multiset.map Prod.fst (join x).1 = x.1.1 := by
      change ((List.map Prod.fst (x.1.1.toList.zip x.2.1.toList) : List (Fin k)) : Multiset (Fin k)) =
        x.1.1
      rw [List.map_fst_zip (by simp [Multiset.length_toList])]
      exact Multiset.coe_toList _
    have hright (x : Sym (Fin k) v × Sym (Fin k) v) :
        Multiset.map Prod.snd (join x).1 = x.2.1 := by
      change ((List.map Prod.snd (x.1.1.toList.zip x.2.1.toList) : List (Fin k)) : Multiset (Fin k)) =
        x.2.1
      rw [List.map_snd_zip (by simp [Multiset.length_toList])]
      exact Multiset.coe_toList _
    have hinj : Function.Injective join := by
      intro x y h
      have he := congrArg Subtype.val h
      exact Prod.ext
        (Subtype.ext (by rw [← hleft x, ← hleft y, he]))
        (Subtype.ext (by rw [← hright x, ← hright y, he]))
    have h := Fintype.card_le_of_injective join hinj
    simpa [Fintype.card_prod, Sym.card_sym_eq_multichoose, pow_two] using h
  rw [pow_two, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun p _ => hcard (n.factorization p)

#print axioms huxley_divisor_square901

end LeanLab.LPZ2007

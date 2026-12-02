/-
The prime pair energy in the proof for three squares in P0088.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Kernel634Base

namespace LeanLab.KumchevLiu2007.Task768

open Real Complex MeasureTheory Filter Finset Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 21, the identity for I1 immediately before display 77.
The integral of the squared norm of the prime pair sum is exactly the
sum of the squared representation counts in the first interval. -/
theorem three_square_prime_pair_energy (X Y : ℝ) :
    let U := Finset.range (⌊X⌋₊+1)
    let S := (U.product U).filter (fun v => Nat.Prime v.1 ∧ Nat.Prime v.2 ∧
      v.1^2 + v.2^2 ∈ primeWindow X Y)
    (∫ α in (0:ℝ)..1, ‖∑ v ∈ S,
      fourier ((v.1^2 + v.2^2 : ℕ) : ℤ) (α : AddCircle (1:ℝ))‖ ^ 2) =
      ∑ m ∈ primeWindow X Y, (((S.filter (fun v => v.1^2 + v.2^2 = m)).card : ℝ)^2) := by
  let U := Finset.range (⌊X⌋₊+1)
  let g := fun v : ℕ × ℕ => v.1^2+v.2^2
  let W := primeWindow X Y
  let S := (U.product U).filter (fun v => Nat.Prime v.1 ∧ Nat.Prime v.2 ∧ g v ∈ W)
  let c := fun m : ℕ => (S.filter fun v => g v = m).card
  let F := fun α : ℝ => ∑ v ∈ S, fourier ((g v : ℕ) : ℤ) (α : AddCircle (1:ℝ))
  have hW : W ⊆ U := Finset.filter_subset _ _
  have hg : ∀ v ∈ S, g v ∈ W := fun _ h => (Finset.mem_filter.mp h).2.2.2
  have hp : Function.Periodic (fun α : ℝ => ‖F α‖^2) 1 := by
    intro α
    simp only [F, AddCircle.coe_add_period]
  have hcoeff (α : ℝ) : F α = ∑ m ∈ U, (c m : ℂ) * PNTPort.LargeSieve.e (m*α) := by
    dsimp only [F]
    simp_rw [Task556d.fourier_nat_eq_e]
    have hf := Finset.sum_fiberwise_of_maps_to' (fun v hv => hW (hg v hv))
      (fun m : ℕ => PNTPort.LargeSieve.e (m * α))
    simpa only [Finset.sum_const, nsmul_eq_mul, c] using hf.symm
  have he := PNTPort.Gallagher.parseval (fun m : ℕ => (c m : ℂ)) (⌊X⌋₊+1)
  change (∫ α in (-(1/2:ℝ))..(1/2), ‖∑ m ∈ U, (c m : ℂ) * PNTPort.LargeSieve.e (m*α)‖^2) =
    ∑ m ∈ U, ‖(c m : ℂ)‖^2 at he
  simp_rw [← hcoeff] at he
  have hperiod := hp.intervalIntegral_add_eq (0:ℝ) (-(1/2:ℝ))
  norm_num at hperiod
  change (∫ α in (0:ℝ)..1, ‖F α‖^2) = ∑ m ∈ W, (c m : ℝ)^2
  rw [hperiod, he]
  simp only [Complex.norm_natCast]
  apply (Finset.sum_subset hW ?_).symm
  intro m hm hmw
  have hem : S.filter (fun v => g v = m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hv
    exact hmw (heq ▸ hg v hs)
  simp [c, hem]

/-- P0088 page 21 before display 77. Each primitive positive ordered
representation of m as two squares determines a distinct square root of
minus one modulo m. The second coordinate is assumed coprime to m. -/
theorem primitive_square_fiber_le_roots (m : ℕ) [NeZero m] (S : Finset (ℕ × ℕ))
    (hs : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2 ∧ v.1^2+v.2^2=m ∧ Nat.Coprime v.2 m) :
    S.card ≤ (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card := by
  let f := fun v : ℕ × ℕ => (v.1 : ZMod m) * (v.2 : ZMod m)⁻¹
  have hid (v : ℕ × ℕ) (hv : v ∈ S) : f v * (v.2 : ZMod m) = v.1 := by
    obtain ⟨_,_,_,hc⟩ := hs v hv
    dsimp [f]
    rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc), mul_one]
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    obtain ⟨_,_,he,hc⟩ := hs v hv
    have he' : (v.1 : ZMod m)^2 + (v.2 : ZMod m)^2 = 0 := by
      have h := congrArg (fun k : ℕ => (k : ZMod m)) he
      simpa using h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hu := ((ZMod.isUnit_iff_coprime _ _).mpr hc).pow 2
    apply hu.mul_left_inj.mp
    rw [← mul_pow, hid v hv, neg_one_mul]
    linear_combination he'
  · rintro ⟨a,b⟩ hv ⟨c,d⟩ hw hsame
    obtain ⟨ha,hb,hab,_⟩ := hs (a,b) hv
    obtain ⟨hc,hd,hcd,_⟩ := hs (c,d) hw
    dsimp only at ha hb hab hc hd hcd
    have he : (a : ZMod m) * d = (c : ZMod m) * b := calc
      _ = (f (a,b) * b) * d := by rw [show f (a,b) * b = a from hid (a,b) hv]
      _ = (f (c,d) * d) * b := by rw [hsame]; ring
      _ = _ := by rw [show f (c,d) * d = c from hid (c,d) hw]
    have hcross {u v : ℕ} (hu : u^2 < m) (hv : v^2 < m) : u*v < m := by
      rcases le_total u v with h | h
      · exact (Nat.mul_le_mul_right v h).trans_lt (by simpa [pow_two] using hv)
      · exact (Nat.mul_le_mul_left u h).trans_lt (by simpa [pow_two] using hu)
    have had : a*d < m := hcross (by nlinarith [Nat.pow_pos hb (n:=2)]) (by nlinarith [Nat.pow_pos hc (n:=2)])
    have hcb : c*b < m := hcross (by nlinarith [Nat.pow_pos hd (n:=2)]) (by nlinarith [Nat.pow_pos ha (n:=2)])
    have he' : a*d = c*b := by
      rw [← Nat.cast_mul, ← Nat.cast_mul] at he
      simpa only [ZMod.val_natCast_of_lt had, ZMod.val_natCast_of_lt hcb] using congrArg ZMod.val he
    have hsquare := congrArg (fun k : ℕ => k^2) he'
    change (a*d)^2 = (c*b)^2 at hsquare
    rw [mul_pow, mul_pow] at hsquare
    have hm : a^2*m = c^2*m := calc
      _ = a^2*(c^2+d^2) := by rw [hcd]
      _ = c^2*(a^2+b^2) := by nlinarith only [hsquare]
      _ = _ := by rw [hab]
    have hac := Nat.pow_left_injective (by decide : 2 ≠ 0)
      (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne m)) hm)
    apply Prod.ext hac
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    simpa only [hac, Nat.add_right_inj] using hab.trans hcd.symm

/-- P0088 page 21 before display 77. For each positive m, the number of
ordered prime pairs representing m is at most one plus the number of
square roots of minus one modulo m. The extra pair is the diagonal. -/
theorem prime_square_fiber_le_roots (m : ℕ) [NeZero m] (S : Finset (ℕ × ℕ))
    (hs : ∀ v ∈ S, v.1.Prime ∧ v.2.Prime ∧ v.1^2+v.2^2=m) :
    S.card ≤ 1 + (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card := by
  let D := S.filter (fun v => v.1 = v.2)
  let E := S.filter (fun v => v.1 ≠ v.2)
  have hd : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    rintro ⟨a,b⟩ hv ⟨c,d⟩ hw
    obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw, he'⟩ := Finset.mem_filter.mp hw
    change a=b at he
    change c=d at he'
    subst b; subst d
    have h1 : a^2+a^2=m := (hs _ hv).2.2
    have h2 : c^2+c^2=m := (hs _ hw).2.2
    have hsq : a^2 = c^2 := by omega
    have he : a=c := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    rw [he]
  have he : E.card ≤ (Finset.univ.filter (fun r : ZMod m => r^2 = -1)).card := by
    apply primitive_square_fiber_le_roots
    rintro ⟨a,b⟩ hv
    obtain ⟨hs', hne⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,hb,hab⟩ := hs _ hs'
    refine ⟨ha.pos, hb.pos, hab, (Nat.Prime.coprime_iff_not_dvd hb).mpr ?_⟩
    intro hbm
    change a≠b at hne
    change a^2+b^2=m at hab
    have hb2 : b ∣ b^2 := dvd_pow_self b (by decide : 2 ≠ 0)
    rw [← hab] at hbm
    have hba := hb.dvd_of_dvd_pow ((Nat.dvd_add_left hb2).mp hbm)
    exact hne ((Nat.prime_dvd_prime_iff_eq hb ha).mp hba).symm
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : ℕ × ℕ => v.1 = v.2)
  change D.card + E.card = S.card at hsum
  simpa only [← hsum] using Nat.add_le_add hd he

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.three_square_prime_pair_energy

#print axioms LeanLab.KumchevLiu2007.Task768.primitive_square_fiber_le_roots

#print axioms LeanLab.KumchevLiu2007.Task768.prime_square_fiber_le_roots

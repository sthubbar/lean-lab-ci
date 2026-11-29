/-
Kumchev and Liu 2007, arXiv 0801.0130.
The character calculation reuses Prep1122KLGallagherCut.
This version uses the independent major arc models.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 5 display 18. Work on the units modulo q. -/
private lemma star_char_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) :
    star (χ x) = χ x⁻¹ := by
  have h1 : χ x * χ x⁻¹ = 1 := by rw [← map_mul, ZMod.mul_inv_of_unit _ hx, map_one]
  have h2 : ‖χ x‖ = 1 := χ.unit_norm_eq_one hx.unit
  rw [RCLike.star_def, ← Complex.inv_eq_conj h2]
  exact (eq_inv_of_mul_eq_one_right h1).symm

private lemma orth {q : ℕ} [NeZero q] {x : ZMod q} (hx : IsUnit x) (y : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, star (χ x) * χ y = if x = y then (q.totient : ℂ) else 0 := by
  simp_rw [star_char_unit _ hx]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y

private lemma unit_of_coprime {q x : ℕ} (h : Nat.Coprime x q) : IsUnit (x : ZMod q) :=
  (ZMod.isUnit_iff_coprime x q).mpr h

private lemma natCast_eq_iff_of_lt {q x y : ℕ} (hx : x < q) (hy : y < q) :
    ((x : ZMod q) = (y : ZMod q)) ↔ x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Helper for P0088 page 3 display 8 and page 5 display 18: the residues x below q
coprime to q, the range of the Gauss sum S(q, a) as U1534.gaussS writes it. -/
private noncomputable def cset (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun x => Nat.Coprime x q)

private lemma card_cset (q : ℕ) : (cset q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime, cset]
  congr 1
  exact Finset.filter_congr (fun x _ => Nat.coprime_comm)

/-- P0088 page 5 display 18, the twisted Gauss sum: the sum over x below q coprime to q of
conj chi(x) e(a x^2/q), the coefficient of chi in the character expansion of e(a m^2/q). -/
private noncomputable def Gs (q a : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x ∈ cset q, star (χ x) * U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ))

private lemma norm_ee (t : ℝ) : ‖U1534.ee t‖ = 1 := by
  unfold U1534.ee
  rw [Complex.norm_exp]
  simp

private lemma Gs_one (q a : ℕ) [NeZero q] : Gs q a 1 = U1534.gaussS q a := by
  unfold Gs U1534.gaussS
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hx' : Nat.Coprime x q := (Finset.mem_filter.mp hx).2
  rw [MulChar.one_apply (unit_of_coprime hx')]
  simp

private lemma key (q a : ℕ) [NeZero q] {m : ℕ} (hm : Nat.Coprime m q) :
    ∑ χ : DirichletCharacter ℂ q, Gs q a χ * χ m =
      (q.totient : ℂ) * U1534.ee ((a * (m % q) ^ 2 : ℕ) / (q : ℝ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Gs
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ x ∈ cset q, ∑ χ : DirichletCharacter ℂ q,
      star (χ x) * U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ)) * χ m =
      if x = m % q then (q.totient : ℂ) * U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ)) else 0 := by
    intro x hx
    rw [cset, Finset.mem_filter, Finset.mem_range] at hx
    have e1 : ∀ χ : DirichletCharacter ℂ q, star (χ x) * U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ)) * χ m
        = U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ)) * (star (χ x) * χ m) := fun χ => by ring
    simp_rw [e1]
    rw [← Finset.mul_sum, orth (unit_of_coprime hx.2)]
    have : ((x : ZMod q) = (m : ZMod q)) ↔ x = m % q := by
      rw [← ZMod.natCast_mod m q, natCast_eq_iff_of_lt hx.1 (Nat.mod_lt _ hq)]
    by_cases h : x = m % q
    · rw [if_pos (this.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  rw [if_pos]
  rw [cset, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ hq, ?_⟩
  have := Nat.gcd_rec q m
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm] at hm
  omega

private lemma fourier_split (q a m : ℕ) (hq : 0 < q) (β : ℝ) :
    fourier ((m ^ 2 : ℕ) : ℤ) ((((a : ℝ) / q + β : ℝ)) : AddCircle (1 : ℝ)) =
      U1534.ee ((a * (m % q) ^ 2 : ℕ) / (q : ℝ)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  unfold U1534.ee
  set r := m % q
  set t := m / q
  have hm : m = q * t + r := (Nat.div_add_mod m q).symm
  set K : ℕ := a * (2 * t * r + q * t ^ 2)
  have hnat : a * m ^ 2 = a * r ^ 2 + q * K := by rw [hm]; ring
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hK : ((m ^ 2 : ℕ) : ℂ) * ((a : ℂ) / q) = ((a * r ^ 2 : ℕ) : ℂ) / q + (K : ℂ) := by
    have : ((a * m ^ 2 : ℕ) : ℂ) = ((a * r ^ 2 + q * K : ℕ) : ℂ) := by rw [hnat]
    push_cast at this ⊢
    field_simp
    linear_combination this
  have e : 2 * ↑π * I * ((((m ^ 2 : ℕ) : ℤ) : ℂ)) * ((((a : ℝ) / q + β : ℝ)) : ℂ) / ((1 : ℝ) : ℂ) =
      2 * ↑π * I * ((((a * r ^ 2 : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) + (K : ℂ) * (2 * ↑π * I) +
      2 * ↑π * I * ((((m ^ 2 : ℕ) : ℤ) : ℂ)) * ((β : ℝ) : ℂ) / ((1 : ℝ) : ℂ) := by
    have hK' := hK
    push_cast at hK' ⊢
    linear_combination (2 * ↑π * I) * hK'
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]


private lemma parseval (q a : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖Gs q a χ‖ ^ 2 = (q.totient : ℝ) ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ → ℂ := fun x => U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ))
  have hc : ∀ x, c x * star (c x) = 1 := by
    intro x
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ee]; simp
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ χ : DirichletCharacter ℂ q, ((‖Gs q a χ‖ : ℂ)) ^ 2 =
      ∑ x ∈ cset q, ∑ y ∈ cset q, c x * star (c y) * (star (χ x) * χ y) := by
    intro χ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def]
    unfold Gs
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [star_mul, star_star]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := cset q)]
  simp_rw [← Finset.mul_sum]
  have h2 : ∀ x ∈ cset q, ∑ y ∈ cset q, c x * star (c y) *
      ∑ χ : DirichletCharacter ℂ q, star (χ x) * χ y = (q.totient : ℂ) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rw [Finset.sum_eq_single x]
    · rw [orth (unit_of_coprime hx'.2), if_pos rfl, hc, one_mul]
    · intro y hy hyx
      have hy' := Finset.mem_filter.mp hy
      rw [orth (unit_of_coprime hx'.2), if_neg, mul_zero]
      rw [natCast_eq_iff_of_lt (Finset.mem_range.mp hx'.1) (Finset.mem_range.mp hy'.1)]
      exact fun h => hyx h.symm
    · intro h; exact absurd hx h
  rw [Finset.sum_congr rfl h2, Finset.sum_const, card_cset]
  simp [sq]


private lemma cs_bound (q a : ℕ) [NeZero q] (w : DirichletCharacter ℂ q → ℂ) :
    ‖((q.totient : ℂ))⁻¹ * ∑ χ, Gs q a χ * w χ‖ ^ 2 ≤ ∑ χ, ‖w χ‖ ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have h1 : ‖∑ χ, Gs q a χ * w χ‖ ^ 2 ≤ (∑ χ, ‖Gs q a χ‖ * ‖w χ‖) ^ 2 := by
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun χ => ‖Gs q a χ‖) (fun χ => ‖w χ‖)
  rw [parseval] at h2
  have h3 := h1.trans h2
  calc ((q.totient : ℝ))⁻¹ ^ 2 * ‖∑ χ, Gs q a χ * w χ‖ ^ 2
      ≤ ((q.totient : ℝ))⁻¹ ^ 2 * ((q.totient : ℝ) ^ 2 * ∑ χ, ‖w χ‖ ^ 2) := by gcongr
    _ = ∑ χ, ‖w χ‖ ^ 2 := by field_simp

private lemma per_m (q a : ℕ) [NeZero q] (m : ℕ) (r f F : ℂ) (hr : r ≠ 0 → Nat.Coprime m q) :
    ∑ χ : DirichletCharacter ℂ q, Gs q a χ * ((r * χ m - (if χ = 1 then f else 0)) * F) =
      (q.totient : ℂ) * (r * (U1534.ee ((a * (m % q) ^ 2 : ℕ) / (q : ℝ)) * F)) -
        U1534.gaussS q a * (f * F) := by
  have e : ∀ χ : DirichletCharacter ℂ q, Gs q a χ * ((r * χ m - (if χ = 1 then f else 0)) * F) =
      r * F * (Gs q a χ * χ m) - (if χ = 1 then Gs q a χ * (f * F) else 0) := by
    intro χ; split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q),
    if_pos (Finset.mem_univ _), Gs_one]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [key q a (hr h0)]; ring

/-- PROVED. P0088 page 5 display 18, orthogonality of the characters modulo q. Was LEAF MEDIUM.
Let alpha = a/q + beta with a coprime to q. When every m of the square window with a
nonzero rough weight is coprime to q, which is (A2.1) of page 4 as the paper notes
before display 18, expanding e(a m^2/q) over the characters modulo q writes
S2(alpha) - S(q, a)/phi(q) T2(beta) as phi(q)^(-1) times the sum over chi of the
twisted Gauss sum of conj chi times W2(beta, chi). Cauchy's inequality and Parseval
over the characters, which give phi(q)^2 for the Gauss sums, then bound
|S2 - S2*|^2 by the sum of |W2(beta, chi)|^2. W2 of page 5 is written out with chi
on the weight only, the form of A22Corr. -/
theorem char_orthogonality_18 (Y P : ℝ) (q a : ℕ) (hq : 1 ≤ q) (_ha : Nat.Coprime a q)
    (hcop : ∀ m : ℕ, roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m ≠ 0 → Nat.Coprime m q)
    (β : ℝ) :
    ‖roughSum Y P ((a : ℝ) / q + β) - U1534.gaussS q a / (Nat.totient q : ℂ) * T2 Y P β‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ q,
        ‖∑ m ∈ squareWindow Y,
          (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
            (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
             else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 := by
  haveI : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hφ : ((q.totient : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  refine le_of_eq_of_le ?_ (cs_bound q a _)
  congr 1
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ hφ]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [per_m q a _ _ _ _ (hcop _)]
  rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold roughSum T2
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [fourier_split q a m hq0 β]
  · field_simp

#print axioms star_char_unit
#print axioms orth
#print axioms unit_of_coprime
#print axioms natCast_eq_iff_of_lt
#print axioms card_cset
#print axioms norm_ee
#print axioms Gs_one
#print axioms key
#print axioms fourier_split
#print axioms parseval
#print axioms cs_bound
#print axioms per_m

end LeanLab.KumchevLiu2007.BlockSplit628

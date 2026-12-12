import LeanLab.Teravainen2016.SemilinearFactorization
import Mathlib.NumberTheory.Bertrand

open Real
namespace LeanLab.Teravainen2016

private theorem three_primes_above (u : ℝ) (hu : 1 ≤ u) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ (u:ℝ)<p ∧ p<q ∧ q<r ∧ (r:ℝ)≤16*u := by
  let n := ⌈u⌉₊
  have hn : 0 < n := Nat.one_le_ceil_iff.mpr (by linarith)
  obtain ⟨p,hp,hpl,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  obtain ⟨q,hq,hql,hqu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by positivity)
  obtain ⟨r,hr,hrl,hru⟩ := Nat.exists_prime_lt_and_le_two_mul (4*n) (by positivity)
  refine ⟨p,q,r,hp,hq,hr,(Nat.le_ceil u).trans_lt (by exact_mod_cast hpl),
    by omega,by omega,?_⟩
  have hh : (n:ℝ) < u+1 := Nat.ceil_lt_add_one (by linarith)
  have hr' : (r:ℝ) ≤ 8*n := by exact_mod_cast (by omega : r≤8*n)
  linarith

private theorem prime_factor_obstruction (d a b : ℕ) (u D : ℝ) (hu : 0<u)
    (hd : D < d) (ha : (a:ℝ) ≤ D) (hab : d=a*b)
    (hf : ∀ p : ℕ, p.Prime → p ∣ d → u < p) :
    D*u < (a:ℝ)*b^2 := by
  have hb : b ≠ 1 := by
    rintro rfl
    simp at hab
    exact (not_lt_of_ge ha) (hab ▸ hd)
  obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd hb
  have hb0 : 0 < b := by
    by_contra! h
    have he : b=0 := by omega
    simp [he] at hab
    subst d
    simp at hd
    linarith [(Nat.cast_nonneg a : (0:ℝ)≤a)]
  have hp' := hf p hp (hab ▸ dvd_trans hpb (dvd_mul_left b a))
  have hub : u < (b:ℝ) := hp'.trans_le (by exact_mod_cast Nat.le_of_dvd hb0 hpb)
  calc D*u < (d:ℝ)*u := mul_lt_mul_of_pos_right hd hu
       _ ≤ (d:ℝ)*b := mul_le_mul_of_nonneg_left hub.le (by positivity)
       _ = _ := by rw [hab]; push_cast; ring

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p∣q) :
    p=q := ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one

/-- The three prime obstruction in Remark 9.3 in the variable u. -/
theorem lower_semilinear_obstruction (u Z : ℝ) (hu : 1 ≤ u) (hZ : 16*u ≤ Z) :
    ∃ d : ℕ, SemilinearSupport false (Z^3) Z d ∧
      ∀ a b : ℕ, d=a*b → (a:ℝ)≤u^3 → u^4 < (a:ℝ)*b^2 := by
  obtain ⟨p,q,r,hp,hq,hr,hup,hpq,hqr,hrZ⟩ := three_primes_above u hu
  have hZ0 : 0 ≤ Z := by linarith
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  have hqr' : (q:ℝ) < r := by exact_mod_cast hqr
  have hr' := hrZ.trans hZ
  have hq' := hqr'.le.trans hr'
  have hp' := hpq'.le.trans hq'
  let d := r*(q*p)
  refine ⟨d,?_,?_⟩
  · constructor
    · change ((r*(q*p):ℕ):ℝ) ≤ Z^3
      push_cast
      calc _ ≤ Z*(Z*Z) := by gcongr
           _ = _ := by ring
    · refine ⟨[r,q,p],by simp [d],by simp [hqr,hpq,hpq.trans hqr],?_,?_⟩
      · intro s hs
        simp at hs
        rcases hs with rfl|rfl|rfl
        · exact ⟨hr,hr'⟩
        · exact ⟨hq,hq'⟩
        · exact ⟨hp,hp'⟩
      · intro k hk hk'
        simp at hk'
        have : k=1 := by omega
        subst k
        change (↑(r*1):ℝ)*(q:ℝ)^2 ≤ Z^3
        rw [mul_one]
        calc _ ≤ Z*Z^2 := by gcongr
             _ = _ := by ring
  · intro a b hab ha
    have hd : u^3 < (d:ℝ) := by
      dsimp [d]
      push_cast
      calc u^3 = u*(u*u) := by ring
           _ < _ := by gcongr <;> linarith
    have hf (s : ℕ) (hs : s.Prime) (hsd : s∣d) : u < s := by
      rcases hs.dvd_mul.mp hsd with h|h
      · rw [prime_eq_of_dvd hs hr h]; linarith
      · rcases hs.dvd_mul.mp h with h|h
        · rw [prime_eq_of_dvd hs hq h]; linarith
        · rwa [prime_eq_of_dvd hs hp h]
    convert prime_factor_obstruction d a b u _ (by linarith) hd ha hab hf using 1 <;> ring

/-- The two prime obstruction for the upper weights in Remark 9.4. -/
theorem upper_semilinear_obstruction (u Z : ℝ) (hu : 1 ≤ u) (hZ : 16*u ≤ Z) :
    ∃ d : ℕ, SemilinearSupport true (Z^2) Z d ∧
      ∀ a b : ℕ, d=a*b → (a:ℝ)≤u^2 → u^3 < (a:ℝ)*b^2 := by
  obtain ⟨p,q,r,hp,hq,_,hup,hpq,hqr,hrZ⟩ := three_primes_above u hu
  have hZ0 : 0 ≤ Z := by linarith
  have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
  have hq' : (q:ℝ) ≤ Z := (show (q:ℝ) ≤ r by exact_mod_cast hqr.le).trans (hrZ.trans hZ)
  have hp' := hpq'.le.trans hq'
  refine ⟨q*p,?_,?_⟩
  · constructor
    · push_cast; rw [sq]; gcongr
    · refine ⟨[q,p],by simp,by simp [hpq],?_,?_⟩
      · intro s hs
        simp at hs
        rcases hs with rfl|rfl
        · exact ⟨hq,hq'⟩
        · exact ⟨hp,hp'⟩
      · intro k hk hk'
        simp at hk'
        have : k=1 := by omega
        subst k
        norm_num [List.getD]
        gcongr
  · intro a b hab ha
    have hd : u^2 < ((q*p:ℕ):ℝ) := by
      push_cast; rw [sq]; gcongr <;> linarith
    have hf (s : ℕ) (hs : s.Prime) (hsd : s∣q*p) : u < s := by
      rcases hs.dvd_mul.mp hsd with h|h
      · rw [prime_eq_of_dvd hs hq h]; linarith
      · rwa [prime_eq_of_dvd hs hp h]
    convert prime_factor_obstruction (q*p) a b u _ (by linarith) hd ha hab hf using 1 <;> ring

/-- Teräväinen, Remark 9.3 on page 36, at every scale with x^ε at least sixteen. -/
theorem lower_semilinear_optimality (x θ ε : ℝ) (hx : 1 ≤ x)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/30) (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlarge : 16 ≤ x^ε) :
    let s := 1-4*θ
    let D := x^(3/7*s)
    let z := x^(s/7+ε)
    z ≤ x^((1:ℝ)/3-2*θ-2*ε^2) ∧ x^((1:ℝ)/3-2*θ-2*ε^2) ≤ D ∧
    ∃ d : ℕ, SemilinearSupport false (x^(3/7*s+3*ε)) z d ∧
      ∀ a b : ℕ, d=a*b → (a:ℝ)≤D → x^(s-2*ε^2)/D < (a:ℝ)*b^2 := by
  dsimp only
  let u := x^((1-4*θ)/7)
  have hx0 := zero_lt_one.trans_le hx
  have hu : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hu0 : 0 < u := by linarith
  have hz : 16*u ≤ x^((1-4*θ)/7+ε) := by
    rw [Real.rpow_add hx0]; exact (mul_le_mul_of_nonneg_right hlarge hu0.le).trans_eq (mul_comm _ _)
  have hd : x^(3/7*(1-4*θ)) = u^3 := by
    dsimp [u]; rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  have hlev : x^(3/7*(1-4*θ)+3*ε) = (x^((1-4*θ)/7+ε))^3 := by
    rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  obtain ⟨d,hds,hobs⟩ := lower_semilinear_obstruction _ _ hu hz
  have he2 : ε^2 ≤ 1/10000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hε') (by linarith : 0 ≤ 1/100+ε)]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hx (by nlinarith),
    Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sq_nonneg ε]),d,hlev ▸ hds,?_⟩
  intro a b hab ha
  apply lt_of_le_of_lt _ (hobs a b hab (hd ▸ ha))
  rw [← Real.rpow_sub hx0]
  dsimp [u]
  rw [← Real.rpow_mul_natCast hx0.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; nlinarith [sq_nonneg ε])

/-- Teräväinen, optimality assertion of Remark 9.4 on page 36. -/
theorem upper_semilinear_optimality (x θ ε : ℝ) (hx : 1 ≤ x)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/40) (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlarge : 16 ≤ x^ε) :
    let s := 1-4*θ
    let D := x^(2/5*s)
    let z := x^(s/5+ε)
    z ≤ x^((1:ℝ)/2) ∧ x^((1:ℝ)/3-2*θ-2*ε^2) ≤ D ∧
    ∃ d : ℕ, SemilinearSupport true (x^(2/5*s+2*ε)) z d ∧
      ∀ a b : ℕ, d=a*b → (a:ℝ)≤D → x^(s-2*ε^2)/D < (a:ℝ)*b^2 := by
  dsimp only
  let u := x^((1-4*θ)/5)
  have hx0 := zero_lt_one.trans_le hx
  have hu : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hu0 : 0 < u := by linarith
  have hz : 16*u ≤ x^((1-4*θ)/5+ε) := by
    rw [Real.rpow_add hx0]; exact (mul_le_mul_of_nonneg_right hlarge hu0.le).trans_eq (mul_comm _ _)
  have hd : x^(2/5*(1-4*θ)) = u^2 := by
    dsimp [u]; rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  have hlev : x^(2/5*(1-4*θ)+2*ε) = (x^((1-4*θ)/5+ε))^2 := by
    rw [← Real.rpow_mul_natCast hx0.le]; congr 1; push_cast; ring
  obtain ⟨d,hds,hobs⟩ := upper_semilinear_obstruction _ _ hu hz
  refine ⟨Real.rpow_le_rpow_of_exponent_le hx (by linarith),
    Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sq_nonneg ε]),d,hlev ▸ hds,?_⟩
  intro a b hab ha
  apply lt_of_le_of_lt _ (hobs a b hab (hd ▸ ha))
  rw [← Real.rpow_sub hx0]
  dsimp [u]
  rw [← Real.rpow_mul_natCast hx0.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; nlinarith [sq_nonneg ε])

#print axioms lower_semilinear_optimality
#print axioms upper_semilinear_optimality
#print axioms lower_semilinear_obstruction
#print axioms upper_semilinear_obstruction
end LeanLab.Teravainen2016

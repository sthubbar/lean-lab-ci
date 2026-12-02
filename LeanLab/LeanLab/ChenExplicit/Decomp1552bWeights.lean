/-
AI wrote the Lean code. CODEX task760.
Yamada, Explicit Chen's theorem, pages 10, 11 and 27.
Complete divisor weights and the main coefficient in equation 117.
-/
import LeanLab.ChenExplicit.Decomp1552bRecut
import LeanLab.ChenExplicit.Decomp1552bL72Small

open Finset Real
open scoped Classical

namespace LeanLab.ChenExplicit.D1552

/-- Complete divisor weights in eq 117 cannot save a full logarithm
by adding odd primes to a single modulus. This lower bound holds for
any finite set of distinct odd primes. -/
theorem odd_divisor_product_sq_lower (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    1 ≤ (4 * (S.card : ℝ) + 1) * (∏ p ∈ S, (1 - 1 / (p.totient : ℝ))) ^ 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p A hmax ih =>
    have hp := hS p (mem_insert_self _ _)
    have hpodd := hp.1.odd_of_ne_two (by omega)
    have hA (q) (hq : q ∈ A) := hS q (mem_insert_of_mem hq)
    have hpA : p ∉ A := fun h => (lt_irrefl _) (hmax p h)
    have hcount : A.card ≤ p/2-1 := by
      have hmaps (q : ℕ) (hq : q ∈ A) : q/2 ∈ Ico 1 (p/2) := by
        have hqodd := (hA q hq).1.odd_of_ne_two (by have := (hA q hq).2; omega)
        obtain ⟨j,hj⟩ := hqodd
        obtain ⟨k,hk⟩ := hpodd
        have := hmax q hq
        have := (hA q hq).2
        exact mem_Ico.mpr (by omega)
      have hinj : Set.InjOn (fun q : ℕ => q/2) (A : Set ℕ) := by
        intro a ha b hb eq
        change a/2=b/2 at eq
        obtain ⟨i,hi⟩ := (hA a ha).1.odd_of_ne_two (by have := (hA a ha).2; omega)
        obtain ⟨j,hj⟩ := (hA b hb).1.odd_of_ne_two (by have := (hA b hb).2; omega)
        omega
      simpa using card_le_card_of_injOn (fun q => q/2) hmaps hinj
    have hden : 2*((A.card : ℝ)+1) ≤ (p : ℝ)-1 := by
      obtain ⟨k,hk⟩ := hpodd
      have hh : 2*(A.card+1)+1 ≤ p := by omega
      have hh' : (2:ℝ)*((A.card:ℝ)+1)+1 ≤ p := by exact_mod_cast hh
      linarith
    let k : ℝ := A.card
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have hbase : 0 ≤ 1-1/(2*(k+1)) := by
      apply sub_nonneg.mpr
      exact (div_le_one (by positivity)).2 (by linarith)
    have hfactor : 1-1/(2*(k+1)) ≤ 1-1/(p.totient : ℝ) := by
      rw [Nat.totient_prime hp.1,Nat.cast_sub hp.1.pos,Nat.cast_one]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hden) 1
    have hpure : 4*k+1 ≤ (4*(k+1)+1)*(1-1/(2*(k+1)))^2 := by
      field_simp
      nlinarith
    have hstep := hpure.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hbase hfactor 2) (by positivity))
    rw [card_insert_of_notMem hpA, Nat.cast_add_one, prod_insert hpA, mul_pow]
    have hb := mul_le_mul_of_nonneg_right hstep
      (sq_nonneg (∏ q ∈ A, (1 - 1 / (q.totient : ℝ))))
    dsimp only [k] at hb
    exact (ih hA).trans (by linarith only [hb])

/-- A harmonic sum gives a uniform elementary upper bound for the odd
prime product in Yamada page 11 eq 43. -/
theorem odd_product_harmonic_upper (x : ℝ) (hx : 2 < x) :
    (∏ p ∈ (range ⌈x⌉₊).filter (fun p => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ)-1))) ≤ 2 / log x := by
  classical
  let K := ⌈x⌉₊
  let I := Icc 1 (K-1)
  let T := K.primesBelow.erase 2
  let f : ℕ →* ℝ := { toFun := fun n => (n : ℝ)⁻¹, map_one' := by simp, map_mul' := by intro a b; simp [mul_comm] }
  have hx0 : 0 < log x := log_pos (by linarith)
  have hK2 : 2 < K := Nat.lt_ceil.mpr (by exact_mod_cast hx)
  have hp (p : ℕ) (h : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun h => hp _ h) K).2
  let emb : I → K.smoothNumbers := fun n => ⟨n, Nat.mem_smoothNumbers'.mpr fun p h hdiv =>
    (Nat.le_of_dvd (mem_Icc.mp n.property).1 hdiv).trans_lt (by have := (mem_Icc.mp n.property).2; omega)⟩
  have hinj : Function.Injective emb := fun a b heq => Subtype.ext (congrArg (fun y : K.smoothNumbers => y.val) heq)
  have hle := sum_le_hasSum (univ.map ⟨emb,hinj⟩)
    (fun n _ => show 0 ≤ f n.val by change 0 ≤ (n.val : ℝ)⁻¹; positivity) hs
  have hsum : ∑ n ∈ I, ((n : ℝ)⁻¹) ≤ ∏ p ∈ K.primesBelow, (1-(p:ℝ)⁻¹)⁻¹ := by
    simpa only [sum_map, Function.Embedding.coeFn_mk, f, MonoidHom.coe_mk, OneHom.coe_mk, emb,
      ← Finset.sum_attach I, Finset.attach_eq_univ] using hle
  have hlog : log x ≤ ∑ n ∈ I, (n : ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic (K-1)
    have hK : K-1+1=K := by omega
    rw [hK] at h
    have hh := (log_le_log (by linarith : 0<x) (Nat.le_ceil x)).trans h
    simpa only [I,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using hh
  let g := fun p : ℕ => 1-(p:ℝ)⁻¹
  have hg (p : ℕ) (hp : p ∈ K.primesBelow) : 0 < g p := by
    have h := (Nat.mem_primesBelow.mp hp).2
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt))
  have hgp : 0 < ∏ p ∈ K.primesBelow, g p := prod_pos fun p hp => hg p hp
  have hfull : log x * (∏ p ∈ K.primesBelow, g p) ≤ 1 := by
    apply (le_div_iff₀ hgp).mp
    simpa only [one_div, g, prod_inv_distrib] using hlog.trans hsum
  have h2 : 2 ∈ K.primesBelow := Nat.mem_primesBelow.mpr ⟨hK2,by decide⟩
  rw [← mul_prod_erase _ g h2] at hfull
  have hg2 : g 2=1/2 := by norm_num [g]
  rw [hg2] at hfull
  have hT : (range K).filter (fun p => p.Prime ∧ 2<p) = T := by
    ext p
    simp only [T,mem_filter,mem_range,mem_erase,Nat.mem_primesBelow]
    constructor
    · rintro ⟨hK,hp,hp2⟩; exact ⟨by omega,hK,hp⟩
    · rintro ⟨h2,hK,hp⟩; exact ⟨hK,hp,lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
  change (∏ p ∈ (range K).filter _, _) ≤ _
  rw [hT]
  have hcmp : (∏ p ∈ T, (1-1/((p:ℝ)-1))) ≤ ∏ p ∈ T, g p := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p h
      obtain ⟨_,hp,hp2⟩ := mem_filter.mp (hT.symm ▸ h)
      have h' : (2 : ℝ) < p := by exact_mod_cast hp2
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · intro p h
      obtain ⟨_,hp,hp2⟩ := mem_filter.mp (hT.symm ▸ h)
      have h' : (2 : ℝ) < p := by exact_mod_cast hp2
      change 1 - 1 / _ ≤ 1 - (p:ℝ)⁻¹
      rw [← one_div]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) 1
  refine hcmp.trans ((le_div_iff₀ hx0).mpr ?_)
  dsimp only [T]; linarith

/-- At every power of two in the Chen range the complete divisor product
of any admissible Q exceeds the specific main coefficient in Yamada
page 27 eq 117. The sieve application needs weights beyond this family. -/
theorem eq117_divisor_product_too_large (k Q : ℕ) (hN : exp (exp 36) < ((2^k : ℕ) : ℝ))
    (hQ : Q ∈ Dset (2^k) 0) :
    let N := 2^k
    let L := log (Dsv N)
    V1 N 0 (y3 N) + U1 N 0 * (F1lin (L / log (y3 N)) / L +
      29887013 / 100000 / (L * sqrt L)) <
      ∏ p ∈ Q.primeFactors, (1 - 1 / (p.totient : ℝ)) := by
  let N := 2^k
  let u := log (N : ℝ)
  let L := log (Dsv N)
  let S := Q.primeFactors
  let P := ∏ p ∈ S, (1 - 1 / (p.totient : ℝ))
  change exp (exp 36) < (N : ℝ) at hN
  have hNp : (0:ℝ) < N := (exp_pos _).trans hN
  have hu := log_lt_log (exp_pos _) hN
  rw [log_exp] at hu
  have hubig : (1000000000:ℝ) ≤ u := by
    have hh := pow_div_factorial_le_exp 36 (by norm_num : (0:ℝ) ≤ 36) 13
    norm_num at hh; dsimp only [u]; linarith
  have hup : 0<u := by linarith
  have hLi : L = u/2-10*log u := by
    dsimp only [L,Dsv,u]
    rw [log_div (sqrt_pos_of_pos hNp).ne' (pow_pos hup 10).ne',log_sqrt hNp.le,log_pow]
    norm_num; rfl
  have hs80 : 80 ≤ sqrt u := le_sqrt_of_sq_le (by linarith)
  have hlogu := log_le_sub_one_of_pos (sqrt_pos_of_pos hup)
  rw [log_sqrt hup.le] at hlogu
  have hbound : 20*sqrt u ≤ u/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs80 (sqrt_nonneg u), sq_sqrt hup.le]
  have hLbig : (10000000 : ℝ) < L := by linarith
  have hLp : 0 < L := by linarith
  have hLupper : L ≤ u/2 := by linarith [log_nonneg (show 1 ≤ u by linarith)]
  have hy : log (y3 N) = u/3 := by rw [y3, log_rpow hNp]; dsimp only [u]; ring
  have hypos : 0 < log (y3 N) := by linarith
  have h2y : 2 < y3 N := by
    have hh : log 2 < log (y3 N) := by linarith [Real.log_two_lt_d9]
    exact (log_lt_log_iff (by norm_num) (rpow_pos_of_pos hNp _)).mp hh
  have hk : k ≠ 0 := by
    rintro rfl
    norm_num [N,u] at hubig
  have h2N : 2 ∣ N := dvd_pow_self 2 hk
  have hQ0 := (mem_filter.mp hQ).2.1.ne_zero
  have hS (p) (hp : p ∈ S) : p.Prime ∧ 2<p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hnot := ((mem_filter.mp hQ).2.2 p hpr hd).2.1
    exact ⟨hpr,lt_of_le_of_ne hpr.two_le (fun heq => hnot (heq ▸ h2N))⟩
  have hV : V1 N 0 (y3 N) ≤ 3/L := by
    have hset : (range ⌈y3 N⌉₊).filter (fun p => p.Prime ∧ 2 < p ∧ ¬p ∣ N ∧ p ≠ 0) =
        (range ⌈y3 N⌉₊).filter (fun p => p.Prime ∧ 2 < p) := by
      ext p
      simp only [mem_filter,mem_range]
      constructor
      · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
      · rintro ⟨hm,hpr,hp2⟩
        refine ⟨hm,hpr,hp2,?_,hpr.ne_zero⟩
        intro hd
        have hh := Nat.le_of_dvd (by decide : 0<2) (hpr.dvd_of_dvd_pow hd)
        omega
    rw [V1,hset]
    refine (odd_product_harmonic_upper _ h2y).trans ?_
    apply (div_le_div_iff₀ hypos hLp).mpr
    linarith
  have hF : F1lin (L/log (y3 N)) ≤ 6 := by
    unfold F1lin
    have he := exp_le_exp.mpr (show eulerMascheroniConstant ≤ 1 by linarith [eulerMascheroniConstant_lt_two_thirds])
    linarith [Real.exp_one_lt_three,div_pos hLp hypos]
  have hroot : 1 ≤ sqrt L := le_sqrt_of_sq_le (by linarith)
  have herr : (29887013/100000 : ℝ)/(L*sqrt L) ≤ 299/L := by
    apply (div_le_div_iff₀ (mul_pos hLp (sqrt_pos_of_pos hLp)) hLp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroot hLp.le, hLp.le]
  have he := eq117_correction_lt_eq40 k hN
  change U1 N 0 * _ < 2 * (F1lin (L / log (y3 N)) / L + 29887013 / 100000 / (L * sqrt L)) at he
  have hmain : V1 N 0 (y3 N) + U1 N 0 * (F1lin (L/log (y3 N))/L+
      29887013/100000/(L*sqrt L)) ≤ 620/L := by
    have h1 := div_le_div_of_nonneg_right hF hLp.le
    have hpos : 0 ≤ 1/L := by positivity
    calc
      _ ≤ 3/L + 2*(6/L+299/L) := add_le_add hV (he.le.trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 herr) (by norm_num)))
      _ ≤ _ := by
        rw [show 3/L+2*(6/L+299/L) = 613/L by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hLp.le
  have hQc : (Q:ℝ) < Dsv N := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hQ).1)
  have hlogQ : log Q ≤ L := (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ0) hQc.le)
  have hcard : (S.card : ℝ) ≤ 2*L := by
    have hh := (le_div_iff₀ (by positivity : 0<log 2)).mp (Small1552b.omega_le_log Q hQ0)
    dsimp only [S]
    nlinarith only [hh,hlogQ,mul_le_mul_of_nonneg_right
      (show (1/2:ℝ) ≤ log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg Q.primeFactors.card)]
  have hP0 : 0 ≤ P := by
    apply prod_nonneg
    intro p hp
    obtain ⟨hpr,hp2⟩ := hS p hp
    rw [Nat.totient_prime hpr,Nat.cast_sub hpr.pos,Nat.cast_one]
    have hh : (2:ℝ) < p := by exact_mod_cast hp2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hPP := odd_divisor_product_sq_lower S hS
  change 1 ≤ (4*(S.card:ℝ)+1)*P^2 at hPP
  change _ < P
  refine lt_of_le_of_lt hmain ?_
  by_contra! h
  have hh : 1 ≤ (9*L)*(620/L)^2 := hPP.trans
    (mul_le_mul (by linarith : 4*(S.card:ℝ)+1 ≤ 9*L)
      (pow_le_pow_left₀ hP0 h 2) (sq_nonneg _) (by positivity))
  field_simp at hh
  linarith

end LeanLab.ChenExplicit.D1552

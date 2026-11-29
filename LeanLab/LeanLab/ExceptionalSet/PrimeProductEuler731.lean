import LeanLab.ExceptionalSet.PrimeProductWeights731

/-!
Montgomery and Vaughan 1975, page 365 display 6.16 tilde.
Brüdern and Perelli 1998, page 359 display 12.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset DirichletCharacter
open LeanLab.Perelli1996.Series320
open LeanLab.Perelli1996 (singF)
open LeanLab.Perelli1996.Ramanujan103 (ramanujanSum ramanujanSum_mul)
open DQDisplay21P0082 (twistedSing singFactor)
open Lemma3MV617Integral (tauInd excWeight)
open Lemma2MVSplit (mv_lemma52 rem66_cchi_one_eq_gaussSum)

/-- P0015 page 365 display 6.16 tilde. The ordinary coefficient series
restricted to moduli coprime to r omits the Euler factors at primes of r. -/
theorem coprime_euler_product731 (r n : ℕ) (hn : 0 < n) :
    (∑' k : ℕ, if k.Coprime r then coefficient n k else 0) =
      ((∏' p : Nat.Primes, if (p : ℕ) ∣ r then 1 else singFactor (n : ℤ) p : ℝ) : ℂ) := by
  let f : ℕ → ℂ := fun k => if k.Coprime r then coefficient n k else 0
  have hsum : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n hn).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by dsimp [f]; split_ifs <;> simp)
  have hmul {a b : ℕ} (h : a.Coprime b) : f (a * b) = f a * f b := by
    simp only [f, Nat.coprime_mul_iff_left, coefficient_mul n a b h]
    split_ifs <;> simp_all
  have he := EulerProduct.eulerProduct_tprod (f := f) (by simp [f, coefficient_one])
    (fun {_ _} h => hmul h) hsum (by simp [f, coefficient_zero])
  let g : Nat.Primes → ℝ := fun p => if (p : ℕ) ∣ r then 1 else singFactor (n : ℤ) p
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = (g p : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
      have hns : ¬ Squarefree (p.1 ^ e) := by
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        omega
      simp [f, coefficient_nonsquarefree n _ hns]
    rw [tsum_eq_sum hzero, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one]
    have hf1 : f 1 = 1 := by
      change (if Nat.Coprime 1 r then coefficient n 1 else 0) = 1
      rw [ite_eq_left (Nat.coprime_one_left r), coefficient_one]
    rw [hf1]
    have hp : (p : ℕ).Coprime r ↔ ¬ (p : ℕ) ∣ r := p.2.coprime_iff_not_dvd
    by_cases hpr : (p : ℕ) ∣ r
    · simp [f, g, hp, hpr]
    · have hfg : singF n ⟨p.1, p.2⟩ = singFactor (n : ℤ) p := by
        simp only [singF, singFactor, Int.natCast_dvd_natCast]
      rw [show f p.1 = coefficient n p.1 from if_pos (hp.mpr hpr),
        show g p = _ from if_neg hpr, coefficient_prime n p.1 p.2, hfg]
  have hg : Multipliable g := by
    have hcoef : Summable (fun p : Nat.Primes => ‖coefficient n p.1‖) :=
      (summable_norm_coefficient n hn).subtype _
    have hdiff : Summable (fun p : Nat.Primes => g p - 1) := by
      apply Summable.of_norm_bounded hcoef
      intro p
      by_cases hpr : (p : ℕ) ∣ r
      · simp [g, hpr]
      · have hfg : singF n ⟨p.1, p.2⟩ = singFactor (n : ℤ) p := by
          simp only [singF, singFactor, Int.natCast_dvd_natCast]
        have hp := coefficient_prime n p.1 p.2
        rw [hfg] at hp
        have hcast : ((g p - 1 : ℝ) : ℂ) = coefficient n p.1 := by
          simp only [g, hpr, ite_false, Complex.ofReal_sub, Complex.ofReal_one]
          linear_combination -hp
        rw [← hcast, Complex.norm_real]
    have hh := Real.multipliable_one_add_of_summable hdiff
    exact hh.congr (fun p => by ring)
  change (∑' k, f k) = ((∏' p, g p : ℝ) : ℂ)
  calc
    _ = ∏' p : Nat.Primes, ∑' e : ℕ, f (p.1 ^ e) := he.symm
    _ = ∏' p : Nat.Primes, (g p : ℂ) := tprod_congr hfactor
    _ = _ := (hg.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm

/-- P0015 pages 358 and 365, Lemma 5.2 and display 6.16 tilde. At a
multiple r times k, the exceptional square coefficient is its value
at r times the ordinary coefficient at k when k is coprime to r.
It vanishes when the two moduli share a prime factor. -/
theorem excWeight_mul_level731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (k n : ℕ) :
    excWeight χ (r * k) n =
      (gaussSum χ ZMod.stdAddChar ^ 2 / (r.totient : ℂ) ^ 2 *
        ramanujanSum r n) * (if k.Coprime r then coefficient n k else 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coefficient_zero, Lemma3MV617Integral.excWeight_of_tau χ n
      (Lemma3MV617Integral.tauInd_zero χ)]
  have hr : 0 < r := NeZero.pos r
  have hq := Nat.mul_pos hr hk
  letI : NeZero (r * k) := ⟨hq.ne'⟩
  have hd : r ∣ r * k := dvd_mul_right _ _
  have ht := mv_lemma52 r (r * k) χ hd hq hp
  rw [rem66_cchi_one_eq_gaussSum, rem66_cchi_one_eq_gaussSum,
    Nat.mul_div_cancel_left _ hr] at ht
  rw [excWeight, tauInd, dif_pos (show r ∣ r * k ∧ r * k ≠ 0 from ⟨hd, hq.ne'⟩), ht,
    ramanujan_neg_nat731 _ _ hq]
  by_cases hc : k.Coprime r
  · have hu : IsUnit (k : ZMod r) := (ZMod.isUnit_iff_coprime k r).2 hc
    have hχ : χ (k : ZMod r) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), hsq, MulChar.one_apply hu]
    rw [if_pos hc, mul_pow, mul_pow, hχ, mul_one, Nat.totient_mul hc.symm,
      ramanujanSum_mul r k n hr hk hc.symm, coefficient]
    push_cast
    ring
  · have hz : χ (k : ZMod r) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime k r).1 h))
    simp [hz, hc]

/-- P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
The exceptional coefficient series converges absolutely and sums
to the real Euler expression for the quadratic character. -/
theorem excWeight_hasSum731 :
    type_of% @Lemma3MV617Integral.mv_616_tilde := by
  intro r hrz χ hp hsq _ n hn
  letI : NeZero r := hrz
  have hr : 0 < r := NeZero.pos r
  let C := gaussSum χ ZMod.stdAddChar ^ 2 / (r.totient : ℂ) ^ 2 * ramanujanSum r n
  let f : ℕ → ℂ := fun k => if k.Coprime r then coefficient n k else 0
  have hf : Summable (fun k => ‖f k‖) :=
    (summable_norm_coefficient n hn).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by dsimp [f]; split_ifs <;> simp)
  have hroll (k : ℕ) : excWeight χ (r * k) n = C * f k := excWeight_mul_level731 χ hp hsq k n
  have hinj : Function.Injective (fun k : ℕ => r * k) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h
  have hzero (q : ℕ) (h : ¬ r ∣ q) : excWeight χ q n = 0 :=
    Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ h)
  have hzero' (q : ℕ) (hq : q ∉ Set.range (fun k : ℕ => r * k)) : excWeight χ q n = 0 :=
    hzero q (fun ⟨k, hk⟩ => hq ⟨k, hk.symm⟩)
  have hmon : Summable (fun q => ‖excWeight χ q n‖) := by
    apply (hinj.summable_iff (f := fun q => ‖excWeight χ q n‖)
      (fun q hq => by rw [hzero' q hq, norm_zero])).mp
    simp_rw [Function.comp_def, hroll, norm_mul]
    exact hf.mul_left _
  refine ⟨hmon, ?_⟩
  have hquad := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  have hre : ((χ (-1 : ZMod r)).re : ℂ) = χ (-1 : ZMod r) := by
    rcases hquad (-1) with h | h | h <;> simp [h]
  have hGauss := LeanLab.RieselVaughan1983.GaussImprim.gauss_mul_inv_gauss hp
  rw [hquad.inv, ← pow_two] at hGauss
  have hC : C = (((χ (-1 : ZMod r)).re * (ArithmeticFunction.moebius (r / Int.gcd (n : ℤ) r) : ℝ) *
      ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd (n : ℤ) r).totient : ℝ))) : ℝ) : ℂ) := by
    dsimp [C]
    have heq : Int.gcd (n : ℤ) r = Nat.gcd r n := by simp [Int.gcd, Nat.gcd_comm]
    have hφ : (r.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr).ne'
    rw [hGauss, LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula r n hr, heq]
    push_cast
    rw [hre]
    field_simp
  have htot : (∑' q : ℕ, excWeight χ q n) = (twistedSing χ (n : ℤ) : ℂ) := by
    calc
      _ = ∑' k : ℕ, excWeight χ (r * k) n :=
        (hinj.tsum_eq (fun q hq => by
          by_contra hn'
          exact hq (hzero' q hn'))).symm
      _ = C * ∑' k, f k := by simp_rw [hroll]; rw [tsum_mul_left]
      _ = _ := by
        rw [hC, show (∑' k, f k) = _ from coprime_euler_product731 r n hn, twistedSing]
        push_cast
        ring
  rw [← htot]
  exact hmon.of_norm.hasSum

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

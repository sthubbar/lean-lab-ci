import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
import LeanLab.ExceptionalSet.KnapowskiSplit1129H2

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_sum_inv_sq_le1129 (N : ℕ) (hN : 1 ≤ N) : ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 ≤ 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hn0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.Ricci1937
open Real Finset
theorem ks1129_ricci_div_le_factorization_factorial (n p : ℕ) (hp : p.Prime) : n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  simpa using single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
theorem ks1129_ricci_log_factorial (n : ℕ) : Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hprime).mp
      (Nat.dvd_of_mem_primeFactors hp), hprime⟩
  · intro p _
    simp


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
theorem ks1129_ricci_sum_log_div_primes_le (n : ℕ) (hn : 1 ≤ n) : ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ p ∈ Nat.primesLE n,
      ((n : ℝ) / p - 1) * Real.log p ≤
        (n.factorial.factorization p : ℝ) * Real.log p := by
    intro p hp
    have hprime := Nat.mem_primesLE.mp hp |>.2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hfloor : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := n) hprime.pos
      have hR : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
      rw [sub_le_iff_le_add, div_le_iff₀ hppos]
      nlinarith
    have hfac : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast ks1129_ricci_div_le_factorization_factorial n p hprime
    exact mul_le_mul_of_nonneg_right (hfloor.trans hfac)
      (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hlower := sum_le_sum hterm
  rw [← ks1129_ricci_log_factorial] at hlower
  have hleft : (∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p) =
      n * (∑ p ∈ Nat.primesLE n, Real.log p / p) - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [hleft] at hlower
  have hupper : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < n.factorial)
      (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast Nat.factorial_le_pow n)
    simpa only [Real.log_pow] using h
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
  nlinarith


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
theorem ks1129_ricci_largePrime_reciprocal_sum_le (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Nat.primesLE n) {α : ℝ} (hα : 0 < α)
    (hlog : ∀ p ∈ S, α * Real.log n ≤ Real.log p) : ∑ p ∈ S, (1 : ℝ) / p ≤ (Real.log n + Real.log 4) / (α * Real.log n) := by
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  apply (le_div_iff₀ (mul_pos hα hln)).mpr
  calc
    (∑ p ∈ S, (1 : ℝ) / p) * (α * Real.log n) =
        ∑ p ∈ S, α * Real.log n / p := by rw [sum_mul]; congr 1; ext p; ring
    _ ≤ ∑ p ∈ S, Real.log p / p := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_right (hlog p hp) (Nat.cast_nonneg p)
    _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
      apply sum_le_sum_of_subset_of_nonneg hS
      intro p hp _
      have hprime := Nat.mem_primesLE.mp hp |>.2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg _)
    _ ≤ Real.log n + Real.log 4 := ks1129_ricci_sum_log_div_primes_le n (by omega)


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
theorem ks1129_ricci_prime_block_reciprocals (n : ℕ) (hn : 4 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Nat.primesLE n) {α : ℝ} (hα : 0 < α)
    (hsize : ∀ p ∈ S, (n : ℝ) ^ α ≤ p) : ∑ p ∈ S, (1 : ℝ) / p ≤ 2 / α := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog : ∀ p ∈ S, α * Real.log n ≤ Real.log p := by
    intro p hp
    have h := Real.log_le_log (Real.rpow_pos_of_pos hnpos α) (hsize p hp)
    rw [Real.log_rpow hnpos] at h
    exact h
  have h := ks1129_ricci_largePrime_reciprocal_sum_le n (by omega) S hS hα hlog
  apply h.trans
  rw [div_le_div_iff₀ (mul_pos hα hln) hα]
  have hln4 : Real.log 4 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  nlinarith


end LeanLab.Ricci1937

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_knapowski_c35_1129 : ∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C := by
  classical
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨2 * b / a + 2, 4, by positivity, ?_⟩
  intro X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set N := ⌊X ^ b⌋₊ with hNdef
  set S := (Finset.Icc ⌈X ^ a⌉₊ N).filter IsPrimePow with hS
  have hXb0 : 0 ≤ X ^ b := Real.rpow_nonneg hX0.le _
  have hN4 : 4 ≤ N := by
    apply Nat.le_floor
    have : X ^ (1 : ℝ) ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_one] at this
    push_cast; linarith
  have hNX : (N : ℝ) ≤ X ^ b := Nat.floor_le hXb0
  -- the primes
  have hprimes : ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / p ≤ 2 / (a / b) := by
    apply LeanLab.Ricci1937.ks1129_ricci_prime_block_reciprocals N hN4 _ _ (div_pos ha0 hb0)
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : X ^ a ≤ (p : ℝ) := Nat.ceil_le.mp hp.1.1.1
      have h2 : (N : ℝ) ^ (a / b) ≤ (X ^ b) ^ (a / b) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by positivity)
      rw [← Real.rpow_mul hX0.le, mul_div_cancel₀ a hb0.ne'] at h2
      linarith
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.1.1.2, hp.2⟩
  -- the higher prime powers
  set T := S.filter (fun n => ¬ Nat.Prime n) with hT
  have hmaps : ∀ n ∈ T, n.minFac ∈ Finset.Icc 2 N := by
    intro n hn
    rw [hT, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨_, hnN⟩, hpp⟩, _⟩ := hn
    have h1 : n ≠ 1 := hpp.ne_one
    rw [Finset.mem_Icc]
    exact ⟨(Nat.minFac_prime h1).two_le, (Nat.minFac_le hpp.pos).trans hnN⟩
  have hfib : ∀ p ∈ Finset.Icc 2 N,
      ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    apply ks1129_primePow_fiber_sum_le1129 p hp.1 ((p : ℝ) ^ 2) (by positivity)
    intro n hn
    rw [Finset.mem_filter, hT, Finset.mem_filter, hS, Finset.mem_filter] at hn
    obtain ⟨⟨⟨_, hpp⟩, hnp⟩, hmf⟩ := hn
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    subst hmf
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        exact absurd (by simpa using hq') hnp
      · exact h
    refine ⟨?_, k, rfl⟩
    have : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq'.pos hk2
    exact_mod_cast this
  have hhigher : ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc ∑ n ∈ T, 1 / (n : ℝ)
        = ∑ p ∈ Finset.Icc 2 N, ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ 2 := Finset.sum_le_sum hfib
      _ = 2 * ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; congr 1; ext p; ring
      _ ≤ 2 * (1 - 1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (ks1129_sum_inv_sq_le1129 N (by omega)) (by norm_num)
      _ ≤ 2 := by
          have : 0 < 1 / (N : ℝ) := by positivity
          linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => 1 / (n : ℝ))
  have e : 2 / (a / b) = 2 * b / a := by field_simp
  rw [← hsplit]
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_two_mul_card_primeFactors_le1129 (m : ℕ) (hm : m ≠ 0) : 2 * m.primeFactors.card ≤ m := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h3 : ∀ c : ℕ, 2 * c ≤ 2 ^ c := by
    intro c
    cases c with
    | zero => simp
    | succ k =>
      have := Nat.lt_two_pow_self (n := k)
      rw [pow_succ]; omega
  exact (h3 _).trans (h1.trans h2)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical in
theorem ks1129_knapowski_ramified1129 : ∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
  intro a ha
  refine ⟨1, ?_⟩
  intro m hm0 χ₁ b X hK hX
  have hm : m ≠ 0 := NeZero.ne m
  have hX1 : (1 : ℝ) ≤ X := hK.trans hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < X ^ a := Real.rpow_pos_of_pos hX0 _
  set S := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0) with hS
  have hmaps : ∀ n ∈ S, n.minFac ∈ m.primeFactors := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨_, hpp, hχ⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
    rw [hp'.pow_minFac hk.ne']
    have hnu : ¬ IsUnit (((p ^ k : ℕ) : ℕ) : ZMod m) := by
      intro hu
      exact (hu.map χ₁).ne_zero hχ
    rw [ZMod.isUnit_iff_coprime] at hnu
    have hnc : ¬ Nat.Coprime p m := fun h => hnu (Nat.Coprime.pow_left k h)
    rw [hp'.coprime_iff_not_dvd, not_not] at hnc
    exact Nat.mem_primeFactors.mpr ⟨hp', hnc, hm⟩
  have hfib : ∀ p ∈ m.primeFactors,
      ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / X ^ a := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    apply ks1129_primePow_fiber_sum_le1129 p hp'.two_le (X ^ a) hL
    intro n hn
    rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hlo, _⟩, hpp, _⟩, hmf⟩ := hn
    refine ⟨Nat.ceil_le.mp hlo, ?_⟩
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    exact ⟨k, by rw [hmf]⟩
  have hcard : (2 : ℝ) * (m.primeFactors.card : ℝ) ≤ X := by
    have : ((2 * m.primeFactors.card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast ks1129_two_mul_card_primeFactors_le1129 m hm
    push_cast at this
    linarith
  calc ∑ n ∈ S, 1 / (n : ℝ)
      = ∑ p ∈ m.primeFactors, ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ m.primeFactors, 2 / X ^ a := Finset.sum_le_sum hfib
    _ = (2 * (m.primeFactors.card : ℝ)) / X ^ a := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ X / X ^ a := div_le_div_of_nonneg_right hcard hL.le
    _ = X ^ (1 - a) := by
        rw [Real.rpow_sub hX0, Real.rpow_one]
    _ ≤ X ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_display71_dichotomy1129 {δ b X E : ℝ} (hδ : 0 ≤ δ) (hX : 1 ≤ X) : E < b * δ * Real.log X ∨
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ b → 1 - (n : ℝ) ^ (-δ) ≤ E := by
  by_cases h : E < b * δ * Real.log X
  · exact Or.inl h
  · right
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hX0 : (0 : ℝ) < X := by linarith
    have h1 : Real.log n ≤ b * Real.log X := by
      have := Real.log_le_log hn0 hnX
      rwa [Real.log_rpow hX0] at this
    have h2 : (n : ℝ) ^ (-δ) = Real.exp (Real.log n * (-δ)) :=
      Real.rpow_def_of_pos hn0 _
    have h3 : Real.log n * (-δ) + 1 ≤ Real.exp (Real.log n * (-δ)) :=
      Real.add_one_le_exp _
    have h4 : Real.log n * δ ≤ b * Real.log X * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    rw [h2]
    nlinarith [not_lt.mp h]



end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_exp_shift1129 {c c₈ lam D : ℝ} (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam) (hD : 1 ≤ D) : Real.exp (-((c + Real.log D / c₈) * lam)) * D ≤ Real.exp (-(c * lam)) := by
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : Real.log D ≤ Real.log D / c₈ * lam := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]; nlinarith
  have h2 : Real.exp (-((c + Real.log D / c₈) * lam)) =
      Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(Real.log D / c₈ * lam)) ≤ D⁻¹ := by
    have h : Real.exp (-(Real.log D / c₈ * lam)) ≤ Real.exp (-Real.log D) :=
      Real.exp_le_exp.mpr (by linarith)
    have h' : Real.exp (-Real.log D) = D⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    linarith
  have hD0 : 0 < D := by linarith
  rw [h2]
  calc Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) * D
      ≤ Real.exp (-(c * lam)) * D⁻¹ * D := by gcongr
    _ = Real.exp (-(c * lam)) := by field_simp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
theorem ks1129_display72_of_pieces1129
    (hM : (∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C))
    (hZ : (∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ))) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let Display72_1129 : Prop := (∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X);
    Display72_1129 := by
  intro primePowSum1129 posPrimePowSum1129 Display72_1129
  classical
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨C, K₁, hC, hM⟩ := hM a b ha hab
  obtain ⟨K₂, hZ⟩ := hZ a ha
  obtain ⟨c₅, hc₅, hpage⟩ := ks1129_page_real_zero_lower1129
  have hb : 0 < b := by linarith
  have hD1 : (1 : ℝ) ≤ 4 * C + 4 := by linarith
  have hL1 : 0 ≤ Real.log (4 * C + 4) / c₈ := div_nonneg (Real.log_nonneg hD1) hc₈.le
  have hL2 : 0 ≤ Real.log 4 / c₈ := div_nonneg (Real.log_nonneg (by norm_num)) hc₈.le
  refine ⟨min (c₅ / 4) (1 / b), c + Real.log (4 * C + 4) / c₈, c + Real.log 4 / c₈,
    max (max K₁ K₂) 3, lt_min (by positivity) (by positivity), by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans (hK.trans hX)
  have hK₂ : K₂ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans hK
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  set E : ℝ := Real.exp (-((c + Real.log (4 * C + 4) / c₈) * lam)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEc : E ≤ Real.exp (-(c * lam)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEC : E * C ≤ Real.exp (-(c * lam)) / 4 := by
    have := ks1129_exp_shift1129 (c := c) hc₈ hlam hD1
    rw [← hE] at this
    nlinarith
  have h36 : Real.exp (-((c + Real.log 4 / c₈) * lam)) ≤ Real.exp (-(c * lam)) / 4 := by
    have := ks1129_exp_shift1129 (c := c) (D := 4) hc₈ hlam (by norm_num)
    linarith
  rcases ks1129_display71_dichotomy1129 (δ := 1 - β₁) (b := b) (X := X) (E := E) hδ.le
    (by linarith) with h71 | h71
  · left
    have h1 : 1 / b * E < (1 - β₁) * Real.log X := by
      rw [one_div, inv_mul_lt_iff₀ hb]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le) h1
  · -- the pointwise bound and the three sums
    have hpt : ∀ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
        (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) ≤
          2 * (if χ₁ ((n : ℕ) : ZMod m) = 1 then 1 / (n : ℝ) else 0) + E * (1 / (n : ℝ)) +
            (if χ₁ ((n : ℕ) : ZMod m) = 0 then 1 / (n : ℝ) else 0) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.2.pos
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnX : (n : ℝ) ≤ X ^ b :=
        (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hn.1.2
      have hy0 : 0 < (n : ℝ) ^ (-(1 - β₁)) := Real.rpow_pos_of_pos hn0 _
      have hy1 : (n : ℝ) ^ (-(1 - β₁)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      have hyE : 1 - (n : ℝ) ^ (-(1 - β₁)) ≤ E := h71 n hn1 hnX
      have hin : 0 < 1 / (n : ℝ) := by positivity
      by_cases hu : IsUnit ((n : ℕ) : ZMod m)
      · have h2 : χ₁ ((n : ℕ) : ZMod m) * χ₁ ((n : ℕ) : ZMod m) = 1 := by
          rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
        rcases mul_self_eq_one_iff.mp h2 with h | h
        · rw [h]; simp only [Complex.one_re, ite_true, one_ne_zero, ite_false]
          have e : (1 + 1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 + (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right (show 1 + (n : ℝ) ^ (-(1 - β₁)) ≤ 2 by linarith)
            hin.le
          rw [e]; linarith [mul_pos hE0 hin]
        · rw [h]
          have e1 : ¬ ((-1 : ℂ) = 1) := by norm_num
          have e0 : ¬ ((-1 : ℂ) = 0) := by norm_num
          simp only [Complex.neg_re, Complex.one_re, e1, e0, ite_false]
          have e : (1 + -1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 - (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right hyE hin.le
          rw [e]; linarith
      · rw [MulChar.map_nonunit χ₁ hu]
        simp only [Complex.zero_re, zero_ne_one, ite_true, ite_false, zero_mul, add_zero]
        linarith [mul_pos hE0 hin]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1), 1 / (n : ℝ) =
        posPrimePowSum1129 χ₁ a b X := by
      unfold posPrimePowSum1129; congr!
    have hzero := hZ m hm0 χ₁ b X hK₂ hX
    have hzero' : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0), 1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
      convert hzero using 2
    have hMX := hM X hK₁
    have hmain : Real.exp (-(c * lam)) <
        2 * posPrimePowSum1129 χ₁ a b X + E * C + X ^ (-5 : ℝ) := by
      have h1 : primePowSum1129 χ₁ (1 - β₁) a b X ≤ _ := hsum
      rw [hpos] at h1
      nlinarith [mul_le_mul_of_nonneg_left hMX hE0.le]
    by_cases hz4 : X ^ (-5 : ℝ) ≤ Real.exp (-(c * lam)) / 4
    · right; linarith
    · left
      have hm0' : (0 : ℝ) < m := by linarith
      have h1 : c₅ / X ≤ 1 - β₁ :=
        (div_le_div_of_nonneg_left hc₅.le hm0' hX).trans (hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz)
      have h2 : X ^ (-5 : ℝ) ≤ 1 / X := by
        have := Real.rpow_le_rpow_of_exponent_le (x := X) (by linarith)
          (show (-5 : ℝ) ≤ -1 by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h3 : c₅ / 4 * Real.exp (-(c * lam)) < c₅ / X := by
        rw [div_eq_mul_one_div c₅ X]; nlinarith
      have h4 : (1 - β₁) ≤ (1 - β₁) * Real.log X := le_mul_of_one_le_right hδ.le hlogX
      calc min (c₅ / 4) (1 / b) * E ≤ c₅ / 4 * E :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
        _ ≤ c₅ / 4 * Real.exp (-(c * lam)) := mul_le_mul_of_nonneg_left hEc (by positivity)
        _ < c₅ / X := h3
        _ ≤ (1 - β₁) * Real.log X := h1.trans h4


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_knapowski_sections7to8_of_pieces1129
    (hM : (∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C))
    (hZ : (∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ)))
    (h21 : (let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let Display72_1129 : Prop := (∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X);
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129 posPrimePowSum1129 Display72_1129
  have h72 : Display72_1129 := ks1129_display72_of_pieces1129 hM hZ
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨d₆, d₇, c₃₆, K₁, hd₆, hd₇, hc₃₆, hA⟩ := h72 c₈ a b c hc₈ ha hab hc
  obtain ⟨e₆, e₇, K₂, he₆, he₇, hB⟩ := h21 c₈ a b c₃₆ hc₈ ha hab hc₃₆
  refine ⟨min d₆ e₆, max d₇ e₇, max K₁ K₂, lt_min hd₆ he₆,
    lt_of_lt_of_le hd₇ (le_max_left _ _), ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hlam0 : 0 ≤ lam := le_trans hc₈.le hlam
  have key : ∀ g₆ g₇ : ℝ, 0 < g₆ → min d₆ e₆ ≤ g₆ → g₇ ≤ max d₇ e₇ →
      min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam)) ≤ g₆ * Real.exp (-(g₇ * lam)) := by
    intro g₆ g₇ hg₆ h1 h2
    have h3 : Real.exp (-(max d₇ e₇ * lam)) ≤ Real.exp (-(g₇ * lam)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam))
        ≤ g₆ * Real.exp (-(max d₇ e₇ * lam)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ g₆ * Real.exp (-(g₇ * lam)) := mul_le_mul_of_nonneg_left h3 hg₆.le
  rcases hA m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam hs
    with h | h
  · exact lt_of_le_of_lt (key d₆ d₇ hd₆ (min_le_left _ _) (le_max_left _ _)) h
  · exact lt_of_le_of_lt (key e₆ e₇ he₆ (min_le_right _ _) (le_max_right _ _))
      (hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam h)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapowski_sections7to8_of_one1129
    (h21 : (let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129
  exact (
ks1129_knapowski_sections7to8_of_pieces1129 ks1129_knapowski_c35_1129 ks1129_knapowski_ramified1129 h21


  )

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_display81_of_leaves1129
    (hM : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I)))
    (hS : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I)))
    (hB : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ))) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    let Display81_1129 : Prop := (∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → ∀ X : ℝ, (m : ℝ) ≤ X →
        |∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
          (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * (χ₁.LFunction 1).re| ≤
          C * X ^ (-1 / 2 : ℝ));
    Display81_1129 := by
  intro knapMellin1129 knapA1129 Display81_1129
  obtain ⟨C, K, hC, hB⟩ := hB
  refine ⟨C, max K 1, hC, ?_⟩
  intro m hm0 χ₁ β₁ hK hχ hq hβ hβ1 hz X hX
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_right K 1).trans (hK.trans hX))
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have h3 := hM m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hq hβ1 hY0
  have h4 := hS m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hχ hq hβ hβ1 hz hY0
  have h5 := hB m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hχ hq hβ hβ1 X hX
  set Sg : ℝ := ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
    Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hSg
  set r : ℝ := (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) with hr
  have hR : ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      ((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) *
        χ₁.LFunction 1 := by
    rw [hr, Complex.ofReal_mul, Complex.ofReal_cpow hY0.le, ← Complex.Gamma_ofReal]
    push_cast; ring
  have hdiff : ((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      -((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
          χ₁.LFunction ((β₁ : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
            knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I) := by
    rw [h3, h4, hR]; ring
  have hre : (((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1).re =
      Sg - r * (χ₁.LFunction 1).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hgoal : Sg - (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) *
      (χ₁.LFunction 1).re = Sg - r * (χ₁.LFunction 1).re := by rw [hr]
  rw [hgoal, ← hre]
  calc _ ≤ ‖((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [hdiff]
    _ ≤ _ := h5


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_geom_sum_trichotomy_nonneg1129 {r : ℝ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, r ^ i := by
  rcases hr with h | h | h
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · rw [h, geom_sum_eq (by norm_num)]
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> norm_num


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapChar_trichotomy1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (x : ZMod m) : χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1 := by
  by_cases hu : IsUnit x
  · have h2 : χ₁ x * χ₁ x = 1 := by
      rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ₁ hu)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_nonneg1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (n : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    0 ≤ knapA1129 χ₁ n := by
  intro knapA1129
  have htri := ks1129_knapChar_trichotomy1129 χ₁ hq
  have hre : ∀ x y : ZMod m, (χ₁ x * χ₁ y).re = (χ₁ x).re * (χ₁ y).re := by
    intro x y
    rcases htri x with h | h | h <;> rcases htri y with h' | h' | h' <;> simp [h, h']
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else (χ₁ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ite_false,
      Nat.cast_mul, map_mul, hre]
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : knapA1129 χ₁ n = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    unfold knapA1129
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, this]
  rw [hA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hfz hn.ne']
  unfold Finsupp.prod
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  show 0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ n.factorization p)
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  have hterm : ∀ i : ℕ, f (p ^ i) = (χ₁ ((p : ℕ) : ZMod m)).re ^ i := by
    intro i
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hpp.ne_zero
    simp only [f, ArithmeticFunction.coe_mk, hpi, ite_false, Nat.cast_pow, map_pow]
    have hpow : ∀ r : ℝ, ((r : ℂ) ^ i).re = r ^ i := fun r => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rcases htri ((p : ℕ) : ZMod m) with h | h | h
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((0 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((-1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
  simp only [hterm]
  apply ks1129_geom_sum_trichotomy_nonneg1129
  rcases htri ((p : ℕ) : ZMod m) with h | h | h <;> simp [h]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_one1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    knapA1129 χ₁ 1 = 1 := by
  intro knapA1129
  simp [knapA1129]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_zero1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    knapA1129 χ₁ 0 = 0 := by
  intro knapA1129
  simp [knapA1129]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
theorem ks1129_decay_quintic_tendsto : Tendsto (fun T : ℝ => (1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (π / 2) (by positivity)
  have he₂ : Tendsto (fun T : ℝ =>
      (2 : ℝ) ^ 5 * (T ^ (5 : ℝ) * Real.exp (-((π / 2) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using he.const_mul ((2 : ℝ) ^ 5)
  apply squeeze_zero_norm' _ he₂
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hT0]
  calc
    _ ≤ (2 * T) ^ 5 * Real.exp (-((π / 2) * T)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knap_mellin_analytic_off_candidates {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (p : ℂ) (hp : -1 / 2 ≤ p.re) (hp1 : p ≠ 1) (hpβ : p ≠ (β : ℂ))
    (hpβ1 : p ≠ (β : ℂ) - 1) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    AnalyticAt ℂ (knapMellin1129 χ β Y) p := by
  intro knapMellin1129
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  let U : Set ℂ := ({z : ℂ | -2 < z.re} ∩ {0}ᶜ) ∩ {-1}ᶜ
  have hopen : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton
  have hgp : p - (β : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (-2 : ℝ) < (p - (β : ℂ)).re
      simp only [sub_re, ofReal_re]
      linarith
    · exact sub_ne_zero.mpr hpβ
    · intro he
      apply hpβ1
      change p - (β : ℂ) = -1 at he
      linear_combination he
  have hgOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have hr : -2 < z.re := hz.1.1
    have hnr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hnr
    have hn₂ : (n : ℝ) < 2 := by linarith
    have hN : n < 2 := by exact_mod_cast hn₂
    interval_cases n
    · exact hz.1.2 (by simpa using hn)
    · exact hz.2 (by simpa using hn)
  have hG := (hgOn.analyticOnNhd hopen (p - β) hgp).comp
    (f := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).mul hG).mul (analyticAt_zeta hp1)).mul
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt p)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knap_mellin_meromorphic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β Y : ℝ) (hY : 0 < Y) (p : ℂ) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    MeromorphicAt (knapMellin1129 χ β Y) p := by
  intro knapMellin1129
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  have hG : MeromorphicAt (fun z : ℂ => Complex.Gamma (z - β)) p :=
    (Meromorphic.Gamma (p - β)).comp_analyticAt (g := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).meromorphicAt.mul hG).mul (meromorphicAt_zeta p)).mul
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt p).meromorphicAt)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_cpow_continuous (Y β : ℝ) (hY : 0 < Y) : Continuous (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) := by
  exact (
Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_tendsto_sub_punctured (p : ℂ) : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [sub_ne_zero] using hz


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knapowski_mellin_residue_beta {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - (β : ℂ)) * knapMellin1129 χ β Y z) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) := by
  intro knapMellin1129
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (ks1129_tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] (β : ℂ)) (𝓝 (χ.LFunction (β : ℂ))) :=
    (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (ks1129_cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 * riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' <| Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply, knapMellin1129]
  ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_gamma_rec_residue : Tendsto (fun w : ℂ => (w + 1) * Gamma w) (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have htranslate : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    simpa only [sub_neg_eq_add] using ks1129_tendsto_sub_punctured (-1)
  have hshift := tendsto_self_mul_Gamma_nhds_zero.comp htranslate
  have hden : Tendsto (fun w : ℂ => w) (𝓝[≠] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℂ => (w + 1) * Gamma (w + 1) / w)
      (𝓝[≠] (-1)) (𝓝 ((1 : ℂ) / -1)) := hshift.div hden (by norm_num)
  rw [show (1 : ℂ) / -1 = -1 by norm_num] at hlim
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (-1), w ≠ 0 :=
    nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num))
  apply hlim.congr'
  filter_upwards [he] with w hw
  rw [Gamma_add_one w hw]
  field_simp


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knapowski_mellin_residue_beta_sub_one {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - ((β : ℂ) - 1)) * knapMellin1129 χ β Y z)
      (𝓝[≠] ((β : ℂ) - 1))
      (𝓝 (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))) := by
  intro knapMellin1129
  let p : ℂ := (β : ℂ) - 1
  have hp : p ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [p] at hr
    linarith
  have htranslate : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝 (p - (β : ℂ))) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      rw [show p - (β : ℂ) = -1 by dsimp [p]; ring] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      apply hz
      dsimp [p]
      linear_combination he
  have hG := ks1129_gamma_rec_residue.comp htranslate
  have hZ : Tendsto riemannZeta (𝓝[≠] p) (𝓝 (riemannZeta p)) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] p) (𝓝 (χ.LFunction p)) :=
    (χ.differentiableAt_LFunction p (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (ks1129_cpow_continuous Y β hY).continuousAt (x := p)
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  have hpow : (Y : ℂ) ^ ((β : ℂ) - p) = (Y : ℂ) := by
    rw [show (β : ℂ) - p = 1 by dsimp [p]; ring, cpow_one]
  rw [hpow, mul_neg_one] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, knapMellin1129]; ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knapowski_mellin_residue_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hχ : χ ≠ 1) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - 1) * knapMellin1129 χ β Y z) (𝓝[≠] 1)
      (𝓝 ((Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1)) := by
  intro knapMellin1129
  have hG : ContinuousAt (fun z : ℂ => Gamma (z - β)) 1 := by
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have hK := (ks1129_cpow_continuous Y β hY).continuousAt (x := 1)
  have h := ((hK.continuousWithinAt.tendsto.mul hG.continuousWithinAt.tendsto).mul
    riemannZeta_residue_one).mul hL.continuousWithinAt.tendsto
  refine (show Tendsto (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z) *
      Gamma (z - β) * ((z - 1) * riemannZeta z) * χ.LFunction z)
    (𝓝[≠] 1) _ from by simpa only [mul_one] using h).congr' ?_
  exact Eventually.of_forall fun z => by unfold knapMellin1129; ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_order_ge_neg_one_of_residue {f : ℂ → ℂ} {p c : ℂ}
    (hm : MeromorphicAt f p) (hL : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) : (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hz : MeromorphicAt (fun z : ℂ => z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hz.mul hm)).mp ⟨c, hL⟩
  rw [meromorphicOrderAt_mul hz hm, meromorphicOrderAt_id_sub_const] at hord
  by_cases he : meromorphicOrderAt f p = ⊤
  · simp [he]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp he
    rw [← hk] at hord ⊢
    have hi : (0 : ℤ) ≤ 1 + k := by exact_mod_cast hord
    exact_mod_cast (show (-1 : ℤ) ≤ k by omega)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_knapowski_mellin_finite_contour {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y T : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hY : 0 < Y) (hT : 0 < T) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    RectangleIntegral' (knapMellin1129 χ β Y) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1 +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)) +
        (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)) := by
  intro knapMellin1129
  classical
  let z : ℂ := ⟨-1 / 2, -T⟩
  let w : ℂ := ⟨2, T⟩
  let F := knapMellin1129 χ β Y
  let R := Rectangle z w
  let P : Finset ℂ := {1, (β : ℂ), (β : ℂ) - 1}
  have hzwRe : z.re ≤ w.re := by norm_num [z, w]
  have hzwIm : z.im ≤ w.im := by dsimp [z, w]; linarith
  have hmem (p : ℂ) : p ∈ P ↔ p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) := by
    simp [P]
  have hp_coordinates (p : ℂ) (hp : p ∈ P) : -1 / 2 < p.re ∧ p.re < 2 ∧ p.im = 0 := by
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · norm_num
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
  have hPsub : (P : Set ℂ) ⊆ R := by
    intro p hp
    obtain ⟨hreL, hreR, him⟩ := hp_coordinates p hp
    change p ∈ Rectangle z w
    rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe, Set.uIcc_of_le hzwIm]
    simp only [z, w, Set.mem_Icc]
    exact ⟨⟨hreL.le, hreR.le⟩, by rw [him]; constructor <;> linarith⟩
  have hFa (p : ℂ) (hp : p ∈ R) (hnot : p ∉ P) : AnalyticAt ℂ F p := by
    have hre : -1 / 2 ≤ p.re := by
      change p ∈ Rectangle z w at hp
      rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe] at hp
      exact hp.1.1
    have hh := fun h : p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) => hnot ((hmem p).mpr h)
    exact ks1129_knap_mellin_analytic_off_candidates χ hχ β Y hβ₁ hY p hre (fun e => hh (.inl e))
      (fun e => hh (.inr (.inl e))) (fun e => hh (.inr (.inr e)))
  have hFmerom : MeromorphicOn F R := fun p _ => ks1129_knap_mellin_meromorphic χ hχ β Y hY p
  have hFpos (p : ℂ) (hp : p ∈ R) (hn : p ∉ P) : 0 ≤ meromorphicOrderAt F p := by
    have ha := hFa p hp hn
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ha.meromorphicAt).mp
      ⟨F p, ha.continuousAt.continuousWithinAt.tendsto⟩
  have hres₁ := ks1129_knapowski_mellin_residue_one χ β Y hχ hβ₁ hY
  have hresβ := ks1129_knapowski_mellin_residue_beta χ β Y hβ₁ hY
  have hresβ₁ := ks1129_knapowski_mellin_residue_beta_sub_one χ β Y hβ₁ hY
  have hsimple : HasSimplePolesOn F R := by
    intro p hp
    by_cases hPp : p ∈ P
    · rcases (hmem p).mp hPp with rfl | rfl | rfl
      · exact ks1129_order_ge_neg_one_of_residue (hFmerom _ hp) hres₁
      · exact ks1129_order_ge_neg_one_of_residue (hFmerom _ hp) hresβ
      · exact ks1129_order_ge_neg_one_of_residue (hFmerom _ hp) hresβ₁
    · have h01 : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
      exact h01.trans (hFpos _ hp hPp)
  have hpoles (p : ℂ) (hp : p ∈ R) (hneg : meromorphicOrderAt F p < 0) : p ∈ P := by
    by_contra hnot
    exact (not_lt_of_ge (hFpos p hp hnot)) hneg
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt F p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    obtain ⟨hreL, hreR, him⟩ :=
      hp_coordinates p (hpoles p (rectangleBorder_subset_rectangle _ _ hp) hneg)
    rcases hp with ((hp | hp) | hp) | hp
    · have hn : p.im = -T := hp.2
      linarith
    · have hn : p.re = -1 / 2 := hp.1
      linarith
    · have hn : p.im = T := hp.2
      linarith
    · have hn : p.re = 2 := hp.1
      linarith
  have hfinite : (R ∩ {p | meromorphicOrderAt F p < 0}).Finite :=
    (P : Set ℂ).toFinite.subset (fun p hp => hpoles p hp.1 hp.2)
  have hS : R ∩ {p | meromorphicOrderAt F p < 0} =
      (P : Set ℂ) ∩ {p | meromorphicOrderAt F p < 0} := by
    ext p
    exact ⟨fun h => ⟨hpoles p h.1 h.2, h.2⟩, fun h => ⟨hPsub h.1, h.2⟩⟩
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hzwRe hzwIm hFmerom hborder hfinite hsimple]
  rw [sumResiduesIn_inter_eq_of_set_eq hS (fun p hp hneg =>
    residue_eq_zero_of_not_pole_of_meromorphicAt (hFmerom p (hPsub hp)) (not_lt.mp hneg))]
  rw [sumResiduesIn, Finset.tsum_subtype' P (fun p => residue F p)]
  have hnβ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hn1 : (1 : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hn2 : (β : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have houter : (1 : ℂ) ∉ ({(β : ℂ), (β : ℂ) - 1} : Finset ℂ) := by
    simp [hnβ.symm, hn1]
  have hinner : (β : ℂ) ∉ ({(β : ℂ) - 1} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hn2
  change ∑ p ∈ ({1, (β : ℂ), (β : ℂ) - 1} : Finset ℂ), residue F p = _
  rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
  dsimp only [F]
  rw [residue_eq_of_tendsto hres₁, residue_eq_of_tendsto hresβ, residue_eq_of_tendsto hresβ₁]
  ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
theorem ks1129_vertical_integrable_of_quintic_bound (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖f t‖ ≤ C * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hg : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))) : Integrable f := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ => ‖f t‖)
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hf.norm.continuousOn
  let D := max C (‖f v‖ / Real.exp (-(π / 2)))
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  apply (hg.const_mul D).mono' hf.aestronglyMeasurable
  filter_upwards with t
  change ‖f t‖ ≤ D * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))
  by_cases ht : 1 ≤ |t|
  · exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have htab : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hTm : Real.exp (-(π / 2)) ≤ Real.exp (-((π / 2) * |t|)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht))
        (show (0 : ℝ) ≤ π / 2 by positivity)
      linarith
    have htOne : 1 ≤ (1 + |t|) ^ 5 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hLo := (div_le_iff₀ (Real.exp_pos (-(π / 2)))).1
      (le_max_right C (‖f v‖ / Real.exp (-(π / 2))))
    exact (hv htab).trans (hLo.trans
      (mul_le_mul_of_nonneg_left (hTm.trans (le_mul_of_one_le_left (Real.exp_pos _).le htOne)) hD))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
theorem ks1129_knapowski_contour_of_growth :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1)
    (hY : 0 < Y) (hzero : χ.LFunction (β : ℂ) = 0)
    (hgInt : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hGrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|)))), 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I) =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        - (Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I) := by
  intro knapMellin1129 m _inst1 χ β Y hχ hβ₀ hβ hY hzero hgInt hGrowth
  obtain ⟨C, hC, hG⟩ := hGrowth
  let F := knapMellin1129 χ β Y
  let V := fun (σ t : ℝ) => F ((σ : ℂ) + (t : ℂ) * I)
  let H := fun T : ℝ => ∫ x : ℝ in -(1 / 2)..2, F ((x : ℂ) + (T : ℂ) * I)
  have hv (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) : Integrable (V σ) := by
    have hlo : -1 / 2 ≤ σ := hσ.elim (by intro he; rw [he]) (by intro he; rw [he]; norm_num)
    have hhi : σ ≤ 2 := hσ.elim (by intro he; rw [he]; norm_num) (by intro he; rw [he])
    have hContinuity : Continuous (V σ) := by
      apply continuous_iff_continuousAt.2
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs : s.re = σ := by simp [s]
      have hunique (x : ℝ) (hx₀ : -1 / 2 < x) (hx₁ : x < 2) : s ≠ (x : ℂ) := by
        intro he
        have hr : σ = x := by simpa only [hs, Complex.ofReal_re] using congrArg Complex.re he
        rcases hσ with h | h <;> linarith
      have hlast : s ≠ (β : ℂ) - 1 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hunique (β - 1) (by linarith) (by linarith)
      have hl : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
      exact (ks1129_knap_mellin_analytic_off_candidates χ hχ β Y hβ hY s (hs ▸ hlo)
        (by simpa using hunique 1 (by norm_num) (by norm_num))
        (hunique β (by linarith) (by linarith)) hlast).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hl
    apply ks1129_vertical_integrable_of_quintic_bound (V σ) hContinuity C hC _ hgInt
    intro t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa only [him] using hG ((σ : ℂ) + (t : ℂ) * I)
      (hre.symm ▸ hlo) (hre.symm ▸ hhi) (him.symm ▸ ht)
  have hH (T : ℝ) (hT : 1 ≤ |T|) :
      ‖H T‖ ≤ (5 / 2) * C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1 / 2 : ℝ)) (b := 2)
      (C := C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I)) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        simpa using hG ((x : ℂ) + (T : ℂ) * I) (by simp; simpa only [neg_div] using hx.1.le)
          (by simp; exact hx.2) (by simpa using hT))
    dsimp [H]
    convert h using 1
    norm_num
    ring
  have hM := ks1129_decay_quintic_tendsto.const_mul ((5 / 2 : ℝ) * C)
  have hHT : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hH T (hT.trans (le_abs_self _))
  have hHB : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [abs_neg] using hH (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self _))
  have hV (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, V σ t) atTop (𝓝 (∫ t : ℝ, V σ t)) :=
    intervalIntegral_tendsto_integral (hv σ hσ) tendsto_neg_atTop_atBot tendsto_id
  have hR :
      Tendsto (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) atTop
        (𝓝 (1 / (2 * (π : ℂ) * I) *
          (I * (∫ t : ℝ, V 2 t) - I * (∫ t : ℝ, V (-1 / 2) t)))) := by
    have hd := (((hHB.sub hHT).add ((hV 2 (.inr rfl)).const_mul I)).sub
      ((hV (-1 / 2) (.inl rfl)).const_mul I)).const_mul (1 / (2 * (π : ℂ) * I))
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      zero_sub, neg_zero, zero_add, H, V, neg_div] using hd
  let R := (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        + (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))
  have hRconst : (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) =ᶠ[atTop] (fun _ => R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [hzero, mul_zero, add_zero, R, F] using
      ks1129_knapowski_mellin_finite_contour χ β Y T hχ hβ₀ hβ hY hT
  have heq := tendsto_nhds_unique hR (tendsto_const_nhds.congr' hRconst.symm)
  have hi : I ≠ 0 := I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L := ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I)
  let U := ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I)
  have heq' : 1 / (2 * (π : ℂ) * I) * (I * U - I * L) = R := by
    dsimp only [R, V, F] at heq
    simpa only [U, L, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using heq
  change 1 / (2 * (π : ℂ)) * U = _ + 1 / (2 * (π : ℂ)) * L
  calc
    _ = (1 / (2 * (π : ℂ) * I)) * (I * U - I * L) + 1 / (2 * (π : ℂ)) * L := by
      field_simp
      ring
    _ = _ := by rw [heq']; dsimp [R]; ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
theorem ks1129_EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) : AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [Set.mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
theorem ks1129_em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) : (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
theorem ks1129_hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) : hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := ks1129_em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Set.mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
theorem ks1129_hurwitz_EM2_nonreal {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1)
    {s : ℂ} (hs : -1 < s.re) (hn : s.im ≠ 0) : hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + ((1 + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 + α : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 + α : ℝ) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * ∫ u in Ioi (1 + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let c : ℝ := if 0 < s.im then 1 else -1
  have hc₀ : c * c = 1 := by by_cases h : 0 < s.im <;> simp [c, h]
  let z₀ : ℂ := (2 : ℂ) + (c : ℂ) * I
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | 0 < c * z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hUcv : Convex ℝ U := by
    apply (convex_halfSpace_re_gt (-1 : ℝ)).inter
    exact (convex_Ioi (0 : ℝ)).linear_preimage (c • Complex.imCLM.toLinearMap)
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change 0 < c * s.im
    by_cases hp : 0 < s.im
    · simp [c, hp]
    · have hm := lt_of_le_of_ne (le_of_not_gt hp) hn
      simpa [c, hp] using neg_pos.mpr hm
  have hz₀ : z₀ ∈ U := by
    refine ⟨by change (-1 : ℝ) < z₀.re; norm_num [z₀], ?_⟩
    change 0 < c * z₀.im
    simp [z₀, hc₀]
  have hnU (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro he
    have hh : 0 < c * z.im := hz.2
    rw [he, one_im, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let f := fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z
  let g := fun z : ℂ =>
    (α : ℂ) ^ (-z) + ((1 + α : ℝ) : ℂ) ^ (1 - z) / (z - 1) +
      ((1 + α : ℝ) : ℂ) ^ (-z) / 2 + z * ((1 + α : ℝ) : ℂ) ^ (-z - 1) / 12 -
    z * (z + 1) / 2 * ∫ u in Ioi (1 + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)
  have hF : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (differentiableAt_hurwitzZeta _ (hnU z hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hzR : -1 < z.re := hz.1
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hnU z hz)
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hα1 : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hI := (ks1129_EM2_shift_int_analyticOnNhd (α := α) (c := 1 + α) (by positivity) z hzR).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    dsimp [g]
    fun_prop (disch := first | exact Or.inl hα0 | exact Or.inl hα1 | assumption)
  have hev : f =ᶠ[𝓝 z₀] g := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by norm_num [z₀])
    filter_upwards [hmem] with z hz
    simpa only [f, g, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add,
      Complex.ofReal_add, Complex.ofReal_one] using ks1129_hurwitzZeta_EM2_eq_of_one_lt_re ha ha₁ hz 1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hUcv.isPreconnected hz₀ hev hsU



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
theorem ks1129_norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) : ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
theorem ks1129_hurwitz_strip_bound {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) {s : ℂ}
    (hsl : -1 / 2 ≤ s.re) (hsu : s.re ≤ 2) (him : 1 ≤ |s.im|) : ‖hurwitzZeta (α : UnitAddCircle) s‖ ≤ (α ^ (-2 : ℝ) + 10) * (1 + |s.im|) ^ 2 := by
  have hn : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  rw [ks1129_hurwitz_EM2_nonreal ha ha₁ (by linarith) hn]
  let c := 1 + α
  let u := 1 + |s.im|
  have hC : 1 ≤ c := by dsimp [c]; linarith
  have hC2 : c ≤ 2 := by dsimp [c]; linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hU2 : u ≤ u ^ 2 := by nlinarith
  have hU3 : 1 ≤ u ^ 2 := hu.trans hU2
  have hS : ‖s‖ ≤ 2 * u := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    have h := abs_le.2 (show -2 ≤ s.re ∧ s.re ≤ 2 from ⟨by linarith, hsu⟩)
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hS1 : ‖s + 1‖ ≤ 3 * u := by
    calc
      _ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      _ ≤ _ := by linarith
  have hA : ‖(α : ℂ) ^ (-s)‖ ≤ α ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by linarith)
  have hpow (v : ℂ) (hv : v.re ≤ 2) : ‖(c : ℂ) ^ v‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hC)]
    calc
      _ ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hv
      _ = c ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2 - c by linarith) (show 0 ≤ c + 2 by linarith)]
  have hden : 1 ≤ ‖s - 1‖ := him.trans (by simpa using abs_im_le_norm (s - 1))
  have hB : ‖(c : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hpow _ (by simp; linarith))
  have hC₁ : ‖(c : ℂ) ^ (-s) / 2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact hpow (-s) (by simp; linarith)
  have hD : ‖s * (c : ℂ) ^ (-s - 1) / 12‖ ≤ u := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    have hnorm := mul_le_mul hS (hpow (-s - 1) (by simp; linarith))
      (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    linarith
  let r := ∫ v in Ioi c,
    (((Int.fract (v - α)) ^ 2 - Int.fract (v - α) + 1 / 6 : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)
  have hr : ‖r‖ ≤ 1 / 3 := by
    refine (ks1129_norm_EM2_shift_int_le (α := α) (zero_lt_one.trans_le hC) (by linarith : -1 < s.re)).trans ?_
    have hq : c ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < 6 * (s.re + 1))).mpr
    linarith
  have hE : ‖s * (s + 1) / 2 * r‖ ≤ u ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ u := by linarith
    calc
      _ ≤ ((2 * u) * (3 * u) / 2) * (1 / 3) := by
        gcongr
      _ = _ := by ring
  change ‖(α : ℂ) ^ (-s) + (c : ℂ) ^ (1 - s) / (s - 1) +
    (c : ℂ) ^ (-s) / 2 + s * (c : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * r‖ ≤ (α ^ (-2 : ℝ) + 10) * u ^ 2
  calc
    _ ≤ α ^ (-2 : ℝ) + 4 + 2 + u + u ^ 2 := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC₁))
          hD)) hE)
    _ ≤ α ^ (-2 : ℝ) * u ^ 2 + 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg ha.le (-2 : ℝ))]
    _ = _ := by ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
variable {q : ℕ} [NeZero q]
theorem ks1129_LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) : DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
theorem ks1129_LFunction_strip_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  let H := fun a : ℕ => ((a : ℝ) / (m : ℝ)) ^ (-2 : ℝ) + 10
  let W := ∑ a ∈ Finset.Icc 1 m, H a
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by dsimp [H]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨(m : ℝ) * W + 1, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  rw [ks1129_LFunction_eq_sum_Icc_hurwitzZeta, norm_mul]
  have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)), neg_re]
    calc
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = _ := Real.rpow_one _
  have hSum : ‖∑ a ∈ Finset.Icc 1 m, χ a *
      hurwitzZeta (((a : ℝ) / m : ℝ) : UnitAddCircle) s‖ ≤ W * (1 + |s.im|) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show W = ∑ a ∈ Finset.Icc 1 m, H a from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have hα1 : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (ks1129_hurwitz_strip_bound (div_pos hα0 hmpos) ((div_le_one hmpos).mpr hα1) hs₀ hs₁ ht)
  calc
    _ ≤ (m : ℝ) * (W * (1 + |s.im|) ^ 2) :=
      mul_le_mul hpow hSum (norm_nonneg _) hmpos.le
    _ = ((m : ℝ) * W) * (1 + |s.im|) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
theorem ks1129_gamma_absolute_decay442 (s : ℂ) (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) : ‖Complex.Gamma s‖ ≤ Real.sqrt (2 * Real.pi) * ‖s + 1‖ *
      Real.exp (-(Real.pi * |s.im| / 2)) := by
  by_cases hs : 0 ≤ s.im
  · simpa only [abs_of_nonneg hs] using
      LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL hlo hhi
  · have hh := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := star s) (by simpa using hlo) (by simpa using hhi)
    have hn : ‖star s + 1‖ = ‖s + 1‖ := by
      simpa using norm_star (s + 1)
    have hgamma : ‖Complex.Gamma (star s)‖ = ‖Complex.Gamma s‖ := by
      simp only [Complex.star_def, Complex.Gamma_conj, Complex.norm_conj]
    have him : (star s).im = -s.im := by simp
    rw [hgamma, hn, him] at hh
    simpa only [abs_of_neg (lt_of_not_ge hs)] using hh


end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
theorem ks1129_gamma_strip_high_bound (z : ℂ) (hlo : -3 / 2 ≤ z.re) (hhi : z.re ≤ 3 / 2)
    (hIm : 1 ≤ |z.im|) : ‖Gamma z‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |z.im|) *
      Real.exp (-((π / 2) * |z.im|)) := by
  have hbase {w : ℂ} (hleft : 1 / 2 ≤ w.re) (hright : w.re ≤ 3 / 2) :
      ‖Gamma w‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |w.im|) *
        Real.exp (-((π / 2) * |w.im|)) := by
    have h1 := LeanLab.Linnik1951.ks1129_gamma_absolute_decay442 w hleft hright
    have h2 : ‖w + 1‖ ≤ 3 * (1 + |w.im|) := by
      refine (norm_le_abs_re_add_abs_im (w + 1)).trans ?_
      simp only [add_re, one_re, add_im, one_im, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1)]
      linarith [abs_nonneg w.im]
    calc
      _ ≤ _ := h1
      _ ≤ (Real.sqrt (2 * π) * (3 * (1 + |w.im|))) * Real.exp (-(π * |w.im| / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [show -(π * |w.im| / 2) = -((π / 2) * |w.im|) by ring]; ring
  have hstep {w : ℂ} (hw : w.im = z.im) : ‖Gamma w‖ ≤ ‖Gamma (w + 1)‖ := by
    have hn : 1 ≤ ‖w‖ := hIm.trans (by rw [← hw]; exact abs_im_le_norm w)
    have hne : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn)
    rw [Gamma_add_one w hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  by_cases h : 1 / 2 ≤ z.re
  · exact hbase h hhi
  · by_cases h' : -1 / 2 ≤ z.re
    · exact (hstep rfl).trans (by
        have H := hbase (w := z + 1) (by simp; linarith) (by simp; linarith)
        simpa using H)
    · have H := hbase (w := z + 1 + 1) (by simp; linarith) (by simp; linarith)
      exact (hstep rfl).trans ((hstep (w := z + 1) (by simp)).trans (by simpa using H))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
theorem ks1129_knapowski_mellin_quintic_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|))) := by
  intro knapMellin1129
  obtain ⟨CL, hCL, hL⟩ := ks1129_LFunction_strip_bound χ
  obtain ⟨CZ, hCZ, hZ⟩ := ks1129_LFunction_strip_bound (1 : DirichletCharacter ℂ 1)
  let CY := Y ^ (-2 : ℝ) + Y ^ (2 : ℝ)
  let G := 3 * Real.sqrt (2 * π)
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨CY * G * CZ * CL, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  have hYpow : ‖(Y : ℂ) ^ ((β : ℂ) - s)‖ ≤ CY := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.ofReal_re]
    by_cases h : Y ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hY h (by linarith : -2 ≤ β - s.re)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith : β - s.re ≤ 2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hΓ : ‖Gamma (s - (β : ℂ))‖ ≤ G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|)) := by
    have hg := ks1129_gamma_strip_high_bound (s - (β : ℂ)) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hg
  have hZ' : ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ 2 := by simpa using hZ s hs₀ hs₁ ht
  unfold knapMellin1129; rw [ norm_mul,  norm_mul,  norm_mul]
  calc
    _ ≤ CY * (G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|))) *
        (CZ * (1 + |s.im|) ^ 2) * (CL * (1 + |s.im|) ^ 2) := by
      gcongr
      exact hL s hs₀ hs₁ ht
    _ = _ := by ring




end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
theorem ks1129_abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
theorem ks1129_abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
theorem ks1129_quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := ks1129_abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := ks1129_abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
theorem ks1129_quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := ks1129_abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := ks1129_abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
theorem ks1129_contourShiftAux1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129
  intro m _ χ β Y hχ _ hβ₀ hβ hzero hY
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))) :=
    ks1129_quintic_exp_integrable_b1122x (π / 2) (by positivity)
  exact ks1129_knapowski_contour_of_growth χ β Y hχ hβ₀ hβ hY hzero hI
    (ks1129_knapowski_mellin_quintic_bound χ β Y hβ₀ hβ hY)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_leaf_d72_contour_shift_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129
  exact (
ks1129_contourShiftAux1129


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open scoped ComplexOrder
open scoped Classical
theorem ks1129_leaf_d72_count_1129 :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ a b : ℝ, 6 ≤ a → a ≤ b → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ * χ₁ = 1 →
      ∀ X : ℝ, K ≤ X →
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n) * posPrimePowSum1129 χ₁ a b X ≤
          2 * ((b + 2) / a) *
            ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n := by
  intro posPrimePowSum1129 knapA1129
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m _ χ hχ X hX
  have hχ2 : χ ^ 2 = 1 := by rwa [pow_two]
  have coefficient_le_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
      (hχq : χ (p ^ k : ℕ) = 1) : knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
    have hr (u : ℕ) : (χ.zetaMul u).re = knapA1129 χ u := by
      rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    have hmul {u v : ℕ} (hcop : u.Coprime v) :
        knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
      rw [← hr, ← hr, ← hr, χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).2, zero_mul, sub_zero]
    have hval := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (p : ZMod m)
    let r := (χ (p : ZMod m)).re
    have hcast : (r : ℂ) = χ (p : ZMod m) := by
      rcases hval with h | h | h <;> simp [r, h]
    have hpow (i : ℕ) : (χ (p ^ i : ℕ)).re = r ^ i := by
      rw [Nat.cast_pow, map_pow, ← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlocal (j : ℕ) :
        knapA1129 χ (p ^ j) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
      unfold knapA1129; rw [ Nat.sum_divisors_prime_pow hp]
      exact Finset.sum_congr rfl (fun i _ => hpow i)
    have hk : r ^ k = 1 := by
      rw [← hpow, hχq, Complex.one_re]
    have hhead (u : ℕ) : 0 ≤ ∑ i ∈ Finset.range u, r ^ i := by
      rcases hval with h | h | h
      · simp only [r, h, Complex.zero_re]; positivity
      · simp only [r, h, Complex.one_re, one_pow]; positivity
      · simp only [r, h, Complex.neg_re, Complex.one_re, neg_one_geom_sum]
        split <;> norm_num
    let j := n.factorization p
    let u := n / p ^ j
    have hfac : p ^ j * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop (i : ℕ) : (p ^ i).Coprime u := (Nat.coprime_ordCompl hp hn).pow_left _
    have hlocal_le : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
      rw [hlocal, hlocal, show j + k + 1 = k + (j + 1) by omega,
        Finset.sum_range_add (fun i : ℕ => r ^ i) k (j + 1)]
      simp only [pow_add, hk, one_mul]
      exact le_add_of_nonneg_left (hhead k)
    calc
      _ = knapA1129 χ (p ^ j) * knapA1129 χ u := by rw [← hmul (hcop j), hfac]
      _ ≤ knapA1129 χ (p ^ (j + k)) * knapA1129 χ u :=
        mul_le_mul_of_nonneg_right hlocal_le (by
          rw [← hr]
          exact (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).1)
      _ = _ := by rw [← hmul (hcop (j + k)), pow_add, mul_right_comm, hfac]
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  -- Group prime powers by their prime base and retain the least eligible power.
  let powers := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := powers.image Nat.minFac
  let powersOf (p : ℕ) := powers.filter (fun q => q.minFac = p)
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (powersOf p).Nonempty := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  let first (p : ℕ) := if hp : p ∈ primes then (powersOf p).min' (hnonempty p hp) else 1
  have hfirst (p : ℕ) (hp : p ∈ primes) : first p ∈ powersOf p := by
    simp only [first, dite_eq_left hp]
    exact Finset.min'_mem _ _
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime ((Finset.mem_filter.mp hq).2.1.ne_one)
  have hpower (p q : ℕ) (hq : q ∈ powersOf p) : p ^ q.factorization p = q := by
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hmin]
    exact (Finset.mem_filter.mp hq).2.1.minFac_pow_factorization_eq
  have hbounds {q : ℕ} (hq : q ∈ powers) : X ^ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ X ^ b :=
    ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
  have hfirstbounds (p : ℕ) (hp : p ∈ primes) : X ^ a ≤ (first p : ℝ) ∧ (first p : ℝ) ≤ X ^ b :=
    hbounds (Finset.mem_filter.mp (hfirst p hp)).1
  have hgeometric (p : ℕ) (hp : p ∈ primes) :
      (∑ q ∈ powersOf p, 1 / (q : ℝ)) ≤ 2 * (1 / (first p : ℝ)) := by
    let e := (first p).factorization p
    have hpp := hprime p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hinv : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 / (p : ℝ) := by positivity
    have hlt : 1 / (p : ℝ) < 1 := by linarith
    have hfirstPow : p ^ e = first p := hpower p _ (hfirst p hp)
    have hweight (q : ℕ) (hq : q ∈ powersOf p) :
        (1 / (p : ℝ)) ^ q.factorization p = 1 / (q : ℝ) := by
      rw [div_pow, one_pow, ← Nat.cast_pow, hpower p q hq]
    calc
      _ ≤ ∑ k ∈ Finset.Ico e (⌊X ^ b⌋₊ + 1), (1 / (p : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_injOn (fun q => q.factorization p)
        · intro q hq r hr hEq
          exact (hpower p q hq).symm.trans
            ((congrArg (fun i : ℕ => p ^ i) hEq).trans (hpower p r hr))
        · intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          have hf : first p ≤ q := by
            simp only [first, dite_eq_left hp]
            exact Finset.min'_le _ _ hq
          have hlow : e ≤ q.factorization p := by
            apply (Nat.pow_le_pow_iff_right hpp.one_lt).mp
            rwa [hfirstPow, hpower p q hq]
          have hhigh : q.factorization p ≤ ⌊X ^ b⌋₊ := by
            have hbq := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hle : 2 ^ q.factorization p ≤ p ^ q.factorization p :=
              Nat.pow_le_pow_left hpp.two_le _
            rw [hpower p q hq] at hle
            exact Nat.lt_two_pow_self.le.trans (hle.trans hbq)
          exact Finset.mem_Ico.mpr ⟨hlow, Nat.lt_succ_of_le hhigh⟩
        · intro q hq
          exact (hweight q hq).symm.le
        · intro k _ _
          positivity
      _ ≤ (1 / (p : ℝ)) ^ e / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hpos.le hlt
      _ ≤ _ := by
        rw [hweight (first p) (hfirst p hp), div_le_iff₀ (sub_pos.mpr hlt)]
        have hden : 0 ≤ 1 - 2 * (1 / (p : ℝ)) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 / (first p : ℝ) by positivity) hden]
  have hprimeSum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (first p : ℝ) := by
    unfold posPrimePowSum1129
    change (∑ q ∈ powers, 1 / (q : ℝ)) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (t := primes) (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => 1 / (q : ℝ)),
      Finset.mul_sum]
    exact Finset.sum_le_sum hgeometric
  let shorts := Finset.Icc 1 ⌊X ^ 2⌋₊
  let targets := Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let pairs := shorts ×ˢ primes
  let prodValue (ip : ℕ × ℕ) := ip.1 * first ip.2
  have hmaps : (pairs : Set (ℕ × ℕ)).MapsTo prodValue targets := by
    intro ip hip
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hfa, hfb⟩ := hfirstbounds _ hp
    have hi1r : (1 : ℝ) ≤ ip.1 := by exact_mod_cast hi1
    have hi2r : (ip.1 : ℝ) ≤ X ^ (2 : ℕ) := (Nat.le_floor_iff (by positivity)).mp hi2
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    · dsimp [prodValue]
      push_cast
      exact hfa.trans (le_mul_of_one_le_left (by positivity) hi1r)
    · dsimp [prodValue]
      rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm]
      exact mul_le_mul hfb hi2r (by positivity) (by positivity)
  -- For a fixed product the base determines the short factor.
  have hcard (v : ℕ) (hv : v ∈ targets) :
      (((pairs.filter (fun ip => prodValue ip = v)).card : ℕ) : ℝ) ≤ (b + 2) / a := by
    let pairsAt := pairs.filter (fun ip => prodValue ip = v)
    let bases := pairsAt.image Prod.snd
    have hcardEq : bases.card = pairsAt.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hpx := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hpos : 0 < first x.2 := by
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst _ hpx)).1).2.1.pos
      apply Prod.ext
      · have heq := hxv.trans hyv.symm
        dsimp [prodValue] at heq
        rw [← he] at heq
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      · exact he
    have hbase (p : ℕ) (hp : p ∈ bases) : p ∈ primes ∧ first p ∣ v := by
      obtain ⟨ip, hi, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
      exact ⟨ip.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hi).2.symm⟩
    have hv0 : 0 < v := by
      have hv' := Nat.ceil_le.mp (Finset.mem_Icc.mp hv).1
      exact_mod_cast (show (0 : ℝ) < v from (Real.rpow_pos_of_pos hX0 _).trans_le hv')
    have hsub : bases ⊆ v.primeFactors := by
      intro p hp
      obtain ⟨hp', hd⟩ := hbase p hp
      have hpp := hprime p hp'
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hv0.ne'⟩
      have he : (first p).factorization p ≠ 0 := by
        intro hzero
        have hq := hpower p (first p) (hfirst p hp')
        rw [hzero, pow_zero] at hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst p hp')).1).2.1.ne_one hq.symm
      have hq := hpower p (first p) (hfirst p hp')
      exact (dvd_pow_self p he).trans (by rwa [hq])
    have hfdiv : (∏ p ∈ bases, first p) ∣ v := by
      calc
        (∏ p ∈ bases, first p) ∣ ∏ p ∈ bases, p ^ v.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          obtain ⟨hp', hd⟩ := hbase p hp
          have hpp := hprime p hp'
          have hq := hpower p (first p) (hfirst p hp')
          rw [← hq]
          exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hv0.ne').mp (by rwa [hq]))
        _ ∣ ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = v := (Nat.prod_primeFactors_pow_factorization hv0.ne').symm
    -- The product of the selected prime powers divides the fixed product.
    have hsize : X ^ (a * (bases.card : ℝ)) ≤ X ^ (b + 2) := by
      calc
        _ = ∏ p ∈ bases, X ^ a := by rw [Finset.prod_const, Real.rpow_mul hX0.le, Real.rpow_natCast]
        _ ≤ ∏ p ∈ bases, (first p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => (hfirstbounds p (hbase p hp).1).1)
        _ = ((∏ p ∈ bases, first p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (v : ℝ) := by exact_mod_cast Nat.le_of_dvd hv0 hfdiv
        _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
    rw [← hcardEq, le_div_iff₀ ha0, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX1).mp hsize
  have hA (u : ℕ) : 0 ≤ knapA1129 χ u := ks1129_knapA_nonneg1129 χ hχ u
  have hpair (ip : ℕ × ℕ) (hip : ip ∈ pairs) :
      knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) ≤
        knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) := by
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    have hu : ip.1 ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hq := hpower ip.2 (first ip.2) (hfirst ip.2 hp)
    have hχq := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst ip.2 hp)).1).2.2
    have hmono : knapA1129 χ ip.1 ≤ knapA1129 χ (prodValue ip) := by
      dsimp [prodValue]
      rw [← hq]
      exact coefficient_le_mul_prime_pow hu (hprime _ hp) (by rwa [hq])
    rw [div_mul_div_comm, mul_one, show (ip.1 : ℝ) * (first ip.2 : ℝ) =
      (prodValue ip : ℝ) by simp [prodValue]]
    exact div_le_div_of_nonneg_right hmono (by positivity)
  have hfibers :
      (∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) ≤
        ((b + 2) / a) * ∑ v ∈ targets, knapA1129 χ v / (v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ip =>
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hsum : (∑ ip ∈ pairs.filter (fun ip => prodValue ip = v),
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) =
      ((pairs.filter (fun ip => prodValue ip = v)).card : ℝ) * (knapA1129 χ v / (v : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun ip hip => by rw [(Finset.mem_filter.mp hip).2])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (hcard v hv) (div_nonneg (hA v) (by positivity))
  let S := ∑ u ∈ shorts, knapA1129 χ u / (u : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => div_nonneg (hA u) (by positivity))
  change S * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) *
    ∑ v ∈ targets, knapA1129 χ v / (v : ℝ)
  calc
    _ ≤ S * (2 * ∑ p ∈ primes, 1 / (first p : ℝ)) := mul_le_mul_of_nonneg_left hprimeSum hS
    _ = 2 * ∑ ip ∈ pairs, knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) := by
      rw [mul_left_comm, Finset.sum_product]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfibers (by norm_num)

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_continuous_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : Continuous fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
    Complex.differentiableAt_Gamma _ (by
      intro m hh
      have := congr_arg Complex.re hh
      simp at this
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
    have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.differentiableAt
    have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
      h1'.mul_const Complex.I
    exact h2'.const_add (σ : ℂ)
  exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_continuous_cpow_vertical1129 {Y β₁ : ℝ} (hY : 0 < Y) : Continuous fun t : ℝ =>
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  have hYc : (Y : ℂ) ≠ 0 := by simpa using hY.ne'
  have hfun : ∀ t : ℝ,
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.log (Y : ℂ) *
          (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hYc]
  simp only [hfun]
  refine Complex.continuous_exp.comp ?_
  have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul_const Complex.I
  have h2 : Continuous fun t : ℝ =>
      (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
  exact continuous_const.mul h2.neg



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_norm_Gamma_vertical_le1129 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 2) (t : ℝ) : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * |t| / 2)) := by
  have hbase : ∀ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * u / 2)) := by
    intro u
    have hPL := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simpa using h1) (by simpa using h2)
    have him : (((σ : ℂ) + (u : ℂ) * Complex.I)).im = u := by simp
    rw [him] at hPL
    have hle : ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1 := by
      simpa using norm_add_le ((σ : ℂ) + (u : ℂ) * Complex.I) 1
    have h0 : 0 ≤ Real.exp (-(π * u / 2)) := (Real.exp_pos _).le
    calc ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ Real.sqrt (2 * π) * ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ *
            Real.exp (-(π * u / 2)) := hPL
      _ ≤ Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
            Real.exp (-(π * u / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  rcases le_or_gt (0 : ℝ) t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hbase t
  · have hstar : star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (σ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e1 : Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) =
        star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      calc Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)
          = Complex.Gamma (star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by rw [hstar]
        _ = star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
            Complex.Gamma_conj _
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
        ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
      rw [← hstar, norm_star]
    rw [e1, norm_star, abs_of_neg ht, hnorm]
    exact hbase (-t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_Gamma_vertical_shift_bound1129 (k : ℕ) {τ : ℝ} (h1 : 1 / 2 ≤ τ) (h2 : τ ≤ 3 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
  induction k with
  | zero =>
      refine ⟨Real.sqrt (2 * π), Real.sqrt_pos.mpr (by positivity), fun t => ?_⟩
      have hb : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤ 2 + |t| := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(τ : ℂ)‖ = τ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        linarith
      have h0 : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ + 1 ≤ 3 + |t| := by linarith
      have he : 0 ≤ Real.exp (-(π * |t| / 2)) := (Real.exp_pos _).le
      have hstep := ks1129_norm_Gamma_vertical_le1129 h1 h2 t
      simp only [Nat.cast_zero, add_zero] at *
      refine hstep.trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))
        he).trans_eq ?_
      ring
  | succ k ih =>
      obtain ⟨C, hC, hCb⟩ := ih
      refine ⟨C * ((k : ℝ) + 2), by positivity, fun t => ?_⟩
      have harg : (((τ + ((k + 1) : ℕ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) =
          (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) + 1 := by push_cast; ring
      have hne : (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith
      rw [harg, Complex.Gamma_add_one _ hne, norm_mul]
      have hnb : ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤
          ((k : ℝ) + 2) * (3 + |t|) := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(((τ + k : ℝ)) : ℂ)‖ = τ + k := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        nlinarith [abs_nonneg t, h2, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hsecond : 0 ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
        have := hC.le
        positivity
      calc ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
          ≤ ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_left (hCb t) (norm_nonneg _)
        _ ≤ (((k : ℝ) + 2) * (3 + |t|)) *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_right hnb hsecond
        _ ≤ (C * ((k : ℝ) + 2)) * (3 + |t|) ^ (k + 1 + 1) *
              Real.exp (-(π * |t| / 2)) := by
            have e1 : (3 + |t|) ^ (k + 1 + 1) = (3 + |t|) ^ (k + 1) * (3 + |t|) := by
              rw [pow_succ]
            rw [e1]
            exact le_of_eq (by ring)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_integrable_exp_neg_abs1129 {a : ℝ} (ha : 0 < a) : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a * |t|))) := by
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    show Real.exp ((-a) * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonneg (le_of_lt ht)]
    congr 1
    ring
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun ?_ measurableSet_Iic
    intro t ht
    show Real.exp (a * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonpos ht]
    congr 1
    ring
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_integrable_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  set k : ℕ := ⌊σ - 1 / 2⌋₊ with hk
  set τ : ℝ := σ - k with hτ
  have hk1 : (k : ℝ) ≤ σ - 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : σ - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 / 2 ≤ τ := by rw [hτ]; linarith
  have h2 : τ ≤ 3 / 2 := by rw [hτ]; linarith
  have hστ : (σ : ℂ) = ((τ + k : ℝ) : ℂ) := by rw [hτ]; push_cast; ring
  obtain ⟨C, hC, hb⟩ := ks1129_Gamma_vertical_shift_bound1129 k h1 h2
  have hmaj : ∀ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
      (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) := by
    intro t
    rw [hστ]
    have hy : (0 : ℝ) ≤ |t| := abs_nonneg t
    have h4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hz : (3 + |t|) ≤ ((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt h4)]
      linarith
    have hstep : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤ Real.exp |t| := by
      have h1' : 1 + |t| / ((k : ℝ) + 4) ≤ Real.exp (|t| / ((k : ℝ) + 4)) := by
        linarith [Real.add_one_le_exp (|t| / ((k : ℝ) + 4))]
      have h2' : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤
          Real.exp (|t| / ((k : ℝ) + 4)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h1' (k + 1)
      rw [← Real.exp_nat_mul] at h2'
      refine h2'.trans (Real.exp_le_exp.mpr ?_)
      have hlt : ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4)) ≤ |t| := by
        calc ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4))
            ≤ ((k : ℝ) + 4) * (|t| / ((k : ℝ) + 4)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = |t| := by field_simp
      push_cast
      exact hlt
    have hpow : (3 + |t|) ^ (k + 1) ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| := by
      calc (3 + |t|) ^ (k + 1)
          ≤ (((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hz (k + 1)
        _ = ((k : ℝ) + 4) ^ (k + 1) * (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) := by rw [mul_pow]
        _ ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
    have hexp2 : Real.exp |t| * Real.exp (-(π * |t| / 2)) ≤ Real.exp (-(|t| / 8)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hp := Real.pi_gt_three
      nlinarith
    calc ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
        ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := hb t
      _ ≤ C * (((k : ℝ) + 4) ^ (k + 1) * Real.exp |t|) *
            Real.exp (-(π * |t| / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * ((k : ℝ) + 4) ^ (k + 1)) *
            (Real.exp |t| * Real.exp (-(π * |t| / 2))) := by ring
      _ ≤ (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have hcont : Continuous fun t : ℝ =>
      Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ (by
        intro m hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith)
    have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
      have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.differentiableAt
      have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
        h1'.mul_const Complex.I
      exact h2'.const_add (σ : ℂ)
    exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt
  have hbaseint : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(|t| / 8))) := by
    refine (ks1129_integrable_exp_neg_abs1129 (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    show Real.exp (-(1 / 8 * |t|)) = Real.exp (-(|t| / 8))
    congr 1
    ring
  refine MeasureTheory.Integrable.mono'
    (hbaseint.const_mul (C * ((k : ℝ) + 4) ^ (k + 1))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hmaj t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_cast1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1) (n : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ((knapA1129 χ₁ n : ℝ) : ℂ) = ∑ d ∈ n.divisors, χ₁ ((d : ℕ) : ZMod m) := by
  intro knapA1129
  unfold knapA1129
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rcases ks1129_knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
theorem ks1129_knapA_convolution1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeries.convolution (fun n : ℕ => χ₁ ((n : ℕ) : ZMod m)) (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
  intro knapA1129
  have hone : toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext m'
    by_cases hm : m' = 0 <;> simp [toArithmeticFunction, ArithmeticFunction.zeta_apply, hm]
  funext n
  unfold LSeries.convolution
  rw [hone, ArithmeticFunction.coe_mul_zeta_apply, ks1129_knapA_cast1129 χ₁ hq n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  show (if d = 0 then (0 : ℂ) else χ₁ ((d : ℕ) : ZMod m)) = χ₁ ((d : ℕ) : ZMod m)
  rw [if_neg hd0]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

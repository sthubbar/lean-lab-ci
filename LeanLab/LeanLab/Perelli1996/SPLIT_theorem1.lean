/-
Split of `theorem1` in `Perelli1996/StatementsA.lean` into smaller analytic
leaves: the polynomial cutoff on the window, the Fourier orthogonality
identity, the major-minor arc splitting inequality, the major arc bound, the
Weyl exponential sum estimate, and the minor arc bound.
`theorem1_split` is assembled from these leaves with no `sorry`.
-/
import LeanLab.Perelli1996.StatementsACore
import LeanLab.Perelli1996.Decomp103
import LeanLab.Perelli1996.Decomp400d
import LeanLab.Perelli1996.Good1122

namespace LeanLab.Perelli1996.EncA
open Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- LEAF. Polynomial cutoff on the central window: for an admissible
polynomial there are constants `c > 0` and `N0 >= 3` such that every natural
number in the window has `F(n)` at most `floor (c * N)`. This is the
elementary growth step that supplies the integer summation cutoff. -/
theorem leaf_poly_cutoff (F : ℤ[X]) (hF : Admissible F) :
    ∃ c N0 : ℝ, 0 < c ∧ 3 ≤ N0 ∧ ∀ N H : ℝ, N0 ≤ N → 0 ≤ H →
      H ≤ N ^ (1 / deg F) →
      ∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊ := by
  let G : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) :=
    (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective hinj F
  have ha : (0 : ℝ) < F.leadingCoeff := by exact_mod_cast hF.2
  have hk : (0 : ℝ) < F.natDegree := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hF.1)
  have hE := (Polynomial.isEquivalent_atTop_lead (P := G)).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hE
  have ht := (tendsto_rpow_atTop (one_div_pos.mpr hk)).eventually
    (Filter.eventually_ge_atTop (max X 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ht
  let c : ℝ := 2 * (F.leadingCoeff : ℝ) * 2 ^ F.natDegree
  refine ⟨c, max 3 N₁, by dsimp [c]; positivity, le_max_left _ _, ?_⟩
  intro N H hN hH hHu n hn
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  let x := N ^ (1 / (F.natDegree : ℝ))
  change H ≤ x at hHu
  change n ∈ Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊ at hn
  have hx : max X 1 ≤ x := hN₁ N (le_trans (le_max_right _ _) hN)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have hnlo : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by
    exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have hnhi : (n : ℝ) ≤ 2 * x := by
    have hnf : (n : ℝ) ≤ ⌊x + H⌋₊ := by
      exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hfl := Nat.floor_le (show 0 ≤ x + H by positivity)
    linarith
  have hn1 : (1 : ℝ) ≤ n := (le_trans (le_max_right _ _) hx).trans hnlo
  have hb := hX (n : ℝ) ((le_trans (le_max_left _ _) hx).trans hnlo)
  rw [hdeg, hlc] at hb
  have hev : G.eval (n : ℝ) = ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    simp [G, Polynomial.eval_map]
  simp only [Pi.sub_apply, hev, Real.norm_eq_abs] at hb
  have hv : 0 < (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := by positivity
  rw [abs_of_pos hv] at hb
  have hb' := abs_le.mp hb
  have hposR : (0 : ℝ) ≤ ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by linarith
  have hpos : 0 ≤ Polynomial.eval (n : ℤ) F := by exact_mod_cast hposR
  apply Nat.le_floor
  have hxn : x ^ F.natDegree = N := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    rw [one_div_mul_cancel (ne_of_gt hk), Real.rpow_one]
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ n by positivity) hnhi F.natDegree
  rw [mul_pow, hxn] at hpow
  have hupper : ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) ≤
      2 * (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := by
    linarith
  have hnat : (Fn F n : ℝ) = ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hnat]
  calc ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) ≤
        2 * (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := hupper
    _ ≤ 2 * (F.leadingCoeff : ℝ) * (2 ^ F.natDegree * N) := by gcongr
    _ = c * N := by dsimp [c]; ring

/-- LEAF. The Fourier orthogonality identity: for `m ≤ M`, the complex
integral over `[0,1]` of the squared prime sum times `e(-m α)` equals
`R m`, the diagonal representation sum. This is the exact identity that turns
each error into an integral. -/
theorem leaf_fourier_identity (M m : ℕ) (hm : m ≤ M) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α)) = (R m : ℂ) := by
  classical
  have he_def (x : ℝ) : LeanLab.PerelliPintz1992.e x =
      Complex.exp (Complex.I * (2 * Real.pi * (x : ℂ))) := by
    unfold LeanLab.PerelliPintz1992.e
    congr 1
    push_cast
    ring
  have he (z : ℤ) : (∫ α in Set.Icc (0 : ℝ) 1, LeanLab.PerelliPintz1992.e ((z : ℝ) * α)) =
      if z = 0 then 1 else 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases hz : z = 0
    · simp [hz, LeanLab.PerelliPintz1992.e]
    · rw [if_neg hz]
      have heq : (fun α : ℝ => LeanLab.PerelliPintz1992.e ((z : ℝ) * α)) =
          fun α : ℝ => Complex.exp (((z : ℂ) * (2 * Real.pi * Complex.I)) * α) := by
        funext α
        unfold LeanLab.PerelliPintz1992.e
        congr 1
        push_cast
        ring
      rw [heq, integral_exp_mul_complex]
      · simp [Complex.exp_int_mul_two_pi_mul_I]
      · apply mul_ne_zero
        · exact_mod_cast hz
        · exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hterm (p q : ℕ) :
      (∫ α in Set.Icc (0 : ℝ) 1,
        ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α)) =
      if p + q = m then ((Λ p * Λ q : ℝ) : ℂ) else 0 := by
    have heq (α : ℝ) :
        ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α) =
        ((Λ p * Λ q : ℝ) : ℂ) * LeanLab.PerelliPintz1992.e ((((p : ℤ) + q - m : ℤ) : ℝ) * α) := by
      simp_rw [he_def]
      push_cast
      rw [show (Λ p : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ((p : ℂ) * α))) *
          ((Λ q : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * ((q : ℂ) * α)))) *
          Complex.exp (Complex.I * (2 * Real.pi * (-(m : ℂ) * α))) =
          (Λ p : ℂ) * (Λ q : ℂ) *
          (Complex.exp (Complex.I * (2 * Real.pi * ((p : ℂ) * α))) *
          Complex.exp (Complex.I * (2 * Real.pi * ((q : ℂ) * α))) *
          Complex.exp (Complex.I * (2 * Real.pi * (-(m : ℂ) * α)))) by ring]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [heq]
    rw [MeasureTheory.integral_const_mul, he]
    have hz : ((p : ℤ) + q - m = 0) ↔ p + q = m := by omega
    rw [if_congr hz rfl rfl]
    split_ifs <;> simp
  have hexpand (α : ℝ) :
      (∑ r ∈ Finset.range (M + 1),
        (ArithmeticFunction.vonMangoldt r : ℂ) *
          LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) ^ 2 *
        LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α) =
      ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1),
        ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hint (p q : ℕ) : MeasureTheory.IntegrableOn (fun α : ℝ =>
      ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
      ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α))
      (Set.Icc 0 1) MeasureTheory.volume := by
    apply Continuous.integrableOn_Icc
    unfold LeanLab.PerelliPintz1992.e
    fun_prop
  have hi (p : ℕ) :
      (∫ α in Set.Icc (0 : ℝ) 1, ∑ q ∈ Finset.range (M + 1),
        ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α)) =
      ∑ q ∈ Finset.range (M + 1), ∫ α in Set.Icc (0 : ℝ) 1,
        ((Λ p : ℂ) * LeanLab.PerelliPintz1992.e ((p : ℝ) * α)) *
        ((Λ q : ℂ) * LeanLab.PerelliPintz1992.e ((q : ℝ) * α)) * LeanLab.PerelliPintz1992.e (-(m : ℝ) * α) :=
    MeasureTheory.integral_finsetSum _ (fun q _ => hint p q)
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [hi]
    simp_rw [hterm]
    have hinner (p : ℕ) : (∑ q ∈ Finset.range (M + 1),
        if p + q = m then ((Λ p * Λ q : ℝ) : ℂ) else 0) =
        if p ≤ m then ((Λ p * Λ (m - p) : ℝ) : ℂ) else 0 := by
      by_cases hp : p ≤ m
      · rw [if_pos hp]
        rw [Finset.sum_eq_single (m - p)]
        · simp [Nat.add_sub_of_le hp]
        · intro q hq hne
          rw [if_neg (by omega)]
        · intro hnot
          have hmem : m - p ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
          exact (hnot hmem).elim
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro q _
        rw [if_neg (by omega)]
    simp_rw [hinner]
    have hsum : (∑ p ∈ Finset.range (M + 1),
        if p ≤ m then ((Λ p * Λ (m - p) : ℝ) : ℂ) else 0) =
        ∑ p ∈ Finset.range (m + 1), ((Λ p * Λ (m - p) : ℝ) : ℂ) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1))]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [if_pos (by have := Finset.mem_range.mp hp; omega)]
      · intro p hp hpnot
        rw [if_neg (by simp only [Finset.mem_range] at hpnot; omega)]
    rw [hsum]
    unfold R LeanLab.PerelliPintz1992.r
    push_cast
    rfl
  · intro p hp
    exact MeasureTheory.integrable_finsetSum _ (fun q _ => hint p q)

/-- LEAF. The major-minor arc splitting inequality: assuming every window
value is at most `M`, the sum of squared errors is at most twice the major
arc squared remainder plus twice the minor arc squared integral. This is the
triangle inequality for the two pieces of the Fourier integral. -/
theorem leaf_major_minor_split (F : ℤ[X]) (M : ℕ) (N H B : ℝ)
    (hcut : ∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ M) :
    (∑ n ∈ nRange (N ^ (1 / deg F)) H, err F n ^ 2) ≤
      2 * (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) +
      2 * (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (M + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) := by
  classical
  let Maj : Set ℝ := {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
    ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}
  have hmeas : MeasurableSet Maj := by
    dsimp [Maj]
    measurability
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  let f : ℝ → ℂ := fun α =>
    (∑ r ∈ Finset.range (M + 1),
      (ArithmeticFunction.vonMangoldt r : ℂ) *
        LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) ^ 2 *
      LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)
  have hf : Continuous f := by
    dsimp [f]
    unfold LeanLab.PerelliPintz1992.e
    fun_prop
  have hfi : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := hf.integrableOn_Icc
  have hi := MeasureTheory.integral_inter_add_sdiff hmeas hfi
  have hfour : (∫ α in Set.Icc (0 : ℝ) 1, f α) = (R (Fn F n) : ℂ) := by
    simpa only [f] using leaf_fourier_identity M (Fn F n) (hcut n hn)
  rw [hfour] at hi
  let a := (∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj, f α) -
    ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)
  let b := ∫ α in Set.Icc (0 : ℝ) 1 \ Maj, f α
  have heq : ((err F n : ℝ) : ℂ) = a + b := by
    dsimp [a, b, err]
    push_cast
    linear_combination -hi
  have hnorm := norm_add_le a b
  have hsq := pow_le_pow_left₀ (norm_nonneg (a + b)) hnorm 2
  have hbound : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hdelta : err F n ^ 2 = ‖a + b‖ ^ 2 := by
    rw [← heq]
    simp
  rw [hdelta]
  exact hbound

private theorem encA_window_pos (F : ℤ[X]) (hF : Admissible F) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      ∀ n ∈ nRange (N ^ (1 / deg F)) H, 0 ≤ Polynomial.eval (n : ℤ) F := by
  let G : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) :=
    (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective hinj F
  have hlc1 : (1 : ℝ) ≤ F.leadingCoeff := by exact_mod_cast hF.2
  have hk : (0 : ℝ) < F.natDegree := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hF.1)
  have hE := (Polynomial.isEquivalent_atTop_lead (P := G)).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hE
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (one_div_pos.mpr hk)).eventually
      (Filter.eventually_ge_atTop (max X 1)))
  refine ⟨max 3 N₁, le_max_left _ _, ?_⟩
  intro N H hN n hn
  have hlo : max X 1 ≤ (n : ℝ) :=
    (hN₁ N ((le_max_right _ _).trans hN)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1))
  have hb := hX (n : ℝ) ((le_max_left _ _).trans hlo)
  rw [hdeg, hlc] at hb
  have hev : G.eval (n : ℝ) = ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    simpa [G] using Polynomial.eval_intCast_map (Int.castRingHom ℝ) F (n : ℤ)
  simp only [Pi.sub_apply, hev, Real.norm_eq_abs] at hb
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hlo
  have hv : 0 < (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree := by positivity
  rw [abs_of_pos hv] at hb
  have hb' := (abs_le.mp hb).1
  have hposR : (0 : ℝ) ≤ ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    have hp : (1 : ℝ) ≤ (n : ℝ) ^ F.natDegree := one_le_pow₀ hn1
    nlinarith
  exact_mod_cast hposR

private theorem encA_exp_eq (x : ℝ) :
    LeanLab.PerelliPintz1992.e x = LeanLab.Perelli1996.Kernel.e x := by
  unfold LeanLab.PerelliPintz1992.e LeanLab.Perelli1996.Kernel.e
  congr 1
  push_cast
  ring

private theorem encA_primeSum_eq (M : ℕ) (α : ℝ) :
    (∑ r ∈ Finset.range (M + 1), (ArithmeticFunction.vonMangoldt r : ℂ) *
      LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) =
      LeanLab.Perelli1996.Decomp88.primeSum M α := by
  unfold LeanLab.Perelli1996.Decomp88.primeSum
  apply Finset.sum_congr rfl
  intro r hr
  rw [encA_exp_eq]

private theorem encA_coefficientIntegrand_eq (M m : ℕ) (α : ℝ) :
    (∑ r ∈ Finset.range (M + 1), (ArithmeticFunction.vonMangoldt r : ℂ) *
      LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) ^ 2 *
      LeanLab.PerelliPintz1992.e (-((m) : ℝ) * α) =
      LeanLab.Perelli1996.Decomp88.coefficientIntegrand M m α := by
  unfold LeanLab.Perelli1996.Decomp88.coefficientIntegrand
  rw [encA_primeSum_eq, encA_exp_eq]

private theorem encA_majorError_eq (F : ℤ[X]) (M : ℕ) (N H B : ℝ)
    (hpos : ∀ n ∈ nRange (N ^ (1 / deg F)) H, 0 ≤ Polynomial.eval (n : ℤ) F) :
    (∑ n ∈ nRange (N ^ (1 / deg F)) H,
      ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
        {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
          ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
            |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
        ((∑ r ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
          LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
        ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) =
      LeanLab.Perelli1996.Decomp88.majorError F M N H B := by
  have hwin : nRange (N ^ (1 / deg F)) H =
      LeanLab.Perelli1996.win F N H := rfl
  rw [hwin]
  unfold LeanLab.Perelli1996.Decomp88.majorError
  apply Finset.sum_congr rfl
  intro n hn
  have hval : (Fn F n : ℝ) = (LeanLab.Perelli1996.Fv F n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hpos n hn)
  simp_rw [encA_coefficientIntegrand_eq]
  rw [hval]
  simp [Fn, LeanLab.Perelli1996.Fv,
    LeanLab.Perelli1996.Decomp88.majorArcs]
  unfold LeanLab.Perelli1996.EncA.Sing LeanLab.Perelli1996.Sing
  unfold Nat.Primes
  rfl

private theorem encA_minorError_eq (F : ℤ[X]) (M : ℕ) (N H B : ℝ) :
    (∑ n ∈ nRange (N ^ (1 / deg F)) H,
      ‖∫ α in (Set.Icc (0 : ℝ) 1 \
        {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
          ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
            |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
        ((∑ r ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
          LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) =
      LeanLab.Perelli1996.Decomp88.minorError F M N H B := by
  have hwin : nRange (N ^ (1 / deg F)) H =
      LeanLab.Perelli1996.win F N H := rfl
  rw [hwin]
  unfold LeanLab.Perelli1996.Decomp88.minorError
  apply Finset.sum_congr rfl
  intro n hn
  simp_rw [encA_coefficientIntegrand_eq]
  rfl

/-- LEAF. The major arc estimate: for an admissible polynomial and its
window cutoff, there is a nonnegative exponent `d` such that for all positive
`A`, `varepsilon` and `B`, the squared major arc remainder is at most a
constant times `H N^2` times the sum of the two logarithmic error terms
`(log N)^(-2B+d)` and `(log N)^(-A)`. This is the class group and singular
series estimate on the primary major arcs. -/
theorem leaf_major_bound (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ A ε B : ℝ, 0 < A → 0 < ε → 0 < B →
      ∃ C N0 : ℝ, 0 < C ∧ 3 ≤ N0 ∧ ∀ N H : ℝ, N0 ≤ N →
        N ^ (1 / (3 * deg F) + ε) ≤ H → H ≤ N ^ (1 / deg F) →
        (∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊) →
        (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) ≤
          C * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := by
  obtain ⟨NP, hNP, hpos⟩ := encA_window_pos F hF
  obtain ⟨d, hd, hm⟩ := LeanLab.Perelli1996.Decomp103.major F hF c hc
  refine ⟨d, hd, ?_⟩
  intro A ε B hA hε hB
  obtain ⟨C, N₀, hC, hN₀, hmajor⟩ := hm A ε B hA hε hB
  refine ⟨C, max N₀ NP, hC, hNP.trans (le_max_right _ _), ?_⟩
  intro N H hN hHl hHu hcut
  have hN₀N : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNPN : NP ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := hN₀.trans hN₀N
  have hN0 : 0 ≤ N := by linarith
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hN0 _).trans hHl
  have hp : ∀ n ∈ nRange (N ^ (1 / deg F)) H, 0 ≤ Polynomial.eval (n : ℤ) F :=
    hpos N H hNPN
  have hcutB : ∀ n ∈ LeanLab.Perelli1996.win F N H,
      0 ≤ LeanLab.Perelli1996.Fv F n ∧
        (LeanLab.Perelli1996.Fv F n).toNat ≤ ⌊c * N⌋₊ := by
    intro n hn
    exact ⟨hp n hn, hcut n hn⟩
  calc
    _ = LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B :=
      encA_majorError_eq F ⌊c * N⌋₊ N H B hp
    _ ≤ _ := hmajor N H hN₀N hHl hHu hcutB

/-- LEAF. The Weyl exponential sum estimate on the polynomial window: for an
admissible polynomial and any positive `D`, the exponential sum is bounded
by the reduced rational approximation and the log power, with the standard
root exponent. This is the differencing estimate on the minor arcs. -/
theorem leaf_weyl (F : ℤ[X]) : WeylLemma F := by
  exact LeanLab.Perelli1996.Decomp400d.weylLemma F

private theorem encA_minor_pointwise_le (F : ℤ[X]) (M : ℕ) (N B : ℝ) (n : ℕ)
    (hcut : Fn F n ≤ M) :
    ‖∫ α in (Set.Icc (0 : ℝ) 1 \
      {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
        ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
          |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
      ((∑ r ∈ Finset.range (M + 1),
        (ArithmeticFunction.vonMangoldt r : ℂ) *
          LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
        LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2 ≤
    2 * err F n ^ 2 + 2 *
      ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
        {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
          ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
            |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
        ((∑ r ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt r : ℂ) *
            LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
          LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
        ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2 := by
  classical
  let Maj : Set ℝ := {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
    ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}
  have hmeas : MeasurableSet Maj := by
    dsimp [Maj]
    measurability
  let f : ℝ → ℂ := fun α =>
    (∑ r ∈ Finset.range (M + 1),
      (ArithmeticFunction.vonMangoldt r : ℂ) *
        LeanLab.PerelliPintz1992.e ((r : ℝ) * α)) ^ 2 *
      LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)
  have hf : Continuous f := by
    dsimp [f]
    unfold LeanLab.PerelliPintz1992.e
    fun_prop
  have hfi : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hf.integrableOn_Icc
  have hi := MeasureTheory.integral_inter_add_sdiff hmeas hfi
  have hfour : (∫ α in Set.Icc (0 : ℝ) 1, f α) = (R (Fn F n) : ℂ) := by
    simpa only [f] using leaf_fourier_identity M (Fn F n) hcut
  rw [hfour] at hi
  let a := (∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj, f α) -
    ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)
  let b := ∫ α in Set.Icc (0 : ℝ) 1 \ Maj, f α
  have heq : b = ((err F n : ℝ) : ℂ) - a := by
    dsimp [a, b, err]
    push_cast
    linear_combination hi
  have hnorm := norm_sub_le ((err F n : ℝ) : ℂ) a
  have hsq := pow_le_pow_left₀ (norm_nonneg (((err F n : ℝ) : ℂ) - a)) hnorm 2
  have herr : ‖((err F n : ℝ) : ℂ)‖ ^ 2 = err F n ^ 2 := by simp
  calc
    ‖b‖ ^ 2 = ‖((err F n : ℝ) : ℂ) - a‖ ^ 2 := by rw [heq]
    _ ≤ (‖((err F n : ℝ) : ℂ)‖ + ‖a‖) ^ 2 := hsq
    _ ≤ 2 * ‖((err F n : ℝ) : ℂ)‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      nlinarith [sq_nonneg (‖((err F n : ℝ) : ℂ)‖ - ‖a‖)]
    _ = 2 * err F n ^ 2 + 2 * ‖a‖ ^ 2 := by rw [herr]

/-- LEAF. The minor arc estimate: given the Weyl exponential sum bound and a
nonnegative exponent `d`, for all positive `A` and `varepsilon` there are
positive `B`, `C` and `N0` with `B >= (d + A)/2` such that the squared minor
arc integral summed over the window is at most `C H N^2 (log N)^(-A)`.
This is the Weyl differencing bound on the complementary arcs.
CONDITIONAL ON equations 19 and 21 and the good character variance. -/
theorem leaf_minor_bound (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c)
    (hW : WeylLemma F) (d : ℝ) (hd : 0 ≤ d) :
    ∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ B C N0 : ℝ, 0 < B ∧ (d + A) / 2 ≤ B ∧ 0 < C ∧ 3 ≤ N0 ∧
        ∀ N H : ℝ, N0 ≤ N →
        N ^ (1 / (3 * deg F) + ε) ≤ H → H ≤ N ^ (1 / deg F) →
        (∀ n ∈ nRange (N ^ (1 / deg F)) H, Fn F n ≤ ⌊c * N⌋₊) →
        (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) ≤
          C * H * N ^ 2 / Real.log N ^ A := by
  intro A₀ ε hA₀ hε
  obtain ⟨B₀, hB₀, hchar⟩ := LeanLab.Perelli1996.Good1122.leaf_character_of_split3 F hF c hc
  let A := max A₀ B₀
  have hA₀A : A₀ ≤ A := le_max_left _ _
  have hB₀A : B₀ ≤ A := le_max_right _ _
  have hA : 0 < A := hA₀.trans_le hA₀A
  let k : ℝ := F.natDegree
  let K := LeanLab.Perelli1996.Section2.weylExponent F
  have hk : 1 ≤ k := by change (1 : ℝ) ≤ F.natDegree; exact_mod_cast hF.1
  have hK : 1 ≤ K := by
    dsimp [K, LeanLab.Perelli1996.Section2.weylExponent]
    exact one_le_pow₀ (by norm_num)
  let B := 8 * K * (A + 2) + 4 * k ^ 2 + d + A + 1
  obtain ⟨hB, heM, heR, _, _, _⟩ :=
    LeanLab.Perelli1996.Section2.parameter_choice hA.le hd hk hK
  change 0 < B at hB
  change -2 * B + d ≤ -A at heM
  change -(B - 4 * k ^ 2 - 16 * K) / (8 * K) ≤ -A at heR
  have heL : -B / 2 + 1 ≤ -A := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) hA.le, sq_nonneg k]
  have hB₀B : B₀ ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ A + 2 by linarith), sq_nonneg k]
  obtain ⟨NR, hNR, hpos⟩ := encA_window_pos F hF
  obtain ⟨C₁, N₁, hC₁, _, hminor⟩ := LeanLab.Perelli1996.Decomp88.leaf_minor_reduction
    F hF (LeanLab.Perelli1996.Decomp88.leaf_weyl F) c hc ε B hε hB
  obtain ⟨C₂, N₂, hC₂, _, hmass⟩ := LeanLab.Perelli1996.Decomp88.leaf_local_mass
    F hF c hc ε B hε hB (hchar ε B hε hB₀B)
  refine ⟨B, C₁ * (C₂ + 1), max NR (max N₁ N₂), hB, by linarith, by positivity,
    hNR.trans (le_max_left _ _), ?_⟩
  intro N H hN hHlo hHhi hcut
  have hN3 := hNR.trans ((le_max_left _ _).trans hN)
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := (Real.rpow_pos_of_pos hN0 _).trans_le hHlo
  have hlog : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hN0).2 (by linarith [Real.exp_one_lt_three])
  have hlog0 : 0 < Real.log N := by linarith
  have hposN := hpos N H ((le_max_left _ _).trans hN)
  have hcut' : ∀ n ∈ LeanLab.Perelli1996.win F N H,
      0 ≤ LeanLab.Perelli1996.Fv F n ∧ (LeanLab.Perelli1996.Fv F n).toNat ≤ ⌊c * N⌋₊ :=
    fun n hn => ⟨hposN n hn, hcut n hn⟩
  have hN₁ := (le_max_left N₁ N₂).trans ((le_max_right NR _).trans hN)
  have hN₂ := (le_max_right N₁ N₂).trans ((le_max_right NR _).trans hN)
  have hminorN := hminor N H hN₁ hHlo hHhi hcut'
  have hmassN := hmass N H hN₂ hHlo hHhi
  rw [encA_minorError_eq F ⌊c * N⌋₊ N H B]
  calc
    _ ≤ C₁ * H * N * Real.log N ^ (B / 2 + 1) *
        LeanLab.Perelli1996.Decomp88.localMass ⌊c * N⌋₊ N B
          (LeanLab.Perelli1996.Decomp88.fareyOrder F N H B) +
        C₁ * H * N ^ 2 * Real.log N ^ (-(B - 4 * k ^ 2 - 16 * K) / (8 * K)) := hminorN
    _ ≤ C₁ * H * N * Real.log N ^ (B / 2 + 1) * (C₂ * N * Real.log N ^ (-B)) +
        C₁ * H * N ^ 2 * Real.log N ^ (-(B - 4 * k ^ 2 - 16 * K) / (8 * K)) := by gcongr
    _ = C₁ * C₂ * H * N ^ 2 * Real.log N ^ (-B / 2 + 1) +
        C₁ * H * N ^ 2 * Real.log N ^ (-(B - 4 * k ^ 2 - 16 * K) / (8 * K)) := by
      rw [show C₁ * H * N * Real.log N ^ (B / 2 + 1) * (C₂ * N * Real.log N ^ (-B)) =
        C₁ * C₂ * H * N ^ 2 * (Real.log N ^ (B / 2 + 1) * Real.log N ^ (-B)) by ring,
        ← Real.rpow_add hlog0, show B / 2 + 1 + -B = -B / 2 + 1 by ring]
    _ ≤ C₁ * C₂ * H * N ^ 2 * Real.log N ^ (-A) + C₁ * H * N ^ 2 * Real.log N ^ (-A) := by
      gcongr
    _ = C₁ * (C₂ + 1) * H * N ^ 2 * Real.log N ^ (-A) := by ring
    _ ≤ C₁ * (C₂ + 1) * H * N ^ 2 * Real.log N ^ (-A₀) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow_of_exponent_le hlog (neg_le_neg hA₀A)
      · positivity
    _ = _ := by rw [Real.rpow_neg hlog0.le]; ring

/-- Assembly of the main mean square estimate from the six leaves. -/
theorem theorem1_split (F : ℤ[X]) : Theorem1 F := by
  intro hF A ε hA hε
  obtain ⟨c, Nc, hc, hNc, hcut⟩ := leaf_poly_cutoff F hF
  obtain ⟨d, hd, hmajor⟩ := leaf_major_bound F hF c hc
  obtain ⟨B, CR, NR, hB, hBdA, hCR, hNR, hminor⟩ :=
    leaf_minor_bound F hF c hc (leaf_weyl F) d hd A ε hA hε
  obtain ⟨CM, NM, hCM, hNM, hmaj⟩ := hmajor A ε B hA hε hB
  refine ⟨4 * CM + 2 * CR, max (Real.exp 1) (max Nc (max NM NR)), ?_⟩
  intro N H hN hH1 hH2
  have hexpN : Real.exp 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNcN : Nc ≤ N :=
    le_trans (le_trans (le_max_left Nc (max NM NR))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hNMN : NM ≤ N :=
    le_trans (le_trans (le_trans (le_max_left NM NR) (le_max_right Nc (max NM NR)))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hNRN : NR ≤ N :=
    le_trans (le_trans (le_trans (le_max_right NM NR) (le_max_right Nc (max NM NR)))
      (le_max_right (Real.exp 1) (max Nc (max NM NR)))) hN
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hexpN
  have hlog : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) hexpN
    simpa using h
  have hlog0 : 0 < Real.log N := by linarith
  have hH0 : 0 ≤ H := le_trans (Real.rpow_nonneg hN0.le _) hH1
  have hcutN := hcut N H hNcN hH0 hH2
  have hmajN := hmaj N H hNMN hH1 hH2 hcutN
  have hminN := hminor N H hNRN hH1 hH2 hcutN
  have hsplit := leaf_major_minor_split F ⌊c * N⌋₊ N H B hcutN
  have hExpmaj : Real.log N ^ (-2 * B + d) ≤ Real.log N ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hmajN' : (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2) ≤
      2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by
    calc (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)
        ≤ CM * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := hmajN
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-A) + Real.log N ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hCM.le hH0) (sq_nonneg N))
          exact add_le_add hExpmaj le_rfl
      _ = 2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by ring
  have hminN' : (∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2) ≤
      CR * H * N ^ 2 * Real.log N ^ (-A) := by
    rw [Real.rpow_neg hlog0.le]
    simpa [div_eq_mul_inv, mul_assoc] using hminN
  have hmaj2 : 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)) ≤
      2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) :=
    mul_le_mul_of_nonneg_left hmajN' (by norm_num)
  have hmin2 : 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2)) ≤
      2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) :=
    mul_le_mul_of_nonneg_left hminN' (by norm_num)
  have hsum := add_le_add hmaj2 hmin2
  calc (∑ n ∈ nRange (N ^ (1 / deg F)) H, err F n ^ 2)
      ≤ 2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖(∫ α in (Set.Icc (0 : ℝ) 1 ∩
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)) -
            ((((Fn F n) : ℝ) * Sing (Fn F n) : ℝ) : ℂ)‖ ^ 2)) +
        2 * ((∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖∫ α in (Set.Icc (0 : ℝ) 1 \
              {α : ℝ | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.log N ^ B ∧
                ∃ a : ℤ, Nat.Coprime a.natAbs q ∧
                  |α - (a : ℝ) / q| ≤ Real.log N ^ B / N}),
            ((∑ r ∈ Finset.range (⌊c * N⌋₊ + 1),
              (ArithmeticFunction.vonMangoldt r : ℂ) *
                LeanLab.PerelliPintz1992.e ((r : ℝ) * α))) ^ 2 *
              LeanLab.PerelliPintz1992.e (-((Fn F n) : ℝ) * α)‖ ^ 2)) := hsplit
    _ ≤ 2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) +
        2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) := hsum
    _ = (4 * CM + 2 * CR) * H * N ^ 2 / Real.log N ^ A := by
        rw [Real.rpow_neg hlog0.le, div_eq_mul_inv]
        ring

end LeanLab.Perelli1996.EncA

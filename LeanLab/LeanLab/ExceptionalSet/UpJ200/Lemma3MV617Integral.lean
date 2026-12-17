import LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Split
import LeanLab.ExceptionalSet.GammaTail465
import LeanLab.ExceptionalSet.Lu2010GaussBound
import LeanLab.ExceptionalSet.SPLIT_near_zero_tail_integral728
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise

/-!
# Re split of the LEAF `mv_617_tilde_integral` of `Lemma3MV617Split`

Burst burst-20261122, unit mv617, step mv617tilde_split-integral, run by a Claude cloud session.

Source P0015, Montgomery and Vaughan 1975, read from the page images of `papers/P0015.pdf`,
journal pages 361 to 365. The parent leaf is display (6.1̃7) with `Ĩ(n)` the integral of page 364.
The split follows MV's order of work in the exceptional case.

* DEFINITIONS, each a display of P0015: `tauInd`, the Gauss sum `τ(χ̃χ₀)` of the character mod `q`
  induced by `χ̃`, page 361 and (6.2̃); `ramanujanInd`, the twisted sum `c_{χ̃χ₀}(-n)` of (6.4̃);
  `excWeight` and `crossWeight`, the coefficients of the first two terms of (6.4̃); `arcTt` and
  `arcTTt`, the arc integrals of (6.4̃); `ItildeInt` and `Jtilde`, the integrals `Ĩ(n)`, `J̃(n)` of
  page 364.
* LEAF `mv_64_tilde_remainder`, HARD: (6.1) to (6.9) with (6.2̃), (6.4̃), (6.6̃), (6.7̃): `R₁(n)`
  is the sum over `q ≤ P` of the three main arc terms, up to `n φ(n)⁻¹ (X^{1/2} W + W²)`.
* LEAF `mv_610_tilde_sq` and `mv_610_tilde_cross`, MEDIUM: (6.1̃0), the arc integrals of `T̃²` and
  `T T̃` are `Ĩ(n) + O(qQ)` and `J̃(n) + O(qQ)`.
* PROVED `mv_618_tilde`, formerly LEAF EASY: (6.18), `|Ĩ(n)| ≤ X`, `|J̃(n)| ≤ X`, by orthogonality.
* LEAF `mv_619_weights`, MEDIUM: the termwise bound behind (6.19) and the display after it,
  `|τ(χ̃χ₀)² φ(q)⁻² c_q(-n)| + |μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻²| ≪ r̃ φ(q)⁻¹ φ(q/(q,n))⁻¹`.
* LEAF `mv_616_tilde`, MEDIUM: (6.1̃6), the exceptional singular series.
* LEAF `mv_620`, MEDIUM: (6.20), the cross singular series.
* LEAF `mv_615_absorbed`, HARD, carrying a QUESTION: the non exceptional errors (6.13) and (6.14),
  which MV bound by `X^{1+δ} P⁻¹`, absorbed in the envelope of the parent leaf. See the notes file.
* REUSED, PROVED: `Lemma2MVSplit.mv_arc_main_611` for (6.11), `Lemma2MVSplit.mv_singular_series_616`
  for (6.16), `Lemma2MVSplit.norm_sum_sub_tsum_le`, `Supply465.gammaTwo_summable`.
* PROVED from these, no other sorry: `mv_617_tilde_integral_of_steps`, whose type is checked equal
  to `type_of% @Lemma3MV617Split.mv_617_tilde_integral`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
  (T mainWeight arcIntegral ramanujan mv_arc_main_611 mv_singular_series_616
    norm_sum_sub_tsum_le mainWeight_zero)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde mvWtilde)

/-! ### Definitions, each a display of P0015 -/

/-- P0015 page 361 and display (6.2̃): the Gauss sum `τ(χ̃χ₀) = Σ_{a mod q} χ̃χ₀(a) e(a/q)` of the
character mod `q` induced by `χ̃` mod `r̃`, defined when `r̃ ∣ q`; zero otherwise, so that the
exceptional terms of (6.2̃) and (6.4̃) are absent when `r̃ ∤ q`. -/
noncomputable def tauInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q : ℕ) : ℂ :=
  if h : r ∣ q ∧ q ≠ 0 then
    haveI : NeZero q := ⟨h.2⟩
    gaussSum (DirichletCharacter.changeLevel h.1 χ) ZMod.stdAddChar
  else 0

/-- P0015 display (6.4̃), second term: `c_{χ̃χ₀}(-n) = Σ_{a mod q} χ̃χ₀(a) e(-an/q)`, defined when
`r̃ ∣ q`. -/
noncomputable def ramanujanInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  if h : r ∣ q then
    ∑ a ∈ range q, DirichletCharacter.changeLevel h χ (a : ZMod q) * eC (-((a : ℝ) * n / q))
  else 0

/-- P0015 display (6.4̃), first term coefficient: `τ(χ̃χ₀)² φ(q)⁻² c_q(-n)`. -/
noncomputable def excWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  tauInd χ q ^ 2 / (q.totient : ℂ) ^ 2 * ramanujan q (-(n : ℤ))

/-- P0015 display (6.4̃), second term coefficient without the factor 2:
`μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻²`. -/
noncomputable def crossWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) * ramanujanInd χ q n * tauInd χ q /
    (q.totient : ℂ) ^ 2

/-- P0015 display (6.4̃), first integral: `∫_{-1/qQ}^{1/qQ} T̃(η)² e(-nη) dη`, `1/qQ = P/(qX)`. -/
noncomputable def arcTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 display (6.4̃), second integral: `∫_{-1/qQ}^{1/qQ} T(η) T̃(η) e(-nη) dη`. -/
noncomputable def arcTTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Ttilde β P X η * eC (-(η * n))

/-- P0015 page 364: `Ĩ(n) = ∫_0^1 T̃(η)² e(-nη) dη`. -/
noncomputable def ItildeInt (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 page 364: `J̃(n) = ∫_0^1 T(η) T̃(η) e(-nη) dη`. -/
noncomputable def Jtilde (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, T P X η * Ttilde β P X η * eC (-(η * n))

/-! ### Elementary facts about the definitions, PROVED -/

lemma tauInd_of_not_dvd {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬ r ∣ q) :
    tauInd χ q = 0 := dif_neg (fun h' => h h'.1)

lemma tauInd_zero {r : ℕ} (χ : DirichletCharacter ℂ r) : tauInd χ 0 = 0 :=
  dif_neg (fun h' => h'.2 rfl)

lemma excWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : excWeight χ q n = 0 := by
  simp [excWeight, h]

lemma crossWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : crossWeight χ q n = 0 := by
  simp [crossWeight, h]

lemma singSeries_natCast (n : ℕ) : singSeries (n : ℤ) = singularSeries n := by
  unfold singSeries singularSeries
  congr 1
  funext p
  simp only [Int.natCast_dvd_natCast]

/-! ### Orthogonality on `[0,1]`, PROVED, used for (6.18) -/

/-- P0015 page 364: `e` is additive. PROVED. -/
theorem eC_add (a b : ℝ) : eC a * eC b = eC (a + b) := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Continuity of `η ↦ e(ηc)`. PROVED. -/
theorem cont_eC (c : ℝ) : Continuous fun η : ℝ => eC (η * c) := by
  unfold eC; fun_prop

/-- Orthogonality of `e(kη)` on `[0,1]`. PROVED. -/
theorem int01_eC (k : ℤ) :
    ∫ η in (0 : ℝ)..1, eC (η * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, this]
    have hfun : (fun η : ℝ => eC (η * k)) =
        fun η : ℝ => Complex.exp ((2 * π * Complex.I * k) * η) := by
      funext η; unfold eC; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

/-- P0015 page 364, as in (6.7): orthogonality for a product of two weighted sums. PROVED. -/
theorem int01_prod (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) :
    ∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n)) =
      ∑ k ∈ S, ∑ l ∈ S', a k * b l * (if k + l = n then 1 else 0) := by
  have hexp : ∀ η : ℝ, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
      eC (-(η * n)) = ∑ k ∈ S, ∑ l ∈ S', a k * b l * eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
    intro η
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : eC (η * k) * eC (η * l) * eC (-(η * n)) = eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
      rw [eC_add, eC_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, int01_eC]
  congr 2; apply propext; omega

/-- With coefficients of size at most one, the integral is at most `#S`. PROVED. -/
theorem norm_int01_prod_le (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ)
    (ha : ∀ k ∈ S, ‖a k‖ ≤ 1) (hb : ∀ l ∈ S', ‖b l‖ ≤ 1) :
    ‖∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n))‖ ≤ S.card := by
  rw [int01_prod]
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun k hk => ?_
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ l ∈ S', ‖a k * b l * (if k + l = n then (1 : ℂ) else 0)‖ ≤
      if l = n - k ∧ k ≤ n then 1 else 0 := by
    intro l hl
    by_cases h : k + l = n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, mul_one, norm_mul]
      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 :=
            mul_le_mul (ha k hk) (hb l hl) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    · rw [if_neg h, mul_zero, norm_zero]; split_ifs <;> norm_num
  refine (sum_le_sum h1).trans ?_
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  push_cast
  have : (S'.filter (fun l => l = n - k ∧ k ≤ n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter] at hx hy
    omega
  exact_mod_cast this

/-- `T̃` as a weighted sum, page 361. PROVED. -/
theorem Ttilde_eq (β P X η : ℝ) : Ttilde β P X η =
    ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)) * eC (η * k) := by
  simp [Ttilde, neg_mul, sum_neg_distrib]

/-- `T` as a weighted sum, page 361. PROVED. -/
theorem T_eq (P X η : ℝ) : T P X η = ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (1 : ℂ) * eC (η * k) := by
  simp [T]

/-- The coefficients `n^{β̃-1}` lie in `[0,1]` for `β̃ ≤ 1`. PROVED. -/
theorem coef_le (β P X : ℝ) (hβ : β ≤ 1) :
    ∀ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ‖(-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ))‖ ≤ 1 := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (mem_Ioc.mp hk).1; omega)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)

/-- `#(P, X] ≤ X`. PROVED. -/
theorem card_le (P X : ℝ) (hX : 0 ≤ X) : ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
  rw [Nat.card_Ioc]
  exact le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le hX)


/-! ### Transplanted block from the PrimeProduct*731 modules (same namespace, verbatim
bodies with the local `def`s beta-reduced textually, since no new `def` is allowed; the
modules cycle on this file, so the one-import exception does not apply). -/

namespace PrimeProduct731

open Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (ramanujan rem66_cchi mv_lemma54_case1)
open Lemma3MV617Integral
  (excWeight crossWeight ramanujanInd tauInd crossWeight_of_tau tauInd_of_not_dvd)

open Classical in
private theorem ramanujanInd_eq_cchi {r q : ℕ} (χ : DirichletCharacter ℂ r)
    (hrq : r ∣ q) (m : ℕ) :
    ramanujanInd χ q m = rem66_cchi (changeLevel hrq χ) (-(m : ℤ)) := by
  rw [ramanujanInd, dif_pos hrq, rem66_cchi]
  apply sum_congr rfl
  intro k _
  congr 2
  push_cast
  ring

open Classical in
/-- P0015 page 355 display 2.1 and page 358 display 5.2. The signed
Ramanujan sum at a natural frequency agrees with the existing one. -/
theorem ramanujan_neg_nat731 (q m : ℕ) (hq : 0 < q) :
    ramanujan q (-(m : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q m := by
  have h (n : ℤ) : ramanujan q n = LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q n := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply sum_congr rfl
    intro a _
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [h, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq]
  simp

open Classical in
/-- P0015 page 365 display 6.19. The squared exceptional Gauss
factor and the Ramanujan bound give the majorant for one coefficient. -/
theorem excWeight_norm_le731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {q : ℕ} (hq : 0 < q) (hrq : r ∣ q) (m : ℕ) :
    ‖excWeight χ q m‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (m : ℤ) q).totient : ℝ)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    simpa only [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, hq.ne'⟩)] using
      LeanLab.ExceptionalSet.Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg : Int.gcd (m : ℤ) q = Nat.gcd q m := by simp [Int.gcd, Nat.gcd_comm]
  rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, ramanujan_neg_nat731 q m hq, hg]
  calc
    _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
          ((q.totient : ℝ) / ((q / Nat.gcd q m).totient : ℝ)) := by
        gcongr
        exact LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q m hq
    _ = _ := by
      have hqg : 0 < q / Nat.gcd q m := Nat.div_pos
        (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hq)
      have hφ' : 0 < ((q / Nat.gcd q m).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqg
      field_simp

open Classical in
/-- P0015 page 359 Lemma 5.4 and page 365 display 6.20. An individual mixed
coefficient vanishes when the frequency and primitive conductor share a
prime factor. For a squarefree modulus the prime is missing from the
quotient in Lemma 5.4. The Möbius factor handles the other moduli. -/
theorem crossWeight_eq_zero731 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m : ℕ) (hg : 1 < Int.gcd (m : ℤ) r) (q : ℕ) :
    crossWeight χ q m = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact crossWeight_of_tau χ m (Lemma3MV617Integral.tauInd_zero χ)
  by_cases hrq : r ∣ q
  · by_cases hsq : Squarefree q
    · letI : NeZero q := ⟨hq.ne'⟩
      have hgr : 1 < Nat.gcd m r := by simpa [Int.gcd] using hg
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgr.ne'
      have hpm := hpg.trans (Nat.gcd_dvd_left m r)
      have hpr := hpg.trans (Nat.gcd_dvd_right m r)
      have hpgq : p ∣ Nat.gcd q m := Nat.dvd_gcd (hpr.trans hrq) hpm
      have hnd : ¬ r ∣ q / Nat.gcd q m := by
        intro h
        have hpair := Nat.mul_dvd_mul hpgq (hpr.trans h)
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q m)] at hpair
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hpair
      have hcond : (changeLevel hrq χ).conductor = r := by
        rw [conductor_changeLevel]
        exact hχ
      have hz := mv_lemma54_case1 q (changeLevel hrq χ) hq (-(m : ℤ))
        (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
      simp [crossWeight, ramanujanInd_eq_cchi χ hrq m, hz]
    · simp [crossWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
  · exact crossWeight_of_tau χ m (tauInd_of_not_dvd χ hrq)

end PrimeProduct731

namespace PrimeProduct731

open Finset DirichletCharacter
open Lemma2MVSplit (rem66_cchi rem66_group_sum)

open Classical in
/-- P0015 pages 360 and 362, Lemma 5.5 and display 6.8.
Grouping the two induced characters by their primitive conductors bounds
the absolute character kernel with two arbitrary nonnegative weights. -/
theorem weighted_character_group_bound731 (h : type_of% @Lemma2MVSplit.rem66_lemma55) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 1 ≤ n →
      ∀ (Wf Vf : (r : ℕ) → DirichletCharacter ℂ r → ℝ),
        (∀ r ψ, 0 ≤ Wf r ψ) → (∀ r ψ, 0 ≤ Vf r ψ) →
        (∑ q ∈ Icc 1 N, ∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
          (‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * Wf ξ.conductor ξ.primitiveCharacter *
            Vf ξ'.conductor ξ'.primitiveCharacter) ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            ((∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1) *
            (∑ r ∈ Icc 1 N, ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1)) := by
  obtain ⟨C, hC, h55⟩ := h
  refine ⟨C, hC, fun N n hn Wf Vf hWf hVf => ?_⟩
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set G : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℝ := fun q ξ ξ' =>
    ‖rem66_cchi (ξ * ξ') (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ξ'⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 with hG
  set E : ℕ → ℕ → ℕ → ℝ := fun q r₁ r₂ => if h : r₁ ∣ q ∧ r₂ ∣ q then
      ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) * Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1
      else 0 with hE
  have step1 : ∀ q ∈ Icc 1 N, (∑ ξ : DirichletCharacter ℂ q, ∑ ξ' : DirichletCharacter ℂ q,
      G q ξ ξ' * Wf ξ.conductor ξ.primitiveCharacter * Vf ξ'.conductor ξ'.primitiveCharacter) = ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, E q r₁ r₂ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    simp_rw [rem66_group_sum hq1 N hqN _ Vf]
    rw [sum_comm]
    have e2 : ∀ r₂ ∈ Icc 1 N, (∑ χ : DirichletCharacter ℂ q, if h : r₂ ∣ q then
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q χ (changeLevel h ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1
        else 0) = ∑ r₁ ∈ Icc 1 N, E q r₁ r₂ := by
      intro r₂ _
      by_cases h2 : r₂ ∣ q
      · simp only [dif_pos h2]
        have e3 : ∀ χ : DirichletCharacter ℂ q, ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            G q χ (changeLevel h2 ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Vf r₂ ψ₂.1 =
            (∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
              G q χ (changeLevel h2 ψ₂.1) * Vf r₂ ψ₂.1) * Wf χ.conductor χ.primitiveCharacter := by
          intro χ; rw [sum_mul]; refine sum_congr rfl (fun ψ₂ _ => by ring)
        simp_rw [e3]
        rw [rem66_group_sum hq1 N hqN _ Wf]
        refine sum_congr rfl (fun r₁ _ => ?_)
        by_cases h1 : r₁ ∣ q
        · simp only [hE, dif_pos h1, dif_pos (And.intro h1 h2), sum_mul]
          refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => ?_))
          ring
        · simp only [hE, dif_neg h1]
          rw [dif_neg (fun h => h1 h.1)]
      · simp only [dif_neg h2, sum_const_zero]
        refine (sum_eq_zero (fun r₁ _ => ?_)).symm
        simp only [hE]; rw [dif_neg (fun h => h2 h.2)]
    rw [sum_congr rfl e2, sum_comm]
  rw [sum_congr rfl step1, sum_comm]
  rw [sum_congr rfl (fun r₁ _ => sum_comm)]
  -- now Σ_{r₁} Σ_{r₂} Σ_q E q r₁ r₂
  set w : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wf r ψ.1
    with hw
  set v : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Vf r ψ.1
    with hv
  have hbound : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂ ≤ C * ρ * (w r₁ * v r₂) := by
    intro r₁ _ r₂ _
    set K : ℕ → {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive} →
        {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive} → ℝ := fun q ψ₁ ψ₂ =>
      if h : r₁ ∣ q ∧ r₂ ∣ q then G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) else 0
      with hK
    have eq1 : ∑ q ∈ Icc 1 N, E q r₁ r₂ =
        ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
          ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            (∑ q ∈ Icc 1 N, K q ψ₁ ψ₂) * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
      calc ∑ q ∈ Icc 1 N, E q r₁ r₂
          = ∑ q ∈ Icc 1 N, ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := by
            refine sum_congr rfl (fun q _ => ?_)
            by_cases h : r₁ ∣ q ∧ r₂ ∣ q
            · simp only [hE, hK, dif_pos h]
              refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => by ring))
            · simp only [hE, hK, dif_neg h, zero_mul, sum_const_zero]
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) := sum_comm
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
                K q ψ₁ ψ₂ * (Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1) :=
            sum_congr rfl (fun ψ₁ _ => sum_comm)
        _ = _ := by simp only [sum_mul]
    rw [eq1]
    have hw1 : w r₁ * v r₂ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          Wf r₁ ψ₁.1 * Vf r₂ ψ₂.1 := by
      simp only [hw, hv]; rw [sum_mul_sum]
    rw [hw1, mul_sum]
    refine sum_le_sum (fun ψ₁ _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun ψ₂ _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hWf _ _) (hVf _ _))
    have h1 := h55 r₁ r₂ ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 (-(n : ℤ)) (by omega) N
    have hnat : (-(n : ℤ)).natAbs = n := by simp
    rw [hnat] at h1
    exact h1
  calc ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂
      ≤ ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, C * ρ * (w r₁ * v r₂) :=
        sum_le_sum (fun r₁ h1 => sum_le_sum (fun r₂ h2 => hbound r₁ h1 r₂ h2))
    _ = C * ρ * ((∑ r ∈ Icc 1 N, w r) * (∑ r ∈ Icc 1 N, v r)) := by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun r₁ _ => ?_)
        rw [mul_sum]

end PrimeProduct731

namespace PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open Lemma2MVSplit (rem66_cchi rem66_continuous_eC rem66_eC_split rem66_coprime_sum rem66_cs_complex)

open Classical in
/-- P0015 page 362 display 6.4. Integrating the product of two Gauss
transforms and summing reduced residues gives the bilinear character kernel. -/
theorem character_arc_integral731 (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) * (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ (η)) *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
          (q.totient : ℂ) ^ 2) * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
  let A := (range q).filter (fun a => a.Coprime q)
  let E (a : ℕ) := eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q)
  let G (a : ℕ) (ξ ψ : DirichletCharacter ℂ q) :=
    ((ξ * ψ) (a : ZMod q) * E a) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
      (q.totient : ℂ) ^ 2
  have hpt (a : ℕ) (η : ℝ) :
      (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) * (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ (η)) * eC (-(((a : ℝ) / q + η) * n)) =
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
          G a ξ ψ * (f ξ η * g ψ η * eC (-(η * n))) := by
    rw [rem66_eC_split]
    have h (u v : ℂ) : ((1 / (q.totient : ℂ)) * u) * ((1 / (q.totient : ℂ)) * v) =
        (1 / (q.totient : ℂ)) ^ 2 * (u * v) := by ring
    rw [h, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun ψ _ => ?_)
    simp only [G, E, MulChar.mul_apply]
    ring
  have he := rem66_continuous_eC
  have hint (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  have hI (a : ℕ) : (∫ η in (-t)..t, (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) * (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ (η)) *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        G a ξ ψ * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun ξ _ => hint _ (by fun_prop))]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun ψ _ => hint _ (by fun_prop))]
    simp_rw [intervalIntegral.integral_const_mul]
  change (∑ a ∈ A, _) = _
  simp_rw [hI]
  rw [sum_comm]
  refine sum_congr rfl (fun ξ _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun ψ _ => ?_)
  rw [← sum_mul]
  congr 1
  simp only [G, div_eq_mul_inv, ← sum_mul]
  rw [show (∑ a ∈ A, (ξ * ψ) (a : ZMod q) * E a) = rem66_cchi (ξ * ψ) (-(n : ℤ)) from
    rem66_coprime_sum (ξ * ψ) (-(n : ℤ))]

open Classical in
/-- P0015 page 362 display 6.6. Apply Cauchy Schwarz to each entry of
the bilinear character integral. -/
theorem norm_character_arc_integral731 (q n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ))
    (F G : DirichletCharacter ℂ q → ℝ)
    (hF : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖f ξ η‖ ^ 2) ≤ F ξ)
    (hG : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖g ξ η‖ ^ 2) ≤ G ξ) :
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) * (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ (η)) * eC (-(((a : ℝ) / q + η) * n))‖ ≤
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * F ξ * G ψ := by
  rw [character_arc_integral731 q n t f g hf hg]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ξ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have h := rem66_cs_complex (-t) t (by linarith) (f ξ) (g ψ) (hf ξ) (hg ψ) n
  have hK : 0 ≤ ‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.trans (mul_le_mul (hF ξ) (hG ψ)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hF ξ)))) hK

open Lemma2MVSplit (rem66_eC_add rem66_eC_conj rem66_eC_int)
open Lemma3MVSplit (Ttilde)

open Classical in
/-- P0015 page 363 display 6.7 tilde. Orthogonality bounds the
exceptional model energy on an arc of radius at most one half by X. -/
theorem norm_Ttilde_L2_arc731 (β P X : ℝ) (hβ : β ≤ 1) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ η in (-t)..t, ‖Ttilde β P X η‖ ^ 2) ≤ X := by
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  let a (k : ℕ) : ℂ := -(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)
  let f (η : ℝ) := ∑ k ∈ S, a k * eC (η * k)
  have hf (η : ℝ) : Ttilde β P X η = f η := Lemma3MV617Integral.Ttilde_eq β P X η
  have hcont : Continuous f := by
    have he := rem66_continuous_eC
    dsimp [f]
    fun_prop
  have hper : Function.Periodic (fun η => ‖f η‖ ^ 2) 1 := by
    intro η
    have h (k : ℕ) : eC ((η + 1) * k) = eC (η * k) := by
      rw [add_mul, one_mul, rem66_eC_add]
      rw [show eC (k : ℝ) = 1 from by exact_mod_cast rem66_eC_int (k : ℤ), mul_one]
    simp only [f, h]
  have heq (η : ℝ) : ((‖f η‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, a j * starRingEnd ℂ (a k) * eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [f, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
    rw [map_mul, rem66_eC_conj]
    have he : eC (η * j) * eC (-(η * k)) = eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
      rw [← rem66_eC_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have hfull : (∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
    have hcast : ((∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [heq]
      have he := rem66_continuous_eC
      have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume 0 1 :=
        hu.intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hi _ (by fun_prop))]
      refine sum_congr rfl (fun j hj => ?_)
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi _ (by fun_prop))]
      simp_rw [intervalIntegral.integral_const_mul, Lemma3MV617Integral.int01_eC]
      have hdiag (k : ℕ) : ((j : ℤ) - k : ℤ) = 0 ↔ j = k := by omega
      simp only [hdiag, mul_ite, mul_zero, mul_one]
      rw [sum_ite_eq S j]
      simp only [hj, ite_true, Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast hcast
  simp_rw [hf]
  calc
    _ ≤ ∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖f η‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ht'
        (Filter.Eventually.of_forall (fun _ => by positivity)) ((hcont.norm.pow _).intervalIntegrable _ _)
    _ = ∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
        hper.intervalIntegral_add_eq (-1 / 2) 0
    _ = ∑ k ∈ S, ‖a k‖ ^ 2 := hfull
    _ ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ _k ∈ S, (1 : ℝ) := sum_le_sum fun k hk => by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (Lemma3MV617Integral.coef_le β P X hβ k hk) 2
        _ = _ := by simp
    _ ≤ X := Lemma3MV617Integral.card_le P X hX

end PrimeProduct731

namespace PrimeProduct731

open Real Finset MeasureTheory
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (Wchi Wnorm mvW Schi T)
open Lemma3MVSplit (WnormTilde mvWtilde Ttilde)

open Classical in
/-- P0015 page 357 Lemma 4.2 and page 366 first display of section 7.
A uniform bound on short sums controls the norm of the Fourier sum
on each arc. The coefficients are arbitrary complex numbers. -/
theorem gallagher_short_window731 {P X : ℝ} (hX : 16 ≤ X)
    (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (r : ℕ) (hr : 1 ≤ r)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ m ∈ range (⌊X⌋₊ + 1 + ⌊X / (2 * P)⌋₊),
      ‖win a (⌊X⌋₊ + 1) ⌊X / (2 * P)⌋₊ m‖ ≤ M * ((⌊X / (2 * P)⌋₊ : ℝ) + X / P)) :
    Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), a n * eC (η * n)‖ ^ 2) ≤
      10 * Real.pi * Real.sqrt X * M := by
  have hXp : 0 < X := by linarith
  have hPp : 0 < P := by linarith
  have h4P : 4 * P ≤ X := by
    by_cases h : P ≤ 4 <;> nlinarith
  set L : ℕ := ⌊X / (2 * P)⌋₊
  set N : ℕ := ⌊X⌋₊ + 1
  have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hL : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
  have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hXL : X / P ≤ 4 * L := by
    rw [show X / P = 2 * (X / (2 * P)) by field_simp]
    linarith
  have hLX : (L : ℝ) ≤ X := by
    apply hLle.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
    have hf := Nat.floor_le hXp.le
    dsimp [N]
    push_cast
    linarith
  have hnorm (m : ℕ) (hm : m ∈ range (N + L)) : ‖win a N L m‖ ≤ 5 * L * M :=
    (hw m hm).trans (by nlinarith [mul_le_mul_of_nonneg_left hXL hM])
  have hsum : ∑ m ∈ range (N + L), ‖win a N L m‖ ^ 2 ≤
      ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
        sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hnorm m hm) 2
      _ = _ := by simp
  have hradius : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ P / X := div_le_div_of_nonneg_left hPp.le hXp (by nlinarith)
      _ ≤ _ := by
        rw [div_le_div_iff₀ hXp (by positivity)]
        have h := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
        nlinarith
  have hsign : 0 ≤ P / ((r : ℝ) * X) := by positivity
  let f : ℝ → ℝ := fun η => ‖∑ n ∈ range N, a n * eC (η * n)‖ ^ 2
  have hf : Continuous f := by dsimp [f]; unfold eC; fun_prop
  have hf₀ (η : ℝ) : 0 ≤ f η := sq_nonneg _
  have he (n : ℕ) (η : ℝ) : LeanLab.PNTPort.LargeSieve.e (n * η) = eC (η * n) := by
    unfold LeanLab.PNTPort.LargeSieve.e eC
    congr 1
    push_cast
    ring
  have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hL
  simp_rw [he] at hg
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), f η :=
      intervalIntegral.integral_mono_interval (neg_le_neg hradius) (by linarith) hradius
        (Filter.Eventually.of_forall hf₀) (hf.intervalIntegrable _ _)
    _ ≤ (Real.pi / (2 * L)) ^ 2 * (((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2) :=
      hg.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
      field_simp
      ring
    _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
      nlinarith [show 0 ≤ Real.pi ^ 2 * X * M ^ 2 by positivity]

open Classical in
/-- P0015 page 361. Summing the coefficients of display 4.2 against the
Fourier phase gives the ordinary remainder plus the exceptional
correction at the selected character only. -/
theorem selected_short_fourier731 (P X β η : ℝ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (q : ℕ) (ψ : DirichletCharacter ℂ q) :
    (∑ n ∈ range (⌊X⌋₊ + 1), (  if (n) ∈ Ioc ⌊(P)⌋₊ ⌊(X)⌋₊ then
    (if Nat.Prime (n) then (Real.log (n) : ℂ) * (ψ) ((n) : ZMod (q)) else 0) -
    (if (ψ) = 1 then 1 else 0) +
    (if (q) = r ∧ HEq (ψ) (χ) then ((((n) : ℝ) ^ ((β) - 1) : ℝ) : ℂ) else 0)
  else 0) * eC (η * n)) =
      Wchi P X ψ η - if q = r ∧ HEq ψ χ then Ttilde β P X η else 0 := by
  classical
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  have hsub : S ⊆ range (⌊X⌋₊ + 1) :=
    fun n hn => mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  have hset := sum_subset hsub
    (f := fun n => (  if (n) ∈ Ioc ⌊(P)⌋₊ ⌊(X)⌋₊ then
    (if Nat.Prime (n) then (Real.log (n) : ℂ) * (ψ) ((n) : ZMod (q)) else 0) -
    (if (ψ) = 1 then 1 else 0) +
    (if (q) = r ∧ HEq (ψ) (χ) then ((((n) : ℝ) ^ ((β) - 1) : ℝ) : ℂ) else 0)
  else 0) * eC (η * n))
    (fun n _ h => by
      rw [if_neg (show n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ from h), zero_mul])
  rw [← hset]
  have hcut : (∑ n ∈ S, (  if (n) ∈ Ioc ⌊(P)⌋₊ ⌊(X)⌋₊ then
    (if Nat.Prime (n) then (Real.log (n) : ℂ) * (ψ) ((n) : ZMod (q)) else 0) -
    (if (ψ) = 1 then 1 else 0) +
    (if (q) = r ∧ HEq (ψ) (χ) then ((((n) : ℝ) ^ ((β) - 1) : ℝ) : ℂ) else 0)
  else 0) * eC (η * n)) =
      ∑ n ∈ S, ((if Nat.Prime n then (Real.log n : ℂ) * ψ (n : ZMod q) else 0) -
        (if ψ = 1 then 1 else 0) +
        (if q = r ∧ HEq ψ χ then (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0)) * eC (η * n) := by
    apply sum_congr rfl
    intro n hn
    simp only [if_pos (show n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ from hn)]
  rw [hcut]
  by_cases h : q = r ∧ HEq ψ χ
  · simp only [if_pos h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, Ttilde, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, add_mul, ite_mul]
  · simp only [if_neg h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, ite_mul]

open Classical in
/-- P0015 page 366. Summing the Fourier norms of the adjusted coefficients
replaces one primitive character summand by its exceptional norm. -/
theorem selected_remainder_sum731 {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive) {P X β : ℝ} (hP : 0 ≤ P)
    (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
      Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
        ‖∑ n ∈ range (⌊X⌋₊ + 1), (  if (n) ∈ Ioc ⌊(P)⌋₊ ⌊(X)⌋₊ then
    (if Nat.Prime (n) then (Real.log (n) : ℂ) * (ψ.1) ((n) : ZMod (q)) else 0) -
    (if (ψ.1) = 1 then 1 else 0) +
    (if (q) = r ∧ HEq (ψ.1) (χ) then ((((n) : ℝ) ^ ((β) - 1) : ℝ) : ℂ) else 0)
  else 0) * eC (η * n)‖ ^ 2)) =
      mvWtilde β P X χ := by
  classical
  have hrow (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
        Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
          ‖∑ n ∈ range (⌊X⌋₊ + 1), (  if (n) ∈ Ioc ⌊(P)⌋₊ ⌊(X)⌋₊ then
    (if Nat.Prime (n) then (Real.log (n) : ℂ) * (ψ.1) ((n) : ZMod (q)) else 0) -
    (if (ψ.1) = 1 then 1 else 0) +
    (if (q) = r ∧ HEq (ψ.1) (χ) then ((((n) : ℝ) ^ ((β) - 1) : ℝ) : ℂ) else 0)
  else 0) * eC (η * n)‖ ^ 2)) =
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, Wnorm P X ψ.1) +
        if q = r then WnormTilde β P X χ - Wnorm P X χ else 0 := by
    have hq1 := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨by omega⟩
    simp_rw [selected_short_fourier731]
    by_cases h : q = r
    · subst q
      have hu : (∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
          if ψ = ⟨χ, hp⟩ then WnormTilde β P X χ - Wnorm P X χ else 0) =
          WnormTilde β P X χ - Wnorm P X χ := by
        rw [finsum_eq_single _ ⟨χ, hp⟩ (fun ψ hs => by simp [hs])]
        simp
      rw [if_pos rfl, ← hu, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
      apply finsum_congr
      intro ψ
      by_cases hψ : ψ = ⟨χ, hp⟩
      · rcases hψ with rfl
        simp only [true_and, heq_iff_eq, eq_self, ite_true]
        change WnormTilde β P X χ = Wnorm P X χ + (WnormTilde β P X χ - Wnorm P X χ)
        abel
      · have hne : ψ.1 ≠ χ := fun h => hψ (Subtype.ext h)
        simp [hne, hψ, Wnorm]
    · simp [h, Wnorm]
  rw [sum_congr rfl hrow, sum_add_distrib, sum_ite_eq']
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  simp only [hrmem, if_true, mvWtilde, mvW]
  abel

end PrimeProduct731

namespace PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC R1)
open Lemma2MVSplit (T Wchi Wnorm rem66_T_L2 rem66_cchi rem66_expand_62 rem66_tau_principal
  rem66_wchi_primitive rem66_wchi_cont rem66_T_cont rem66_arc_decomp ramanujan mainWeight arcIntegral
  rem66_arcSum rem66_two_P_le rem66_wnorm_mono)
open Lemma3MVSplit (Ttilde WnormTilde mvWtilde)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd arcTt arcTTt)

open Classical in
private theorem induced_eq_iff_sigma {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (ξ : DirichletCharacter ℂ q) :
    (∃ hd : r ∣ q, ξ = changeLevel hd χ) ↔
      (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
  constructor
  · rintro ⟨hd, rfl⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) : s = r →
        changeLevel hs ψ = changeLevel hd χ →
          (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
      rintro rfl he
      rw [changeLevel_injective hd he]
    exact key _ _ _ (by rw [conductor_changeLevel]; exact hp)
      (changeLevel hd χ).changeLevel_primitiveCharacter
  · intro h
    have hs := congrArg Sigma.fst h
    change ξ.conductor = r at hs
    have hd : r ∣ q := hs ▸ ξ.conductor_dvd_level
    refine ⟨hd, ?_⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) :
        (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ →
          changeLevel hs ψ = changeLevel hd χ := by
      simp only [Sigma.mk.inj_iff]
      rintro ⟨rfl, hψ⟩
      rw [eq_of_heq hψ]
    exact ξ.changeLevel_primitiveCharacter.symm.trans (key _ _ _ h)

open Classical in
open Classical in
private theorem continuous_Ttilde_model (β P X : ℝ) : Continuous (Ttilde β P X) := by
  unfold Ttilde eC
  fun_prop

open Classical in
private theorem exceptional_model_quotient {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (β P X : ℝ) (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0) =
      if h : r ∣ q then if ξ = changeLevel h χ then Ttilde β P X η else 0 else 0 := by
  classical
  by_cases h : r ∣ q
  · by_cases hξ : ξ = changeLevel h χ
    · have hsel := (induced_eq_iff_sigma χ hp ξ).mp ⟨h, hξ⟩
      simp [h, hξ, hsel]
    · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
        fun he => let ⟨_, h'⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; hξ h'
      simp [h, hξ, hsel]
  · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
      fun he => let ⟨hrq, _⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; h hrq
    simp [h, hsel]

open Classical in
private theorem principal_model_quotient {q : ℕ} [NeZero q] (P X : ℝ)
    (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) = if ξ = 1 then T P X η else 0 := by
  classical
  by_cases h : ξ = 1
  · simp [h, conductor_one]
  · have hc : ξ.conductor ≠ 1 := fun hc => h (ξ.eq_one_iff_conductor_eq_one.mpr hc)
    simp [h, hc]

open Classical in
private theorem rem66_eC_ramanujan_one {q : ℕ} (n : ℤ) :
    rem66_cchi (1 : DirichletCharacter ℂ q) n = ramanujan q n := by
  rw [← Lemma2MVSplit.rem66_coprime_sum]
  unfold ramanujan
  apply sum_congr rfl
  intro a ha
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2), one_mul]

open Classical in
private theorem quadratic_inv {q : ℕ} (ξ : DirichletCharacter ℂ q) (h : ξ ^ 2 = 1) : ξ⁻¹ = ξ := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using h

open Classical in
private theorem char_model_integral {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (q n : ℕ) (hq : 0 < q) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-(P / (q * X)))..(P / (q * X)),
      (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) * (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) *
        eC (-(((a : ℝ) / q + η) * n))) =
      mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  dsimp only
  set t := P / (q * X)
  have hT := rem66_T_cont P X
  have hE := continuous_Ttilde_model β P X
  have hf (ξ : DirichletCharacter ℂ q) : Continuous (fun η =>
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)) := by
    simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
    apply Continuous.add
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  rw [character_arc_integral731 q n t _ _ hf hf]
  simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
  by_cases hd : r ∣ q
  · let ψ := changeLevel hd χ
    have hψ : ψ ^ 2 = 1 := by dsimp [ψ]; rw [← map_pow, hχ, map_one]
    have hψinv := quadratic_inv ψ hψ
    have hτ : tauInd χ q = rem66_cchi ψ 1 := by
      rw [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hd, hq.ne'⟩)]
      exact (Lemma2MVSplit.rem66_cchi_one_eq_gaussSum ψ).symm
    have hc : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hd, rem66_cchi]
      refine sum_congr rfl (fun a _ => ?_)
      congr 2
      push_cast
      ring
    have hne : ψ ≠ 1 := by
      intro he
      have hh : ψ.conductor = r := (conductor_changeLevel χ hd).trans hp
      rw [he, conductor_one] at hh
      exact hr hh.symm
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t,
          ((if ξ = 1 then T P X η else 0) + (if ξ = ψ then Ttilde β P X η else 0)) *
          ((if ω = 1 then T P X η else 0) + (if ω = ψ then Ttilde β P X η else 0)) * eC (-(η * n))) =
          (if ξ = 1 then (if ω = 1 then arcIntegral P X q n else 0) +
            (if ω = ψ then arcTTt β P X q n else 0) else 0) +
          (if ξ = ψ then (if ω = 1 then arcTTt β P X q n else 0) +
            (if ω = ψ then arcTt β P X q n else 0) else 0) := by
      by_cases hξ : ξ = 1
      · subst ξ
        by_cases hω : ω = 1
        · subst ω
          simp [hne, Ne.symm hne, arcIntegral, t, pow_two]
        · by_cases hw : ω = ψ <;> simp [hω, hw, hne, Ne.symm hne, arcTTt, t]
      · by_cases hξ' : ξ = ψ
        · by_cases hω : ω = 1
          · subst ω
            simp [hξ, hξ', hne, Ne.symm hne, arcTTt, t, mul_comm (Ttilde β P X _)]
          · by_cases hw : ω = ψ <;> simp [hω, hw, hξ, hξ', hne, arcTt, t, pow_two]
        · simp [hξ, hξ']
    simp only [dif_pos hd, show changeLevel hd χ = ψ from rfl]
    simp_rw [J]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [hψinv, one_mul, mul_one, ← pow_two ψ, hψ, rem66_eC_ramanujan_one,
      rem66_tau_principal q hq, mainWeight, excWeight, crossWeight, hτ, hc]
    push_cast
    ring
  · simp only [dif_neg hd, add_zero]
    rw [Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd),
      Lemma3MV617Integral.crossWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd)]
    simp only [mul_zero, zero_mul, add_zero]
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t, (if ξ = 1 then T P X η else 0) *
          (if ω = 1 then T P X η else 0) * eC (-(η * n))) =
          if ξ = 1 then if ω = 1 then arcIntegral P X q n else 0 else 0 := by
      by_cases hξ : ξ = 1 <;> by_cases hω : ω = 1 <;> simp [hξ, hω, arcIntegral, t, pow_two]
    simp_rw [J]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [mul_one, rem66_eC_ramanujan_one, rem66_tau_principal q hq, mainWeight]
    push_cast
    ring


open Classical in
private theorem continuous_exceptional_model {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Continuous ((fun (η : ℝ) =>   if (⟨(s), (ψ)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) η else 0)) := by
  classical

  have := continuous_Ttilde_model β P X
  split_ifs <;> fun_prop

open Classical in
private theorem continuous_principal_model (P X : ℝ) (s : ℕ) :
    Continuous ((fun (η : ℝ) =>   if (s) = 1 then T (P) (X) η else 0)) := by

  have := rem66_T_cont P X
  split_ifs <;> fun_prop

open Classical in
private theorem model_norm_le {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hr : r ≠ 1) {β P X : ℝ} (hβ : β ≤ 1) (hP : 0 ≤ P) (hX : 0 < X)
    (hPX : 2 * P ≤ X) (q : ℕ) (hq : 1 ≤ q) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖(  if (s) = 1 then T (P) (X) (η) else 0) + (  if (⟨(s), (ψ)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)‖ ^ 2) ≤
        (  (if (s) = 1 then Real.sqrt (X) else 0) +
    (if (⟨(s), (ψ)⟩ : Σ qloc : ℕ, DirichletCharacter ℂ qloc) = ⟨r, (χ)⟩ then Real.sqrt (X) else 0)) := by
  classical
  let t := P / (q * X)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hq' hX.le]
  by_cases hsel : (⟨s, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩
  · have hs : s ≠ 1 := fun h => hr ((congrArg Sigma.fst hsel).symm.trans h)
    simpa only [if_pos hsel, if_neg hs, zero_add]
      using Real.sqrt_le_sqrt (norm_Ttilde_L2_arc731 β P X hβ hX.le ht ht')
  · by_cases hs : s = 1
    · simpa only [if_neg hsel, if_pos hs, add_zero]
        using Real.sqrt_le_sqrt (rem66_T_L2 P X q hq hP hX hPX)
    · simp [hsel, hs]

open Classical in
private theorem remainder_norm_le {r q : ℕ} (χ : DirichletCharacter ℂ r)
    {β P X : ℝ} (hP : 0 ≤ P) (hX : 0 < X) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
    (ξ : DirichletCharacter ℂ q) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖Wchi P X ξ η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)‖ ^ 2) ≤
        (  Real.sqrt (∫ η in (-((P) / ((ξ.conductor) * (X))))..((P) / ((ξ.conductor) * (X))),
    ‖Wchi (P) (X) (ξ.primitiveCharacter) η - (  if (⟨((ξ.conductor)), ((ξ.primitiveCharacter))⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, ((χ))⟩ then Ttilde ((β)) ((P)) ((X)) (η) else 0)‖ ^ 2)) := by
  letI : NeZero q := ⟨by omega⟩
  have hξ0 : 0 < ξ.conductor := Nat.pos_of_ne_zero ξ.conductor_ne_zero
  have hξq : ξ.conductor ≤ q := Nat.le_of_dvd (by omega) ξ.conductor_dvd_level
  have hξq' : (ξ.conductor : ℝ) ≤ q := by exact_mod_cast hξq
  have hden : 0 < (ξ.conductor : ℝ) * X := by positivity
  have hradius : P / (q * X) ≤ P / (ξ.conductor * X) :=
    div_le_div_of_nonneg_left hP hden (mul_le_mul_of_nonneg_right hξq' hX.le)
  have hrad₀ : 0 ≤ P / (q * X) := by positivity
  have hcont : Continuous (fun η =>
      ‖Wchi P X ξ.primitiveCharacter η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)‖ ^ 2) :=
    ((rem66_wchi_cont P X _).sub (continuous_exceptional_model _ _ _ _ _ _)).norm.pow _
  apply Real.sqrt_le_sqrt
  simp_rw [rem66_wchi_primitive P X hq hqP ξ]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hradius
    (Filter.Eventually.of_forall (fun _ => by positivity)) (hcont.intervalIntegrable _ _)

open Classical in
private theorem model_norm_sum {r : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {P X : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      (  (if (s) = 1 then Real.sqrt (X) else 0) +
    (if (⟨(s), (ψ.1)⟩ : Σ qloc : ℕ, DirichletCharacter ℂ qloc) = ⟨r, (χ)⟩ then Real.sqrt (X) else 0))) = 2 * Real.sqrt X := by
  simp only [sum_add_distrib]
  have hone : 1 ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hP)⟩
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  have hp' (s : ℕ) : (∑ _ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if s = 1 then Real.sqrt X else 0) = if s = 1 then Real.sqrt X else 0 := by
    by_cases hs : s = 1
    · subst s
      let I := {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive}
      letI : Inhabited I := ⟨⟨1, isPrimitive_one_level_one⟩⟩
      letI : Unique I := Unique.mk' I
      have hc : Fintype.card I = 1 := Fintype.card_unique
      simp [show Fintype.card {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive} = 1 from hc]
    · simp [hs]
  have he' (s : ℕ) : (∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if (⟨s, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ then Real.sqrt X else 0) =
        if s = r then Real.sqrt X else 0 := by
    by_cases hs : s = r
    · subst s
      have hσ (ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) :
          (⟨r, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ ↔ ψ = ⟨χ, hp⟩ := by
        constructor
        · intro he
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
        · rintro rfl
          rfl
      simp_rw [hσ, ite_true]
      simpa only [mem_univ, ite_true] using
        (sum_ite_eq' (b := fun _ => Real.sqrt X) univ (⟨χ, hp⟩ : {ψ // ψ.IsPrimitive}))
    · simp [Sigma.mk.inj_iff, hs]
  rw [sum_congr rfl (fun s _ => hp' s), sum_congr rfl (fun s _ => he' s), sum_ite_eq', sum_ite_eq']
  simp [hone, hrmem, two_mul]

open Classical in
private theorem remainder_norm_sum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {β P X : ℝ} (hP : 0 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      (  Real.sqrt (∫ η in (-((P) / ((s) * (X))))..((P) / ((s) * (X))),
    ‖Wchi (P) (X) (ψ.1) η - (  if (⟨((s)), ((ψ.1))⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, ((χ))⟩ then Ttilde ((β)) ((P)) ((X)) (η) else 0)‖ ^ 2))) = mvWtilde β P X χ := by
  rw [← selected_remainder_sum731 χ hp (β := β) (X := X) hP hr hrP]
  simp_rw [finsum_eq_sum_of_fintype, selected_short_fourier731, Sigma.mk.inj_iff]


open Classical in
private theorem character_arc_add (q a : ℕ) (f g : DirichletCharacter ℂ q → ℝ → ℂ) (η : ℝ) :
    (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * ((f + g)) ξ (η)) = (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ (η)) + (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ (η)) := by
  classical
  simp only [Pi.add_apply, mul_add, sum_add_distrib]

open Classical in
private theorem character_arc_cont (q a : ℕ) (f : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) : Continuous ((fun (η : ℝ) =>   (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ η)) := by
  classical

  fun_prop

open Classical in
private theorem character_arc_pair_sub (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * (((f + g))) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * (((f + g))) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) - (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) =
      (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) := by

  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  let E (η : ℝ) := eC (-(((a : ℝ) / q + η) * n))
  let F := (fun (η : ℝ) =>   (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (f) ξ η)
  let G := (fun (η : ℝ) =>   (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * (g) ξ η)
  have hF : Continuous F := character_arc_cont q a f hf
  have hG : Continuous G := character_arc_cont q a g hg
  have hE : Continuous E := by dsimp [E]; unfold eC; fun_prop
  simp_rw [character_arc_add]
  change (∫ η in (-t)..t, (F η + G η) * (F η + G η) * E η) -
      (∫ η in (-t)..t, F η * F η * E η) = _
  rw [intervalIntegral.integral_congr (fun η _ => show _ =
    (F η * F η * E η + F η * G η * E η + G η * F η * E η) + G η * G η * E η by ring)]
  have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  dsimp [E, F, G]
  abel

open Classical in
private theorem character_arc_prime_model {r q : ℕ} (χ : DirichletCharacter ℂ r) (β P X : ℝ)
    (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ) (ha : a.Coprime q) (η : ℝ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * ((f + g)) ξ (η)) = Sp P X ((a : ℝ) / q + η) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  dsimp only
  have hf (ξ : DirichletCharacter ℂ q) :
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0) +
        (Wchi P X ξ η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)) =
          (if ξ = 1 then T P X η else 0) + Wchi P X ξ η := by
    rw [← principal_model_quotient]
    abel
  rw [rem66_expand_62 P X q hq hqP a ha η, finsum_eq_sum_of_fintype]
  simp_rw [Pi.add_apply, hf, mul_add, sum_add_distrib]
  have h0 : (∑ ξ : DirichletCharacter ℂ q,
      ξ (a : ZMod q) * rem66_cchi ξ⁻¹ 1 * (if ξ = 1 then T P X η else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * T P X η := by
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr ha), one_mul, rem66_tau_principal q hq]
  rw [h0]
  ring

open Classical in
private theorem remainder_arc_pointwise {r q : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (n : ℕ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    let t := P / (q * X)
    rem66_arcSum P X q n - (mainWeight q n * arcIntegral P X q n +
      excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n) =
      (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) := by
  intro f g t
  have hcF (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
    (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
  have hcG (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
    (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
  have hmodel : (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) = _ :=
    char_model_integral χ hp hχ hr β P X q n hq
  have hsum : (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * (((f + g))) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * (((f + g))) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) = rem66_arcSum P X q n := by
    unfold rem66_arcSum
    refine sum_congr rfl (fun a ha => ?_)
    refine intervalIntegral.integral_congr (fun η _ => ?_)
    rw [show (  (1 / ((q).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ (q),
    ξ ((a) : ZMod (q)) * rem66_cchi ξ⁻¹ 1 * ((f + g)) ξ (η)) = Sp P X ((a : ℝ) / q + η) from
      character_arc_prime_model χ β P X hq hqP a (mem_filter.mp ha).2 η, pow_two]
  rw [← hsum, ← hmodel]
  exact character_arc_pair_sub q n t f g hcF hcG


set_option maxHeartbeats 700000 in
open Classical in
/-- P0015 pages 361 to 364, display 6.8 with the exceptional polynomial.
Separate the two model polynomials, apply Cauchy Schwarz on each arc
and group the two remainder characters using Lemma 5.5. -/
theorem mv_64_tilde_remainder_proved731 (h55 : type_of% @Lemma2MVSplit.rem66_lemma55) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖R1 (X ^ θ) X (n : ℤ) - ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊,
            (mainWeight q n * arcIntegral (X ^ θ) X q n +
              excWeight χ q n * arcTt β (X ^ θ) X q n +
              2 * crossWeight χ q n * arcTTt β (X ^ θ) X q n)‖ ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)  := by
  classical
  obtain ⟨C, hC, hgroup⟩ := weighted_character_group_bound731 h55
  refine fun _ _ => ⟨4 * C, by positivity, ?_⟩
  intro θ hθ hθ₁
  let δ := θ / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 / 100 := by dsimp [δ]; linarith
  have hθδ : 6 * δ = θ := by dsimp [δ]; ring
  obtain ⟨XA, hA⟩ := rem66_arc_decomp δ hδ hδ₁
  rw [hθδ] at hA
  refine ⟨(max XA 4) ^ θ, ?_⟩
  intro X hX hPX₀ r hr hrne hrP _ hrz χ β hp hχ _ _ hβ _ n hn _
  letI : NeZero r := hrz
  have hXB : max XA 4 ≤ X := by
    by_contra! h
    exact not_lt.mpr hPX₀ (Real.rpow_lt_rpow hX.le h hθ)
  have hXA := (le_max_left XA 4).trans hXB
  have hX4 := (le_max_right XA 4).trans hXB
  set P := X ^ θ
  have hP₁ : 1 ≤ P := Real.one_le_rpow (by linarith) hθ.le
  have hP : 0 ≤ P := zero_le_one.trans hP₁
  have hPX : 2 * P ≤ X := by
    have h := rem66_two_P_le δ X hδ hδ₁ hX4
    rwa [hθδ] at h
  set S := Icc 1 ⌊P⌋₊
  set W := mvWtilde β P X χ
  let ρ := (n : ℝ) / (n.totient : ℝ)
  let M := (fun (s : ℕ) (ψ : DirichletCharacter ℂ s) =>   (if s = 1 then Real.sqrt (X) else 0) +
    (if (⟨s, ψ⟩ : Σ qloc : ℕ, DirichletCharacter ℂ qloc) = ⟨r, (χ)⟩ then Real.sqrt (X) else 0))
  let H := (fun (s : ℕ) (ψ : DirichletCharacter ℂ s) =>   Real.sqrt (∫ η in (-((P) / (s * (X))))..((P) / (s * (X))),
    ‖Wchi (P) (X) ψ η - (  if (⟨(s), (ψ)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, ((χ))⟩ then Ttilde ((β)) ((P)) ((X)) (η) else 0)‖ ^ 2))
  have hM (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ M s ψ := by
    dsimp [M]
    split_ifs <;> positivity
  have hH (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ H s ψ := Real.sqrt_nonneg _
  have hMsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, M s ψ.1) =
      2 * Real.sqrt X := model_norm_sum χ hp hP₁ hr hrP
  have hHsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, H s ψ.1) = W :=
    remainder_norm_sum χ hp hP hr hrP
  let K (q : ℕ) (F G : (s : ℕ) → DirichletCharacter ℂ s → ℝ) :=
    ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
      (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2) * F ξ.conductor ξ.primitiveCharacter * G ψ.conductor ψ.primitiveCharacter
  let A (q : ℕ) := mainWeight q n * arcIntegral P X q n +
    excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n
  have hterm (q : ℕ) (hq : q ∈ S) : ‖rem66_arcSum P X q n - A q‖ ≤ K q M H + K q H M + K q H H := by
    have hq1 := (mem_Icc.mp hq).1
    have hqP := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP)
    set t := P / (q * X)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let f (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      (  if (ξ.conductor) = 1 then T (P) (X) (η) else 0) + (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    let g (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      Wchi P X ξ η - (  if (⟨(ξ.conductor), (ξ.primitiveCharacter)⟩ : Σ sloc : ℕ, DirichletCharacter ℂ sloc) = ⟨r, (χ)⟩ then Ttilde (β) (P) (X) (η) else 0)
    have hf (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
      (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
    have hg (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
      (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
    have hF (ξ : DirichletCharacter ℂ q) := model_norm_le χ hrne hβ.le hP hX hPX q hq1
      ξ.conductor ξ.primitiveCharacter
    have hG (ξ : DirichletCharacter ℂ q) := remainder_norm_le χ (β := β) hP hX hq1 hqP ξ
    have heq : rem66_arcSum P X q n - A q =
        (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((f)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) + (  ∑ a ∈ (range (q)).filter (fun a => a.Coprime (q)), ∫ η in (-(t))..(t),
    (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * (  (1 / (((q)).totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ ((q)),
    ξ ((a) : ZMod ((q))) * rem66_cchi ξ⁻¹ 1 * ((g)) ξ (η)) * eC (-(((a : ℝ) / (q) + η) * (n)))) :=
      remainder_arc_pointwise χ hp hχ hrne β P X hq1 hqP n
    rw [heq]
    exact norm_add₃_le.trans (add_le_add (add_le_add
      (norm_character_arc_integral731 q n ht f g hf hg _ _ hF hG)
      (norm_character_arc_integral731 q n ht g f hg hf _ _ hG hF))
      (norm_character_arc_integral731 q n ht g g hg hg _ _ hG hG))
  have h1 := hgroup ⌊P⌋₊ n hn M H hM hH
  have h2 := hgroup ⌊P⌋₊ n hn H M hH hM
  have h3 := hgroup ⌊P⌋₊ n hn H H hH hH
  rw [hMsum, hHsum] at h1 h2
  rw [hHsum] at h3
  change ‖R1 P X (n : ℤ) - ∑ q ∈ S, A q‖ ≤ 4 * C * ρ * (W * Real.sqrt X + W ^ 2)
  rw [hA X hXA n, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, sum_add_distrib]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have h := mul_nonneg (mul_nonneg hC.le hρ) (sq_nonneg W)
  nlinarith only [h]

end PrimeProduct731

/-! ### Leaves -/

/-- LEAF: P0015 displays (6.1) to (6.9) with the exceptional additions (6.2̃), (6.4̃), (6.6̃) and
(6.7̃), pages 361 to 364, class HARD. For `α ∈ 𝔐(q,a)` expand `S(α)` by characters, (6.1), with
`S(χ̃χ₀,η) = T̃(η) + W(χ̃χ₀,η)`, page 361; square and integrate over the arcs of modulus `q`, (6.4)
augmented by (6.4̃). The main terms are `μ(q)² φ(q)⁻² c_q(-n) ∫T²e`, `τ(χ̃χ₀)² φ(q)⁻² c_q(-n) ∫T̃²e`
and `2μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻² ∫T T̃ e`; all terms with a factor `W(χ,η)` are bounded by
Cauchy Schwarz with (6.7) and (6.7̃), (6.6) and (6.6̃), and Lemma 5.5, giving (6.8) with the `W`
of the exceptional case, the lab's `mvWtilde`. The integrals over arcs are not yet evaluated. -/
theorem mv_64_tilde_remainder : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖R1 (X ^ θ) X (n : ℤ) - ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊,
            (mainWeight q n * arcIntegral (X ^ θ) X q n +
              excWeight χ q n * arcTt β (X ^ θ) X q n +
              2 * crossWeight χ q n * arcTTt β (X ^ θ) X q n)‖ ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) := by
  exact PrimeProduct731.mv_64_tilde_remainder_proved731 Lemma2MVSplit.lemma55_split

/-- LEAF: P0015 display (6.1̃0), page 364, first integral, class MEDIUM. By partial summation
`T̃(η) ≪ ‖η‖⁻¹`, since the coefficients `n^{β̃-1}` lie in `(0,1]` and decrease for `β̃ ≤ 1`; so
`∫_{1/qQ}^{1/2} |T̃|² ≪ qQ` and the arc integral of `T̃² e(-nη)` is `Ĩ(n) + O(qQ)`, `qQ = qX/P`. -/
theorem mv_610_tilde_sq : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTt β (X ^ θ) X q n - ItildeInt β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  let f : ℝ → ℂ := fun η => Ttilde β P X η ^ 2 * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hT := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_pow, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh]
    exact pow_le_pow_left₀ (norm_nonneg _) hT 2
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- LEAF: P0015 display (6.1̃0), page 364, second integral, class MEDIUM. With `T(η) ≪ ‖η‖⁻¹` and
`T̃(η) ≪ ‖η‖⁻¹`, `∫_{1/qQ}^{1/2} |T T̃| ≪ qQ`, so the arc integral of `T T̃ e(-nη)` is
`J̃(n) + O(qQ)`. -/
theorem mv_610_tilde_cross : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTTt β (X ^ θ) X q n - Jtilde β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  have hpT : Function.Periodic (T P X) 1 := by
    intro η
    unfold T
    apply Finset.sum_congr rfl
    intro k hk
    exact_mod_cast he (k : ℤ) η
  let f : ℝ → ℂ := fun η => T P X η * Ttilde β P X η * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, T, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpT η, hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hTt := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have hAB : ⌊P⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor (by linarith)
    have hT : ‖T P X η‖ ≤ 1 / (2 * |η|) :=
      Lemma2MV.arc611_T_bound ⌊P⌋₊ ⌊X⌋₊ hAB η h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_mul, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh, pow_two]
    exact mul_le_mul hT hTt (norm_nonneg _) (by positivity)
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- PROVED, formerly a LEAF of class EASY: P0015 display (6.18), page 364. "As in (6.7)": by
orthogonality `∫_0^1 T̃² e(-nη) = Σ_{k+l=n} k^{β̃-1} l^{β̃-1}` and
`∫_0^1 T T̃ e(-nη) = -Σ_{k+l=n} l^{β̃-1}`, sums over `P < k, l ≤ X`, with at most `X` terms of
size at most one, for `β̃ ≤ 1`. -/
theorem mv_618_tilde : ∀ β P X : ℝ, β ≤ 1 → 0 ≤ X → ∀ n : ℕ,
    ‖ItildeInt β P X n‖ ≤ X ∧ ‖Jtilde β P X n‖ ≤ X := by
  intro β P X hβ hX n
  constructor
  · unfold ItildeInt
    simp_rw [sq, Ttilde_eq]
    exact (norm_int01_prod_le _ _ _ _ n (coef_le β P X hβ) (coef_le β P X hβ)).trans
      (card_le P X hX)
  · unfold Jtilde
    simp_rw [Ttilde_eq, T_eq]
    exact (norm_int01_prod_le _ _ _ _ n (fun k _ => by simp) (coef_le β P X hβ)).trans
      (card_le P X hX)

/-- LEAF: the termwise bound used in P0015 display (6.19) and in the display after it, page 365,
class MEDIUM. For `r̃ ∣ q`: `|τ(χ̃χ₀)|² ≤ r̃` by Lemma 5.2, `|c_q(-n)| ≤ φ(q) φ(q/(q,n))⁻¹` by
(5.2), and for squarefree `q` the same bound times `r̃^{1/2}` for `c_{χ̃χ₀}(-n)`; MV "treat these
as in (6.13)". -/
theorem mv_619_weights : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ q n : ℕ, 1 ≤ q → r ∣ q → 1 ≤ n →
        ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤
          C * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro r hr χ hχ hχ2 q n hq hrq hn
  letI : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩)]
    exact
      Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hram : ‖ramanujan q (-(n : ℤ))‖ ≤
      (q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient := by
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq0]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.gcd_natCast_natCast,
      Nat.gcd_comm] using LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q n hq0
  have hc : ‖ramanujanInd χ q n‖ ≤
      Real.sqrt r * ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by
    have heq : ramanujanInd χ q n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hrq]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 q (DirichletCharacter.changeLevel hrq χ) hq (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hg : Nat.gcd q n = Int.gcd (n : ℤ) q := by
      simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
    rw [hg] at hb
    exact hb.trans (by split_ifs; exact le_rfl; positivity)
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hroot : ‖tauInd χ q‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ),
      norm_nonneg (tauInd χ q)]
  have hE : ‖excWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    calc _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by gcongr
      _ = _ := by field_simp
  have hK : ‖crossWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ 1 * (Real.sqrt r *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient)) * Real.sqrt r /
          (q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by
        rw [one_mul]
        have hs := Real.sq_sqrt (Nat.cast_nonneg r)
        field_simp
        simp_all only [Real.sq_sqrt]
  calc _ ≤ (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) +
        (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := add_le_add hE hK
    _ = _ := by ring

/-! ### Transplanted helpers from the SPLIT_near_zero_*728 cluster (private; proofs copied
verbatim from those modules, names prefixed `t728_`; all their other dependencies already lie
in this file's import closure). -/

/-- LEAF. P0015 page 365 displays 6.16 tilde and 6.20. Class MEDIUM.
Both exceptional LeanLab.Perelli1996.Series320.coefficient series are absolutely convergent at every
positive integer frequency. This does not identify their Euler products. -/
private theorem t728_summable_exc_cross (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hχ2 : χ ^ 2 = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) := by
  classical
  let w : ℕ → ℝ := fun q => 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient)
  obtain ⟨K, hK, htail⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  have hw : Summable w := by
    apply summable_of_sum_le (fun q => by dsimp [w]; positivity)
      (c := K / (1 / 2) * ((n : ℝ) * n.divisors.card / n.totient))
    intro s
    have he : (∑ q ∈ s, w q) = ∑ q ∈ s.filter (fun q => 0 < q), w q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hq0 : q = 0 := by simp only [mem_filter, hq, true_and] at hnot; omega
      simp [hq0, w]
    rw [he]
    exact LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (1 / 2) K
      (by norm_num) htail _ (by
        intro q hq
        have hp := (mem_filter.mp hq).2
        refine ⟨hp, ?_⟩
        have : (1 : ℝ) ≤ q := by exact_mod_cast hp
        linarith)
  obtain ⟨C, hC, hweight⟩ := mv_619_weights
  have hb (q : ℕ) : ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤ C * r * w q := by
    by_cases hq : q = 0
    · subst q
      simp [excWeight_of_tau χ n (tauInd_zero χ), crossWeight_of_tau χ n (tauInd_zero χ), w]
    by_cases hrq : r ∣ q
    · have h := hweight r inferInstance χ hχ hχ2 q n (by omega) hrq hn
      simpa [w, Int.gcd_natCast_natCast, Nat.gcd_comm, mul_assoc] using h
    · rw [excWeight_of_tau χ n (tauInd_of_not_dvd χ hrq),
        crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq), norm_zero, zero_add]
      dsimp [w]
      positivity
  have hmajor := hw.mul_left (C * (r : ℝ))
  constructor
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hb q))
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hb q))


/-- LEAF. P0015 page 358 Lemma 5.1. Class EASY.
The Gauss square of a primitive quadratic character is chi of minus one
 times its conductor. -/
private theorem t728_primitive_gauss_square (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 = χ (-1) * (r : ℂ) := by
  have hi : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  simpa only [hi, pow_two] using
    LeanLab.RieselVaughan1983.GaussImprim.gauss_mul_inv_gauss hχ


/-- LEAF. P0015 page 358 Lemma 5.2 and page 365 display 6.16 tilde. Class EASY.
Squaring the induced Gauss formula separates the quotient Mobius factor,
the quotient character value and the primitive quadratic Gauss square. -/
private theorem t728_induced_gauss_square (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 *
      χ ((q / r : ℕ) : ZMod r) ^ 2 * (χ (-1) * (r : ℂ)) := by
  letI : NeZero q := ⟨by omega⟩
  have h := Lemma2MVSplit.mv_lemma52 r q χ hrq hq hχ
  rw [Lemma2MVSplit.rem66_cchi_one_eq_gaussSum,
    Lemma2MVSplit.rem66_cchi_one_eq_gaussSum] at h
  unfold tauInd
  rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩), h,
    mul_pow, mul_pow, t728_primitive_gauss_square r χ hχ hsq]


/-- LEAF. P0015 page 358 Lemmas 5.1 and 5.2. Class EASY.
For a quadratic character the quotient character square is exactly the
coprimality indicator. -/
private theorem t728_induced_gauss_square_coprime (r q : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (hrq : r ∣ q) (hq : 1 ≤ q) :
    tauInd χ q ^ 2 = if Nat.Coprime (q / r) r then
      ((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ) ^ 2 * (χ (-1) * (r : ℂ)) else 0 := by
  rw [t728_induced_gauss_square r q χ hχ hsq hrq hq]
  by_cases hc : Nat.Coprime (q / r) r
  · rw [if_pos hc]
    have hu : IsUnit ((q / r : ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hc
    have hs : χ ((q / r : ℕ) : ZMod r) ^ 2 = 1 := by
      rw [← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply hu]
    rw [hs, mul_one]
  · rw [if_neg hc]
    have hz : χ ((q / r : ℕ) : ZMod r) = 0 :=
      MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime _ _).mp hu))
    simp [hz]


/-- LEAF. P0015 page 358 display 5.2 and page 365 display 6.16 tilde. Class EASY.
The signed ordinary Ramanujan sum has the existing natural frequency value. -/
private theorem t728_ramanujan_neg_nat (q n : ℕ) (hq : 1 ≤ q) :
    ramanujan q (-(n : ℤ)) = LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
  have heq (m : ℤ) : ramanujan q m =
      LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply Finset.sum_congr rfl
    intro a _
    unfold U1539.eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ (by omega)]
  simp


/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
At a multiple r k the exceptional LeanLab.Perelli1996.Series320.coefficient is its conductor LeanLab.Perelli1996.Series320.coefficient
times the ordinary LeanLab.Perelli1996.Series320.coefficient at k when k is coprime to r, and zero otherwise. -/
private theorem t728_exc_coefficient_multiple (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n k : ℕ) :
    excWeight χ (r * k) n =
      (χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2) *
        (if Nat.Coprime k r then LeanLab.Perelli1996.Series320.coefficient n k else 0) := by
  classical
  have hr : 1 ≤ r := NeZero.pos r
  by_cases hk : k = 0
  · subst k
    simp [excWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  have hdiv : r ∣ r * k := dvd_mul_right r k
  have ht := t728_induced_gauss_square_coprime r (r * k) χ hχ hsq hdiv hrk
  rw [Nat.mul_div_cancel_left _ (NeZero.pos r)] at ht
  by_cases hc : Nat.Coprime k r
  · rw [if_pos hc] at ht ⊢
    rw [excWeight, ht, Nat.totient_mul hc.symm,
      t728_ramanujan_neg_nat (r * k) n hrk,
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum_mul r k n (by omega) (by omega) hc.symm,
      t728_ramanujan_neg_nat r n hr]
    unfold LeanLab.Perelli1996.Series320.coefficient
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
    ring
  · rw [if_neg hc] at ht ⊢
    simp [excWeight, ht]


/-- LEAF. P0015 page 365 display 6.16 tilde. Class MEDIUM.
Removing all moduli sharing a prime with r removes precisely those prime
factors from the absolutely convergent ordinary Ramanujan series. -/
private theorem t728_coprime_coefficient_euler (r n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => if Nat.Coprime k r then LeanLab.Perelli1996.Series320.coefficient n k else 0)
      (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun k => if Nat.Coprime k r then LeanLab.Perelli1996.Series320.coefficient n k else 0
  have hf0 : f 0 = 0 := by simp [f, LeanLab.Perelli1996.Series320.coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, LeanLab.Perelli1996.Series320.coefficient_one]
  have hfm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    dsimp only [f]
    by_cases h : Nat.Coprime (a * b) r
    · obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp h
      rw [if_pos h, if_pos ha, if_pos hb]
      exact LeanLab.Perelli1996.Series320.coefficient_mul n a b hab
    · rw [if_neg h]
      by_cases ha : Nat.Coprime a r
      · have hb : ¬ Nat.Coprime b r := fun hb => h (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
        rw [if_pos ha, if_neg hb, mul_zero]
      · rw [if_neg ha, zero_mul]
  have hfs : Summable (fun k => ‖f k‖) :=
    (LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)).of_nonneg_of_le (fun k => norm_nonneg _) (by
      intro k
      dsimp [f]
      split_ifs <;> simp)
  have heuler := EulerProduct.eulerProduct_tprod (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) =
      ((if p.1 ∣ r then 1 else DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) := by
    have hzero (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hcoef : LeanLab.Perelli1996.Series320.coefficient n (p.1 ^ e) = 0 := by
        apply LeanLab.Perelli1996.Series320.coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hcoef]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
    by_cases hp : p.1 ∣ r
    · have hc : ¬ Nat.Coprime p.1 r := fun h => (p.2.coprime_iff_not_dvd.mp h) hp
      simp [f, hp, hc]
    · have hc : Nat.Coprime p.1 r := p.2.coprime_iff_not_dvd.mpr hp
      change (1 + if Nat.Coprime p.1 r then LeanLab.Perelli1996.Series320.coefficient n p.1 else 0) = _
      rw [if_pos hc, if_neg hp]
      rw [LeanLab.Perelli1996.Series320.coefficient_prime n p.1 p.2]
      congr 1
      simp only [LeanLab.Perelli1996.singF, DQDisplay21P0082.singFactor]
      norm_cast
  have hprod : (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ∏' p : Nat.Primes, ((if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1 : ℝ) : ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.map_tprod _ (g := Complex.ofRealHom)
  have heq : (∑' k, f k) = (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) := by
    rw [← heuler, hprod]
    exact tprod_congr hfactor
  exact heq ▸ hfs.of_norm.hasSum


/-- LEAF. P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
Class MEDIUM. The conductor factor and the coprime ordinary Euler product
give the full absolutely convergent exceptional singular series. -/
private theorem t728_exceptional_series (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
  classical
  refine ⟨(t728_summable_exc_cross r χ hχ hsq n hn).1, ?_⟩
  let c : ℂ := χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2
  have hOrd := t728_coprime_coefficient_euler r n hn
  have hS : HasSum ((fun q : ℕ => excWeight χ q n) ∘ fun k : ℕ => r * k)
      (c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ)) := by
    convert hOrd.mul_left c using 1
    funext k
    exact t728_exc_coefficient_multiple r χ hχ hsq n k
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), excWeight χ q n = 0 := by
    intro q hq
    apply excWeight_of_tau χ n
    apply tauInd_of_not_dvd χ
    rintro ⟨k, hk⟩
    exact hq ⟨k, hk.symm⟩
  rw [hinj.hasSum_iff hsupp] at hS
  have hreal : (((χ (-1)).re : ℝ) : ℂ) = χ (-1) := by
    have hQ := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
    rcases hQ (-1) with h | h | h <;> simp [h]
  have hphi : (r.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  have hg : Nat.gcd r n = Int.gcd (n : ℤ) r := by
    simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
  have hc : c = (((χ (-1)).re * (ArithmeticFunction.moebius (r / Int.gcd (n : ℤ) r) : ℝ) *
      ((r : ℝ) / ((r.totient : ℝ) * (r / Int.gcd (n : ℤ) r).totient)) : ℝ) : ℂ) := by
    dsimp [c]
    rw [t728_ramanujan_neg_nat r n (NeZero.pos r),
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula r n (NeZero.pos r), hg]
    push_cast
    rw [hreal]
    field_simp [hphi]
  have hvalue : c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
      DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
    rw [hc]
    unfold twistedSing
    push_cast
    rfl
  exact hvalue ▸ hS


/-- LEAF. P0015 page 365 display 6.20, from Lemma 5.4 on pages 358 and 359.
Class MEDIUM. At a frequency not coprime to the primitive conductor,
every mixed LeanLab.Perelli1996.Series320.coefficient vanishes. -/
private theorem t728_cross_coefficient_zero (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : ¬ Nat.Coprime n r) (q : ℕ) :
    crossWeight χ q n = 0 := by
  classical
  by_cases hq : q = 0
  · subst q
    exact crossWeight_of_tau χ n (tauInd_zero χ)
  by_cases hrq : r ∣ q
  swap
  · exact crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq)
  by_cases hμ : (ArithmeticFunction.moebius q : ℤ) = 0
  · simp [crossWeight, hμ]
  have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hcop : Nat.Coprime (q / Nat.gcd q n) n :=
    Nat.coprime_div_gcd_of_squarefree hsq (by omega)
  have hnd : ¬ r ∣ q / Nat.gcd q n := by
    intro hdiv
    exact hcn (Nat.Coprime.coprime_dvd_left hdiv hcop).symm
  letI : NeZero q := ⟨hq⟩
  have hcond : (DirichletCharacter.changeLevel hrq χ).conductor = r := by
    rw [DirichletCharacter.conductor_changeLevel, hχ]
  have hz := Lemma2MVSplit.mv_lemma54_case1 q (DirichletCharacter.changeLevel hrq χ)
    (by omega) (-(n : ℤ)) (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
  have heq : ramanujanInd χ q n =
      Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
    rw [ramanujanInd, dif_pos hrq]
    unfold Lemma2MVSplit.rem66_cchi
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    push_cast
    ring
  rw [← heq] at hz
  simp [crossWeight, hz]


/-- LEAF. P0015 page 365 display 6.20 and page 358 Lemma 5.4. Class MEDIUM.
At frequencies coprime to the primitive conductor, each mixed LeanLab.Perelli1996.Series320.coefficient
at r k is bounded by r over phi r squared times the absolute ordinary LeanLab.Perelli1996.Series320.coefficient at k. -/
private theorem t728_cross_coefficient_norm (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : Nat.Coprime n r) (k : ℕ) :
    ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [crossWeight_of_tau χ n (tauInd_zero χ), LeanLab.Perelli1996.Series320.coefficient_zero]
  have hr : 1 ≤ r := NeZero.pos r
  have hk1 : 1 ≤ k := by omega
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk1
  letI : NeZero (r * k) := ⟨by omega⟩
  by_cases hμ : (ArithmeticFunction.moebius (r * k) : ℤ) = 0
  · rw [crossWeight, hμ, Int.cast_zero, zero_mul, zero_mul, zero_div, norm_zero]
    positivity
  have hsq : Squarefree (r * k) := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hkr : Nat.Coprime k r := (Nat.coprime_of_squarefree_mul hsq).symm
  have hksq : Squarefree k := hsq.squarefree_of_dvd (dvd_mul_left k r)
  have hkgmul : (k / Nat.gcd k n) * Nat.gcd k n = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hkg1 : 1 ≤ k / Nat.gcd k n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at hkgmul
    exact hk hkgmul.symm)
  have hkgSq : Squarefree (k / Nat.gcd k n) :=
    hksq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφg : (0 : ℝ) < (k / Nat.gcd k n).totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcoef : ‖LeanLab.Perelli1996.Series320.coefficient n k‖ =
      1 / ((k.totient : ℝ) * (k / Nat.gcd k n).totient) := by
    have hμk : ((ArithmeticFunction.moebius k : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hksq
    have hμg : ‖((ArithmeticFunction.moebius (k / Nat.gcd k n) : ℤ) : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hkgSq
    rw [LeanLab.Perelli1996.Series320.coefficient, hμk,
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula k n (by omega)]
    simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, hμg]
    field_simp [ne_of_gt hφk, ne_of_gt hφg]
  have hq1 := Lemma2MVSplit.mv_p360_q1 r k n hkr
  simp only [hcn.symm.gcd_eq_one, Nat.div_one] at hq1
  have hc : ‖ramanujanInd χ (r * k) n‖ ≤
      Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) := by
    have heq : ramanujanInd χ (r * k) n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos (dvd_mul_right r k)]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 (r * k)
      (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) hrk (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hb' : ‖Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel (dvd_mul_right r k) χ) (-(n : ℤ))‖ ≤
        Real.sqrt r * (((r * k).totient : ℝ) / ((r * k) / Nat.gcd (r * k) n).totient) :=
      hb.trans (by split_ifs; exact le_rfl; positivity)
    rw [hq1.1, Nat.totient_mul hq1.2, Nat.totient_mul hkr.symm] at hb'
    push_cast at hb'
    have he : ((r.totient : ℝ) * k.totient) / ((r.totient : ℝ) * (k / Nat.gcd k n).totient) =
        (k.totient : ℝ) / (k / Nat.gcd k n).totient := by field_simp [ne_of_gt hφr]
    rwa [he] at hb'
  have hτsq : ‖tauInd χ (r * k)‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ r * k ∧ r * k ≠ 0 from ⟨dvd_mul_right r k, by omega⟩)]
    exact Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ (dvd_mul_right r k)
  have hτ : ‖tauInd χ (r * k)‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ), norm_nonneg (tauInd χ (r * k))]
  have hμle : ‖((ArithmeticFunction.moebius (r * k) : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r * k)
  rw [hcoef, crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ 1 * (Real.sqrt r * ((k.totient : ℝ) / (k / Nat.gcd k n).totient)) * Real.sqrt r /
        ((r * k).totient : ℝ) ^ 2 := by gcongr
    _ = Real.sqrt r ^ 2 * ((k.totient : ℝ) / (k / Nat.gcd k n).totient) /
        (((r.totient : ℝ) * k.totient) ^ 2) := by rw [Nat.totient_mul hkr.symm]; push_cast; ring
    _ = _ := by
      rw [Real.sq_sqrt (Nat.cast_nonneg r)]
      field_simp [ne_of_gt hφr, ne_of_gt hφk, ne_of_gt hφg]


/-- LEAF. P0015 page 360 Lemma 5.5 and page 365 display 6.20. Class MEDIUM.
The sum of the absolute ordinary Ramanujan coefficients is at most an
absolute constant times n divided by phi n, uniformly for positive n. -/
private theorem t728_absolute_ramanujan_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∑' q : ℕ, ‖LeanLab.Perelli1996.Series320.coefficient n q‖) ≤ C * ((n : ℝ) / n.totient) := by
  classical
  let a : Nat.Primes → ℝ := fun p => 1 / ((p.1 : ℝ) - 1) ^ 2
  have ha : Summable a := by
    have hs : Summable (fun p : Nat.Primes => 1 / (p.1 : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective
    refine (hs.mul_left 4).of_nonneg_of_le (fun p => by dsimp [a]; positivity) (fun p => ?_)
    have hp : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    dsimp [a]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA : Multipliable (fun p => 1 + a p) := Real.multipliable_one_add_of_summable ha
  let A : ℝ := ∏' p : Nat.Primes, (1 + a p)
  refine ⟨|A| + 1, by positivity, fun n hn => ?_⟩
  let f : ℕ → ℝ := fun q => ‖LeanLab.Perelli1996.Series320.coefficient n q‖
  have hf0 : f 0 = 0 := by simp [f, LeanLab.Perelli1996.Series320.coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, LeanLab.Perelli1996.Series320.coefficient_one]
  have hfm : ∀ {q k : ℕ}, Nat.Coprime q k → f (q * k) = f q * f k := by
    intro q k hqk
    simp only [f, LeanLab.Perelli1996.Series320.coefficient_mul n q k hqk, norm_mul]
  have hfs : Summable (fun q => ‖f q‖) := by
    simpa only [f, norm_norm] using LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  have heuler := EulerProduct.eulerProduct_hasProd (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = 1 + f p.1 := by
    have hz (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hc : LeanLab.Perelli1996.Series320.coefficient n (p.1 ^ e) = 0 := by
        apply LeanLab.Perelli1996.Series320.coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hc]
    rw [tsum_eq_sum hz, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
  have hF : HasProd (fun p : Nat.Primes => 1 + f p.1) (∑' q, f q) := by
    convert heuler using 1
    funext p
    exact (hfactor p).symm
  let b : Nat.Primes → ℝ := fun p => if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1
  let s : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime
  have hout (p : Nat.Primes) (hp : p ∉ s) : ¬ p.1 ∣ n := by
    intro hd
    apply hp
    exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩)
  have hB : Multipliable b := multipliable_of_ne_finset_one (s := s) (fun p hp => by simp [b, hout p hp])
  have hbp : (∏' p : Nat.Primes, b p) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [tprod_eq_prod (s := s) (fun p hp => by simp [b, hout p hp])]
    refine (Finset.prod_subtype_eq_prod_filter (s := n.primeFactors) (p := Nat.Prime)
      (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1)).trans ?_
    rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    exact Finset.prod_congr rfl fun p hp => by simp [Nat.dvd_of_mem_primeFactors hp]
  have hphiProd : (∏' p : Nat.Primes, b p) = (n : ℝ) / n.totient := by
    rw [hbp]
    have hbase := Lemma2MVSplit.lem55_prod_combine 1 (by norm_num) (n : ℤ) (by omega)
    have hfilter : n.primeFactors.filter (fun p => ¬ p ∣ 1) = n.primeFactors :=
      Finset.filter_true_of_mem (fun p hp => by simp [Nat.dvd_one, (Nat.prime_of_mem_primeFactors hp).ne_one])
    have hb' : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹) = (n : ℝ) / n.totient := by
      simpa only [Int.natAbs_natCast, Nat.gcd_one_left, Nat.primeFactors_one,
        Finset.prod_empty, mul_one, hfilter] using hbase
    rw [← hb']
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1] <;> ring
  have hpoint (p : Nat.Primes) : 1 + f p.1 ≤ (1 + a p) * b p := by
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    have hbound := LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le p.1 n p.2.pos
    change ‖LeanLab.Perelli1996.Series320.coefficient n p.1‖ ≤ _ at hbound
    by_cases hd : p.1 ∣ n
    · have hg : Nat.gcd p.1 n = p.1 := Nat.gcd_eq_left_iff_dvd.mpr hd
      rw [hg, Nat.div_self p.2.pos, Nat.totient_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_pos hd]
      have hu : 0 ≤ 1 / ((p.1 : ℝ) - 1) := by positivity
      have ha0 : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
      calc _ ≤ 1 + 1 / ((p.1 : ℝ) - 1) := by simpa only [mul_one, add_comm] using add_le_add_left hbound 1
        _ = 1 * (1 + 1 / ((p.1 : ℝ) - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hg : Nat.gcd p.1 n = 1 := (p.2.coprime_iff_not_dvd.mpr hd).gcd_eq_one
      rw [hg, Nat.div_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_neg hd, mul_one]
      have he : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      simpa only [pow_two, add_comm] using add_le_add_left hbound 1
  have hbound : (∑' q, f q) ≤ A * (∏' p : Nat.Primes, b p) := by
    apply le_of_tendsto_of_tendsto' hF (hA.hasProd.mul hB.hasProd)
    intro t
    exact Finset.prod_le_prod₀ (fun p hp => by positivity) (fun p hp => hpoint p)
  rw [hphiProd] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self A; linarith) (by positivity))


/-- LEAF: P0015 display (6.1̃6), page 365, class MEDIUM, by Lemma 5.1 and (5.2):
`𝔖̃(n) = Σ_{q ≥ 1, r̃ ∣ q} τ(χ̃χ₀)² c_q(-n) φ(q)⁻²
  = χ̃(-1) μ(r̃/(r̃,n)) r̃ φ(r̃)⁻¹ φ(r̃/(r̃,n))⁻¹ ∏_{p∤r̃, p∤n} (1 - (p-1)⁻²) ∏_{p∤r̃, p∣n} (1 + (p-1)⁻¹)`,
the series absolutely convergent; the product is the lab's `twistedSing`, P0082 display (12). -/
theorem mv_616_tilde : ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
        HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
  intro r hr χ hprim hsq _ n hn
  letI : NeZero r := hr
  exact t728_exceptional_series r χ hprim hsq n hn

/-- LEAF: P0015 display (6.20), page 365, class MEDIUM:
`Σ_{q ≥ 1, r̃ ∣ q} μ(q) τ(χ̃χ₀) c_{χ̃χ₀}(-n) φ(q)⁻² = μ(r̃) χ̃(n) r̃ φ(r̃)⁻² ∏ ∏
  ≪ χ̃(n)² r̃ φ(r̃)⁻² n φ(n)⁻¹`, the series absolutely convergent. -/
theorem mv_620 : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) ∧
        ‖∑' q : ℕ, crossWeight χ q n‖ ≤
          C * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((n : ℝ) / (n.totient : ℝ)) := by
  classical
  obtain ⟨C, hC, hB⟩ := t728_absolute_ramanujan_bound
  refine ⟨C, hC, ?_⟩
  intro r hr χ hχ hsq hne n hn
  letI : NeZero r := hr
  have hconv := (t728_summable_exc_cross r χ hχ hsq n hn).2
  refine ⟨hconv, ?_⟩
  by_cases hcn : Nat.Coprime n r
  swap
  · have hz : ∀ q : ℕ, crossWeight χ q n = 0 :=
      t728_cross_coefficient_zero r χ hχ n hn hcn
    simp_rw [hz]
    simp only [tsum_zero, norm_zero]
    positivity
  have hu : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hcn
  have hχn : ‖χ (n : ZMod r)‖ = 1 := by
    simpa only [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hcomp := hconv.comp_injective hinj
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), ‖crossWeight χ q n‖ = 0 := by
    intro q hq
    rw [crossWeight_of_tau χ n (tauInd_of_not_dvd χ (by
      rintro ⟨k, hk⟩
      exact hq ⟨k, hk.symm⟩)), norm_zero]
  have hs : HasSum ((fun q : ℕ => ‖crossWeight χ q n‖) ∘ fun k : ℕ => r * k)
      (∑' k : ℕ, ‖crossWeight χ (r * k) n‖) := hcomp.hasSum
  rw [hinj.hasSum_iff hsupp] at hs
  have hord := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  have hmajor := hord.mul_left ((r : ℝ) / (r.totient : ℝ) ^ 2)
  have hle (k : ℕ) : ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ :=
    t728_cross_coefficient_norm r χ hχ n hn hcn k
  simp only [Int.cast_natCast]
  rw [hχn, one_pow, mul_one]
  calc _ ≤ ∑' q : ℕ, ‖crossWeight χ q n‖ := norm_tsum_le_tsum_norm hconv
    _ = ∑' k : ℕ, ‖crossWeight χ (r * k) n‖ := hs.tsum_eq
    _ ≤ ∑' k : ℕ, (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := Summable.tsum_le_tsum hle hcomp hmajor
    _ = (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ∑' k : ℕ, ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by rw [tsum_mul_left]
    _ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 * (C * ((n : ℝ) / n.totient)) :=
      mul_le_mul_of_nonneg_left (hB n hn) (by positivity)
    _ = _ := by ring

/-- LEAF: the non exceptional errors (6.13) and (6.14) of P0015 page 363, `Q Σ_{q≤P} μ(q)² φ(q)⁻²
|c_q(n)| q` and `n Σ_{q>P} μ(q)² φ(q)⁻² |c_q(n)|`, absorbed in the error envelope of (6.1̃7) as
P0082 page 358 asserts: "avoid divisor estimates producing an `X^ε` (these occur only in (6.19)
and the formula thereafter)". Class HARD. QUESTION: MV bound these two errors only by
`X^{1+δ}P⁻¹`, which P0082 absorbs into its last error term through the lower bound
`1 - β̃ ≫ r̃^{-1/2} (log r̃)^{-2}` of its display (10); the envelope here, kept from the parent leaf,
has `W` in place of that term and no `X^{1+δ}P⁻¹`, so this step may not follow from MV. -/
theorem mv_615_absorbed : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X → Even n →
        (X / X ^ θ) * ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, ‖mainWeight q n‖ * q +
            (n : ℝ) * ∑' q : ℕ, (if X ^ θ < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
          C * X * divisorError r (X ^ θ) (n : ℤ) +
          C * X * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((n : ℝ) / (n.totient : ℝ)) +
          C * ((n : ℝ) / (n.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) := by
  intro a ha
  obtain ⟨C3, hC3, h3⟩ := mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := mv_tail_614
  refine ⟨C3 + C4, by positivity, fun θ hθ hθ1 => ?_⟩
  obtain ⟨X3, hX3⟩ := h3 (θ / 6) (by positivity) (by linarith)
  obtain ⟨X4, hX4⟩ := h4 (θ / 6) (by positivity) (by linarith)
  have h6θ : 6 * (θ / 6) = θ := by ring
  simp only [h6θ] at hX3 hX4
  refine ⟨(max (max X3 X4) 1) ^ θ, fun X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne
      hβ1 hβ2 hL n hn hnX hevn => ?_⟩
  have hm0 : (0 : ℝ) ≤ max (max X3 X4) 1 :=
    le_trans zero_le_one (le_max_right _ _)
  have hmX : max (max X3 X4) 1 ≤ X :=
    (Real.rpow_le_rpow_iff hm0 hX.le hθ).mp hPX
  have hX3' : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmX
  have hX4' : X4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmX
  have ha := hX3 X hX3' n hn hnX
  have hb := hX4 X hX4' n hn hnX
  have hprinted :
      (X / X ^ θ) * ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, ‖mainWeight q n‖ * q +
          (n : ℝ) * ∑' q : ℕ, (if X ^ θ < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
        (C3 + C4) * (X ^ (1 + θ / 6) / X ^ θ) := by
    exact add_le_add ha hb
  sorry

/-! ### Arithmetic helpers, PROVED -/

/-- The infinite tail of a weight bounded as in `mv_619_weights` is bounded by the second
envelope of `divisorError`, P0015 page 365 the display after (6.19). PROVED. -/
lemma tail_weight_le (f : ℕ → ℂ) (r : ℕ) (P : ℝ) (hP : 0 ≤ P) (n : ℕ) (hn : 1 ≤ n)
    (Cw : ℝ) (hCw : 0 ≤ Cw) (hf0 : f 0 = 0) (hfz : ∀ q, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q, 1 ≤ q → r ∣ q →
      ‖f q‖ ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))))
    (hs : Summable (fun q => ‖f q‖)) :
    ∑' q : ℕ, (if q ∈ Icc 1 ⌊P⌋₊ then 0 else ‖f q‖) ≤
      Cw * ((r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hg := LeanLab.ExceptionalSet.Supply465.gammaTwo_summable r P (n : ℤ) hn0
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun q => ?_) ?_ ((hg.mul_left (r : ℝ)).mul_left Cw)
  · have hg0 : 0 ≤ (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
      split_ifs <;> positivity
    have hR0 : 0 ≤ Cw * ((r : ℝ) * (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0)) := by
      positivity
    by_cases hq0 : q = 0
    · subst hq0; simp [hf0]
    by_cases hqs : q ∈ Icc 1 ⌊P⌋₊
    · rw [if_pos hqs]; exact hR0
    rw [if_neg hqs]
    have hPq : P < (q : ℝ) := by
      by_contra h
      push_neg at h
      exact hqs (mem_Icc.mpr ⟨by omega, Nat.le_floor h⟩)
    by_cases hrq : r ∣ q
    · rw [if_pos ⟨hPq, hrq⟩]; exact hfb q (by omega) hrq
    · rw [hfz q hrq, norm_zero]; exact hR0
  · exact hs.of_nonneg_of_le (fun q => by split_ifs <;> simp)
      (fun q => by split_ifs <;> simp)

/-- The finite sum over the arcs of a weight bounded as in `mv_619_weights` is bounded by the
first envelope of `divisorError`, P0015 display (6.19). PROVED. -/
lemma fin_weight_le (f : ℕ → ℝ) (r : ℕ) (P X : ℝ) (hP : 0 ≤ P) (hX : 0 ≤ X) (n : ℕ)
    (Cw : ℝ) (hfz : ∀ q ∈ Icc 1 ⌊P⌋₊, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q ∈ Icc 1 ⌊P⌋₊, r ∣ q →
      f q ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))))) :
    (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤
      Cw * X * ((r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) := by
  have h1 : ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, (if r ∣ q then
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q
      else 0) := by
    refine sum_le_sum (fun q hq => ?_)
    by_cases hrq : r ∣ q
    · rw [if_pos hrq]
      exact mul_le_mul_of_nonneg_right (hfb q hq hrq) (Nat.cast_nonneg _)
    · rw [if_neg hrq, hfz q hq hrq, zero_mul]
  rw [← sum_filter] at h1
  have h2 : ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q =
      Cw * (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  rw [h2] at h1
  calc (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ (X / P) * (Cw * (r : ℝ) *
        ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hX hP)
    _ = _ := by ring

lemma norm_add7_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g : E) :
    ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  exact norm_add_le _ _

/-! ### Assembly, PROVED -/

/-- Real arithmetic for the assembly: the non exceptional pieces. PROVED. -/
lemma arith_two (C2 a b x y E : ℝ) (hC2 : 0 ≤ C2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ C2 * a) (hy : y ≤ b) (hE : a + b ≤ E) : x + y ≤ (C2 + 1) * E := by
  nlinarith

/-- Real arithmetic for the assembly: the arc errors (6.1̃0) summed by (6.19). PROVED. -/
lemma arith_three (C5 C6 Cw A B U x y : ℝ) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hx : x ≤ C5 * A) (hy : y ≤ 2 * C6 * B) (hA : A ≤ Cw * U) (hB : B ≤ Cw * U) :
    x + y ≤ (C5 + 2 * C6) * Cw * U := by
  nlinarith [mul_le_mul_of_nonneg_left hA hC5, mul_le_mul_of_nonneg_left hB hC6]

/-- Real arithmetic for the assembly: collecting the constants. PROVED. -/
lemma arith_final (C1 C2 Ca C5 C6 Cw C7 u1 u2 v w : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hCa : 0 ≤ Ca) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hCw : 0 ≤ Cw) (hC7 : 0 ≤ C7)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    C1 * w + (C2 + 1) * (Ca * (u1 + u2) + Ca * v + Ca * w) + (C5 + 2 * C6) * Cw * u1 +
        Cw * u2 + (2 * C7 * v + 2 * Cw * u2) ≤
      (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * (u1 + u2) +
        (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * v +
        (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * w := by
  have k2 : 0 ≤ (C5 + 2 * C6 + 3) * Cw := by positivity
  nlinarith [mul_nonneg hC1 hu1, mul_nonneg hC1 hu2, mul_nonneg hC1 hv,
    mul_nonneg k2 hv, mul_nonneg k2 hw, mul_nonneg hC7 hu1, mul_nonneg hC7 hu2,
    mul_nonneg hC7 hw, mul_nonneg (mul_nonneg hC5 hCw) hu2, mul_nonneg (mul_nonneg hC6 hCw) hu2,
    mul_nonneg hCw hu1]

set_option maxHeartbeats 1000000 in
/-- PROVED from the leaves above and the proved pieces (6.11) and (6.16) of `Lemma2MVSplit`: the
parent LEAF `Lemma3MV617Split.mv_617_tilde_integral`, P0015 display (6.1̃7). -/
theorem mv_617_tilde_integral_of_steps :
    type_of% @Lemma3MV617Split.mv_617_tilde_integral := by
  intro a ha
  obtain ⟨C1, hC1, h1⟩ := mv_64_tilde_remainder a ha
  obtain ⟨Ca, hCa, hA⟩ := mv_615_absorbed a ha
  obtain ⟨C2, hC2, h2⟩ := mv_arc_main_611
  obtain ⟨C5, hC5, h5⟩ := mv_610_tilde_sq
  obtain ⟨C6, hC6, h6⟩ := mv_610_tilde_cross
  obtain ⟨Cw, hCw, hw⟩ := mv_619_weights
  obtain ⟨C7, hC7, h7⟩ := mv_620
  refine ⟨C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7, by positivity,
    fun θ hθ hθ1 => ?_⟩
  obtain ⟨PA, hPA⟩ := h1 θ hθ hθ1
  obtain ⟨PB, hPB⟩ := hA θ hθ hθ1
  obtain ⟨X2, hX2⟩ := h2 (θ / 6) (by positivity) (by linarith)
  have h6θ : 6 * (θ / 6) = θ := by ring
  simp only [h6θ] at hX2
  obtain ⟨X5, hX5⟩ := h5 θ hθ hθ1
  obtain ⟨X6, hX6⟩ := h6 θ hθ hθ1
  set Xm := max (max X2 X5) (max X6 1) with hXm
  refine ⟨max (max PA PB) (Xm ^ θ), ?_⟩
  intro X hX hPX r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL m hm hmX hev
  have hPA' : PA ≤ X ^ θ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hPX
  have hPB' : PB ≤ X ^ θ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hPX
  have hXm1 : 1 ≤ Xm := le_trans (le_max_right _ _) (le_max_right _ _)
  have hXmX : Xm ≤ X :=
    (Real.rpow_le_rpow_iff (by linarith) hX.le hθ).mp (le_trans (le_max_right _ _) hPX)
  have hX2' : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXmX
  have hX5' : X5 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXmX
  have hX6' : X6 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXmX
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
  have hn : 1 ≤ n := by exact_mod_cast hm
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hmX
  have hevn : Even n := by exact_mod_cast hev
  have e1 : ((n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
  have e2 : (n : ℤ).toNat = n := Int.toNat_natCast n
  rw [e2, e1]
  -- notation
  set P := X ^ θ with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX.le θ
  set s := Icc 1 ⌊P⌋₊ with hs
  set M := (n : ℝ) / (n.totient : ℝ) with hMdef
  set Wt := mvWtilde β P X χ
  set I := ItildeInt β P X n with hIdef
  set J := Jtilde β P X n with hJdef
  set tS := twistedSing χ (n : ℤ) with htS
  set D1 := (r : ℝ) / P * ∑ q ∈ s.filter (fun q => r ∣ q),
    (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) with hD1
  set D2 := (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) with hD2
  have hD : divisorError r P (n : ℤ) = D1 + D2 := rfl
  have hD1n : 0 ≤ D1 := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun q _ => by positivity)
  have hD2n : 0 ≤ D2 := by
    apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hM0 : 0 ≤ M := by positivity
  have hIgoal : (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * (n : ℝ)))) = I := rfl
  rw [hIgoal]
  -- the pieces
  have hT1 := hPA X hX hPA' r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL n hn hnX
  have hAbs := hPB X hX hPB' r hr1 hr hrP hsel hNZ χ β hprim hsq hne hβ1 hβ2 hL n hn hnX hevn
  obtain ⟨h618I, h618J⟩ := mv_618_tilde β P X hβ2.le hX.le n
  obtain ⟨hsE, hhE⟩ := mv_616_tilde r hNZ χ hprim hsq hne n hn
  obtain ⟨hsK, hK7⟩ := h7 r hNZ χ hprim hsq hne n hn
  have hwq := hw r hNZ χ hprim hsq
  have hqP : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ P := fun q hq =>
    ⟨(mem_Icc.mp hq).1, le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (Nat.floor_le hP0)⟩
  have hEz : ∀ q, ¬ r ∣ q → excWeight χ q n = 0 :=
    fun q h => excWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hKz : ∀ q, ¬ r ∣ q → crossWeight χ q n = 0 :=
    fun q h => crossWeight_of_tau χ n (tauInd_of_not_dvd χ h)
  have hE0 : excWeight χ 0 n = 0 := excWeight_of_tau χ n (tauInd_zero χ)
  have hK0 : crossWeight χ 0 n = 0 := crossWeight_of_tau χ n (tauInd_zero χ)
  have hEb : ∀ q, 1 ≤ q → r ∣ q → ‖excWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hwq q n hq hrq hn)
  have hKb : ∀ q, 1 ≤ q → r ∣ q → ‖crossWeight χ q n‖ ≤
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) :=
    fun q hq hrq => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hwq q n hq hrq hn)
  -- T2
  have hT2 : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤
      C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
    calc ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖
        ≤ ∑ q ∈ s, ‖mainWeight q n‖ * (C2 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX2 X hX2' q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  -- T3
  have hT3 : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
      (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
    obtain ⟨hsum, hhas⟩ := mv_singular_series_616 n hn
    have ht := norm_sum_sub_tsum_le hsum hhas s
    have hcongr : ∑' q : ℕ, (if q ∈ s then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      refine tsum_congr (fun q => ?_)
      by_cases hq0 : q = 0
      · subst hq0; simp [mainWeight_zero]
      · have hiff : q ∈ s ↔ ¬ P < (q : ℝ) := by
          rw [hs, mem_Icc, not_lt]
          constructor
          · rintro ⟨_, h⟩; exact le_trans (by exact_mod_cast h) (Nat.floor_le hP0)
          · intro h; exact ⟨by omega, Nat.le_floor h⟩
        by_cases hq : q ∈ s
        · simp [hq, hiff.mp hq]
        · have : P < (q : ℝ) := by by_contra h; exact hq (hiff.mpr h)
          simp [hq, this]
    rw [hcongr] at ht
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  -- T4 and T6
  have hT4 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ ≤
      C5 * ((X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q) := by
    calc _ ≤ ∑ q ∈ s, ‖excWeight χ q n‖ * (C5 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX5 X hX5' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hT6 : ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
      2 * C6 * ((X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q) := by
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ q ∈ s, ‖crossWeight χ q n‖ * (C6 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hX6 X hX6' β hβ2.le q (hqP q hq).1 (hqP q hq).2 n hn hnX) (norm_nonneg _)
      _ = _ := by rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  have hEfin : (X / P) * ∑ q ∈ s, ‖excWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖excWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hEz q h]) (fun q hq h => hEb q (hqP q hq).1 h)
  have hKfin : (X / P) * ∑ q ∈ s, ‖crossWeight χ q n‖ * q ≤ Cw * X * D1 :=
    fin_weight_le (fun q => ‖crossWeight χ q n‖) r P X hP0 hX.le n Cw
      (fun q _ h => by simp [hKz q h]) (fun q hq h => hKb q (hqP q hq).1 h)
  -- T5
  have hT5 : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ X * (Cw * D2) := by
    rw [norm_mul]
    have ht := norm_sum_sub_tsum_le hsE hhE s
    have ht2 := tail_weight_le (fun q => excWeight χ q n) r P hP0 n hn Cw hCw.le hE0 hEz hEb hsE
    exact mul_le_mul h618I (ht.trans ht2) (norm_nonneg _) hX.le
  -- T7
  have hT7 : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤
      2 * X * (C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hK := hsK.of_norm.hasSum
    have ht := norm_sum_sub_tsum_le hsK hK s
    have ht2 := tail_weight_le (fun q => crossWeight χ q n) r P hP0 n hn Cw hCw.le hK0 hKz hKb hsK
    have hsplit : ∑ q ∈ s, crossWeight χ q n =
        (∑' q, crossWeight χ q n) + ((∑ q ∈ s, crossWeight χ q n) - ∑' q, crossWeight χ q n) := by
      ring
    have hnorm : ‖∑ q ∈ s, crossWeight χ q n‖ ≤
        C7 * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M + Cw * D2 := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hK7 (ht.trans ht2))
    have hJ := mul_le_mul h618J hnorm (norm_nonneg _) hX.le
    refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hJ (by norm_num)) (le_of_eq ?_)
    ring
  -- the identity
  have hS3 : ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n + ∑ q ∈ s, excWeight χ q n * arcTt β P X q n +
        2 * ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl (fun q _ => by ring)
  have hA2 : ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) =
      ∑ q ∈ s, mainWeight q n * arcIntegral P X q n - (∑ q ∈ s, mainWeight q n) * (n : ℂ) := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hE4 : ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) =
      ∑ q ∈ s, excWeight χ q n * arcTt β P X q n - (∑ q ∈ s, excWeight χ q n) * I := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hK6 : ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) =
      ∑ q ∈ s, crossWeight χ q n * arcTTt β P X q n - (∑ q ∈ s, crossWeight χ q n) * J := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl (fun q _ => by ring)
  have hsplit : R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)) +
        ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) +
        (n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)) +
        ∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I) +
        I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ)) +
        2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J) +
        2 * J * ∑ q ∈ s, crossWeight χ q n := by
    rw [hS3, hA2, hE4, hK6]
    push_cast
    ring
  -- the norm bound
  set WT := Wt * Real.sqrt X + Wt ^ 2 with hWT
  set v := X * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M with hv
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ M * WT := by
    have h0 := le_trans (norm_nonneg _) hT1
    have : C1 * M * WT = C1 * (M * WT) := by ring
    rw [this] at h0
    exact (mul_nonneg_iff_of_pos_left hC1).mp h0
  have hkey : ‖R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)‖ ≤
      (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * X * (D1 + D2) +
        (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * v +
        (C1 + (C2 + 1) * Ca + (C5 + 2 * C6 + 3) * Cw + 2 * C7) * (M * WT) := by
    rw [hsplit]
    refine (norm_add7_le _ _ _ _ _ _ _).trans ?_
    simp only [← hPdef] at hAbs
    rw [hD] at hAbs
    have hAbs' : (X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q +
        (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
        Ca * (X * (D1 + D2)) + Ca * v + Ca * (M * WT) := by
      refine hAbs.trans (le_of_eq ?_); rw [hv]; ring
    have hT1' : ‖R1 P X (n : ℤ) - ∑ q ∈ s, (mainWeight q n * arcIntegral P X q n +
          excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n)‖ ≤
        C1 * (M * WT) := hT1.trans (le_of_eq (by ring))
    have hT7' : ‖2 * J * ∑ q ∈ s, crossWeight χ q n‖ ≤ 2 * C7 * v + 2 * Cw * (X * D2) :=
      hT7.trans (le_of_eq (by rw [hv]; ring))
    have hT5' : ‖I * ((∑ q ∈ s, excWeight χ q n) - ((tS : ℝ) : ℂ))‖ ≤ Cw * (X * D2) :=
      hT5.trans (le_of_eq (by ring))
    have hXD1 : 0 ≤ X * D1 := mul_nonneg hX.le hD1n
    have hXD2 : 0 ≤ X * D2 := mul_nonneg hX.le hD2n
    have hm0 : 0 ≤ (X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q :=
      mul_nonneg (div_nonneg hX.le hP0) (sum_nonneg (fun q _ => by positivity))
    have hT45 : ‖∑ q ∈ s, excWeight χ q n * (arcTt β P X q n - I)‖ +
        ‖2 * ∑ q ∈ s, crossWeight χ q n * (arcTTt β P X q n - J)‖ ≤
        (C5 + 2 * C6) * Cw * (X * D1) := by
      exact arith_three C5 C6 Cw _ _ (X * D1) _ _ hC5.le hC6.le hT4 hT6
        (hEfin.trans (le_of_eq (mul_assoc _ _ _))) (hKfin.trans (le_of_eq (mul_assoc _ _ _)))
    have hT23 : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ +
        ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤
        (C2 + 1) * (Ca * (X * (D1 + D2)) + Ca * v + Ca * (M * WT)) := by
      have htail0 : 0 ≤ (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) :=
        mul_nonneg (by positivity) (tsum_nonneg (fun q => by split_ifs <;> positivity))
      exact arith_two C2 _ _ _ _ _ hC2.le hm0 htail0 hT2 hT3 hAbs'
    have hfin := arith_final C1 C2 Ca C5 C6 Cw C7 (X * D1) (X * D2) v (M * WT) hC1.le hC2.le
      hCa.le hC5.le hC6.le hCw.le hC7.le hXD1 hXD2 hv0 hw0
    have hXD : X * (D1 + D2) = X * D1 + X * D2 := by ring
    rw [hXD] at hT23
    rw [mul_assoc _ X (D1 + D2), hXD]
    linarith [hT1', hT23, hT45, hT5', hT7', hfin]
  have hre : (R1 P X (n : ℤ)).re - ((n : ℝ) * singSeries (n : ℤ) + I.re * tS) =
      (R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) - I * ((tS : ℝ) : ℂ)).re := by
    rw [singSeries_natCast]
    simp [Complex.sub_re, Complex.mul_re]
    ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans (hkey.trans (le_of_eq ?_))
  rw [hD, hv]
  ring

/-- The assembly has exactly the type of the parent leaf. -/
example : type_of% @mv_617_tilde_integral_of_steps =
    type_of% @Lemma3MV617Split.mv_617_tilde_integral := rfl

end LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral.mv_617_tilde_integral_of_steps
#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral.tail_weight_le
#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral.fin_weight_le
#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral.mv_618_tilde

import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Data_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN_k7q2
/-!
# Helper module for Feed1122BandZeroFree: conductor thirteen character rows (tag k7q2)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000

noncomputable def rootC13_k7q2 (m : ℕ) : ℂ :=
  if m = 0 then 1
  else if m = 1 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I
  else if m = 2 then (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else if m = 3 then Complex.I
  else if m = 4 then (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else if m = 5 then -((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I
  else if m = 6 then -1
  else if m = 7 then -((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I
  else if m = 8 then (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else if m = 9 then -Complex.I
  else if m = 10 then (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else if m = 11 then ((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I
  else 0

lemma rootC13_sqrt3_sq_k7q2 : (((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ)) ^ 2 = 3 / 4 := by
  have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hreal : (Real.sqrt 3 * (1 / 2) : ℝ) ^ 2 = 3 / 4 := by
    calc (Real.sqrt 3 * (1 / 2 : ℝ)) ^ 2 = (Real.sqrt 3) ^ 2 * (1 / 2 : ℝ) ^ 2 := by ring
      _ = 3 / 4 := by rw [h3]; norm_num
  calc (((Real.sqrt 3 * (1 / 2) : ℝ) : ℂ)) ^ 2 = (((Real.sqrt 3 * (1 / 2) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = ((3 / 4 : ℝ) : ℂ) := by rw [hreal]
    _ = 3 / 4 := by norm_num

lemma rootC13_sqrt3_sq_raw_k7q2 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc ((Real.sqrt 3 : ℂ)) ^ 2 = (((Real.sqrt 3 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = ((3 : ℝ) : ℂ) := by rw [h3]
    _ = (3 : ℂ) := by norm_num

lemma twelfth_root_cases_k7q2 (u : ℂ) (hu12 : u ^ 12 = 1) (hu1 : u ≠ 1) :
    u = rootC13_k7q2 1 ∨ u = rootC13_k7q2 2 ∨ u = rootC13_k7q2 3 ∨ u = rootC13_k7q2 4 ∨
    u = rootC13_k7q2 5 ∨ u = rootC13_k7q2 6 ∨ u = rootC13_k7q2 7 ∨ u = rootC13_k7q2 8 ∨
    u = rootC13_k7q2 9 ∨ u = rootC13_k7q2 10 ∨ u = rootC13_k7q2 11 := by
  have hR2 := rootC13_sqrt3_sq_k7q2
  have hsq_k1 : (((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I) ^ 2 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    ring_nf; rw [hR2, Complex.I_sq]; ring
  have hsq_k2 : ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    ring_nf; rw [hR2, Complex.I_sq]; ring
  have hsq_k3 : (Complex.I) ^ 2 = (-1 : ℂ) := Complex.I_sq
  have hsq_k4 : ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    ring_nf; rw [hR2, Complex.I_sq]; ring
  have hsq_k11 : (((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I) ^ 2 = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    ring_nf; rw [hR2, Complex.I_sq]; ring
  have hv6 : (u ^ 2) ^ 6 = 1 := by
    rw [← pow_mul, show 2 * 6 = 12 by norm_num, hu12]
  by_cases hv1 : u ^ 2 = 1
  · have hu2 : u ^ 2 = (-1 : ℂ) ^ 2 := by rw [hv1]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with h | hneg
    · right; right; right; right; right; left; simpa [rootC13_k7q2] using h
    · have h1 : u = 1 := by simpa using hneg
      exact absurd h1 hu1
  · rcases sixth_root_cases_k7q2 (u ^ 2) hv6 hv1 with hv | hv | hv | hv | hv
    · have hsq : u ^ 2 = (((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I) ^ 2 := by rw [hv, hsq_k1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | hneg
      · left; simpa [rootC13_k7q2] using h
      · have hneg' : u = -((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by rw [hneg]; ring
        right; right; right; right; right; right; left; simpa [rootC13_k7q2] using hneg'
    · have hsq : u ^ 2 = ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by rw [hv, hsq_k2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | hneg
      · right; left; simpa [rootC13_k7q2] using h
      · have hneg' : u = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by rw [hneg]; ring
        right; right; right; right; right; right; right; left; simpa [rootC13_k7q2] using hneg'
    · have hsq : u ^ 2 = (Complex.I) ^ 2 := by rw [hv, hsq_k3]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | hneg
      · right; right; left; simpa [rootC13_k7q2] using h
      · have hneg' : u = -Complex.I := by simpa using hneg
        right; right; right; right; right; right; right; right; left; simpa [rootC13_k7q2] using hneg'
    · have hsq : u ^ 2 = ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by rw [hv, hsq_k4]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | hneg
      · right; right; right; left; simpa [rootC13_k7q2] using h
      · have hneg' : u = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by rw [hneg]; ring
        right; right; right; right; right; right; right; right; right; left; simpa [rootC13_k7q2] using hneg'
    · have hsq : u ^ 2 = (((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I) ^ 2 := by rw [hv, hsq_k11]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | hneg
      · right; right; right; right; right; right; right; right; right; right; simpa [rootC13_k7q2] using h
      · have hneg' : u = -((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by rw [hneg]; ring
        right; right; right; right; left; simpa [rootC13_k7q2] using hneg'

lemma rootC13_mul_zeta_k7q2 (m : Fin 12) :
    rootC13_k7q2 m.val * rootC13_k7q2 1 = rootC13_k7q2 ((m.val + 1) % 12) := by
  fin_cases m <;> simp only [rootC13_k7q2] <;> norm_num <;> ring_nf <;>
    simp only [rootC13_sqrt3_sq_raw_k7q2, rootC13_sqrt3_sq_k7q2, Complex.I_sq] <;> ring

lemma rootC13_eq_zeta_pow_k7q2 (n : ℕ) (hn : n < 12) :
    rootC13_k7q2 n = rootC13_k7q2 1 ^ n := by
  revert hn
  induction n with
  | zero => intro _; simp [rootC13_k7q2]
  | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hm := rootC13_mul_zeta_k7q2 ⟨n, by omega⟩
      have hmod : (n + 1) % 12 = n + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hm
      calc rootC13_k7q2 (n + 1) = rootC13_k7q2 n * rootC13_k7q2 1 := hm.symm
        _ = rootC13_k7q2 1 ^ n * rootC13_k7q2 1 := by rw [hprev]
        _ = rootC13_k7q2 1 ^ (n + 1) := by rw [pow_succ]

lemma rootC13_zeta_pow_twelve_k7q2 : rootC13_k7q2 1 ^ 12 = 1 := by
  have h11 : rootC13_k7q2 11 = rootC13_k7q2 1 ^ 11 := by
    simpa using rootC13_eq_zeta_pow_k7q2 11 (by norm_num)
  have hm := rootC13_mul_zeta_k7q2 ⟨11, by norm_num⟩
  have hmod : (11 + 1) % 12 = 0 := by norm_num
  have h0 : rootC13_k7q2 0 = 1 := by simp [rootC13_k7q2]
  rw [hmod, h0] at hm
  calc rootC13_k7q2 1 ^ 12 = rootC13_k7q2 1 ^ 11 * rootC13_k7q2 1 := by rw [pow_succ]
    _ = rootC13_k7q2 11 * rootC13_k7q2 1 := by rw [h11]
    _ = 1 := hm

lemma rootC13_pow_mod_k7q2 (m d : ℕ) (hm : m < 12) :
    rootC13_k7q2 m ^ d = rootC13_k7q2 ((m * d) % 12) := by
  rw [rootC13_eq_zeta_pow_k7q2 m hm, ← pow_mul]
  set n := m * d with hn
  have hdiv : 12 * (n / 12) + n % 12 = n := Nat.div_add_mod n 12
  have h1 : rootC13_k7q2 1 ^ n = (rootC13_k7q2 1 ^ 12) ^ (n / 12) * rootC13_k7q2 1 ^ (n % 12) := by
    conv_lhs => rw [← hdiv]
    rw [pow_add, pow_mul]
  rw [h1, rootC13_zeta_pow_twelve_k7q2, one_pow, one_mul]
  rw [← rootC13_eq_zeta_pow_k7q2 (n % 12) (Nat.mod_lt _ (by norm_num))]

lemma rootC13_close_approx_k7q2 (k : Fin 12) :
    ‖rootC13_k7q2 k.val - (((approxRoot13_k7q2 k.val).1 : ℂ) + ((approxRoot13_k7q2 k.val).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000 := by
  fin_cases k
  · norm_num [rootC13_k7q2, approxRoot13_k7q2]
  · have heq : rootC13_k7q2 1 - (((approxRoot13_k7q2 1).1 : ℂ) + ((approxRoot13_k7q2 1).2 : ℂ) * Complex.I) =
        ((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    simpa using sqrt3_div_2_approx_k7q2
  · have heq : rootC13_k7q2 2 - (((approxRoot13_k7q2 2).1 : ℂ) + ((approxRoot13_k7q2 2).2 : ℂ) * Complex.I) =
        ((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simpa using sqrt3_div_2_approx_k7q2
  · norm_num [rootC13_k7q2, approxRoot13_k7q2]
  · have heq : rootC13_k7q2 4 - (((approxRoot13_k7q2 4).1 : ℂ) + ((approxRoot13_k7q2 4).2 : ℂ) * Complex.I) =
        ((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simpa using sqrt3_div_2_approx_k7q2
  · have heq : rootC13_k7q2 5 - (((approxRoot13_k7q2 5).1 : ℂ) + ((approxRoot13_k7q2 5).2 : ℂ) * Complex.I) =
        -((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using sqrt3_div_2_approx_k7q2
  · norm_num [rootC13_k7q2, approxRoot13_k7q2]
  · have heq : rootC13_k7q2 7 - (((approxRoot13_k7q2 7).1 : ℂ) + ((approxRoot13_k7q2 7).2 : ℂ) * Complex.I) =
        -((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using sqrt3_div_2_approx_k7q2
  · have heq : rootC13_k7q2 8 - (((approxRoot13_k7q2 8).1 : ℂ) + ((approxRoot13_k7q2 8).2 : ℂ) * Complex.I) =
        -((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simpa using sqrt3_div_2_approx_k7q2
  · norm_num [rootC13_k7q2, approxRoot13_k7q2]
  · have heq : rootC13_k7q2 10 - (((approxRoot13_k7q2 10).1 : ℂ) + ((approxRoot13_k7q2 10).2 : ℂ) * Complex.I) =
        -((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    simpa using sqrt3_div_2_approx_k7q2
  · have heq : rootC13_k7q2 11 - (((approxRoot13_k7q2 11).1 : ℂ) + ((approxRoot13_k7q2 11).2 : ℂ) * Complex.I) =
        ((((Real.sqrt 3 / 2 : ℝ) - ((866025403 / 1000000000 : ℚ) : ℝ)) : ℝ) : ℂ) := by
      simp only [rootC13_k7q2, approxRoot13_k7q2]
      norm_num
      try push_cast
      try ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    simpa using sqrt3_div_2_approx_k7q2

lemma chi_row_of_root_k7q2 (χ : DirichletCharacter ℂ 13)
    (hval : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → χ (a : ZMod 13) = χ (2 : ZMod 13) ^ dlog13_k7q2 a)
    (j : Fin 11) (hu : χ (2 : ZMod 13) = rootC13_k7q2 (j.val + 1)) :
    ∀ a ∈ (Finset.Icc 1 13 : Finset ℕ),
      ‖χ a - (((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ≤
        1 / 100000000 := by
  intro a ha
  obtain ⟨ha1, ha13⟩ := Finset.mem_Icc.mp ha
  by_cases h13 : a = 13
  · subst a
    have hchi13 : χ ((13 : ℕ) : ZMod 13) = 0 := by
      rw [show ((13 : ℕ) : ZMod 13) = 0 by decide]
      exact χ.map_zero' (by decide)
    have hnot : ¬ (1 ≤ 13 ∧ 13 ≤ 12) := by norm_num
    have hw13 : wOf13_k7q2 j.val 13 = (0, 0) := by simp [wOf13_k7q2, hnot]
    rw [hw13, hchi13]
    norm_num
  · have ha12 : a ≤ 12 := by omega
    have hw : wOf13_k7q2 j.val a = approxRoot13_k7q2 (((j.val + 1) * dlog13_k7q2 a) % 12) := by
      simp only [wOf13_k7q2]
      rw [if_pos ⟨ha1, ha12⟩]
    have hchi : χ ((a : ℕ) : ZMod 13) = rootC13_k7q2 (((j.val + 1) * dlog13_k7q2 a) % 12) := by
      calc χ ((a : ℕ) : ZMod 13) = χ (2 : ZMod 13) ^ dlog13_k7q2 a := hval a ha1 ha12
        _ = rootC13_k7q2 (j.val + 1) ^ dlog13_k7q2 a := by rw [hu]
        _ = rootC13_k7q2 (((j.val + 1) * dlog13_k7q2 a) % 12) :=
            rootC13_pow_mod_k7q2 (j.val + 1) (dlog13_k7q2 a) (by omega)
    rw [hw, hchi]
    exact rootC13_close_approx_k7q2 ⟨((j.val + 1) * dlog13_k7q2 a) % 12, Nat.mod_lt _ (by norm_num)⟩

lemma character_row_thirteen_k7q2 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∃ j : Fin 11, ∀ a ∈ (Finset.Icc 1 13 : Finset ℕ),
      ‖χ a - (((wOf13_k7q2 j.val a).1 : ℂ) + ((wOf13_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ≤
        1 / 100000000 := by
  haveI : Fact (1 < 13) := ⟨by decide⟩
  let u := χ (2 : ZMod 13)
  have hu12 : u ^ 12 = 1 := by
    have e : (2 : ZMod 13) ^ 12 = 1 := by decide
    change (χ (2 : ZMod 13)) ^ 12 = 1
    rw [← map_pow, e, map_one]
  have hval : ∀ a : ℕ, 1 ≤ a → a ≤ 12 → χ (a : ZMod 13) = u ^ dlog13_k7q2 a := by
    intro a ha1 ha12
    interval_cases a
    · have hd : dlog13_k7q2 1 = 0 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((1 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 0 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 2 = 1 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((2 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 1 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 3 = 4 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((3 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 4 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 4 = 2 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((4 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 2 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 5 = 9 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((5 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 9 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 6 = 5 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((6 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 5 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 7 = 11 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((7 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 11 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 8 = 3 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((8 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 3 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 9 = 8 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((9 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 8 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 10 = 10 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((10 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 10 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 11 = 7 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((11 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 7 := by decide
      rw [e, map_pow]
    · have hd : dlog13_k7q2 12 = 6 := by norm_num [dlog13_k7q2]
      rw [hd]
      have e : ((12 : ℕ) : ZMod 13) = (2 : ZMod 13) ^ 6 := by decide
      rw [e, map_pow]
  have hu1 : u ≠ 1 := by
    intro hu1
    have hne : χ ≠ 1 := ne_one_of_isPrimitive_z4q7 χ hχ (by decide)
    apply hne
    ext x
    have hone : ∀ z : ZMod 13, z ≠ 0 → (1 : DirichletCharacter ℂ 13) z = 1 := by
      intro z hz
      have hU : IsUnit z := by
        have hzval : z.val ≠ 0 := fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
        rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
        have hlt : z.val < 13 := ZMod.val_lt z
        interval_cases z.val <;> simp_all [Nat.Coprime]
      exact MulChar.one_apply hU
    let a := (x : ZMod 13).val
    have ha0 : a ≠ 0 := fun h0 => Units.ne_zero x ((ZMod.val_eq_zero _).mp h0)
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    have ha12 : a ≤ 12 := by have := ZMod.val_lt (x : ZMod 13); omega
    have hxeq : (a : ZMod 13) = (x : ZMod 13) := ZMod.natCast_zmod_val _
    have hχa : χ (a : ZMod 13) = 1 := by
      rw [hval a ha1 ha12, hu1, one_pow]
    have h1a : (1 : DirichletCharacter ℂ 13) (a : ZMod 13) = 1 := by
      apply hone
      intro h0
      have hx0 : (x : ZMod 13) = 0 := by rw [← hxeq, h0]
      exact Units.ne_zero x hx0
    rw [← hxeq]
    rw [hχa, h1a]
  rcases twelfth_root_cases_k7q2 u hu12 hu1 with h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11
  · refine ⟨⟨0, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨0, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h1
  · refine ⟨⟨1, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨1, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h2
  · refine ⟨⟨2, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨2, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h3
  · refine ⟨⟨3, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨3, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h4
  · refine ⟨⟨4, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨4, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h5
  · refine ⟨⟨5, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨5, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h6
  · refine ⟨⟨6, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨6, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h7
  · refine ⟨⟨7, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨7, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h8
  · refine ⟨⟨8, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨8, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h9
  · refine ⟨⟨9, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨9, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h10
  · refine ⟨⟨10, by decide⟩, chi_row_of_root_k7q2 χ hval ⟨10, by decide⟩ ?_⟩
    simpa [rootC13_k7q2] using h11

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13

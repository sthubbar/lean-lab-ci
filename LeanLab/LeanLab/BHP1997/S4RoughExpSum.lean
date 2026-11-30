/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: exponential sums and counts over the multiples of d.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib
import LeanLab.BHP1997.Route512Eta

namespace LeanLab.BHP1997.S4Rough

/-- P0069 Theorem 2 page 3 counterexample, helper: closed form of the geometric sum over one
residue class r mod M below B; the upper exponent n is the first member of the class from B
on. PROVED fable-20261129 S4. -/
theorem geom_prog_range (z : ℂ) (M r : ℕ) (hM : 1 ≤ M) (hr : r < M) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ n < B + M ∧ n % M = r ∧
      (z ^ M - 1) * ∑ k ∈ Finset.range B, (if k % M = r then z ^ k else 0) =
        z ^ n - z ^ r := by
  induction B with
  | zero => exact ⟨r, Nat.zero_le _, by omega, Nat.mod_eq_of_lt hr, by simp⟩
  | succ B ih =>
    obtain ⟨n, h1, h2, h3, h4⟩ := ih
    rw [Finset.sum_range_succ, mul_add, h4]
    by_cases hB : B % M = r
    · have hn : n = B := by
        have h5 : (n - B) % M = 0 := Nat.sub_mod_eq_zero_of_mod_eq (h3.trans hB.symm)
        have h6 : (n - B) % M = n - B := Nat.mod_eq_of_lt (by omega)
        omega
      refine ⟨B + M, by omega, by omega, by rw [Nat.add_mod_right]; exact hB, ?_⟩
      rw [if_pos hB, hn, pow_add]
      ring
    · have hn : n ≠ B := fun h => hB (h ▸ h3)
      refine ⟨n, by omega, by omega, h3, ?_⟩
      rw [if_neg hB]
      ring

/-- P0069 Theorem 2 page 3 counterexample, helper: a geometric sum of a unimodular z over one
residue class mod M in an interval, times z^M - 1, has norm at most 2.
PROVED fable-20261129 S4. -/
theorem geom_prog_norm (z : ℂ) (hz : ‖z‖ = 1) (M r : ℕ) (hM : 1 ≤ M) (hr : r < M)
    (A B : ℕ) :
    ‖z ^ M - 1‖ * ‖∑ k ∈ (Finset.Ioc A B).filter (fun k => k % M = r), z ^ k‖ ≤ 2 := by
  rcases le_or_gt A B with hAB | hAB
  · obtain ⟨n, -, -, -, hn⟩ := geom_prog_range z M r hM hr (B + 1)
    obtain ⟨m, -, -, -, hm⟩ := geom_prog_range z M r hM hr (A + 1)
    have e : ∑ k ∈ (Finset.Ioc A B).filter (fun k => k % M = r), z ^ k =
        ∑ k ∈ Finset.range (B + 1), (if k % M = r then z ^ k else 0) -
        ∑ k ∈ Finset.range (A + 1), (if k % M = r then z ^ k else 0) := by
      rw [Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc,
        Finset.sum_Ico_eq_sub _ (by omega)]
    rw [← norm_mul, e, mul_sub, hn, hm]
    have h : z ^ n - z ^ r - (z ^ m - z ^ r) = z ^ n - z ^ m := by ring
    rw [h]
    calc _ ≤ ‖z ^ n‖ + ‖z ^ m‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hz]; norm_num
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp

/-- P0069 Theorem 2 page 3 counterexample, helper: the chord bound 4|t| ≤ |e(t + m) - 1| for
|t| ≤ 1/2 and an integer m, from Route512.four_abs_le512. PROVED fable-20261129 S4. -/
theorem chord_le (t : ℝ) (ht : |t| ≤ 1 / 2) (m : ℤ) :
    4 * |t| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((t + m : ℝ) : ℂ)) - 1‖ := by
  have h := Route512.four_abs_le512 t ht
  have h1 : @fourier 1 (1 : ℤ) (t : AddCircle (1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((t + m : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    have e2 : Complex.exp (2 * Real.pi * Complex.I * ((t + m : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * Complex.exp (m * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e2, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1
    simp
  rwa [h1] at h

/-- P0069 Theorem 2 page 3 counterexample, helper: the ratio e(M(1/9 + δ)) is at distance at
least 4Mδ from 1 when 9 divides M and at least 2/9 otherwise, for 0 < Mδ ≤ 1/18.
PROVED fable-20261129 S4. -/
theorem ratio_lower (M : ℕ) (δ : ℝ) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hMδ : (M : ℝ) * δ ≤ 1 / 18) :
    (9 ∣ M → 4 * ((M : ℝ) * δ) ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (((M : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) - 1‖) ∧
    (¬ 9 ∣ M → 2 / 9 ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (((M : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) - 1‖) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < (M : ℝ) * δ := mul_pos hMr hδ
  have key : ∀ (t : ℝ) (j : ℤ), |t| ≤ 1 / 2 → (M : ℝ) * (1 / 9 + δ) = t + j →
      4 * |t| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (((M : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) - 1‖ := by
    intro t j ht e
    rw [e]
    exact chord_le t ht j
  have hM9 : (M : ℝ) = 9 * ((M / 9 : ℕ) : ℝ) + ((M % 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod M 9).symm
  constructor
  · intro h9
    have hs : ((M % 9 : ℕ) : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff (dvd_refl 9) |>.2 h9) (Nat.mod_lt _ (by norm_num))
    have h := key ((M : ℝ) * δ) ((M / 9 : ℕ) : ℤ)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]; linarith)
    rwa [abs_of_pos hpos] at h
  · intro h9
    have hs1 : 1 ≤ M % 9 := by omega
    have hs8 : M % 9 ≤ 8 := by omega
    have hs1r : (1 : ℝ) ≤ ((M % 9 : ℕ) : ℝ) := by exact_mod_cast hs1
    have hs8r : ((M % 9 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hs8
    by_cases h4 : M % 9 ≤ 4
    · have hs4r : ((M % 9 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h4
      have h := key (((M % 9 : ℕ) : ℝ) / 9 + (M : ℝ) * δ) ((M / 9 : ℕ) : ℤ)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (by simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]; linarith)
      have h' := le_abs_self (((M % 9 : ℕ) : ℝ) / 9 + (M : ℝ) * δ)
      linarith
    · have hs5r : (5 : ℝ) ≤ ((M % 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ M % 9)
      have h := key (((M % 9 : ℕ) : ℝ) / 9 - 1 + (M : ℝ) * δ) (((M / 9 : ℕ) : ℤ) + 1)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (by simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]; linarith)
      have h' := neg_le_abs (((M % 9 : ℕ) : ℝ) / 9 - 1 + (M : ℝ) * δ)
      linarith

/-- for the counterexample to P0069 Theorem 2 page 3, hypothesis i for a: the
exponential sum of e(k(1/9 + δ)) χ(k) over the multiples of d in an interval, split into
the classes mod q, is a sum of q geometric series of ratio e(qd(1/9 + δ)); the ratio is at
distance at least 1/18 from 1 unless 9 divides qd, when it is e(qdδ). Class MEDIUM.
PROVED fable-20261129 S4. -/
theorem expsum_multiples (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hqd : (q : ℝ) * d * δ ≤ 1 / 18) (χ : DirichletCharacter ℂ q) (A B : ℕ) :
    ‖∑ k ∈ (Finset.Ioc A B).filter (fun k => d ∣ k),
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) *
          χ (k : ZMod q)‖ ≤ 9 * (q : ℝ) + 1 / (2 * (d : ℝ) * δ) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = Complex.exp (2 * Real.pi * Complex.I * ((1 / 9 + δ : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hznorm : ‖z‖ = 1 := by
    rw [hz, show 2 * Real.pi * Complex.I * ((1 / 9 + δ : ℝ) : ℂ) =
      ((2 * Real.pi * (1 / 9 + δ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) = z ^ k := by
    intro k
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = d * q := ⟨_, rfl⟩
  have hMpos : 1 ≤ M := by rw [hM]; exact Nat.mul_pos hd hq
  have hdM : d ∣ M := by rw [hM]; exact dvd_mul_right d q
  have hqM : q ∣ M := by rw [hM]; exact dvd_mul_left q d
  have hMr : (M : ℝ) = d * q := by rw [hM, Nat.cast_mul]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hd0 : (d : ℝ) ≠ 0 := hdr.ne'
  have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hMδ : (M : ℝ) * δ ≤ 1 / 18 := by
    rw [hMr]
    linarith [show (d : ℝ) * q * δ = q * d * δ by ring]
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ ‖z ^ M - 1‖ ∧
      (q : ℝ) * (2 / c) ≤ 9 * q + 1 / (2 * d * δ) := by
    rw [← hterm M]
    obtain ⟨h9, hn9⟩ := ratio_lower M δ hδ hMpos hMδ
    have hlast : (0 : ℝ) < 1 / (2 * d * δ) :=
      div_pos one_pos (mul_pos (mul_pos two_pos hdr) hδ)
    by_cases h : 9 ∣ M
    · refine ⟨4 * ((M : ℝ) * δ), by rw [hMr]; positivity, h9 h, ?_⟩
      have h5 : (q : ℝ) * (2 / (4 * ((M : ℝ) * δ))) = 1 / (2 * d * δ) := by
        rw [hMr]
        field_simp
        ring
      rw [h5]
      linarith
    · refine ⟨2 / 9, by norm_num, hn9 h, ?_⟩
      have h5 : (q : ℝ) * (2 / (2 / 9)) = 9 * q := by ring
      linarith
  simp_rw [hterm]
  have hmaps : ∀ k ∈ (Finset.Ioc A B).filter (fun k => d ∣ k),
      k % M ∈ (Finset.range q).image (fun i => d * i) := by
    intro k hk
    have hdk : d ∣ k := (Finset.mem_filter.mp hk).2
    have hdm : d ∣ k % M := (Nat.dvd_mod_iff hdM).2 hdk
    refine Finset.mem_image.mpr ⟨(k % M) / d, Finset.mem_range.mpr ?_, Nat.mul_div_cancel' hdm⟩
    apply Nat.div_lt_of_lt_mul
    rw [← hM]
    exact Nat.mod_lt _ hMpos
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ y ∈ (Finset.range q).image (fun i => d * i),
      ‖∑ k ∈ ((Finset.Ioc A B).filter (fun k => d ∣ k)).filter (fun k => k % M = y),
        z ^ k * χ (k : ZMod q)‖ ≤ 2 / c := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := Finset.mem_image.mp hy
    have hy' : y = d * i := hiy.symm
    subst hy'
    have hiq := Finset.mem_range.mp hi
    have hyM : d * i < M := by rw [hM]; exact mul_lt_mul_of_pos_left hiq hd
    have hfil : ((Finset.Ioc A B).filter (fun k => d ∣ k)).filter (fun k => k % M = d * i) =
        (Finset.Ioc A B).filter (fun k => k % M = d * i) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro k _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨(Nat.dvd_mod_iff hdM).1 (by rw [h]; exact dvd_mul_right d i), h⟩
    have hchi : ∀ k ∈ (Finset.Ioc A B).filter (fun k => k % M = d * i),
        z ^ k * χ (k : ZMod q) = z ^ k * χ ((d * i : ℕ) : ZMod q) := by
      intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have h7 : ((k : ℕ) : ZMod q) = ((d * i : ℕ) : ZMod q) := by
        rw [ZMod.natCast_eq_natCast_iff', ← Nat.mod_mod_of_dvd k hqM, h]
      rw [h7]
    rw [hfil, Finset.sum_congr rfl hchi, ← Finset.sum_mul, norm_mul]
    have h1 := geom_prog_norm z hznorm M (d * i) hMpos hyM A B
    have h2 := DirichletCharacter.norm_le_one χ ((d * i : ℕ) : ZMod q)
    have h3 : ‖∑ k ∈ (Finset.Ioc A B).filter (fun k => k % M = d * i), z ^ k‖ ≤ 2 / c := by
      rw [le_div_iff₀ hc0]
      have h8 := mul_le_mul_of_nonneg_left hc1
        (norm_nonneg (∑ k ∈ (Finset.Ioc A B).filter (fun k => k % M = d * i), z ^ k))
      linarith
    calc _ ≤ (2 / c) * 1 := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = 2 / c := mul_one _
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ hc2
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hcard : ((Finset.range q).image (fun i => d * i)).card ≤ q :=
    Finset.card_image_le.trans (by simp)
  exact_mod_cast hcard

/-- for the counterexample to P0069 Theorem 2 page 3, the lower bound for the
convolution: the number of multiples of d in one class mod 3 in an interval, for d prime to
3, is the length over 3d up to 1. Class EASY. PROVED fable-20261129 S4. -/
theorem count_class_multiples (A B d c : ℕ) (hAB : A ≤ B) (hd : 1 ≤ d)
    (hd3 : Nat.Coprime d 3) :
    |(((Finset.Ioc A B).filter (fun k => k % 3 = c % 3 ∧ d ∣ k)).card : ℝ) -
        ((B : ℝ) - A) / (3 * d)| ≤ 1 := by
  obtain ⟨e, he3, hed⟩ := Nat.chineseRemainder (show Nat.Coprime 3 d from hd3.symm) c 0
  have hfil : (Finset.Ioc A B).filter (fun k => k % 3 = c % 3 ∧ d ∣ k) =
      (Finset.Ioc A B).filter (fun k => k ≡ e [MOD 3 * d]) := by
    apply Finset.filter_congr
    intro k _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hd3.symm]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.ModEq.trans h1 he3.symm, (Nat.modEq_zero_iff_dvd.mpr h2).trans hed.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.ModEq.trans h1 he3, Nat.modEq_zero_iff_dvd.mp (h2.trans hed)⟩
  rw [hfil]
  have hcard := Nat.Ioc_filter_modEq_card A B (r := 3 * d) (by omega) e
  have hr : (0 : ℚ) < ((3 * d : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 3 * d)
  have hABq : (A : ℚ) ≤ B := by exact_mod_cast hAB
  have hyx : ((A : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ) ≤ ((B : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right (by linarith) hr.le
  have hxy : ((B : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ) - ((A : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ) =
      ((B : ℚ) - A) / (3 * d) := by
    rw [← sub_div]
    push_cast
    congr 1
    ring
  have hcq : ((((Finset.Ioc A B).filter (fun k => k ≡ e [MOD 3 * d])).card : ℕ) : ℚ) =
      (⌊((B : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ)⌋ : ℚ) -
        (⌊((A : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ)⌋ : ℚ) := by
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hyx))] at hcard
    exact_mod_cast hcard
  have hQ : |((((Finset.Ioc A B).filter (fun k => k ≡ e [MOD 3 * d])).card : ℕ) : ℚ) -
      ((B : ℚ) - A) / (3 * d)| ≤ 1 := by
    rw [hcq, ← hxy, abs_le]
    constructor <;>
      linarith [Int.floor_le (((B : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ)),
        Int.lt_floor_add_one (((B : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ)),
        Int.floor_le (((A : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ)),
        Int.lt_floor_add_one (((A : ℚ) - (e : ℚ)) / ((3 * d : ℕ) : ℚ))]
  have hR := (Rat.cast_le (K := ℝ)).mpr hQ
  push_cast at hR
  exact_mod_cast hR

end LeanLab.BHP1997.S4Rough

import Mathlib
import LeanLab.Pintz2018.MiddleFrequencyEnclosures847

/-!
# Taylor enclosures for Pintz 2018, display 6.28

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequencyArithmetic847

open Finset

/-- The real values enclosed by fixed-point endpoints at the checker scale. -/
noncomputable abbrev enclosureInterval (a : Enclosure) : Set ℝ :=
  {x | (a.1 : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (a.2 : ℝ)}

private theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factorial, Nat.factorial_succ, ih]

private theorem horner_range (u : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    (List.range n).foldr (fun j v => c j + u * v) 0 = ∑ j ∈ range n, c j * u ^ j := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Finset.sum_range_succ', ih]
    simp only [pow_zero, mul_one, Nat.succ_eq_add_one, pow_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

private theorem add_taylor_error {a : Enclosure} {p y : ℝ} (hp : p ∈ enclosureInterval a)
    (he : |y - p| ≤ 1 / (10 : ℝ)^25) : y ∈ enclosureInterval (plus a taylorError) := by
  have h := abs_le.mp he
  have he' : y - p ∈ enclosureInterval taylorError :=
    taylorError_encloses (R := ℝ) (y - p) (by simpa only [Int.cast_pow, Int.cast_ofNat] using h)
  have hy := (plus_minus_encloses a taylorError p (y - p) hp he').1
  simpa only [enclosureInterval, Set.mem_ofPred_eq, show p + (y-p) = y by ring] using hy

/-- The degree 25 Taylor evaluation and error enclosure contain the exponential. -/
theorem exp_taylor_encloses (a : Enclosure) (u : ℝ) (hu : u ∈ enclosureInterval a) (hab : |u| ≤ 1) :
    Real.exp u ∈ enclosureInterval (plus (polynomial a expCoefficients) taylorError) := by
  have h := factorial_polynomial_encloses a u 26 (fun _ => 1) id hu
  simp only [id_eq, factorial_eq, Int.cast_one, Int.cast_natCast, horner_range] at h
  refine add_taylor_error h ?_
  have ht := Real.exp_bound hab (n := 26) (by decide)
  have hp : |u| ^ 26 ≤ 1 := pow_le_one₀ (abs_nonneg _) hab
  have hsum : (∑ j ∈ range 26, (1 : ℝ) / (Nat.factorial j : ℝ) * u^j) =
      ∑ j ∈ range 26, u^j / (Nat.factorial j : ℝ) := by
    apply sum_congr rfl
    intro j _
    ring
  rw [hsum]
  refine ht.trans ?_
  calc
    _ ≤ 1 * ((Nat.succ 26 : ℕ) / ((Nat.factorial 26 : ℕ) * (26 : ℝ))) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]

private theorem sign_power (j : ℕ) :
    ((if j % 2 = 0 then 1 else -1 : ℤ) : ℝ) = (-1 : ℝ)^j := by
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, show j = 2 * (j / 2) by omega, pow_mul]
    norm_num
  · rw [ite_eq_right h, show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]
    norm_num

private theorem sum_range_pairs (f : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range (2 * n), f j) = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    abel

private theorem trig_coordinates (u : ℝ) (n : ℕ) :
    let p := ∑ j ∈ range (2 * n), ((u : ℂ) * Complex.I)^j / (Nat.factorial j : ℂ)
    p.re = (∑ j ∈ range n, (-1 : ℝ)^j / (Nat.factorial (2 * j) : ℝ) * (u^2)^j) ∧
      p.im = u * (∑ j ∈ range n, (-1 : ℝ)^j / (Nat.factorial (2 * j + 1) : ℝ) * (u^2)^j) := by
  have even_term (j : ℕ) :
      ((u : ℂ) * Complex.I)^(2*j) / (Nat.factorial (2*j) : ℂ) =
        (((-1 : ℝ)^j * (u^2)^j / (Nat.factorial (2*j) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq, pow_mul (u : ℂ)]
    ring
  have odd_term (j : ℕ) :
      ((u : ℂ) * Complex.I)^(2*j+1) / (Nat.factorial (2*j+1) : ℂ) =
        (((-1 : ℝ)^j * (u^2)^j * u / (Nat.factorial (2*j+1) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [pow_succ, mul_pow, pow_mul Complex.I, Complex.I_sq, pow_mul (u : ℂ)]
    ring
  dsimp only
  rw [sum_range_pairs]
  constructor
  · rw [show Complex.re (∑ j ∈ range n, _) = _ from map_sum Complex.reCLM _ _]
    apply sum_congr rfl
    intro j _
    change Complex.re (((u : ℂ) * Complex.I) ^ (2*j) / (Nat.factorial (2*j) : ℂ) +
      ((u : ℂ) * Complex.I) ^ (2*j+1) / (Nat.factorial (2*j+1) : ℂ)) = _
    rw [even_term, odd_term]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    ring
  · rw [show Complex.im (∑ j ∈ range n, _) = _ from map_sum Complex.imCLM _ _, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    change Complex.im (((u : ℂ) * Complex.I) ^ (2*j) / (Nat.factorial (2*j) : ℂ) +
      ((u : ℂ) * Complex.I) ^ (2*j+1) / (Nat.factorial (2*j+1) : ℂ)) = _
    rw [even_term, odd_term]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    ring

/-- The checker Taylor polynomials enclose cosine and sine on the reduced argument range. -/
theorem trig_taylor_encloses (a : Enclosure) (u : ℝ) (hu : u ∈ enclosureInterval a) (hab : |u| ≤ 1) :
    Real.cos u ∈ enclosureInterval (plus (polynomial (power a 2) (trigCoefficients 0)) taylorError) ∧
    Real.sin u ∈ enclosureInterval (plus (times a (polynomial (power a 2) (trigCoefficients 1))) taylorError) := by
  have hn : ‖(u : ℂ) * Complex.I‖ ≤ 1 := by simpa [norm_mul, Real.norm_eq_abs] using hab
  let p := ∑ j ∈ range 26, ((u : ℂ) * Complex.I)^j / (Nat.factorial j : ℂ)
  have herr : ‖Complex.exp ((u : ℂ) * Complex.I) - p‖ ≤ 1 / (10 : ℝ)^25 := by
    apply (Complex.exp_bound hn (n := 26) (by decide)).trans
    calc
      _ ≤ 1 * ((Nat.succ 26 : ℕ) * ((Nat.factorial 26 : ℕ) * (26 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hn) (by positivity)
      _ ≤ _ := by norm_num [Nat.factorial]
  have hcos := (Complex.abs_re_le_norm (Complex.exp ((u : ℂ) * Complex.I) - p)).trans herr
  have hsin := (Complex.abs_im_le_norm (Complex.exp ((u : ℂ) * Complex.I) - p)).trans herr
  have hcoord := trig_coordinates u 13
  change p.re = _ ∧ p.im = _ at hcoord
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, Real.exp_zero, one_mul, hcoord.1, hcoord.2] at hcos hsin
  have hs := power_encloses a u 2 hu
  have hpoly (k : ℕ) := factorial_polynomial_encloses (power a 2) (u^2) 13
    (fun j => if j % 2 = 0 then 1 else -1) (fun j => 2*j+k) hs
  have hc := hpoly 0
  have hsin' := hpoly 1
  simp only [factorial_eq, sign_power, Int.cast_natCast, horner_range, Nat.add_zero] at hc hsin'
  exact ⟨add_taylor_error hc hcos, add_taylor_error (times_encloses a _ u _ hu hsin') hsin⟩

/-- Repeated squaring propagates the enclosure while doubling the exponential argument. -/
theorem exp_square_fold_encloses (indices : List ℕ) (a : Enclosure) (u : ℝ)
    (ha : Real.exp u ∈ enclosureInterval a) :
    Real.exp ((2 : ℝ)^indices.length * u) ∈ enclosureInterval (indices.foldl (fun y _ => times y y) a) := by
  induction indices generalizing a u with
  | nil => simpa using ha
  | cons i indices ih =>
    have h := times_encloses a a _ _ ha ha
    rw [← Real.exp_add, ← two_mul] at h
    simpa only [List.foldl_cons, List.length_cons, pow_succ, mul_assoc] using ih _ _ h

/-- Repeated double-angle steps propagate both trigonometric enclosures. -/
theorem trig_double_fold_encloses (indices : List ℕ) (a : Enclosure × Enclosure) (u : ℝ)
    (hc : Real.cos u ∈ enclosureInterval a.1) (hs : Real.sin u ∈ enclosureInterval a.2) :
    let p := indices.foldl (fun y _ => doubleAngle y) a
    let z := (2 : ℝ)^indices.length * u
    Real.cos z ∈ enclosureInterval p.1 ∧ Real.sin z ∈ enclosureInterval p.2 := by
  induction indices generalizing a u with
  | nil => simpa using And.intro hc hs
  | cons i indices ih =>
    have h := doubleAngle_encloses a.1 a.2 _ _ hc hs
    have hc' : Real.cos (2*u) ∈ enclosureInterval (doubleAngle a).1 := by
      rw [two_mul, Real.cos_add]
      exact h.1
    have hs' : Real.sin (2*u) ∈ enclosureInterval (doubleAngle a).2 := by
      rw [Real.sin_two_mul, mul_assoc, mul_comm (Real.sin u) (Real.cos u)]
      exact h.2
    simpa only [List.foldl_cons, List.length_cons, pow_succ, mul_assoc] using
      ih (doubleAngle a) (2*u) hc' hs'

end LeanLab.Pintz2018.MiddleFrequencyArithmetic847

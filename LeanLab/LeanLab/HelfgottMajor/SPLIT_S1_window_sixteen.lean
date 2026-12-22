import LeanLab.HelfgottMajor.DecompF3164
import LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
import LeanLab.HelfgottMajor.DirichletPowerCertificate748

/-!
# Split of `LEAF_window_empty_sixteen_F3164`, burst 20261129 S1, step F3164-window-split

The parent leaf of `DecompF3164` asks that a primitive `L(s, χ)` of conductor `16` have no strip
zero with `1 < Im ρ ≤ 2πe/16 ≈ 1.0675`. Helfgott, Major arcs for Goldbach's problem,
arXiv 1305.2897v4, Section 4.6 page 56, takes the zeros of small conductor from Platt's
rigorous verification [Pla11].

* PROVED, reused: `Feed1127LowZeroRightHalf.LFunction_one_sub_conj_eq_zero`, the reflection
  `ρ ↦ 1 - conj ρ` of strip zeros of a primitive `L(s, χ)`, from Mathlib's functional equation
  `IsPrimitive.completedLFunction_one_sub` and Schwarz reflection, Davenport, Multiplicative
  Number Theory, Chapter 9. It keeps `Im ρ` and sends `Re ρ` to `1 - Re ρ`.
* LEAF HARD `LEAF_rightHalf_window_sixteen_S1`: no zero with `1/2 ≤ Re ρ < 1`,
  `1 < Im ρ ≤ 2πe/16`, for primitive `χ` mod `16`, Platt's verification [Pla11] as cited at
  P0014 Section 4.6 page 56.
* PROVED `LEAF_window_empty_sixteen_F3164_split`: the parent statement, character for character.

Numerics, mpmath, burst-20261129: for each of the four primitive characters mod `16` the
argument principle on `[-1/2, 3/2] × [1, 2πe/16]` gives winding number `0`, with `|L| ≥ 0.55` on
the boundary, so the parent leaf is numerically TRUE.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The window height `2πe/16` is positive. -/
private lemma window_sixteen_height_pos_m4x9z (hq : q = 16) :
    0 < 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
  rw [hq]
  positivity

/-- On the window, `3 + a/q > 1` for each `a ∈ Icc 1 q`, so the Hurwitz shift base is above `1`. -/
private lemma em_shift_base_gt_one_m4x9z {a : ℕ} (ha : a ∈ Finset.Icc 1 q) (hq : q = 16) :
    (1 : ℝ) < (3 : ℝ) + (a : ℝ) / q := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
  rw [hq]
  have : (0 : ℝ) < (a : ℝ) / (16 : ℝ) := div_pos (by exact_mod_cast ha1) (by norm_num)
  linarith

/-- Each Dirichlet character value has norm at most one, for the weighted sum in the bound. -/
private lemma norm_chi_mul_rpow_le_m4x9z {χ : DirichletCharacter ℂ q} (a : ℕ) {σ : ℝ} :
    ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-σ - 1) ≤ ((3 : ℝ) + (a : ℝ) / q) ^ (-σ - 1) := by
  refine mul_le_of_le_one_left ?_ (χ.norm_le_one a)
  positivity

/-- The remainder side of the comparison is nonnegative on the hypotheses of the leaf. -/
private lemma em_bound_side_nonneg_m4x9z {s : ℂ} (hσ : (1 / 2 : ℝ) ≤ s.re) :
    0 ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) / (s.re + 1) := by
  have hσ1 : 0 < s.re + 1 := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
  have h2 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have h3 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 / (s.re + 1) :=
    div_nonneg h2 (by linarith)
  simpa [mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv] using
    mul_nonneg h3 hq0

private lemma pair_mul_toC_m4x9z (z w : ℚ × ℚ) : (((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) + ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  have h1 : ((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) = (z.1:ℂ)*(w.1:ℂ) - (z.2:ℂ)*(w.2:ℂ) := by push_cast; ring
  have h2 : ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) = (z.1:ℂ)*(w.2:ℂ) + (z.2:ℂ)*(w.1:ℂ) := by push_cast; ring
  rw [h1, h2]; ring_nf; simp [Complex.I_sq]; ring


private lemma pair_add_toC_m4x9z (z w : ℚ × ℚ) : (((z.1 + w.1 : ℚ) : ℂ) + ((z.2 + w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) + ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  push_cast; ring


private lemma pair_sub_toC_m4x9z (z w : ℚ × ℚ) : (((z.1 - w.1 : ℚ) : ℂ) + ((z.2 - w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  push_cast; ring


private lemma pair_scale_toC_m4x9z (r : ℚ) (z : ℚ × ℚ) : (((r*z.1 : ℚ) : ℂ) + ((r*z.2 : ℚ) : ℂ) * Complex.I) = (r : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) := by
  push_cast; ring


private lemma pair_pow_toC_m4x9z (z : ℚ × ℚ) (n : ℕ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    (((gpow z n).1 : ℂ) + ((gpow z n).2 : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))^n := by
  dsimp only; induction n with
  | zero => norm_num
  | succ n ih =>
    simp only []; rw [pair_mul_toC_m4x9z]; rw [ih, pow_succ]; ring


private lemma log_series_error_m4x9z {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    |Real.log n - (l : ℝ)| ≤ 1 / 10000000 := by
  let b := Nat.clog 2 n; let x : ℚ := 1 - (n : ℚ) / 2^b; let u : ℚ := b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9; change |Real.log n - (l : ℝ)| ≤ 1 / 10000000; have htab : ∀ j : Fin 513, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2^(Nat.clog 2 j.val) ∧
      2^(Nat.clog 2 j.val) ≤ 2*j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, by omega⟩ hn; change b ≤ 9 at hb; change n ≤ 2^b at hl; change 2^b ≤ 2*n at hh; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2^b := by exact_mod_cast hl
  have hbh : (2 : ℝ)^b ≤ 2*n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2^b := by simp [x]
  have hx0 : 0 ≤ (x : ℝ) := by rw [hxr]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbl)
  have hx2 : (x : ℝ) ≤ 1 / 2 := by
    rw [hxr]; have : (1/2 : ℝ) ≤ n / 2^b := (le_div_iff₀ (by positivity)).mpr (by linarith); linarith
  have he := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ))
    (by rw [abs_of_nonneg hx0]; linarith) 30
  rw [abs_of_nonneg hx0] at he; have he' : ((x : ℝ) ^ 31) / (1 - (x : ℝ)) ≤ 1 / 100000000 := by
    apply (div_le_iff₀ (by linarith)).mpr; have hp := pow_le_pow_left₀ hx0 hx2 31; norm_num at hp; linarith
  have heq : Real.log (1 - (x : ℝ)) = Real.log n - b * Real.log 2 := by
    rw [hxr, sub_sub_cancel, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  rw [heq] at he; have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10:ℚ)^9*u); have hfloor' := Int.lt_floor_add_one ((10:ℚ)^9*u); have hround : l ≤ u ∧ u < l + 1 / 10^9 := by
    dsimp only [l]; constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (l : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (l : ℝ) + 1 / 10^9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < ((l + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi; exact hi
  obtain ⟨hlo, hup⟩ := abs_le.mp (he.trans he'); have h2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b); have h2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b); rw [abs_le]; constructor <;> linarith [hround'.1, hround'.2, Nat.cast_nonneg (α := ℝ) b]


private lemma logC_eq_series_check_m4x9z (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    l = logC n := by
  interval_cases n <;> decide +kernel


private theorem logC_bound_m4x9z (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) : |Real.log n - (((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℚ) : ℝ)| ≤ 1 / 100000 := by
  have h1 := log_series_error_m4x9z (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_m4x9z n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith


private lemma exp_483_le_m4x9z : Real.exp (360 / 1000 : ℝ) ≤ 5 / 3 := by
  have h := Real.exp_bound (x := (360 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide); rw [abs_le] at h; have hsum_eq : (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 + 360/1000 + (360/1000)^2/2 + (360/1000)^3/6 + (360/1000)^4/24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum : (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) ≤ 166 / 100 := by
    rw [hsum_eq]; norm_num
  have hcoefb : (((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) = 1 / 100 := by
    norm_num [Nat.factorial]
  have hpow : |(360 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) ≤ 1 / 1500 := by
    rw [hcoefb]; norm_num
  have h2 := h.2; rw [show (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (↑m.factorial : ℝ)) =
      ∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / ((m.factorial : ℕ) : ℝ) from rfl] at h2
  have hbr : (360 / 1000 : ℝ) ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) =
      |(360 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) := by
    rw [abs_of_nonneg (by norm_num)]
  linarith [h2, hsum, hpow, hbr]


private lemma norm_exp_neg_mul_le_m4x9z (w : ℂ) (l : ℝ) (hw : ‖w‖ ≤ 72 / 1000) (hl3 : |l| ≤ 5) : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := by
  rw [Complex.norm_exp]; have hre : (-w * (l : ℂ)).re ≤ ‖w‖ * |l| := by
    have h1 := Complex.re_le_norm (-w * (l : ℂ)); rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
  have h2 : ‖w‖ * |l| ≤ 72 / 1000 * 5 := by
    have := abs_nonneg l; nlinarith [norm_nonneg w]
  calc Real.exp (-w * (l : ℂ)).re ≤ Real.exp (‖w‖ * |l|) := Real.exp_le_exp.mpr hre
    _ ≤ Real.exp (360 / 1000 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 5 / 3 := exp_483_le_m4x9z


private lemma exp_poly_error_m4x9z (z : ℂ) (hz : ‖z‖ ≤ 360 / 1000) : ‖Complex.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ)‖ ≤ 1 / 3500 := by
  have h := Complex.exp_bound (x := z) (by linarith) (n := 9) (by decide); refine h.trans ?_; have hzpow : ‖z‖ ^ 9 ≤ (360 / 1000 : ℝ) ^ 9 := by
    exact pow_le_pow_left₀ (norm_nonneg z) hz 9
  have hcoef : ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹))) ≤ 1 / 300000 := by
    norm_num [Nat.factorial]
  calc ‖z‖ ^ 9 * ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹)))
      ≤ (360 / 1000 : ℝ) ^ 9 * (1 / 300000) := by
        exact mul_le_mul hzpow hcoef (by positivity) (by positivity)
    _ ≤ 1 / 3500 := by norm_num


private lemma exp_lip_le_m4x9z (w : ℂ) (lb l : ℝ) (hw : ‖w‖ ≤ 72 / 1000) (hl : |lb - l| ≤ 1 / 100000) (hl3 : |l| ≤ 5) : ‖Complex.exp (-w * (lb : ℂ)) - Complex.exp (-w * (l : ℂ))‖ ≤ 1 / 100000 := by
  set z0 : ℂ := -w * (l : ℂ); set z1 : ℂ := -w * (lb : ℂ); have hzd : ‖z1 - z0‖ ≤ 72 / 1000 * (1 / 100000) := by
    have e : z1 - z0 = -w * ((lb - l : ℝ) : ℂ) := by
      simp only [z0, z1, Complex.ofReal_sub]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hw hl (abs_nonneg _) (by norm_num)
  have hclose : ‖z1 - z0‖ < 1 := by linarith
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl z0 z1 hclose; have hz0 : ‖Complex.exp z0‖ ≤ 5 / 3 := norm_exp_neg_mul_le_m4x9z w l hw hl3; have hbound : ‖Complex.exp z1 - Complex.exp z0‖ ≤
      (1 + 1) * (5 / 3) * (72 / 1000 * (1 / 100000)) := by
    refine hdiff.trans ?_; have hz0non : 0 ≤ ‖Complex.exp z0‖ := norm_nonneg _; have hdist : 0 ≤ ‖z1 - z0‖ := norm_nonneg _
    calc (1 + 1) * ‖Complex.exp z0‖ * ‖z1 - z0‖
        ≤ (1 + 1) * (5 / 3) * (72 / 1000 * (1 / 100000)) := by
          gcongr
    _ = _ := rfl
  have hswap := norm_sub_rev (Complex.exp z1) (Complex.exp z0); have hfin : (1 + 1 : ℝ) * (5 / 3) * (72 / 1000 * (1 / 100000)) ≤ 1 / 100000 := by norm_num
  linarith


private lemma nat_cpow_split_m4x9z (b : ℕ) (hb : 0 < b) (s0 w : ℂ) : (b : ℂ)^(-(s0 + w)) = (b : ℂ)^(-s0) * Complex.exp (-w * (Real.log b : ℂ)) := by
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hlog : Complex.log (b : ℂ) = (Real.log b : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg b)]
  rw [Complex.cpow_def_of_ne_zero hbne, Complex.cpow_def_of_ne_zero hbne, hlog]; rw [← Complex.exp_add]; congr 1; ring


private lemma power_term_error_m4x9z (b : ℕ) (hb1 : 1 ≤ b) (s0 w : ℂ) (hs0 : 0 ≤ s0.re) (hw : ‖w‖ ≤ 72 / 1000) (B : ℂ) (hB : ‖(b : ℂ)^(-s0) - B‖ ≤ 1 / 1000) (l : ℝ) (hl : |Real.log b - l| ≤ 1 / 100000) (hl3 : |l| ≤ 5) : ‖(b : ℂ)^(-(s0 + w)) - B * (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ ≤ 1 / 500 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1); have hbase_norm : ‖(b : ℂ)^(-s0)‖ ≤ 1 := by
    have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
    rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
  set E : ℂ := Complex.exp (-w * (Real.log b : ℂ)); set E0 : ℂ := Complex.exp (-w * (l : ℂ)); set P : ℂ := ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ); have hlz : ‖-w * (l : ℂ)‖ ≤ 360 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (72 / 1000) * 5 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 360 / 1000 := by norm_num
  have hE0norm : ‖E0‖ ≤ 5 / 3 := norm_exp_neg_mul_le_m4x9z w l hw hl3; have hlip : ‖E - E0‖ ≤ 1 / 100000 := exp_lip_le_m4x9z w (Real.log b) l hw hl hl3; have herr : ‖E0 - P‖ ≤ 1 / 3500 := exp_poly_error_m4x9z (-w * (l : ℂ)) hlz; have hPnorm : ‖P‖ ≤ 17 / 10 := by
    have htri : ‖P‖ ≤ ‖E0‖ + ‖E0 - P‖ := by
      calc ‖P‖ = ‖E0 - (E0 - P)‖ := by congr 1; ring
        _ ≤ ‖E0‖ + ‖E0 - P‖ := norm_sub_le _ _
    linarith
  have hsplit : (b : ℂ)^(-(s0 + w)) - B * P =
      (b : ℂ)^(-s0) * (E - E0) + (b : ℂ)^(-s0) * (E0 - P) + ((b : ℂ)^(-s0) - B) * P := by
    rw [nat_cpow_split_m4x9z b hb s0 w]; dsimp only [E, E0, P]; ring
  rw [hsplit]; refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc ‖(b : ℂ)^(-s0) * (E - E0)‖ + ‖(b : ℂ)^(-s0) * (E0 - P)‖ + ‖((b : ℂ)^(-s0) - B) * P‖
      ≤ 1 * (1 / 100000) + 1 * (1 / 3500) + (1 / 1000) * (17 / 10) := by
        rw [norm_mul, norm_mul, norm_mul]; gcongr
    _ ≤ 1 / 500 := by norm_num


private lemma geom_tail_m4x9z (x w : ℂ) (hx : x ≠ 0) (hxw : x + w ≠ 0) (N : ℕ) : (x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) = (-w)^(N + 1) / (x^(N + 1) * (x + w)) := by
  induction N with
  | zero =>
      simp; field_simp [hx, hxw]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ]; have hxN : x^(N + 2) ≠ 0 := pow_ne_zero _ hx
      calc (x + w)⁻¹ - (∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) + (-w)^(N + 1) / x^(N + 1 + 1))
          = ((x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1)) - (-w)^(N + 1) / x^(N + 2) := by ring
        _ = (-w)^(N + 1) / (x^(N + 1) * (x + w)) - (-w)^(N + 1) / x^(N + 2) := by rw [ih]
        _ = (-w)^(N + 1 + 1) / (x^(N + 1 + 1) * (x + w)) := by
              field_simp [hx, hxw, hxN]; ring


private lemma R_taylor_tail_m4x9z (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (w : ℂ) (hw : ‖w‖ ≤ 72 / 1000) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let M : ℕ := 3*q + a
    let A : ℂ := (M : ℂ) / (q : ℂ)
    let B : ℂ := (q : ℂ) / (12 * (M : ℂ))
    let x : ℂ := s0 - 1
    let Rpoly : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) + 1 / 2 + B * (s0 + w)
    ‖(A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly‖ ≤ 1 / 2000 := by
  intro s0 M A B x Rpoly; have hx : x ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp [x, s0] at him; linarith [ht1]
  have hxge : (1 : ℝ) ≤ ‖x‖ := by
    have hsq : (1 : ℝ)^2 ≤ ‖x‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre : x.re = (σ : ℝ) - 1 := by simp [x, s0]
      have him : x.im = (t : ℝ) := by simp [x, s0]
      rw [hre, him]; have ht1' : (1 : ℝ) ≤ (t : ℝ) := by
        have h2 : (((1 : ℚ) : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        norm_num at h2 ⊢; exact h2
      nlinarith [sq_nonneg ((σ:ℝ)-1)]
    nlinarith [norm_nonneg x]
  have hxwge : (9 / 10 : ℝ) ≤ ‖x + w‖ := by
    have h := norm_add_le (x + w) (-w); rw [add_neg_cancel_right, norm_neg] at h; linarith
  have hxw : x + w ≠ 0 := by
    intro h; rw [h, norm_zero] at hxwge; norm_num at hxwge
  have hAnorm : ‖A‖ ≤ 5 := by
    have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hMle : (M : ℝ) ≤ 4 * (q : ℝ) := by
      have : (M:ℕ) ≤ 4*q := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hdiff : (A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly =
      A * ((x + w)⁻¹ - ∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) := by
    have hxw' : s0 + w - 1 = x + w := by simp [x, s0]; ring
    rw [hxw']; dsimp only [Rpoly]; ring
  rw [hdiff, geom_tail_m4x9z x w hx hxw 8]; have hquotnorm : ‖(-w)^9 / (x^9 * (x + w))‖ = ‖w‖^9 / (‖x‖^9 * ‖x + w‖) := by
    simp only [norm_div, norm_pow, norm_mul, norm_neg]
  have hxpos : 0 < ‖x‖ := by linarith
  have hxwpos : 0 < ‖x + w‖ := by linarith
  have hwpow : ‖w‖^9 ≤ (72 / 1000)^9 := by gcongr
  have hxpow : (1 : ℝ)^9 ≤ ‖x‖^9 := by gcongr
  have hden : (1 : ℝ)^9 * (9 / 10) ≤ ‖x‖^9 * ‖x + w‖ := by gcongr
  have hnumden : ‖w‖^9 / (‖x‖^9 * ‖x + w‖) ≤
      (72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact mul_le_mul hwpow hden (by positivity) (by positivity)
  have hnum : ‖A * ((-w)^9 / (x^9 * (x + w)))‖ ≤
      (5:ℝ) * ((72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10))) := by
    rw [norm_mul, hquotnorm]; exact mul_le_mul hAnorm hnumden (by positivity) (by norm_num)
  have hfin : (5:ℝ) * ((72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10))) ≤ 1 / 2000 := by norm_num
  exact hnum.trans hfin


private lemma nat_cpow_norm_le_one_m4x9z (b : ℕ) (hb1 : 1 ≤ b) (z : ℂ) (hz : 0 ≤ z.re) : ‖(b : ℂ)^(-z)‖ ≤ 1 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
  rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)


private lemma E8_norm_le_m4x9z (w : ℂ) (hw : ‖w‖ ≤ 72 / 1000) (l : ℝ) (hl3 : |l| ≤ 5) : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 17 / 10 := by
  have hlz : ‖-w * (l : ℂ)‖ ≤ 360 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (72 / 1000) * 5 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 360 / 1000 := by norm_num
  have hE0 : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := norm_exp_neg_mul_le_m4x9z w l hw hl3; have herr : ‖Complex.exp (-w * (l : ℂ)) - ∑ m ∈ Finset.range 9,
      (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 1 / 3500 :=
    exp_poly_error_m4x9z (-w * (l : ℂ)) hlz
  have htri : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤
      ‖Complex.exp (-w * (l : ℂ))‖ + ‖Complex.exp (-w * (l : ℂ)) -
        ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ := by
    have h := norm_sub_le (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))
      (Complex.exp (-w * (l : ℂ)))
    calc ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖
        = ‖Complex.exp (-w * (l : ℂ)) - (Complex.exp (-w * (l : ℂ)) -
          ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ := by
            congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith


private lemma Rcomplex_norm_le_m4x9z (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) : ‖((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ)))‖ ≤ 6 := by
  set M : ℕ := 3*q + a; set A : ℂ := (M : ℂ) / (q : ℂ); set B : ℂ := (q : ℂ) / (12 * (M : ℂ)); have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hAnorm : ‖A‖ ≤ 5 := by
    have hMle : (M : ℝ) ≤ 4 * (q : ℝ) := by
      have : (M:ℕ) ≤ 4*q := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hBnorm : ‖B‖ ≤ 1 / 36 := by
    simp only [B]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp
    have h12 : ‖(12:ℂ) * (M:ℂ)‖ = 12 * (M:ℝ) := by
      rw [norm_mul]; norm_num
    rw [h12, hqn, div_le_iff₀ (by positivity)]; have hMge : (3 * (q:ℝ)) ≤ (M:ℝ) := by
      have : 3*q ≤ M := by omega
      exact_mod_cast this
    have hqpos' : (0:ℝ) < q := by positivity
    nlinarith
  have hxnorm : (1:ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.im_le_norm (s - 1); have h' : s.im ≤ ‖s - 1‖ := by simpa using h
    linarith
  have hsnorm : ‖s‖ ≤ 6 := by
    have hsq : ‖s‖^2 ≤ 36 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre1 : s.re^2 ≤ 1 := by nlinarith
      have him2 : s.im^2 ≤ (57/10)^2 := by
        have : 0 ≤ s.im := by linarith
        nlinarith [sq_nonneg (s.im - 57/10)]
      nlinarith
    nlinarith [norm_nonneg s]
  have hdiff : ((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))) =
      A * (s - 1)⁻¹ + 1 / 2 + B * s := by
    simp only [A, B]; ring
  rw [hdiff]; have h1 : ‖A * (s - 1)⁻¹‖ ≤ 5 := by
    rw [norm_mul, norm_inv]; have hpos : 0 < ‖s - 1‖ := by linarith
    have hinv : ‖s - 1‖⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hpos]; exact hxnorm
    have := mul_le_mul hAnorm hinv (by positivity) (by norm_num); linarith
  have h2 : ‖B * s‖ ≤ 1 / 6 := by
    rw [norm_mul]; have := mul_le_mul hBnorm hsnorm (norm_nonneg s) (by norm_num); linarith
  calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
      ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖B * s‖ := by
        calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
            ≤ ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
          _ ≤ (‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖B * s‖ := by
                have := norm_add_le (A * (s - 1)⁻¹) (1 / 2 : ℂ); linarith
    _ ≤ 5 + 1 / 2 + 1 / 6 := by
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith [h1, h2]
    _ ≤ 6 := by norm_num


private lemma term_poly_error_m4x9z (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |l n| ≤ 5) (ca : ℂ) (hca : ‖ca‖ ≤ 1) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℂ := (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    ‖ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))) - ca * Tpoly‖ ≤ 19 / 1000 := by
  intro s0 w E8 Tpoly; have hwdef : w = s - s0 := rfl; have hw : ‖w‖ ≤ 72 / 1000 := by simpa [w] using hcell
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast (le_trans (by norm_num : (0:ℚ) ≤ 1/2) hσ0)
  have hs_eq : s = s0 + w := by simp [w]
  set M : ℕ := 3*q + a; have hM1 : 1 ≤ M := by omega
  have hM64 : M ≤ 64 := by omega
  have hM2 : 2 ≤ M := by omega
  have base_bounds : ∀ n : ℕ, n < 3 →
      (1 ≤ q*n+a ∧ q*n+a ≤ 64) ∧
      ‖(((q*n+a : ℕ) : ℂ))^(-s0) - B (q*n+a)‖ ≤ 1 / 1000 ∧
      |Real.log ((q*n+a : ℕ)) - l (q*n+a)| ≤ 1 / 100000 ∧ |l (q*n+a)| ≤ 5 := by
    intro n hn; have hb1 : 1 ≤ q*n+a := by
      have hqn0 : 0 ≤ q*n := by positivity
      omega
    have hb64 : q*n+a ≤ 64 := by
      have hqn2 : q*n ≤ 2*q := by nlinarith [hq, hn]
      omega
    refine ⟨⟨hb1,hb64⟩, ?_, ?_, ?_⟩
    · by_cases hb : q*n+a = 1
      · rw [hb]
        rw [hB1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hB (q*n+a) hb2 hb64
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl (q*n+a) hb2 hb64
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl3 (q*n+a) hb2 hb64
  have hpow_sum : ‖(∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))‖ ≤ 3 / 500 := by
    rw [← Finset.sum_sub_distrib]; have hterm : ∀ n ∈ Finset.range 3,
        ‖(((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖ ≤ 1 / 500 := by
      intro n hn; obtain ⟨⟨hb1,hb64⟩, hBn, hln, hl3n⟩ := base_bounds n (Finset.mem_range.mp hn); rw [hs_eq]; dsimp only [E8]; exact power_term_error_m4x9z (q*n+a) hb1 s0 w hs0re hw (B (q*n+a)) hBn (l (q*n+a)) hln hl3n
    calc ‖∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖
        ≤ ∑ n ∈ Finset.range 3, ‖((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range 3, (1 / 500 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 / 500 := by norm_num
  have hMbound : ‖(M : ℂ)^(-s0) - B M‖ ≤ 1 / 1000 := hB M hM2 hM64; have hlM : |Real.log M - l M| ≤ 1 / 100000 := hl M hM2 hM64; have hl3M : |l M| ≤ 5 := hl3 M hM2 hM64; have hpowM : ‖(M : ℂ)^(-s) - B M * E8 M‖ ≤ 1 / 500 := by
    have h := power_term_error_m4x9z M hM1 s0 w hs0re hw (B M) hMbound (l M) hlM hl3M; rw [hs_eq]; dsimp only [E8]; exact h
  have hRle : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
      (q : ℂ) * s / (12 * (M : ℂ))))‖ ≤ 6 := by
    have h := Rcomplex_norm_le_m4x9z q a hq hq16 ha1 haq hsre0 hsre1 hsim0 hsimT; simpa [M] using h
  have hRtail : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
      (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))‖ ≤ 1 / 2000 := by
    have h := R_taylor_tail_m4x9z q a hq hq16 ha1 haq σ t hσ0 hσ1 ht1 ht6 w hw; have e : (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)) =
        ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (s0 + w - 1)⁻¹ -
          ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))))) := by
      rw [hs_eq]; simp [M]; ring
    rw [e]; simpa [M, s0] using h
  have hE8M : ‖E8 M‖ ≤ 17 / 10 := by
    dsimp only [E8]; exact E8_norm_le_m4x9z w hw (l M) hl3M
  have hBM : ‖B M‖ ≤ 11 / 10 := by
    have hbase : ‖(M : ℂ)^(-s0)‖ ≤ 1 := nat_cpow_norm_le_one_m4x9z M hM1 s0 hs0re; have h2 : B M = (M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M) := by ring
    calc ‖B M‖ = ‖(M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M)‖ := congrArg norm h2
      _ ≤ ‖(M : ℂ)^(-s0)‖ + ‖(M : ℂ)^(-s0) - B M‖ := norm_sub_le _ _
      _ ≤ 11 / 10 := by linarith
  have hBE8 : ‖B M * E8 M‖ ≤ 187 / 100 := by
    rw [norm_mul]; have := mul_le_mul hBM hE8M (norm_nonneg _) (by norm_num); linarith
  have hcorr : ‖(((M : ℂ)^(-s)) *
        (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
      (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))‖ ≤ 13 / 1000 := by
    have hRpoly_eq : ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s =
        ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w) := by rw [← hs_eq]
    rw [hRpoly_eq]; have hsplit : ((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) =
        ((M : ℂ)^(-s) - B M * E8 M) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
        (B M * E8 M) *
          ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
          (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
            1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) := by ring
    rw [hsplit]
    calc ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
          (B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
        ≤ ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖ +
          ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖ := norm_add_le _ _
      _ ≤ (1 / 500) * 6 + (187 / 100) * (1 / 2000) := by
          have hm1 : ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖
              ≤ (1 / 500) * 6 := by
            rw [norm_mul]; exact mul_le_mul hpowM hRle (norm_nonneg _) (by norm_num)
          have hm2 : ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
              ≤ (187 / 100) * (1 / 2000) := by
            rw [norm_mul]; exact mul_le_mul hBE8 hRtail (norm_nonneg _) (by norm_num)
          exact add_le_add hm1 hm2
      _ ≤ 13 / 1000 := by norm_num
  have hX : ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) ) -
      ((∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) =
      ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
        (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))) +
      ((((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) := by ring
  have hnorm : ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      Tpoly)‖ ≤ 19 / 1000 := by
    have hT : Tpoly = (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s)) := by
      dsimp only [Tpoly, M]
    rw [hT, hX]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 3 / 500 + 13 / 1000 := add_le_add hpow_sum hcorr
      _ ≤ 19 / 1000 := by norm_num
  have hcaX : ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      ca * Tpoly = ca * (((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly) := by ring
  rw [hcaX, norm_mul]; have : ‖ca‖ * ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly)‖
      ≤ 1 * (19 / 1000) := by
    exact mul_le_mul hca hnorm (norm_nonneg _) (by norm_num)
  linarith


private lemma poly_approx_aux_m4x9z (q : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ca : ℕ → ℂ) (hca : ∀ a : ℕ, 1 ≤ a → a ≤ q → ‖ca a‖ ≤ 1) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |l n| ≤ 5) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    let Tactual : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))
    ‖(∑ a ∈ Finset.Icc 1 q, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 q, ca a * Tpoly a)‖ ≤ (q : ℝ) * (19 / 1000) := by
  intro s0 w E8 Tpoly Tactual; have hterm : ∀ a ∈ Finset.Icc 1 q,
      ‖ca a * Tactual a - ca a * Tpoly a‖ ≤ 19 / 1000 := by
    intro a ha; obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha; exact term_poly_error_m4x9z q a hq hq16 ha1 haq σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsimT hcell
      B l hB hB1 hl hl1 hl3 (ca a) (hca a ha1 haq)
  have hsplit : (∑ a ∈ Finset.Icc 1 q, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 q, ca a * Tpoly a) =
      ∑ a ∈ Finset.Icc 1 q, (ca a * Tactual a - ca a * Tpoly a) := by
    rw [Finset.sum_sub_distrib]
  rw [hsplit]; refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.Icc 1 q, ‖ca a * Tactual a - ca a * Tpoly a‖
      ≤ ∑ _a ∈ Finset.Icc 1 q, (19 / 1000 : ℝ) := Finset.sum_le_sum hterm
    _ = (q : ℝ) * (19 / 1000) := by
      simp [Finset.sum_const, nsmul_eq_mul]


private lemma pair_sum_toC_m4x9z {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) : (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) = ∑ i ∈ s, (((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have hL : ((((f a + s.sum f).1 : ℚ) : ℂ) + ((f a + s.sum f).2 : ℚ) * Complex.I) =
          (((f a).1 : ℂ) + ((f a).2 : ℂ) * Complex.I) +
            (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) := by
        exact pair_add_toC_m4x9z (f a) (s.sum f)
      rw [hL, ← ih]


private lemma logC_bound_tight_m4x9z (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) : |Real.log n - ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ)| ≤ 1 / 10000000 := by
  have h1 := log_series_error_m4x9z (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_m4x9z n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith


private lemma round9_coord_m4x9z (u : ℚ) : |(u : ℝ) - (((⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℝ)| ≤ 1 / 1000000000 := by
  let r : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9; change |(u : ℝ) - (r : ℝ)| ≤ 1 / 1000000000; have hl : r ≤ u := by
    dsimp only [r]; apply (div_le_iff₀ (by norm_num : (0:ℚ) < (10:ℚ)^9)).mpr; rw [mul_comm u]; exact Int.floor_le _
  have hh : u < r + (1:ℚ) / 1000000000 := by
    dsimp only [r]; have h := Int.lt_floor_add_one ((10:ℚ)^9 * u); have h' : (10:ℚ)^9 * u < (⌊(10:ℚ)^9 * u⌋ : ℚ) + 1 := by exact_mod_cast h
    rw [← sub_pos] at h' ⊢; have hd : (0:ℚ) < (10:ℚ)^9 := by norm_num
    field_simp [hd]; nlinarith [h']
  have hl' : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hl
  have hh' : (u : ℝ) < (r : ℝ) + 1 / 1000000000 := by
    have hcast : ((r + (1:ℚ) / 1000000000 : ℚ) : ℝ) = (r : ℝ) + 1 / 1000000000 := by
      push_cast; ring
    rw [← hcast]; exact_mod_cast hh
  have hu : (0:ℝ) ≤ (u:ℝ) - (r:ℝ) := by linarith
  rw [abs_of_nonneg hu]; linarith


private lemma round9_pair_error_m4x9z (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) + (((⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) * Complex.I))‖ ≤ 2 / 1000000000 := by
  let r1 : ℚ := (⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9; let r2 : ℚ := (⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9; change ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I))‖ ≤ 2 / 1000000000; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).re =
      (z.1 : ℝ) - (r1 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).im =
      (z.2 : ℝ) - (r2 : ℝ) := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hre, him]; have h1 := round9_coord_m4x9z z.1; have h2 := round9_coord_m4x9z z.2; change |(z.1:ℝ) - (r1:ℝ)| ≤ _ at h1; change |(z.2:ℝ) - (r2:ℝ)| ≤ _ at h2; linarith


private lemma chain_sq_step_m4x9z (u v w : ℂ) (e : ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1 + 1/1000) (he : ‖u - v‖ ≤ e) (hw : ‖v^2 - w‖ ≤ 2/1000000000) : ‖u^2 - w‖ ≤ (201/100 : ℝ) * e + 2/1000000000 := by
  have h1 : ‖u^2 - v^2‖ ≤ (201/100 : ℝ) * e := by
    have hid : u^2 - v^2 = (u - v) * (u + v) := by ring
    rw [hid, norm_mul]; have huv : ‖u + v‖ ≤ 2 + 1/1000 := by
      have h := norm_add_le u v; linarith
    have he0 : 0 ≤ e := le_trans (norm_nonneg _) he; have hvn : 0 ≤ ‖u - v‖ := norm_nonneg _; nlinarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (u^2) (v^2) w; linarith


private lemma baseT_map32_m4x9z (n : ℕ) (σ t : ℚ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
  intro gmul gscale gpow logC baseT s0; have hsum : (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) := by
    simp only [baseT]; rw [pair_sum_toC_m4x9z]
  rw [hsum]; refine Finset.sum_congr rfl ?_; intro j hj; have hscale : ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) =
      ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).1 : ℂ) +
        ((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).2 : ℂ) * Complex.I)) := by
    exact pair_scale_toC_m4x9z _ _
  rw [hscale]; have hpow := pair_pow_toC_m4x9z (-σ * (logC n / 32), -t * (logC n / 32)) j; dsimp only at hpow; rw [hpow]; have hbase : (((-σ * (logC n / 32) : ℚ) : ℂ) + ((-t * (logC n / 32) : ℚ) : ℂ) * Complex.I) =
      (-s0) * (((logC n : ℚ) : ℂ) / 32) := by
    simp only [s0]; push_cast; ring
  have hbase2 : (-s0) * (((logC n : ℚ) : ℂ) / 32) =
      (-s0) * ((((logC n : ℚ) : ℝ) / 32 : ℂ)) := by
    push_cast; ring
  rw [hbase, hbase2]; rw [show (((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (((j.factorial : ℕ) : ℂ))⁻¹ by
    push_cast; rfl]
  ring


private lemma base_chain_approx32_m4x9z (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) (σ t : ℚ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht0 : -11/10 ≤ t) (ht1 : t ≤ 11 / 10) (B : ℚ × ℚ) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2);
    let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1);
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2);
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let round9 := fun x : ℚ => (⌊(10:ℚ)^9 * x⌋ : ℚ)/(10:ℚ)^9;
    let rpair := fun z : ℚ×ℚ => (round9 z.1, round9 z.2);
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0;
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j));
    let c : ℚ := 99999999/100000000;
    let r0 := rpair (gscale c (baseT n σ t));
    let r1 := rpair (gmul r0 r0);
    let r2 := rpair (gmul r1 r1);
    let r3 := rpair (gmul r2 r2);
    let r4 := rpair (gmul r3 r3);
    let r5 := rpair (gmul r4 r4);
    B = r5 →
    ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B.1 : ℂ) + (B.2 : ℂ) * Complex.I))‖ ≤ 1 / 50000 := by
  intro gadd gmul gscale gpow round9 rpair logC baseT c r0 r1 r2 r3 r4 r5 hB; let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set lR : ℝ := ((logC n : ℚ) : ℝ); have hlog : |Real.log n - lR| ≤ 1 / 10000000 := by
    have h := logC_bound_tight_m4x9z n hn2 hn64; simpa [lR, logC] using h
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast hσ0
  have hσle1 : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ1
  have ht0' : -(11/10 : ℝ) ≤ (t : ℝ) := by
    have h : ((-11/10 : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    norm_num at h ⊢; exact h
  have ht1' : (t : ℝ) ≤ 11/10 := by
    have h : (t : ℝ) ≤ ((11/10 : ℚ) : ℝ) := by exact_mod_cast ht1
    norm_num at h ⊢; exact h
  have hs0sq : ‖s0‖^2 ≤ (8/5 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have hre : s0.re = (σ : ℝ) := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him]; nlinarith [sq_nonneg ((σ:ℝ)), sq_nonneg ((t:ℝ)),
      sq_nonneg ((σ:ℝ) - 1), sq_nonneg ((t:ℝ) - 11/10), sq_nonneg ((t:ℝ) + 11/10)]
  have hs0norm : ‖s0‖ ≤ 8/5 := by nlinarith [norm_nonneg s0]
  have hl69 : (69 / 100 : ℝ) ≤ lR := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hl_nonneg : 0 ≤ lR := by linarith
  have hl3 : lR ≤ 5 := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hznorm : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ≤ (0.6 : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl_nonneg]
    have h32 : ‖((32:ℕ):ℂ)‖ = 32 := by norm_num
    rw [h32]
    calc ‖s0‖ * lR / 32 ≤ (8/5) * 5 / 32 := by
          apply div_le_div_of_nonneg_right ?_ (by norm_num); exact mul_le_mul hs0norm hl3 hl_nonneg (by norm_num)
      _ ≤ (0.6 : ℝ) := by norm_num
  set P : ℂ := ∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ); set A : ℂ := (c : ℂ) * P; have hPmap : TC (baseT n σ t) = P := by
    have h := baseT_map32_m4x9z n σ t; have h' : TC (baseT n σ t) =
        ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
      dsimp only [TC]; exact h
    rw [h']; dsimp only [P, lR]; push_cast; ring_nf
  have hPnorm : ‖P‖ ≤ 1 + 2/1000000000 := by
    have hExp := Complex.exp_bound (x := (-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) (by linarith [hznorm]) (n := 10) (by decide); have hP : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ ≤ 2/1000000000 := by
      refine hExp.trans ?_; have hzpow10 : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (norm_nonneg _) hznorm 10
      have hcoefpos : (0:ℝ) ≤ (((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)) := by positivity
      calc ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)))
          ≤ (0.6 : ℝ) ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹))) := by
            exact mul_le_mul_of_nonneg_right hzpow10 hcoefpos
        _ ≤ 2/1000000000 := by norm_num [Nat.factorial]
    have hzre : ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)).re ≤ 0 := by
      have heq : (-s0) * (lR : ℂ) / ((32:ℕ):ℂ) =
          ((-((σ : ℝ) * lR / 32) : ℝ) : ℂ) + ((-((t : ℝ) * lR / 32) : ℝ) : ℂ) * Complex.I := by
        simp only [s0]; push_cast; ring
      rw [heq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, mul_one, Complex.add_im]
      have hσnn : (0:ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ0
      have : 0 ≤ (σ : ℝ) * lR / 32 := by positivity
      linarith
    have hE : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hzre
    have htri := norm_sub_le (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))) P; have : ‖P‖ ≤ ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ +
        ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ := by
      calc ‖P‖ = ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) -
            (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hA_le : ‖A‖ ≤ 1 := by
    have hcnorm : ‖(c : ℂ)‖ = (99999999:ℝ)/100000000 := by
      have hcval : (c : ℂ) = (((99999999:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    simp only [A, norm_mul, hcnorm]; nlinarith [hPnorm]
  have hmul : TC (gscale c (baseT n σ t)) = A := by
    have hs := pair_scale_toC_m4x9z c (baseT n σ t); rw [show TC (gscale c (baseT n σ t)) = (c:ℂ) * TC (baseT n σ t) from by
      dsimp only [TC, gscale]; exact pair_scale_toC_m4x9z c (baseT n σ t)]
    rw [hPmap]
  have hstep : ∀ (r s : ℚ × ℚ), s = rpair (gmul r r) → ‖TC r ^ 2 - TC s‖ ≤ 2/1000000000 := by
    intro r s hs; rw [hs]; have hm : TC (gmul r r) = TC r * TC r := by
      dsimp only [TC, gmul]; exact pair_mul_toC_m4x9z r r
    have hrnd : ‖TC (gmul r r) - TC (rpair (gmul r r))‖ ≤ 2/1000000000 := by
      have h := round9_pair_error_m4x9z (gmul r r); simpa [TC, rpair, round9] using h
    rw [sq, ← hm]; exact hrnd
  have he0 : ‖A - TC r0‖ ≤ 2/1000000000 := by
    have h := round9_pair_error_m4x9z (gscale c (baseT n σ t)); have h' : ‖TC (gscale c (baseT n σ t)) - TC (rpair (gscale c (baseT n σ t)))‖ ≤ 2/1000000000 := by
      dsimp only [TC, rpair, round9]; exact h
    rw [hmul] at h'; exact h'
  have hs0 : ‖TC r0 ^ 2 - TC r1‖ ≤ 2/1000000000 := hstep r0 r1 rfl; have hs1 : ‖TC r1 ^ 2 - TC r2‖ ≤ 2/1000000000 := hstep r1 r2 rfl; have hs2 : ‖TC r2 ^ 2 - TC r3‖ ≤ 2/1000000000 := hstep r2 r3 rfl; have hs3 : ‖TC r3 ^ 2 - TC r4‖ ≤ 2/1000000000 := hstep r3 r4 rfl; have hs4 : ‖TC r4 ^ 2 - TC r5‖ ≤ 2/1000000000 := hstep r4 r5 rfl; have hA2 : ‖A^2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA4 : ‖A^4‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA8 : ‖A^8‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA16 : ‖A^16‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hv0 : ‖TC r0‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := by
      calc ‖TC r0‖ = ‖A - (A - TC r0)‖ := by congr 1; ring
        _ ≤ ‖A‖ + ‖A - TC r0‖ := norm_sub_le _ _
    have hb : ‖A - TC r0‖ ≤ 1/1000000 := by
      refine he0.trans ?_; norm_num
    calc ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA_le hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he1 : ‖A^2 - TC r1‖ ≤ (201/100 : ℝ) * (2/1000000000) + 2/1000000000 :=
    chain_sq_step_m4x9z A (TC r0) (TC r1) (2/1000000000) hA_le hv0 he0 hs0
  have hv1 : ‖TC r1‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := by
      calc ‖TC r1‖ = ‖A^2 - (A^2 - TC r1)‖ := by congr 1; ring
        _ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := norm_sub_le _ _
    have hb : ‖A^2 - TC r1‖ ≤ 1/1000000 := by
      refine he1.trans ?_; norm_num
    calc ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA2 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he2 : ‖A^4 - TC r2‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^4 = (A^2)^2 := by ring
    rw [heq]; exact chain_sq_step_m4x9z (A^2) (TC r1) (TC r2) _ hA2 hv1 he1 hs1
  have hv2 : ‖TC r2‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := by
      calc ‖TC r2‖ = ‖A^4 - (A^4 - TC r2)‖ := by congr 1; ring
        _ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := norm_sub_le _ _
    have hb : ‖A^4 - TC r2‖ ≤ 1/1000000 := by
      refine he2.trans ?_; norm_num
    calc ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA4 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he3 : ‖A^8 - TC r3‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^8 = (A^4)^2 := by ring
    rw [heq]; exact chain_sq_step_m4x9z (A^4) (TC r2) (TC r3) _ hA4 hv2 he2 hs2
  have hv3 : ‖TC r3‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := by
      calc ‖TC r3‖ = ‖A^8 - (A^8 - TC r3)‖ := by congr 1; ring
        _ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := norm_sub_le _ _
    have hb : ‖A^8 - TC r3‖ ≤ 1/1000000 := by
      refine he3.trans ?_; norm_num
    calc ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA8 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he4 : ‖A^16 - TC r4‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^16 = (A^8)^2 := by ring
    rw [heq]; exact chain_sq_step_m4x9z (A^8) (TC r3) (TC r4) _ hA8 hv3 he3 hs3
  have hv4 : ‖TC r4‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := by
      calc ‖TC r4‖ = ‖A^16 - (A^16 - TC r4)‖ := by congr 1; ring
        _ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := norm_sub_le _ _
    have hb : ‖A^16 - TC r4‖ ≤ 1/1000000 := by
      refine he4.trans ?_; norm_num
    calc ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA16 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he5 : ‖A^32 - TC r5‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^32 = (A^16)^2 := by ring
    rw [heq]; exact chain_sq_step_m4x9z (A^16) (TC r4) (TC r5) _ hA16 hv4 he4 hs4
  have hPow : ‖A^32 - TC B‖ ≤ 1/1000000 := by
    rw [hB]; refine he5.trans ?_; norm_num
  have hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ)) - A‖ ≤ 3/100000000 := by
    have h1 : P - A = (1 - (c:ℂ)) * P := by simp only [A]; ring
    have hcnorm : ‖(1 - (c:ℂ))‖ = (1:ℝ)/100000000 := by
      have hcval : (1 - (c:ℂ)) = (((1:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have he : ‖P - A‖ ≤ 3/100000000 := by
      calc ‖P - A‖ = ‖(1 - (c:ℂ)) * P‖ := by rw [h1]
        _ = ‖(1 - (c:ℂ))‖ * ‖P‖ := norm_mul _ _
        _ = (1/100000000) * ‖P‖ := by rw [hcnorm]
        _ ≤ (1/100000000) * (1 + 2/1000000000) := by gcongr
        _ ≤ 3/100000000 := by norm_num
    change ‖P - A‖ ≤ 3/100000000; exact he
  have hclose : ‖s0‖ * (1 / 10000000) < 1 := by
    calc ‖s0‖ * (1/10000000) ≤ (8/5) * (1/10000000) := by gcongr
      _ < 1 := by norm_num
  have hcert := LeanLab.HelfgottMajor.nat_cpow_taylor_certificate (n := n) (K := 32) (by omega) (by decide)
    s0 A (TC B) lR (1 / 10000000) (3/100000000) (1/1000000)
    hl_nonneg hs0re hlog hclose hznorm hA_le hTaylor hPow
  have hfin : 2 * ‖s0‖ * (1 / 10000000) + (32:ℝ) * (0.000000002 + 3/100000000) + 1/1000000 ≤ 1 / 50000 := by
    have := hs0norm; linarith
  exact hcert.trans hfin


private lemma pair_inv_toC_m4x9z (z : ℚ × ℚ) (hz : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) ≠ 0) : (((z.1/(z.1^2+z.2^2) : ℚ) : ℂ) + ((-z.2/(z.1^2+z.2^2) : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹ := by
  have hd : z.1^2 + z.2^2 ≠ 0 := by
    intro h0; have hr : (z.1:ℝ)^2 + (z.2:ℝ)^2 = 0 := by
      have h1 : ((z.1^2 + z.2^2 : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h1; exact h1
    have h1 : (z.1:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    have h2 : (z.2:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    apply hz; have hc1 : (z.1:ℂ) = 0 := by exact_mod_cast h1
    have hc2 : (z.2:ℂ) = 0 := by exact_mod_cast h2
    simp [hc1, hc2]
  apply eq_inv_of_mul_eq_one_left; have hdC : ((z.1:ℂ)^2 + (z.2:ℂ)^2) ≠ 0 := by
    have : ((z.1:ℂ)^2 + (z.2:ℂ)^2) = ((z.1^2 + z.2^2 : ℚ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast hd
  push_cast; field_simp [hdC]; ring_nf; simp [Complex.I_sq]


private lemma Rcoef_spec_m4x9z (q : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_m4x9z z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_m4x9z z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_m4x9z z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by
    intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_m4x9z r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_m4x9z z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by
    intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by
    dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by
    dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((3*q+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((3*q+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by
        dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by
        dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : ((((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by
        dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by
          rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-(((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by
          dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring


private lemma C_sum3x_m4x9z (f : ℕ → ℚ × ℚ) :
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    (((sum3 f).1 : ℂ) + ((sum3 f).2 : ℂ) * Complex.I)
      = ∑ n ∈ Finset.range 3, (((f n).1 : ℂ) + ((f n).2 : ℂ) * Complex.I) := by
  intro gadd sum3; dsimp only [sum3, gadd]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring


private lemma Tcoef_spec_m4x9z (q : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range 3).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (3*q+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (3*q+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sum3 Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_m4x9z z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_m4x9z z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by
    intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_m4x9z r z
  have Hsum3 : ∀ f : ℕ → ℚ × ℚ, TC (sum3 f) = ∑ n ∈ Finset.range 3, TC (f n) := by
    intro f; exact C_sum3x_m4x9z f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by
    intro sf f; dsimp only [TC]; exact pair_sum_toC_m4x9z sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range 3).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range 3).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from Hsum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))


private lemma E_poly2_m4x9z (l w : ℂ) : (∑ m ∈ Finset.range 9, (-w * l)^m / (m.factorial : ℂ)) = ∑ m ∈ Finset.range 9, ((((-1:ℂ)^m) * l^m) / (m.factorial : ℂ)) * w^m := by
  refine Finset.sum_congr rfl ?_; intro m hm; have h1 : (-w * l)^m = (-1:ℂ)^m * l^m * w^m := by
    rw [show (-w * l) = ((-1) * w) * l by ring, mul_pow, mul_pow]; ring
  rw [h1]; ring


private lemma R_poly2_m4x9z (q a : ℕ) (s0 w : ℂ) (hs1 : s0 - 1 ≠ 0) :
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    let R : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1)) + 1/2 + B*(s0+w)
    let g : ℕ → ℂ := fun j => if j=0 then A*(s0-1)⁻¹ + 1/2 + B*s0
      else if j=1 then -(A)*((s0-1)^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
    R = ∑ j ∈ Finset.range 9, g j * w^j := by
  intro A B R g; have hsum : (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1))
      = ∑ j ∈ Finset.range 9, ((-1:ℂ)^j * w^j) / (s0-1)^(j+1) := by
    refine Finset.sum_congr rfl ?_; intro j hj; rw [show (-w)^j = (-1:ℂ)^j * w^j by
      rw [show (-w:ℂ) = (-1)*w by ring, mul_pow]]
  dsimp only [R, g]; rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; field_simp [hs1]; ring


private lemma conv9_m4x9z (f g : ℕ → ℂ) (w : ℂ) : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j) = ∑ k ∈ Finset.range 17, (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k := by
  have hL : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j)
      = ∑ p ∈ (Finset.range 9) ×ˢ (Finset.range 9), f p.1 * g p.2 * w^(p.1+p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']; refine Finset.sum_congr rfl ?_; intro p hp; rw [pow_add]; ring
  have hR : (∑ k ∈ Finset.range 17,
        (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k)
      = ∑ x ∈ (Finset.range 17).sigma (fun k => Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)),
          f (x.1 - x.2) * g x.2 * w^x.1 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]
  rw [hL, hR]; refine Finset.sum_nbij' (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.2⟩ : Sigma fun k => ℕ))
    (fun x : Sigma fun k => ℕ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; refine ⟨?_, ?_, ?_⟩
    · omega
    · by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
    · simp only [min_def]; by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hj8 : j ≤ 8 := by
      simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    have hjle : j ≤ k := by
      simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    simp only [Finset.mem_product, Finset.mem_range]; constructor
    · by_cases h : k ≤ 8
      · simp only [h, if_true] at hjlo; omega
      · simp only [h, if_false] at hjlo; omega
    · exact lt_of_le_of_lt hj8 (by norm_num)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; ext
    · show p.1 + p.2 - p.2 = p.1
      omega
    · rfl
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hjle : j ≤ k := by
      simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    ext
    · show k - j + j = k
      omega
    · rfl
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; have hsub : p.1 + p.2 - p.2 = p.1 := by omega
    rw [hsub, pow_add]


private lemma sum9_17_m4x9z (f : ℕ → ℂ) (w : ℂ) : (Finset.range 9).sum (fun m => f m * w^m) = (Finset.range 17).sum (fun k => (if k ≤ 8 then f k else 0) * w^k) := by
  rw [show (17:ℕ) = 9 + 8 by decide, Finset.sum_range_add]; have htail : (Finset.range 8).sum (fun x => (if 9 + x ≤ 8 then f (9 + x) else 0) * w^(9+x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx; have hx8 := Finset.mem_range.mp hx; rw [if_neg (by omega), zero_mul]
  rw [htail, add_zero]; refine Finset.sum_congr rfl ?_; intro k hk; have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
  rw [if_pos hk8]


private lemma poly_extract_m4x9z (q : ℕ) (hq : 0 < q) (σ t : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let sumQ : ℕ → (ℕ → ℚ × ℚ) → ℚ × ℚ := fun q f => (Finset.Icc 1 q).sum f
    let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j)))
    let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a)
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let wc : ℂ := s - s0
    (Finset.Icc 1 q).sum (fun a => TC (w a) * (
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
        * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
    = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv logC sum3 sumQ Rcoef Tcoef Acoef s0 wc; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_m4x9z z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_m4x9z z w
  have HsumQ : ∀ (q : ℕ) (f : ℕ → ℚ × ℚ), TC (sumQ q f) = (Finset.Icc 1 q).sum (fun a => TC (f a)) := by
    intro q f; dsimp only [TC, sumQ]; exact pair_sum_toC_m4x9z (Finset.Icc 1 q) f
  have hRnz : s0 - 1 ≠ 0 := by simpa [s0] using hx
  let lC : ℕ → ℂ := fun n => ((logC n : ℚ) : ℂ); let e : ℕ → ℕ → ℂ := fun n m => ((-1:ℂ)^m * (lC n)^m) / ((m.factorial : ℕ) : ℂ); let g : ℕ → ℕ → ℂ := fun a j =>
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ); let Bc : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    if j = 0 then A*(s0-1)⁻¹ + 1/2 + Bc*s0
    else if j = 1 then -(A)*((s0-1)^2)⁻¹ + Bc
    else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
  let E : ℕ → ℂ := fun n => (Finset.range 9).sum (fun m => e n m * wc^m); let Ra : ℕ → ℂ := fun a =>
    (((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1))))
      + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s
  have hE : ∀ n : ℕ, (Finset.range 9).sum (fun m => (-wc * lC n)^m / (m.factorial : ℂ)) = E n := by
    intro n; dsimp only [E, e]; exact E_poly2_m4x9z (lC n) wc
  have hRa : ∀ a : ℕ, Ra a = (Finset.range 9).sum (fun j => g a j * wc^j) := by
    intro a; have hs_eq : s = s0 + wc := by simp [wc]
    dsimp only [Ra, g]; rw [hs_eq]; simpa [g] using R_poly2_m4x9z q a s0 wc hRnz
  have hRspec : ∀ a j : ℕ, j ≤ 8 → TC (Rcoef q σ t a j) = g a j := by
    intro a j hj; have h := Rcoef_spec_m4x9z q hq σ t hx a j; simpa [TC, g, s0, Rcoef, gadd, gsub, gmul, gscale, gpow, ginv, gdiv] using h
  have hTspec : ∀ k a : ℕ, TC (Tcoef q B σ t k a) =
      (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0)
      + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
    intro k a; have h := Tcoef_spec_m4x9z q hq B σ t logC k a; simpa only [TC, e, lC] using h
  have hsingle : ∀ a ∈ Finset.Icc 1 q,
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (q*n+a))^m / (m.factorial : ℂ)))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (3*q+a))^m / (m.factorial : ℂ))) * Ra a
      = (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k) := by
    intro a ha; simp only [hE]; rw [hRa a]; have hsum1 : (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
        = (Finset.range 9).sum (fun m => ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) * wc^m) := by
      calc (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
          = (Finset.range 3).sum (fun n => (Finset.range 9).sum (fun m => TC (B (q*n+a)) * e (q*n+a) m * wc^m)) := by
              refine Finset.sum_congr rfl ?_; intro n hn; dsimp only [E]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro m hm; ring
        _ = (Finset.range 9).sum (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m) * wc^m) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro m hm; rw [Finset.sum_mul]
    have hprod : E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j)) * wc^k) := by
      have hEdef : E (3*q+a) = (Finset.range 9).sum (fun m => e (3*q+a) m * wc^m) := rfl; rw [hEdef]; exact conv9_m4x9z (e (3*q+a)) (g a) wc
    have hL : ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a)))
        + TC (B (3*q+a)) * E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => (
            (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
            + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))) * wc^k) := by
      rw [hsum1, sum9_17_m4x9z (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) wc]; rw [mul_assoc, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl ?_; intro k hk; ring
    rw [hL]; refine Finset.sum_congr rfl ?_; intro k hk; rw [hTspec k a]; have hfirst : (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
        = (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0) := by
      by_cases hk8 : k ≤ 8
      · simp only [hk8, if_true]
        refine Finset.sum_congr rfl ?_; intro n hn; ring
      · simp only [hk8, if_false]
    rw [← hfirst]; have hX : TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))
        = TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
      congr 1; refine Finset.sum_congr rfl ?_; intro j hj; rw [hRspec a j (by
        have hjI := Finset.mem_Icc.mp hj; exact le_trans hjI.2 (min_le_right _ _))]
    rw [hX]
  have hAcoef : ∀ k : ℕ, TC (Acoef q w B σ t k) = (Finset.Icc 1 q).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) := by
    intro k; dsimp only [Acoef]; rw [HsumQ q (fun a => gmul (w a) (Tcoef q B σ t k a))]; refine Finset.sum_congr rfl ?_; intro a ha; exact Hmul (w a) (Tcoef q B σ t k a)
  calc (Finset.Icc 1 q).sum (fun a => TC (w a) * (
        (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
        + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
          * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = (Finset.Icc 1 q).sum (fun a => TC (w a) * (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k)) := by
        refine Finset.sum_congr rfl ?_; intro a ha; have h := hsingle a ha; dsimp only [lC] at h; rw [h]
    _ = (Finset.range 17).sum (fun k => (Finset.Icc 1 q).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) * wc^k) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intro a ha; ring
    _ = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by
        refine Finset.sum_congr rfl ?_; intro k hk; rw [hAcoef k]


private lemma cpow_div_nat_m4x9z (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (w : ℂ) : ((M:ℂ)/(q:ℂ))^w = (M:ℂ)^w / (q:ℂ)^w := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : Complex.log (M:ℂ) = (Real.log M : ℂ) := by
    rw [← Complex.ofReal_natCast M, Complex.ofReal_log (Nat.cast_nonneg M)]
  have hlogq : Complex.log (q:ℂ) = (Real.log q : ℂ) := by
    rw [← Complex.ofReal_natCast q, Complex.ofReal_log (Nat.cast_nonneg q)]
  have hlogdiv : Complex.log ((M:ℂ)/(q:ℂ)) = ((Real.log M - Real.log q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast M, ← Complex.ofReal_natCast q, ← Complex.ofReal_div,
      ← Complex.ofReal_log (by positivity)]
    congr 1; exact Real.log_div hMR.ne' hqR.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hMC hqC), Complex.cpow_def_of_ne_zero hMC,
    Complex.cpow_def_of_ne_zero hqC, hlogdiv, hlogM, hlogq, ← Complex.exp_sub]
  congr 1; push_cast; ring


private lemma cpow_mul_div_base_nat_m4x9z (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (s : ℂ) : (q:ℂ)^(-s) * (((M:ℂ)/(q:ℂ)))^(-s) = (M:ℂ)^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cpow_div_nat_m4x9z q M hq hM (-s)]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by simp [hqC]
  field_simp [hqpow]


private lemma cpow_one_sub_nat_m4x9z (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(1-s) = (M:ℂ) * (M:ℂ)^(-s) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]


private lemma cpow_neg_sub_one_nat_m4x9z (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(-s-1) = (M:ℂ)^(-s) / (M:ℂ) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]


private lemma cpow_frac_aux_m4x9z (q n a : ℕ) (hq : 0 < q) (hna : 0 < q*n+a) (s : ℂ) : (q:ℂ)^(-s) * (((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s)) = (((q*n+a:ℕ):ℂ))^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((q*n+a:ℕ):ℂ)/(q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase]; exact cpow_mul_div_base_nat_m4x9z q (q*n+a) hq hna s


private lemma cpow_half_aux_m4x9z (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s))/2) = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase]; have h := cpow_mul_div_base_nat_m4x9z q (3*q+a) hq hMpos s
  calc (q:ℂ)^(-s) * (((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s))/2)
      = ((q:ℂ)^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s)))/2 := by ring
    _ = (((3*q+a:ℕ):ℂ))^(-s)/2 := by rw [h]
    _ = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by ring


private lemma cpow_pole_aux_m4x9z (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(1-s))/(s-1)) = (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_m4x9z q (3*q+a) hq hMpos (1-s)]; rw [cpow_one_sub_nat_m4x9z (3*q+a) hMpos s, cpow_one_sub_nat_m4x9z q hq s]; have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]


private lemma cpow_B2_aux_m4x9z (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * (s * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s-1))) / 12) = (((3*q+a:ℕ):ℂ))^(-s) * (((q:ℂ)*s)/(12*(((3*q+a:ℕ):ℂ)))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_m4x9z q (3*q+a) hq hMpos (-s-1)]; rw [cpow_neg_sub_one_nat_m4x9z (3*q+a) hMpos s, cpow_neg_sub_one_nat_m4x9z q hq s]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]


private lemma EM2_single_eq_m4x9z (q : ℕ) (hq : 0 < q) (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) : (q:ℂ)^(-s) * ( ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))) + ((3:ℂ) + (a:ℂ)/q)^(1-s)/(s-1) + ((3:ℂ) + (a:ℂ)/q)^(-s)/2 + s * ((3:ℂ) + (a:ℂ)/q)^(-s-1)/12) = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s)) + (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))
      = ∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro n hn; have hna : 0 < q*n+a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux_m4x9z q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_aux_m4x9z q a hq s, cpow_half_aux_m4x9z q a hq s, cpow_B2_aux_m4x9z q a hq s]; ring


private lemma norm_nat_cpow_neg_le_one_m4x9z (n : ℕ) (hn1 : 1 ≤ n) (s : ℂ) (hs : 0 ≤ s.re) : ‖(n : ℂ)^(-s)‖ ≤ 1 := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-s).re = -s.re := by simp
  rw [hre]; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)


private lemma TC_norm_sq_m4x9z (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 = ((z.1^2 + z.2^2 : ℚ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; push_cast; ring


private lemma TC_norm_le_gabs1_m4x9z (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ ((|z.1| + |z.2| : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; have h1 : ((|z.1| + |z.2| : ℚ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
    push_cast; simp [Rat.cast_abs]
  rw [h1]


private lemma grid_point_bound_m4x9z (q : ℕ) (hq3 : 3 ≤ q) (hq16 : q ≤ 16) (σ t Tb Cσ sumU : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimTb : s.im ≤ (Tb : ℝ)) (hsim57 : s.im ≤ 57/10) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57/10) (hσc0 : σ - 1/16 ≤ s.re) (hσc1 : s.re ≤ σ + 1/16) (htc0 : t - 7/200 ≤ s.im) (htc1 : s.im ≤ t + 7/200) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72/1000) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000) (hB1 : B 1 = (1,0)) (hwnorm : ∀ a ∈ Finset.Icc 1 q, ‖(((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1) (hsumU0 : 0 ≤ sumU) (hCσ : 1/(s.re + 1) ≤ (Cσ : ℝ)) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2); 
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I;
    checkCase q w B σ t Tb Cσ sumU = true →
    ‖(Finset.Icc 1 q).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))))‖
      ≥ ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q : ℚ) * sumU * Cσ + 1/20 + 1/100 : ℚ) : ℝ) := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sumQ Rcoef Tcoef Acoef hrhs checkCase TC hcheck; have hqpos : 0 < q := by omega
  have hrat : gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2 := by
    have h := hcheck; simp only [checkCase] at h; exact of_decide_eq_true h
  set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs0def; set wc : ℂ := s - s0 with hwcdef; have hwc : ‖wc‖ ≤ 72/1000 := by simpa [hwcdef, hs0def] using hcell
  have hx : s0 - 1 ≠ 0 := by
    intro hzero; have h1 : s0 = 1 := sub_eq_zero.mp hzero; have hnorm : ‖s - 1‖ ≤ 72/1000 := by rw [← h1]; simpa [hwcdef] using hcell
    have hge : (1:ℝ) ≤ ‖s - 1‖ := by
      have := Complex.im_le_norm (s - 1); have him : (s - 1).im = s.im := by simp
      rw [him] at this; linarith
    linarith
  have hident := poly_extract_m4x9z q hqpos σ t B w s hx; let Cc : ℕ → ℂ := fun k => TC (Acoef q w B σ t k); let TpolyA : ℂ := (Finset.range 17).sum (fun k => Cc k * wc^k); have hident' : (Finset.Icc 1 q).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = TpolyA := by
    simpa only [TC, TpolyA, Cc, s0, wc, logC] using hident
  have hnorm_sq : ‖Cc 0‖^2 = (gnorm2 (Acoef q w B σ t 0) : ℝ) := by
    dsimp only [Cc, TC, gnorm2]; exact TC_norm_sq_m4x9z (Acoef q w B σ t 0)
  have hC0_ge : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ ‖Cc 0‖ := by
    by_cases hpos : (0:ℝ) ≤ (hrhs q w B σ t Tb Cσ sumU : ℝ)
    · have hsq : (hrhs q w B σ t Tb Cσ sumU : ℝ)^2 ≤ ‖Cc 0‖^2 := by
        rw [hnorm_sq]; exact_mod_cast hrat
      have hsqrt := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt
    · have hneg : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ 0 := le_of_not_ge hpos
      exact hneg.trans (norm_nonneg _)
  let derivQ : ℚ := (Finset.range 16).sum (fun j => gabs1 (Acoef q w B σ t (j+1)) * (72/1000)^(j+1)); have hderiv : ‖TpolyA - Cc 0‖ ≤ (derivQ : ℝ) := by
    have hsp : TpolyA = Cc 0 + (Finset.range 16).sum (fun j => Cc (j+1) * wc^(j+1)) := by
      dsimp only [TpolyA]; rw [show (17:ℕ) = 16 + 1 by decide, Finset.sum_range_succ']; simp only [pow_zero, mul_one]; exact add_comm _ _
    rw [hsp, add_sub_cancel_left]; refine (norm_sum_le _ _).trans ?_
    calc (Finset.range 16).sum (fun j => ‖Cc (j+1) * wc^(j+1)‖)
        ≤ (Finset.range 16).sum (fun j => ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) * (72/1000)^(j+1)) := by
          refine Finset.sum_le_sum ?_; intro j hj; rw [norm_mul, norm_pow]; have h1 : ‖Cc (j+1)‖ ≤ ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) := by
            dsimp only [Cc, TC, gabs1]; exact TC_norm_le_gabs1_m4x9z (Acoef q w B σ t (j+1))
          have h2 : ‖wc‖^(j+1) ≤ (72/1000:ℝ)^(j+1) := pow_le_pow_left₀ (norm_nonneg _) hwc _; exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (derivQ : ℝ) := by
          dsimp only [derivQ]; push_cast; ring
  have hTpoly_low : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) ≤ ‖TpolyA‖ := by
    have htri : ‖Cc 0‖ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := by
      calc ‖Cc 0‖ = ‖TpolyA + (Cc 0 - TpolyA)‖ := by congr 1; ring
        _ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri; linarith
  let Tactual : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))
  let TpolyF : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)
  have hpolyerr : ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
      (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ ≤ (q : ℝ) * (19 / 1000) := by
    have hl1 : (((logC 1 : ℚ) : ℝ)) = 0 := by dsimp [logC]; norm_num
    have hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |((logC n : ℚ) : ℝ)| ≤ 5 := by
      intro n hn2 hn64; have htab : ((logC n : ℚ) : ℝ) = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [logC]
      rw [htab]; interval_cases n <;> norm_num
    have hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log (n : ℝ) - ((logC n : ℚ) : ℝ)| ≤ 1/100000 := by
      intro n hn2 hn64; have h := logC_bound_m4x9z n hn2 hn64; simpa [logC] using h
    have hl1' : ∀ n, n = 1 → ((logC n : ℚ) : ℝ) = 0 := by
      intro n hn; subst hn; simp [logC]
    have hres := poly_approx_aux_m4x9z q hq3 hq16 (fun a => TC (w a)) (fun a ha1 haq => hwnorm a (Finset.mem_Icc.mpr ⟨ha1, haq⟩))
      σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsim57 hcell
      (fun n => TC (B n)) (fun n => ((logC n : ℚ) : ℝ))
      (by
        intro n hn2 hn64; exact hB n hn2 hn64)
      (by rw [hB1]; simp [TC])
      hl (by simp [hl1]) hl3
    have hTactual : (fun a => TC (w a) * Tactual a) = fun a =>
        TC (w a) * ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
         + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := rfl
    simpa [Tactual, TpolyF, s0, wc, TC] using hres
  have hA_lower : ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a)‖ ≥
      (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - (q : ℝ) * (19 / 1000) := by
    have hpoly_eq : (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a) = TpolyA := hident'; have htri : ‖TpolyA‖ ≤ ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a)‖ +
        ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
         (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ := by
      rw [← hpoly_eq]
      calc ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ =
          ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
            ((Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
             (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hfinal : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - (q : ℝ) * (19 / 1000) =
      ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q : ℚ) * sumU * Cσ) + 1/20 + 1/100 : ℚ) := by
    dsimp only [hrhs, derivQ]; push_cast; ring
  rw [← hfinal]; exact hA_lower


private lemma fourth_root_m4x9z (v : ℂ) (h : v ^ 4 = 1) :
    (v = 1 ∧ v ^ 2 = 1 ∧ v ^ 3 = 1) ∨ (v = -1 ∧ v ^ 2 = 1 ∧ v ^ 3 = -1) ∨
    (v = Complex.I ∧ v ^ 2 = -1 ∧ v ^ 3 = -Complex.I) ∨
    (v = -Complex.I ∧ v ^ 2 = -1 ∧ v ^ 3 = Complex.I) := by
  have hf : (v ^ 2 - 1) * (v ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hf with h1 | h1
  · have h2 : v ^ 2 = (1 : ℂ) ^ 2 := by linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
    · exact Or.inl ⟨rfl, by norm_num, by norm_num⟩
    · exact Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
  · have h2 : v ^ 2 = Complex.I ^ 2 := by rw [Complex.I_sq]; linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Complex.I_sq, by rw [pow_succ, Complex.I_sq]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [neg_sq, Complex.I_sq],
        by rw [pow_succ, neg_sq, Complex.I_sq]; ring⟩))

/-- The two square roots of one. -/


private lemma square_root_m4x9z (u : ℂ) (h : u ^ 2 = 1) : u = 1 ∨ u = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (show u ^ 2 = (1 : ℂ) ^ 2 by rw [h, one_pow])

/-- The real part of a product written through real and imaginary parts. -/


private lemma nonunit_zero_m4x9z {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (h : ¬ Nat.Coprime k q) :
    χ (k : ZMod q) = 0 :=
  MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])

/-- The polynomial `∑_(a < 16) χ(a) z^a` through the values of `χ` at the generators. -/


private lemma sum_16_m4x9z (χ : DirichletCharacter ℂ 16) (u v v2 v3 : ℂ)
    (hu : χ ((15 : ℕ) : ZMod 16) = u) (hv : χ ((3 : ℕ) : ZMod 16) = v)
    (hv2 : v ^ 2 = v2) (hv3 : v ^ 3 = v3) (z : ℂ) :
    ∑ a ∈ Finset.range 16, χ (a : ZMod 16) * z ^ a =
      z + v * z ^ 3 + u * v3 * z ^ 5 + u * v2 * z ^ 7 + v2 * z ^ 9 + v3 * z ^ 11 + u * v * z ^ 13 + u * z ^ 15 := by
  have h0 : χ ((0 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 0 (by decide)
  have h1 : χ ((1 : ℕ) : ZMod 16) = 1 := by rw [Nat.cast_one, map_one]
  have h2 : χ ((2 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 2 (by decide)
  have h3 : χ ((3 : ℕ) : ZMod 16) = v := hv
  have h4 : χ ((4 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 4 (by decide)
  have h5 : χ ((5 : ℕ) : ZMod 16) = u * v3 := by
    have e : ((5 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) ^ 3 := by decide
    rw [e, map_mul, map_pow, hu, hv, hv3]
  have h6 : χ ((6 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 6 (by decide)
  have h7 : χ ((7 : ℕ) : ZMod 16) = u * v2 := by
    have e : ((7 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) ^ 2 := by decide
    rw [e, map_mul, map_pow, hu, hv, hv2]
  have h8 : χ ((8 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 8 (by decide)
  have h9 : χ ((9 : ℕ) : ZMod 16) = v2 := by
    have e : ((9 : ℕ) : ZMod 16) = ((3 : ℕ) : ZMod 16) ^ 2 := by decide
    rw [e, map_pow, hv, hv2]
  have h10 : χ ((10 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 10 (by decide)
  have h11 : χ ((11 : ℕ) : ZMod 16) = v3 := by
    have e : ((11 : ℕ) : ZMod 16) = ((3 : ℕ) : ZMod 16) ^ 3 := by decide
    rw [e, map_pow, hv, hv3]
  have h12 : χ ((12 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 12 (by decide)
  have h13 : χ ((13 : ℕ) : ZMod 16) = u * v := by
    have e : ((13 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) := by decide
    rw [e, map_mul, hu, hv]
  have h14 : χ ((14 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 14 (by decide)
  have h15 : χ ((15 : ℕ) : ZMod 16) = u := hu
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ring

/-- One character class modulo 16: the kernel criterion with `c = a + b i`. -/


private lemma range_sum_one_sixteen_m4x9z (χ : DirichletCharacter ℂ 16) (hχ : χ ≠ 1) :
    ∑ a ∈ Finset.range 16, χ (a : ZMod 16) * (1 : ℂ) ^ a = 0 := by
  have hs := MulChar.sum_eq_zero_of_ne_one hχ
  have himg : Set.InjOn (fun n : ℕ => (n : ZMod 16)) (Finset.range 16) := by
    intro x hx y hy hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hxy
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at hxy
    exact hxy
  have hu : (Finset.univ : Finset (ZMod 16)) =
      (Finset.range 16).image (fun n : ℕ => (n : ZMod 16)) := by decide
  rw [hu, Finset.sum_image himg] at hs
  simpa using hs


private lemma chi_formula_sixteen_m4x9z (χ : DirichletCharacter ℂ 16) (u v v2 v3 : ℂ)
    (hu : χ ((15 : ℕ) : ZMod 16) = u) (hv : χ ((3 : ℕ) : ZMod 16) = v)
    (hv2 : v ^ 2 = v2) (hv3 : v ^ 3 = v3) :
    ∀ a : ℕ, a ∈ Finset.Icc 1 16 → χ (a : ZMod 16) = (fun a : ℕ => if a = 1 then 1 else if a = 2 then 0 else if a = 3 then v else if a = 4 then 0 else if a = 5 then u * v3 else if a = 6 then 0 else if a = 7 then u * v2 else if a = 8 then 0 else if a = 9 then v2 else if a = 10 then 0 else if a = 11 then v3 else if a = 12 then 0 else if a = 13 then u * v else if a = 14 then 0 else if a = 15 then u else if a = 16 then 0 else 0) a := by
  have h0 : χ ((0 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 0 (by decide)
  have h1 : χ ((1 : ℕ) : ZMod 16) = 1 := by rw [Nat.cast_one, map_one]
  have h2 : χ ((2 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 2 (by decide)
  have h3 : χ ((3 : ℕ) : ZMod 16) = v := hv
  have h4 : χ ((4 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 4 (by decide)
  have h5 : χ ((5 : ℕ) : ZMod 16) = u * v3 := by
    have e : ((5 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) ^ 3 := by decide
    rw [e, map_mul, map_pow, hu, hv, hv3]
  have h6 : χ ((6 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 6 (by decide)
  have h7 : χ ((7 : ℕ) : ZMod 16) = u * v2 := by
    have e : ((7 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) ^ 2 := by decide
    rw [e, map_mul, map_pow, hu, hv, hv2]
  have h8 : χ ((8 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 8 (by decide)
  have h9 : χ ((9 : ℕ) : ZMod 16) = v2 := by
    have e : ((9 : ℕ) : ZMod 16) = ((3 : ℕ) : ZMod 16) ^ 2 := by decide
    rw [e, map_pow, hv, hv2]
  have h10 : χ ((10 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 10 (by decide)
  have h11 : χ ((11 : ℕ) : ZMod 16) = v3 := by
    have e : ((11 : ℕ) : ZMod 16) = ((3 : ℕ) : ZMod 16) ^ 3 := by decide
    rw [e, map_pow, hv, hv3]
  have h12 : χ ((12 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 12 (by decide)
  have h13 : χ ((13 : ℕ) : ZMod 16) = u * v := by
    have e : ((13 : ℕ) : ZMod 16) = ((15 : ℕ) : ZMod 16) * ((3 : ℕ) : ZMod 16) := by decide
    rw [e, map_mul, hu, hv]
  have h14 : χ ((14 : ℕ) : ZMod 16) = 0 := nonunit_zero_m4x9z χ 14 (by decide)
  have h15 : χ ((15 : ℕ) : ZMod 16) = u := hu
  have h16 : χ ((16 : ℕ) : ZMod 16) = 0 := by rw [ZMod.natCast_self]; exact χ.map_zero' (by decide)
  intro a ha
  obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
  interval_cases a
  case «1» => change χ ((1 : ℕ) : ZMod 16) = 1; exact h1
  case «2» => change χ ((2 : ℕ) : ZMod 16) = 0; exact h2
  case «3» => change χ ((3 : ℕ) : ZMod 16) = v; exact h3
  case «4» => change χ ((4 : ℕ) : ZMod 16) = 0; exact h4
  case «5» => change χ ((5 : ℕ) : ZMod 16) = u * v3; exact h5
  case «6» => change χ ((6 : ℕ) : ZMod 16) = 0; exact h6
  case «7» => change χ ((7 : ℕ) : ZMod 16) = u * v2; exact h7
  case «8» => change χ ((8 : ℕ) : ZMod 16) = 0; exact h8
  case «9» => change χ ((9 : ℕ) : ZMod 16) = v2; exact h9
  case «10» => change χ ((10 : ℕ) : ZMod 16) = 0; exact h10
  case «11» => change χ ((11 : ℕ) : ZMod 16) = v3; exact h11
  case «12» => change χ ((12 : ℕ) : ZMod 16) = 0; exact h12
  case «13» => change χ ((13 : ℕ) : ZMod 16) = u * v; exact h13
  case «14» => change χ ((14 : ℕ) : ZMod 16) = 0; exact h14
  case «15» => change χ ((15 : ℕ) : ZMod 16) = u; exact h15
  case «16» => change χ ((16 : ℕ) : ZMod 16) = 0; exact h16


private lemma character_row_sixteen_m4x9z (χ : DirichletCharacter ℂ 16) (hχ : χ ≠ 1) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else (0,0)
    ∃ j : Fin 7, ∀ a ∈ Finset.Icc 1 16,
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a := by
  intro wOf
  have hu2 : χ ((15 : ℕ) : ZMod 16) ^ 2 = 1 := by
    have e : ((15 : ℕ) : ZMod 16) ^ 2 = 1 := by decide
    rw [← map_pow, e, map_one]
  have hv4 : χ ((3 : ℕ) : ZMod 16) ^ 4 = 1 := by
    have e : ((3 : ℕ) : ZMod 16) ^ 4 = 1 := by decide
    rw [← map_pow, e, map_one]
  rcases square_root_m4x9z _ hu2 with hu | hu <;>
    rcases fourth_root_m4x9z _ hv4 with ⟨hv, h2, h3⟩ | ⟨hv, h2, h3⟩ | ⟨hv, h2, h3⟩ | ⟨hv, h2, h3⟩ <;>
    rw [hv] at h2 h3
  · exfalso
    have h8 := sum_16_m4x9z χ 1 1 1 1 hu hv h2 h3 1
    rw [range_sum_one_sixteen_m4x9z χ hχ] at h8
    norm_num at h8


  · refine ⟨0, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨1, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨2, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨3, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨4, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨5, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


  · refine ⟨6, ?_⟩
    intro a ha
    obtain ⟨ha1, ha16⟩ := Finset.mem_Icc.mp ha
    have hf := chi_formula_sixteen_m4x9z χ _ _ _ _ hu hv h2 h3 a ha
    interval_cases a <;> simpa [wOf, hu, hv, h2, h3, Complex.I_sq] using hf.symm


private lemma wOf_sixteen_norm_le_m4x9z (j : Fin 7) (a : ℕ) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else (0,0)
    ‖(((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
  intro wOf
  refine (TC_norm_le_gabs1_m4x9z (wOf j.val a)).trans ?_
  fin_cases j <;>
    (by_cases h1 : a = 1 <;> by_cases h3 : a = 3 <;> by_cases h5 : a = 5 <;>
      by_cases h7 : a = 7 <;> by_cases h9 : a = 9 <;> by_cases h11 : a = 11 <;>
      by_cases h13 : a = 13 <;> by_cases h15 : a = 15 <;>
      norm_num [wOf, h1, h3, h5, h7, h9, h11, h13, h15])


private lemma ne_one_of_primitive_sixteen_m4x9z (χ : DirichletCharacter ℂ 16)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  norm_num at hχ


private lemma Ubound_m4x9z (b : ℕ) (hb : 0 < b) (u : ℚ) (hu : 0 < u) (hsq : (1 / ((b : ℝ) * (u : ℝ)))^2 ≤ (b : ℝ)) : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (u : ℝ) := by
  have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hsqrt : (1 / ((b:ℝ)*(u:ℝ))) ≤ Real.sqrt (b:ℝ) := Real.le_sqrt_of_sq_le hsq; have hpos : 0 < (b:ℝ) * (u:ℝ) := by positivity
  have hleft : ((b:ℝ)*(u:ℝ)) * (1/((b:ℝ)*(u:ℝ))) = 1 := by field_simp
  have h2 : (1:ℝ) ≤ (b:ℝ)*(u:ℝ)*Real.sqrt (b:ℝ) := by
    rw [← hleft]; exact mul_le_mul_of_nonneg_left hsqrt hpos.le
  have hrpow : ((b:ℝ)) ^ (-3/2 : ℝ) = 1 / ((b:ℝ) * Real.sqrt (b:ℝ)) := by
    rw [show (-3/2:ℝ) = (-1:ℝ) + (-(1/2):ℝ) by norm_num, Real.rpow_add hb0,
      Real.rpow_neg_one, Real.rpow_neg hb0.le, Real.sqrt_eq_rpow]
    field_simp [hb0.ne']
  rw [hrpow, div_le_iff₀ (by positivity : 0 < (b:ℝ)*Real.sqrt (b:ℝ))]; nlinarith [h2]


private lemma term_chi_rpow_le_m4x9z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (hb1 : 1 ≤ b) (sre : ℝ) (hsre : 1/2 ≤ sre) (U : ℚ) (hU : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (U : ℝ)) : ‖χ a‖ * ((b : ℕ) : ℝ)^(-sre - 1) ≤ (U : ℝ) := by
  have hnorm : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ (a : ZMod q); have hnonneg : 0 ≤ (((b : ℕ) : ℝ))^(-sre - 1) := Real.rpow_nonneg (by positivity) _; have h1 : ‖χ a‖ * (((b : ℕ) : ℝ))^(-sre - 1) ≤ 1 * (((b : ℕ) : ℝ))^(-sre - 1) :=
    mul_le_mul_of_nonneg_right hnorm hnonneg
  have hb1' : (1:ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb1
  have h2 : (((b : ℕ) : ℝ))^(-sre - 1) ≤ (((b : ℕ) : ℝ))^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
  have h3 : (((b : ℕ) : ℝ))^(-3/2 : ℝ) ≤ (U : ℝ) := by simpa using hU
  rw [one_mul] at h1; linarith


private lemma q_rpow_base_eq_m4x9z (q a : ℕ) (hq : 0 < q) (s : ℝ) : (q : ℝ)^(-s) * ((3 : ℝ) + (a : ℝ) / (q : ℝ))^(-s-1) = (q : ℝ) * ((3*q + a : ℕ) : ℝ)^(-s-1) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hM0 : (0:ℝ) < ((3*q + a : ℕ):ℝ) := by positivity
  have hbase : (3:ℝ) + (a:ℝ)/(q:ℝ) = ((3*q+a:ℕ):ℝ)/(q:ℝ) := by
    push_cast; field_simp [hq0.ne']
  rw [hbase, Real.div_rpow hM0.le hq0.le]; have hqid : (q:ℝ)^(-s) = (q:ℝ) * (q:ℝ)^(-s-1) := by
    calc (q:ℝ)^(-s) = (q:ℝ)^(1 + (-s-1)) := by congr 1; ring
      _ = (q:ℝ)^1 * (q:ℝ)^(-s-1) := Real.rpow_add hq0 1 _
      _ = (q:ℝ) * (q:ℝ)^(-s-1) := by rw [Real.rpow_one]
  have hqpow : (q:ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'; have hMpow : ((3*q+a:ℕ):ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'; rw [mul_div_assoc', div_eq_iff hqpow, hqid] <;> ring


private lemma q_rpow_sum_eq_m4x9z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (sre : ℝ) : (q:ℝ)^(-sre) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) = (q:ℝ) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by
  have hq : 0 < q := NeZero.pos q; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have hb := q_rpow_base_eq_m4x9z q a hq sre
  calc (q:ℝ)^(-sre) * (‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1))
      = ‖χ a‖ * ((q:ℝ)^(-sre) * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) := by ring
    _ = ‖χ a‖ * ((q:ℝ) * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by rw [hb]
    _ = (q:ℝ) * (‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by ring


private lemma EM2_error_le_Eb_m4x9z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (σ t Tb Cσ sumU : ℚ) (hsimTb : s.im ≤ (Tb:ℝ)) (hσc1 : s.re ≤ (σ:ℝ) + 1/16) (htc1 : s.im ≤ (t:ℝ) + 7/200) (hCσ : 1/(s.re + 1) ≤ (Cσ:ℝ)) (hsumU0 : 0 ≤ (sumU:ℝ)) (hsumU : (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) ≤ (q:ℝ) * (sumU:ℝ)) : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤ ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ) := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  let smaxR : ℝ := ((min 1 (σ + 1/16) : ℚ) : ℝ); let tmaxR : ℝ := ((min (t + 7/200) Tb : ℚ) : ℝ); have hsmax : s.re ≤ smaxR := by
    dsimp only [smaxR]; rw [Rat.cast_min]; push_cast; exact le_min hsre1 hσc1
  have htmax : s.im ≤ tmaxR := by
    dsimp only [tmaxR]; rw [Rat.cast_min]; push_cast; exact le_min htc1 hsimTb
  have hsre_nonneg : 0 ≤ s.re := by linarith
  have hsim_nonneg : 0 ≤ s.im := by linarith
  have hsmax_nonneg : 0 ≤ smaxR := by linarith
  have htmax_nonneg : 0 ≤ tmaxR := by linarith
  have hnorm_s : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_sp1 : ‖s + 1‖^2 = (s.re + 1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hre_sq : s.re^2 ≤ smaxR^2 := pow_le_pow_left₀ hsre_nonneg hsmax 2; have him_sq : s.im^2 ≤ tmaxR^2 := pow_le_pow_left₀ hsim_nonneg htmax 2; have hnorm_s_le : ‖s‖^2 ≤ smaxR^2 + tmaxR^2 := by
    rw [hnorm_s]; linarith [hre_sq, him_sq]
  have hre1_le : s.re + 1 ≤ smaxR + 1 := by linarith
  have hre1_sq : (s.re + 1)^2 ≤ (smaxR + 1)^2 :=
    pow_le_pow_left₀ (by linarith) hre1_le 2
  have hnorm_sp1_le : ‖s + 1‖^2 ≤ (smaxR + 1)^2 + tmaxR^2 := by
    rw [hnorm_sp1]; linarith [hre1_sq, him_sq]
  have hprod : ‖s‖ * ‖s + 1‖ ≤ smaxR^2 + smaxR + 1/2 + tmaxR^2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖), hnorm_s_le, hnorm_sp1_le,
      norm_nonneg s, norm_nonneg (s + 1)]
  have hA : ‖s‖ * ‖s + 1‖ / 12 ≤ (smaxR^2 + smaxR + 1/2 + tmaxR^2)/12 := by
    linarith
  have hB0 : 0 ≤ (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) := by
    apply mul_nonneg (Real.rpow_nonneg hqpos.le _); apply Finset.sum_nonneg; intro a ha; apply mul_nonneg (norm_nonneg _); exact Real.rpow_nonneg (by positivity) _
  have hC0 : 0 ≤ 1/(s.re + 1) := by positivity
  have hA0 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have hstep : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)
      = (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1))) *
        (1/(s.re + 1)) := by ring
  rw [hstep]; have hmul1 : (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by
    exact mul_le_mul hA hsumU hB0 (by positivity)
  have hR0 : 0 ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by
    apply mul_nonneg (by positivity) (by positivity)
  have hmul2 : ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (1/(s.re + 1))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    exact mul_le_mul_of_nonneg_left hCσ hR0
  have hfinal : ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ)
      = ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    dsimp only [smaxR, tmaxR]; rw [Rat.cast_min, Rat.cast_min]; push_cast; ring
  rw [hfinal]; have hmul1' := mul_le_mul_of_nonneg_right hmul1 hC0; exact hmul1'.trans hmul2


private lemma norm_cell_le_m4x9z (s : ℂ) (σ t : ℚ) (hre0 : (σ:ℝ) - 1/16 ≤ s.re) (hre1 : s.re ≤ (σ:ℝ) + 1/16) (him0 : (t:ℝ) - 7/200 ≤ s.im) (him1 : s.im ≤ (t:ℝ) + 7/200) : ‖s - ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ≤ 72/1000 := by
  let z : ℂ := s - ((σ:ℂ) + (t:ℂ) * Complex.I); have hre : |z.re| ≤ 1/16 := by
    have h : z.re = s.re - (σ:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have him : |z.im| ≤ 7/200 := by
    have h : z.im = s.im - (t:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have hsq : ‖z‖^2 ≤ (72/1000)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have h1 : z.re^2 ≤ (1/16)^2 := by nlinarith [abs_le.mp hre]
    have h2 : z.im^2 ≤ (7/200)^2 := by nlinarith [abs_le.mp him]
    nlinarith [h1, h2]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z; change ‖z‖ ≤ 72/1000; nlinarith [sq_nonneg (‖z‖ - 72/1000), hsq, hz0]


private lemma two_pi_exp_le_m4x9z : 2 * Real.pi * Real.exp 1 ≤ 171 / 10 := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hprod : Real.pi * Real.exp 1 ≤ (31416 / 10000 : ℝ) * (27182818286 / 10000000000 : ℝ) :=
    mul_le_mul hpi he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  norm_num at hprod ⊢; linarith


private lemma U_bound_all_sixteen_m4x9z (b : ℕ) (hb49 : 49 ≤ b) (hb64 : b ≤ 64) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 49 then ((729:ℚ)/(250000)) else if b = 50 then ((2829:ℚ)/(1000000)) else if b = 51 then ((1373:ℚ)/(500000)) else if b = 52 then ((2667:ℚ)/(1000000)) else if b = 53 then ((81:ℚ)/(31250)) else if b = 54 then ((2521:ℚ)/(1000000)) else if b = 55 then ((613:ℚ)/(250000)) else if b = 56 then ((2387:ℚ)/(1000000)) else if b = 57 then ((581:ℚ)/(250000)) else if b = 58 then ((283:ℚ)/(125000)) else if b = 59 then ((2207:ℚ)/(1000000)) else if b = 60 then ((269:ℚ)/(125000)) else if b = 61 then ((2099:ℚ)/(1000000)) else if b = 62 then ((2049:ℚ)/(1000000)) else if b = 63 then ((1:ℚ)/(500)) else if b = 64 then ((977:ℚ)/(500000)) else 0) b : ℝ) := by
  interval_cases b


  · simpa using Ubound_m4x9z 49 (by norm_num) (((729:ℚ)/(250000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 50 (by norm_num) (((2829:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 51 (by norm_num) (((1373:ℚ)/(500000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 52 (by norm_num) (((2667:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 53 (by norm_num) (((81:ℚ)/(31250))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 54 (by norm_num) (((2521:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 55 (by norm_num) (((613:ℚ)/(250000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 56 (by norm_num) (((2387:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 57 (by norm_num) (((581:ℚ)/(250000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 58 (by norm_num) (((283:ℚ)/(125000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 59 (by norm_num) (((2207:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 60 (by norm_num) (((269:ℚ)/(125000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 61 (by norm_num) (((2099:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 62 (by norm_num) (((2049:ℚ)/(1000000))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 63 (by norm_num) (((1:ℚ)/(500))) (by norm_num) (by norm_num)


  · simpa using Ubound_m4x9z 64 (by norm_num) (((977:ℚ)/(500000))) (by norm_num) (by norm_num)


private lemma sum_norm_rpow_le_sixteen_m4x9z (χ : DirichletCharacter ℂ 16) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), ‖χ a‖ * ((3 * (16 : ℕ) + a : ℕ) : ℝ)^(-sre-1) ≤ (39/1000 : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 49 then ((729:ℚ)/(250000)) else if b = 50 then ((2829:ℚ)/(1000000)) else if b = 51 then ((1373:ℚ)/(500000)) else if b = 52 then ((2667:ℚ)/(1000000)) else if b = 53 then ((81:ℚ)/(31250)) else if b = 54 then ((2521:ℚ)/(1000000)) else if b = 55 then ((613:ℚ)/(250000)) else if b = 56 then ((2387:ℚ)/(1000000)) else if b = 57 then ((581:ℚ)/(250000)) else if b = 58 then ((283:ℚ)/(125000)) else if b = 59 then ((2207:ℚ)/(1000000)) else if b = 60 then ((269:ℚ)/(125000)) else if b = 61 then ((2099:ℚ)/(1000000)) else if b = 62 then ((2049:ℚ)/(1000000)) else if b = 63 then ((1:ℚ)/(500)) else if b = 64 then ((977:ℚ)/(500000)) else 0
  have hterm : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      ‖χ a‖ * ((3 * (16 : ℕ) + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (48+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_m4x9z χ a (48+a) (by omega) sre hsre (U (48+a))
      (U_bound_all_sixteen_m4x9z (48+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), U (48+a)) = (38159/1000000 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), U (48+a)) ≤ (39/1000 : ℚ) := by
    rw [hval]; norm_num
  have hleR : (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), ((U (48+a) : ℚ) : ℝ)) ≤ (39/1000 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hle
    simpa [Rat.cast_sum] using h
  exact hsum.trans hleR


private lemma height_sixteen_le_m4x9z : 2 * Real.pi * Real.exp 1 / (16 : ℝ) ≤ 107/100 := by
  have h := two_pi_exp_le_m4x9z
  norm_num at h ⊢
  linarith


private theorem B0_approx_sixteen_m4x9z :
    let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else (0,0)
    ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((9/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  intro B n hn2 hn64
  have h := base_chain_approx32_m4x9z n hn2 hn64 (9/16 : ℚ) (207/200 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
    (by interval_cases n <;> decide +kernel)
  exact h.trans (by norm_num)


private theorem B1_approx_sixteen_m4x9z :
    let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else (0,0)
    ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((11/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  intro B n hn2 hn64
  have h := base_chain_approx32_m4x9z n hn2 hn64 (11/16 : ℚ) (207/200 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
    (by interval_cases n <;> decide +kernel)
  exact h.trans (by norm_num)


private theorem B2_approx_sixteen_m4x9z :
    let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else (0,0)
    ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((13/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  intro B n hn2 hn64
  have h := base_chain_approx32_m4x9z n hn2 hn64 (13/16 : ℚ) (207/200 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
    (by interval_cases n <;> decide +kernel)
  exact h.trans (by norm_num)


private theorem B3_approx_sixteen_m4x9z :
    let B : ℕ → ℚ × ℚ := fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else (0,0)
    ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((15/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  intro B n hn2 hn64
  have h := base_chain_approx32_m4x9z n hn2 hn64 (15/16 : ℚ) (207/200 : ℚ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B n)
    (by interval_cases n <;> decide +kernel)
  exact h.trans (by norm_num)


private theorem grid_checks_sixteen_m4x9z :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2); 
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else (0,0)
    let BtabAll : ℕ → ℕ → ℚ × ℚ := fun i n => if i = 0 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else (0,0)) n else if i = 1 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else (0,0)) n else if i = 2 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else (0,0)) n else (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else (0,0)) n
    let sigOf : ℕ → ℚ := fun i => if i = 0 then (9/16:ℚ) else if i = 1 then (11/16:ℚ) else if i = 2 then (13/16:ℚ) else (15/16:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i = 0 then (2/3:ℚ) else if i = 1 then (8/13:ℚ) else if i = 2 then (4/7:ℚ) else (8/15:ℚ)
    ∀ (i : Fin 4) (j : Fin 7),
      checkCase 16 (wOf j.val) (BtabAll i.val) (sigOf i.val) (207/200) (107/100)
        (csigOf i.val) (39/1000) = true := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sumQ Rcoef Tcoef Acoef hrhs checkCase wOf BtabAll sigOf csigOf i j
  fin_cases i <;> fin_cases j <;> decide +kernel


private theorem main_beats_cell_sixteen_m4x9z :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 4 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 5 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else if j = 6 then (fun a : ℕ => if a = 1 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 2 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 3 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 4 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 5 then ((0:ℚ)/(1), (-1:ℚ)/(1)) else if a = 6 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 7 then ((1:ℚ)/(1), (0:ℚ)/(1)) else if a = 8 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 9 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 10 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 11 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 12 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 13 then ((0:ℚ)/(1), (1:ℚ)/(1)) else if a = 14 then ((0:ℚ)/(1), (0:ℚ)/(1)) else if a = 15 then ((-1:ℚ)/(1), (0:ℚ)/(1)) else if a = 16 then ((0:ℚ)/(1), (0:ℚ)/(1)) else (0,0)) a else (0,0)
    let BtabAll : ℕ → ℕ → ℚ × ℚ := fun i n => if i = 0 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else (0,0)) n else if i = 1 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else (0,0)) n else if i = 2 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else (0,0)) n else (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else (0,0)) n
    let sigOf : ℕ → ℚ := fun i => if i = 0 then (9/16:ℚ) else if i = 1 then (11/16:ℚ) else if i = 2 then (13/16:ℚ) else (15/16:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i = 0 then (2/3:ℚ) else if i = 1 then (8/13:ℚ) else if i = 2 then (4/7:ℚ) else (8/15:ℚ)
    ∀ (i : Fin 4) (j : Fin 7) (χ : DirichletCharacter ℂ 16),
      (∀ a : ℕ, a ∈ Finset.Icc 1 16 →
        (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a) →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ (107/100 : ℝ) →
      (((sigOf i.val : ℚ) : ℝ) - 1/16 ≤ s.re) → (s.re ≤ ((sigOf i.val : ℚ) : ℝ) + 1/16) →
      ‖s - (((sigOf i.val : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 →
      1/(s.re + 1) ≤ ((csigOf i.val : ℚ) : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (16 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 16) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(16 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 16) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 16) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 16) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 16) ^ (-s - 1) / 12)‖ := by
  intro wOf BtabAll sigOf csigOf i j χ hrow s hsre0 hsre1 hsim0 hsimTb hσc0 hσc1 hcell hCσ
  have hs1 : s ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsim57 : s.im ≤ 57/10 := hsimTb.trans (by norm_num)
  have hsimTb' : s.im ≤ ((107/100 : ℚ) : ℝ) := by
    norm_num at hsimTb ⊢
    exact hsimTb
  have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
  have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by norm_num at hsimTb ⊢; linarith
  have hσ0 : (1/2 : ℚ) ≤ sigOf i.val := by fin_cases i <;> norm_num [sigOf]
  have hσ1 : sigOf i.val ≤ (1 : ℚ) := by fin_cases i <;> norm_num [sigOf]
  have ht1 : (1 : ℚ) ≤ (207/200 : ℚ) := by norm_num
  have ht6 : (207/200 : ℚ) ≤ 57/10 := by norm_num
  have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((sigOf i.val : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll i.val n).1 : ℂ) + ((BtabAll i.val n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
    intro n hn2 hn64
    fin_cases i
    · simpa [sigOf, BtabAll] using B0_approx_sixteen_m4x9z n hn2 hn64
    · simpa [sigOf, BtabAll] using B1_approx_sixteen_m4x9z n hn2 hn64
    · simpa [sigOf, BtabAll] using B2_approx_sixteen_m4x9z n hn2 hn64
    · simpa [sigOf, BtabAll] using B3_approx_sixteen_m4x9z n hn2 hn64
  have hB1 : BtabAll i.val 1 = (1,0) := by
    fin_cases i <;> decide +kernel
  have hwnorm : ∀ a : ℕ, a ∈ Finset.Icc 1 16 →
      ‖(((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
    intro a ha; exact wOf_sixteen_norm_le_m4x9z j a
  have hsumU0q : (0 : ℚ) ≤ (39/1000 : ℚ) := by norm_num
  have hsumU0 : (0 : ℝ) ≤ ((39/1000 : ℚ) : ℝ) := by norm_num
  have hsumU : (16 : ℝ)^(-s.re) *
      (∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ)/16)^(-s.re-1)) ≤
      (16 : ℝ) * ((39/1000 : ℚ) : ℝ) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, q_rpow_sum_eq_m4x9z (q := 16) χ s.re]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb := sum_norm_rpow_le_sixteen_m4x9z χ s.re hsre0
    have hcast : ((39/1000 : ℚ) : ℝ) = (39/1000 : ℝ) := by norm_num
    rw [hcast]
    exact hb
  have hEb := EM2_error_le_Eb_m4x9z (q := 16) χ s hsre0 hsre1 (le_of_lt hsim0)
    (sigOf i.val) (207/200) (107/100) (csigOf i.val) (39/1000)
    hsimTb' hσc1 htc1 hCσ hsumU0 hsumU
  have hcheck := grid_checks_sixteen_m4x9z i j
  have hgridbound := grid_point_bound_m4x9z 16 (by norm_num) (by norm_num)
    (sigOf i.val) (207/200) (107/100) (csigOf i.val) (39/1000)
    (BtabAll i.val) (fun a => wOf j.val a) s
    hsre0 hsre1 (le_of_lt hsim0) hsimTb' hsim57
    hσ0 hσ1 ht1 ht6 hσc0 hσc1 htc0 htc1 hcell
    hB hB1 hwnorm hsumU0q hCσ hcheck
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((16*n+a : ℕ) : ℂ)^(-s))) +
      (((3*16+a : ℕ) : ℂ)^(-s)) *
        ((((3*16+a : ℕ) : ℂ)/(((16 : ℕ) : ℂ)))*(s-1)⁻¹ + 1/2 +
          (((16 : ℕ) : ℂ))*s/(12*(((3*16+a : ℕ) : ℂ))))
  have hgrid_eq : (Finset.Icc 1 16).sum (fun a : ℕ =>
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) * Ta a) =
      (Finset.Icc 1 16).sum (fun a : ℕ => χ a * Ta a) := by
    exact Finset.sum_congr rfl (fun a ha => by rw [hrow a ha])
  have hA := hgridbound
  dsimp only [Ta] at hA hgrid_eq
  rw [hgrid_eq] at hA
  have hmaineq : (16 : ℂ)^(-s) * ∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 16) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 16) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 16) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 16) ^ (-s - 1) / 12) =
      ∑ a ∈ (Finset.Icc 1 16 : Finset ℕ), χ a * Ta a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hsingle := EM2_single_eq_m4x9z 16 (by norm_num) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (16 : ℂ)^(-s) * (χ a * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 16) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 16) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 16) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 16) ^ (-s - 1) / 12)) =
          χ a * ((16 : ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 16) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 16) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 16) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 16) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := by
        rw [show (16 : ℂ) = ((16 : ℕ) : ℂ) by norm_num, hsingle]
  dsimp only [Ta] at hmaineq
  rw [hmaineq]
  push_cast at hA hEb ⊢
  linarith

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
conductor `16`, right half of the window `1 < Im s ≤ 2πe/16`, in the explicit form of a
certified evaluation: the Euler Maclaurin main term with `N = 3` beats the remainder bound of
`Feed1127LowZeroEMHalf.LFunction_EM2_bound`. mpmath margin at least `0.53`. HARD. -/
private theorem LEAF_EM_main_beats_window_sixteen_S1_m4x9z (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  subst q
  intro s hσ₀ hσ₁ ht₀ ht₁
  have hχne : χ ≠ 1 := ne_one_of_primitive_sixteen_m4x9z χ hχ
  obtain ⟨j, hrow⟩ := character_row_sixteen_m4x9z χ hχne
  have hTb : s.im ≤ (107/100 : ℝ) := ht₁.trans height_sixteen_le_m4x9z
  have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
  have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by
    norm_num at hTb ⊢; linarith
  by_cases h58 : s.re ≤ 5/8
  · have hσc0 : (((9/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
    have hσc1 : s.re ≤ (((9/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
    have hcell : ‖s - (((9/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 :=
      norm_cell_le_m4x9z s (9/16) (207/200) hσc0 hσc1 htc0 htc1
    have hCσ : 1/(s.re + 1) ≤ ((2/3 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]
      norm_num; linarith
    exact main_beats_cell_sixteen_m4x9z 0 j χ hrow s hσ₀ (le_of_lt hσ₁) ht₀ hTb
      hσc0 hσc1 hcell hCσ
  by_cases h34 : s.re ≤ 3/4
  · have hσc0 : (((11/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
    have hσc1 : s.re ≤ (((11/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
    have hcell : ‖s - (((11/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 :=
      norm_cell_le_m4x9z s (11/16) (207/200) hσc0 hσc1 htc0 htc1
    have hCσ : 1/(s.re + 1) ≤ ((8/13 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]
      norm_num; linarith
    exact main_beats_cell_sixteen_m4x9z 1 j χ hrow s hσ₀ (le_of_lt hσ₁) ht₀ hTb
      hσc0 hσc1 hcell hCσ
  by_cases h78 : s.re ≤ 7/8
  · have hσc0 : (((13/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
    have hσc1 : s.re ≤ (((13/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
    have hcell : ‖s - (((13/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 :=
      norm_cell_le_m4x9z s (13/16) (207/200) hσc0 hσc1 htc0 htc1
    have hCσ : 1/(s.re + 1) ≤ ((4/7 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]
      norm_num; linarith
    exact main_beats_cell_sixteen_m4x9z 2 j χ hrow s hσ₀ (le_of_lt hσ₁) ht₀ hTb
      hσc0 hσc1 hcell hCσ
  · have hσc0 : (((15/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
    have hσc1 : s.re ≤ (((15/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
    have hcell : ‖s - (((15/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 :=
      norm_cell_le_m4x9z s (15/16) (207/200) hσc0 hσc1 htc0 htc1
    have hCσ : 1/(s.re + 1) ≤ ((8/15 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]
      norm_num; linarith
    exact main_beats_cell_sixteen_m4x9z 3 j χ hrow s hσ₀ (le_of_lt hσ₁) ht₀ hTb
      hσc0 hσc1 hcell hCσ

/-- Assembly, burst 20261129 S1 F3164-window-split-p2: the statement of
`LEAF_rightHalf_window_sixteen_S1` character for character. At a zero `ρ` in the window the
left side of `Feed1127LowZeroEMHalf.LFunction_EM2_bound` with `N = 3` is the norm of the main
term, which `LEAF_EM_main_beats_window_sixteen_S1_m4x9z` puts strictly above the same bound. -/
private theorem LEAF_rightHalf_window_sixteen_S1_of_m4x9z (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 1 < ρ.im →
      2 * Real.pi * Real.exp 1 / (q : ℝ) < ρ.im := by
  intro ρ hL h0 h1 ht
  by_contra hle
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    norm_num at h1
  have hA := Feed1127LowZeroEMHalf.LFunction_EM2_bound χ (by linarith) hρ1 3
  rw [hL, zero_sub, norm_neg] at hA
  have hB := LEAF_EM_main_beats_window_sixteen_S1_m4x9z χ hχ hq ρ h0 h1 ht (not_lt.mp hle)
  exact lt_irrefl _ (lt_of_le_of_lt hA hB)

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's rigorous verification [Pla11]
of the zeros of `L(s, χ)` for small conductor, here conductor `16` restricted to the right half
of the window: a primitive character `χ` mod `16` has no zero `ρ` with `1/2 ≤ Re ρ < 1` and
`1 < Im ρ ≤ 2πe/16`. The left half follows by the functional equation. Class HARD.
mpmath: argument principle winding `0` on `[-1/2, 3/2] × [1, 2πe/16]` for all four primitive
characters mod `16`. -/
theorem LEAF_rightHalf_window_sixteen_S1 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 1 < ρ.im →
      2 * Real.pi * Real.exp 1 / (q : ℝ) < ρ.im := by
  exact LEAF_rightHalf_window_sixteen_S1_of_m4x9z χ hχ hq

/-- Assembly, burst 20261129 S1 F3164-window-split: the statement of
`LEAF_window_empty_sixteen_F3164` character for character. A zero with `Re ρ ≥ 1/2` is excluded
by `LEAF_rightHalf_window_sixteen_S1`; a zero with `Re ρ < 1/2` reflects to `1 - conj ρ`, real
part in `(1/2, 1)`, same imaginary part, by
`Feed1127LowZeroRightHalf.LFunction_one_sub_conj_eq_zero`, and is excluded the same way. -/
theorem LEAF_window_empty_sixteen_F3164_split (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro ρ hρ ⟨_, him⟩
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨hL, h0, h1, habs⟩ := hρ
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := le_trans (le_abs_self _) habs
  have hq1 : q ≠ 1 := by omega
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · have := LEAF_rightHalf_window_sixteen_S1 χ hχ hq ρ hL h h1 him
    linarith
  · have hz := Feed1127LowZeroRightHalf.LFunction_one_sub_conj_eq_zero χ hχ hq1 hL h0 h1
    have := LEAF_rightHalf_window_sixteen_S1 χ hχ hq _ hz (by simp; linarith)
      (by simp; linarith) (by simpa using him)
    simp at this
    linarith

example : type_of% @LEAF_window_empty_sixteen_F3164_split =
    type_of% @LEAF_window_empty_sixteen_F3164 := rfl

end LeanLab.HelfgottMajor.ZeroCount1623

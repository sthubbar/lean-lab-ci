/-
P0069 pages 11 and 12, display 3.4. CODEX task918.
Recenter the window for the published bounded-height count. At the upper
amplitude scale, complete a smooth character sum before using Halasz.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp492b
import LeanLab.BHP1997.CriticalLine605
import LeanLab.BHP1997.SPLIT_leaf_bounded_height_count
import LeanLab.HardyLittlewood1923.PrimitiveGauss
import Mathlib.Analysis.Fourier.ZMod

namespace LeanLab.BHP1997.UnitWindow918

open Classical Complex Finset
open scoped ComplexConjugate

/-- The exponential phase shift has unit norm. PROVED helper. -/
private theorem phase_shift_norm_z6q4 (t0 : ℝ) (n : ℕ) :
    ‖Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- A common height shift is absorbed by the coefficient phase. PROVED helper. -/
private theorem dir_phase_term_z6q4 {q : ℕ} (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (t0 t : ℝ) (n : ℕ) (hn : 0 < (n : ℝ)) :
    (a n * Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I)) *
        χ (n : ZMod q) / (n : ℂ) ^ Thm4.half (t - t0)
      = a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
  have h1 := Decomp513a.critical_line_term n hn (a n) (χ (n : ZMod q)) t
  have h2 := Decomp513a.critical_line_term n hn (a n) (χ (n : ZMod q)) (t - t0)
  have hexp : Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((Real.log n * (t - t0) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (a n * Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I)) *
        χ (n : ZMod q) / (n : ℂ) ^ Thm4.half (t - t0)
        = Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I) *
            (a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half (t - t0)) := by ring
    _ = Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I) *
            ((a n / (n : ℂ) ^ (1 / 2 : ℂ)) * χ (n : ZMod q) *
              Complex.exp (-((Real.log n * (t - t0) : ℝ) : ℂ) * Complex.I)) := by
          rw [← h2]
    _ = (a n / (n : ℂ) ^ (1 / 2 : ℂ)) * χ (n : ZMod q) *
            (Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((Real.log n * (t - t0) : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (a n / (n : ℂ) ^ (1 / 2 : ℂ)) * χ (n : ZMod q) *
            Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I) := by rw [hexp]
    _ = a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by rw [h1]

/-- LEAF. EASY. BHP page 11 before display 3.1.
A common height translation twists every coefficient by a unit phase. -/
theorem leaf_recenter {q : ℕ} (S : Finset (ℝ × DirichletCharacter ℂ q))
    (a : ℕ → ℂ) {c1 c2 F V : ℝ} (hc : 0 < c1 * F)
    (hs : Thm4.WellSpaced S)
    (hlarge : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖)
    (hdiam : ∀ p ∈ S, ∀ r ∈ S, |p.1 - r.1| < 1) :
    ∃ (b : ℕ → ℂ) (U : Finset (ℝ × DirichletCharacter ℂ q)),
      (∀ n, ‖b n‖ = ‖a n‖) ∧ U.card = S.card ∧ Thm4.WellSpaced U ∧
      (∀ p ∈ U, |p.1| ≤ 1) ∧
      (∀ p ∈ U, V ≤ ‖Thm4.dirPoly b c1 c2 F p.2 (Thm4.half p.1)‖) := by
  classical
  by_cases hS : S = ∅
  · refine ⟨a, ∅, ?_⟩
    simp [hS, Thm4.WellSpaced]
  · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let t0 : ℝ := p0.1
    let b : ℕ → ℂ := fun n =>
      a n * Complex.exp (-((Real.log n * t0 : ℝ) : ℂ) * Complex.I)
    let U : Finset (ℝ × DirichletCharacter ℂ q) :=
      S.image (fun p : ℝ × DirichletCharacter ℂ q => (p.1 - t0, p.2))
    have hinj : Function.Injective
        (fun p : ℝ × DirichletCharacter ℂ q => (p.1 - t0, p.2)) := by
      intro p r h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by linarith [h.1]) h.2
    refine ⟨b, U, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      simp only [b, norm_mul]
      rw [phase_shift_norm_z6q4 t0 n, mul_one]
    · exact Finset.card_image_of_injective S hinj
    · intro y hy z hz hyz hχ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      have hpr : p ≠ r := by
        intro h; exact hyz (by rw [h])
      have hdiff : |(p.1 - t0) - (r.1 - t0)| = |p.1 - r.1| := by
        congr 1; ring
      rw [hdiff]
      exact hs p hp r hr hpr (by simpa using hχ)
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (hdiam p hp p0 hp0).le
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have hpoly : Thm4.dirPoly b c1 c2 F p.2 (Thm4.half (p.1 - t0)) =
          Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1) := by
        simp only [Thm4.dirPoly]
        apply Finset.sum_congr rfl
        intro n hnmem
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hnmem
        have hnpos : 0 < (n : ℝ) := by linarith
        have hterm := dir_phase_term_z6q4 a p.2 t0 p.1 n hnpos
        simpa only [b] using hterm
      rw [hpoly]
      exact hlarge p hp

/-- CONDITIONAL on BoundedHeightCount367.leaf_bounded_height_mean_square_t367,
BoundedHeightCount367.leaf_bounded_height_halasz_threshold_t367,
BoundedHeightCount367.leaf_bounded_height_cube_range_t367, and
BoundedHeightCount367.leaf_bounded_height_intermediate_range_t367.
P0069 page 11 Lemma 1 display 3.4 at bounded height.
Use T equal to three after enlarging the ambient parameter by a fixed factor. -/
theorem leaf_bounded_height_count :
    ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ C : ℝ, 0 < C ∧
      ∀ (x F V : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
        Thm4.CoeffBound a B → 2 ≤ x → 2 ≤ F → F ≤ x →
        1 ≤ q → (q : ℝ) ≤ x → 0 < V → Thm4.WellSpaced S →
        (∀ p ∈ S, |p.1| ≤ 1) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) :=
  BoundedHeightCount367.leaf_bounded_height_count_split_t367

/- A compact trapezoid with a plateau at the polynomial support, written inline
because no new definition is allowed. -/
/- The weighted logarithmic phase sampled at positive multiples of e, written
inline because no new definition is allowed. -/

/-- LEAF. EASY. BHP page 12, smoothing the length term.
The trapezoid majorizes the polynomial support and has total mass of order F. -/
private theorem window_weight_nonneg_n8q2 (c1 c2 F : ℝ) (n : ℤ) :
    0 ≤ max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2))) :=
  le_max_left _ _

/-- The trapezoid weight is at most one. PROVED helper. -/
private theorem window_weight_le_one_n8q2 (c1 c2 F : ℝ) (n : ℤ) :
    max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2))) ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem leaf_window_weight {c1 c2 F : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2)
    (hF : 2 ≤ F) :
    (Function.support (fun n : ℤ => max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2))))).Finite ∧
      (∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F →
        1 ≤ max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2)))) ∧
      (∑' n : ℤ, max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
        ((2 * c2 - (n : ℝ) / F) / c2)))) ≤ (2 * c2 + 1) * F := by
  let w : ℤ → ℝ := fun n => max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2)))
  change (Function.support w).Finite ∧
      (∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F → 1 ≤ w n) ∧
      (∑' n : ℤ, w n) ≤ (2 * c2 + 1) * F
  have hF0 : 0 < F := by linarith
  have hhalf : 0 < c1 / 2 := by linarith
  have hc2pos : 0 < c2 := hc1.trans hc2
  have hsupp : ∀ n : ℤ, w n ≠ 0 →
      c1 * F / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * c2 * F := by
    intro n hn
    constructor
    · by_contra hcon
      have hle : (n : ℝ) ≤ c1 * F / 2 := le_of_not_gt hcon
      have hA : ((n : ℝ) / F - c1 / 2) / (c1 / 2) ≤ 0 := by
        have hnf : (n : ℝ) / F ≤ c1 / 2 := by
          rw [div_le_iff₀ hF0]
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hhalf.le
      have hmin : min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2)) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans hA)
      have hw0 : w n = 0 := by
        change max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2))) = 0
        exact max_eq_left hmin
      exact hn hw0
    · by_contra hcon
      have hge : 2 * c2 * F ≤ (n : ℝ) := le_of_not_gt hcon
      have hB : (2 * c2 - (n : ℝ) / F) / c2 ≤ 0 := by
        have hnf : 2 * c2 ≤ (n : ℝ) / F := by
          rw [le_div_iff₀ hF0]
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc2pos.le
      have hmin : min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2)) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans hB)
      have hw0 : w n = 0 := by
        change max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (n : ℝ) / F) / c2))) = 0
        exact max_eq_left hmin
      exact hn hw0
  have hfin : (Function.support w).Finite := by
    refine (Set.finite_Ioo (a := ⌊c1 * F / 2⌋) (b := ⌈2 * c2 * F⌉)).subset ?_
    intro n hn
    obtain ⟨hlo, hhi⟩ := hsupp n (by simpa [Function.mem_support] using hn)
    rw [Set.mem_Ioo]
    constructor
    · have h1 : ((⌊c1 * F / 2⌋ : ℤ) : ℝ) < (n : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (c1 * F / 2)) hlo
      exact_mod_cast h1
    · have h2 : (n : ℝ) < ((⌈2 * c2 * F⌉ : ℤ) : ℝ) :=
        lt_of_lt_of_le hhi (Int.le_ceil (2 * c2 * F))
      exact_mod_cast h2
  have hmajor : ∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F → 1 ≤ w n := by
    intro n hlo hhi
    have hlo' : c1 < (n : ℝ) / F := by
      rw [lt_div_iff₀ hF0]
      linarith
    have hhi' : (n : ℝ) / F < c2 := by
      rw [div_lt_iff₀ hF0]
      linarith
    have hA : 1 ≤ ((n : ℝ) / F - c1 / 2) / (c1 / 2) := by
      rw [le_div_iff₀ hhalf]
      linarith
    have hB : 1 ≤ (2 * c2 - (n : ℝ) / F) / c2 := by
      rw [le_div_iff₀ hc2pos]
      linarith
    have hmin : 1 ≤ min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
        ((2 * c2 - (n : ℝ) / F) / c2)) :=
      le_min le_rfl (le_min hA hB)
    change 1 ≤ max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2)))
    rw [max_eq_right (by linarith)]
    exact hmin
  have hsum : (∑' n : ℤ, w n) ≤ (2 * c2 + 1) * F := by
    let L : ℤ := ⌊c1 * F / 2⌋
    let U : ℤ := ⌈2 * c2 * F⌉
    have hsub : Function.support w ⊆ (Finset.Ioo L U : Set ℤ) := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := hsupp n (by simpa [Function.mem_support] using hn)
      rw [Finset.mem_coe, Finset.mem_Ioo]
      dsimp only [L, U]
      constructor
      · have h1 : ((⌊c1 * F / 2⌋ : ℤ) : ℝ) < (n : ℝ) :=
          lt_of_le_of_lt (Int.floor_le (c1 * F / 2)) hlo
        exact_mod_cast h1
      · have h2 : (n : ℝ) < ((⌈2 * c2 * F⌉ : ℤ) : ℝ) :=
          lt_of_lt_of_le hhi (Int.le_ceil (2 * c2 * F))
        exact_mod_cast h2
    have htsum : (∑' n : ℤ, w n) = ∑ n ∈ Finset.Ioo L U, w n := by
      refine tsum_eq_sum ?_
      intro n hn
      by_contra hne
      exact hn (hsub (by simpa [Function.mem_support] using hne))
    rw [htsum]
    have hle1 : ∀ n : ℤ, w n ≤ 1 := by
      intro n
      change max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
        ((2 * c2 - (n : ℝ) / F) / c2))) ≤ 1
      exact window_weight_le_one_n8q2 c1 c2 F n
    have hcardle : ∑ n ∈ Finset.Ioo L U, w n ≤ ((Finset.Ioo L U).card : ℝ) := by
      calc
        ∑ n ∈ Finset.Ioo L U, w n ≤ ∑ _n ∈ Finset.Ioo L U, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => hle1 n
        _ = ((Finset.Ioo L U).card : ℝ) := by simp
    refine hcardle.trans ?_
    have hlt : L < U := by
      have hlo : c1 * F / 2 < 2 * c2 * F := by nlinarith [hc1, hc2pos, hF0]
      dsimp only [L, U]
      have h1 : ((⌊c1 * F / 2⌋ : ℤ) : ℝ) < ((⌈2 * c2 * F⌉ : ℤ) : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (c1 * F / 2))
          (lt_of_lt_of_le hlo (Int.le_ceil (2 * c2 * F)))
      exact_mod_cast h1
    have hcard : ((Finset.Ioo L U).card : ℤ) = U - L - 1 := by
      have h := Int.card_Ioo_of_lt L U hlt
      simpa using h
    have hcardR : ((Finset.Ioo L U).card : ℝ) = ((U : ℤ) : ℝ) - ((L : ℤ) : ℝ) - 1 := by
      exact_mod_cast hcard
    have hUbound : ((U : ℤ) : ℝ) < 2 * c2 * F + 1 := by
      dsimp only [U]
      exact Int.ceil_lt_add_one (2 * c2 * F)
    have hLbound : c1 * F / 2 - 1 < ((L : ℤ) : ℝ) := by
      dsimp only [L]
      exact Int.sub_one_lt_floor (c1 * F / 2)
    have hc1F : 0 < c1 * F := mul_pos hc1 hF0
    rw [hcardR, show (2 * c2 + 1) * F = 2 * c2 * F + F by ring]
    linarith
  exact ⟨hfin, hmajor, hsum⟩

private theorem phase_norm_h4v9 (u x : ℝ) : ‖Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
private theorem phase_hasDerivAt_h4v9 (u : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x : ℝ => Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I)) (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (y : ℂ))) y := by
  have hreal : HasDerivAt (fun x : ℝ => Real.log x * u) (y⁻¹ * u) y := (Real.hasDerivAt_log hy.ne').mul_const u
  have hcast : HasDerivAt (fun x : ℝ => ((Real.log x * u : ℝ) : ℂ))
      (((y⁻¹ * u : ℝ) : ℂ)) y := hreal.ofReal_comp
  have hg0 : HasDerivAt (fun x : ℝ => -((Real.log x * u : ℝ) : ℂ) * Complex.I)
      ((-(((y⁻¹ * u : ℝ) : ℂ))) * Complex.I) y := hcast.neg.mul_const Complex.I
  have hcexp := (Complex.hasDerivAt_exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I)).comp y hg0
  have hfun : (Complex.exp ∘ fun x : ℝ => -((Real.log x * u : ℝ) : ℂ) * Complex.I) =
      (fun x : ℝ => Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I)) := rfl
  rw [hfun] at hcexp
  convert hcexp using 1
  congr 1
  push_cast
  field_simp [hy.ne']
  try ring
private theorem phase_hasDerivAt2_h4v9 (u : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (fun x : ℝ => Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (x : ℂ))) (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)) y := by
  have hP : HasDerivAt (fun x : ℝ => Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I))
      (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (y : ℂ))) y := phase_hasDerivAt_h4v9 u hy
  have hinvC : HasDerivAt (fun z : ℂ => z⁻¹) (-((y : ℂ) ^ 2)⁻¹) (y : ℂ) := hasDerivAt_inv (by exact_mod_cast hy.ne')
  have hinvR : HasDerivAt (fun x : ℝ => ((x : ℂ))⁻¹) (-((y : ℂ) ^ 2)⁻¹) y := hinvC.comp_ofReal
  have hA0 : HasDerivAt (fun x : ℝ => (-(u : ℂ) * Complex.I) * ((x : ℂ))⁻¹)
      ((-(u : ℂ) * Complex.I) * (-((y : ℂ) ^ 2)⁻¹)) y := hinvR.const_mul (-(u : ℂ) * Complex.I)
  have hAfun : (fun x : ℝ => (-(u : ℂ) * Complex.I) * ((x : ℂ))⁻¹) =
      (fun x : ℝ => -(u : ℂ) * Complex.I / (x : ℂ)) := by
    funext x
    rw [div_eq_mul_inv]
  rw [hAfun] at hA0
  have hmul := hP.mul hA0
  convert hmul using 1
  field_simp [hy.ne']
  try ring_nf
  try rw [Complex.I_sq]
  try ring
private theorem phase_deriv_norm_h4v9 {u y a : ℝ} (hy : 0 < y) (ha : 0 < a) (hya : a ≤ y) (hu : |u| ≤ 1) : ‖Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (y : ℂ))‖ ≤ 1 / a := by
  rw [norm_mul, phase_norm_h4v9, one_mul]
  have hden : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hnum : ‖-(u : ℂ) * Complex.I / (y : ℂ)‖ = |u| / y := by
    rw [norm_div, norm_mul, norm_neg, hden]
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hnum]
  calc
    |u| / y ≤ 1 / y := div_le_div_of_nonneg_right hu hy.le
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hya
private theorem phase_second_norm_h4v9 {u y a : ℝ} (hy : 0 < y) (ha : 0 < a) (hya : a ≤ y) (hu : |u| ≤ 1) : ‖Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)‖ ≤ 2 / a ^ 2 := by
  rw [norm_mul, phase_norm_h4v9, one_mul, norm_div, norm_pow]
  have hden : ‖(y : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  rw [hden]
  have hnum : ‖(u : ℂ) * Complex.I - (u : ℂ) ^ 2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(u : ℂ) * Complex.I‖ = |u| := by
      rw [norm_mul]
      simp [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(u : ℂ) ^ 2‖ = |u| ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2]
    have hsq : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
    linarith
  have hy2 : 0 < y ^ 2 := by positivity
  have ha2 : 0 < a ^ 2 := by positivity
  calc
    ‖(u : ℂ) * Complex.I - (u : ℂ) ^ 2‖ / y ^ 2 ≤ 2 / y ^ 2 := div_le_div_of_nonneg_right hnum hy2.le
    _ ≤ 2 / a ^ 2 := div_le_div_of_nonneg_left (by norm_num) ha2 (by nlinarith [ha.le, hya])
-- WEIGHT LEMMAS
private theorem weight_zero_left_h4v9 {c1 c2 y : ℝ} (hc1 : 0 < c1) (hy : y ≤ c1 / 2) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) = 0 := by
  have hA : ((y - c1 / 2) / (c1 / 2)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith : 0 ≤ c1 / 2)
  have hmin : min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2) ≤ 0 := (min_le_left _ _).trans hA
  have hmin2 : min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2)) ≤ 0 := (min_le_right _ _).trans hmin
  exact max_eq_left hmin2
private theorem weight_zero_right_h4v9 {c1 c2 y : ℝ} (hc2 : 0 < c2) (hy : 2 * c2 ≤ y) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) = 0 := by
  have hB : ((2 * c2 - y) / c2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc2.le
  have hmin : min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2) ≤ 0 := (min_le_right _ _).trans hB
  have hmin2 : min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2)) ≤ 0 := (min_le_right _ _).trans hmin
  exact max_eq_left hmin2
private theorem weight_rising_h4v9 {c1 c2 y : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (hy0 : c1 / 2 ≤ y) (hy1 : y ≤ c1) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) = (y - c1 / 2) / (c1 / 2) := by
  have hc2pos : 0 < c2 := hc1.trans hc2
  have ha : 0 < c1 / 2 := by linarith
  have hA0 : 0 ≤ (y - c1 / 2) / (c1 / 2) := div_nonneg (by linarith) ha.le
  have hA1 : (y - c1 / 2) / (c1 / 2) ≤ 1 := by
    rw [div_le_one ha]
    linarith
  have hB1 : 1 ≤ (2 * c2 - y) / c2 := by
    rw [le_div_iff₀ hc2pos]
    linarith
  have h1 : min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2) =
      (y - c1 / 2) / (c1 / 2) := min_eq_left (hA1.trans hB1)
  rw [h1, min_eq_right hA1, max_eq_right hA0]
private theorem weight_one_h4v9 {c1 c2 y : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (hy0 : c1 ≤ y) (hy1 : y ≤ c2) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) = 1 := by
  have hc2pos : 0 < c2 := hc1.trans hc2
  have ha : 0 < c1 / 2 := by linarith
  have hA1 : 1 ≤ (y - c1 / 2) / (c1 / 2) := by
    rw [le_div_iff₀ ha]
    linarith
  have hB1 : 1 ≤ (2 * c2 - y) / c2 := by
    rw [le_div_iff₀ hc2pos]
    linarith
  have h1 : 1 ≤ min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2) := le_min hA1 hB1
  rw [min_eq_left h1, max_eq_right zero_le_one]
private theorem weight_falling_h4v9 {c1 c2 y : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (hy0 : c2 ≤ y) (hy1 : y ≤ 2 * c2) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) = (2 * c2 - y) / c2 := by
  have hc2pos : 0 < c2 := hc1.trans hc2
  have ha : 0 < c1 / 2 := by linarith
  have hB0 : 0 ≤ (2 * c2 - y) / c2 := div_nonneg (by linarith) hc2pos.le
  have hB1 : (2 * c2 - y) / c2 ≤ 1 := by
    rw [div_le_one hc2pos]
    linarith
  have hA1 : 1 ≤ (y - c1 / 2) / (c1 / 2) := by
    rw [le_div_iff₀ ha]
    linarith
  have h1 : min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2) =
      (2 * c2 - y) / c2 := min_eq_right (hB1.trans hA1)
  rw [h1, min_eq_right hB1, max_eq_right hB0]
private theorem weight_nonneg_h4v9 (c1 c2 y : ℝ) : 0 ≤ max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) := le_max_left _ _
private theorem weight_le_one_h4v9 (c1 c2 y : ℝ) : max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
private theorem weight_lipschitz_h4v9 {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) : LipschitzWith ⟨2 / c1, div_nonneg (by norm_num) hc1.le⟩ (fun y : ℝ => max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2)))) := by
  have hc2pos : 0 < c2 := hc1.trans hc2
  have hKpos : (0 : ℝ) < 2 / c1 := div_pos (by norm_num) hc1
  let K0 : NNReal := ⟨2 / c1, div_nonneg (by norm_num) hc1.le⟩
  have hA : LipschitzWith K0 (fun y : ℝ => (y - c1 / 2) / (c1 / 2)) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hlin : (x - c1 / 2) / (c1 / 2) - (y - c1 / 2) / (c1 / 2) =
        (2 / c1) * (x - y) := by
      have hc1h : c1 / 2 ≠ 0 := by positivity
      field_simp [hc1.ne', hc1h]
      ring
    change |(x - c1 / 2) / (c1 / 2) - (y - c1 / 2) / (c1 / 2)| ≤ (K0 : ℝ) * |x - y|
    have hK0 : (K0 : ℝ) = 2 / c1 := rfl
    rw [hlin, abs_mul, abs_of_pos hKpos, hK0]
  have hB : LipschitzWith K0 (fun y : ℝ => (2 * c2 - y) / c2) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hlin : (2 * c2 - x) / c2 - (2 * c2 - y) / c2 = (-(1 / c2)) * (x - y) := by
      field_simp [hc2pos.ne']
      ring
    change |(2 * c2 - x) / c2 - (2 * c2 - y) / c2| ≤ (K0 : ℝ) * |x - y|
    have hK0 : (K0 : ℝ) = 2 / c1 := rfl
    rw [hlin, abs_mul, abs_neg, abs_of_pos (div_pos one_pos hc2pos), hK0]
    have hle : 1 / c2 ≤ 2 / c1 := by
      rw [div_le_div_iff₀ hc2pos hc1]
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg (x - y))
  have hmin : LipschitzWith K0
      (fun y : ℝ => min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2)) := by
    simpa only [max_self] using hA.min hB
  have hmin1 : LipschitzWith K0
      (fun y : ℝ => min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) := by
    simpa only [max_self] using hmin.const_min 1
  simpa only [max_self] using hmin1.const_max 0
private theorem weight_abs_lipschitz_h4v9 {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (x y : ℝ) : |max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2))) - max 0 (min 1 (min ((x - c1 / 2) / (c1 / 2)) ((2 * c2 - x) / c2)))| ≤ (2 / c1) * |y - x| := by
  have h := (weight_lipschitz_h4v9 hc1 hc2).dist_le_mul y x
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h
private theorem phase_lipschitz_h4v9 {u a : ℝ} (ha : 0 < a) (hu : |u| ≤ 1) {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) : ‖Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) - Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I)‖ ≤ (1 / a) * |y - x| := by
  rcases le_total x y with hxy | hyx
  · have hmem : ∀ t ∈ Set.Icc x y, a ≤ t := fun t ht => hx.trans ht.1
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun t : ℝ => Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I))
        (f' := fun t : ℝ => Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (t : ℂ)))
        (C := 1 / a) (a := x) (b := y)
        (fun t ht => (phase_hasDerivAt_h4v9 u (lt_of_lt_of_le ha (hmem t ht))).hasDerivWithinAt)
        (fun t ht => phase_deriv_norm_h4v9 (lt_of_lt_of_le ha (hmem t (Set.Ico_subset_Icc_self ht))) ha (hmem t (Set.Ico_subset_Icc_self ht)) hu)
    have h := hseg y (⟨hxy, le_rfl⟩ : y ∈ Set.Icc x y)
    have habs : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hxy)
    rw [habs]
    exact h
  · have hmem : ∀ t ∈ Set.Icc y x, a ≤ t := fun t ht => hy.trans ht.1
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun t : ℝ => Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I))
        (f' := fun t : ℝ => Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (t : ℂ)))
        (C := 1 / a) (a := y) (b := x)
        (fun t ht => (phase_hasDerivAt_h4v9 u (lt_of_lt_of_le ha (hmem t ht))).hasDerivWithinAt)
        (fun t ht => phase_deriv_norm_h4v9 (lt_of_lt_of_le ha (hmem t (Set.Ico_subset_Icc_self ht))) ha (hmem t (Set.Ico_subset_Icc_self ht)) hu)
    have h := hseg x (⟨hyx, le_rfl⟩ : x ∈ Set.Icc y x)
    have hnorm : ‖Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I)‖ =
        ‖Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I)‖ := by
      rw [show Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) - Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I) = -(Complex.exp (-((Real.log x * u : ℝ) : ℂ) * Complex.I) - Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
    rw [hnorm]
    have habs : |y - x| = x - y := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [habs]
    exact h
private theorem product_lipschitz_h4v9 {W : ℝ → ℝ} {P : ℝ → ℂ} {a K : ℝ} (hK : 0 < K) (hWlip : ∀ x y : ℝ, |W y - W x| ≤ K * |y - x|) (hWval : ∀ x : ℝ, 0 ≤ W x ∧ W x ≤ 1) (hPlip : ∀ x y : ℝ, a ≤ x → a ≤ y → ‖P y - P x‖ ≤ K * |y - x|) (hPnorm : ∀ x : ℝ, a ≤ x → ‖P x‖ = 1) {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) : ‖(W y : ℂ) * P y - (W x : ℂ) * P x‖ ≤ (2 * K) * |y - x| := by
  have hdecomp : (W y : ℂ) * P y - (W x : ℂ) * P x =
      ((W y - W x : ℝ) : ℂ) * P y + (W x : ℂ) * (P y - P x) := by
    push_cast
    ring
  rw [hdecomp]
  calc
    ‖((W y - W x : ℝ) : ℂ) * P y + (W x : ℂ) * (P y - P x)‖
        ≤ ‖((W y - W x : ℝ) : ℂ) * P y‖ + ‖(W x : ℂ) * (P y - P x)‖ := norm_add_le _ _
    _ = |W y - W x| * ‖P y‖ + |W x| * ‖P y - P x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (K * |y - x|) * 1 + 1 * (K * |y - x|) := by
          apply add_le_add
          · exact mul_le_mul (hWlip x y) (le_of_eq (hPnorm y hy)) (norm_nonneg _)
              (mul_nonneg hK.le (abs_nonneg _))
          · have hwxabs : |W x| ≤ 1 := by
              rw [abs_of_nonneg (hWval x).1]
              exact (hWval x).2
            exact mul_le_mul hwxabs (hPlip x y hx hy) (norm_nonneg _) (by norm_num)
    _ = (2 * K) * |y - x| := by ring
private theorem global_lipschitz_h4v9 {W : ℝ → ℝ} {P : ℝ → ℂ} {a d K : ℝ} (ha : 0 < a) (had : a ≤ d) (hK : 0 < K) (hWlip : ∀ x y : ℝ, |W y - W x| ≤ K * |y - x|) (hWval : ∀ x : ℝ, 0 ≤ W x ∧ W x ≤ 1) (hWzeroL : ∀ y : ℝ, y ≤ a → W y = 0) (hWzeroR : ∀ y : ℝ, d ≤ y → W y = 0) (hPlip : ∀ x y : ℝ, a ≤ x → a ≤ y → ‖P y - P x‖ ≤ K * |y - x|) (hPnorm : ∀ x : ℝ, a ≤ x → ‖P x‖ = 1) (x y : ℝ) : ‖(W y : ℂ) * P y - (W x : ℂ) * P x‖ ≤ (2 * K) * |y - x| := by
  have hmid : ∀ s t : ℝ, a ≤ s → a ≤ t →
      ‖(W t : ℂ) * P t - (W s : ℂ) * P s‖ ≤ (2 * K) * |t - s| := fun s t hs ht => product_lipschitz_h4v9 hK hWlip hWval hPlip hPnorm hs ht
  have hGa : (W a : ℂ) * P a = 0 := by
    rw [hWzeroL a le_rfl]
    simp
  have hGd : (W d : ℂ) * P d = 0 := by
    rw [hWzeroR d le_rfl]
    simp
  have hnonneg : 0 ≤ (2 * K) * |y - x| := mul_nonneg (by positivity) (abs_nonneg _)
  by_cases hxL : x ≤ a
  · have hGx : (W x : ℂ) * P x = 0 := by
      rw [hWzeroL x hxL]
      simp
    rw [hGx, sub_zero]
    by_cases hyL : y ≤ a
    · have hGy : (W y : ℂ) * P y = 0 := by
        rw [hWzeroL y hyL]
        simp
      rw [hGy, norm_zero]
      exact hnonneg
    · push_neg at hyL
      by_cases hyR : d ≤ y
      · have hGy : (W y : ℂ) * P y = 0 := by
          rw [hWzeroR y hyR]
          simp
        rw [hGy, norm_zero]
        exact hnonneg
      · push_neg at hyR
        have hb := hmid a y le_rfl (le_of_lt hyL)
        rw [hGa, sub_zero] at hb
        have hle : |y - a| ≤ |y - x| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ y - a), abs_of_nonneg (by linarith : 0 ≤ y - x)]
          linarith
        exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  · push_neg at hxL
    by_cases hyL : y ≤ a
    · have hGy : (W y : ℂ) * P y = 0 := by
        rw [hWzeroL y hyL]
        simp
      rw [hGy, zero_sub, norm_neg]
      by_cases hxR : d ≤ x
      · have hGx : (W x : ℂ) * P x = 0 := by
          rw [hWzeroR x hxR]
          simp
        rw [hGx, norm_zero]
        exact hnonneg
      · push_neg at hxR
        have hb := hmid a x le_rfl (le_of_lt hxL)
        rw [hGa, sub_zero] at hb
        have hle : |x - a| ≤ |y - x| := by
          rw [abs_of_nonneg (by linarith : 0 ≤ x - a)]
          rw [show |y - x| = x - y by rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ x - y)]]
          linarith
        exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    · push_neg at hyL
      have hxa : a ≤ x := le_of_lt hxL
      have hya : a ≤ y := le_of_lt hyL
      by_cases hxR : d ≤ x
      · have hGx : (W x : ℂ) * P x = 0 := by
          rw [hWzeroR x hxR]
          simp
        rw [hGx, sub_zero]
        by_cases hyR : d ≤ y
        · have hGy : (W y : ℂ) * P y = 0 := by
            rw [hWzeroR y hyR]
            simp
          rw [hGy, norm_zero]
          exact hnonneg
        · push_neg at hyR
          have hb := hmid y d hya (by linarith [ha, had])
          rw [hGd, zero_sub, norm_neg] at hb
          have hle : |d - y| ≤ |y - x| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ d - y)]
            rw [show |y - x| = x - y by rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ x - y)]]
            linarith
          exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
      · push_neg at hxR
        by_cases hyR : d ≤ y
        · have hGy : (W y : ℂ) * P y = 0 := by
            rw [hWzeroR y hyR]
            simp
          rw [hGy, zero_sub, norm_neg]
          have hb := hmid x d hxa (by linarith [ha, had])
          rw [hGd, zero_sub, norm_neg] at hb
          have hle : |d - x| ≤ |y - x| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ d - x), abs_of_nonneg (by linarith : 0 ≤ y - x)]
            linarith
          exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
        · push_neg at hyR
          exact hmid x y hxa hya
private theorem tsum_real_eq_sum_of_support_subset_h4v9 {g : ℤ → ℝ} {J : Finset ℤ} (hsub : Function.support g ⊆ (J : Set ℤ)) : (∑' n : ℤ, g n) = ∑ n ∈ J, g n := by
  refine tsum_eq_sum ?_
  intro n hn
  have hnot : n ∉ Function.support g := fun hs => hn (hsub hs)
  simpa [Function.mem_support] using hnot
private theorem int_Icc_floor_ceil_card_le_h4v9 (L U : ℝ) (hLU : L ≤ U) : ((Finset.Icc (⌊L⌋ : ℤ) (⌈U⌉ : ℤ)).card : ℝ) ≤ U - L + 3 := by
  have hle_real : (⌊L⌋ : ℝ) ≤ (⌈U⌉ : ℝ) := by
    linarith [Int.floor_le L, Int.le_ceil U, hLU]
  have hle : (⌊L⌋ : ℤ) ≤ (⌈U⌉ : ℤ) := by exact_mod_cast hle_real
  have hcardZ : ((Finset.Icc (⌊L⌋ : ℤ) (⌈U⌉ : ℤ)).card : ℤ) =
      (⌈U⌉ : ℤ) + 1 - ⌊L⌋ := by
    have h := Int.card_Icc_of_le (a := (⌊L⌋ : ℤ)) (b := (⌈U⌉ : ℤ)) (by omega)
    simpa using h
  have hcardR : ((Finset.Icc (⌊L⌋ : ℤ) (⌈U⌉ : ℤ)).card : ℝ) =
      (⌈U⌉ : ℝ) + 1 - (⌊L⌋ : ℝ) := by exact_mod_cast hcardZ
  rw [hcardR]
  have hL : L - 1 < (⌊L⌋ : ℝ) := Int.sub_one_lt_floor L
  have hU : (⌈U⌉ : ℝ) < U + 1 := Int.ceil_lt_add_one U
  linarith
private theorem int_Icc_three_card_h4v9 (m : ℤ) : ((Finset.Icc (m - 2) m).card : ℝ) = 3 := by
  have hZ : ((Finset.Icc (m - 2) m).card : ℤ) = 3 := by
    have h := Int.card_Icc_of_le (a := m - 2) (b := m) (by omega)
    rw [h]
    ring
  exact_mod_cast hZ
private theorem card_knot_stencils_le_h4v9 {η : ℝ} (hη : 0 < η) (a b c d : ℝ) (J : Finset ℤ) : ((J.filter (fun n : ℤ => ∃ k ∈ ({a, b, c, d} : Finset ℝ), (n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η)).card : ℝ) ≤ 12 := by
  classical
  let T1 : Finset ℤ := Finset.Icc (⌊a / η⌋ - 2) ⌊a / η⌋
  let T2 : Finset ℤ := Finset.Icc (⌊b / η⌋ - 2) ⌊b / η⌋
  let T3 : Finset ℤ := Finset.Icc (⌊c / η⌋ - 2) ⌊c / η⌋
  let T4 : Finset ℤ := Finset.Icc (⌊d / η⌋ - 2) ⌊d / η⌋
  let T : Finset ℤ := T1 ∪ T2 ∪ T3 ∪ T4
  have hknot : ∀ k : ℝ, ∀ n : ℤ,
      (n : ℝ) * η ≤ k → k ≤ ((n : ℝ) + 2) * η →
      n ∈ Finset.Icc (⌊k / η⌋ - 2) ⌊k / η⌋ := by
    intro k n hlo hhi
    have hnle_r : (n : ℝ) ≤ k / η := (le_div_iff₀ hη).mpr hlo
    have hnle : n ≤ ⌊k / η⌋ := Int.le_floor.mpr hnle_r
    have hle_r : k / η ≤ (n : ℝ) + 2 := (div_le_iff₀ hη).mpr hhi
    have hfl : (⌊k / η⌋ : ℝ) ≤ k / η := Int.floor_le (k / η)
    have hreal : (⌊k / η⌋ : ℝ) - 2 ≤ (n : ℝ) := by linarith
    have hge : (⌊k / η⌋ - 2 : ℤ) ≤ n := by
      have hcast : ((⌊k / η⌋ - 2 : ℤ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hcast
    exact Finset.mem_Icc.mpr ⟨hge, hnle⟩
  have hsub : J.filter (fun n : ℤ => ∃ k ∈ ({a, b, c, d} : Finset ℝ), (n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η) ⊆ T := by
    intro n hn
    obtain ⟨_, k, hk, hlo, hhi⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hka | hkb | hkc | hkd
    · rw [hka] at hlo hhi
      have hm := hknot a n hlo hhi
      simp only [T, T1, T2, T3, T4, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl hm))
    · rw [hkb] at hlo hhi
      have hm := hknot b n hlo hhi
      simp only [T, T1, T2, T3, T4, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr hm))
    · rw [hkc] at hlo hhi
      have hm := hknot c n hlo hhi
      simp only [T, T1, T2, T3, T4, Finset.mem_union]
      exact Or.inl (Or.inr hm)
    · rw [hkd] at hlo hhi
      have hm := hknot d n hlo hhi
      simp only [T, T1, T2, T3, T4, Finset.mem_union]
      exact Or.inr hm
  have hsubcard : (J.filter (fun n : ℤ => ∃ k ∈ ({a, b, c, d} : Finset ℝ), (n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η)).card ≤ T.card := Finset.card_le_card hsub
  have hT1 : (T1.card : ℝ) = 3 := int_Icc_three_card_h4v9 ⌊a / η⌋
  have hT2 : (T2.card : ℝ) = 3 := int_Icc_three_card_h4v9 ⌊b / η⌋
  have hT3 : (T3.card : ℝ) = 3 := int_Icc_three_card_h4v9 ⌊c / η⌋
  have hT4 : (T4.card : ℝ) = 3 := int_Icc_three_card_h4v9 ⌊d / η⌋
  have h12 : (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le _ _
  have h123 : ((T1 ∪ T2) ∪ T3).card ≤ (T1 ∪ T2).card + T3.card := Finset.card_union_le _ _
  have h1234 : (((T1 ∪ T2) ∪ T3) ∪ T4).card ≤
      ((T1 ∪ T2) ∪ T3).card + T4.card := Finset.card_union_le _ _
  have hTnat : T.card ≤ 12 := by
    have hTallR : (T.card : ℝ) ≤ 12 := by
      dsimp [T]
      calc
        (((T1 ∪ T2) ∪ T3 ∪ T4).card : ℝ)
            ≤ (((T1 ∪ T2) ∪ T3).card : ℝ) + (T4.card : ℝ) := by
              exact_mod_cast h1234
        _ ≤ ((T1 ∪ T2).card : ℝ) + (T3.card : ℝ) + (T4.card : ℝ) := by
              have h := h123
              have : (((T1 ∪ T2) ∪ T3).card : ℝ) ≤ ((T1 ∪ T2).card : ℝ) + (T3.card : ℝ) := by
                exact_mod_cast h
              linarith
        _ ≤ ((T1.card : ℝ) + (T2.card : ℝ)) + ((T3.card : ℝ) + (T4.card : ℝ)) := by
              have h := h12
              have : ((T1 ∪ T2).card : ℝ) ≤ (T1.card : ℝ) + (T2.card : ℝ) := by exact_mod_cast h
              linarith
        _ = 12 := by rw [hT1, hT2, hT3, hT4]; norm_num
    exact_mod_cast hTallR
  have hcardR : (T.card : ℝ) ≤ 12 := by exact_mod_cast hTnat
  have hsubcardR : (J.filter (fun n : ℤ => ∃ k ∈ ({a, b, c, d} : Finset ℝ), (n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η)).card ≤ (T.card : ℝ) := by
    exact_mod_cast hsubcard
  exact hsubcardR.trans hcardR
private theorem card_shift_union_le_h4v9 (J : Finset ℤ) : (((J.image (fun m : ℤ => m - 2)) ∪ (J.image (fun m : ℤ => m - 1)) ∪ J).card : ℝ) ≤ 3 * (J.card : ℝ) := by
  have h1 : (J.image (fun m : ℤ => m - 2)).card ≤ J.card := Finset.card_image_le
  have h2 : (J.image (fun m : ℤ => m - 1)).card ≤ J.card := Finset.card_image_le
  have h12 : ((J.image (fun m : ℤ => m - 2)) ∪ (J.image (fun m : ℤ => m - 1))).card ≤
      (J.image (fun m : ℤ => m - 2)).card + (J.image (fun m : ℤ => m - 1)).card := Finset.card_union_le _ _
  have h123 : (((J.image (fun m : ℤ => m - 2)) ∪ (J.image (fun m : ℤ => m - 1))) ∪ J).card ≤
      ((J.image (fun m : ℤ => m - 2)) ∪ (J.image (fun m : ℤ => m - 1))).card + J.card := Finset.card_union_le _ _
  have hnat : (((J.image (fun m : ℤ => m - 2)) ∪ (J.image (fun m : ℤ => m - 1)) ∪ J).card) ≤ 3 * J.card := by
    omega
  exact_mod_cast hnat
private theorem second_diff_le_of_deriv2_bound_h4v9 {g g' g'' : ℝ → ℂ} {x η M : ℝ} (hη : 0 < η) (h1 : ∀ y ∈ Set.Icc x (x + 2 * η), HasDerivAt g (g' y) y) (h2 : ∀ y ∈ Set.Icc x (x + 2 * η), HasDerivAt g' (g'' y) y) (h2b : ∀ y ∈ Set.Icc x (x + 2 * η), ‖g'' y‖ ≤ M) : ‖g (x + 2 * η) - 2 * g (x + η) + g x‖ ≤ M * η ^ 2 := by
  have hx2le : x ≤ x + 2 * η := by linarith
  have hg'_lip : ∀ s ∈ Set.Icc x (x + 2 * η), ∀ t ∈ Set.Icc x (x + 2 * η),
      ‖g' t - g' s‖ ≤ M * |t - s| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · have hsub : Set.Icc s t ⊆ Set.Icc x (x + 2 * η) := Set.Icc_subset_Icc hs.1 ht.2
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := g') (f' := g'') (C := M) (a := s) (b := t)
          (fun y hy => (h2 y (hsub hy)).hasDerivWithinAt)
          (fun y hy => h2b y (hsub (Set.Ico_subset_Icc_self hy)))
      have h := hseg t (⟨hst, le_rfl⟩ : t ∈ Set.Icc s t)
      simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using h
    · have hsub : Set.Icc t s ⊆ Set.Icc x (x + 2 * η) := Set.Icc_subset_Icc ht.1 hs.2
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
          (f := g') (f' := g'') (C := M) (a := t) (b := s)
          (fun y hy => (h2 y (hsub hy)).hasDerivWithinAt)
          (fun y hy => h2b y (hsub (Set.Ico_subset_Icc_self hy)))
      have h := hseg s (⟨hts, le_rfl⟩ : s ∈ Set.Icc t s)
      have hnorm : ‖g' t - g' s‖ = ‖g' s - g' t‖ := by
        rw [show g' t - g' s = -(g' s - g' t) by ring, norm_neg]
      rw [hnorm]
      have hst' : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
      have hts' : |t - s| = s - t := by
        rw [abs_sub_comm, hst']
      rw [hts']
      exact h
  let H : ℝ → ℂ := fun t => g (t + η) - g t
  have hHderiv : ∀ t ∈ Set.Icc x (x + η),
      HasDerivWithinAt H (g' (t + η) - g' t) (Set.Icc x (x + η)) t := by
    intro t ht
    have ht2 : t + η ∈ Set.Icc x (x + 2 * η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1 : t ∈ Set.Icc x (x + 2 * η) := ⟨ht.1, by linarith [ht.2]⟩
    have hd1 : HasDerivAt (fun s : ℝ => g (s + η)) (g' (t + η)) t :=
      HasDerivAt.comp_add_const t η (h1 (t + η) ht2)
    have hd2 : HasDerivAt g (g' t) t := h1 t ht1
    have hsubder := hd1.sub hd2
    refine hsubder.hasDerivWithinAt.congr ?_ ?_
    · intro s _
      simp [H, Pi.sub_apply]
    · simp [H, Pi.sub_apply]
  have hHb : ∀ t ∈ Set.Ico x (x + η), ‖g' (t + η) - g' t‖ ≤ M * η := by
    intro t ht
    have ht1 : t ∈ Set.Icc x (x + 2 * η) := ⟨ht.1, by linarith [ht.2]⟩
    have ht2 : t + η ∈ Set.Icc x (x + 2 * η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hg'_lip t ht1 (t + η) ht2
    have habs : |t + η - t| = η := by
      have hsub : t + η - t = η := by ring
      rw [hsub, abs_of_pos hη]
    rwa [habs] at h
  have hHseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := H) (f' := fun t => g' (t + η) - g' t) (C := M * η)
      (a := x) (b := x + η) hHderiv hHb
  have hend := hHseg (x + η) (⟨by linarith, le_rfl⟩ : x + η ∈ Set.Icc x (x + η))
  have hdiff : H (x + η) - H x = g (x + 2 * η) - 2 * g (x + η) + g x := by
    dsimp [H]
    ring
  rw [hdiff] at hend
  have hxeta : x + η - x = η := by ring
  rw [hxeta] at hend
  calc
    ‖g (x + 2 * η) - 2 * g (x + η) + g x‖ ≤ (M * η) * η := hend
    _ = M * η ^ 2 := by ring
private theorem smooth_stencil_h4v9 {c1 c2 u x η α β : ℝ} (W : ℝ → ℝ) (hWdef : ∀ t : ℝ, W t = max 0 (min 1 (min ((t - c1 / 2) / (c1 / 2)) ((2 * c2 - t) / c2)))) (P : ℝ → ℂ) (hPdef : ∀ t : ℝ, P t = Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I)) (hc1 : 0 < c1) (hc2 : c1 < c2) (hη : 0 < η) (hu : |u| ≤ 1) (hx : c1 / 2 < x) (hα : |α| ≤ 2 / c1) (hWlin : ∀ t ∈ Set.Icc x (x + 2 * η), W t = α * t + β) (hval : ∀ t ∈ Set.Icc x (x + 2 * η), 0 ≤ α * t + β ∧ α * t + β ≤ 1) : ‖((W (x + 2 * η) : ℝ) : ℂ) * P (x + 2 * η) - 2 * ((((W (x + η) : ℝ) : ℂ) * P (x + η))) + ((W x : ℝ) : ℂ) * P x‖ ≤ (16 / c1 ^ 2) * η ^ 2 := by
  let Lf : ℝ → ℝ := fun t => α * t + β
  let g : ℝ → ℂ := fun t => ((Lf t : ℝ) : ℂ) * P t
  let g' : ℝ → ℂ := fun t => (α : ℂ) * P t +
      ((Lf t : ℝ) : ℂ) * (P t * (-(u : ℂ) * Complex.I / (t : ℂ)))
  let g'' : ℝ → ℂ := fun t =>
      2 * (α : ℂ) * (P t * (-(u : ℂ) * Complex.I / (t : ℂ))) +
      ((Lf t : ℝ) : ℂ) * (P t * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (t : ℂ) ^ 2))
  have hLderiv : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ => ((Lf t : ℝ) : ℂ)) ((α : ℂ)) y := by
    intro y
    have hreal : HasDerivAt Lf α y := by
      have h1 := ((hasDerivAt_id y).const_mul α).add_const β
      simpa [Lf] using h1
    simpa using hreal.ofReal_comp
  have hderiv1 : ∀ y ∈ Set.Icc x (x + 2 * η), HasDerivAt g (g' y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy.1
    have hbe := phase_hasDerivAt_h4v9 u hy0
    have hP : HasDerivAt P (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (y : ℂ))) y := hbe.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hPdef t)
    have hP' : HasDerivAt P (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) y := hP.congr_deriv (by rw [hPdef y])
    have hprod := (hLderiv y).mul hP'
    exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [g, Pi.mul_apply])).congr_deriv (by simp [g', Lf])
  have hderiv2 : ∀ y ∈ Set.Icc x (x + 2 * η), HasDerivAt g' (g'' y) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy.1
    have hbe := phase_hasDerivAt_h4v9 u hy0
    have hP : HasDerivAt P (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (-(u : ℂ) * Complex.I / (y : ℂ))) y := hbe.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hPdef t)
    have hP' : HasDerivAt P (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) y := hP.congr_deriv (by rw [hPdef y])
    have hbe2 := phase_hasDerivAt2_h4v9 u hy0
    have hP1 : HasDerivAt
        (fun t : ℝ => P t * (-(u : ℂ) * Complex.I / (t : ℂ)))
        (Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I) * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)) y := by
      exact hbe2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [hPdef t])
    have hP1' : HasDerivAt (fun t : ℝ => P t * (-(u : ℂ) * Complex.I / (t : ℂ)))
        (P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)) y := hP1.congr_deriv (by rw [hPdef y])
    have hterm1 : HasDerivAt (fun t : ℝ => (α : ℂ) * P t)
        ((α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ)))) y := hP'.const_mul (α : ℂ)
    have hterm2 : HasDerivAt
        (fun t : ℝ => ((Lf t : ℝ) : ℂ) * (P t * (-(u : ℂ) * Complex.I / (t : ℂ))))
        (((α : ℂ)) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) + ((Lf y : ℝ) : ℂ) * (P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2))) y := (hLderiv y).mul hP1'
    have hsum := hterm1.add hterm2
    have hsum' : HasDerivAt g'
        ((α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) + (((α : ℂ)) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) + ((Lf y : ℝ) : ℂ) * (P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)))) y := by
      refine hsum.congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun t => by
        simp [g', Lf, Pi.add_apply, Pi.mul_apply]
    exact hsum'.congr_deriv (by simp [g'', Lf]; ring)
  have hb : ∀ y ∈ Set.Icc x (x + 2 * η), ‖g'' y‖ ≤ 16 / c1 ^ 2 := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy.1
    have hya0 : 0 < c1 / 2 := by linarith
    have hya : c1 / 2 ≤ y := le_of_lt (lt_of_lt_of_le hx hy.1)
    have hP1n := phase_deriv_norm_h4v9 (u := u) (a := c1 / 2) hy0 hya0 hya hu
    have hP2n := phase_second_norm_h4v9 (u := u) (a := c1 / 2) hy0 hya0 hya hu
    have hαc : ‖(α : ℂ)‖ ≤ 2 / c1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hα
    have hLval : ‖((Lf y : ℝ) : ℂ)‖ ≤ 1 := by
      have hv := hval y hy
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
      exact hv.2
    have hP1n' : ‖P y * (-(u : ℂ) * Complex.I / (y : ℂ))‖ ≤ 1 / (c1 / 2) := by
      simpa [hPdef y] using hP1n
    have hP2n' : ‖P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2)‖ ≤
        2 / (c1 / 2) ^ 2 := by
      simpa [hPdef y] using hP2n
    have h1 : ‖2 * (α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ)))‖ ≤
        2 * (2 / c1) * (1 / (c1 / 2)) := by
      calc
        ‖2 * (α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ)))‖ =
            ‖(2 : ℂ)‖ * (‖(α : ℂ)‖ * ‖P y * (-(u : ℂ) * Complex.I / (y : ℂ))‖) := by
              rw [show 2 * (α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ))) = (2 : ℂ) * ((α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ)))) by ring, norm_mul, norm_mul]
        _ ≤ 2 * ((2 / c1) * (1 / (c1 / 2))) := by
              rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul hαc hP1n' (norm_nonneg _) (by positivity)
        _ = 2 * (2 / c1) * (1 / (c1 / 2)) := by ring
    have h2 : ‖((Lf y : ℝ) : ℂ) *
          (P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2))‖ ≤
        1 * (2 / (c1 / 2) ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul hLval hP2n' (norm_nonneg _) (by norm_num)
    calc
      ‖g'' y‖ ≤ ‖2 * (α : ℂ) * (P y * (-(u : ℂ) * Complex.I / (y : ℂ)))‖ +
            ‖((Lf y : ℝ) : ℂ) * (P y * (((u : ℂ) * Complex.I - (u : ℂ) ^ 2) / (y : ℂ) ^ 2))‖ := by
              dsimp [g'']
              exact norm_add_le _ _
      _ ≤ 2 * (2 / c1) * (1 / (c1 / 2)) + 1 * (2 / (c1 / 2) ^ 2) := add_le_add h1 h2
      _ = 16 / c1 ^ 2 := by
              field_simp [hc1.ne']
              ring
  have hresg := second_diff_le_of_deriv2_bound_h4v9 hη hderiv1 hderiv2 hb
  have hxmem : x ∈ Set.Icc x (x + 2 * η) := ⟨le_rfl, by linarith⟩
  have hx1mem : x + η ∈ Set.Icc x (x + 2 * η) := ⟨by linarith, by linarith⟩
  have hx2mem : x + 2 * η ∈ Set.Icc x (x + 2 * η) := ⟨by linarith, le_rfl⟩
  have hGx : ((W x : ℝ) : ℂ) * P x = g x := by
    rw [hWlin x hxmem]
  have hGx1 : ((W (x + η) : ℝ) : ℂ) * P (x + η) = g (x + η) := by
    rw [hWlin (x + η) hx1mem]
  have hGx2 : ((W (x + 2 * η) : ℝ) : ℂ) * P (x + 2 * η) = g (x + 2 * η) := by
    rw [hWlin (x + 2 * η) hx2mem]
  rw [hGx, hGx1, hGx2]
  exact hresg

/-- LEAF. MEDIUM. BHP page 12, auxiliary estimate for smooth completion.
On a unit height range the trapezoid has bounded total sampled second
difference at lattice spacing much smaller than F. At larger spacing use
the support bound. -/
theorem leaf_sampled_variation {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) :
    ∃ D : ℝ, 0 < D ∧ ∀ (F u : ℝ) (e : ℕ), 2 ≤ F → |u| ≤ 1 → 1 ≤ e →
      let f : ℤ → ℂ := fun n =>
        let m := (e : ℤ) * n
        ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2))
          ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
          Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)
      (Function.support f).Finite ∧
        (∑' n : ℤ, ‖f n‖) ≤ D * (1 + F / (e : ℝ)) ∧
        (∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖) ≤ D / (F / (e : ℝ)) := by
  classical
  have hc2pos : 0 < c2 := hc1.trans hc2
  let a : ℝ := c1 / 2
  let d : ℝ := 2 * c2
  have hapos : 0 < a := by dsimp [a]; linarith
  have had : a ≤ d := by dsimp [a, d]; linarith
  let Lc : ℝ := 4 / c1
  let Mc : ℝ := 16 / c1 ^ 2
  have hLc : 0 < Lc := by dsimp [Lc]; positivity
  have hMc : 0 < Mc := by dsimp [Mc]; positivity
  let D : ℝ := 100 + 10 * (2 * c2 + 10) + 100 * Lc + 100 * Mc * (2 * c2 + 10)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro F u e hF hu he
  have hF0 : 0 < F := by linarith
  have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  let η : ℝ := (e : ℝ) / F
  have hη : 0 < η := div_pos he0 hF0
  let W : ℝ → ℝ := fun y =>
    max 0 (min 1 (min ((y - c1 / 2) / (c1 / 2)) ((2 * c2 - y) / c2)))
  let P : ℝ → ℂ := fun y =>
    Complex.exp (-((Real.log y * u : ℝ) : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun y => (W y : ℂ) * P y
  let Gs : ℤ → ℂ := fun n => G ((n : ℝ) * η)
  let cp : ℂ := Complex.exp (-((Real.log F * u : ℝ) : ℂ) * Complex.I)
  have hcp_norm : ‖cp‖ = 1 := phase_norm_h4v9 u F
  have hcp_ne : cp ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcp_norm
    norm_num at hcp_norm
  have hWdef : ∀ t : ℝ, W t =
      max 0 (min 1 (min ((t - c1 / 2) / (c1 / 2)) ((2 * c2 - t) / c2))) := fun _ => rfl
  have hPdef : ∀ t : ℝ, P t =
      Complex.exp (-((Real.log t * u : ℝ) : ℂ) * Complex.I) := fun _ => rfl
  let f : ℤ → ℂ := fun n =>
    let m := (e : ℤ) * n
    ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2)) ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
      Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)
  change (Function.support f).Finite ∧
      (∑' n : ℤ, ‖f n‖) ≤ D * (1 + F / (e : ℝ)) ∧
      (∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖) ≤ D / (F / (e : ℝ))
  have hf_eq : ∀ n : ℤ, f n = cp * Gs n := by
    intro n
    let m : ℤ := (e : ℤ) * n
    have hm_cast : (m : ℝ) = F * ((n : ℝ) * η) := by
      dsimp [m, η]
      push_cast
      field_simp [hF0.ne']
      try ring
    have hm_div : (m : ℝ) / F = (n : ℝ) * η := by
      rw [hm_cast]
      field_simp [hF0.ne']
      try ring
    have hweight : max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2)) ((2 * c2 - (m : ℝ) / F) / c2))) = W ((n : ℝ) * η) := by
      dsimp [W]
      rw [hm_div]
    have hf_expr : f n = ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2)) ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
        Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
      dsimp [f]
    rw [hf_expr, hweight]
    dsimp [cp, Gs, G]
    by_cases hy : 0 < (n : ℝ) * η
    · have hlog : Real.log (m : ℝ) = Real.log F + Real.log ((n : ℝ) * η) := by
        rw [hm_cast]
        exact Real.log_mul hF0.ne' hy.ne'
      have hexp : Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((Real.log F * u : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((Real.log ((n : ℝ) * η) * u : ℝ) : ℂ) * Complex.I) := by
        rw [hlog, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    · push_neg at hy
      have hW0 : W ((n : ℝ) * η) = 0 := by
        apply weight_zero_left_h4v9 hc1
        dsimp [a] at hapos ⊢
        linarith
      rw [hW0]
      simp
  have hG_zero_left : ∀ y : ℝ, y ≤ a → G y = 0 := by
    intro y hy
    have hW0 : W y = 0 := by
      apply weight_zero_left_h4v9 hc1
      dsimp [a] at hy ⊢
      exact hy
    dsimp [G]
    rw [hW0]
    simp
  have hG_zero_right : ∀ y : ℝ, d ≤ y → G y = 0 := by
    intro y hy
    have hW0 : W y = 0 := by
      apply weight_zero_right_h4v9 hc2pos
      dsimp [d] at hy ⊢
      exact hy
    dsimp [G]
    rw [hW0]
    simp
  let J : Finset ℤ := Finset.Icc (⌊a / η⌋) (⌈d / η⌉)
  have hGsub : Function.support Gs ⊆ (J : Set ℤ) := by
    intro n hn
    have hGne : G ((n : ℝ) * η) ≠ 0 := by
      intro h0
      exact hn (by dsimp [Gs]; exact h0)
    have hlt : a < (n : ℝ) * η := by
      by_contra hnot
      have hle : (n : ℝ) * η ≤ a := le_of_not_gt hnot
      exact hGne (hG_zero_left _ hle)
    have hgt : (n : ℝ) * η < d := by
      by_contra hnot
      have hle : d ≤ (n : ℝ) * η := le_of_not_gt hnot
      exact hGne (hG_zero_right _ hle)
    rw [Finset.mem_coe]
    dsimp [J]
    rw [Finset.mem_Icc]
    constructor
    · have h1 : a / η < (n : ℝ) := (div_lt_iff₀ hη).mpr hlt
      have hfl : (⌊a / η⌋ : ℝ) ≤ a / η := Int.floor_le _
      have hreal : (⌊a / η⌋ : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hreal
    · have h1 : (n : ℝ) < d / η := (lt_div_iff₀ hη).mpr hgt
      have hce : d / η ≤ (⌈d / η⌉ : ℝ) := Int.le_ceil _
      have hreal : (n : ℝ) ≤ (⌈d / η⌉ : ℝ) := by linarith
      exact_mod_cast hreal
  have hf_sub_G : Function.support f ⊆ Function.support Gs := by
    intro n hn
    intro h0
    exact hn (by rw [hf_eq n, h0, mul_zero])
  have hf_finite : (Function.support f).Finite := (Finset.finite_toSet J).subset (hf_sub_G.trans hGsub)
  have hGs_zero_of_not_mem : ∀ k : ℤ, k ∉ J → Gs k = 0 := by
    intro k hk
    by_contra hne
    exact hk (hGsub (by simpa [Function.mem_support] using hne))
  have hJcard : (J.card : ℝ) ≤ (d - a) / η + 3 := by
    have h := int_Icc_floor_ceil_card_le_h4v9 (a / η) (d / η)
      (div_le_div_of_nonneg_right had hη.le)
    have hsub : (d - a) / η = d / η - a / η := by rw [sub_div]
    rw [← hsub] at h
    dsimp [J]
    exact h
  have hmass_sum : (∑ n ∈ J, ‖Gs n‖) ≤ (d - a) / η + 3 := by
    calc
      ∑ n ∈ J, ‖Gs n‖ ≤ ∑ _n ∈ J, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        dsimp [Gs, G]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg_h4v9 c1 c2 _), phase_norm_h4v9, mul_one]
        exact weight_le_one_h4v9 c1 c2 _
      _ = (J.card : ℝ) := by simp
      _ ≤ (d - a) / η + 3 := hJcard
  have htsum_mass : (∑' n : ℤ, ‖f n‖) = ∑ n ∈ J, ‖f n‖ := by
    apply tsum_real_eq_sum_of_support_subset_h4v9
    intro n hn
    rw [Function.mem_support] at hn
    apply hGsub
    apply hf_sub_G
    rw [Function.mem_support]
    intro h0
    exact hn (by rw [h0, norm_zero])
  have htsum_mass_eq : (∑ n ∈ J, ‖f n‖) = ∑ n ∈ J, ‖Gs n‖ := by
    apply Finset.sum_congr rfl
    intro n _
    rw [hf_eq n, norm_mul, hcp_norm, one_mul]
  have hmass : (∑' n : ℤ, ‖f n‖) ≤ D * (1 + F / (e : ℝ)) := by
    rw [htsum_mass, htsum_mass_eq]
    have hX : F / (e : ℝ) = 1 / η := by
      dsimp [η]
      field_simp [hF0.ne', he0.ne']
      try ring
    rw [hX]
    have hXpos : 0 < 1 / η := one_div_pos.mpr hη
    have hD3 : 3 ≤ D := by
      dsimp [D]
      have h1 : 0 ≤ 100 * Lc := by positivity
      have h2 : 0 ≤ 100 * Mc * (2 * c2 + 10) := by positivity
      have h3 : 0 ≤ 10 * (2 * c2 + 10) := by positivity
      linarith
    have hDda : d - a ≤ D := by
      have hDlow : 100 + 10 * (2 * c2 + 10) ≤ D := by
        dsimp [D]
        have h1 : 0 ≤ 100 * Lc := by positivity
        have h2 : 0 ≤ 100 * Mc * (2 * c2 + 10) := by positivity
        linarith
      have hdlow : d - a ≤ 2 * c2 := by dsimp [d, a]; linarith
      have h2c : 2 * c2 ≤ 100 + 10 * (2 * c2 + 10) := by linarith [hc2pos]
      linarith
    have hstep : (d - a) / η + 3 ≤ D * (1 + 1 / η) := by
      have hmul := mul_le_mul_of_nonneg_right hDda (le_of_lt hXpos)
      have hdiv : (d - a) / η = (d - a) * (1 / η) := by ring
      have hR : D * (1 + 1 / η) = D + D * (1 / η) := by ring
      rw [hdiv, hR]
      linarith
    exact hmass_sum.trans hstep
  let st : ℤ → ℂ := fun n => Gs (n + 2) - 2 * Gs (n + 1) + Gs n
  have hf_var_point : ∀ n : ℤ,
      ‖f (n + 2) - 2 * f (n + 1) + f n‖ = ‖st n‖ := by
    intro n
    have hrel : f (n + 2) - 2 * f (n + 1) + f n = cp * st n := by
      dsimp [st]
      rw [hf_eq (n + 2), hf_eq (n + 1), hf_eq n]
      ring
    rw [hrel, norm_mul, hcp_norm, one_mul]
  let J2 : Finset ℤ := ((J.image (fun m : ℤ => m - 2)) ∪
      (J.image (fun m : ℤ => m - 1))) ∪ J
  have hst_sub : Function.support st ⊆ (J2 : Set ℤ) := by
    intro n hn
    by_contra hnJ2
    apply hn
    dsimp [st]
    have hnot2 : n + 2 ∉ J := by
      intro hmem
      apply hnJ2
      simp only [J2, Finset.mem_union, Finset.mem_coe]
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨n + 2, hmem, by ring⟩))
    have hnot1 : n + 1 ∉ J := by
      intro hmem
      apply hnJ2
      simp only [J2, Finset.mem_union, Finset.mem_coe]
      exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨n + 1, hmem, by ring⟩))
    have hnot0 : n ∉ J := by
      intro hmem
      apply hnJ2
      simp only [J2, Finset.mem_union, Finset.mem_coe]
      exact Or.inr hmem
    rw [hGs_zero_of_not_mem (n + 2) hnot2, hGs_zero_of_not_mem (n + 1) hnot1, hGs_zero_of_not_mem n hnot0]
    simp
  have htsum_var : (∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖) =
      ∑ n ∈ J2, ‖st n‖ := by
    simp_rw [hf_var_point]
    apply tsum_real_eq_sum_of_support_subset_h4v9
    intro n hn
    rw [Function.mem_support] at hn
    apply hst_sub
    rw [Function.mem_support]
    intro h0
    exact hn (by rw [h0, norm_zero])
  have hGlip : ∀ s t : ℝ, ‖G t - G s‖ ≤ Lc * |t - s| := by
    have hWlip : ∀ x y : ℝ, |W y - W x| ≤ (2 / c1) * |y - x| := by
      intro x y
      dsimp [W]
      exact weight_abs_lipschitz_h4v9 hc1 hc2 x y
    have hWval : ∀ x : ℝ, 0 ≤ W x ∧ W x ≤ 1 := by
      intro x
      dsimp [W]
      exact ⟨weight_nonneg_h4v9 c1 c2 x, weight_le_one_h4v9 c1 c2 x⟩
    have hWzeroL : ∀ y : ℝ, y ≤ a → W y = 0 := by
      intro y hy
      dsimp [W]
      exact weight_zero_left_h4v9 hc1 (by dsimp [a] at hy ⊢; exact hy)
    have hWzeroR : ∀ y : ℝ, d ≤ y → W y = 0 := by
      intro y hy
      dsimp [W]
      exact weight_zero_right_h4v9 hc2pos (by dsimp [d] at hy ⊢; exact hy)
    have hPlip : ∀ x y : ℝ, a ≤ x → a ≤ y → ‖P y - P x‖ ≤ (2 / c1) * |y - x| := by
      intro x y hx hy
      have h := phase_lipschitz_h4v9 hapos hu hx hy
      have heq : 1 / a = 2 / c1 := by dsimp [a]; field_simp [hc1.ne']
      simpa [P, heq] using h
    have hPnorm : ∀ x : ℝ, a ≤ x → ‖P x‖ = 1 := by
      intro x _
      dsimp [P]
      exact phase_norm_h4v9 u x
    have h := global_lipschitz_h4v9 (W := W) (P := P) (a := a) (d := d) (K := 2 / c1)
      hapos had (div_pos (by norm_num) hc1) hWlip hWval hWzeroL hWzeroR hPlip hPnorm
    intro s t
    have hh := h s t
    have heqc : 2 * (2 / c1) = Lc := by dsimp [Lc]; ring
    simpa [G, heqc] using hh
  let good : ℤ → Prop := fun n =>
    ∃ k ∈ ({a, c1, c2, d} : Finset ℝ), (n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η
  let K : Finset ℤ := J2.filter good
  have hGs0 : ∀ n : ℤ, Gs n = G ((n : ℝ) * η) := fun _ => rfl
  have hGs1 : ∀ n : ℤ, Gs (n + 1) = G ((n : ℝ) * η + η) := by
    intro n
    dsimp [Gs]
    congr 1
    push_cast
    ring
  have hGs2 : ∀ n : ℤ, Gs (n + 2) = G ((n : ℝ) * η + 2 * η) := by
    intro n
    dsimp [Gs]
    congr 1
    push_cast
    ring
  have hst_eqA : ∀ n : ℤ, st n =
      (G ((n : ℝ) * η + 2 * η) - G ((n : ℝ) * η + η)) -
        (G ((n : ℝ) * η + η) - G ((n : ℝ) * η)) := by
    intro n
    dsimp [st]
    rw [hGs2 n, hGs1 n, hGs0 n]
    ring
  have hst_eqB : ∀ n : ℤ, st n =
      G ((n : ℝ) * η + 2 * η) - 2 * G ((n : ℝ) * η + η) + G ((n : ℝ) * η) := by
    intro n
    exact (hst_eqA n).trans (by ring)
  have hstencil_knot : ∀ n : ℤ, good n → ‖st n‖ ≤ 2 * Lc * η := by
    intro n _
    rw [hst_eqA n]
    calc
      ‖(G ((n : ℝ) * η + 2 * η) - G ((n : ℝ) * η + η)) -
          (G ((n : ℝ) * η + η) - G ((n : ℝ) * η))‖
          ≤ ‖G ((n : ℝ) * η + 2 * η) - G ((n : ℝ) * η + η)‖ +
              ‖G ((n : ℝ) * η + η) - G ((n : ℝ) * η)‖ := norm_sub_le _ _
      _ ≤ Lc * |((n : ℝ) * η + 2 * η) - ((n : ℝ) * η + η)| +
            Lc * |((n : ℝ) * η + η) - ((n : ℝ) * η)| := add_le_add (hGlip _ _) (hGlip _ _)
      _ = 2 * Lc * η := by
          have h1 : ((n : ℝ) * η + 2 * η) - ((n : ℝ) * η + η) = η := by ring
          have h2 : ((n : ℝ) * η + η) - ((n : ℝ) * η) = η := by ring
          rw [h1, h2, abs_of_pos hη]
          ring
  have hstencil_smooth : ∀ n : ℤ, n ∈ J2 → ¬ good n → ‖st n‖ ≤ Mc * η ^ 2 := by
    intro n _ hnotgood
    have hnotknot : ∀ k : ℝ, k ∈ ({a, c1, c2, d} : Finset ℝ) →
        ¬ ((n : ℝ) * η ≤ k ∧ k ≤ ((n : ℝ) + 2) * η) := by
      intro k hk hboth
      exact hnotgood ⟨k, hk, hboth.1, hboth.2⟩
    let x0 : ℝ := (n : ℝ) * η
    have hst_eq2 : st n = G (x0 + 2 * η) - 2 * G (x0 + η) + G x0 := hst_eqB n
    by_cases hzero : x0 + 2 * η ≤ a ∨ d ≤ x0
    · rcases hzero with hle | hge
      · have h1 : G (x0 + 2 * η) = 0 := hG_zero_left _ hle
        have h2 : G (x0 + η) = 0 := hG_zero_left _ (by linarith)
        have h3 : G x0 = 0 := hG_zero_left _ (by linarith)
        rw [hst_eq2, h1, h2, h3]
        simp only [mul_zero, sub_self, add_zero, norm_zero]
        exact mul_nonneg hMc.le (sq_nonneg η)
      · have h1 : G (x0 + 2 * η) = 0 := hG_zero_right _ (by linarith)
        have h2 : G (x0 + η) = 0 := hG_zero_right _ (by linarith)
        have h3 : G x0 = 0 := hG_zero_right _ hge
        rw [hst_eq2, h1, h2, h3]
        simp only [mul_zero, sub_self, add_zero, norm_zero]
        exact mul_nonneg hMc.le (sq_nonneg η)
    · push_neg at hzero
      have ha_lt_x0 : a < x0 := by
        by_contra hnot
        have hx0le : x0 ≤ a := le_of_not_gt hnot
        have hmem : a ∈ ({a, c1, c2, d} : Finset ℝ) := by simp
        exact hnotknot a hmem ⟨hx0le, by linarith [hzero.1]⟩
      have hy2_lt_d : x0 + 2 * η < d := by
        by_contra hnot
        have hdle : d ≤ x0 + 2 * η := le_of_not_gt hnot
        have hmem : d ∈ ({a, c1, c2, d} : Finset ℝ) := by simp
        have hx0eq : x0 + 2 * η = ((n : ℝ) + 2) * η := by dsimp [x0]; ring
        exact hnotknot d hmem ⟨by linarith [hzero.2], by rwa [hx0eq] at hdle⟩
      have apply_smooth : ∀ (α β : ℝ), |α| ≤ 2 / c1 →
          (∀ t ∈ Set.Icc x0 (x0 + 2 * η), W t = α * t + β) →
          ‖G (x0 + 2 * η) - 2 * G (x0 + η) + G x0‖ ≤ Mc * η ^ 2 := by
        intro α β hα hWlin
        have hval : ∀ t ∈ Set.Icc x0 (x0 + 2 * η), 0 ≤ α * t + β ∧ α * t + β ≤ 1 := by
          intro t ht
          have hlin := hWlin t ht
          constructor
          · rw [← hlin]
            exact weight_nonneg_h4v9 c1 c2 t
          · rw [← hlin]
            exact weight_le_one_h4v9 c1 c2 t
        have hs := smooth_stencil_h4v9 (W := W) hWdef (P := P) hPdef
          hc1 hc2 hη hu (by dsimp [a] at ha_lt_x0 ⊢; exact ha_lt_x0)
          hα hWlin hval
        simpa [G, Mc, x0] using hs
      rw [hst_eq2]
      by_cases hc1case : x0 + 2 * η ≤ c1
      · apply apply_smooth (2 / c1) (-1)
        · rw [abs_of_pos (div_pos (by norm_num) hc1)]
        · intro t ht
          have htlo : a ≤ t := le_of_lt (lt_of_lt_of_le ha_lt_x0 ht.1)
          have hthi : t ≤ c1 := le_trans ht.2 hc1case
          dsimp [W]
          rw [weight_rising_h4v9 hc1 hc2 (by dsimp [a] at htlo ⊢; exact htlo) hthi]
          field_simp [hc1.ne']
          ring
      · have hc1_lt_x0 : c1 < x0 := by
          by_contra hnot
          have hx0le : x0 ≤ c1 := le_of_not_gt hnot
          have hmem : c1 ∈ ({a, c1, c2, d} : Finset ℝ) := by simp
          have hx0eq : x0 + 2 * η = ((n : ℝ) + 2) * η := by dsimp [x0]; ring
          have hc1le : c1 ≤ ((n : ℝ) + 2) * η := by
            have hlt : c1 < x0 + 2 * η := lt_of_not_ge hc1case
            rw [hx0eq] at hlt
            exact le_of_lt hlt
          exact hnotknot c1 hmem ⟨hx0le, hc1le⟩
        by_cases hc2case : x0 + 2 * η ≤ c2
        · apply apply_smooth 0 1
          · simpa using (div_pos (by norm_num) hc1).le
          · intro t ht
            have htlo : c1 ≤ t := le_of_lt (lt_of_lt_of_le hc1_lt_x0 ht.1)
            have hthi : t ≤ c2 := le_trans ht.2 hc2case
            dsimp [W]
            rw [weight_one_h4v9 hc1 hc2 htlo hthi]
            ring
        · have hc2_lt_x0 : c2 < x0 := by
            by_contra hnot
            have hx0le : x0 ≤ c2 := le_of_not_gt hnot
            have hmem : c2 ∈ ({a, c1, c2, d} : Finset ℝ) := by simp
            have hx0eq : x0 + 2 * η = ((n : ℝ) + 2) * η := by dsimp [x0]; ring
            have hc2le : c2 ≤ ((n : ℝ) + 2) * η := by
              have hlt : c2 < x0 + 2 * η := lt_of_not_ge hc2case
              rw [hx0eq] at hlt
              exact le_of_lt hlt
            exact hnotknot c2 hmem ⟨hx0le, hc2le⟩
          apply apply_smooth (-(1 / c2)) 2
          · rw [abs_neg, abs_of_pos (div_pos one_pos hc2pos)]
            rw [div_le_div_iff₀ hc2pos hc1]
            nlinarith
          · intro t ht
            have htlo : c2 ≤ t := le_of_lt (lt_of_lt_of_le hc2_lt_x0 ht.1)
            have hthi : t ≤ 2 * c2 := by
              have := ht.2
              have hd : d = 2 * c2 := rfl
              linarith [hy2_lt_d, hd]
            dsimp [W]
            rw [weight_falling_h4v9 hc1 hc2 htlo hthi]
            field_simp [hc2pos.ne']
            ring
  have hKcard : (K.card : ℝ) ≤ 12 := by
    dsimp [K, good]
    exact card_knot_stencils_le_h4v9 hη a c1 c2 d J2
  have hsplit : (∑ n ∈ J2, ‖st n‖) =
      (∑ n ∈ K, ‖st n‖) + ∑ n ∈ J2.filter (fun n => ¬ good n), ‖st n‖ := by
    dsimp [K]
    exact (Finset.sum_filter_add_sum_filter_not J2 good (fun n => ‖st n‖)).symm
  have hknotsum : (∑ n ∈ K, ‖st n‖) ≤ (K.card : ℝ) * (2 * Lc * η) := by
    calc
      ∑ n ∈ K, ‖st n‖ ≤ ∑ _n ∈ K, (2 * Lc * η) := by
        apply Finset.sum_le_sum
        intro n hn
        exact hstencil_knot n (by simpa [K] using (Finset.mem_filter.mp hn).2)
      _ = (K.card : ℝ) * (2 * Lc * η) := by simp
  have hsmoothsum : (∑ n ∈ J2.filter (fun n => ¬ good n), ‖st n‖) ≤
      (J2.card : ℝ) * (Mc * η ^ 2) := by
    calc
      ∑ n ∈ J2.filter (fun n => ¬ good n), ‖st n‖ ≤
          ∑ _n ∈ J2.filter (fun n => ¬ good n), (Mc * η ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hnJ2, hnnot⟩ := Finset.mem_filter.mp hn
        exact hstencil_smooth n hnJ2 hnnot
      _ = ((J2.filter (fun n => ¬ good n)).card : ℝ) * (Mc * η ^ 2) := by simp
      _ ≤ (J2.card : ℝ) * (Mc * η ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hMc.le (sq_nonneg η))
        exact_mod_cast Finset.card_filter_le J2 (fun n => ¬ good n)
  have hJ2card : (J2.card : ℝ) ≤ 3 * ((d - a) / η + 3) := by
    calc
      (J2.card : ℝ) ≤ 3 * (J.card : ℝ) := by
        dsimp [J2]
        exact card_shift_union_le_h4v9 J
      _ ≤ 3 * ((d - a) / η + 3) := by
        exact mul_le_mul_of_nonneg_left hJcard (by norm_num)
  have hsum_shift : ∀ (s : ℤ), s = 1 ∨ s = 2 →
      (∑ n ∈ J2, ‖Gs (n + s)‖) ≤ ∑ n ∈ J, ‖Gs n‖ := by
    intro s _
    let M : Finset ℤ := J2.image (fun n : ℤ => n + s)
    have hMsum : (∑ k ∈ M, ‖Gs k‖) = ∑ n ∈ J2, ‖Gs (n + s)‖ := by
      dsimp [M]
      exact Finset.sum_image (s := J2) (f := fun k : ℤ => ‖Gs k‖)
        (g := fun n : ℤ => n + s) (by intro a _ b _ hab; dsimp at hab; omega)
    rw [← hMsum]
    have hMeq : (∑ k ∈ M, ‖Gs k‖) = ∑ k ∈ M ∩ J, ‖Gs k‖ := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro x hx
        exact (Finset.mem_inter.mp hx).1
      · intro x hxM hxnot
        have hxnotJ : x ∉ J := fun hJ => hxnot (Finset.mem_inter.mpr ⟨hxM, hJ⟩)
        simp [hGs_zero_of_not_mem x hxnotJ]
    rw [hMeq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact (Finset.mem_inter.mp hx).2
    · intro x _ _
      exact norm_nonneg _
  have hvar_big : (∑ n ∈ J2, ‖st n‖) ≤ 4 * ((d - a) / η + 3) := by
    have hnat : ∀ n ∈ J2, ‖st n‖ ≤ ‖Gs (n + 2)‖ + 2 * ‖Gs (n + 1)‖ + ‖Gs n‖ := by
      intro n _
      dsimp [st]
      have h1 : ‖Gs (n + 2) - 2 * Gs (n + 1) + Gs n‖ ≤
          ‖Gs (n + 2) - 2 * Gs (n + 1)‖ + ‖Gs n‖ := norm_add_le _ _
      have h2 : ‖Gs (n + 2) - 2 * Gs (n + 1)‖ ≤
          ‖Gs (n + 2)‖ + ‖(2 : ℂ) * Gs (n + 1)‖ := norm_sub_le _ _
      have h3 : ‖(2 : ℂ) * Gs (n + 1)‖ = 2 * ‖Gs (n + 1)‖ := by
        rw [norm_mul]
        norm_num
      linarith
    have hsum2 := hsum_shift 2 (Or.inr rfl)
    have hsum1 := hsum_shift 1 (Or.inl rfl)
    have hsum0 : (∑ n ∈ J2, ‖Gs n‖) ≤ ∑ n ∈ J, ‖Gs n‖ := by
      have heq : (∑ n ∈ J2, ‖Gs n‖) = ∑ n ∈ J2 ∩ J, ‖Gs n‖ := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro x hx
          exact (Finset.mem_inter.mp hx).1
        · intro x hx2 hxnot
          have hxnotJ : x ∉ J := fun hJ => hxnot (Finset.mem_inter.mpr ⟨hx2, hJ⟩)
          simp [hGs_zero_of_not_mem x hxnotJ]
      rw [heq]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact (Finset.mem_inter.mp hx).2
      · intro x _ _
        exact norm_nonneg _
    calc
      ∑ n ∈ J2, ‖st n‖ ≤
          ∑ n ∈ J2, (‖Gs (n + 2)‖ + 2 * ‖Gs (n + 1)‖ + ‖Gs n‖) := Finset.sum_le_sum hnat
      _ = (∑ n ∈ J2, ‖Gs (n + 2)‖) + 2 * (∑ n ∈ J2, ‖Gs (n + 1)‖) +
            (∑ n ∈ J2, ‖Gs n‖) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        try ring
      _ ≤ (∑ n ∈ J, ‖Gs n‖) + 2 * (∑ n ∈ J, ‖Gs n‖) +
            (∑ n ∈ J, ‖Gs n‖) := by
        apply add_le_add
        · exact add_le_add hsum2 (mul_le_mul_of_nonneg_left hsum1 (by norm_num))
        · exact hsum0
      _ = 4 * (∑ n ∈ J, ‖Gs n‖) := by ring
      _ ≤ 4 * ((d - a) / η + 3) := by
        exact mul_le_mul_of_nonneg_left hmass_sum (by norm_num)
  have hηle_case : η ≤ 1 → (∑ n ∈ J2, ‖st n‖) ≤ D * η := by
    intro hηle
    rw [hsplit]
    have hbound : (∑ n ∈ K, ‖st n‖) + ∑ n ∈ J2.filter (fun n => ¬ good n), ‖st n‖ ≤
        12 * (2 * Lc * η) + (3 * ((d - a) / η + 3)) * (Mc * η ^ 2) := by
      apply add_le_add
      · exact hknotsum.trans (mul_le_mul_of_nonneg_right hKcard (by positivity))
      · exact hsmoothsum.trans
          (mul_le_mul_of_nonneg_right hJ2card (mul_nonneg hMc.le (sq_nonneg η)))
    refine hbound.trans ?_
    have hdapos : 0 ≤ d - a := by dsimp [d, a]; linarith
    have hsmooth_term : 3 * ((d - a) / η + 3) * (Mc * η ^ 2) ≤
        3 * Mc * ((d - a) + 3) * η := by
      have h1 : (((d - a) / η + 3) * (η ^ 2)) = (d - a) * η + 3 * η ^ 2 := by
        field_simp [hη.ne']
        try ring
      have hη2le : η ^ 2 ≤ η := by nlinarith [hη.le, hηle]
      have hinner : ((d - a) / η + 3) * (η ^ 2) ≤ ((d - a) + 3) * η := by
        rw [h1]
        nlinarith [hdapos, hη2le, hη.le]
      calc
        3 * ((d - a) / η + 3) * (Mc * η ^ 2) =
            3 * Mc * (((d - a) / η + 3) * η ^ 2) := by ring
        _ ≤ 3 * Mc * (((d - a) + 3) * η) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 3 * Mc * ((d - a) + 3) * η := by ring
    have hcoef : 12 * (2 * Lc * η) + 3 * Mc * ((d - a) + 3) * η ≤ D * η := by
      have hDcoef : 24 * Lc + 3 * Mc * ((d - a) + 3) ≤ D := by
        have hc : (d - a) + 3 ≤ 2 * c2 + 10 := by dsimp [d, a]; linarith [hc1]
        have hlow1 : 0 ≤ 10 * (2 * c2 + 10) := by positivity
        have hlow2 : 0 ≤ 100 * Mc * (2 * c2 + 10) := by positivity
        have hLpart : 24 * Lc ≤ 100 * Lc := by linarith [hLc]
        have hMpart1 : 3 * Mc * ((d - a) + 3) ≤ 3 * Mc * (2 * c2 + 10) := mul_le_mul_of_nonneg_left hc (by positivity)
        have hMpart2 : 3 * Mc * (2 * c2 + 10) ≤ 100 * Mc * (2 * c2 + 10) := by
          have hprod : 0 ≤ Mc * (2 * c2 + 10) := mul_nonneg hMc.le (by positivity)
          calc
            3 * Mc * (2 * c2 + 10) = 3 * (Mc * (2 * c2 + 10)) := by ring
            _ ≤ 100 * (Mc * (2 * c2 + 10)) := mul_le_mul_of_nonneg_right (by norm_num) hprod
            _ = 100 * Mc * (2 * c2 + 10) := by ring
        dsimp [D]
        linarith
      have heq : 12 * (2 * Lc * η) + 3 * Mc * ((d - a) + 3) * η =
          (24 * Lc + 3 * Mc * ((d - a) + 3)) * η := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hDcoef hη.le
    calc
      12 * (2 * Lc * η) + (3 * ((d - a) / η + 3)) * (Mc * η ^ 2)
          ≤ 12 * (2 * Lc * η) + 3 * Mc * ((d - a) + 3) * η := by
            linarith [hsmooth_term]
      _ ≤ D * η := hcoef
  have hηge_case : ¬ η ≤ 1 → (∑ n ∈ J2, ‖st n‖) ≤ D * η := by
    intro hnot
    have hηge : 1 ≤ η := le_of_not_ge hnot
    have hCmass : (d - a) / η + 3 ≤ (d - a) + 3 := by
      have hdapos : 0 ≤ d - a := by dsimp [d, a]; linarith
      have h1 : (d - a) / η ≤ d - a := by
        rw [div_le_iff₀ hη]
        exact le_mul_of_one_le_right hdapos hηge
      linarith
    have hD4 : 4 * ((d - a) + 3) ≤ D := by
      have hc : (d - a) + 3 ≤ 2 * c2 + 10 := by dsimp [d, a]; linarith [hc1]
      have h3 : 4 * ((d - a) + 3) ≤ 4 * (2 * c2 + 10) := mul_le_mul_of_nonneg_left hc (by norm_num)
      have h4le : 4 * (2 * c2 + 10) ≤ 10 * (2 * c2 + 10) :=
        mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 10) (by positivity)
      have hDlow : 10 * (2 * c2 + 10) ≤ D := by
        dsimp [D]
        have h1 : 0 ≤ 100 * Lc := by positivity
        have h2 : 0 ≤ 100 * Mc * (2 * c2 + 10) := by positivity
        linarith
      linarith
    calc
      ∑ n ∈ J2, ‖st n‖ ≤ 4 * ((d - a) / η + 3) := hvar_big
      _ ≤ 4 * ((d - a) + 3) := mul_le_mul_of_nonneg_left hCmass (by norm_num)
      _ ≤ D := hD4
      _ ≤ D * η := le_mul_of_one_le_right hD.le hηge
  have hDeta : D / (F / (e : ℝ)) = D * η := by
    dsimp [η]
    field_simp [hF0.ne', he0.ne']
    try ring
  refine ⟨hf_finite, hmass, ?_⟩
  rw [hDeta, htsum_var]
  by_cases hηle : η ≤ 1
  · exact hηle_case hηle
  · exact hηge_case hηle


/-- The standard additive character has unit norm. PROVED helper. -/
private theorem std_add_char_norm_m3k7 {d : ℕ} [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- A shifted multiplied sequence with finite support is summable. PROVED helper. -/
private theorem summable_f_shift_char_m3k7 {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (c : ℤ) :
    Summable (fun n : ℤ => f (n + c) * ZMod.stdAddChar (k * (n : ZMod d))) := by
  classical
  refine summable_of_ne_finset_zero (s := hf.toFinset.image (fun m : ℤ => m - c)) ?_
  intro n hn
  have hn' : n + c ∉ hf.toFinset := by
    intro hmem
    exact hn (Finset.mem_image.mpr ⟨n + c, hmem, by ring⟩)
  have hz : f (n + c) = 0 := by
    have hns : n + c ∉ Function.support f := by
      simpa using hn'
    simpa [Function.mem_support] using hns
  simp [hz]

/-- A common integer shift in the Fourier phase factors out. PROVED helper. -/
private theorem tsum_shift_char_m3k7 {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) (c : ℤ) :
    (∑' n : ℤ, f (n + c) * ZMod.stdAddChar (k * (n : ZMod d))) =
      ZMod.stdAddChar (k * ((-c : ℤ) : ZMod d)) *
        ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d)) := by
  let χ : ℤ → ℂ := fun n => ZMod.stdAddChar (k * (n : ZMod d))
  have hχadd : ∀ m n : ℤ, χ (m + n) = χ m * χ n := by
    intro m n
    dsimp only [χ]
    rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]
  have h := (Equiv.addRight c).tsum_eq (fun m : ℤ => f m * χ (m + (-c)))
  have hL : (∑' n : ℤ, f (n + c) * χ n) =
      ∑' m : ℤ, f m * χ (m + (-c)) := by
    simpa [χ] using h
  rw [hL]
  calc
    ∑' m : ℤ, f m * χ (m + (-c))
        = ∑' m : ℤ, f m * (χ m * χ (-c)) := by
          apply tsum_congr
          intro m
          rw [hχadd]
    _ = ∑' m : ℤ, (f m * χ m) * χ (-c) := by
          apply tsum_congr
          intro m
          ring
    _ = (∑' m : ℤ, f m * χ m) * χ (-c) := tsum_mul_right
    _ = χ (-c) * ∑' m : ℤ, f m * χ m := mul_comm _ _

/-- The second difference Fourier transform factors through the square of the phase. PROVED helper. -/
private theorem second_diff_fourier_m3k7 {d : ℕ} [NeZero d] (k : ZMod d) (f : ℤ → ℂ)
    (hf : (Function.support f).Finite) :
    (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * ZMod.stdAddChar (k * (n : ZMod d))) =
      (1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 *
        ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d)) := by
  let χ : ℤ → ℂ := fun n => ZMod.stdAddChar (k * (n : ZMod d))
  have hS0 : Summable (fun n : ℤ => f n * χ n) := by
    simpa only [χ, add_zero] using summable_f_shift_char_m3k7 k f hf 0
  have hS1 : Summable (fun n : ℤ => f (n + 1) * χ n) := by
    simpa only [χ] using summable_f_shift_char_m3k7 k f hf 1
  have hS2 : Summable (fun n : ℤ => f (n + 2) * χ n) := by
    simpa only [χ] using summable_f_shift_char_m3k7 k f hf 2
  have hS1m : Summable (fun n : ℤ => (2 : ℂ) * (f (n + 1) * χ n)) := hS1.mul_left 2
  have hlin : (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * χ n) =
      (∑' n : ℤ, f (n + 2) * χ n) - (∑' n : ℤ, (2 : ℂ) * (f (n + 1) * χ n)) +
        ∑' n : ℤ, f n * χ n := by
    have hpt : ∀ n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) * χ n =
        f (n + 2) * χ n - (2 : ℂ) * (f (n + 1) * χ n) + f n * χ n := by
      intro n; ring
    rw [tsum_congr hpt]
    rw [(hS2.sub hS1m).tsum_add hS0]
    rw [hS2.tsum_sub hS1m]
  have hsh2 : (∑' n : ℤ, f (n + 2) * χ n) =
      ZMod.stdAddChar (k * ((-2 : ℤ) : ZMod d)) * (∑' n : ℤ, f n * χ n) := by
    simpa only [χ] using tsum_shift_char_m3k7 k f hf 2
  have hsh1 : (∑' n : ℤ, f (n + 1) * χ n) =
      ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d)) * (∑' n : ℤ, f n * χ n) := by
    simpa only [χ] using tsum_shift_char_m3k7 k f hf 1
  have hneg2 : ZMod.stdAddChar (k * ((-2 : ℤ) : ZMod d)) =
      (ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 := by
    have h : k * ((-2 : ℤ) : ZMod d) = k * ((-1 : ℤ) : ZMod d) +
        k * ((-1 : ℤ) : ZMod d) := by
      push_cast
      ring
    rw [h, AddChar.map_add_eq_mul]
    ring
  have hmul2 : (∑' n : ℤ, (2 : ℂ) * (f (n + 1) * χ n)) =
      (2 : ℂ) * (∑' n : ℤ, f (n + 1) * χ n) := tsum_mul_left
  rw [hlin, hmul2, hsh2, hsh1, hneg2]
  ring

/-- The distance from one to the negated standard additive character is bounded below by the least positive frequency. PROVED helper. -/
private theorem one_sub_stdAddChar_neg_norm_m3k7 {d : ℕ} [NeZero d] (k : ZMod d) :
    4 * |(k.valMinAbs : ℝ)| / (d : ℝ) ≤ ‖1 - ZMod.stdAddChar (-k)‖ := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let m : ℤ := k.valMinAbs
  have hmk : ((m : ℤ) : ZMod d) = k := by
    dsimp only [m]
    exact ZMod.coe_valMinAbs k
  have hneg : (-k) = ((-m : ℤ) : ZMod d) := by
    rw [Int.cast_neg, hmk]
  rw [hneg, ZMod.stdAddChar_coe]
  let x : ℝ := 2 * Real.pi * ((-m : ℤ) : ℝ) / (d : ℝ)
  have hxcast : (2 * (Real.pi : ℂ) * Complex.I * (↑(-m) : ℂ) / (↑d : ℂ)) =
      Complex.I * (x : ℂ) := by
    dsimp only [x]
    push_cast
    ring
  rw [hxcast]
  have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one x
  have hsub : ‖(1 : ℂ) - Complex.exp (Complex.I * (x : ℂ))‖ =
      ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := norm_sub_rev _ _
  rw [hsub, hnorm, Real.norm_eq_abs, abs_mul, abs_two]
  let M : ℝ := |(m : ℝ)|
  have hMdef : M = |(k.valMinAbs : ℝ)| := by rfl
  have hMle : M ≤ (d : ℝ) / 2 := by
    have h1 : (m.natAbs : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m.natAbs ≤ d / 2 from ZMod.natAbs_valMinAbs_le k)
    have h2 : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
      have hdm := Nat.div_mul_le_self d 2
      have hcast : ((d / 2 : ℕ) : ℝ) * 2 ≤ (d : ℝ) := by exact_mod_cast hdm
      linarith
    have h3 : M = (m.natAbs : ℝ) := by
      dsimp only [M]
      have hZ : |m| = ((m.natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs m
      rw [← Int.cast_abs, hZ]
      norm_num
    rw [h3]
    linarith
  have hxhalf : x / 2 = -(Real.pi * (m : ℝ) / (d : ℝ)) := by
    dsimp only [x]
    push_cast
    field_simp [hd.ne'] <;> ring
  have hy_nonneg : 0 ≤ Real.pi * M / (d : ℝ) := by positivity
  have hy_le : Real.pi * M / (d : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [Real.pi_pos, hMle]
  have hy_le_pi : Real.pi * M / (d : ℝ) ≤ Real.pi := by linarith [hy_le, Real.pi_pos]
  have hsin_y_nonneg : 0 ≤ Real.sin (Real.pi * M / (d : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy_nonneg hy_le_pi
  have htheta_abs : |Real.pi * (m : ℝ) / (d : ℝ)| = Real.pi * M / (d : ℝ) := by
    dsimp only [M]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hd]
  have hlepi : |Real.pi * (m : ℝ) / (d : ℝ)| ≤ Real.pi := by
    rw [htheta_abs]
    exact hy_le_pi
  have hsin_eq : |Real.sin (x / 2)| = |Real.sin (Real.pi * M / (d : ℝ))| := by
    calc
      |Real.sin (x / 2)| = |Real.sin (-(Real.pi * (m : ℝ) / (d : ℝ)))| := by rw [hxhalf]
      _ = |Real.sin (Real.pi * (m : ℝ) / (d : ℝ))| := by rw [Real.sin_neg, abs_neg]
      _ = Real.sin |Real.pi * (m : ℝ) / (d : ℝ)| :=
        Real.abs_sin_eq_sin_abs_of_abs_le_pi hlepi
      _ = Real.sin (Real.pi * M / (d : ℝ)) := by rw [htheta_abs]
      _ = |Real.sin (Real.pi * M / (d : ℝ))| := (abs_of_nonneg hsin_y_nonneg).symm
  have hsin_lower : 2 / Real.pi * (Real.pi * M / (d : ℝ)) ≤
      |Real.sin (Real.pi * M / (d : ℝ))| := by
    have hy_abs : |Real.pi * M / (d : ℝ)| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg hy_nonneg]
      exact hy_le
    have h := Real.mul_abs_le_abs_sin hy_abs
    rwa [abs_of_nonneg hy_nonneg] at h
  have hsin_simp : 2 / Real.pi * (Real.pi * M / (d : ℝ)) = 2 * M / (d : ℝ) := by
    field_simp [Real.pi_pos.ne', hd.ne'] <;> ring
  rw [hsin_eq]
  have hfinal : 4 * M / (d : ℝ) ≤ 2 * |Real.sin (Real.pi * M / (d : ℝ))| := by
    rw [hsin_simp] at hsin_lower
    have hcoef : (4 : ℝ) * M / (d : ℝ) = 2 * (2 * M / (d : ℝ)) := by ring
    rw [hcoef]
    linarith
  have hMcast : 4 * M / (d : ℝ) = 4 * |(k.valMinAbs : ℝ)| / (d : ℝ) := by
    rw [← hMdef]
  rw [← hMcast]
  exact hfinal

/-- The sum of the inverse squares of the first N positive integers is at most two. PROVED helper. -/
private theorem sum_range_inv_sq_le_two_m3k7 (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  have hstrong : ∀ N : ℕ, 1 ≤ N →
      (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        norm_num
    | succ N hN ih =>
        rw [Finset.sum_range_succ]
        have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hNs : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
          field_simp [hNreal.ne', hNs.ne']
          nlinarith
        have hstep' : (1 : ℝ) / (((N : ℝ) + 1) ^ 2) ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := hstep
        calc
          (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) +
              (1 : ℝ) / ((N : ℝ) + 1) ^ 2
              ≤ (2 - 1 / (N : ℝ)) + (1 / (N : ℝ) - 1 / ((N : ℝ) + 1)) := by
            exact add_le_add ih hstep'
          _ = 2 - 1 / ((N : ℝ) + 1) := by
            field_simp [hNreal.ne', hNs.ne']
            ring
          _ = 2 - 1 / (((N + 1 : ℕ) : ℝ)) := by norm_num [Nat.cast_add]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine (hstrong N hN).trans ?_
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

/-- A geometric split of a decreasing min bound by inverse squares. PROVED helper. -/
private theorem sum_range_min_inv_sq_m3k7 (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    (∑ j ∈ Finset.range N, min A (B / ((j : ℝ) + 1) ^ 2)) ≤ 4 * Real.sqrt (A * B) := by
  by_cases hA0 : A = 0
  · subst A
    have hz : ∀ j ∈ Finset.range N, min (0 : ℝ) (B / ((j : ℝ) + 1) ^ 2) = 0 := by
      intro j hj
      exact min_eq_left (div_nonneg hB (sq_nonneg _))
    rw [Finset.sum_congr rfl hz]
    simp
  · by_cases hB0 : B = 0
    · subst B
      have hz : ∀ j ∈ Finset.range N, min A ((0 : ℝ) / ((j : ℝ) + 1) ^ 2) = 0 := by
        intro j hj
        simpa using min_eq_right (a := A) (b := (0 : ℝ)) hA
      rw [Finset.sum_congr rfl hz]
      simp
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hABpos : 0 < A * B := mul_pos hApos hBpos
      have hsqrt_nonneg : 0 ≤ Real.sqrt (A * B) := Real.sqrt_nonneg _
      let s : ℝ := Real.sqrt (B / A)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hBpos hApos)
      let K : ℕ := ⌊s⌋₊
      have hKle : (K : ℝ) ≤ s := Nat.floor_le hs0
      have hKs : s < (K : ℝ) + 1 := Nat.lt_floor_add_one s
      have hsA : s * A = Real.sqrt (A * B) := by
        have hsq : (s * A) ^ 2 = A * B := by
          dsimp only [s]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hB hA)]
          field_simp [hApos.ne']
        have hnonneg : 0 ≤ s * A := mul_nonneg hs0 hA
        exact (sq_eq_sq₀ hnonneg hsqrt_nonneg).mp (hsq.trans (Real.sq_sqrt hABpos.le).symm)
      have hBs : B / s = Real.sqrt (A * B) := by
        have hsq : (B / s) ^ 2 = A * B := by
          dsimp only [s]
          rw [div_pow, Real.sq_sqrt (div_nonneg hB hA)]
          field_simp [hBpos.ne', hApos.ne']
        have hnonneg : 0 ≤ B / s := by positivity
        exact (sq_eq_sq₀ hnonneg hsqrt_nonneg).mp (hsq.trans (Real.sq_sqrt hABpos.le).symm)
      let f : ℕ → ℝ := fun j => min A (B / ((j : ℝ) + 1) ^ 2)
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N)
        (p := fun j => j + 1 ≤ K) (f := f)
      rw [← hsplit]
      have hpart1 : ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j ≤ (K : ℝ) * A := by
        calc
          ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j
              ≤ ∑ _j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), A := by
                refine Finset.sum_le_sum fun j hj => ?_
                exact min_le_left _ _
          _ = (((Finset.range N).filter (fun j => j + 1 ≤ K)).card : ℝ) * A := by
                simp
          _ ≤ (K : ℝ) * A := by
                have hsub : (Finset.range N).filter (fun j => j + 1 ≤ K) ⊆ Finset.range K := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
                  omega
                have hcard : (((Finset.range N).filter (fun j => j + 1 ≤ K)).card : ℝ) ≤ (K : ℝ) := by
                  exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
                exact mul_le_mul_of_nonneg_right hcard hA
      have hpart1' : ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j ≤
          Real.sqrt (A * B) := by
        refine hpart1.trans ?_
        calc
          (K : ℝ) * A ≤ s * A := mul_le_mul_of_nonneg_right hKle hA
          _ = Real.sqrt (A * B) := hsA
      have hpart2 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j ≤
          2 * Real.sqrt (A * B) := by
        have hpt : ∀ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j ≤
            B / ((j : ℝ) + 1) ^ 2 := by
          intro j hj; exact min_le_right _ _
        refine (Finset.sum_le_sum hpt).trans ?_
        by_cases hK0 : K = 0
        · have hfilter : (Finset.range N).filter (fun j => ¬ j + 1 ≤ K) = Finset.range N := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · intro h; exact h.1
            · intro h
              refine ⟨h, ?_⟩
              omega
          rw [hfilter]
          have hsum_le : (∑ j ∈ Finset.range N, B / ((j : ℝ) + 1) ^ 2) =
              B * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          rw [hsum_le]
          have hlt1 : s < 1 := by
            have h := hKs
            rw [hK0] at h
            simpa using h
          have hsq : (B / A) < 1 := by
            have hs2 : s ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB hA)
            nlinarith [hs0]
          have hBA : B < A := (div_lt_one hApos).mp hsq
          have hBle : B ≤ Real.sqrt (A * B) := by
            have hsqle : B ^ 2 ≤ A * B := by nlinarith
            have := (sq_le_sq₀ hB hsqrt_nonneg).mp (by rwa [Real.sq_sqrt hABpos.le])
            exact this
          calc
            B * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
                ≤ B * 2 := mul_le_mul_of_nonneg_left (sum_range_inv_sq_le_two_m3k7 N) hB
            _ = 2 * B := by ring
            _ ≤ 2 * Real.sqrt (A * B) := by linarith
        · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK0
          have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
          let P := (Finset.range N).filter (fun j => ¬ j + 1 ≤ K)
          have hsum_eq : (∑ j ∈ P, B / ((j : ℝ) + 1) ^ 2) =
              ∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2 := by
            have himg : P.image (fun j => j + 1) = Finset.Ioc K N := by
              ext i
              simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
              constructor
              · rintro ⟨j, ⟨hjN, hjK⟩, rfl⟩; omega
              · intro hi
                refine ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
            have hinj : Set.InjOn (fun j : ℕ => j + 1) ↑P := by
              intro a ha b hb hab
              exact Nat.succ.inj hab
            rw [← himg, Finset.sum_image hinj]
            apply Finset.sum_congr rfl
            intro j hj
            push_cast
            ring
          rw [hsum_eq]
          by_cases hKN : K ≤ N
          · have hIoc : (∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2) ≤ B * ((K : ℝ)⁻¹) := by
              have hreal : (∑ i ∈ Finset.Ioc K N, B / ((i : ℝ)) ^ 2) =
                  B * ∑ i ∈ Finset.Ioc K N, (((i : ℝ) ^ 2))⁻¹ := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                rw [div_eq_mul_inv]
              rw [hreal]
              have hlec := sum_Ioc_inv_sq_le_sub (k := K) (n := N) (α := ℝ)
                (by omega) hKN
              have hle1 : ((K : ℝ)⁻¹ - (N : ℝ)⁻¹) ≤ (K : ℝ)⁻¹ := by
                have : 0 ≤ (N : ℝ)⁻¹ := by positivity
                linarith
              exact mul_le_mul_of_nonneg_left (hlec.trans hle1) hB
            refine hIoc.trans ?_
            have hKge : s / 2 < (K : ℝ) := by
              have h1 : s < 2 * (K : ℝ) := by
                have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
                linarith
              linarith
            have hinv : (K : ℝ)⁻¹ ≤ 2 / s := by
              rw [inv_eq_one_div]
              rw [div_le_div_iff₀ hKposR hs_pos]
              nlinarith
            calc
              B * (K : ℝ)⁻¹ ≤ B * (2 / s) := mul_le_mul_of_nonneg_left hinv hB
              _ = 2 * (B / s) := by ring
              _ = 2 * Real.sqrt (A * B) := by rw [hBs]
          · have hIoc_empty : Finset.Ioc K N = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              simp only [Finset.mem_Ioc] at hi
              omega
            rw [hIoc_empty]
            simp only [Finset.sum_empty]
            linarith [hsqrt_nonneg]
      calc
        (∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ K), f j) +
            (∑ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ K), f j)
            ≤ Real.sqrt (A * B) + 2 * Real.sqrt (A * B) := add_le_add hpart1' hpart2
        _ = 3 * Real.sqrt (A * B) := by ring
        _ ≤ 4 * Real.sqrt (A * B) := by linarith [hsqrt_nonneg]

/-- The frequency sum of a geometric min bound has a uniform linear bound. PROVED helper. -/
private theorem zmod_sum_min_inv_sq_m3k7 {d : ℕ} [NeZero d] (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod d),
      min A (B / ((k.valMinAbs.natAbs : ℝ) ^ 2))) ≤ 8 * Real.sqrt (A * B) := by
  classical
  by_cases hd1 : d = 1
  · subst d
    have hempty : (Finset.univ.erase (0 : ZMod 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact hk (Subsingleton.elim k 0)
    rw [hempty]
    simp [Real.sqrt_nonneg]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hd2 : 2 ≤ d := by omega
    let N : ℕ := d / 2
    have hNpos : 1 ≤ N := by omega
    let f : ℕ → ℝ := fun m => min A (B / ((m : ℝ) ^ 2))
    have hfnonneg : ∀ m, 0 ≤ f m := fun m => le_min hA (div_nonneg hB (sq_nonneg _))
    let enc : ZMod d → Fin N × Bool := fun k =>
      (⟨k.valMinAbs.natAbs - 1, by
          have hle : k.valMinAbs.natAbs ≤ N := ZMod.natAbs_valMinAbs_le k
          omega⟩,
       decide (0 < k.valMinAbs))
    have hval : ∀ k ∈ Finset.univ.erase (0 : ZMod d),
        (enc k).1.val + 1 = k.valMinAbs.natAbs := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hne : k.valMinAbs ≠ 0 := by
        intro hz
        exact hk ((ZMod.valMinAbs_eq_zero k).mp hz)
      have hpos : 1 ≤ k.valMinAbs.natAbs := by
        have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hne
        omega
      dsimp only [enc]
      change (k.valMinAbs.natAbs - 1) + 1 = k.valMinAbs.natAbs
      omega
    have hinj : Set.InjOn enc ↑(Finset.univ.erase (0 : ZMod d)) := by
      intro k hk r hr hkr
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hk hr
      have hkne : k.valMinAbs ≠ 0 := by
        intro hz
        exact hk ((ZMod.valMinAbs_eq_zero k).mp hz)
      have hrne : r.valMinAbs ≠ 0 := by
        intro hz
        exact hr ((ZMod.valMinAbs_eq_zero r).mp hz)
      have h1 : k.valMinAbs.natAbs = r.valMinAbs.natAbs := by
        have hfin := congrArg (fun p : Fin N × Bool => p.1.val) hkr
        simp only [enc, Fin.val_mk] at hfin
        have hkpos : 1 ≤ k.valMinAbs.natAbs := by
          have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hkne
          omega
        have hrpos : 1 ≤ r.valMinAbs.natAbs := by
          have : 0 < r.valMinAbs.natAbs := Int.natAbs_pos.mpr hrne
          omega
        omega
      have h2 : (0 < k.valMinAbs) ↔ (0 < r.valMinAbs) := by
        have hb := congrArg (fun p : Fin N × Bool => p.2) hkr
        simp only [enc] at hb
        exact decide_eq_decide.mp hb
      have h3 : k.valMinAbs = r.valMinAbs := by
        rcases Int.natAbs_eq_natAbs_iff.mp h1 with heq | hneg
        · exact heq
        · exfalso
          by_cases hkpos : 0 < k.valMinAbs
          · have hrpos : 0 < r.valMinAbs := h2.mp hkpos
            linarith
          · have hkneg : k.valMinAbs < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hkne
            have hrpos : 0 < r.valMinAbs := by linarith
            have hkpos' : 0 < k.valMinAbs := h2.mpr hrpos
            linarith
      exact ZMod.injective_valMinAbs h3
    let G : Fin N × Bool → ℝ := fun p => f (p.1.val + 1)
    have hsum_eq : (∑ k ∈ Finset.univ.erase (0 : ZMod d),
        min A (B / ((k.valMinAbs.natAbs : ℝ) ^ 2))) =
        ∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p := by
      rw [Finset.sum_image (s := Finset.univ.erase (0 : ZMod d)) (g := enc) (f := G) hinj]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [G, f]
      rw [hval k hk]
    rw [hsum_eq]
    have hsub_le : (∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p) ≤
        ∑ p : Fin N × Bool, G p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro p hp hnot
      exact hfnonneg _
    have huniv : (∑ p : Fin N × Bool, G p) = 2 * ∑ j : Fin N, f (j.val + 1) := by
      rw [Fintype.sum_prod_type]
      have hsum_bool : ∀ j : Fin N, (∑ b : Bool, G (j, b)) = 2 * f (j.val + 1) := by
        intro j
        rw [Fintype.sum_bool]
        dsimp only [G]
        ring
      simp_rw [hsum_bool]
      rw [← Finset.mul_sum]
    have hfin_sum : (∑ j : Fin N, f (j.val + 1)) =
        ∑ j ∈ Finset.range N, f (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + 1)) N]
    have hreal := sum_range_min_inv_sq_m3k7 A B hA hB N
    have hreal' : (∑ j ∈ Finset.range N, f (j + 1)) ≤ 4 * Real.sqrt (A * B) := by
      simpa only [f, Nat.cast_add, Nat.cast_one] using hreal
    calc
      (∑ p ∈ (Finset.univ.erase (0 : ZMod d)).image enc, G p)
          ≤ ∑ p : Fin N × Bool, G p := hsub_le
      _ = 2 * ∑ j : Fin N, f (j.val + 1) := huniv
      _ = 2 * ∑ j ∈ Finset.range N, f (j + 1) := by rw [hfin_sum]
      _ ≤ 2 * (4 * Real.sqrt (A * B)) :=
        mul_le_mul_of_nonneg_left hreal' (by norm_num)
      _ = 8 * Real.sqrt (A * B) := by ring

/-- LEAF. MEDIUM. BHP page 12, auxiliary discrete Fourier estimate.
Use the mass bound close to zero frequency and apply two finite differences farther away.
Sum the inverse square bound over symmetric frequency indices. Omit zero frequency. -/
theorem leaf_discrete_fourier_mass :
    ∃ J : ℝ, 0 < J ∧ ∀ (d : ℕ) [NeZero d] (f : ℤ → ℂ) (D η : ℝ),
      0 ≤ D → 0 < η → (Function.support f).Finite →
      (∑' n : ℤ, ‖f n‖) ≤ D * (1 + η) →
      (∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖) ≤ D / η →
      (∑ k ∈ (Finset.univ.erase (0 : ZMod d)),
        ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖) ≤ J * D * (d : ℝ) := by
  refine ⟨8, by norm_num, ?_⟩
  intro d _ f D η hD hη hf hmass hdiff
  classical
  let Sf : ZMod d → ℂ := fun k => ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hchar_norm : ∀ (k : ZMod d) (n : ℤ),
      ‖ZMod.stdAddChar (k * (n : ZMod d))‖ = 1 := fun k n =>
    std_add_char_norm_m3k7 (k * (n : ZMod d))
  have hmass_bound : ∀ k : ZMod d, ‖Sf k‖ ≤ D * (1 + η) := by
    intro k
    have hsumm_norm : Summable (fun n : ℤ =>
        ‖f n * ZMod.stdAddChar (k * (n : ZMod d))‖) := by
      refine summable_of_ne_finset_zero (s := hf.toFinset) ?_
      intro n hn
      have hns : n ∉ Function.support f := by
        simpa using hn
      have hz : f n = 0 := by simpa [Function.mem_support] using hns
      simp [hz]
    calc
      ‖Sf k‖ ≤ ∑' n : ℤ, ‖f n * ZMod.stdAddChar (k * (n : ZMod d))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
      _ = ∑' n : ℤ, ‖f n‖ := by
        apply tsum_congr
        intro n
        rw [norm_mul, hchar_norm k n, mul_one]
      _ ≤ D * (1 + η) := hmass
  have hsecond_bound : ∀ k : ZMod d, k ≠ 0 → ‖Sf k‖ ≤
      (D * (d : ℝ) ^ 2 / (16 * η)) / ((k.valMinAbs.natAbs : ℝ) ^ 2) := by
    intro k hk
    have hm_sum : Summable (fun n : ℤ =>
        ‖(f (n + 2) - 2 * f (n + 1) + f n) *
          ZMod.stdAddChar (k * (n : ZMod d))‖) := by
      refine summable_of_ne_finset_zero
        (s := ((hf.toFinset.image (fun m : ℤ => m - 2)) ∪
          (hf.toFinset.image (fun m : ℤ => m - 1))) ∪ hf.toFinset) ?_
      intro n hn
      have hn' := hn
      simp only [Finset.mem_union] at hn'
      have hnot2 : n + 2 ∉ hf.toFinset := by
        intro hmem
        have : n ∈ hf.toFinset.image (fun m : ℤ => m - 2) :=
          Finset.mem_image.mpr ⟨n + 2, hmem, by ring⟩
        exact hn' (Or.inl (Or.inl this))
      have hnot1 : n + 1 ∉ hf.toFinset := by
        intro hmem
        have : n ∈ hf.toFinset.image (fun m : ℤ => m - 1) :=
          Finset.mem_image.mpr ⟨n + 1, hmem, by ring⟩
        exact hn' (Or.inl (Or.inr this))
      have hnot0 : n ∉ hf.toFinset := by
        intro hmem
        exact hn' (Or.inr hmem)
      have hz2 : f (n + 2) = 0 := by
        have : n + 2 ∉ Function.support f := by simpa using hnot2
        simpa [Function.mem_support] using this
      have hz1 : f (n + 1) = 0 := by
        have : n + 1 ∉ Function.support f := by simpa using hnot1
        simpa [Function.mem_support] using this
      have hz0 : f n = 0 := by
        have : n ∉ Function.support f := by simpa using hnot0
        simpa [Function.mem_support] using this
      simp [hz2, hz1, hz0]
    have hG_eq : (∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
        ZMod.stdAddChar (k * (n : ZMod d))) =
        (1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 * Sf k :=
      second_diff_fourier_m3k7 k f hf
    have hnormG : ‖∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
        ZMod.stdAddChar (k * (n : ZMod d))‖ ≤ D / η := by
      calc
        _ ≤ ∑' n : ℤ, ‖(f (n + 2) - 2 * f (n + 1) + f n) *
              ZMod.stdAddChar (k * (n : ZMod d))‖ := norm_tsum_le_tsum_norm hm_sum
        _ = ∑' n : ℤ, ‖f (n + 2) - 2 * f (n + 1) + f n‖ := by
          apply tsum_congr
          intro n
          rw [norm_mul, hchar_norm k n, mul_one]
        _ ≤ D / η := hdiff
    have hzneq : ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d)) =
        ZMod.stdAddChar (-k) := by
      congr 1
      push_cast
      ring
    have hident_norm : ‖(1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 * Sf k‖ =
        ‖1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))‖ ^ 2 * ‖Sf k‖ := by
      rw [norm_mul, norm_pow]
    have hcoefbound : ‖1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))‖ ^ 2 * ‖Sf k‖ ≤
        D / η := by
      calc
        _ = ‖(1 - ZMod.stdAddChar (k * ((-1 : ℤ) : ZMod d))) ^ 2 * Sf k‖ := hident_norm.symm
        _ = ‖∑' n : ℤ, (f (n + 2) - 2 * f (n + 1) + f n) *
              ZMod.stdAddChar (k * (n : ZMod d))‖ := by rw [hG_eq]
        _ ≤ D / η := hnormG
    rw [hzneq] at hcoefbound
    have hlow := one_sub_stdAddChar_neg_norm_m3k7 k
    have hlow_nonneg : 0 ≤ 4 * |(k.valMinAbs : ℝ)| / (d : ℝ) := by positivity
    have hlow_sq : (4 * |(k.valMinAbs : ℝ)| / (d : ℝ)) ^ 2 ≤
        ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 := by
      refine pow_le_pow_left₀ hlow_nonneg hlow 2
    have hmul_le : (4 * |(k.valMinAbs : ℝ)| / (d : ℝ)) ^ 2 * ‖Sf k‖ ≤ D / η := by
      refine le_trans ?_ hcoefbound
      exact mul_le_mul_of_nonneg_right hlow_sq (norm_nonneg _)
    have hmpos : 0 < (k.valMinAbs.natAbs : ℝ) := by
      have hne : k.valMinAbs ≠ 0 := fun h => hk ((ZMod.valMinAbs_eq_zero k).mp h)
      have : 0 < k.valMinAbs.natAbs := Int.natAbs_pos.mpr hne
      exact_mod_cast this
    have hmabs : |(k.valMinAbs : ℝ)| = (k.valMinAbs.natAbs : ℝ) := by
      have hZ : |k.valMinAbs| = ((k.valMinAbs.natAbs : ℕ) : ℤ) :=
        Int.abs_eq_natAbs k.valMinAbs
      rw [← Int.cast_abs, hZ]
      norm_num
    have hcoef_pos : (0 : ℝ) < 16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hm2 : (0 : ℝ) < (k.valMinAbs.natAbs : ℝ) ^ 2 := by positivity
      positivity
    have hbound2 : (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) * ‖Sf k‖ ≤ D / η := by
      rw [hmabs] at hmul_le
      have heq : (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) =
          (4 * (k.valMinAbs.natAbs : ℝ) / (d : ℝ)) ^ 2 := by ring
      rwa [heq]
    have hrw : (D * (d : ℝ) ^ 2 / (16 * η)) / ((k.valMinAbs.natAbs : ℝ) ^ 2) =
        (D / η) / (16 * (k.valMinAbs.natAbs : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
      field_simp [hη.ne', hdpos.ne', hmpos.ne']
    rw [hrw]
    exact (le_div_iff₀ hcoef_pos).mpr (by rwa [mul_comm] at hbound2)
  have hA0 : 0 ≤ D * (1 + η) := by positivity
  have hB0 : 0 ≤ D * (d : ℝ) ^ 2 / (16 * η) := by positivity
  by_cases hηle : η ≤ 1
  · have hcard : ((Finset.univ.erase (0 : ZMod d)).card : ℝ) ≤ (d : ℝ) := by
      have hcardNat : (Finset.univ.erase (0 : ZMod d)).card ≤ d := by
        calc (Finset.univ.erase (0 : ZMod d)).card
            ≤ (Finset.univ : Finset (ZMod d)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
          _ = Fintype.card (ZMod d) := by rw [Finset.card_univ]
          _ = d := ZMod.card d
      exact_mod_cast hcardNat
    calc
      (∑ k ∈ Finset.univ.erase (0 : ZMod d),
          ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖)
          = ∑ k ∈ Finset.univ.erase (0 : ZMod d), ‖Sf k‖ := rfl
      _ ≤ ∑ _k ∈ Finset.univ.erase (0 : ZMod d), (D * (1 + η)) :=
          Finset.sum_le_sum fun k hk => hmass_bound k
      _ = ((Finset.univ.erase (0 : ZMod d)).card : ℝ) * (D * (1 + η)) := by simp
      _ ≤ (d : ℝ) * (D * (1 + η)) := mul_le_mul_of_nonneg_right hcard hA0
      _ ≤ (d : ℝ) * (D * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hdpos.le
          nlinarith [hD, hηle]
      _ ≤ 8 * D * (d : ℝ) := by nlinarith [hD, hdpos]
  · have hηgt : 1 < η := lt_of_not_ge hηle
    have hpoint : (∑ k ∈ Finset.univ.erase (0 : ZMod d), ‖Sf k‖) ≤
        ∑ k ∈ Finset.univ.erase (0 : ZMod d),
          min (D * (1 + η)) ((D * (d : ℝ) ^ 2 / (16 * η)) /
            ((k.valMinAbs.natAbs : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      exact le_min (hmass_bound k) (hsecond_bound k hk0)
    have hzmod := zmod_sum_min_inv_sq_m3k7 (d := d) (D * (1 + η))
      (D * (d : ℝ) ^ 2 / (16 * η)) hA0 hB0
    have hsqrt_le : Real.sqrt ((D * (1 + η)) * (D * (d : ℝ) ^ 2 / (16 * η))) ≤
        D * (d : ℝ) := by
      have hABnonneg : 0 ≤ (D * (1 + η)) * (D * (d : ℝ) ^ 2 / (16 * η)) :=
        mul_nonneg hA0 hB0
      have hDdn : 0 ≤ D * (d : ℝ) := mul_nonneg hD hdpos.le
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) hDdn).mp ?_
      rw [Real.sq_sqrt hABnonneg]
      have hratio : (1 + η) / (16 * η) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [hηgt]
      have hform : (D * (1 + η)) * (D * (d : ℝ) ^ 2 / (16 * η)) =
          (D * (d : ℝ)) ^ 2 * ((1 + η) / (16 * η)) := by
        field_simp [hη.ne'] <;> ring
      rw [hform]
      calc
        (D * (d : ℝ)) ^ 2 * ((1 + η) / (16 * η)) ≤ (D * (d : ℝ)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
        _ = (D * (d : ℝ)) ^ 2 := by ring
    calc
      (∑ k ∈ Finset.univ.erase (0 : ZMod d),
          ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖)
          = ∑ k ∈ Finset.univ.erase (0 : ZMod d), ‖Sf k‖ := rfl
      _ ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod d),
          min (D * (1 + η)) ((D * (d : ℝ) ^ 2 / (16 * η)) /
            ((k.valMinAbs.natAbs : ℝ) ^ 2)) := hpoint
      _ ≤ 8 * Real.sqrt ((D * (1 + η)) * (D * (d : ℝ) ^ 2 / (16 * η))) := hzmod
      _ ≤ 8 * (D * (d : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = 8 * D * (d : ℝ) := by ring

/-- LEAF. MEDIUM. BHP page 12, auxiliary primitive completion.
Use Fourier inversion modulo d, the primitive Gauss sum bound, and zero
mean of the nonprincipal character. -/
theorem leaf_primitive_completion {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d)
    (hp : ψ.IsPrimitive) (hne : ψ ≠ 1) (f : ℤ → ℂ) (hf : (Function.support f).Finite) :
    ‖∑' n : ℤ, f n * ψ (n : ZMod d)‖ ≤
      (∑ k ∈ (Finset.univ.erase (0 : ZMod d)),
        ‖∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))‖) / Real.sqrt (d : ℝ) := by
  classical
  let A := hf.toFinset
  let W (k : ZMod d) := ∑' n : ℤ, f n * ZMod.stdAddChar (k * (n : ZMod d))
  let Ψ := ZMod.dft (ψ : ZMod d → ℂ)
  have hfinite (g : ℤ → ℂ) : (∑' n, f n * g n) = ∑ n ∈ A, f n * g n := by
    apply tsum_eq_sum
    intro n hn
    have hz : f n = 0 := by simpa [A, Function.mem_support] using hn
    rw [hz, zero_mul]
  have hinv (n : ℤ) :
      ψ (n : ZMod d) = (d : ℂ)⁻¹ * ∑ k : ZMod d, ZMod.stdAddChar (k * (n : ZMod d)) * Ψ k := by
    simpa only [Ψ, LinearEquiv.symm_apply_apply, smul_eq_mul] using
      (ZMod.invDFT_apply Ψ (n : ZMod d))
  have hΨzero : Ψ 0 = 0 := by
    change ZMod.dft (ψ : ZMod d → ℂ) 0 = 0
    rw [ZMod.dft_apply_zero]
    exact MulChar.sum_eq_zero_of_ne_one hne
  have hΨ (k : ZMod d) : ‖Ψ k‖ ≤ Real.sqrt (d : ℝ) := by
    change ‖ZMod.dft (ψ : ZMod d → ℂ) k‖ ≤ _
    rw [hp.fourierTransform_eq_inv_mul_gaussSum, norm_mul,
      LeanLab.HardyLittlewood1923.Task52.primitive_gauss_norm hp]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((ψ⁻¹).norm_le_one (-k))
  have hsum : (∑' n : ℤ, f n * ψ (n : ZMod d)) =
      (d : ℂ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : ZMod d), W k * Ψ k := by
    rw [hfinite]
    calc
      _ = (d : ℂ)⁻¹ * ∑ n ∈ A, ∑ k : ZMod d,
          (f n * ZMod.stdAddChar (k * (n : ZMod d))) * Ψ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        simp only [hinv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (d : ℂ)⁻¹ * ∑ k : ZMod d, W k * Ψ k := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.sum_mul, show W k = _ from hfinite _]
      _ = _ := by
        have h := Finset.sum_erase_add Finset.univ (fun k : ZMod d => W k * Ψ k) (Finset.mem_univ 0)
        rw [hΨzero, mul_zero, add_zero] at h
        rw [h]
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast]
  have hmain : ‖∑ k ∈ Finset.univ.erase (0 : ZMod d), W k * Ψ k‖ ≤
      (∑ k ∈ Finset.univ.erase (0 : ZMod d), ‖W k‖) * Real.sqrt (d : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hΨ k) (norm_nonneg _)
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hd.le)).trans_eq ?_
  apply (eq_div_iff (Real.sqrt_pos.mpr hd).ne').mpr
  rw [mul_assoc, mul_assoc, ← pow_two, Real.sq_sqrt hd.le]
  field_simp [hd.ne']
  rfl

/-- Möbius inversion over the divisors of a positive integer. PROVED helper. -/
private theorem moebius_sum_q3v3p2 (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ)) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℂ => g k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.mul_apply] at h
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply] at h
  rw [Finset.sum_congr rfl (g := fun x => (ArithmeticFunction.moebius x.1 : ℂ)) (fun x hx => by
    obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2 : x.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact hk.ne' h1.symm
    rw [if_neg hx2]
    simp)] at h
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (ArithmeticFunction.moebius a : ℂ)),
    ArithmeticFunction.one_apply] at h
  exact h

/-- Dividing a positive integer by two of its divisors is injective. PROVED
helper. -/
private theorem dvd_div_inj_q3v3p2 {N e d : ℕ} (hN : 0 < N) (he : e ∣ N) (hd : d ∣ N)
    (h : N / e = N / d) : e = d := by
  have he0 : e ≠ 0 := fun z => hN.ne' (Nat.eq_zero_of_zero_dvd (by rw [z] at he; exact he))
  have hx : N / e ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨he0, Nat.le_of_dvd hN he⟩
  have h1 : e * (N / e) = N := Nat.mul_div_cancel' he
  have h2 : d * (N / d) = N := Nat.mul_div_cancel' hd
  have key : e * (N / d) = d * (N / d) := by
    rw [← h, h1, h, h2]
  have hd0 : d ≠ 0 := fun z => hN.ne' (Nat.eq_zero_of_zero_dvd (by rw [z] at hd; exact hd))
  have hxd : N / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hN hd⟩
  exact (mul_left_inj' hxd).mp key

/-- The divisor count of a positive integer is at most twice its square root,
pairing each divisor with its quotient around the square root. PROVED helper. -/
private theorem card_divisors_le_two_sqrt_q3v3p2 (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  classical
  let r : ℝ := Real.sqrt (N : ℝ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : r ^ 2 = (N : ℝ) := by
    have := Real.sq_sqrt (Nat.cast_nonneg N)
    exact_mod_cast this
  have hpos : ∀ d ∈ N.divisors, 0 < d := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Nat.eq_zero_of_zero_dvd hd.1) hN.ne'
    · exact h
  have hL : (N.divisors.filter (fun d : ℕ => (d : ℝ) ≤ r)).card ≤ r := by
    have hsub : N.divisors.filter (fun d : ℕ => (d : ℝ) ≤ r) ⊆ Finset.Icc 1 ⌊r⌋₊ := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdmem, hd2⟩ := hd
      rw [Finset.mem_Icc]
      refine ⟨hpos d hdmem, (Nat.le_floor_iff hr).mpr (by exact_mod_cast hd2)⟩
    calc
      ((N.divisors.filter (fun d : ℕ => (d : ℝ) ≤ r)).card : ℝ) ≤
          ((Finset.Icc 1 ⌊r⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = ((⌊r⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (show (Finset.Icc 1 ⌊r⌋₊).card = ⌊r⌋₊ by rw [Nat.card_Icc]; omega)
      _ ≤ r := by exact_mod_cast Nat.floor_le hr
  have hU : (N.divisors.filter (fun d : ℕ => r < (d : ℝ))).card ≤ r := by
    have hinj : Set.InjOn (fun d : ℕ => N / d) (N.divisors.filter (fun d : ℕ => r < (d : ℝ))) := by
      intro e he d hd h
      simp only [Finset.mem_coe, Finset.mem_filter] at he hd
      exact dvd_div_inj_q3v3p2 hN (Nat.mem_divisors.mp he.1).1 (Nat.mem_divisors.mp hd.1).1 h
    have hmaps : ∀ m ∈ (N.divisors.filter (fun d : ℕ => r < (d : ℝ))).image (fun d : ℕ => N / d),
        m ∈ Finset.Icc 1 ⌊r⌋₊ := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨e, he, rfl⟩ := hm
      rw [Finset.mem_filter] at he
      obtain ⟨heN, he2⟩ := he
      have he0 : 0 < e := hpos e heN
      have heN' : e ∣ N := (Nat.mem_divisors.mp heN).1
      have hdiv : 1 ≤ N / e := by
        have := Nat.div_pos (Nat.le_of_dvd hN heN') he0
        omega
      have hmul : ((N / e : ℕ) : ℝ) * e = r ^ 2 := by
        have hm : (N / e * e : ℕ) = N := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_cancel' heN'
        calc
          ((N / e : ℕ) : ℝ) * e = ((N / e * e : ℕ) : ℝ) := by rw [Nat.cast_mul]
          _ = (N : ℝ) := by exact_mod_cast hm
          _ = r ^ 2 := hsq.symm
      have hlt : ((N / e : ℕ) : ℝ) < r := by
        by_contra h
        push_neg at h
        have h1 : r * e ≤ ((N / e : ℕ) : ℝ) * e :=
          mul_le_mul_of_nonneg_right h (by exact_mod_cast le_of_lt he0)
        rw [hmul] at h1
        have hr1 : 0 < r := hrpos
        have hpos2 : 0 < (e : ℝ) - r := by exact_mod_cast sub_pos.mpr he2
        have hprod : 0 < ((e : ℝ) - r) * r := mul_pos hpos2 hr1
        nlinarith
      rw [Finset.mem_Icc]
      refine ⟨hdiv, (Nat.le_floor_iff hr).mpr (by exact_mod_cast le_of_lt hlt)⟩
    calc
      ((N.divisors.filter (fun d : ℕ => r < (d : ℝ))).card : ℝ) =
          (((N.divisors.filter (fun d : ℕ => r < (d : ℝ))).image (fun d : ℕ => N / d)).card : ℝ) := by
        exact_mod_cast (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc 1 ⌊r⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hmaps
      _ = ((⌊r⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (show (Finset.Icc 1 ⌊r⌋₊).card = ⌊r⌋₊ by rw [Nat.card_Icc]; omega)
      _ ≤ r := by exact_mod_cast Nat.floor_le hr
  have hsplit : (N.divisors.card : ℝ) =
      ((N.divisors.filter (fun d : ℕ => (d : ℝ) ≤ r)).card : ℝ) +
        ((N.divisors.filter (fun d : ℕ => r < (d : ℝ))).card : ℝ) := by
    have hnot : N.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ r) =
        N.divisors.filter (fun d : ℕ => r < (d : ℝ)) := by
      apply Finset.filter_congr
      intro d _
      exact not_le
    have := Finset.card_filter_add_card_filter_not (s := N.divisors)
      (p := fun d : ℕ => (d : ℝ) ≤ r)
    rw [hnot] at this
    exact_mod_cast this.symm
  rw [hsplit]
  linarith

/-- A product of primes dividing a nonzero integer divides it. PROVED helper. -/
private theorem prod_prime_subset_dvd_q3v3p2 (q : ℕ) (hq : q ≠ 0) (P : Finset ℕ)
    (hP : P ⊆ q.primeFactors) : (∏ p ∈ P, p) ∣ q := by
  have h := Nat.prod_primeFactors_pow_factorization (n := q) hq
  have h1 : (∏ p ∈ P, p) = ∏ p ∈ q.primeFactors, (if p ∈ P then p else 1) := by
    rw [← Finset.prod_subset hP (f := fun p => if p ∈ P then p else 1)
      (fun x hx hxP => by simp [hxP])]
    exact Finset.prod_congr rfl (fun p hp => by simp [hp])
  rw [h1]
  conv_rhs => rw [h]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  by_cases hpP : p ∈ P
  · simp only [hpP, ↓reduceIte]
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hf : 1 ≤ q.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hq).mp
      (Nat.mem_primeFactors.mp hp).2.1
    simpa [pow_one] using Nat.pow_dvd_pow p (show 1 ≤ q.factorization p by omega)
  · simp [hpP]

/-- Coprimality to the modulus splits into coprimality to the conductor and to the
squarefree part of the quotient, the product of the primes dividing the modulus
that do not divide the conductor. PROVED helper. -/
private theorem coprime_decomposition_q3v3p2 (q d₀ : ℕ) (hd₀ : d₀ ∣ q) (hq : 0 < q) (n : ℤ) :
    Nat.Coprime n.natAbs q ↔ Nat.Coprime n.natAbs d₀ ∧
      Nat.Coprime n.natAbs (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ d₀), p) := by
  have hN : (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ d₀), p) ∣ q :=
    prod_prime_subset_dvd_q3v3p2 q hq.ne' _ (Finset.filter_subset (fun p : ℕ => ¬ p ∣ d₀) _)
  constructor
  · intro h
    exact ⟨h.coprime_dvd_right hd₀, h.coprime_dvd_right hN⟩
  · rintro ⟨h1, h2⟩
    by_contra hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd
      (fun hc => hnc (Nat.coprime_iff_gcd_eq_one.mpr hc))
    have hpq : p ∣ q := Nat.dvd_trans hpg (Nat.gcd_dvd_right n.natAbs q)
    have hpna : p ∣ n.natAbs := Nat.dvd_trans hpg (Nat.gcd_dvd_left n.natAbs q)
    have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
    by_cases hpd : p ∣ d₀
    · exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.of_dvd_left hpna h1) hpd
    · have hpP : p ∈ q.primeFactors.filter (fun p => ¬ p ∣ d₀) :=
        Finset.mem_filter.mpr ⟨hpm, hpd⟩
      have hpN : p ∣ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ d₀), p :=
        Finset.dvd_prod_of_mem id hpP
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp
        (Nat.Coprime.of_dvd_left hpN (Nat.coprime_comm.mpr h2)) hpna
/-- LEAF. MEDIUM. BHP page 12, auxiliary conductor reduction.
Expand the extra coprimality restriction by inclusion and exclusion.
Pair the divisors of the conductor quotient around its square root. -/
theorem leaf_conductor_completion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (f : ℤ → ℂ) (hf : (Function.support f).Finite) {D : ℝ} (hD : 0 ≤ D)
    (hprimitive : ∀ (d : ℕ) [NeZero d], d ∣ q →
      ∀ (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive → ψ ≠ 1 →
      ∀ e : ℕ, 1 ≤ e →
        ‖∑' n : ℤ, f ((e : ℤ) * n) * ψ (n : ZMod d)‖ ≤ D * Real.sqrt (d : ℝ)) :
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ ≤ 2 * D * Real.sqrt (q : ℝ) := by
  classical
  have hcopr : ∀ (n : ℤ) (m : ℕ), IsCoprime n (m : ℤ) ↔ Nat.Coprime n.natAbs m := by
    intro n m
    rw [Int.isCoprime_iff_nat_coprime]
    simp
  have hd₀q : χ.conductor ∣ q := χ.conductor_dvd_level
  have hd₀0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hinst : NeZero χ.conductor := ⟨hd₀0⟩
  have hprim0 : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hψne : χ.primitiveCharacter ≠ 1 := by
    intro h1
    apply hne
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1,
      DirichletCharacter.changeLevel_one]
  have hprim : ∀ e : ℕ, 1 ≤ e →
      ‖∑' n : ℤ, f ((e : ℤ) * n) * χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤
        D * Real.sqrt (χ.conductor : ℝ) :=
    fun e he => @hprimitive χ.conductor hinst hd₀q χ.primitiveCharacter hprim0 hψne e he
  have hchar : ∀ n : ℤ, IsCoprime n (q : ℤ) →
      χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := fun n hn =>
    (DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hn).symm
  let N : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor), p
  have hNdvd : N ∣ q :=
    prod_prime_subset_dvd_q3v3p2 q (NeZero.ne q) _ (Finset.filter_subset (fun p : ℕ => ¬ p ∣ χ.conductor) _)
  have hNpos : 0 < N := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hdecomp : ∀ n : ℤ, Nat.Coprime n.natAbs q ↔
      Nat.Coprime n.natAbs χ.conductor ∧ Nat.Coprime n.natAbs N :=
    fun n => coprime_decomposition_q3v3p2 q χ.conductor hd₀q (Nat.pos_of_ne_zero (NeZero.ne q)) n
  -- Möbius inversion turns the coprimality indicator into a divisor sum
  have hδN : ∀ n : ℤ, (if Nat.Coprime n.natAbs N then (1 : ℂ) else 0) =
      ∑ t ∈ N.divisors.filter (fun t => t ∣ n.natAbs), (ArithmeticFunction.moebius t : ℂ) := by
    intro n
    have hgcd0 : n.natAbs.gcd N ≠ 0 := by
      intro h
      exact hNpos.ne' (Nat.eq_zero_of_zero_dvd
        (by rw [← h]; exact Nat.gcd_dvd_right n.natAbs N))
    have h1 : N.divisors.filter (fun t => t ∣ n.natAbs) = (n.natAbs.gcd N).divisors := by
      ext t
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨htN, _⟩, htn⟩
        exact ⟨Nat.dvd_gcd htn htN, hgcd0⟩
      · rintro ⟨htk, _⟩
        obtain ⟨hm, hnn⟩ := Nat.dvd_gcd_iff.mp htk
        exact ⟨⟨hnn, hNpos.ne'⟩, hm⟩
    rw [h1, moebius_sum_q3v3p2 _ (Nat.pos_of_ne_zero hgcd0)]
  -- the character equals the primitive character times the indicator
  have hval : ∀ n : ℤ, f n * χ (n : ZMod q) =
      f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if Nat.Coprime n.natAbs N then (1 : ℂ) else 0) := by
    intro n
    by_cases hq' : Nat.Coprime n.natAbs q
    · have h1 : IsCoprime n (q : ℤ) := (hcopr n q).mpr hq'
      have hN1 : Nat.Coprime n.natAbs N := (hdecomp n).mp hq' |>.2
      rw [hchar n h1, if_pos hN1, mul_one]
    · have h0 : χ (n : ZMod q) = 0 := (DirichletCharacter.apply_eq_zero_iff χ n).mpr
        (fun hc => hq' ((hcopr n q).mp hc))
      by_cases hd : Nat.Coprime n.natAbs χ.conductor
      · have hN0 : ¬ Nat.Coprime n.natAbs N := fun h => hq' ((hdecomp n).mpr ⟨hd, h⟩)
        rw [h0, if_neg hN0]
        simp
      · have hψ0 : χ.primitiveCharacter (n : ZMod χ.conductor) = 0 :=
          (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter n).mpr
            (fun hc => hd ((hcopr n χ.conductor).mp hc))
        rw [h0, hψ0]
        simp
  have hfz : ∀ n ∉ hf.toFinset, f n = 0 := fun n hn =>
    not_not.mp (fun h => hn ((hf.mem_toFinset).mpr (Function.mem_support.mpr h)))
  have htsum : (∑' n : ℤ, f n * χ (n : ZMod q)) =
      ∑ n ∈ hf.toFinset, f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if Nat.Coprime n.natAbs N then (1 : ℂ) else 0) := by
    rw [tsum_eq_sum (f := fun n : ℤ => f n * χ (n : ZMod q))
      (fun n hn => by rw [hfz n hn, zero_mul])]
    exact Finset.sum_congr rfl (fun n _ => hval n)
  -- each divisor sum is a primitive-character sum with the stretched function
  have hkey : ∀ t ∈ N.divisors,
      ∑ n ∈ hf.toFinset.filter (fun n => t ∣ n.natAbs),
        f n * χ.primitiveCharacter (n : ZMod χ.conductor) =
      χ.primitiveCharacter ((t : ZMod χ.conductor)) *
        ∑' m : ℤ, f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor) := by
    intro t ht
    have ht0 : t ≠ 0 := fun z =>
      hNpos.ne' (Nat.eq_zero_of_zero_dvd (by rw [z] at ht; exact (Nat.mem_divisors.mp ht).1))
    have ht0' : ((t : ℤ)) ≠ 0 := by exact_mod_cast ht0
    have hFinj : Function.Injective (fun m : ℤ => (t : ℤ) * m) :=
      fun m1 m2 h => (mul_right_inj' ht0').mp h
    let e : ℤ ↪ ℤ := ⟨fun m : ℤ => (t : ℤ) * m, hFinj⟩
    let A' : Finset ℤ := hf.toFinset.filter (fun n : ℤ => t ∣ n.natAbs)
    let Aₜ : Finset ℤ := A'.image (fun n : ℤ => n / (t : ℤ))
    have himage : A' = Aₜ.map e := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        rw [Finset.mem_map]
        refine ⟨a / (t : ℤ), ?_, ?_⟩
        · show a / (t : ℤ) ∈ A'.image (fun n : ℤ => n / (t : ℤ))
          exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
        · have hd : (t : ℤ) ∣ a := Int.natCast_dvd.mpr (Finset.mem_filter.mp ha).2
          show ((t : ℤ) * (a / (t : ℤ))) = a
          rw [Int.mul_ediv_cancel' hd]
      · intro ha
        rw [Finset.mem_map] at ha
        obtain ⟨m, hm, hme⟩ := ha
        have hm' : m ∈ A'.image (fun n : ℤ => n / (t : ℤ)) := hm
        obtain ⟨n, hn, hnm⟩ := Finset.mem_image.mp hm'
        have hnA : n ∈ A' := hn
        have hd : (t : ℤ) ∣ n := Int.natCast_dvd.mpr (Finset.mem_filter.mp hnA).2
        have : (t : ℤ) * m = n := by
          rw [← hnm]
          simp [Int.mul_ediv_cancel' hd]
        rw [← hme]
        show ((t : ℤ) * m) ∈ A'
        rw [this]
        exact hnA
    rw [show hf.toFinset.filter (fun n : ℤ => t ∣ n.natAbs) = A' from rfl, himage, Finset.sum_map]
    have hcast : ∀ m : ℤ,
        (((t : ℤ) * m : ℤ) : ZMod χ.conductor) =
          ((t : ZMod χ.conductor) * (m : ZMod χ.conductor)) := by
      intro m
      push_cast [Int.cast_mul]
      rfl
    have hterm : ∀ m ∈ Aₜ,
        f ((t : ℤ) * m) * χ.primitiveCharacter (((t : ℤ) * m : ℤ) : ZMod χ.conductor) =
        χ.primitiveCharacter ((t : ZMod χ.conductor)) *
          (f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor)) := by
      intro m _
      rw [hcast m, map_mul]
      ring
    change (∑ m ∈ Aₜ, f ((t : ℤ) * m) * χ.primitiveCharacter (((t : ℤ) * m : ℤ) : ZMod χ.conductor)) = _
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hfin : (∑ m ∈ Aₜ, f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor)) =
        ∑' m : ℤ, f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor) := by
      refine (tsum_eq_sum (s := Aₜ) (fun m hm => ?_)).symm
      have hnot : (t : ℤ) * m ∉ hf.toFinset.filter (fun n : ℤ => t ∣ n.natAbs) := by
        intro h
        apply hm
        show m ∈ A'.image (fun n : ℤ => n / (t : ℤ))
        refine Finset.mem_image.mpr ⟨(t : ℤ) * m, h, ?_⟩
        have hd : (t : ℤ) ∣ ((t : ℤ) * m) := dvd_mul_right _ _
        exact mul_left_cancel₀ ht0' (Int.mul_ediv_cancel' hd)
      have hnotA : (t : ℤ) * m ∉ hf.toFinset := fun h =>
        hnot (Finset.mem_filter.mpr ⟨h, Int.natCast_dvd.mp (dvd_mul_right (t : ℤ) m)⟩)
      rw [hfz _ hnotA]
      simp
    rw [hfin]
  -- the double sum, then the triangle inequality
  have htpos : ∀ t ∈ N.divisors, 0 < t := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exact absurd (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp ht).1) hNpos.ne'
    · exact h
  calc
    ‖∑' n : ℤ, f n * χ (n : ZMod q)‖ =
        ‖∑ t ∈ N.divisors, χ.primitiveCharacter ((t : ZMod χ.conductor)) *
          (∑' m : ℤ, f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor)) *
          (ArithmeticFunction.moebius t : ℂ)‖ := by
      congr 1
      rw [htsum]
      have hexpand : ∀ n ∈ hf.toFinset,
          f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
            (if Nat.Coprime n.natAbs N then (1 : ℂ) else 0) =
          ∑ t ∈ N.divisors.filter (fun t => t ∣ n.natAbs),
            f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
              (ArithmeticFunction.moebius t : ℂ) := by
        intro n hn
        rw [hδN n, Finset.mul_sum]
      rw [Finset.sum_congr rfl hexpand]
      have hswap : (∑ n ∈ hf.toFinset,
          ∑ t ∈ N.divisors.filter (fun t => t ∣ n.natAbs),
            f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
              (ArithmeticFunction.moebius t : ℂ)) =
        ∑ t ∈ N.divisors,
          ∑ n ∈ hf.toFinset.filter (fun n => t ∣ n.natAbs),
            f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
              (ArithmeticFunction.moebius t : ℂ) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_mul, hkey t ht]
    _ ≤ ∑ t ∈ N.divisors, D * Real.sqrt (χ.conductor : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [norm_mul, norm_mul]
      have hS := hprim t (htpos t ht)
      have h1 : ‖χ.primitiveCharacter ((t : ZMod χ.conductor))‖ ≤ 1 :=
        χ.primitiveCharacter.norm_le_one _
      have h2 : ‖(ArithmeticFunction.moebius t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      calc
        ‖χ.primitiveCharacter ((t : ZMod χ.conductor))‖ *
            ‖∑' m : ℤ, f ((t : ℤ) * m) * χ.primitiveCharacter (m : ZMod χ.conductor)‖ *
            ‖(ArithmeticFunction.moebius t : ℂ)‖ ≤
            ‖χ.primitiveCharacter ((t : ZMod χ.conductor))‖ *
              (D * Real.sqrt (χ.conductor : ℝ)) * ‖(ArithmeticFunction.moebius t : ℂ)‖ := by
              gcongr
        _ ≤ 1 * (D * Real.sqrt (χ.conductor : ℝ)) * 1 := by gcongr
        _ = D * Real.sqrt (χ.conductor : ℝ) := by ring
    _ = (N.divisors.card : ℝ) * (D * Real.sqrt (χ.conductor : ℝ)) := by
      simp
    _ ≤ 2 * Real.sqrt (N : ℝ) * (D * Real.sqrt (χ.conductor : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact card_divisors_le_two_sqrt_q3v3p2 N hNpos
    _ ≤ 2 * D * Real.sqrt (q : ℝ) := by
      have hcd : Nat.Coprime χ.conductor N :=
        Nat.Coprime.prod_right (fun p hp =>
          Nat.coprime_comm.mpr ((Nat.Prime.coprime_iff_not_dvd
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).mpr
            (Finset.mem_filter.mp hp).2))
      have hqd : (q / χ.conductor : ℕ) * χ.conductor = q := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_cancel' hd₀q
      have hprod : (q / χ.conductor : ℕ) * χ.conductor = q :=
        (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' hd₀q)
      have hd : N ∣ χ.conductor * (q / χ.conductor) := by
        rw [Nat.mul_div_cancel' hd₀q]
        exact hNdvd
      have hNqd : N ∣ q / χ.conductor :=
        Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mpr hcd) hd
      have hqdiv : 0 < q / χ.conductor :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hd₀q) (Nat.pos_of_ne_zero hd₀0)
      have hNle : N ≤ q / χ.conductor := Nat.le_of_dvd hqdiv hNqd
      have hs : Real.sqrt (N : ℝ) * Real.sqrt (χ.conductor : ℝ) ≤ Real.sqrt (q : ℝ) := by
        calc
          Real.sqrt (N : ℝ) * Real.sqrt (χ.conductor : ℝ) ≤
              Real.sqrt ((q / χ.conductor : ℕ) : ℝ) * Real.sqrt (χ.conductor : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt (by exact_mod_cast hNle)
          _ = Real.sqrt (((q / χ.conductor : ℕ) : ℝ) * (χ.conductor : ℝ)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          _ = Real.sqrt (q : ℝ) := by
            congr 1
            calc
              ((q / χ.conductor : ℕ) : ℝ) * (χ.conductor : ℝ) =
                  ((χ.conductor * (q / χ.conductor) : ℕ) : ℝ) := by
                push_cast [Nat.cast_mul]
                ring
              _ = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd₀q
      have hmain : 2 * Real.sqrt (N : ℝ) * (D * Real.sqrt (χ.conductor : ℝ)) ≤
          (2 * D) * Real.sqrt (q : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * D by positivity)
        nlinarith
      exact hmain

/-- LEAF. MEDIUM. BHP page 12 and Montgomery page 64 Lemma 8.1.
Apply finite weighted Halasz on the support of the smooth weight. Extend
the polynomial coefficients by zero outside their original support. In a unit
window, equal characters on two samples force the samples to coincide.
CONDITIONAL on the supplied smooth mass and off-diagonal bounds. -/
theorem leaf_window_gram {q : ℕ} [NeZero q] (S : Finset (ℝ × DirichletCharacter ℂ q))
    (a : ℕ → ℂ) {c1 c2 F V M : ℝ}
    (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 2 ≤ F) (hV : 0 < V)
    (hS : Thm4.WellSpaced S)
    (hlarge : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖)
    (hdiam : ∀ p ∈ S, ∀ r ∈ S, |p.1 - r.1| < 1)
    (hfinite : (Function.support (fun n : ℤ => max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2))))).Finite)
    (hmajor : ∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F →
      1 ≤ max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
        ((2 * c2 - (n : ℝ) / F) / c2))))
    (hmass : (∑' n : ℤ, max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2)))) ≤ M * F)
    (hoff : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, |u| ≤ 1 →
      ‖∑' n : ℤ,
        (let m := (1 : ℤ) * n
         ((max 0 (min 1 (min (((m : ℝ) / F - c1 / 2) / (c1 / 2))
           ((2 * c2 - (m : ℝ) / F) / c2))) : ℝ) : ℂ) *
           Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)) *
        χ (n : ZMod q)‖ ≤ M * Real.sqrt (q : ℝ)) :
    (S.card : ℝ) ^ 2 * V ^ 2 ≤ MeanSquareC165.energy a c1 c2 F *
      ((S.card : ℝ) * (M * F) + (S.card : ℝ) ^ 2 * (M * Real.sqrt (q : ℝ))) := by
  classical
  let w : ℤ → ℝ := fun n => max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
      ((2 * c2 - (n : ℝ) / F) / c2)))
  let φ : ℝ → ℕ → ℤ → ℂ := fun u e n => let m := (e : ℤ) * n
      (w m : ℂ) * Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)
  have hfinite' : (Function.support w).Finite := hfinite
  have hmajor' : ∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F → 1 ≤ w n := hmajor
  have hmass' : (∑' n : ℤ, w n) ≤ M * F := hmass
  have hoff' : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, |u| ≤ 1 →
      ‖∑' n : ℤ, φ u 1 n * χ (n : ZMod q)‖ ≤ M * Real.sqrt (q : ℝ) := hoff
  let J := hfinite'.toFinset
  let A := (Finset.range (⌊c2 * F⌋₊ + 1)).filter
    (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let E := A.map (Nat.castEmbedding (R := ℤ))
  let b (n : ℤ) := max 1 (w n)
  let d (n : ℤ) := Real.sqrt (w n / b n)
  let α (n : ℤ) : ℂ := if n ∈ E then a n.toNat / (n.toNat : ℂ) ^ (1 / 2 : ℂ) else 0
  let phase (t : ℝ) (n : ℤ) := Complex.exp (-((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  let f (p : ℝ × DirichletCharacter ℂ q) (n : ℤ) :=
    (d n : ℂ) * (p.2 (n : ZMod q) * phase p.1 n)
  have hw (n : ℤ) : 0 ≤ w n := le_max_left _ _
  have hb (n : ℤ) : 1 ≤ b n := le_max_left _ _
  have hA {n : ℕ} (hn : n ∈ A) : 0 < (n : ℝ) ∧ 1 ≤ w (n : ℤ) := by
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
    exact ⟨(mul_pos hc1 (by linarith)).trans hlo,
      hmajor' n (by exact_mod_cast hlo) (by exact_mod_cast hhi)⟩
  have hsub : E ⊆ J := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    apply hfinite'.mem_toFinset.mpr
    exact ne_of_gt (zero_lt_one.trans_le (hA hm).2)
  have hmem {n : ℕ} (hn : n ∈ A) : (n : ℤ) ∈ E :=
    Finset.mem_map.mpr ⟨n, hn, rfl⟩
  have hd {n : ℕ} (hn : n ∈ A) : d (n : ℤ) = 1 := by
    have hw1 := (hA hn).2
    have hw0 : w (n : ℤ) ≠ 0 := (zero_lt_one.trans_le hw1).ne'
    dsimp only [d, b]
    rw [max_eq_right hw1, div_self hw0, Real.sqrt_one]
  have hpoly (p : ℝ × DirichletCharacter ℂ q) :
      (∑ n : J, α n * f p n) = Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1) := by
    rw [Finset.sum_coe_sort J (fun n : ℤ => α n * f p n), ← Finset.sum_subset hsub
      (by intro n _ hn; simp [α, hn])]
    change (∑ n ∈ A.map (Nat.castEmbedding (R := ℤ)), α n * f p n) = _
    rw [Finset.sum_map]
    unfold Thm4.dirPoly
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Nat.castEmbedding_apply, α, hmem hn, ↓reduceIte, Int.toNat_natCast, f, hd hn,
      Complex.ofReal_one, one_mul, phase, Int.cast_natCast, ← mul_assoc]
    exact Decomp513a.critical_line_term n (hA hn).1 (a n) (p.2 (n : ZMod q)) p.1
  have henergy : (∑ n : J, ‖α n‖ ^ 2) = MeanSquareC165.energy a c1 c2 F := by
    rw [Finset.sum_coe_sort J (fun n : ℤ => ‖α n‖ ^ 2), ← Finset.sum_subset hsub
      (by intro n _ hn; simp [α, hn])]
    change (∑ n ∈ A.map (Nat.castEmbedding (R := ℤ)), ‖α n‖ ^ 2) = _
    rw [Finset.sum_map]
    unfold MeanSquareC165.energy
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Nat.castEmbedding_apply, α, hmem hn, ↓reduceIte, Int.toNat_natCast]
    exact Decomp513a.critical_line_coefficient_norm_sq n (hA hn).1 (a n)
  have hphase (p r : ℝ) (n : ℤ) : conj (phase p n) * phase r n = phase (r - p) n := by
    simp only [phase, ← Complex.exp_conj, map_neg, map_mul, conj_ofReal, conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hweight (n : ℤ) : (b n : ℂ) * (d n : ℂ) ^ 2 = (w n : ℂ) := by
    have hb0 : 0 < b n := zero_lt_one.trans_le (hb n)
    exact_mod_cast (show b n * d n ^ 2 = w n by
      rw [show d n ^ 2 = w n / b n from Real.sq_sqrt (div_nonneg (hw n) hb0.le)]
      field_simp)

  let kernel (p r : ℝ × DirichletCharacter ℂ q) (n : ℤ) :=
    φ (r.1 - p.1) 1 n * (p.2⁻¹ * r.2) (n : ZMod q)
  have hwzero {n : ℤ} (hn : n ∉ J) : w n = 0 := by
    simpa only [J, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  have hfinite_sum (p r : ℝ × DirichletCharacter ℂ q) :
      (∑' n, kernel p r n) = ∑ n ∈ J, kernel p r n := by
    refine tsum_eq_sum ?_
    intro n hn
    have hz : w n = 0 := hwzero hn
    simp [kernel, φ, hz]
  have hentry (p r : ℝ × DirichletCharacter ℂ q) (n : ℤ) :
      (b n : ℂ) * conj (f p n) * f r n = kernel p r n := by
    have hchar : conj (p.2 (n : ZMod q)) = p.2⁻¹ (n : ZMod q) := MulChar.star_apply' _ _
    calc
      _ = (b n : ℂ) * (d n : ℂ) ^ 2 * (p.2⁻¹ (n : ZMod q) * r.2 (n : ZMod q)) *
          (conj (phase p.1 n) * phase r.1 n) := by
        simp only [f, map_mul, conj_ofReal, hchar]
        ring
      _ = _ := by
        rw [hweight, hphase]
        simp only [kernel, φ, w, Nat.cast_one, one_mul, MulChar.mul_apply, phase]
        ring
  have hgram (p r : ℝ × DirichletCharacter ℂ q) :
      (∑ n : J, (b n : ℂ) * conj (f p n) * f r n) = ∑' n, kernel p r n := by
    simp only [hentry, Finset.sum_coe_sort, hfinite_sum]
  have hDiag (p : ℝ × DirichletCharacter ℂ q) : ‖∑' n, kernel p p n‖ ≤ M * F := by
    have hphase_norm (u : ℝ) (n : ℤ) : ‖phase u n‖ = 1 := by
      dsimp [phase]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have hwphase (u : ℝ) (n : ℤ) :
        φ u 1 n = (w n : ℂ) * phase u n := by
      simp [φ, w, phase]
    rw [hfinite_sum]
    calc
      _ ≤ ∑ n ∈ J, ‖kernel p p n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ J, w n := by
        apply Finset.sum_le_sum
        intro n _
        simp only [kernel, hwphase, norm_mul, hphase_norm, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hw n)]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one (p.2⁻¹ * p.2) (n : ZMod q)) (hw n)
      _ = ∑' n, w n := (tsum_eq_sum fun n hn => hwzero hn).symm
      _ ≤ _ := hmass'
  have hOff (p r : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) :
      ‖∑' n, kernel p r n‖ ≤ M * Real.sqrt (q : ℝ) := by
    have hdistinct : p.2 ≠ r.2 := fun he => (not_lt_of_ge (hS p hp r hr hne he)) (hdiam p hp r hr)
    have hχ : p.2⁻¹ * r.2 ≠ 1 := by
      intro he
      have h := congrArg (fun ψ : DirichletCharacter ℂ q => p.2 * ψ) he
      exact hdistinct (by simpa [← mul_assoc] using h.symm)
    exact hoff' _ hχ _ (hdiam r hr p hp).le
  have hM : 0 ≤ M := by
    have hmf := (tsum_nonneg hw).trans hmass'
    exact nonneg_of_mul_nonneg_left hmf (by linarith)
  have hrow (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) :
      (∑ r ∈ S, ‖∑' n, kernel p r n‖) ≤ M * F + (S.card : ℝ) * (M * Real.sqrt (q : ℝ)) := by
    calc
      _ ≤ ∑ r ∈ S, ((if r = p then M * F else 0) + M * Real.sqrt (q : ℝ)) := by
        apply Finset.sum_le_sum
        intro r hr
        by_cases he : r = p
        · subst r
          simp only [↓reduceIte]
          exact (hDiag p).trans (le_add_of_nonneg_right (by positivity))
        · simpa [he] using hOff p r hp hr (Ne.symm he)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hp]
  have h := Decomp492b.weighted_halasz S (fun n : J => α n)
    (fun p (n : J) => f p n) (fun n : J => b n) (fun n => hb n) hV.le
    (by simpa only [hpoly] using hlarge)
  simp only [henergy, hgram] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · calc
      _ ≤ ∑ p ∈ S, (M * F + (S.card : ℝ) * (M * Real.sqrt (q : ℝ))) :=
        Finset.sum_le_sum hrow
      _ = _ := by simp; ring
  · exact Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- BHP page 11 display 3.4, auxiliary obstruction. The upper amplitude
inequality alone does not absorb the printed first term at its log scale. -/
theorem printed_first_term_absorption_false (C : ℝ) :
    ∃ L V : ℝ, 1 ≤ L ∧ 0 < V ∧ V ^ 4 < 8 * L ^ 2 ∧
      C * (L ^ 2 / V ^ 6) < L ^ 2 / V ^ 2 := by
  let L := |C| + 2
  let V := Real.sqrt L
  have hL : 0 < L := by dsimp [L]; positivity
  have hV : 0 < V := Real.sqrt_pos.mpr hL
  have hV2 : V ^ 2 = L := Real.sq_sqrt hL.le
  have hV4 : V ^ 4 = L ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hV2]
  refine ⟨L, V, by dsimp [L]; linarith [abs_nonneg C], hV, ?_, ?_⟩
  · rw [hV4]
    nlinarith [sq_pos_of_pos hL]
  · have hC : C < L ^ 2 := by
      dsimp [L]
      nlinarith [abs_nonneg C, le_abs_self C, sq_nonneg |C|]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (pow_pos hV 6)).2
    calc
      C * L ^ 2 < L ^ 2 * L ^ 2 := mul_lt_mul_of_pos_right hC (sq_pos_of_pos hL)
      _ = L ^ 2 / V ^ 2 * V ^ 6 := by rw [← hV4]; field_simp [hV.ne']

/-- CONDITIONAL on the open recentering, weight, variation, Fourier mass and conductor
leaves and on the cited bounded-height form of display 3.4. The two branches use the published
count below the conductor threshold and smooth completion above it. -/
theorem unit_window_hybrid_count_split :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∀ p ∈ S, ∀ r ∈ S, |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * K ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  intro B c1 c2 K hc1 hc2 hK
  obtain ⟨C, hC, hcited⟩ := leaf_bounded_height_count B c1 c2 hc1 hc2
  obtain ⟨D, hD, hvariation⟩ := leaf_sampled_variation hc1 hc2
  obtain ⟨J, hJ, hfourier⟩ := leaf_discrete_fourier_mass
  have hc2pos : 0 < c2 := hc1.trans hc2
  let M := 2 * c2 + 1 + 2 * (J * D)
  have hM : 0 < M := by dsimp [M]; positivity
  let Cfinal := 16 * M * K ^ 2 + C * (16 * M ^ 2 + 1)
  have hfinal : 0 < Cfinal := by dsimp [Cfinal]; positivity
  refine ⟨Cfinal, hfinal, ?_⟩
  intro x F T V q S a ha hx hF hFx _hT _hTx hq hqx hV hs _ht hv hdiam _hFq _hscale _hpow _hlo hhi
  let G := MeanSquareC165.energy a c1 c2 F
  let L := Real.log x
  let W := G ^ 3 * F * (q : ℝ) / V ^ 6
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hF0 : 0 < F := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let : NeZero q := ⟨by omega⟩
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have habsorb {A : ℝ} (hA : V ^ 4 ≤ A * G ^ 2 * (q : ℝ)) :
      G * F / V ^ 2 ≤ A * W := by
    change G * F / V ^ 2 ≤ A * (G ^ 3 * F * (q : ℝ) / V ^ 6)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hV 6)).2
    calc
      G * F / V ^ 2 * V ^ 6 = G * F * V ^ 4 := by field_simp [hV.ne']
      _ ≤ G * F * (A * G ^ 2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by ring
  change (S.card : ℝ) ≤ Cfinal * L ^ 2 * W
  by_cases hthreshold : 4 * M * G * Real.sqrt (q : ℝ) ≤ V ^ 2
  · let w : ℤ → ℝ := fun n => max 0 (min 1 (min (((n : ℝ) / F - c1 / 2) / (c1 / 2))
        ((2 * c2 - (n : ℝ) / F) / c2)))
    let φ : ℝ → ℕ → ℤ → ℂ := fun u e n => let m := (e : ℤ) * n
        (w m : ℂ) * Complex.exp (-((Real.log (m : ℝ) * u : ℝ) : ℂ) * Complex.I)
    obtain ⟨hfinite, hmajor, hmass⟩ := leaf_window_weight hc1 hc2 hF
    have hfinite_w : (Function.support w).Finite := hfinite
    have hmajor_w : ∀ n : ℤ, c1 * F < n → (n : ℝ) < c2 * F → 1 ≤ w n := hmajor
    have hmass_w : (∑' n : ℤ, w n) ≤ (2 * c2 + 1) * F := hmass
    have hcompletion (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (u : ℝ) (hu : |u| ≤ 1) :
        ‖∑' n : ℤ, φ u 1 n * χ (n : ZMod q)‖ ≤
          M * Real.sqrt (q : ℝ) := by
      obtain ⟨hf, _, _⟩ := hvariation F u 1 hF hu (by omega)
      refine (leaf_conductor_completion (f := φ u 1) χ hne hf (show 0 ≤ J * D by positivity) ?_).trans ?_
      · intro d _ _ ψ hp hne' e he
        let f := φ u e
        have he0 : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
        have hd0 : 0 < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
        obtain ⟨hf', hmass', hdiff⟩ := hvariation F u e hF hu he
        have hphase (n : ℤ) : φ u 1 ((e : ℤ) * n) = f n := by
          simp [φ, f]
        simp only [hphase]
        refine (leaf_primitive_completion ψ hp hne' f hf').trans ?_
        refine (div_le_div_of_nonneg_right
          (hfourier d f D (F / (e : ℝ)) hD.le (div_pos hF0 he0) hf' hmass' hdiff)
          (Real.sqrt_nonneg _)).trans_eq ?_
        apply (div_eq_iff (Real.sqrt_pos.mpr hd0).ne').mpr
        calc
          J * D * (d : ℝ) = J * D * (Real.sqrt (d : ℝ)) ^ 2 := by rw [Real.sq_sqrt hd0.le]
          _ = _ := by ring
      · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        dsimp [M]
        linarith
    have hmass' : (∑' n : ℤ, w n) ≤ M * F := by
      refine hmass_w.trans (mul_le_mul_of_nonneg_right ?_ hF0.le)
      dsimp [M]
      linarith [mul_nonneg hJ.le hD.le]
    have hgram := leaf_window_gram S a hc1 hc2 hF hV hs hv hdiam hfinite_w hmajor_w hmass' hcompletion
    have hshrink : G * (M * Real.sqrt (q : ℝ)) ≤ V ^ 2 / 2 := by
      have hnonneg : 0 ≤ M * G * Real.sqrt (q : ℝ) := by positivity
      nlinarith only [hthreshold, hnonneg]
    have hcount := Decomp492b.count_le_of_quadratic_bound (Nat.cast_nonneg S.card) hV
      (show 0 ≤ G * (M * F) by positivity) hgram hshrink
    have hhi' : V ^ 4 ≤ (8 * K ^ 2 * L ^ 2) * G ^ 2 * (q : ℝ) := by
      have h := hhi.le
      convert h using 1
      ring
    calc
      (S.card : ℝ) ≤ 2 * G * (M * F) / V ^ 2 := hcount
      _ = (2 * M) * (G * F / V ^ 2) := by ring
      _ ≤ (2 * M) * ((8 * K ^ 2 * L ^ 2) * W) :=
        mul_le_mul_of_nonneg_left (habsorb hhi') (by positivity)
      _ = (16 * M * K ^ 2) * L ^ 2 * W := by ring
      _ ≤ Cfinal * L ^ 2 * W := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hW
        dsimp [Cfinal]
        exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨b, U, hnorm, hcard, hU, hheights, hlarge⟩ :=
      leaf_recenter S a (mul_pos hc1 hF0) hs hv hdiam
    have hb : Thm4.CoeffBound b B := fun n => (hnorm n).le.trans (ha n)
    have henergy : MeanSquareC165.energy b c1 c2 F = G := by
      simp only [G, MeanSquareC165.energy, hnorm]
    have hcount := hcited x F V q U b hb hx hF hFx hq hqx hV hU hheights hlarge
    rw [hcard, henergy] at hcount
    have hupper : V ^ 4 ≤ (16 * M ^ 2) * G ^ 2 * (q : ℝ) := by
      have hpos : 0 ≤ 4 * M * G * Real.sqrt (q : ℝ) := by positivity
      calc
        V ^ 4 = (V ^ 2) ^ 2 := by ring
        _ ≤ (4 * M * G * Real.sqrt (q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg V) (le_of_not_ge hthreshold) 2
        _ = (16 * M ^ 2) * G ^ 2 * (q : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hq0.le]
          ring
    calc
      (S.card : ℝ) ≤ C * L ^ 2 * (G * F / V ^ 2 + W) := hcount
      _ ≤ C * L ^ 2 * ((16 * M ^ 2) * W + W) :=
        mul_le_mul_of_nonneg_left (add_le_add (habsorb hupper) le_rfl) (by positivity)
      _ = (C * (16 * M ^ 2 + 1)) * L ^ 2 * W := by ring
      _ ≤ Cfinal * L ^ 2 * W := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg L)) hW
        dsimp [Cfinal]
        linarith [show 0 ≤ 16 * M * K ^ 2 by positivity]

end LeanLab.BHP1997.UnitWindow918

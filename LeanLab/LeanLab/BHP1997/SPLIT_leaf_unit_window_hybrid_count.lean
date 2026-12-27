/-
P0069 pages 11 and 12, display 3.4. CODEX task918.
Recenter the window for the published bounded-height count. At the upper
amplitude scale, complete a smooth character sum before using Halasz.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp492b
import LeanLab.BHP1997.CriticalLine605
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

/-- LEAF. MEDIUM. CITED. P0069 page 11 Lemma 1 display 3.4 at bounded height.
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
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) / V ^ 6) := by
  sorry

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
  sorry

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
  sorry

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

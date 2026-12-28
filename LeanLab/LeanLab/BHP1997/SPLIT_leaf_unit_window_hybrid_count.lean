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

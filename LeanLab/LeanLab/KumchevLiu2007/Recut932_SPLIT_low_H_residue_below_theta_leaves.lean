import LeanLab.KumchevLiu2007.Kernel634Base
import LeanLab.KumchevLiu2007.Decomp506a
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
P0088 pages 7 and 8 displays 29 and 32, with the support from page 8
display 34. Expand the projected prime sum at translated integer
frequencies. Bound the diagonal by Parseval and count the fibers of
the translation. Keep the signed correlation of distinct roots in
each of the prime and nonprime parts of the rough support.

The correlation hypotheses concern the shorter range, which is outside
the verification of A2.3 on page 15. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Recut932

open MeasureTheory Real Task556a Task556d
open scoped BigOperators Classical
noncomputable section

/-- P0088 page 8 display 34. The square roots retained by the rough cutoff. -/
def roughRoots (Y P : ℝ) : Finset ℕ :=
  (squareWindow Y).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m →
    Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ (p : ℝ))

/-- P0088 pages 7 and 8 displays 29 and 32. The minor projection of the
prime sum at a signed integer index. -/
def primeMinor (X Y H P : ℝ) (k : ℤ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
    fourier (-k) (α : AddCircle (1 : ℝ)) * primeSum X Y α

/-- P0088 page 8 display 32 expanded in the square root variable. The signed
off diagonal sums the real parts of the ordered distinct-root products. -/
def offDiagonal (s roots : Finset ℕ) (c : ℕ → ℕ → ℂ) : ℝ :=
  ∑ n ∈ s, ∑ m ∈ roots, ∑ r ∈ roots.erase m,
    (c n m * (starRingEnd ℂ) (c n r)).re


/-- LEAF: P0088 page 8 display 32. EASY. Translate the Fourier index of the
prime minor projection by each retained square. -/
theorem minorCoefficient_eq_shifted_prime_sum (X Y H P : ℝ) (n : ℕ) :
    minorCoefficient X Y H P n =
      ∑ m ∈ roughRoots Y P, primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2) := by
  classical
  unfold minorCoefficient primeMinor
  have hprime : Continuous (primeSum X Y) := by
    unfold primeSum
    exact continuous_finsetSum _ fun m _ =>
      (fourier (m : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)
  have hterms (m : ℕ) : IntegrableOn
      (fun α : ℝ => fourier (-((n : ℤ) - (m : ℤ)^2)) (α : AddCircle (1 : ℝ)) *
        primeSum X Y α) (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ) :=
    (((fourier _).continuous.comp (AddCircle.continuous_mk' 1)).mul hprime
      |>.integrableOn_Ioc (μ := volume) (a := 0) (b := 1)).mono_set Set.inter_subset_left
  rw [← integral_finsetSum _ (fun m _ => hterms m)]
  congr 1
  funext α
  rw [representationPolynomial_eq_prime_mul_rough, roughSum_eq_filtered_sum]
  change fourier (-(n : ℤ)) _ * (primeSum X Y α *
    ∑ m ∈ roughRoots Y P, fourier ((m ^ 2 : ℕ) : ℤ) _) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [show -((n : ℤ) - (m : ℤ)^2) = -(n : ℤ) + (m : ℤ)^2 by ring, fourier_add]
  ring

/-- LEAF: P0088 page 7 display 29 before taking absolute values. EASY.
The squared sum has a diagonal and a signed off diagonal. -/
theorem mean_square_eq_diagonal_add_offDiagonal (s roots : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    (∑ n ∈ s, ‖∑ m ∈ roots, c n m‖ ^ 2) =
      (∑ n ∈ s, ∑ m ∈ roots, ‖c n m‖ ^ 2) + offDiagonal s roots c := by
  classical
  unfold offDiagonal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ = ((∑ m ∈ roots, c n m) *
        (starRingEnd ℂ) (∑ m ∈ roots, c n m)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = ∑ m ∈ roots, ∑ r ∈ roots, (c n m * (starRingEnd ℂ) (c n r)).re := by
      simp only [map_sum, Finset.sum_mul_sum, Complex.re_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_erase_add roots (fun r => (c n m * (starRingEnd ℂ) (c n r)).re) hm,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, add_comm]

/-- P0088 page 5 display 17 and page 8 display 32. Projection onto the minor
arcs preserves the prime Parseval upper bound for every finite set of modes. -/
theorem primeMinor_bessel {X Y : ℝ} (H P : ℝ) (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y)
    (indices : Finset ℤ) :
    (∑ k ∈ indices, ‖primeMinor X Y H P k‖ ^ 2) ≤ 2 * Y := by
  let minor := (majorArcs H P)ᶜ
  let f := minor.indicator (primeSum X Y)
  have hm : MeasurableSet minor := (measurableSet_majorArcs H P).compl
  have hprime : Continuous (primeSum X Y) := by
    unfold primeSum
    exact continuous_finsetSum _ fun m _ =>
      (fourier (m : ℤ)).continuous.comp (AddCircle.continuous_mk' 1)
  have hf : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine MemLp.indicator hm.nullMeasurableSet ?_
    refine MemLp.of_bound hprime.aestronglyMeasurable (primeWindow X Y).card ?_
    exact Filter.Eventually.of_forall (primeSum_norm_le_card X Y)
  have hcoef (k : ℤ) : fourierCoeffOn zero_lt_one f k = primeMinor X Y H P k := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul, f]
    let mode : ℝ → ℂ := fun α => fourier (-k) (α : AddCircle (1 : ℝ)) * primeSum X Y α
    calc
      _ = ∫ α in Set.Ioc (0 : ℝ) 1, minor.indicator mode α := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun α => ?_
        by_cases hα : α ∈ minor <;> simp [mode, hα]
      _ = _ := by
        rw [integral_indicator hm, Measure.restrict_restrict hm, Set.inter_comm]
        rfl
  have hsum := hasSum_sq_fourierCoeffOn zero_lt_one hf
  simp only [hcoef, sub_zero, inv_one, one_smul] at hsum
  refine (sum_le_hasSum indices (fun _ _ => sq_nonneg _) hsum).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hpoint (α : ℝ) : ‖f α‖ ^ 2 ≤ ‖primeSum X Y α‖ ^ 2 := by
    by_cases hα : α ∈ minor
    · simp [f, hα]
    · simp [f, hα]
  have hprimeInt : IntegrableOn (fun α : ℝ => ‖primeSum X Y α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) :=
    (hprime.norm.pow 2).integrableOn_Ioc
  have hnorm : IntegrableOn (fun α : ℝ => ‖f α‖ ^ 2) (Set.Ioc (0 : ℝ) 1) := by
    have heq : (fun α : ℝ => ‖f α‖ ^ 2) =
        minor.indicator (fun α : ℝ => ‖primeSum X Y α‖ ^ 2) := by
      funext α
      by_cases hα : α ∈ minor <;> simp [f, hα]
    rw [heq]
    exact hprimeInt.indicator hm
  calc
    _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1, ‖primeSum X Y α‖ ^ 2 :=
      integral_mono hnorm hprimeInt hpoint
    _ ≤ 2 * Y := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact primeSum_parseval_le hXY hY

/-- LEAF: P0088 page 8 display 32. EASY. A fixed translated Fourier index
has at most one plus the square root of the output interval length preimages. -/
theorem shifted_square_fiber_card (X H : ℝ) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (roots : Finset ℕ) (k : ℤ) :
    (((intervalNumbers X H ×ˢ roots).filter
      (fun v : ℕ × ℕ => (v.1 : ℤ) - (v.2 : ℤ)^2 = k)).card : ℝ) ≤
      Real.sqrt H + 1 := by
  classical
  let fiber := (intervalNumbers X H ×ˢ roots).filter
    (fun v : ℕ × ℕ => (v.1 : ℤ) - (v.2 : ℤ)^2 = k)
  change (fiber.card : ℝ) ≤ Real.sqrt H + 1
  by_cases hf : fiber.Nonempty
  · let first := (fiber.image Prod.snd).min' (hf.image _)
    have hfirst : first ∈ fiber.image Prod.snd := Finset.min'_mem _ _
    obtain ⟨v₀, hv₀, hv₀first⟩ := Finset.mem_image.mp hfirst
    have hbounds (v : ℕ × ℕ) (hv : v ∈ fiber) : X < (v.1 : ℝ) ∧
        (v.1 : ℝ) ≤ X + H ∧ (v.1 : ℝ) - (v.2 : ℝ)^2 = (k : ℝ) := by
      have ⟨hprod, hshift⟩ := Finset.mem_filter.mp hv
      have hn := (Finset.mem_product.mp hprod).1
      have hn' := Finset.mem_filter.mp hn
      have hfloor : v.1 ≤ ⌊X + H⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hn'.1)
      exact ⟨hn'.2, (by exact_mod_cast hfloor : (v.1 : ℝ) ≤ ⌊X + H⌋₊).trans
        (Nat.floor_le (add_nonneg hX hH)), by exact_mod_cast hshift⟩
    have hb₀ := hbounds v₀ hv₀
    have hcard : fiber.card ≤ (Finset.Icc first (first + ⌊Real.sqrt H⌋₊)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro v hv
        have hmin : first ≤ v.2 :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hv)
        have hb := hbounds v hv
        have hv₀first' : (v₀.2 : ℝ) = (first : ℝ) := by exact_mod_cast hv₀first
        have hd : 0 ≤ (v.2 : ℝ) - first := sub_nonneg.mpr (by exact_mod_cast hmin)
        have hsq : ((v.2 : ℝ) - first)^2 ≤ H := by
          have hp : 0 ≤ (first : ℝ) * ((v.2 : ℝ) - first) := mul_nonneg (by positivity) hd
          rw [hv₀first'] at hb₀
          nlinarith [hb.2.1, hb.2.2, hb₀.1, hb₀.2.2]
        have hle : (v.2 : ℝ) - first ≤ Real.sqrt H := (Real.le_sqrt hd hH).mpr hsq
        have hfloor : v.2 - first ≤ ⌊Real.sqrt H⌋₊ :=
          Nat.le_floor (by rwa [Nat.cast_sub hmin])
        exact Finset.mem_Icc.mpr ⟨hmin, by omega⟩
      · intro v hv w hw hvw
        have hv' := (Finset.mem_filter.mp hv).2
        have hw' := (Finset.mem_filter.mp hw).2
        apply Prod.ext
        · change v.2 = w.2 at hvw
          rw [hvw] at hv'
          omega
        · exact hvw
    rw [Nat.card_Icc, show first + ⌊Real.sqrt H⌋₊ + 1 - first =
      ⌊Real.sqrt H⌋₊ + 1 by omega] at hcard
    have hcast : (fiber.card : ℝ) ≤ (⌊Real.sqrt H⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith [Nat.floor_le (Real.sqrt_nonneg H)]
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty, Nat.cast_zero]
    positivity

/-- LEAF: P0088 pages 5 and 8 displays 17 and 32. MEDIUM. The diagonal of
the translated prime coefficients is at most twice the prime window length
times the multiplicity bound for a translated index. -/
theorem minor_diagonal_bound {X Y H : ℝ} (P : ℝ) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y) (roots : Finset ℕ) :
    (∑ n ∈ intervalNumbers X H, ∑ m ∈ roots,
      ‖primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2)‖ ^ 2) ≤
      (Real.sqrt H + 1) * (2 * Y) := by
  classical
  let pairs := intervalNumbers X H ×ˢ roots
  let shift (v : ℕ × ℕ) : ℤ := (v.1 : ℤ) - (v.2 : ℤ)^2
  let indices := pairs.image shift
  rw [← Finset.sum_product (intervalNumbers X H) roots
    (fun v : ℕ × ℕ => ‖primeMinor X Y H P (shift v)‖ ^ 2)]
  change (∑ v ∈ pairs, ‖primeMinor X Y H P (shift v)‖ ^ 2) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (t := indices) (g := shift)
    (fun v hv => Finset.mem_image_of_mem shift hv)
    (fun v => ‖primeMinor X Y H P (shift v)‖ ^ 2)]
  calc
    _ = ∑ k ∈ indices, ((pairs.filter (fun v => shift v = k)).card : ℝ) *
        ‖primeMinor X Y H P k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      trans ∑ v ∈ pairs.filter (fun v => shift v = k), ‖primeMinor X Y H P k‖ ^ 2
      · exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      · simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ indices, (Real.sqrt H + 1) * ‖primeMinor X Y H P k‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
        (shifted_square_fiber_card X H hX hH roots k) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (primeMinor_bessel H P hXY hY indices) (by positivity)

/-- LEAF: Kumchev and Liu, arXiv:0801.0130, page 8 displays 32 and 34 and
page 16 display 53. HARD. Bound the signed correlation of distinct prime roots
in the shorter residue. This estimate is OPEN. -/
theorem prime_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter Nat.Prime)
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: Kumchev and Liu, arXiv:0801.0130, page 8 displays 32 and 34 and
page 16 display 53. HARD. Bound the signed correlation of distinct nonprime roots
in the shorter residue. This estimate is OPEN. -/
theorem nonprime_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          offDiagonal (intervalNumbers X H)
            ((roughRoots (windowY X ε) (Real.log X ^ B)).filter (fun m => ¬m.Prime))
            (fun n m => primeMinor X (windowY X ε) H (Real.log X ^ B)
              ((n : ℤ) - (m : ℤ)^2)) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Exact type of the shorter-residue minor mean square. CONDITIONAL ON the
prime-root and nonprime-root signed correlations. -/
theorem leaf_low_H_residue_minor_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  classical
  obtain ⟨B₁, hB₁, prime⟩ := prime_root_correlation A hA
  obtain ⟨B₂, hB₂, nonprime⟩ := nonprime_root_correlation A hA
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨η₁, hη₁, C₁, X₁, hC₁, hX₁, prime⟩ :=
    prime B ((le_max_left _ _).trans hB) ε hεlo hεhi
  obtain ⟨η₂, hη₂, C₂, X₂, hC₂, hX₂, nonprime⟩ :=
    nonprime B ((le_max_right _ _).trans hB) ε hεlo hεhi
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (3 * A) (show (0 : ℝ) < 1 / 12 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, 4 + 2 * C₁ + 2 * C₂, max (max X₁ X₂) X₃,
    by positivity, hX₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hx₁ := ((le_max_left X₁ X₂).trans (le_max_left (max X₁ X₂) X₃)).trans hX
  have hx₂ := ((le_max_right X₁ X₂).trans (le_max_left (max X₁ X₂) X₃)).trans hX
  have hx₃ := (le_max_right (max X₁ X₂) X₃).trans hX
  have hXone : 1 ≤ X := by linarith [hX₁.trans hx₁]
  have hXpos : 0 < X := by linarith
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hYone : 1 ≤ Y := Real.one_le_rpow hXone (by linarith)
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXone (by linarith)
      _ = X := Real.rpow_one X
  have hHone : 1 ≤ H := (Real.one_le_rpow hXone (by linarith : 0 ≤ 1 - ε)).trans hlow.le
  have hHnonneg : 0 ≤ H := by linarith
  have hθ₁ : H < Y ^ (2 / 3 + η₁) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone (by linarith [min_le_left η₁ η₂]))
  have hθ₂ : H < Y ^ (2 / 3 + η₂) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hYone (by linarith [min_le_right η₁ η₂]))
  set s := intervalNumbers X H
  set roots := roughRoots Y P
  set c := fun (n m : ℕ) => primeMinor X Y H P ((n : ℤ) - (m : ℤ)^2)
  have hp : offDiagonal s (roots.filter Nat.Prime) c ≤
      C₁ * H * Y / Real.log X ^ (3 * A) := prime X H hx₁ hlow hHX hHY hH718 hshort hθ₁
  have hn : offDiagonal s (roots.filter (fun m => ¬m.Prime)) c ≤
      C₂ * H * Y / Real.log X ^ (3 * A) := nonprime X H hx₂ hlow hHX hHY hH718 hshort hθ₂
  have hroot : X ^ (1 / 12 : ℝ) ≤ Real.sqrt H := by
    rw [Real.sqrt_eq_rpow, show (1 / 12 : ℝ) = (1 / 6) * (1 / 2) by norm_num,
      Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le hXone (by linarith : (1 / 6 : ℝ) ≤ 1 - ε)).trans
        hlow.le) (by norm_num)
  have hL : 0 < Real.log X ^ (3 * A) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith [hX₁.trans hx₁])) _
  have hsave : 4 * Real.log X ^ (3 * A) ≤ Real.sqrt H := by
    have hh := hX₃ X hx₃
    simp only [Real.norm_eq_abs, abs_of_pos hL,
      abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hh
    linarith
  have hsize : (Real.sqrt H + 1) * (2 * Y) ≤ H * Y / Real.log X ^ (3 * A) := by
    have hsqrtone : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hHone
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (2 * Real.sqrt H) * (2 * Y) * Real.log X ^ (3 * A) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hL.le
      _ = (Real.sqrt H * Y) * (4 * Real.log X ^ (3 * A)) := by ring
      _ ≤ (Real.sqrt H * Y) * Real.sqrt H := by gcongr
      _ = _ := by rw [mul_right_comm, ← sq, Real.sq_sqrt hHnonneg]
  have hdiag (r : Finset ℕ) : (∑ n ∈ s, ∑ m ∈ r, ‖c n m‖ ^ 2) ≤
      H * Y / Real.log X ^ (3 * A) :=
    (minor_diagonal_bound P hXpos.le hHnonneg (sub_nonneg.mpr hYX) hYone r).trans hsize
  have hsplit (n : ℕ) : minorCoefficient X Y H P n =
      (∑ m ∈ roots.filter Nat.Prime, c n m) +
      ∑ m ∈ roots.filter (fun m => ¬m.Prime), c n m := by
    rw [minorCoefficient_eq_shifted_prime_sum]
    exact (Finset.sum_filter_add_sum_filter_not roots Nat.Prime (c n)).symm
  simp_rw [hsplit]
  calc
    _ ≤ _ := Task506aTask129b.mean_square_add s _ _
    _ ≤ 2 * (H * Y / Real.log X ^ (3 * A) + C₁ * H * Y / Real.log X ^ (3 * A)) +
        2 * (H * Y / Real.log X ^ (3 * A) + C₂ * H * Y / Real.log X ^ (3 * A)) := by
      rw [mean_square_eq_diagonal_add_offDiagonal s (roots.filter Nat.Prime) c,
        mean_square_eq_diagonal_add_offDiagonal s (roots.filter (fun m => ¬m.Prime)) c]
      linarith [hdiag (roots.filter Nat.Prime), hdiag (roots.filter (fun m => ¬m.Prime))]
    _ = _ := by ring

end
end LeanLab.KumchevLiu2007.Recut932

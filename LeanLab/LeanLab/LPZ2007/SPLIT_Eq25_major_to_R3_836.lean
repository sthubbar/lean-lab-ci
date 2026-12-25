import LeanLab.LPZ2007.Statements
import LeanLab.Zhan1991.WellKnownProof1122d
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.Perelli1996.Series320
import LeanLab.Perelli1996.TotientRatio320
import LeanLab.LPZ2007.Lemma62Port
import LeanLab.BhowmikGrimmelt2026.AqCRT443
import LeanLab.BhowmikGrimmelt2026.Decomp443a
import LeanLab.ExceptionalSet.Lu2010Induced
import LeanLab.LanguascoPintzZaccagnini2007.PintzResidues758
import LeanLab.LPZ2007.MinorBessel
import LeanLab.BhowmikGrimmelt2026.RoutePhase508
import LeanLab.BhowmikGrimmelt2026.RouteAbel508
import LeanLab.HeathBrown1985.DivisorEps
import LeanLab.PNTPort.BV.Helpers
import LeanLab.PNTPort.Gallagher.Basic
import LeanLab.LPZ2007.SPLIT_P08_eq25

/-!
P0045 pages 5 and 6 and Pintz 2018 sections 6 through 10.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory Real

/- Job P08. The definitions eq25PrimitivePrimeArc, eq25ArcIndices and
eq25ArcCell moved unchanged to SPLIT_P08_eq25.lean, which this file imports. -/

/-- Pintz 2018 pages 7 and 8, displays 2.1 to 2.3. One modulus in
the binary singular series. The inverse characters occur in the two
Gauss factors and the forward characters occur in the additive sum. -/
noncomputable def eq25CharacterTerm {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | q+1 =>
    if h : r ∣ q+1 ∧ s ∣ q+1 then
      let χq := DirichletCharacter.changeLevel h.1 χ
      let ψq := DirichletCharacter.changeLevel h.2 ψ
      gaussSum χq⁻¹ ZMod.stdAddChar * gaussSum ψq⁻¹ ZMod.stdAddChar / ((q+1).totient : ℂ)^2 *
        ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime (q+1)),
          χq (a : ZMod (q+1)) * ψq (a : ZMod (q+1)) * e (-((n:ℝ)*a/(q+1)))
    else 0

/-- Pintz 2018 page 8, display 2.3 and page 37, display 10.27.
The effective series includes the pair only when its conductor lcm
lies within the common arc parameter. -/
noncomputable def eq25CutSeries {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (P : ℝ) (n : ℕ) : ℂ :=
  if (Nat.lcm r s : ℝ) ≤ P then ∑' q : ℕ, eq25CharacterTerm χ ψ n q else 0

/-- Pintz 2018 page 5, display 1.22. The five conductor quantities that
govern relative decay of the binary generalized singular series. The
argument c is the conductor of the product at the common level. -/
noncomputable def eq25PairScale (r s c n : ℕ) : ℝ :=
  max ((r : ℝ)^2 / (Nat.gcd r s : ℝ)^2) (max ((s : ℝ)^2 / (Nat.gcd r s : ℝ)^2)
    (max ((r : ℝ) / (Nat.gcd n r : ℝ)) (max ((s : ℝ) / (Nat.gcd n s : ℝ)) c)))

/- Job P08. The definitions eq25ZeroMode836 and eq25CellCoefficient836
moved unchanged to SPLIT_P08_eq25.lean. -/

/-- Pintz 2018 page 33, display 10.4, before changing variables.
The contribution of one ordered pair is summed over the original cells. -/
noncomputable def eq25ShortPair836 {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (X P : ℝ) (n : ℕ) (u v : ℝ → ℂ) : ℂ :=
  ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
    eq25CellCoefficient836 t χ * u (α - (t.2 : ℝ) / (t.1 + 1)) *
      (eq25CellCoefficient836 t ψ * v (α - (t.2 : ℝ) / (t.1 + 1))) * e (-(n * α))

/-- LEAF. Class EASY. Pintz 2018 page 33, display 10.4.
Translation to the displacement from the center extracts the two Gauss
coefficients and the constant additive phase. -/
theorem eq25_cell_pair_translate836 {X P : ℝ} (hX : 0 < X) (hP : 0 ≤ P)
    (t : ℕ × ℕ) {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) (u v : ℝ → ℂ) :
    let center := (t.2 : ℝ) / (t.1 + 1)
    let width := P / (X * (t.1 + 1))
    (∫ α in eq25ArcCell X P t,
      eq25CellCoefficient836 t χ * u (α - center) *
        (eq25CellCoefficient836 t ψ * v (α - center)) * e (-(n * α))) =
      (eq25CellCoefficient836 t χ * eq25CellCoefficient836 t ψ * e (-(n * center))) *
        (∫ η in -width..width, u η * v η * e (-(n * η))) := by
  intro center width
  have hw : 0 ≤ width := by
    dsimp [width]
    positivity
  have hlow : (((t.2 : ℝ) - P / X) / (t.1 + 1)) = center - width := by
    dsimp [center, width]
    field_simp
  have hhigh : (((t.2 : ℝ) + P / X) / (t.1 + 1)) = center + width := by
    dsimp [center, width]
    field_simp
  have hphase (α : ℝ) : e (-(n * α)) = e (-(n * center)) * e (-(n * (α - center))) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let f (η : ℝ) := u η * v η * e (-(n * η))
  let c := eq25CellCoefficient836 t χ * eq25CellCoefficient836 t ψ * e (-(n * center))
  change _ = c * (∫ η in -width..width, f η)
  unfold eq25ArcCell
  rw [hlow, hhigh, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ α in center - width..center + width, c * f (α - center) := by
      congr 1
      funext α
      dsimp [f, c]
      rw [hphase]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right (fun η => c * f η) center]
      congr 1 <;> ring

/-- LEAF. Class EASY. Pintz 2018 page 33, display 10.4.
If the conductor lcm exceeds the parameter, no reduced cell contains
both modes and the short pair contribution vanishes. -/
theorem eq25_short_pair_excluded836 {X P : ℝ} (hP : 0 ≤ P) {r s : ℕ}
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (h : P < (Nat.lcm r s : ℝ)) (n : ℕ) (u v : ℝ → ℂ) :
    eq25ShortPair836 χ ψ X P n u v = 0 := by
  unfold eq25ShortPair836
  apply sum_eq_zero
  intro t ht
  have ht₀ : t.1 < ⌊P⌋₊ := mem_range.mp (mem_product.mp (mem_filter.mp ht).1).1
  have ht₁ : ((t.1 + 1 : ℕ) : ℝ) ≤ P :=
    (by exact_mod_cast Nat.succ_le_of_lt ht₀ : ((t.1 + 1 : ℕ) : ℝ) ≤ ⌊P⌋₊).trans (Nat.floor_le hP)
  by_cases hr : r ∣ t.1 + 1
  · have hs : ¬ s ∣ t.1 + 1 := by
      intro hs
      have hd := Nat.lcm_dvd hr hs
      have hle : ((Nat.lcm r s : ℕ) : ℝ) ≤ (t.1 + 1 : ℕ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.succ_pos t.1) hd
      exact (not_lt_of_ge (hle.trans ht₁)) h
    simp [eq25CellCoefficient836, hs]
  · simp [eq25CellCoefficient836, hr]

/-- LEAF. Class EASY. Pintz 2018 page 33, display 10.4.
Expansion of the squared finite model and linearity of integration
give its sum of ordered pair contributions on the reduced cells. -/
theorem eq25_expand_cell_modes836 {K : ℕ} (r : Fin (K + 1) → ℕ)
    (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
    (u : Fin (K + 1) → ℝ → ℂ) (hu : ∀ i, Continuous (u i)) (X P : ℝ) (n : ℕ) :
    (∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
        e (-(n * α))) =
      ∑ i, ∑ j, Aw i * Aw j * eq25ShortPair836 (χ i) (χ j) X P n (u i) (u j) := by
  classical
  let g (t : ℕ × ℕ) (i : Fin (K + 1)) (α : ℝ) :=
    eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))
  let F (t : ℕ × ℕ) (i j : Fin (K + 1)) (α : ℝ) :=
    g t i α * g t j α * e (-(n * α))
  have hcont (t : ℕ × ℕ) (i j : Fin (K + 1)) :
      Continuous (fun α => (Aw i * Aw j) * F t i j α) := by
    unfold F g e
    fun_prop (disch := exact hu _)
  have hpoint (t : ℕ × ℕ) (α : ℝ) :
      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) * u i (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
        e (-(n * α)) = ∑ i, ∑ j, (Aw i * Aw j) * F t i j α := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      dsimp [F, g]
      ring
  calc
    _ = ∑ t ∈ eq25ArcIndices P, ∑ i, ∑ j, (Aw i * Aw j) *
        ∫ α in eq25ArcCell X P t, F t i j α := by
      apply sum_congr rfl
      intro t _
      simp_rw [hpoint]
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro i _
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · exact fun j _ => (hcont t i j).integrableOn_Icc
      · intro i _
        exact (continuous_finsetSum _ fun j _ => hcont t i j).integrableOn_Icc
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
      rfl

/-- LEAF. Class EASY. Pintz 2018 page 36, display 10.24.
The sum of the errors for ordered pairs is bounded by the number of
ordered pairs times the individual error. Each sign has norm one. -/
theorem eq25_sum_pair_errors836 {K : ℕ} {E : ℝ}
    (short full : Fin (K + 1) → Fin (K + 1) → ℂ)
    (hpair : ∀ i j, ‖short i j - full i j‖ ≤ E) :
    ‖(∑ i, ∑ j, Aw i * Aw j * short i j) - ∑ i, ∑ j, Aw i * Aw j * full i j‖ ≤
      ((K : ℝ) + 1) ^ 2 * E := by
  have haw (i : Fin (K + 1)) : ‖Aw i‖ = 1 := by unfold Aw; split_ifs <;> simp
  simp only [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, ‖Aw i * Aw j * (short i j - full i j)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin (K + 1), ∑ _j : Fin (K + 1), E := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [norm_mul, haw, one_mul] using hpair i j
    _ = _ := by simp; ring

open Classical in
/-- LEAF. Class MEDIUM. P0045 page 5, Lemma 4.1. Pintz ELAZ page 245,
Theorem 10. Pintz 2018 pages 16 to 17 and 27 to 37, displays 6.1,
8.28, 9.16, 10.5, 10.6 and 10.27.
At one common admissible parameter the dissected prime integral is
approximated by the squared model on those same cells. The model
contains the pole and exactly the low zeros with their orders.
The parameter leaves a gap above the included conductor lcms. -/
theorem eq25_average_primitive_truncation836 :
    ∃ c B H0 T0 : ℝ, 0 < c ∧
      ∀ H T : ℝ, max 1 H0 ≤ H → max 1 T0 ≤ T →
        ∃ (ε κ σ D : ℝ) (M X0 : ℕ), 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < κ ∧ 0 < σ ∧ 0 ≤ D ∧
          ∀ X : ℕ, X0 ≤ X →
            ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
              ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
                (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (ρ : Fin (K + 1) → ℂ),
                r 0 = 1 → χ 0 = 1 → ρ 0 = 1 →
                (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
                  EZero X H T P) →
                (∀ w ∈ EZero X H T P,
                  ((univ.erase (0 : Fin (K + 1))).filter fun i =>
                    (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) = w).card =
                      analyticOrderNatAt (Lfun w.2.1) w.2.2) →
                K ≤ M ∧
                (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
                  (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) ∧
                ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
                  ‖(∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                    (eq25PrimitivePrimeArc (t.1 + 1) t.2 X ((X : ℝ) ^ (1 - ε))
                      (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 * e (-(n * α))) -
                    ∑ t ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P t,
                      (∑ i, Aw i * eq25CellCoefficient836 t (χ i) *
                        eq25ZeroMode836 X ε (ρ i) (α - (t.2 : ℝ) / (t.1 + 1))) ^ 2 *
                          e (-(n * α))‖ ≤
                    B * (1 + sing n) * (X * Real.exp (-c * H) + X / √T) + D * X ^ (1 - σ) := by
  classical
  obtain ⟨c, B, H0, T0, hc, hest⟩ := p08_truncation_estimate
  refine ⟨c, B, H0, T0, hc, ?_⟩
  intro H T hH hT
  obtain ⟨M, X1, hcount⟩ := p08_zero_order_count H T
    ((le_max_left _ _).trans hH) ((le_max_left _ _).trans hT)
  obtain ⟨κ, hκ, X2, hgap⟩ := p08_gap_pigeonhole ((M + 1) ^ 2)
  obtain ⟨ε, σ, D, X3, hε, hε2, hσ, hD, hmain⟩ := hest H T hH hT κ M hκ
  refine ⟨ε, κ, σ, D, M, max X1 (max X2 X3), hε, hε2, hκ, hσ, hD, ?_⟩
  intro X hX
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : X3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  obtain ⟨S, hS, hScard, hSord⟩ := hcount X hX1
  let R : Finset ℕ := insert 1 (S.image Sigma.fst)
  let Lset : Finset ℕ := (R ×ˢ R).image fun p => Nat.lcm p.1 p.2
  have hR : R.card ≤ M + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans hScard))
  have hL : Lset.card ≤ (M + 1) ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul hR hR
  obtain ⟨P, hP1, hP2, hPgap⟩ := hgap X hX2 Lset hL
  refine ⟨P, hP1, hP2, ?_⟩
  intro K r χ ρ hr0 hχ0 hρ0 hmem hfib
  have hsub : ∀ z, z ∈ EZero X H T P → z ∈ S := by
    intro z hz
    have hz' : z ∈ (S : Set (Σ q : ℕ, DirichletCharacter ℂ q × ℂ)) := by
      rw [hS]
      exact ⟨hz.1, hz.2.1.trans hP2, hz.2.2⟩
    exact hz'
  let idx : Fin (K + 1) → (Σ q : ℕ, DirichletCharacter ℂ q × ℂ) := fun i => ⟨r i, χ i, ρ i⟩
  have hK : K ≤ M := by
    have hcardK : (univ.erase (0 : Fin (K + 1))).card = K := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rfl
    have hmaps : ∀ i ∈ univ.erase (0 : Fin (K + 1)), idx i ∈ S :=
      fun i hi => hsub _ (hmem i (ne_of_mem_erase hi))
    have hfiber := Finset.card_eq_sum_card_fiberwise (f := idx) hmaps
    have hterm : ∀ w ∈ S, ((univ.erase (0 : Fin (K + 1))).filter fun i => idx i = w).card ≤
        analyticOrderNatAt (Lfun w.2.1) w.2.2 := by
      intro w _
      by_cases hw : w ∈ EZero X H T P
      · exact (hfib w hw).le
      · have hempty : ((univ.erase (0 : Fin (K + 1))).filter fun i => idx i = w) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro i hi hiw
          exact hw (hiw ▸ hmem i (ne_of_mem_erase hi))
        rw [hempty, card_empty]
        exact Nat.zero_le _
    calc K = (univ.erase (0 : Fin (K + 1))).card := hcardK.symm
      _ = ∑ w ∈ S, ((univ.erase (0 : Fin (K + 1))).filter fun i => idx i = w).card := hfiber
      _ ≤ ∑ w ∈ S, analyticOrderNatAt (Lfun w.2.1) w.2.2 := sum_le_sum hterm
      _ ≤ M := hSord
  have hrR : ∀ i, r i ∈ R := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hr0]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨idx i, hsub _ (hmem i hi), rfl⟩)
  have hgapr : ∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
      (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ) := by
    intro i j hij
    refine hPgap _ ?_ hij
    exact mem_image.mpr ⟨(r i, r j), mem_product.mpr ⟨hrR i, hrR j⟩, rfl⟩
  exact ⟨hK, hgapr, hmain X hX3 P hP1 hP2 K r χ ρ hr0 hχ0 hρ0 hmem hfib hK hgapr⟩


/-- LEAF. Class EASY. Pintz 2018 pages 7 and 33, displays 2.2 and 10.4.
The complete numerator sum of two shifted Gauss factors is the
coefficient for that modulus. -/
theorem eq25_character_term_shifted {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hr : r ∣ d+1) (hs : s ∣ d+1) :
    let χq := DirichletCharacter.changeLevel hr χ
    let ψq := DirichletCharacter.changeLevel hs ψ
    eq25CharacterTerm χ ψ n (d+1) =
      ∑ a ∈ (range (d+1)).filter (fun a => a.Coprime (d+1)),
        (gaussSum χq⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) / ((d+1).totient : ℂ)) *
        (gaussSum ψq⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) / ((d+1).totient : ℂ)) *
        e (-((n:ℝ)*a/(d+1))) := by
  intro χq ψq
  rw [eq25CharacterTerm, dite_eq_left ⟨hr,hs⟩, mul_sum]
  apply sum_congr rfl
  intro a ha
  have hu := (ZMod.isUnit_iff_coprime a (d+1)).mpr (mem_filter.mp ha).2
  have hg (θ : DirichletCharacter ℂ (d+1)) :
      gaussSum θ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d+1))) = θ (a : ZMod (d+1)) * gaussSum θ⁻¹ ZMod.stdAddChar := by
    simpa only [inv_inv,hu.unit_spec] using gaussSum_mulShift_eq θ⁻¹ ZMod.stdAddChar hu.unit
  rw [hg,hg]
  dsimp only [χq,ψq]
  ring

open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 pages 18 and 19 and P0045 page 2.
Each pole pair coefficient is the signed Ramanujan term for the
classical binary singular series. -/
theorem eq25_pole_character_term (n q : ℕ) :
    eq25CharacterTerm (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n q =
      LeanLab.Perelli1996.Series320.coefficient n q := by
  cases q with
  | zero => simp [eq25CharacterTerm,Series320.coefficient_zero]
  | succ d =>
    rw [eq25CharacterTerm, dite_eq_left ⟨one_dvd _,one_dvd _⟩]
    simp only [DirichletCharacter.changeLevel_one, inv_one, LeanLab.Zhan1991.gaussSum_one_wk]
    have hs : (∑ a ∈ (range (d+1)).filter (fun a => a.Coprime (d+1)),
        (1 : DirichletCharacter ℂ (d+1)) (a : ZMod (d+1)) *
        (1 : DirichletCharacter ℂ (d+1)) (a : ZMod (d+1)) * e (-((n:ℝ)*a/(d+1)))) =
        RamanujanInt400.ramanujanSumInt (d+1) (-(n:ℤ)) := by
      apply sum_congr rfl
      intro a ha
      have hu := (ZMod.isUnit_iff_coprime a (d+1)).mpr (mem_filter.mp ha).2
      rw [MulChar.one_apply hu, one_mul, one_mul]
      unfold e Kernel.e
      congr 1
      push_cast
      ring
    rw [hs, RamanujanInt400.ramanujanSumInt_eq_natAbs _ _ (Nat.succ_pos _), Int.natAbs_neg,
      Int.natAbs_natCast, Series320.coefficient]
    simp only [pow_two]

/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. Summing the two
shifted Gauss factors over all additive frequencies gives the binary
convolution of the two characters. -/
theorem eq25_gauss_pair_fourier {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) (m : ZMod q) :
    (∑ a : ZMod q, gaussSum χ (ZMod.stdAddChar.mulShift a) *
      gaussSum ψ (ZMod.stdAddChar.mulShift a) * ZMod.stdAddChar (a * -m)) =
      (q : ℂ) * ∑ x : ZMod q, χ x * ψ (m - x) := by
  classical
  let E : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have hpair (a : ZMod q) :
      gaussSum χ (E.mulShift a) * gaussSum ψ (E.mulShift a) * E (a * -m) =
        ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * E (a * (x + y - m)) := by
    rw [gaussSum, gaussSum, sum_mul_sum]
    simp_rw [sum_mul, AddChar.mulShift_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show a*(x+y-m) = a*x+a*y+a*(-m) by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  have hortho (x : ZMod q) :
      (∑ y : ZMod q, (χ x * ψ y) * ∑ a : ZMod q, E (a * (x+y-m))) =
        (q:ℂ) * (χ x * ψ (m-x)) := by
    simp_rw [E, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    refine (sum_eq_single (m-x) (fun y _ hy => ?_) (by simp)).trans ?_
    · have hh : x+y-m ≠ 0 := fun h => hy (by linear_combination h)
      rw [ite_eq_right hh,Nat.cast_zero,mul_zero]
    · rw [show x+(m-x)-m = 0 by ring,ite_eq_left rfl,mul_comm]
  calc _ = ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * E (a*(x+y-m)) :=
         sum_congr rfl fun a _ => hpair a
       _ = ∑ x : ZMod q, ∑ y : ZMod q, (χ x * ψ y) * ∑ a : ZMod q, E (a*(x+y-m)) := by
         rw [sum_comm]
         refine sum_congr rfl fun x _ => ?_
         rw [sum_comm]; simp_rw [mul_sum]
       _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => hortho x

/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. At the lcm of
the two conductors the paired Gauss transform vanishes at nonunits. -/
theorem eq25_gauss_nonunit_vanish {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q)
    (hq : Nat.lcm χ.conductor ψ.conductor = q) {a : ZMod q} (ha : ¬ IsUnit a) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) * gaussSum ψ (ZMod.stdAddChar.mulShift a) = 0 := by
  let E := ZMod.stdAddChar.mulShift a
  have he : ¬ E.IsPrimitive := AddChar.not_isPrimitive_mulShift _ ha
  obtain ⟨d,hd,hdq,hde⟩ := E.exists_divisor_of_not_isPrimitive he
  by_contra hn
  have hc := factorsThrough_of_gaussSum_ne_zero E hd hde (left_ne_zero_of_mul hn)
  have hp := factorsThrough_of_gaussSum_ne_zero E hd hde (right_ne_zero_of_mul hn)
  have hdiv : q ∣ d := hq ▸ Nat.lcm_dvd (χ.conductor_dvd_of_mem_conductorSet hc)
    (ψ.conductor_dvd_of_mem_conductorSet hp)
  exact hdq.not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)) hdiv)

/-- LEAF. Class MEDIUM. Pintz 2018 page 19, display 7.9.
At the conductor lcm the actual coefficient equals the normalized
binary convolution of the inverse characters. -/
theorem eq25_base_character_convolution {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hL : Nat.lcm r s = d+1) :
    let χq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_left r s) χ
    let ψq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_right r s) ψ
    eq25CharacterTerm χ ψ n (d+1) =
      (((d+1 : ℕ) : ℂ) / ((d+1).totient : ℂ)^2) *
        ∑ x : ZMod (d+1), χq⁻¹ x * ψq⁻¹ ((n : ZMod (d+1)) - x) := by
  classical
  intro χq ψq
  let q := d+1
  let E : AddChar (ZMod (d+1)) ℂ := ZMod.stdAddChar
  let G (a : ZMod (d+1)) := gaussSum χq⁻¹ (E.mulShift a) * gaussSum ψq⁻¹ (E.mulShift a) *
    E (a * -(n : ZMod (d+1)))
  have hc : Nat.lcm χq⁻¹.conductor ψq⁻¹.conductor = d+1 := by
    simpa only [χq, ψq,DirichletCharacter.conductor_inv,DirichletCharacter.conductor_changeLevel,
      show χ.conductor = r from hχ, show ψ.conductor = s from hψ] using hL
  have hphase (a : ℕ) : E ((a : ZMod (d+1)) * -(n : ZMod (d+1))) = e (-((n:ℝ)*a/(d+1))) := by
    dsimp [E]
    rw [show (a : ZMod (d+1)) * -(n : ZMod (d+1)) = ((-((a:ℤ)*n) : ℤ) : ZMod (d+1)) by push_cast; ring,
      ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    ring
  have hsum : (∑ a ∈ (range q).filter (fun a => a.Coprime q), G (a : ZMod (d+1))) = ∑ a, G a := by
    rw [sum_filter]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro a
    have he : (ZMod.finEquiv q) a = (a.val : ZMod (d+1)) := by
      change (ZMod.finEquiv (d+1) a) = (a.val : ZMod (d+1))
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (d+1) a)]
      rfl
    change _ = G (ZMod.finEquiv q a)
    rw [he]
    split_ifs with hh
    · rfl
    · have hu : ¬ IsUnit (a.val : ZMod (d+1)) := fun h => hh ((ZMod.isUnit_iff_coprime _ _).mp h)
      dsimp only [G,E]; rw [eq25_gauss_nonunit_vanish _ _ hc hu, zero_mul]
  rw [eq25_character_term_shifted χ ψ n (hL ▸ Nat.dvd_lcm_left _ _) (hL ▸ Nat.dvd_lcm_right _ _)]
  calc _ = (∑ a ∈ (range q).filter (fun a => a.Coprime q), G (a : ZMod (d+1))) / ((d+1).totient : ℂ)^2 := by
         rw [sum_div]
         refine sum_congr rfl fun a _ => ?_
         simp only [G,hphase,E,χq,ψq]
         ring
       _ = _ := by rw [hsum, show (∑ a, G a) = _ from eq25_gauss_pair_fourier χq⁻¹ ψq⁻¹ n]; ring

open Classical in
/-- LEAF. Class EASY. Pintz 2018 page 19, display 7.9. The sharp
local majorant for the base coefficient counts pairs of units whose
sum is the target residue. -/
theorem eq25_base_character_bound {r s d : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hL : Nat.lcm r s = d+1) :
    ‖eq25CharacterTerm χ ψ n (d+1)‖ ≤
      (((d+1 : ℕ) : ℝ) / ((d+1).totient : ℝ)^2) *
        ((univ.filter (fun x : ZMod (d+1) => IsUnit x ∧ IsUnit ((n : ZMod (d+1))-x))).card : ℝ) := by
  classical
  let χq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_left r s) χ
  let ψq := DirichletCharacter.changeLevel (hL ▸ Nat.dvd_lcm_right r s) ψ
  have hu (θ : DirichletCharacter ℂ (d+1)) (x : ZMod (d+1)) :
      ‖θ x‖ = if IsUnit x then (1:ℝ) else 0 := by
    split_ifs with h
    · simpa only [h.unit_spec] using DirichletCharacter.unit_norm_eq_one θ h.unit
    · rw [MulChar.map_nonunit _ h,norm_zero]
  rw [eq25_base_character_convolution χ ψ n hχ hψ hL,norm_mul,norm_div,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans_eq
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  rw [norm_mul, hu, hu]
  split_ifs <;> simp_all

open LeanLab.BhowmikGrimmelt2026 in
/-- LEAF. Class EASY. Pintz 2018 pages 7 and 8, displays 2.1 and 2.2.
The finite modulus coefficient agrees with the existing normalized
Gauss coefficient at the negative integer frequency. -/
theorem eq25_character_term_aq836 {r s q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) :
    eq25CharacterTerm χ ψ n q = Aq χ ψ (-(n : ℤ)) q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  by_cases h : r ∣ d + 1 ∧ s ∣ d + 1
  · let χq := DirichletCharacter.changeLevel h.1 χ
    let ψq := DirichletCharacter.changeLevel h.2 ψ
    have ht (θ : DirichletCharacter ℂ (d + 1)) :
        tauConj θ = gaussSum θ⁻¹ ZMod.stdAddChar := by
      rw [tauConj_eq_cChi_inv436, cChi_int_gauss436, Int.cast_one, AddChar.mulShift_one]
    have hadd :
        (∑ a ∈ (range (d + 1)).filter (fun a => a.Coprime (d + 1)),
          χq (a : ZMod (d + 1)) * ψq (a : ZMod (d + 1)) * e (-((n : ℝ) * a / (d + 1)))) =
          cChi (χq * ψq) (-(n : ℤ)) := by
      unfold cChi
      rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (ZMod.finEquiv (d + 1)).toEquiv _ _ fun a => ?_
      have ha : (ZMod.finEquiv (d + 1)).toEquiv a = (a.val : ZMod (d + 1)) := by
        rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv (d + 1)).toEquiv a)]
        rfl
      by_cases hcop : a.val.Coprime (d + 1)
      · simp only [ite_eq_left hcop, MulChar.mul_apply, ha, ZMod.val_natCast_of_lt a.isLt, Int.cast_neg, Int.cast_natCast]
        congr 1
        change e _ = e _
        congr 1
        push_cast
        ring
      · have hnon : ¬ IsUnit (a.val : ZMod (d + 1)) :=
          fun hx => hcop ((ZMod.isUnit_iff_coprime a.val (d + 1)).mp hx)
        rw [ite_eq_right hcop, ha, MulChar.mul_apply, MulChar.map_nonunit _ hnon, zero_mul, zero_mul]
    rw [eq25CharacterTerm, Aq, dite_eq_left h, dite_eq_left h]
    change gaussSum χq⁻¹ ZMod.stdAddChar * gaussSum ψq⁻¹ ZMod.stdAddChar /
        ((d + 1).totient : ℂ) ^ 2 *
          (∑ a ∈ (range (d + 1)).filter (fun a => a.Coprime (d + 1)),
            χq (a : ZMod (d + 1)) * ψq (a : ZMod (d + 1)) * e (-((n : ℝ) * a / (d + 1)))) =
      tauConj χq * tauConj ψq * cChi (χq * ψq) (-(n : ℤ)) / ((d + 1).totient : ℂ) ^ 2
    rw [hadd, ht, ht]
    ring
  · simp [eq25CharacterTerm, Aq, h]

/-- LEAF. Class EASY. Pintz 2018 pages 19 and 20, displays 7.9 and 7.10.
When the cofactor shares a prime with the conductor lcm, one lifted
Gauss sum vanishes. This is the native form of task758's argument. -/
theorem eq25_shared_lcm_factor_vanish836 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (ht : 0 < t)
    (hcop : ¬ (Nat.lcm r s).Coprime t) (n : ℕ) :
    eq25CharacterTerm χ ψ n (Nat.lcm r s * t) = 0 := by
  let L := Nat.lcm r s
  have hQ : 0 < L * t := Nat.mul_pos (Nat.lcm_pos hr hs) ht
  have : NeZero (L * t) := ⟨hQ.ne'⟩
  have hLQ : L ∣ L * t := dvd_mul_right _ _
  obtain ⟨p, hp, hpL, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hzero {v : ℕ} (θ : DirichletCharacter ℂ v) (hv : 0 < v) (hd : v ∣ L)
      (hpv : p ∣ v) : gaussSum (DirichletCharacter.changeLevel (hd.trans hLQ) θ)⁻¹
          ZMod.stdAddChar = 0 := by
    obtain ⟨k, hk⟩ := hd
    have hdiv : L * t / v = k * t := by
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hv]
    have hnc : ¬ v.Coprime (L * t / v) := Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpv, by rw [hdiv]; exact dvd_mul_of_dvd_right hpt k⟩
    rw [← map_inv]
    exact LeanLab.ExceptionalSet.Lu2010Induced.induced_gauss_zero_of_not_coprime _ θ⁻¹ hnc
  have hd : r ∣ L * t ∧ s ∣ L * t :=
    ⟨(Nat.dvd_lcm_left _ _).trans hLQ, (Nat.dvd_lcm_right _ _).trans hLQ⟩
  have hvanish :
      letI : NeZero (L * t) := ⟨hQ.ne'⟩
      gaussSum (DirichletCharacter.changeLevel hd.1 χ)⁻¹ ZMod.stdAddChar *
        gaussSum (DirichletCharacter.changeLevel hd.2 ψ)⁻¹ ZMod.stdAddChar = 0 := by
    rcases hp.dvd_lcm.mp hpL with hpr | hps
    · rw [hzero χ hr (Nat.dvd_lcm_left _ _) hpr, zero_mul]
    · rw [hzero ψ hs (Nat.dvd_lcm_right _ _) hps, mul_zero]
  have hfinish (q : ℕ) (hq : 0 < q) (hd : r ∣ q ∧ s ∣ q)
      (hz : letI : NeZero q := ⟨hq.ne'⟩
        gaussSum (DirichletCharacter.changeLevel hd.1 χ)⁻¹ ZMod.stdAddChar *
          gaussSum (DirichletCharacter.changeLevel hd.2 ψ)⁻¹ ZMod.stdAddChar = 0) :
      eq25CharacterTerm χ ψ n q = 0 := by
    cases q with
    | zero => omega
    | succ q =>
      simp only [eq25CharacterTerm, dite_eq_left hd]
      rw [hz, zero_div, zero_mul]
  exact hfinish (L * t) hQ hd hvanish

open LeanLab.BhowmikGrimmelt2026 in
/-- LEAF. Class MEDIUM. Pintz 2018 page 20, display 7.14.
At a coprime extension of the conductor lcm the modulus coefficient
factors into its base term and the pole coefficient at the cofactor. -/
theorem eq25_lcm_coprime_factor836 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hcop : (Nat.lcm r s).Coprime t) (n : ℕ) :
    eq25CharacterTerm χ ψ n (Nat.lcm r s * t) =
      eq25CharacterTerm χ ψ n (Nat.lcm r s) *
        eq25CharacterTerm (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n t := by
  let L := Nat.lcm r s
  have hL : 0 < L := Nat.lcm_pos hr hs
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht).ne'⟩
  let χL := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r s) χ
  let ψL := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r s) ψ
  let θ : DirichletCharacter ℂ t := 1
  have hcrt := Aq_crt443 hcop χL ψL θ θ (-(n : ℤ))
  have hbase {r₀ s₀ v w q : ℕ} [NeZero q] (χ₀ : DirichletCharacter ℂ r₀)
      (ψ₀ : DirichletCharacter ℂ s₀) (hrv : r₀ ∣ v) (hsw : s₀ ∣ w)
      (hvq : v ∣ q) (hwq : w ∣ q) :
      Aq (DirichletCharacter.changeLevel hrv χ₀) (DirichletCharacter.changeLevel hsw ψ₀)
        (-(n : ℤ)) q = Aq χ₀ ψ₀ (-(n : ℤ)) q := by
    unfold Aq
    rw [dite_eq_left ⟨hvq, hwq⟩, dite_eq_left ⟨hrv.trans hvq, hsw.trans hwq⟩,
      ← DirichletCharacter.changeLevel_trans χ₀ hrv hvq,
      ← DirichletCharacter.changeLevel_trans ψ₀ hsw hwq]
  have hpole : Aq θ θ (-(n : ℤ)) t =
      Aq (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) (-(n : ℤ)) t := by
    simpa only [θ, DirichletCharacter.changeLevel_one] using
      (hbase (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
        (one_dvd t) (one_dvd t) (dvd_refl t) (dvd_refl t))
  simp only [θ, DirichletCharacter.changeLevel_one, mul_one] at hcrt
  rw [hpole] at hcrt
  have hleft :
      Aq (DirichletCharacter.changeLevel (Nat.dvd_mul_right (Nat.lcm r s) t) χL)
        (DirichletCharacter.changeLevel (Nat.dvd_mul_right (Nat.lcm r s) t) ψL)
        (-(n : ℤ)) (Nat.lcm r s * t) = Aq χ ψ (-(n : ℤ)) (Nat.lcm r s * t) := by
    calc
      _ = Aq χL ψL (-(n : ℤ)) (Nat.lcm r s * t) :=
        hbase χL ψL (Nat.dvd_mul_right (Nat.lcm r s) t) (Nat.dvd_mul_right (Nat.lcm r s) t)
          (dvd_refl (Nat.lcm r s * t)) (dvd_refl (Nat.lcm r s * t))
      _ = _ := hbase χ ψ (Nat.dvd_lcm_left r s) (Nat.dvd_lcm_right r s)
        (Nat.dvd_mul_right (Nat.lcm r s) t) (Nat.dvd_mul_right (Nat.lcm r s) t)
  have hright : Aq χL ψL (-(n : ℤ)) (Nat.lcm r s) = Aq χ ψ (-(n : ℤ)) (Nat.lcm r s) :=
    hbase χ ψ (Nat.dvd_lcm_left r s) (Nat.dvd_lcm_right r s)
      (dvd_refl (Nat.lcm r s)) (dvd_refl (Nat.lcm r s))
  rw [hleft, hright] at hcrt
  simpa only [eq25_character_term_aq836] using hcrt

/-- LEAF. Class MEDIUM. Pintz 2018 pages 18 to 20, displays 7.2
and 7.14. The full generalized series factors as the base term times
the classical series restricted to coprime cofactors. -/
theorem eq25_full_series_factor836 {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (n : ℕ) :
    let L := Nat.lcm r s
    (∑' q : ℕ, eq25CharacterTerm χ ψ n q) =
      eq25CharacterTerm χ ψ n L *
        ∑' t : ℕ, if L.Coprime t then LeanLab.Perelli1996.Series320.coefficient n t else 0 := by
  intro L
  have hL : 0 < L := Nat.lcm_pos hr hs
  let term := eq25CharacterTerm χ ψ n
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  have hsupport : Function.support term ⊆ Set.range (fun t : ℕ => L * t) := by
    intro q hq
    by_contra h
    have hdiv : ¬ (r ∣ q ∧ s ∣ q) := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨t, ht⟩ := Nat.lcm_dvd h₁ h₂
      exact h ⟨t, ht.symm⟩
    cases q with
    | zero => exact hq rfl
    | succ d => exact hq (by simp [term, eq25CharacterTerm, hdiv])
  change (∑' q : ℕ, term q) = _
  rw [← hinj.tsum_eq hsupport, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [term, eq25CharacterTerm, LeanLab.Perelli1996.Series320.coefficient_zero]
  by_cases hcop : L.Coprime t
  · rw [ite_eq_left hcop, ← eq25_pole_character_term]
    exact eq25_lcm_coprime_factor836 hr hs ht χ ψ hcop n
  · rw [ite_eq_right hcop, mul_zero]
    exact eq25_shared_lcm_factor_vanish836 hr hs χ ψ ht hcop n



open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 page 20, display 7.14.
The absolute cofactor term is bounded by the base norm times the
absolute pole term. This includes the zero cofactor. -/
theorem eq25_cofactor_norm_le836 {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (n t : ℕ) :
    let L := Nat.lcm r s
    ‖eq25CharacterTerm χ ψ n (L * t)‖ ≤
      ‖eq25CharacterTerm χ ψ n L‖ * ‖Series320.coefficient n t‖ := by
  intro L
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [eq25CharacterTerm, Series320.coefficient_zero]
  by_cases hcop : L.Coprime t
  · rw [eq25_lcm_coprime_factor836 hr hs ht χ ψ hcop n, eq25_pole_character_term, norm_mul]
  · rw [eq25_shared_lcm_factor_vanish836 hr hs χ ψ ht hcop n, norm_zero]
    positivity

open LeanLab.Perelli1996 in
/-- LEAF. Class MEDIUM. Pintz 2018 pages 18 to 20, displays 7.2 to 7.4.
The norm of the classical series over moduli coprime to L, multiplied
by the local classical factors at primes of L, is the native series. -/
theorem eq25_restricted_pole_product836 {L n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    let a (p : ℕ) : ℝ :=
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    (∏ p ∈ L.primeFactors, a p) *
      ‖∑' q : ℕ, if L.Coprime q then Series320.coefficient n q else 0‖ = sing n := by
  intro a
  let g (q : ℕ) := if L.Coprime q then Series320.coefficient n q else 0
  have hg0 : g 0 = 0 := by simp [g, Series320.coefficient_zero]
  have hg1 : g 1 = 1 := by simp [g, Series320.coefficient_one]
  have hgm {b c : ℕ} (hbc : b.Coprime c) : g (b * c) = g b * g c := by
    unfold g
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> simp_all [Series320.coefficient_mul n b c hbc]
  have hgs : Summable (fun q => ‖g q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (Series320.summable_norm_coefficient n hn)
    unfold g
    split_ifs <;> simp
  have hpos (p : Nat.Primes) : 0 < ((p : ℕ) : ℝ) - 1 := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    linarith only [hp]
  have hloc (p : Nat.Primes) : (∑' e : ℕ, g ((p : ℕ) ^ e)) =
      (if (p : ℕ) ∣ L then (1 : ℝ) else a p : ℝ) := by
    rw [tsum_eq_sum (s := {0, 1}) ?_, sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hg1]
    · by_cases h : (p : ℕ) ∣ L
      · have hc : ¬ L.Coprime (p : ℕ) := fun hc => (p.2.coprime_iff_not_dvd.mp hc.symm) h
        simp [g, h, hc]
      · have hc : L.Coprime (p : ℕ) := (p.2.coprime_iff_not_dvd.mpr h).symm
        rw [ite_eq_right h, show g p = Series320.coefficient n p by simp [g, hc], Series320.coefficient_prime n _ p.2]
        congr 1
        unfold singF
        dsimp [a]
        split_ifs
        · field_simp [(hpos p).ne']
          ring
        · rfl
    · intro e he
      have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
      have hv : ¬ Squarefree ((p : ℕ) ^ e) := by
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        intro _
        omega
      simp [g, Series320.coefficient_nonsquarefree n _ hv]
  have hP := EulerProduct.eulerProduct_hasProd hg1 hgm hgs hg0
  simp only [hloc] at hP
  have hN := hP.map (normHom.toMonoidHom : ℂ →* ℝ) continuous_norm
  have ha (p : Nat.Primes) : 0 ≤ a p := by
    have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    dsimp [a]
    split_ifs
    · exact div_nonneg (by positivity) (hpos p).le
    · apply sub_nonneg.mpr
      rw [div_le_one (pow_pos (hpos p) 2)]
      nlinarith only [hp, sq_nonneg (((p : ℕ) : ℝ) - 2)]
  have hN' : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then 1 else a p) ‖∑' q, g q‖ := by
    refine hN.congr_fun fun p => ?_
    change (if (p : ℕ) ∣ L then 1 else a p) = ‖((if (p : ℕ) ∣ L then 1 else a p : ℝ) : ℂ)‖
    by_cases h : (p : ℕ) ∣ L <;> simp [h, Complex.norm_real, Real.norm_of_nonneg (ha p)]
  let s := L.primeFactors.subtype Nat.Prime
  have hs (p : Nat.Primes) : p ∈ s ↔ (p : ℕ) ∣ L := by
    have hmem : p ∈ s ↔ (p : ℕ) ∈ L.primeFactors :=
      @Finset.mem_subtype ℕ Nat.Prime _ L.primeFactors p
    exact hmem.trans ⟨fun h => Nat.dvd_of_mem_primeFactors h, fun h => p.2.mem_primeFactors h hL.ne'⟩
  have hA : HasProd (fun p : Nat.Primes => if (p : ℕ) ∣ L then a p else 1)
      (∏ p ∈ L.primeFactors, a p) := by
    have hprod : (∏ p ∈ s, if (p : ℕ) ∣ L then a p else 1) = ∏ p ∈ L.primeFactors, a p := by
      calc
        _ = ∏ p ∈ s, a p := prod_congr rfl fun p hp => ite_eq_left ((hs p).mp hp)
        _ = _ := Finset.prod_subtype_of_mem a fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [← hprod]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right ((hs p).not.mp hp))
  have hfull : HasProd (fun p : Nat.Primes => a p)
      ((∏ p ∈ L.primeFactors, a p) * ‖∑' q, g q‖) := by
    apply (hA.mul hN').congr_fun
    intro p
    by_cases h : (p : ℕ) ∣ L <;> simp [h]
  exact hfull.tprod_eq.symm

open DirichletCharacter LeanLab.BhowmikGrimmelt2026 in
/-- LEAF. Class MEDIUM. Pintz 2018 page 20, display 7.13. At the least common multiple of two
positive levels, a nonzero term satisfies the product conductor condition.
The norm is bounded by the square roots of the three conductors at the
corresponding totient scale. -/
theorem eq25_base_term_gauss_bound836 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    (¬ χ.conductor ∣ Q → eq25CharacterTerm χ₁ χ₂ n q = 0) ∧
      ‖eq25CharacterTerm χ₁ χ₂ n q‖ ≤
        Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor /
          ((q.totient : ℝ) * (Q.totient : ℝ)) := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let χ := changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
    changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hq' : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have : NeZero r₁ := ⟨hr₁.ne'⟩
  have : NeZero r₂ := ⟨hr₂.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hc : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hvanish (h : ¬ χ.conductor ∣ Q) : cChi χ (-(n : ℤ)) = 0 := by
    have hz := twisted_fiber_vanish436 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      χ.conductor_dvd_level (-(n : ℤ)) (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using h)
    simpa only [changeLevel_primitiveCharacter] using hz
  have hid : eq25CharacterTerm χ₁ χ₂ n q =
      ((q.totient : ℂ) ^ 2)⁻¹ * cChi χ (-(n : ℤ)) *
        tauConj (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁) *
        tauConj (changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂) := by
    rw [eq25_character_term_aq836, Aq,
      dite_eq_left ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩]
    dsimp only [χ]
    rw [div_eq_mul_inv]
    ring
  refine ⟨fun h => by rw [hid, hvanish h, mul_zero, zero_mul, zero_mul], ?_⟩
  by_cases hd : χ.conductor ∣ Q
  · have hbound := twisted_fiber_bound_supply443 χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive χ.conductor_dvd_level (-(n : ℤ))
      (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hd)
    rw [changeLevel_primitiveCharacter, Int.natAbs_neg, Int.natAbs_natCast] at hbound
    have htot : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
    have htot' : (0 : ℝ) < Nat.totient Q := by exact_mod_cast Nat.totient_pos.mpr hq'
    change ‖eq25CharacterTerm χ₁ χ₂ n q‖ ≤
      Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt χ.conductor / ((q.totient : ℝ) * (Q.totient : ℝ))
    rw [hid]
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (((q.totient : ℝ) ^ 2)⁻¹ *
          ((q.totient : ℝ) / Q.totient * Real.sqrt χ.conductor)) *
          Real.sqrt r₁ * Real.sqrt r₂ := by
        gcongr
        · exact tau_lift_bound443 χ₁ (Nat.dvd_lcm_left _ _)
        · exact tau_lift_bound443 χ₂ (Nat.dvd_lcm_right _ _)
      _ = _ := by
        field_simp [htot.ne', htot'.ne']
  · rw [hid, hvanish hd, mul_zero, zero_mul, zero_mul, norm_zero]
    positivity

/-- LEAF. Class MEDIUM. Pintz 2018 page 21, displays 7.16 to 7.18.
The local product in the comparison of Pintz displays 7.16 to 7.18
is bounded below by one half times q over its totient times the totient
ratio of the reduced modulus. The index is even. -/
theorem eq25_local_product_lower836 {q n : ℕ} (hq : 0 < q) (hn : Even n) :
    let Q := q / Nat.gcd q n
    (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤
      ∏ p ∈ q.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  dsimp only
  let Q := q / Nat.gcd q n
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  let u (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  let a (p : ℕ) : ℝ :=
    if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  let s := q.primeFactors.filter (fun p => ¬ p ∣ n)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 2 < p := by
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpq
    refine ⟨hprime, lt_of_le_of_ne hprime.two_le ?_⟩
    intro hp
    exact hpn (hp ▸ even_iff_two_dvd.mp hn)
  have hsubset : s ⊆ Q.primeFactors := by
    intro p hp
    obtain ⟨hpq, hpn⟩ := mem_filter.mp hp
    have hp' := (hs p hp).1
    have he : Q * Nat.gcd q n = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q n)
    have hdiv : p ∣ Q * Nat.gcd q n := he.symm ▸ Nat.dvd_of_mem_primeFactors hpq
    exact hp'.mem_primeFactors
      ((hp'.dvd_mul.mp hdiv).resolve_right (fun h => hpn (h.trans (Nat.gcd_dvd_right _ _)))) hQ.ne'
  have hφ (m : ℕ) (hm : 0 < m) :
      (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, u p := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    change (m.totient : ℝ) = (m : ℝ) * _ at h
    rw [h, mul_div_cancel_left₀ _ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')]
  have hbase : (Q.totient : ℝ) / Q ≤ ∏ p ∈ s, u p := by
    rw [hφ Q hQ]
    apply prod_le_prod_of_subset_of_le_one₀ hsubset
    · intro p hp
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp [u]
      apply sub_nonneg.mpr
      exact inv_le_one_of_one_le₀ (by linarith)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have hident :
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) =
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * ∏ p ∈ s, u p := by
    rw [hφ q hq, ← prod_mul_distrib, ← prod_mul_distrib]
    dsimp only [s]
    rw [prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    dsimp only [a, u]
    by_cases h : p ∣ n
    · simp only [ite_eq_left h, ite_eq_right (not_not_intro h)]
      have hp₀ : (p : ℝ) ≠ 0 := by linarith
      have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    · simp [h]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) / q := div_pos
    (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast hq)
  have hhalf := LeanLab.Perelli1996.prod_ge_half s (fun p hp => (hs p hp).2)
  have hmul : (1 / 2 : ℝ) * ((Q.totient : ℝ) / Q) ≤
      (∏ p ∈ q.primeFactors, a p) * ((q.totient : ℝ) / q) := by
    rw [hident]
    exact mul_le_mul hhalf hbase (by positivity)
      ((show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hhalf)
  change (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ _
  apply (le_of_mul_le_mul_right _ hφpos)
  convert hmul using 1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  field_simp

/-- LEAF. Class EASY. Pintz 2018 pages 5 and 21.
Canceling the gcd isolates the divisor in a product divisibility. -/
theorem eq25_div_gcd_dvd_right836 {a b x : ℕ} (ha : 0 < a) (h : a ∣ x * b) :
    a / Nat.gcd a b ∣ x := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [mul_comm (Nat.gcd a b) (a / Nat.gcd a b), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    mul_left_comm, mul_comm (Nat.gcd a b) (b / Nat.gcd a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  exact h

/-- LEAF. Class EASY. The first three comparisons of conductors used for Pintz page 5,
display 1.22. The reduced lcm is bounded by the product of the two reduced
levels, and each reduced level divides it. -/
theorem eq25_reduced_lcm_bounds836 {r₁ r₂ n : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let d₁ := r₁ / Nat.gcd r₁ n
    let d₂ := r₂ / Nat.gcd r₂ n
    d₁ ∣ Q ∧ d₂ ∣ Q ∧ Q ∣ d₁ * d₂ := by
  dsimp only
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  have hqpos : 0 < q := Nat.lcm_pos hr₁ hr₂
  have exact_mul {a : ℕ} : (a / Nat.gcd a n) * Nat.gcd a n = a :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd₁ : r₁ ∣ d₁ * n := by
    rw [← exact_mul (a := r₁)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hd₂ : r₂ ∣ d₂ * n := by
    rw [← exact_mul (a := r₂)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hQ : q ∣ Q * n := by
    rw [← exact_mul (a := q)]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  refine ⟨eq25_div_gcd_dvd_right836 hr₁ ((Nat.dvd_lcm_left _ _).trans hQ),
    eq25_div_gcd_dvd_right836 hr₂ ((Nat.dvd_lcm_right _ _).trans hQ), ?_⟩
  apply eq25_div_gcd_dvd_right836 hqpos
  apply Nat.lcm_dvd
  · exact hd₁.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₁ * n) d₂)
  · exact hd₂.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using dvd_mul_right (d₂ * n) d₁)

/-- LEAF. Class EASY. Pintz 2018 page 5. The two conductor quotients in display 1.22 divide the product conductor
by the conductor of a product bound and cancellation of the common gcd. -/
theorem eq25_conductor_quotients_dvd836 {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) :
    let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
    let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
    r₁ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor ∧ r₂ / Nat.gcd r₁ r₂ ∣ (χ * ψ).conductor := by
  let q := Nat.lcm r₁ r₂
  have : NeZero q := ⟨(Nat.lcm_pos hr₁ hr₂).ne'⟩
  let χ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁
  let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂
  have hc : χ.conductor = r₁ := (DirichletCharacter.conductor_changeLevel χ₁ _).trans h₁
  have hp : ψ.conductor = r₂ := (DirichletCharacter.conductor_changeLevel χ₂ _).trans h₂
  have hχ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  have hψ := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ * ψ) χ⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hc, hp] at hχ
  rw [mul_comm χ ψ, mul_assoc, mul_inv_cancel, mul_one, DirichletCharacter.conductor_inv, hp, hc] at hψ
  refine ⟨eq25_div_gcd_dvd_right836 hr₁ (hχ.trans (Nat.lcm_dvd_mul _ _)), ?_⟩
  rw [mul_comm ψ χ] at hψ
  rw [Nat.gcd_comm r₁ r₂]
  exact eq25_div_gcd_dvd_right836 hr₂ (hψ.trans (Nat.lcm_dvd_mul _ _))

open DirichletCharacter in
/-- LEAF. Class MEDIUM. Pintz 2018 page 5. The five entries of Pintz's conductor parameter in display 1.22 are
controlled by the reduced modulus and the two conductor quotients. -/
theorem eq25_conductor_scale836 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let e₁ := r₁ / Nat.gcd r₁ r₂
    let e₂ := r₂ / Nat.gcd r₁ r₂
    let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
    let U := eq25PairScale r₁ r₂ c n
    c ∣ Q → U ≤ (Q : ℝ) * e₁ * e₂ ∧ (Q : ℝ) ≤ U ^ 2 := by
  dsimp only
  intro hc
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
  have h₁₀ : 0 < e₁ := Nat.div_pos (Nat.gcd_le_left _ hr₁) hG
  have h₂₀ : 0 < e₂ := Nat.div_pos (Nat.gcd_le_right _ hr₂) hG
  obtain ⟨he₁, he₂⟩ := eq25_conductor_quotients_dvd836 hr₁ hr₂ χ₁ χ₂ h₁ h₂
  obtain ⟨hd₁, hd₂, hd₁₂⟩ := eq25_reduced_lcm_bounds836 (n := n) hr₁ hr₂
  have e₁Q : (e₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₁.trans hc)
  have e₂Q : (e₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₂.trans hc)
  have e₁one : (1 : ℝ) ≤ e₁ := by exact_mod_cast h₁₀
  have e₂one : (1 : ℝ) ≤ e₂ := by exact_mod_cast h₂₀
  have d₁Q : (d₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₁
  have d₂Q : (d₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₂
  have cQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
  have hM : (Q : ℝ) ≤ (d₁ : ℝ) * d₂ := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos
      (Nat.div_pos (Nat.gcd_le_left _ hr₁) (Nat.gcd_pos_of_pos_left _ hr₁))
      (Nat.div_pos (Nat.gcd_le_left _ hr₂) (Nat.gcd_pos_of_pos_left _ hr₂))) hd₁₂
  have cast_ratio {a b : ℕ} (ha : 0 < a) :
      ((a / Nat.gcd a b : ℕ) : ℝ) = (a : ℝ) / Nat.gcd a b := by
    apply (eq_div_iff (by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hU : eq25PairScale r₁ r₂ c n =
      max ((e₁ : ℝ) ^ 2) (max ((e₂ : ℝ) ^ 2) (max (d₁ : ℝ) (max (d₂ : ℝ) (c : ℝ)))) := by
    have he₂' : (r₂ : ℝ) / (Nat.gcd r₁ r₂ : ℝ) = (e₂ : ℝ) := by
      simpa only [e₂, G, Nat.gcd_comm r₂ r₁] using (cast_ratio (b := r₁) hr₂).symm
    unfold eq25PairScale
    rw [← div_pow, ← div_pow, Nat.gcd_comm n r₁, Nat.gcd_comm n r₂,
      ← cast_ratio (b := r₂) hr₁, he₂', ← cast_ratio (b := n) hr₁,
      ← cast_ratio (b := n) hr₂]
  rw [hU]
  constructor
  · have hQR : (0 : ℝ) ≤ Q := by positivity
    have h₀ : (Q : ℝ) ≤ (Q : ℝ) * e₁ * e₂ := by
      calc
        _ ≤ (Q : ℝ) * e₁ := le_mul_of_one_le_right hQR e₁one
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    refine max_le ?_ (max_le ?_ (max_le (d₁Q.trans h₀) (max_le (d₂Q.trans h₀) (cQ.trans h₀))))
    · calc
        (e₁ : ℝ) ^ 2 ≤ (Q : ℝ) * e₁ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₁Q (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    · calc
        (e₂ : ℝ) ^ 2 ≤ (Q : ℝ) * e₂ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₂Q (by positivity)
        _ = (Q : ℝ) * 1 * e₂ := by ring
        _ ≤ _ := by gcongr
  · rw [sq]
    exact hM.trans (mul_le_mul (by exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (by exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (by positivity) (by positivity))

open DirichletCharacter in
/-- LEAF. Class MEDIUM. Pintz 2018 page 5, displays 1.21 and 1.22.
The full native series has relative decay from the three Gauss norms
and the five conductor quantities. -/
theorem eq25_full_series_decay836 :
    ∃ C U₁ : ℝ, 0 ≤ C ∧
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
            changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
          let U := eq25PairScale r₁ r₂ c n
          U₁ ≤ U → ‖∑' q : ℕ, eq25CharacterTerm χ₁ χ₂ n q‖ ≤
            C * sing n * Real.log U ^ 2 / Real.sqrt U := by
  refine ⟨72, Real.exp 1, by norm_num, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn c U hU
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hUR : 0 < U := (Real.exp_pos 1).trans_le hU
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hQφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUR
  obtain ⟨hvanish, hbound⟩ := eq25_base_term_gauss_bound836 hr₁ hr₂ χ₁ χ₂ n
  rw [eq25_full_series_factor836 hr₁ hr₂, norm_mul]
  let R := ‖∑' t : ℕ, if q.Coprime t then
    LeanLab.Perelli1996.Series320.coefficient n t else 0‖
  change ‖eq25CharacterTerm χ₁ χ₂ n q‖ * R ≤ 72 * sing n * Real.log U ^ 2 / Real.sqrt U
  by_cases hc : c ∣ Q
  · obtain ⟨hupper, hlower⟩ := eq25_conductor_scale836 hr₁ hr₂ χ₁ χ₂ h₁ h₂ n hc
    have hcQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
    have hlogU : 1 ≤ Real.log U := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hU
    have hlogQ : Real.log Q ≤ 2 * Real.log U := by
      have h := Real.log_le_log hQR hlower
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hratiolog : (Q : ℝ) / Q.totient ≤ 6 * Real.log U := by
      have h := LeanLab.Perelli1996.TotientRatio320.ratio_le_log Q hQ
      linarith
    have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
    have hfactor₁ : (e₁ : ℝ) * G = r₁ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r₁ r₂)
    have hfactor₂ : (e₂ : ℝ) * G = r₂ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right r₁ r₂)
    have hfactor₃ : (G : ℝ) * q = (r₁ : ℝ) * r₂ := by exact_mod_cast Nat.gcd_mul_lcm r₁ r₂
    have hfactor₄ : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
    have hqq : (r₁ : ℝ) * r₂ * e₁ * e₂ = (q : ℝ) ^ 2 := by
      have h₀ : (q : ℝ) = (e₁ : ℝ) * e₂ * G := by
        apply mul_left_cancel₀ hfactor₄
        calc
          (G : ℝ) * q = (r₁ : ℝ) * r₂ := hfactor₃
          _ = ((e₁ : ℝ) * G) * ((e₂ : ℝ) * G) := by rw [hfactor₁, hfactor₂]
          _ = _ := by ring
      rw [← hfactor₁, ← hfactor₂, h₀]
      ring
    have harith : (r₁ : ℝ) * r₂ * c * U ≤ ((q : ℝ) * Q) ^ 2 := by
      calc
        _ ≤ (r₁ : ℝ) * r₂ * Q * (Q * e₁ * e₂) := by gcongr
        _ = ((r₁ : ℝ) * r₂ * e₁ * e₂) * Q ^ 2 := by ring
        _ = _ := by rw [hqq]; ring
    have hsize : Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
        ((q : ℝ) * Q) ≤ 1 / Real.sqrt U := by
      apply (div_le_div_iff₀ (mul_pos hqR hQR) hsU).mpr
      rw [one_mul]
      have hsq : (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c * Real.sqrt U) ^ 2 ≤
          ((q : ℝ) * Q) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hUR.le]
        exact harith
      exact le_of_sq_le_sq hsq (mul_nonneg hqR.le hQR.le)
    let L := ∏ p ∈ q.primeFactors,
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    have hlowerL : (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ L :=
      eq25_local_product_lower836 hq hev
    have hL : 0 ≤ L := (by positivity : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)).trans hlowerL
    have hterm : ‖eq25CharacterTerm χ₁ χ₂ n q‖ ≤
        (72 * L * Real.log U ^ 2) / Real.sqrt U := by
      calc
        _ ≤ Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
            ((q.totient : ℝ) * (Q.totient : ℝ)) := hbound
        _ = ((1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)) *
            (2 * ((Q : ℝ) / Q.totient) ^ 2) *
            (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c / ((q : ℝ) * Q)) := by
          field_simp
        _ ≤ L * (2 * (6 * Real.log U) ^ 2) * (1 / Real.sqrt U) := by gcongr
        _ = _ := by ring
    have hfull : L * R = sing n := eq25_restricted_pole_product836 hq hn
    calc
      _ ≤ (72 * L * Real.log U ^ 2 / Real.sqrt U) * R :=
        mul_le_mul_of_nonneg_right hterm (norm_nonneg _)
      _ = _ := by rw [← hfull]; ring
  · rw [hvanish hc, norm_zero, zero_mul]
    exact div_nonneg (by positivity [Lemma62Port.sing_nonneg' n]) (Real.sqrt_nonneg _)

/-- LEAF. Class EASY. Pintz 2018 pages 19 to 21, displays 7.7 and 7.9.
The local factor at the conductor lcm is the normalized count of unit
pairs. It bounds the base coefficient for primitive characters. -/
theorem eq25_base_local_bound836 {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (hr : 0 < r) (hs : 0 < s)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (n : ℕ) :
    let L := Nat.lcm r s
    ‖eq25CharacterTerm χ ψ n L‖ ≤ ∏ p ∈ L.primeFactors,
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  intro L
  have hL : 0 < L := Nat.lcm_pos hr hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [hd]
  refine (eq25_base_character_bound χ ψ n hχ hψ hd).trans_eq ?_
  rw [← pintz_residue_density758 (d + 1) n, ← sum_boole]
  ring

/-- LEAF. Class MEDIUM. Pintz 2018 page 5, display 1.20 and page 19,
display 7.7. The coprime pole product and the count of unit pairs
give the sharp bound for the native restricted series. -/
theorem eq25_secondary_sharp836 {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (hr : 0 < r) (hs : 0 < s)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (P : ℝ) (n : ℕ) (hn : 0 < n) :
    ‖eq25CutSeries χ ψ P n‖ ≤ sing n := by
  classical
  let L := Nat.lcm r s
  have hL : 0 < L := Nat.lcm_pos hr hs
  unfold eq25CutSeries
  split_ifs
  · rw [eq25_full_series_factor836 hr hs, norm_mul, ← eq25_restricted_pole_product836 hL hn]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact eq25_base_local_bound836 χ ψ hr hs hχ hψ n
  · rw [norm_zero]
    exact Lemma62Port.sing_nonneg' n

/-- LEAF. Class MEDIUM. Pintz 2018 page 5, displays 1.20 to 1.22.
The full series bounds apply unchanged to included pairs. Outside the
conductor cutoff the effective series is zero. -/
theorem eq25_secondary_coefficients836 :
    ∃ A Y : ℝ, 0 ≤ A ∧
      ∀ {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s),
        0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
        ∀ (P : ℝ) (n : ℕ), Even n → 0 < n →
          let cond := (DirichletCharacter.changeLevel (Nat.dvd_lcm_left r s) χ *
            DirichletCharacter.changeLevel (Nat.dvd_lcm_right r s) ψ).conductor
          let U := eq25PairScale r s cond n
          ‖eq25CutSeries χ ψ P n‖ ≤ sing n ∧
            (Y ≤ U → ‖eq25CutSeries χ ψ P n‖ ≤ A * sing n * Real.log U ^ 2 / Real.sqrt U) := by
  obtain ⟨A, Y, hA, hdecay⟩ := eq25_full_series_decay836
  refine ⟨A, Y, hA, ?_⟩
  intro r s χ ψ hr hs hχ hψ P n he hn cond U
  refine ⟨eq25_secondary_sharp836 χ ψ hr hs hχ hψ P n hn, fun hU => ?_⟩
  unfold eq25CutSeries
  split_ifs
  · exact hdecay r s χ ψ hr hs hχ hψ n he hn hU
  · rw [norm_zero]
    positivity [Lemma62Port.sing_nonneg' n]



open AddCircle LeanLab.ExceptionalSet.PintzAlthofer2026Bessel in
/-- LEAF. Class EASY. P0045 page 3 and Pintz ELAZ pages 243 and 245.
Parseval on any unit interval for the native phase and complex weights. -/
theorem eq25_interval_energy (M : ℕ) (a : ℕ → ℂ) (s : ℝ) :
    ∫ α in s..s + 1, ‖∑ m ∈ range (M + 1), a m * e (m * α)‖ ^ 2 =
      ∑ m ∈ range (M + 1), ‖a m‖ ^ 2 := by
  let F (α : ℝ) := ∑ m ∈ range (M + 1), a m * e (m * α)
  change (∫ α in s..s + 1, ‖F α‖ ^ 2) = _
  rw [← MinorBessel.integral_norm_sq_liftIoc]
  have h : liftIoc 1 s F = trig a M := by
    funext t
    let y := (equivIoc 1 s t : ℝ)
    have ht : (y : AddCircle (1 : ℝ)) = t := coe_equivIoc
    change F y = trig a M t
    rw [← ht]
    unfold F trig
    refine sum_congr rfl fun m _ => ?_
    rw [fourier_coe_apply]
    unfold e
    congr 2
    push_cast
    ring
  rw [h, LeanLab.ExceptionalSet.PintzAlthofer2026Sup.parseval_trig]

open LeanLab.BhowmikGrimmelt2026 in
/-- LEAF. Class EASY. Pintz 2018 page 34, display 10.14.
The argument from PintzZeroMode758 uses the native phase. The first
derivative bound and partial summation give the inverse
frequency estimate for one zero mode, including the pole. -/
theorem eq25_zero_mode_tail836 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ρ : ℂ) (hρ : ρ.re ≤ 1) {η : ℝ} (hη : η ≠ 0) (hηmax : |η| ≤ 1 / 2)
    (hγ : |ρ.im| ≤ (a : ℝ) * |η|) :
    ‖∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * e ((n : ℝ) * η)‖ ≤
      4 * (a : ℝ) ^ (ρ.re - 1) / |η| := by
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (ρ.re - 1)
  let u (n : ℕ) : ℂ := ee (ρ.im / (2 * Real.pi) * Real.log n + (n : ℝ) * η)
  let V : ℝ := 2 / |η|
  have hsplit : ∀ n ∈ Icc a b,
      (n : ℂ) ^ (ρ - 1) * e ((n : ℝ) * η) = (w n : ℂ) * u n := by
    intro n hn
    change (n : ℂ) ^ (ρ - 1) * ee ((n : ℝ) * η) = (w n : ℂ) * u n
    simpa only [w, u, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      using cpow_twist_phase508 (ha.trans (mem_Icc.mp hn).1) (ρ - 1) η
  have htail (m : ℕ) (hm : m ∈ Icc a b) : ‖∑ n ∈ Icc m b, u n‖ ≤ V := by
    have ham := (mem_Icc.mp hm).1
    have hm' : (a : ℝ) ≤ m := by exact_mod_cast ham
    have hγ' : |ρ.im| ≤ Real.pi * |η| * m := calc
      |ρ.im| ≤ (a : ℝ) * |η| := hγ
      _ = 1 * |η| * a := by ring
      _ ≤ Real.pi * |η| * m := by
        gcongr
        linarith [Real.pi_gt_three]
    exact log_phase_tail_kl508 hη hηmax (ha.trans ham) (mem_Icc.mp hm).2 hγ'
  have hinterval (m : ℕ) : Icc m b = Ico m (b + 1) := by ext n; simp
  have htail' (m : ℕ) (hm : m ∈ Icc a b) : ‖∑ n ∈ Ico m (b + 1), u n‖ ≤ V :=
    hinterval m ▸ htail m hm
  have hw (m : ℕ) : 0 ≤ w m := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hstep (m : ℕ) (hm : m ∈ Ico a b) : w (m + 1) ≤ w m := by
    have hm₁ : (0 : ℝ) < m := by exact_mod_cast ha.trans (mem_Ico.mp hm).1
    exact Real.rpow_le_rpow_of_nonpos hm₁ (by exact_mod_cast Nat.le_succ m) (sub_nonpos.mpr hρ)
  have hmain : ‖(w a : ℂ) * ∑ n ∈ Ico a (b + 1), u n‖ ≤ w a * V := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (htail' a (mem_Icc.mpr ⟨le_rfl, hab⟩)) (hw a)
  have herr : ‖∑ m ∈ Ico a b, ((w (m + 1) : ℂ) - (w m : ℂ)) *
        ∑ n ∈ Ico (m + 1) (b + 1), u n‖ ≤ (w a - w b) * V := by
    calc
      _ ≤ ∑ m ∈ Ico a b, (w m - w (m + 1)) * V := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
        have hm' := mem_Ico.mp hm
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hstep m hm)), neg_sub]
        exact mul_le_mul_of_nonneg_left (htail' (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
          (sub_nonneg.mpr (hstep m hm))
      _ = (w a - w b) * V := by
        rw [← sum_mul]
        congr 1
        calc
          (∑ m ∈ Ico a b, (w m - w (m + 1))) =
              -(∑ m ∈ Ico a b, (w (m + 1) - w m)) := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun m _ => (neg_sub _ _).symm
          _ = w a - w b := by rw [telescope_aux508 w a b hab, neg_sub]
  rw [sum_congr rfl hsplit, hinterval a, abel_identity_aux508 w u (b + 1) (b - a) a (by omega),
    Nat.add_sub_cancel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ w a * V + (w a - w b) * V := add_le_add hmain herr
    _ ≤ w a * V + w a * V := by
      gcongr
      exact sub_le_self _ (hw b)
    _ = _ := by dsimp [w, V]; ring

/-- LEAF. Class EASY. Pintz 2018 page 34, display 10.14.
At bounded height the inverse frequency bound extends to every nonzero
frequency of magnitude at most one half. The initial segment below
the height divided by the frequency is bounded term by term. -/
theorem eq25_bounded_zero_mode_tail836 {a b : ℕ} (ha : 1 ≤ a)
    (ρ : ℂ) (hρ : ρ.re ≤ 1) {T η : ℝ} (hT : |ρ.im| ≤ T)
    (hη : η ≠ 0) (hηmax : |η| ≤ 1 / 2) :
    ‖∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * e ((n : ℝ) * η)‖ ≤ (T + 5) / |η| := by
  classical
  let cutoff := ⌈|ρ.im| / |η|⌉₊
  let f (n : ℕ) := (n : ℂ) ^ (ρ - 1) * e ((n : ℝ) * η)
  have hηpos : 0 < |η| := abs_pos.mpr hη
  have hcut : |ρ.im| ≤ (cutoff : ℝ) * |η| := (div_le_iff₀ hηpos).mp (Nat.le_ceil _)
  have hceil : (cutoff : ℝ) ≤ |ρ.im| / |η| + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnorm (n : ℕ) (hn : a ≤ n) : ‖f n‖ ≤ 1 := by
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast ha.trans hn
    have he (x : ℝ) : ‖e x‖ = 1 := by
      unfold e
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    dsimp [f]
    rw [norm_mul, he, mul_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith only [hn₁]), Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (sub_nonpos.mpr hρ)
  have hsmall : ‖∑ n ∈ (Icc a b).filter (· < cutoff), f n‖ ≤ (cutoff : ℝ) := by
    calc
      _ ≤ ∑ n ∈ (Icc a b).filter (· < cutoff), ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (Icc a b).filter (· < cutoff), (1 : ℝ) :=
        sum_le_sum fun n hn => hnorm n (mem_Icc.mp (mem_filter.mp hn).1).1
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast ((Finset.card_le_card (show (Icc a b).filter (· < cutoff) ⊆ range cutoff
          from fun n hn => mem_range.mpr (mem_filter.mp hn).2)).trans_eq (card_range cutoff))
  have hset : (Icc a b).filter (fun n => ¬ n < cutoff) = Icc (max a cutoff) b := by
    ext n
    simp [and_assoc, and_comm, and_left_comm]
  have hlarge : ‖∑ n ∈ (Icc a b).filter (fun n => ¬ n < cutoff), f n‖ ≤ 4 / |η| := by
    rw [hset]
    by_cases hb : max a cutoff ≤ b
    · have hcast : (cutoff : ℝ) ≤ (max a cutoff : ℕ) := by exact_mod_cast le_max_right a cutoff
      have hg := hcut.trans (mul_le_mul_of_nonneg_right hcast hηpos.le)
      have hmode := eq25_zero_mode_tail836 (ha.trans (le_max_left a cutoff)) hb ρ hρ hη hηmax hg
      apply hmode.trans
      have hclosed : (1 : ℝ) ≤ (max a cutoff : ℕ) := by exact_mod_cast ha.trans (le_max_left a cutoff)
      have hp := Real.rpow_le_one_of_one_le_of_nonpos hclosed (sub_nonpos.mpr hρ)
      exact div_le_div_of_nonneg_right (by linarith only [hp]) hηpos.le
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hb), sum_empty, norm_zero]
      positivity
  change ‖∑ n ∈ Icc a b, f n‖ ≤ _
  rw [← sum_filter_add_sum_filter_not _ (fun n => n < cutoff)]
  refine (norm_add_le _ _).trans ((add_le_add hsmall hlarge).trans ?_)
  have hbound := add_le_add hceil (le_refl (4 / |η|))
  refine hbound.trans ?_
  apply (le_div_iff₀ hηpos).mpr
  have eq : (|ρ.im| / |η| + 1 + 4 / |η|) * |η| = |ρ.im| + |η| + 4 := by
    field_simp
  rw [eq]
  linarith only [hT, hηmax]

/-- LEAF. Class EASY. Pintz 2018 pages 34 and 35, displays 10.14 and 10.19.
For two bounded height modes the two outer parts of a centered period
cost at most twice the square of the mode tail constant over the width. -/
theorem eq25_centered_pair_tail836 {a b n : ℕ} (ha : 1 ≤ a) (ρ ω : ℂ)
    (hρ : ρ.re ≤ 1) (hω : ω.re ≤ 1) {T δ : ℝ}
    (hTρ : |ρ.im| ≤ T) (hTω : |ω.im| ≤ T) (hδ : 0 < δ) (hδh : δ ≤ 1 / 2) :
    let mode (z : ℂ) (η : ℝ) := ∑ m ∈ Icc a b, (m : ℂ) ^ (z - 1) * e (m * η)
    let f (η : ℝ) := mode ρ η * mode ω η * e (-(n * η))
    ‖(∫ η in -(1 / 2 : ℝ)..(1 / 2 : ℝ), f η) - (∫ η in -δ..δ, f η)‖ ≤
      2 * (T + 5) ^ 2 / δ := by
  intro mode f
  have hcont : Continuous f := by
    unfold f mode e
    fun_prop
  have hT0 := (abs_nonneg ρ.im).trans hTρ
  have hpoint {η : ℝ} (hη : η ≠ 0) (hle : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ (T + 5) ^ 2 / |η| ^ 2 := by
    have h1 := eq25_bounded_zero_mode_tail836 (b := b) ha ρ hρ hTρ hη hle
    have h2 := eq25_bounded_zero_mode_tail836 (b := b) ha ω hω hTω hη hle
    have he : ‖e (-(n * η))‖ = 1 := by
      unfold e
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    change ‖mode ρ η * mode ω η * e (-(n * η))‖ ≤ _
    rw [norm_mul, norm_mul, he, mul_one]
    calc
      _ ≤ ((T + 5) / |η|) * ((T + 5) / |η|) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hzero : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
    rw [Set.uIcc_of_le hδh]
    exact fun h => hδ.not_ge h.1
  have hbound (g : ℝ → ℝ) (hg : Continuous g)
      (h : ∀ η ∈ Set.Icc δ (1 / 2), g η ≤ (T + 5) ^ 2 / η ^ 2) :
      (∫ η in δ..(1 / 2 : ℝ), g η) ≤ (T + 5) ^ 2 / δ := by
    calc
      _ ≤ ∫ η in δ..(1 / 2 : ℝ), (T + 5) ^ 2 * η ^ (-2 : ℤ) := by
        apply intervalIntegral.integral_mono_on hδh (hg.intervalIntegrable _ _)
          ((intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hzero)).const_mul _)
        intro η hη
        simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using h η hη
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_zpow (n := -2) (Or.inr ⟨by decide, hzero⟩)]
        norm_num [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (sq_nonneg _)
  have hpositive (η : ℝ) (hη : η ∈ Set.Icc δ (1 / 2)) : 0 < η := hδ.trans_le hη.1
  have hpos :
      ‖∫ η in δ..(1 / 2 : ℝ), f η‖ ≤ (T + 5) ^ 2 / δ :=
    (intervalIntegral.norm_integral_le_integral_norm hδh).trans
      (hbound _ hcont.norm fun η hη => by
        simpa only [abs_of_pos (hpositive η hη)] using
          hpoint (η := η) (hpositive η hη).ne'
          (by simpa only [abs_of_pos (hpositive η hη)] using hη.2))
  have hneg :
      ‖∫ η in -(1 / 2 : ℝ)..-δ, f η‖ ≤ (T + 5) ^ 2 / δ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (neg_le_neg hδh)).trans ?_
    rw [← intervalIntegral.integral_comp_neg (a := δ) (b := (1 / 2 : ℝ))]
    apply hbound _ (hcont.comp continuous_neg).norm
    intro η hη
    simpa only [Function.comp_apply, abs_neg, abs_of_pos (hpositive η hη)] using
      hpoint (η := -η) (neg_ne_zero.mpr (hpositive η hη).ne')
        (by simpa only [abs_neg, abs_of_pos (hpositive η hη)] using hη.2)
  have hsplit :
      (∫ η in -(1 / 2 : ℝ)..(1 / 2 : ℝ), f η) - (∫ η in -δ..δ, f η) =
        (∫ η in -(1 / 2 : ℝ)..-δ, f η) + (∫ η in δ..(1 / 2 : ℝ), f η) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-(1 / 2 : ℝ)) δ) (hcont.intervalIntegrable δ (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-(1 / 2 : ℝ)) (-δ)) (hcont.intervalIntegrable (-δ) δ)]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hneg hpos).trans_eq (by ring))

/-- LEAF. Class EASY. Pintz 2018 pages 7 and 33, displays 2.2 and 10.4.
The row of reduced numerators in the original cells gives exactly the
modulus coefficient. The numerator at the period endpoint represents
zero at modulus one. -/
theorem eq25_cell_coefficient_row836 {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (d n : ℕ) :
    (∑ a ∈ (Icc 1 (d + 1)).filter (fun a => a.Coprime (d + 1)),
      eq25CellCoefficient836 (d, a) χ * eq25CellCoefficient836 (d, a) ψ *
        e (-(n * ((a : ℝ) / (d + 1))))) = eq25CharacterTerm χ ψ n (d + 1) := by
  classical
  let q := d + 1
  let f (a : ℕ) :=
    if a.Coprime q then
      eq25CellCoefficient836 (d, a) χ * eq25CellCoefficient836 (d, a) ψ *
        e (-(n * ((a : ℝ) / (d + 1))))
    else 0
  have hq : 0 < q := Nat.succ_pos _
  have hends : f q = f 0 := by
    have he : e (-(n * ((q : ℝ) / (d + 1)))) = e (-(n * ((0 : ℝ) / (d + 1)))) := by
      have hqR : (d : ℝ) + 1 ≠ 0 := by positivity
      have hcenter : (q : ℝ) / (d + 1) = 1 := by
        push_cast [q]
        exact div_self hqR
      rw [hcenter]
      simp only [mul_one, zero_div, mul_zero, neg_zero]
      have hphase : e (-(n : ℝ)) = 1 := by
        unfold e
        have h := Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
        push_cast at h ⊢
        convert h using 1
        congr 1
        ring
      rw [hphase]
      simp [e]
    have hC {u : ℕ} (θ : DirichletCharacter ℂ u) :
        eq25CellCoefficient836 (d, q) θ = eq25CellCoefficient836 (d, 0) θ := by
      unfold eq25CellCoefficient836
      simp only [q, Nat.cast_zero, ZMod.natCast_self]
    unfold f
    have hcop : q.Coprime q ↔ (0 : ℕ).Coprime q := by simp [Nat.coprime_self]
    simp only [hcop, hC, he, Nat.cast_zero]
  have hI : Icc 1 q = Ico 1 (q + 1) := by ext a; simp
  have hrows : (∑ a ∈ Icc 1 q, f a) = ∑ a ∈ range q, f a := by
    rw [hI, sum_Ico_succ_top hq, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, hends, add_comm]
  rw [sum_filter]
  change (∑ a ∈ Icc 1 q, f a) = _
  rw [hrows, ← sum_filter]
  by_cases h : r ∣ d + 1 ∧ s ∣ d + 1
  · rw [eq25_character_term_shifted χ ψ n h.1 h.2]
    apply sum_congr rfl
    intro a _
    dsimp [q, eq25CellCoefficient836]
    rw [dite_eq_left h.1, dite_eq_left h.2]
    rw [← mul_div_assoc (n : ℝ) (a : ℝ) ((d : ℝ) + 1)]
  · rw [eq25CharacterTerm, dite_eq_right h]
    apply sum_eq_zero
    intro a _
    unfold eq25CellCoefficient836
    dsimp only
    by_cases hr : r ∣ d + 1
    · have hs : ¬ s ∣ d + 1 := fun hs => h ⟨hr, hs⟩
      simp [hr, hs]
    · simp [hr]

/-- LEAF. Class MEDIUM. Pintz 2018 page 33, display 10.4.
The ordered pair contribution is a sum over denominators. Each row
is the centered short integral times the native modulus coefficient. -/
theorem eq25_short_pair_centered836 {X P : ℝ} (hX : 0 < X) (hP : 0 ≤ P)
    {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) (u v : ℝ → ℂ) :
    eq25ShortPair836 χ ψ X P n u v =
      ∑ d ∈ range ⌊P⌋₊, eq25CharacterTerm χ ψ n (d + 1) *
        (∫ η in -(P / (X * (d + 1)))..(P / (X * (d + 1))),
          u η * v η * e (-(n * η))) := by
  classical
  unfold eq25ShortPair836 eq25ArcIndices
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  have hdP : d + 1 ≤ ⌊P⌋₊ := Nat.succ_le_of_lt (mem_range.mp hd)
  let g (a : ℕ) := ∫ α in eq25ArcCell X P (d, a),
    eq25CellCoefficient836 (d, a) χ * u (α - (a : ℝ) / (d + 1)) *
      (eq25CellCoefficient836 (d, a) ψ * v (α - (a : ℝ) / (d + 1))) * e (-(n * α))
  let I := ∫ η in -(P / (X * (d + 1)))..(P / (X * (d + 1))), u η * v η * e (-(n * η))
  change (∑ a ∈ Icc 1 ⌊P⌋₊, if a ≤ d + 1 ∧ a.Coprime (d + 1) then g a else 0) =
    eq25CharacterTerm χ ψ n (d + 1) * I
  have hrestrict : (∑ a ∈ Icc 1 ⌊P⌋₊,
      if a ≤ d + 1 ∧ a.Coprime (d + 1) then g a else 0) =
      ∑ a ∈ (Icc 1 (d + 1)).filter (fun a => a.Coprime (d + 1)), g a := by
    rw [sum_filter]
    rw [← sum_subset (Icc_subset_Icc_right hdP) (f := fun a =>
      if a ≤ d + 1 ∧ a.Coprime (d + 1) then g a else 0)]
    · apply sum_congr rfl
      intro a ha
      simp only [(mem_Icc.mp ha).2, true_and]
    · intro a ha hb
      have hnot : ¬ a ≤ d + 1 := fun h => hb (mem_Icc.mpr ⟨(mem_Icc.mp ha).1, h⟩)
      simp [hnot]
  rw [hrestrict, ← eq25_cell_coefficient_row836 χ ψ d n, sum_mul]
  apply sum_congr rfl
  intro a _
  exact eq25_cell_pair_translate836 hX hP (d, a) χ ψ n u v

open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 pages 19 and 35, displays 7.7 and 10.21.
The base coefficient is bounded by twice one plus the logarithm of the
conductor lcm. -/
theorem eq25_base_log_bound836 {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) :
    ‖eq25CharacterTerm χ₁ χ₂ n (Nat.lcm r₁ r₂)‖ ≤
      2 * (1 + Real.log (Nat.lcm r₁ r₂)) := by
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  calc
    _ ≤ ∏ p ∈ L.primeFactors,
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 :=
      eq25_base_local_bound836 χ₁ χ₂ hr₁ hr₂ h₁ h₂ n
    _ ≤ ∏ p ∈ L.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        split_ifs
        · exact div_nonneg (by linarith) (by linarith)
        · apply sub_nonneg.mpr
          rw [div_le_one (pow_pos (by linarith) 2)]
          nlinarith
      · intro p hp
        split_ifs
        · exact le_rfl
        · have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          calc
            1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) := sub_le_self _ (by positivity)
            _ ≤ (p : ℝ) / ((p : ℝ) - 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    _ = (L : ℝ) / L.totient := (TotientRatio320.ratio_eq_product L hL).symm
    _ ≤ 2 * (1 + Real.log L) := TotientRatio320.ratio_le_log L hL

open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 page 35, display 10.21.
The arithmetic tail in Pintz display 10.21 over an arbitrary finite set of
cofactors. The constant is uniform in the two levels, the index and the cutoff. -/
theorem eq25_coefficient_tail836 :
    ∃ K : ℝ, 0 < K ∧ ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
        (χ₂ : DirichletCharacter ℂ r₂),
      0 < r₁ → 0 < r₂ → ∀ n : ℕ, 0 < n → ∀ P : ℝ, 0 < P →
      ∀ s : Finset ℕ, (∀ t ∈ s, P < (t : ℝ)) →
        (∑ t ∈ s, ‖eq25CharacterTerm χ₁ χ₂ n (Nat.lcm r₁ r₂ * t)‖) ≤
          ‖eq25CharacterTerm χ₁ χ₂ n (Nat.lcm r₁ r₂)‖ *
            (K / P * ((n : ℝ) * n.divisors.card / n.totient)) := by
  obtain ⟨K, hK, htail⟩ := InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ n hn P hP s hs
  let L := Nat.lcm r₁ r₂
  have ht (t : ℕ) (hts : t ∈ s) : 0 < t := by
    exact_mod_cast hP.trans (hs t hts)
  change (∑ t ∈ s, ‖eq25CharacterTerm χ₁ χ₂ n (L * t)‖) ≤ _
  calc
    _ ≤ ‖eq25CharacterTerm χ₁ χ₂ n L‖ * ∑ t ∈ s, ‖Series320.coefficient n t‖ := by
      rw [mul_sum]
      exact sum_le_sum fun t _ => eq25_cofactor_norm_le836 hr₁ hr₂ χ₁ χ₂ n t
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∑ q ∈ s, 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) :=
          sum_le_sum fun t hts => Ramanujan400.norm_weighted_ramanujanSum_le t n (ht t hts)
        _ ≤ _ := Tail320.finite_totient_tail n hn P K hP htail s
          (fun t hts => ⟨ht t hts, hs t hts⟩)

open LeanLab.Perelli1996 in
/-- LEAF. Class EASY. Pintz 2018 page 35, display 10.21.
If the relative cutoff is X to the power ε, the coefficient tail is at
most a constant times X to the power minus ε over two. This is the
coefficient estimate in Pintz display 10.21 before multiplying by the energy. -/
theorem eq25_large_cofactor_tail836 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 2 ≤ X →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
      0 < r₁ → 0 < r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive → (Nat.lcm r₁ r₂ : ℝ) ≤ X →
      ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X →
      ∀ s : Finset ℕ, (∀ t ∈ s, X ^ ε < (t : ℝ)) →
        (∑ t ∈ s, ‖eq25CharacterTerm χ₁ χ₂ n (Nat.lcm r₁ r₂ * t)‖) ≤ C * X ^ (-ε / 2) := by
  obtain ⟨K, hK, htail⟩ := eq25_coefficient_tail836
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 / ε))
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_left 1 (4 / ε)).trans hk.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkinv : ((k : ℝ)⁻¹) ≤ ε / 4 := by
    have hle : (4 : ℝ) / ε ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have h : (4 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hle
    rw [← one_div, div_le_iff₀ hkpos]
    nlinarith
  obtain ⟨D, hD, hdivcount⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk₁
  let A : ℝ := 1 + 8 / ε
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4 * K * D * A ^ 2, by positivity, ?_⟩
  intro X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ hLX n hn hnX s hs
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hbase : ‖eq25CharacterTerm χ₁ χ₂ n L‖ ≤ 2 * (1 + Real.log X) := by
    have hlog := Real.log_le_log (show (0 : ℝ) < L by exact_mod_cast hL) hLX
    linarith [eq25_base_log_bound836 χ₁ χ₂ hr₁ hr₂ h₁ h₂ n]
  have hnlog : (n : ℝ) / n.totient ≤ 2 * (1 + Real.log X) := by
    have h₀ := TotientRatio320.ratio_le_log n hn
    have h₁' := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast hn) hnX
    linarith
  have hnD : (n.divisors.card : ℝ) ≤ D * X ^ (ε / 4) := by
    calc
      _ ≤ D * (n : ℝ) ^ ((k : ℝ)⁻¹) := hdivcount n hn
      _ ≤ D * X ^ ((k : ℝ)⁻¹) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX₁ hkinv) hD.le
  have hlog : 1 + Real.log X ≤ A * X ^ (ε / 8) := by
    have hlog := Real.log_le_rpow_div hX₀.le (show 0 < ε / 8 by positivity)
    have hp : 1 ≤ X ^ (ε / 8) := Real.one_le_rpow hX₁ (by positivity)
    have hε₀ : ε ≠ 0 := hε.ne'
    have hId : X ^ (ε / 8) / (ε / 8) = (8 / ε) * X ^ (ε / 8) := by field_simp
    rw [hId] at hlog
    dsimp only [A]
    nlinarith
  calc
    _ ≤ ‖eq25CharacterTerm χ₁ χ₂ n L‖ *
        (K / X ^ ε * ((n : ℝ) * n.divisors.card / n.totient)) :=
      htail r₁ r₂ χ₁ χ₂ hr₁ hr₂ n hn (X ^ ε) (Real.rpow_pos_of_pos hX₀ ε) s hs
    _ = K * ‖eq25CharacterTerm χ₁ χ₂ n L‖ *
        ((n : ℝ) / n.totient) * (n.divisors.card : ℝ) / X ^ ε := by ring
    _ ≤ K * (2 * (1 + Real.log X)) * (2 * (1 + Real.log X)) *
        (D * X ^ (ε / 4)) / X ^ ε := by
      gcongr
      all_goals have := Real.log_nonneg hX₁; positivity
    _ ≤ K * (2 * (A * X ^ (ε / 8))) * (2 * (A * X ^ (ε / 8))) *
        (D * X ^ (ε / 4)) / X ^ ε := by
      gcongr
      all_goals have := Real.log_nonneg hX₁; positivity
    _ = _ := by
      have he : X ^ (ε / 8) * X ^ (ε / 8) * X ^ (ε / 4) / X ^ ε = X ^ (-ε / 2) := by
        rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀, ← Real.rpow_sub hX₀]
        congr 1
        ring
      rw [← he]
      ring

open LeanLab.Perelli1996 in
/-- LEAF. Class MEDIUM. Pintz 2018 page 35, display 10.19.
The cofactor weighted coefficient sum is bounded by any positive power
of the scale with a constant depending on that power. -/
theorem eq25_weighted_cofactor_sum836 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        0 < r₁ → 0 < r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        (Nat.lcm r₁ r₂ : ℝ) ≤ X → ∀ n : ℕ, 0 < n → n ≤ X →
        ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t ∧ t ≤ X) →
          (∑ t ∈ s, (t : ℝ) * ‖eq25CharacterTerm χ₁ χ₂ n (Nat.lcm r₁ r₂ * t)‖) ≤
            C * (X : ℝ) ^ ε := by
  obtain ⟨K, hK, hKsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (4 / ε))
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_left 1 (4 / ε)).trans hk.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkinv : ((k : ℝ)⁻¹) ≤ ε / 4 := by
    have hle : (4 : ℝ) / ε ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have h := (div_le_iff₀ hε).mp hle
    rw [← one_div, div_le_iff₀ hkpos]
    nlinarith
  obtain ⟨D, hD, hDcount⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk₁
  let A : ℝ := 1 + 4 / ε
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4 * K * D * A ^ 3, by positivity, ?_⟩
  intro X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ hLX n hn hnX s hs
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let kRed (t : ℕ) := t / Nat.gcd t n
  let pair (t : ℕ) := (Nat.gcd t n, kRed t)
  let F (p : ℕ × ℕ) : ℝ := 1 / (p.2.totient : ℝ)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog₀ := Real.log_nonneg hX₁
  have hinj : Set.InjOn pair s := by
    intro t ht u hu htu
    have ht' := Nat.div_mul_cancel (Nat.gcd_dvd_left t n)
    have hu' := Nat.div_mul_cancel (Nat.gcd_dvd_left u n)
    change kRed t * Nat.gcd t n = t at ht'
    change kRed u * Nat.gcd u n = u at hu'
    exact ht'.symm.trans ((congrArg (fun p : ℕ × ℕ => p.2 * p.1) htu).trans hu')
  have hmap : s.image pair ⊆ n.divisors ×ˢ Icc 1 X := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    have ht₀ : 0 < t := (hs t ht).1
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn.ne'⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.gcd_le_left _ ht₀) (Nat.gcd_pos_of_pos_left _ ht₀)
    · exact (Nat.div_le_self _ _).trans (hs t ht).2
  have hsum : (∑ t ∈ s, F (pair t)) ≤ (n.divisors.card : ℝ) * (K * (1 + Real.log X)) := by
    calc
      _ = ∑ p ∈ s.image pair, F p := (sum_image hinj).symm
      _ ≤ ∑ p ∈ n.divisors ×ˢ Icc 1 X, F p :=
        sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => by dsimp [F]; positivity)
      _ = (n.divisors.card : ℝ) * ∑ u ∈ Icc 1 X, (1 : ℝ) / u.totient := by
        rw [sum_product]
        simp [F, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKsum X) (Nat.cast_nonneg _)
  let base := ‖eq25CharacterTerm χ₁ χ₂ n L‖
  have hbase0 : 0 ≤ base := norm_nonneg _
  have hbase : base ≤ 2 * (1 + Real.log X) := by
    have hlog := Real.log_le_log (show (0 : ℝ) < L by exact_mod_cast hL) hLX
    linarith [eq25_base_log_bound836 χ₁ χ₂ hr₁ hr₂ h₁ h₂ n]
  have htermWeighted (t : ℕ) (ht : t ∈ s) :
      (t : ℝ) * ‖eq25CharacterTerm χ₁ χ₂ n (L * t)‖ ≤
        (base * (2 * (1 + Real.log X))) * F (pair t) := by
    have ht₀ : 0 < t := (hs t ht).1
    have htr : (0 : ℝ) < t := by exact_mod_cast ht₀
    have hratio : (t : ℝ) / t.totient ≤ 2 * (1 + Real.log X) := by
      have hle : (t : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hs t ht).2
      have hlog := Real.log_le_log htr hle
      linarith [TotientRatio320.ratio_le_log t ht₀]
    have hcoeff := Ramanujan400.norm_weighted_ramanujanSum_le t n ht₀
    change ‖Series320.coefficient n t‖ ≤ 1 / ((t.totient : ℝ) * (kRed t).totient) at hcoeff
    have hf : 0 ≤ F (pair t) := by dsimp [F]; positivity
    calc
      _ ≤ (t : ℝ) * (base * ‖Series320.coefficient n t‖) :=
        mul_le_mul_of_nonneg_left (eq25_cofactor_norm_le836 hr₁ hr₂ χ₁ χ₂ n t) htr.le
      _ ≤ (t : ℝ) * (base * (1 / ((t.totient : ℝ) * (kRed t).totient))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hbase0) htr.le
      _ = base * ((t : ℝ) / t.totient) * F (pair t) := by dsimp [F, pair]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hbase0) hf
  have htau : (n.divisors.card : ℝ) ≤ D * (X : ℝ) ^ (ε / 4) := by
    calc
      _ ≤ D * (n : ℝ) ^ ((k : ℝ)⁻¹) := hDcount n hn
      _ ≤ D * (X : ℝ) ^ ((k : ℝ)⁻¹) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX₁ hkinv) hD.le
  have hlog : 1 + Real.log X ≤ A * (X : ℝ) ^ (ε / 4) := by
    have hl := Real.log_le_rpow_div hX₀.le (show 0 < ε / 4 by positivity)
    have hp : 1 ≤ (X : ℝ) ^ (ε / 4) := Real.one_le_rpow hX₁ (by positivity)
    have hid : (X : ℝ) ^ (ε / 4) / (ε / 4) = (4 / ε) * (X : ℝ) ^ (ε / 4) := by field_simp
    rw [hid] at hl
    dsimp [A]
    nlinarith
  calc
    _ ≤ ∑ t ∈ s, (base * (2 * (1 + Real.log X))) * F (pair t) := sum_le_sum htermWeighted
    _ = base * (2 * (1 + Real.log X)) * ∑ t ∈ s, F (pair t) := by rw [mul_sum]
    _ ≤ base * (2 * (1 + Real.log X)) * ((n.divisors.card : ℝ) * (K * (1 + Real.log X))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * K * base) * ((1 + Real.log X) ^ 2 * (n.divisors.card : ℝ)) := by ring
    _ ≤ (2 * K * (2 * (1 + Real.log X))) *
        ((1 + Real.log X) ^ 2 * (n.divisors.card : ℝ)) := by gcongr
    _ ≤ (2 * K * (2 * (A * (X : ℝ) ^ (ε / 4)))) *
        ((A * (X : ℝ) ^ (ε / 4)) ^ 2 * (D * (X : ℝ) ^ (ε / 4))) := by gcongr
    _ = _ := by
      have hp : (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) *
          (X : ℝ) ^ (ε / 4) = (X : ℝ) ^ ε := by
        rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀, ← Real.rpow_add hX₀]
        congr 1
        ring
      rw [← hp]
      ring

/-- LEAF. Class EASY. Pintz 2018 page 33, display 10.10.
The squared energy of a single mode over one period is at most the
top summation endpoint. -/
theorem eq25_zero_mode_energy836 (X : ℕ) (ε : ℝ) (ρ : ℂ) (hρ : ρ.re ≤ 1) (s : ℝ) :
    (∫ η in s..s + 1, ‖eq25ZeroMode836 X ε ρ η‖ ^ 2) ≤ X := by
  let a := ⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1
  let coeff (m : ℕ) : ℂ := if a ≤ m then (m : ℂ) ^ (ρ - 1) else 0
  have hmode (η : ℝ) :
      eq25ZeroMode836 X ε ρ η = ∑ m ∈ range (X + 1), coeff m * e (m * η) := by
    unfold eq25ZeroMode836
    simp only [coeff, ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext m
    simp [a, and_comm]
  simp_rw [hmode]
  rw [eq25_interval_energy]
  have hzero : coeff 0 = 0 := by simp [coeff, a]
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos X)), hzero, norm_zero]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  calc
    _ ≤ ∑ _m ∈ (range (X + 1)).erase 0, (1 : ℝ) := by
      apply sum_le_sum
      intro m hm
      unfold coeff
      split_ifs with hma
      · have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hm).1
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hm₁),
          Complex.sub_re, Complex.one_re]
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hm₁ (sub_nonpos.mpr hρ)
        nlinarith only [hpow, Real.rpow_nonneg (Nat.cast_nonneg m) (ρ.re - 1),
          mul_nonneg (sub_nonneg.mpr hpow)
            (show 0 ≤ 1 + (m : ℝ) ^ (ρ.re - 1) by positivity)]
      · norm_num
    _ = X := by
      rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_range.mpr (Nat.succ_pos X)), card_range]
      simp

/-- LEAF. Class EASY. Pintz 2018 page 35, display 10.20.
The integral of the absolute product on any subinterval of a period
is bounded by the top summation endpoint. -/
theorem eq25_mixed_mode_energy836 (X : ℕ) (ε : ℝ) (ρ ω : ℂ)
    (hρ : ρ.re ≤ 1) (hω : ω.re ≤ 1) {s lo hi : ℝ}
    (hlo : s ≤ lo) (hmid : lo ≤ hi) (hhi : hi ≤ s + 1) :
    (∫ η in lo..hi, ‖eq25ZeroMode836 X ε ρ η * eq25ZeroMode836 X ε ω η‖) ≤ X := by
  have hcont (z : ℂ) : Continuous (eq25ZeroMode836 X ε z) := by
    unfold eq25ZeroMode836 e
    fun_prop
  let g (z : ℂ) (η : ℝ) := ‖eq25ZeroMode836 X ε z η‖ ^ 2
  have hgc (z : ℂ) : Continuous (g z) := (hcont z).norm.pow 2
  have henergy (z : ℂ) (hz : z.re ≤ 1) : (∫ η in lo..hi, g z η) ≤ X :=
    (intervalIntegral.integral_mono_interval hlo hmid hhi
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hgc z).intervalIntegrable _ _)).trans
      (eq25_zero_mode_energy836 X ε z hz s)
  calc
    _ ≤ ∫ η in lo..hi, (g ρ η + g ω η) / 2 := by
      apply intervalIntegral.integral_mono_on hmid
        (((hcont ρ).mul (hcont ω)).norm.intervalIntegrable _ _)
        ((((hgc ρ).add (hgc ω)).div_const 2).intervalIntegrable _ _)
      intro η _
      change ‖eq25ZeroMode836 X ε ρ η * eq25ZeroMode836 X ε ω η‖ ≤
        (g ρ η + g ω η) / 2
      rw [norm_mul]
      unfold g
      nlinarith only [sq_nonneg (‖eq25ZeroMode836 X ε ρ η‖ - ‖eq25ZeroMode836 X ε ω η‖)]
    _ = ((∫ η in lo..hi, g ρ η) + (∫ η in lo..hi, g ω η)) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        ((hgc ρ).intervalIntegrable _ _) ((hgc ω).intervalIntegrable _ _)]
    _ ≤ X := by linarith [henergy ρ hρ, henergy ω hω]

/-- LEAF. Class EASY. Pintz 2018 pages 35 and 36, displays 10.22 and 10.23.
The native pair integrand has period one. -/
theorem eq25_mode_pair_periodic836 (X : ℕ) (n : ℕ) (ε : ℝ) (ρ ω : ℂ) :
    Function.Periodic (fun η =>
      eq25ZeroMode836 X ε ρ η * eq25ZeroMode836 X ε ω η * e (-(n * η))) 1 := by
  have he (m : ℕ) (η : ℝ) : e ((m : ℝ) * η + m) = e (m * η) := by
    unfold e
    rw [show (2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal ((m : ℝ) * η + m) =
        (2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal ((m : ℝ) * η) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add]
    have hm := Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
    push_cast at hm
    rw [hm, mul_one]
  have hm (z : ℂ) (η : ℝ) : eq25ZeroMode836 X ε z (η + 1) = eq25ZeroMode836 X ε z η := by
    unfold eq25ZeroMode836
    apply sum_congr rfl
    intro m _
    rw [mul_add, mul_one, he]
  intro η
  simp only [hm]
  congr 1
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (-(n * (η + 1))) =
      (2 * (Real.pi : ℂ) * Complex.I) * Complex.ofReal (-(n * η)) +
        (-(n : ℂ)) * 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
  have hn := Complex.exp_int_mul_two_pi_mul_I (-(n : ℤ))
  push_cast at hn
  rw [mul_assoc (-(n : ℂ)) 2 (Real.pi : ℂ),
    mul_assoc (-(n : ℂ)) (2 * (Real.pi : ℂ)) Complex.I, hn, mul_one]

/-- LEAF. Class EASY. Pintz 2018 pages 35 and 36, displays 10.19 to 10.24.
A weighted bound on the small cofactors and an absolute tail bound
control the difference between the truncated pair and its full series. -/
theorem eq25_sum_cofactor_errors836 (U S : Finset ℕ) (c I : ℕ → ℂ) (F : ℂ)
    (A E W V : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hS : S ⊆ U)
    (hc : Summable fun t => ‖c t‖)
    (hF : ‖F‖ ≤ E)
    (hsmall : ∀ t ∈ S, ‖I t - F‖ ≤ A * (t : ℝ))
    (hlarge : ∀ t ∈ U, t ∉ S → ‖I t - F‖ ≤ E)
    (hweight : (∑ t ∈ S, (t : ℝ) * ‖c t‖) ≤ W)
    (htail : ∀ s : Finset ℕ, (∀ t ∈ s, t ∉ S) → (∑ t ∈ s, ‖c t‖) ≤ V) :
    ‖(∑ t ∈ U, c t * I t) - (∑' t : ℕ, c t) * F‖ ≤ A * W + E * V := by
  classical
  let J (t : ℕ) : ℂ := if t ∈ U then c t * I t else 0
  let G (t : ℕ) : ℂ := J t - c t * F
  have hJ : ∑' t : ℕ, J t = ∑ t ∈ U, c t * I t := by
    rw [tsum_eq_sum (s := U)]
    · exact sum_congr rfl fun t ht => by simp [J, ht]
    · intro t ht
      simp [J, ht]
  have hJsum : Summable J := summable_of_ne_finset_zero (s := U) fun t ht => by simp [J, ht]
  have hsum : Summable (fun t => c t * F) := hc.of_norm.mul_right F
  have hG : Summable (fun t => ‖G t‖) := (hJsum.sub hsum).norm
  have hsmall' (t : ℕ) (ht : t ∈ S) : ‖G t‖ ≤ A * ((t : ℝ) * ‖c t‖) := by
    rw [show G t = c t * (I t - F) by simp [G, J, hS ht, mul_sub], norm_mul]
    exact (mul_le_mul_of_nonneg_left (hsmall t ht) (norm_nonneg _)).trans_eq (by ring)
  have hlarge' (t : ℕ) (ht : t ∉ S) : ‖G t‖ ≤ E * ‖c t‖ := by
    by_cases hu : t ∈ U
    · rw [show G t = c t * (I t - F) by simp [G, J, hu, mul_sub], norm_mul, mul_comm E]
      exact mul_le_mul_of_nonneg_left (hlarge t hu ht) (norm_nonneg _)
    · simp only [G, J, ite_eq_right hu, zero_sub, norm_neg, norm_mul, mul_comm E]
      exact mul_le_mul_of_nonneg_left hF (norm_nonneg _)
  have hfin (s : Finset ℕ) : (∑ t ∈ s, ‖G t‖) ≤ A * W + E * V := by
    rw [← sum_filter_add_sum_filter_not s (· ∈ S)]
    have h₁ : (∑ t ∈ s.filter (· ∈ S), ‖G t‖) ≤ A * W := by
      calc
        _ ≤ ∑ t ∈ s.filter (· ∈ S), A * ((t : ℝ) * ‖c t‖) :=
          sum_le_sum fun t ht => hsmall' t (mem_filter.mp ht).2
        _ ≤ ∑ t ∈ S, A * ((t : ℝ) * ‖c t‖) :=
          sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2) (fun t _ _ => by positivity)
        _ ≤ A * W := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hweight hA
    have h₂ : (∑ t ∈ s.filter (· ∉ S), ‖G t‖) ≤ E * V := by
      calc
        _ ≤ ∑ t ∈ s.filter (· ∉ S), E * ‖c t‖ :=
          sum_le_sum fun t ht => hlarge' t (mem_filter.mp ht).2
        _ ≤ E * V := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (htail _ fun t ht => (mem_filter.mp ht).2) hE
    exact add_le_add h₁ h₂
  rw [← hJ, ← tsum_mul_right, ← hJsum.tsum_sub hsum]
  exact (norm_tsum_le_tsum_norm hG).trans (hG.tsum_le_of_sum_le hfin)

/-- LEAF. Class EASY. Pintz 2018 pages 19 and 20, displays 7.7 and 7.14.
A modulus outside the multiples of the conductor lcm has zero
coefficient. -/
theorem eq25_term_outside_lcm836 {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n q : ℕ) (h : ¬ Nat.lcm r s ∣ q) :
    eq25CharacterTerm χ ψ n q = 0 := by
  cases q with
  | zero => rfl
  | succ d =>
    rw [eq25CharacterTerm, dite_eq_right (fun h' => h (Nat.lcm_dvd h'.1 h'.2))]

/-- LEAF. Class EASY. Pintz 2018 page 35, displays 10.19 and 10.21.
Regroup the finite modulus sum by positive cofactors of the two
conductors. The zero cofactor contributes zero. -/
theorem eq25_finite_cofactor_regroup836 {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) {P : ℝ} (hP : 0 ≤ P) (I : ℕ → ℂ) :
    let L := Nat.lcm r s
    (∑ d ∈ range ⌊P⌋₊, eq25CharacterTerm χ ψ n (d + 1) * I (d + 1)) =
      ∑ t ∈ range (⌊P / L⌋₊ + 1), eq25CharacterTerm χ ψ n (L * t) * I (L * t) := by
  classical
  intro L
  have hL : 0 < L := Nat.lcm_pos hr hs
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hP' : 0 ≤ P / L := div_nonneg hP hLR.le
  let U := (range ⌊P⌋₊).filter (fun d => L ∣ d + 1)
  let V := (range (⌊P / L⌋₊ + 1)).erase 0
  have hU : (∑ d ∈ range ⌊P⌋₊, eq25CharacterTerm χ ψ n (d + 1) * I (d + 1)) =
      ∑ d ∈ U, eq25CharacterTerm χ ψ n (d + 1) * I (d + 1) := by
    rw [show U = _ from rfl, sum_filter]
    apply sum_congr rfl
    intro d _
    split_ifs with hd
    · rfl
    · rw [eq25_term_outside_lcm836 χ ψ n (d + 1) hd, zero_mul]
  have hV : (∑ t ∈ V, eq25CharacterTerm χ ψ n (L * t) * I (L * t)) =
      ∑ t ∈ range (⌊P / L⌋₊ + 1), eq25CharacterTerm χ ψ n (L * t) * I (L * t) := by
    unfold V
    rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos ⌊P / (L : ℝ)⌋₊))]
    simp [eq25CharacterTerm]
  rw [hU, ← hV]
  symm
  have hpos (t : ℕ) (ht : t ∈ V) : 0 < L * t :=
    Nat.mul_pos hL (Nat.pos_of_ne_zero (mem_erase.mp ht).1)
  have hfloor (t : ℕ) : t ≤ ⌊P / (L : ℝ)⌋₊ ↔ L * t ≤ ⌊P⌋₊ := by
    rw [Nat.le_floor_iff hP', Nat.le_floor_iff hP, Nat.cast_mul, le_div_iff₀ hLR, mul_comm]
  refine sum_bij (fun t _ => L * t - 1) ?_ ?_ ?_ ?_
  · intro t ht
    have hq : L * t ≤ ⌊P⌋₊ := (hfloor t).mp (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp ht).2))
    have hq' : L * t - 1 + 1 = L * t := by have := hpos t ht; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hq'.symm ▸ (dvd_mul_right L t)⟩
  · intro t ht u hu h
    apply mul_left_cancel₀ hL.ne'
    have := hpos t ht
    have := hpos u hu
    omega
  · intro d hd
    obtain ⟨t, ht⟩ := (mem_filter.mp hd).2
    have hq : L * t ≤ ⌊P⌋₊ := by rw [← ht]; exact Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp hd).1)
    have ht' : t ≠ 0 := by
      intro hz
      simp [hz] at ht
    refine ⟨t, mem_erase.mpr ⟨ht', mem_range.mpr (Nat.lt_succ_of_le ((hfloor t).mpr hq))⟩, ?_⟩
    rw [← ht]
    omega
  · intro t ht
    rw [show L * t - 1 + 1 = L * t by have := hpos t ht; omega]

/-- LEAF. Class EASY. Pintz 2018 page 20, display 7.14.
The full sum is the cofactor sum and the latter is absolutely
summable at every positive target. -/
theorem eq25_summable_regroup836 {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) {n : ℕ} (hn : 0 < n) :
    let L := Nat.lcm r s
    Summable (fun t => ‖eq25CharacterTerm χ ψ n (L * t)‖) ∧
      (∑' q : ℕ, eq25CharacterTerm χ ψ n q) = ∑' t : ℕ, eq25CharacterTerm χ ψ n (L * t) := by
  intro L
  have hL : 0 < L := Nat.lcm_pos hr hs
  have habs := (LeanLab.Perelli1996.Series320.summable_norm_coefficient n hn).mul_left
    ‖eq25CharacterTerm χ ψ n L‖
  refine ⟨habs.of_nonneg_of_le (fun t => norm_nonneg _) (eq25_cofactor_norm_le836 hr hs χ ψ n), ?_⟩
  have hinj : Function.Injective (fun t : ℕ => L * t) := mul_right_injective₀ hL.ne'
  symm
  apply hinj.tsum_eq
  intro q hq
  by_contra h
  have hnL : ¬ L ∣ q := by
    rintro ⟨t, ht⟩
    exact h ⟨t, ht.symm⟩
  exact hq (eq25_term_outside_lcm836 χ ψ n q hnL)

/-- Pintz 2018 pages 33 to 36, displays 10.19 to 10.24.
The error in completing a zero-mode pair is quadratic in the height bound.
The constants are uniform in the height and the scale. -/
theorem eq25_complete_zero_mode_pair_uniform839 (ε : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ (T : ℝ) (X : ℕ), 4 ≤ X → ∀ P : ℝ,
        ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
        ∀ {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s),
          0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
          (Nat.lcm r s : ℝ) ≤ P → (Nat.lcm r s : ℝ) ≤ P * (X : ℝ) ^ (-κ) →
          ∀ (ρ ω : ℂ), 1 / 2 ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T →
            1 / 2 ≤ ω.re → ω.re ≤ 1 → |ω.im| ≤ T →
            ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
              let u := eq25ZeroMode836 X ε ρ
              let v := eq25ZeroMode836 X ε ω
              ‖eq25ShortPair836 χ ψ X P n u v -
                eq25CutSeries χ ψ P n * (∫ α in (0 : ℝ)..1, u α * v α * e (-(n * α)))‖ ≤
                  (2 * (T + 5) ^ 2 * C + 2 * B) * (X : ℝ) ^ (1 - κ / 2) := by
  obtain ⟨C, hC, hweight⟩ := eq25_weighted_cofactor_sum836 (κ / 2) (by positivity)
  obtain ⟨B, hB, htail⟩ := eq25_large_cofactor_tail836 κ hκ
  refine ⟨C, B, hC, hB, ?_⟩
  intro T X hX P hPlo hPhi r s χ ψ hr hs hχ hψ hLP hgap ρ ω _ hρ hTρ _ hω hTω n _ hnlo hnhi u v
  have hXR : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hP0 : 0 < P := (Real.rpow_pos_of_pos (by positivity) _).trans_le hPlo
  have hPhalf : P ≤ (X : ℝ) / 2 := by
    calc
      P ≤ (X : ℝ) ^ (0.41 : ℝ) := hPhi
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ ≤ (X : ℝ) / 2 := by
        rw [← Real.sqrt_eq_rpow]
        have hsquare := Real.sq_sqrt hX0.le
        have hsqrt := Real.sqrt_nonneg (X : ℝ)
        by_contra! h
        nlinarith only [hsquare, hsqrt, h, hXR,
          mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (X : ℝ) + (X : ℝ) / 2 by positivity),
          mul_nonneg (sub_nonneg.mpr hXR) (show 0 ≤ (X : ℝ) / 4 by positivity)]
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hnX : n ≤ X := by exact_mod_cast hnhi
  let L := Nat.lcm r s
  have hL : 0 < L := Nat.lcm_pos hr hs
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLX : (L : ℝ) ≤ X := hLP.trans (by linarith only [hPhalf, hX0])
  have hκP : (X : ℝ) ^ κ ≤ P / L := by
    rw [le_div_iff₀ hL0, mul_comm, ← le_div_iff₀ (Real.rpow_pos_of_pos hX0 κ),
      div_eq_mul_inv, ← Real.rpow_neg hX0.le]
    exact hgap
  let U := range (⌊P / (L : ℝ)⌋₊ + 1)
  let S := range (⌊(X : ℝ) ^ κ⌋₊ + 1)
  have hS : S ⊆ U := range_mono (Nat.succ_le_succ (Nat.floor_mono hκP))
  let c (t : ℕ) := eq25CharacterTerm χ ψ n (L * t)
  let f (η : ℝ) := u η * v η * e (-(n * η))
  let F := ∫ η in -(1 / 2 : ℝ)..(1 / 2 : ℝ), f η
  let δ (q : ℕ) := P / ((X : ℝ) * q)
  let I (q : ℕ) := if q = 0 then F else ∫ η in -δ q..δ q, f η
  have hperiod : F = ∫ α in (0 : ℝ)..1, u α * v α * e (-(n * α)) := by
    simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
      (eq25_mode_pair_periodic836 X n ε ρ ω).intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  have hshort : eq25ShortPair836 χ ψ X P n u v = ∑ t ∈ U, c t * I (L * t) := by
    rw [eq25_short_pair_centered836 hX0 hP0.le]
    calc
      _ = ∑ d ∈ range ⌊P⌋₊, eq25CharacterTerm χ ψ n (d + 1) * I (d + 1) := by
        apply sum_congr rfl
        intro d _
        simp [I, δ, f]
      _ = _ := eq25_finite_cofactor_regroup836 hr hs χ ψ n hP0.le I
  have hcut : eq25CutSeries χ ψ P n = ∑' t : ℕ, c t := by
    rw [eq25CutSeries, ite_eq_left hLP]
    exact (eq25_summable_regroup836 hr hs χ ψ hn).2
  have hδ (q : ℕ) (hq : 0 < q) : 0 < δ q ∧ δ q ≤ 1 / 2 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine ⟨by unfold δ; positivity, ?_⟩
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    calc
      P ≤ (X : ℝ) / 2 := hPhalf
      _ ≤ 1 / 2 * ((X : ℝ) * q) := by nlinarith only [mul_nonneg hX0.le (sub_nonneg.mpr hq1)]
  have hnorm (x : ℝ) : ‖e x‖ = 1 := by
    unfold e
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hfcont : Continuous f := by
    unfold f u v eq25ZeroMode836 e
    fun_prop
  have henergy {lo hi : ℝ} (hlo : -(1 / 2 : ℝ) ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1 / 2) :
      ‖∫ η in lo..hi, f η‖ ≤ X := by
    apply (intervalIntegral.norm_integral_le_integral_norm hle).trans
    simpa only [f, norm_mul, hnorm, mul_one] using
      (eq25_mixed_mode_energy836 X ε ρ ω hρ hω hlo hle (by linarith only [hhi]))
  have hF : ‖F‖ ≤ (X : ℝ) := henergy le_rfl (by norm_num) le_rfl
  have hboundsmall (t : ℕ) (_ht : t ∈ S) :
      ‖I (L * t) - F‖ ≤ (2 * (T + 5) ^ 2 * ((X : ℝ) * L / P)) * (t : ℝ) := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [I]
    have hq : 0 < L * t := Nat.mul_pos hL htpos
    obtain ⟨hδpos, hδmax⟩ := hδ (L * t) hq
    have ha : 1 ≤ ⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1 := Nat.succ_pos _
    have hIcc : Ico (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) (X + 1) =
        Icc (⌊(X : ℝ) ^ (1 - ε)⌋₊ + 1) X := by ext i; simp
    have hdifference := eq25_centered_pair_tail836 (b := X) (n := n) ha ρ ω hρ hω hTρ hTω hδpos hδmax
    have hnormswap : ‖I (L * t) - F‖ = ‖F - I (L * t)‖ := norm_sub_rev _ _
    rw [hnormswap]
    calc
      _ ≤ 2 * (T + 5) ^ 2 / δ (L * t) := by
        simpa only [F, I, ite_eq_right hq.ne', f, u, v, eq25ZeroMode836, hIcc] using hdifference
      _ = _ := by
        unfold δ
        push_cast
        field_simp
  have hboundlarge (t : ℕ) (_ht : t ∈ U) (ht' : t ∉ S) :
      ‖I (L * t) - F‖ ≤ 2 * (X : ℝ) := by
    have hq : 0 < L * t := Nat.mul_pos hL (Nat.pos_of_ne_zero (by
      intro h
      subst t
      exact ht' (mem_range.mpr (Nat.succ_pos _))))
    obtain ⟨hδpos, hδmax⟩ := hδ (L * t) hq
    have hI : ‖I (L * t)‖ ≤ (X : ℝ) := by
      rw [show I (L * t) = _ from ite_eq_right hq.ne']
      exact henergy (neg_le_neg hδmax) (by linarith only [hδpos]) hδmax
    exact (norm_sub_le _ _).trans (by linarith only [hI, hF])
  have hW : (∑ t ∈ S, (t : ℝ) * ‖c t‖) ≤ C * (X : ℝ) ^ (κ / 2) := by
    have hS0 : 0 ∈ S := mem_range.mpr (Nat.succ_pos _)
    rw [← sum_erase_add _ _ hS0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine hweight X (by omega) r s χ ψ hr hs hχ hψ hLX n hn hnX _ fun t ht => ?_
    have htU := hS (mem_erase.mp ht).2
    have htLP : (L : ℝ) * t ≤ P := by
      have hf := Nat.le_of_lt_succ (mem_range.mp htU)
      rw [mul_comm]
      exact (le_div_iff₀ hL0).mp ((Nat.le_floor_iff (div_nonneg hP0.le hL0.le)).mp hf)
    have htX : (t : ℝ) ≤ X := calc
      _ ≤ (L : ℝ) * t := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL1) (Nat.cast_nonneg t)]
      _ ≤ P := htLP
      _ ≤ X := by linarith only [hPhalf, hX0]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (mem_erase.mp ht).1, by exact_mod_cast htX⟩
  have hV (Q : Finset ℕ) (hQ : ∀ t ∈ Q, t ∉ S) :
      (∑ t ∈ Q, ‖c t‖) ≤ B * (X : ℝ) ^ (-κ / 2) := by
    refine htail X (by linarith only [hXR]) r s χ ψ hr hs hχ hψ hLX n hn hnhi Q fun t ht => ?_
    by_contra! ht'
    exact hQ t ht (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ht')))
  have hscale : (X : ℝ) * L / P ≤ (X : ℝ) ^ (1 - κ) := by
    calc
      _ ≤ (X : ℝ) * (P * (X : ℝ) ^ (-κ)) / P :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hX0.le) hP0.le
      _ = (X : ℝ) * (X : ℝ) ^ (-κ) := by field_simp
      _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-κ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hX0]; congr 1
  rw [hshort, hcut, ← hperiod]
  calc
    _ ≤ (2 * (T + 5) ^ 2 * ((X : ℝ) * L / P)) * (C * (X : ℝ) ^ (κ / 2)) +
        (2 * (X : ℝ)) * (B * (X : ℝ) ^ (-κ / 2)) :=
      eq25_sum_cofactor_errors836 U S c (fun t => I (L * t)) F _ _ _ _
        (by positivity) (by positivity) hS (eq25_summable_regroup836 hr hs χ ψ hn).1
        (by linarith only [hF, hX0]) hboundsmall hboundlarge hW hV
    _ ≤ (2 * (T + 5) ^ 2 * (X : ℝ) ^ (1 - κ)) * (C * (X : ℝ) ^ (κ / 2)) +
        (2 * (X : ℝ)) * (B * (X : ℝ) ^ (-κ / 2)) := by gcongr
    _ = _ := by
      have h₁ : (X : ℝ) ^ (1 - κ) * (X : ℝ) ^ (κ / 2) = (X : ℝ) ^ (1 - κ / 2) := by
        rw [← Real.rpow_add hX0]
        congr 1
        ring
      have h₂ : (X : ℝ) * (X : ℝ) ^ (-κ / 2) = (X : ℝ) ^ (1 - κ / 2) := by
        rw [mul_comm, ← Real.rpow_add_one hX0.ne']
        congr 1
        ring
      calc
        _ = (2 * (T + 5) ^ 2 * C) * ((X : ℝ) ^ (1 - κ) * (X : ℝ) ^ (κ / 2)) +
            (2 * B) * ((X : ℝ) * (X : ℝ) ^ (-κ / 2)) := by ring
        _ = _ := by rw [h₁, h₂]; ring

/-- LEAF. Class MEDIUM. Pintz 2018 pages 33 to 36, displays 10.4,
10.6 and 10.19 to 10.24. For one bounded-height pair the gap above
its conductor lcm lets the short cell integrals extend to a full
period and the modulus sum extend to the complete series. -/
theorem eq25_complete_zero_mode_pair836 {ε κ T : ℝ} (hε : 0 < ε) (hεh : ε ≤ 1 / 2)
    (hκ : 0 < κ) (hT : 1 ≤ T) :
    ∃ (σ D : ℝ) (X0 : ℕ), 0 < σ ∧ 0 ≤ D ∧
      ∀ X : ℕ, X0 ≤ X → ∀ P : ℝ,
        ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P → P ≤ (X : ℝ) ^ (0.41 : ℝ) →
        ∀ {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s),
          0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
          (Nat.lcm r s : ℝ) ≤ P → (Nat.lcm r s : ℝ) ≤ P * (X : ℝ) ^ (-κ) →
          ∀ (ρ ω : ℂ), 1 / 2 ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T →
            1 / 2 ≤ ω.re → ω.re ≤ 1 → |ω.im| ≤ T →
            ∀ n : ℕ, Even n → (X : ℝ) / 2 ≤ n → (n : ℝ) ≤ X →
              let u := eq25ZeroMode836 X ε ρ
              let v := eq25ZeroMode836 X ε ω
              ‖eq25ShortPair836 χ ψ X P n u v -
                eq25CutSeries χ ψ P n * (∫ α in (0 : ℝ)..1, u α * v α * e (-(n * α)))‖ ≤
                  D * (X : ℝ) ^ (1 - σ) := by
  obtain ⟨C, B, hC, hB, h⟩ := eq25_complete_zero_mode_pair_uniform839 ε hκ
  exact ⟨κ / 2, 2 * (T + 5) ^ 2 * C + 2 * B, 4, by positivity, by positivity, h T⟩

/-- LEAF. Class EASY. Pintz 2018 pages 27 and 28, displays 8.25 to 8.28.
On the original arc cells, energies of a residual and a sum control
the error in the binary integral at every integer target. -/
theorem eq25_cell_model_energy836 (X P : ℝ) (n : ℕ)
    (f g : ℕ × ℕ → ℝ → ℂ) (hf : ∀ a, Continuous (f a)) (hg : ∀ a, Continuous (g a))
    {t : ℝ} (ht : 0 < t) :
    ‖(∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, f a α ^ 2 * e (-(n * α))) -
      ∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, g a α ^ 2 * e (-(n * α))‖ ≤
      (t * (∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ ^ 2) +
        t⁻¹ * (∑ a ∈ eq25ArcIndices P, ∫ α in eq25ArcCell X P a, ‖f a α + g a α‖ ^ 2)) / 2 := by
  have he (α : ℝ) : ‖e (-(n * α))‖ = 1 := MinorBessel.norm_e _
  have hphase : Continuous (fun α : ℝ => e (-(n * α))) := by unfold e; fun_prop
  let d (a : ℕ × ℕ) (α : ℝ) := ‖f a α - g a α‖ ^ 2
  let u (a : ℕ × ℕ) (α : ℝ) := ‖f a α + g a α‖ ^ 2
  have hd (a : ℕ × ℕ) : Continuous (d a) := ((hf a).sub (hg a)).norm.pow 2
  have hu (a : ℕ × ℕ) : Continuous (u a) := ((hf a).add (hg a)).norm.pow 2
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ eq25ArcIndices P,
        (t * (∫ α in eq25ArcCell X P a, d a α) +
          t⁻¹ * (∫ α in eq25ArcCell X P a, u a α)) / 2 := by
      apply sum_le_sum
      intro a _
      have hfi : IntegrableOn (fun α => f a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hf a).pow 2).mul hphase).integrableOn_Icc
      have hgi : IntegrableOn (fun α => g a α ^ 2 * e (-(n * α))) (eq25ArcCell X P a) :=
        (((hg a).pow 2).mul hphase).integrableOn_Icc
      have hpoint (α : ℝ) :
          f a α ^ 2 * e (-(n * α)) - g a α ^ 2 * e (-(n * α)) =
            (f a α - g a α) * (f a α + g a α) * e (-(n * α)) := by ring
      rw [← integral_sub hfi hgi]
      simp_rw [hpoint]
      calc
        _ ≤ ∫ α in eq25ArcCell X P a, ‖(f a α - g a α) * (f a α + g a α) * e (-(n * α))‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ α in eq25ArcCell X P a, ‖f a α - g a α‖ * ‖f a α + g a α‖ := by
          simp only [norm_mul, he, mul_one]
        _ ≤ ∫ α in eq25ArcCell X P a, (t * d a α + t⁻¹ * u a α) / 2 := by
          apply setIntegral_mono_on (((hf a).sub (hg a)).norm.mul ((hf a).add (hg a)).norm).integrableOn_Icc
            (((continuous_const.mul (hd a)).add (continuous_const.mul (hu a))).div_const 2).integrableOn_Icc
            measurableSet_Icc
          intro α _
          let x := ‖f a α - g a α‖
          let y := ‖f a α + g a α‖
          change x * y ≤ (t * x ^ 2 + t⁻¹ * y ^ 2) / 2
          have hsq := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg (t * x - y))
          have hid : t⁻¹ * (t * x - y) ^ 2 = t * x ^ 2 - 2 * x * y + t⁻¹ * y ^ 2 := by
            field_simp
            ring
          linarith only [hsq, hid]
        _ = _ := by
          rw [integral_div, integral_add, integral_const_mul, integral_const_mul]
          · exact (continuous_const.mul (hd a)).integrableOn_Icc
          · exact (continuous_const.mul (hu a)).integrableOn_Icc
    _ = _ := by rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]

/-- LEAF. Class EASY. Pintz 2018 page 22, display 8.2.
Orthogonality over the reduced numerators gives the exact energy
of a row of character remainders with shifted Gauss factors. -/
theorem eq25_residue_gauss_energy836 (q : ℕ) [NeZero q] (w : DirichletCharacter ℂ q → ℂ) :
    (∑ a : ZMod q, if IsUnit a then
      ‖∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) * w χ‖ ^ 2 else 0) =
      (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ‖ ^ 2) /
        (q.totient : ℝ) := by
  classical
  let d (χ : DirichletCharacter ℂ q) := gaussSum χ⁻¹ ZMod.stdAddChar / (q.totient : ℂ) * w χ
  let f (a : ZMod q) := ∑ χ : DirichletCharacter ℂ q, d χ * χ a
  have hshift (a : ZMod q) (ha : IsUnit a) :
      (∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) * w χ) = f a := by
    apply sum_congr rfl
    intro χ _
    rw [← ha.unit_spec, gaussSum_mulShift_eq, inv_inv, ha.unit_spec]
    dsimp [d]
    ring
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ a : ZMod q, (χ * ψ) a) = if ψ = χ⁻¹ then (q.totient : ℂ) else 0 := by
    split_ifs with h
    · subst ψ
      rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    · apply MulChar.sum_eq_zero_of_ne_one
      intro hmul
      apply h
      calc
        ψ = χ⁻¹ * (χ * ψ) := by simp
        _ = χ⁻¹ := by rw [hmul, mul_one]
  have htransform (χ : DirichletCharacter ℂ q) :
      (∑ a : ZMod q, χ a * f a) = (q.totient : ℂ) * d χ⁻¹ := by
    simp only [f, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ ψ : DirichletCharacter ℂ q, d ψ * ∑ a : ZMod q, (χ * ψ) a := by
        apply sum_congr rfl
        intro ψ _
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        rw [MulChar.mul_apply]
        ring
      _ = _ := by
        simp only [horth, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        exact mul_comm _ _
  have hφC : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast hφC
  have hnorm (χ : DirichletCharacter ℂ q) :
      ‖(q.totient : ℂ) * d χ‖ ^ 2 = ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ‖ ^ 2 := by
    rw [show (q.totient : ℂ) * d χ = gaussSum χ⁻¹ ZMod.stdAddChar * w χ by
      dsimp [d]
      field_simp]
    rw [norm_mul, mul_pow]
  have hparseval := LeanLab.PNTPort.LargeSieve.sum_chars_normSq f
  simp_rw [htransform, hnorm] at hparseval
  have hinv :
      (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ⁻¹‖ ^ 2) =
        ∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ‖ ^ 2 :=
    Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
      (fun χ => ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ‖ ^ 2)
  rw [hinv] at hparseval
  apply (eq_div_iff hφR).2
  rw [hparseval, mul_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases ha : IsUnit a
  · simp only [ha, ite_true, hshift a ha]
  · simp only [ha, ite_false]

/-- LEAF. Class EASY. Pintz 2018 page 22, display 8.2.
Integrating the row energy gives the sum of the individual character
energies with their Gauss weights and one totient denominator. -/
theorem eq25_integrated_gauss_energy836 (q : ℕ) [NeZero q] (lo hi : ℝ)
    (w : DirichletCharacter ℂ q → ℝ → ℂ) (hw : ∀ χ, Continuous (w χ)) :
    (∑ a : ZMod q, if IsUnit a then
      ∫ η in lo..hi, ‖∑ χ : DirichletCharacter ℂ q,
        gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) * w χ η‖ ^ 2 else 0) =
      (∑ χ : DirichletCharacter ℂ q,
        ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ η in lo..hi, ‖w χ η‖ ^ 2)) /
        (q.totient : ℝ) := by
  classical
  let F (a : ZMod q) (η : ℝ) := ‖∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) / (q.totient : ℂ) * w χ η‖ ^ 2
  let G (χ : DirichletCharacter ℂ q) (η : ℝ) := ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ^ 2 * ‖w χ η‖ ^ 2
  have hcF (a : ZMod q) : Continuous (F a) := by
    unfold F
    fun_prop (disch := exact hw _)
  have hcG (χ : DirichletCharacter ℂ q) : Continuous (G χ) := by
    unfold G
    fun_prop (disch := exact hw _)
  calc
    _ = ∫ η in lo..hi, ∑ a : ZMod q, if IsUnit a then F a η else 0 := by
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl
        intro a _
        by_cases h : IsUnit a <;> simp [h, F]
      · intro a _
        by_cases h : IsUnit a
        · simpa only [ite_eq_left h] using (hcF a).intervalIntegrable lo hi
        · simp [h]
    _ = ∫ η in lo..hi, (∑ χ : DirichletCharacter ℂ q, G χ η) / (q.totient : ℝ) := by
      apply intervalIntegral.integral_congr
      intro η _
      exact eq25_residue_gauss_energy836 q (fun χ => w χ η)
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_finsetSum (fun χ _ => (hcG χ).intervalIntegrable lo hi)]
      simp only [G, intervalIntegral.integral_const_mul]

/-- LEAF. Class EASY. Pintz 2018 pages 16 and 22, displays 6.1 and 8.2.
At one denominator the finite zero model groups by the lifted
character. Each group retains all indexed occurrences of its zeros. -/
theorem eq25_lifted_mode_row836 {K : ℕ} (r : Fin (K + 1) → ℕ)
    (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (u : Fin (K + 1) → ℂ)
    (d a : ℕ) :
    (∑ i, Aw i * eq25CellCoefficient836 (d, a) (χ i) * u i) =
      ∑ θ : DirichletCharacter ℂ (d + 1),
        gaussSum θ⁻¹ (ZMod.stdAddChar.mulShift (a : ZMod (d + 1))) / ((d + 1).totient : ℂ) *
          ∑ i, if h : r i ∣ d + 1 then
            if θ = DirichletCharacter.changeLevel h (χ i) then Aw i * u i else 0
          else 0 := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  unfold eq25CellCoefficient836
  dsimp only
  split_ifs with h
  · simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  · simp

open scoped ArithmeticFunction.vonMangoldt in
open Classical in
/-- LEAF. Class EASY. Pintz 2018 pages 16 and 22, displays 6.1 and 8.2.
The native prime sum minus its finite zero model has exact integrated
row energy in terms of the primitive character remainders. -/
theorem eq25_primitive_row_residual_energy836 {K : ℕ} (r : Fin (K + 1) → ℕ)
    (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i)) (u : Fin (K + 1) → ℝ → ℂ)
    (hu : ∀ i, Continuous (u i)) (d X : ℕ) (Y lo hi : ℝ) :
    let q := d + 1
    let remainder (θ : DirichletCharacter ℂ q) (η : ℝ) :=
      (∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
        θ.primitiveCharacter (m : ZMod θ.conductor) * e (m * η)) -
      ∑ i, if h : r i ∣ q then
        if θ = DirichletCharacter.changeLevel h (χ i) then Aw i * u i η else 0
      else 0
    (∑ a : ZMod q, if IsUnit a then
      ∫ η in lo..hi, ‖eq25PrimitivePrimeArc q a.val X Y η -
        ∑ i, Aw i * eq25CellCoefficient836 (d, a.val) (χ i) * u i η‖ ^ 2 else 0) =
      (∑ θ : DirichletCharacter ℂ q,
        ‖gaussSum θ⁻¹ ZMod.stdAddChar‖ ^ 2 * (∫ η in lo..hi, ‖remainder θ η‖ ^ 2)) /
        (q.totient : ℝ) := by
  classical
  intro q remainder
  have hrem (θ : DirichletCharacter ℂ q) : Continuous (remainder θ) := by
    unfold remainder
    refine Continuous.sub ?_ ?_
    · unfold e
      fun_prop
    · apply continuous_finsetSum
      intro i _
      split_ifs
      · exact continuous_const.mul (hu i)
      · exact continuous_const
      · exact continuous_const
  rw [← eq25_integrated_gauss_energy836 q lo hi remainder hrem]
  apply sum_congr rfl
  intro a _
  by_cases ha : IsUnit a
  · simp only [ite_eq_left ha]
    apply intervalIntegral.integral_congr
    intro η _
    dsimp only
    rw [eq25_lifted_mode_row836 r χ (fun i => u i η) d a.val]
    unfold eq25PrimitivePrimeArc
    have hinv :
        (∑ θ : DirichletCharacter ℂ q, gaussSum θ (ZMod.stdAddChar.mulShift (a.val : ZMod q)) /
          (q.totient : ℂ) *
          ∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
            θ⁻¹.primitiveCharacter (m : ZMod θ⁻¹.conductor) * e (m * η)) =
        ∑ θ : DirichletCharacter ℂ q, gaussSum θ⁻¹ (ZMod.stdAddChar.mulShift (a.val : ZMod q)) /
          (q.totient : ℂ) *
          ∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
            θ.primitiveCharacter (m : ZMod θ.conductor) * e (m * η) := by
      let g (θ : DirichletCharacter ℂ q) :=
        gaussSum θ (ZMod.stdAddChar.mulShift (a.val : ZMod q)) / (q.totient : ℂ) *
          ∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) *
            θ⁻¹.primitiveCharacter (m : ZMod θ⁻¹.conductor) * e (m * η)
      have hinvprim (θ : DirichletCharacter ℂ q) (m : ℕ) :
          θ⁻¹⁻¹.primitiveCharacter (m : ZMod θ⁻¹⁻¹.conductor) =
            θ.primitiveCharacter (m : ZMod θ.conductor) :=
        congrArg (fun ψ : DirichletCharacter ℂ q => ψ.primitiveCharacter (m : ZMod ψ.conductor))
          (inv_inv θ)
      calc
        _ = ∑ θ : DirichletCharacter ℂ q, g θ⁻¹ :=
          (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) g).symm
        _ = _ := by
          apply sum_congr rfl
          intro θ _
          simp only [g, hinvprim]
    rw [hinv]
    simp only [ZMod.natCast_zmod_val]
    dsimp only [q, remainder]
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
  · simp only [ite_eq_right ha]

open scoped ArithmeticFunction.vonMangoldt in
/-- LEAF. Class EASY. Pintz 2018 pages 13 and 23, Lemma 4.11 and
display 8.3. The discrete Gallagher inequality controls the native
character remainder by the squared sums of its coefficients in
integer windows. The finite zeros use the same lower cutoff. -/
theorem eq25_character_remainder_window836 {ι : Type*} (Z : Finset ι)
    (b : ι → ℂ) (z : ι → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X L : ℕ) (hL : 0 < L) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hwidth : δ ≤ 1 / (2 * (L : ℝ))) :
    let Y := (X : ℝ) ^ (1 - ε)
    let a (m : ℕ) : ℂ :=
      (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) * χ (m : ZMod q) -
        if ⌊Y⌋₊ + 1 ≤ m then ∑ i ∈ Z, b i * (m : ℂ) ^ (z i - 1) else 0
    (∫ η in -δ..δ,
      ‖(∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) * χ (m : ZMod q) * e (m * η)) -
        ∑ i ∈ Z, b i * eq25ZeroMode836 X ε (z i) η‖ ^ 2) ≤
      (Real.pi / (2 * L)) ^ 2 *
        ∑ m ∈ range (X + 1 + L), ‖LeanLab.PNTPort.Gallagher.win a (X + 1) L m‖ ^ 2 := by
  classical
  intro Y a
  let f (η : ℝ) := ∑ m ∈ range (X + 1), a m * e (m * η)
  have hcut : Ico (⌊Y⌋₊ + 1) (X + 1) = (range (X + 1)).filter (fun m => ⌊Y⌋₊ + 1 ≤ m) := by
    ext m
    simp [and_comm]
  have hmode (η : ℝ) :
      (∑ i ∈ Z, b i * eq25ZeroMode836 X ε (z i) η) =
        ∑ m ∈ range (X + 1),
          (if ⌊Y⌋₊ + 1 ≤ m then ∑ i ∈ Z, b i * (m : ℂ) ^ (z i - 1) else 0) * e (m * η) := by
    unfold eq25ZeroMode836
    change (∑ i ∈ Z, b i * ∑ m ∈ Ico (⌊Y⌋₊ + 1) (X + 1),
      (m : ℂ) ^ (z i - 1) * e (m * η)) = _
    simp only [mul_sum]
    rw [sum_comm, hcut, sum_filter]
    apply sum_congr rfl
    intro m _
    split_ifs with h
    · rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    · simp
  have heq (η : ℝ) :
      (∑ m ∈ range (X + 1), (if m.Prime ∧ Y < m then (Λ m : ℂ) else 0) * χ (m : ZMod q) * e (m * η)) -
        ∑ i ∈ Z, b i * eq25ZeroMode836 X ε (z i) η = f η := by
    rw [hmode, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by rw [← sub_mul]
  simp_rw [heq]
  have hf : Continuous f := by
    unfold f e
    fun_prop
  have he (η : ℝ) : e η = LeanLab.PNTPort.LargeSieve.e η := by
    unfold e LeanLab.PNTPort.LargeSieve.e
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), ‖f η‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (neg_le_neg hwidth) (by linarith) hwidth
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hf.norm.pow 2).intervalIntegrable _ _)
    _ ≤ _ := by
      simpa only [f, he] using LeanLab.PNTPort.Gallagher.gallagher a (X + 1) L hL

end LeanLab.LPZ2007

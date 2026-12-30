/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, pages 39 to 40.
The unweighted prefix estimate feeds partial summation with the major-arc phase.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.Display71Discrepancy
import LeanLab.Teravainen2016.HalfIntervalRefinement
import LeanLab.Teravainen2016.P06LinearMajorTools
import LeanLab.Teravainen2016.LinearMajorArcResidue

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- Definition 6.2 supplies the lower support cutoff and a divisor bound for the coefficients
used in the convolution estimate in Section 10.3. -/
theorem convType_support_and_bound {X : ℕ} {σ : ℝ} {g : ℕ → ℂ} (hg : ConvType X σ g) :
    (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) ∧
      ∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2 := by
  obtain ⟨a, b, ha, hb, hRep⟩ := hg
  constructor
  · intro ℓ hℓ
    rw [hRep]
    apply sum_eq_zero
    intro km hkm
    obtain ⟨hpair, hlo, _⟩ := mem_filter.mp hkm
    obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hpair
    have hdiv : km.1 ∣ ℓ := ⟨km.2, hprod.symm⟩
    have hle : km.1 ≤ ℓ := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv
    exact (not_lt_of_ge (hlo.trans (by exact_mod_cast hle)) hℓ).elim
  · intro ℓ
    let T := (Nat.divisorsAntidiagonal ℓ).filter (fun km : ℕ × ℕ =>
      (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ))
    let D : ℝ := (Nat.divisors ℓ).card
    let L : ℝ := D ^ 2 * Real.log ℓ
    have hCoeff (f : ℕ → ℂ)
        (hf : ∀ k, ‖f k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k)
        {k : ℕ} (hk : k ∣ ℓ) (hℓ : ℓ ≠ 0) : ‖f k‖ ≤ L := by
      have hkpos := Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hℓ)
      have hCard : ((Nat.divisors k).card : ℝ) ≤ D := by
        dsimp only [D]
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hℓ hk)
      have hLog : Real.log k ≤ Real.log ℓ := Real.log_le_log
        (by exact_mod_cast hkpos) (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ) hk)
      apply (hf k).trans
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard _) hLog
        (Real.log_nonneg (by exact_mod_cast hkpos)) (sq_nonneg D)
    have hPoint (km : ℕ × ℕ) (hkm : km ∈ T) : ‖a km.1 * b km.2‖ ≤ L ^ 2 := by
      obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hkm).1
      have h₁ : km.1 ∣ ℓ := ⟨km.2, hprod.symm⟩
      have h₂ : km.2 ∣ ℓ := ⟨km.1, by rw [mul_comm]; exact hprod.symm⟩
      rw [norm_mul, pow_two]
      exact mul_le_mul (hCoeff a ha h₁ hne) (hCoeff b hb h₂ hne) (norm_nonneg _)
        ((norm_nonneg _).trans (hCoeff a ha h₁ hne))
    have hCard : (T.card : ℝ) ≤ D := by
      have h : T.card ≤ (Nat.divisorsAntidiagonal ℓ).card :=
        card_le_card fun km hkm => (mem_filter.mp hkm).1
      rw [← Nat.map_div_right_divisors, card_map] at h
      dsimp only [D]
      exact_mod_cast h
    calc
      ‖g ℓ‖ = ‖∑ km ∈ T, a km.1 * b km.2‖ := by rw [hRep]
      _ ≤ ∑ km ∈ T, ‖a km.1 * b km.2‖ := norm_sum_le _ _
      _ ≤ ∑ _km ∈ T, L ^ 2 := sum_le_sum hPoint
      _ = (T.card : ℝ) * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ D * L ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
      _ = _ := by dsimp only [L, D]; ring

/-- One integer's contribution to the unweighted prefix in Section 10.3. -/
noncomputable def linArcPoint (K b : ℤ) (X : ℕ) (g : ℕ → ℂ) (d n : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d,
    g ℓ * ((if n ∈ linArcPrimeIndices K b X ℓ d then 1 else 0) -
      linArcModelCoeff K b d / linArcDenominator K ℓ n)

/-- LEAF. MEDIUM. Exchange the two finite sums in display 10.2, then reindex the dyad by its offset.
Use `Finset.sum_filter`, `Finset.sum_comm` and `Finset.sum_Ico_eq_sum_range`. -/
theorem leaf_P06_linear_major_expand (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) :
    discLin K b X u g d = ∑ j ∈ range X, u (X + j) * linArcPoint K b X g d (X + j) := by
  classical
  let S : Finset ℕ := (Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊).filter (fun ℓ : ℕ =>
    Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ Nat.Coprime ℓ d)
  let P : ℕ → ℕ → Prop := fun ℓ n =>
    (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
      (d : ℤ) ∣ K * (n : ℤ) + b
  have hwin (f : ℕ → ℂ) : ∑ n ∈ win X, f n = ∑ j ∈ range X, f (X + j) := by
    unfold win
    rw [show 2 * X = X + X by omega, Finset.sum_Ico_eq_sum_range,
      show X + X - X = X by omega]
  have hL : discLin K b X u g d =
      ∑ ℓ ∈ S, ((∑ n ∈ win X, if P ℓ n then g ℓ * u n else 0) -
        ∑ n ∈ win X, g ℓ * (linArcModelCoeff K b d * (u n / linArcDenominator K ℓ n))) := by
    unfold discLin brLin
    change ∑ ℓ ∈ S, g ℓ * ((∑ n ∈ (win X).filter (P ℓ), u n) -
      linArcModelCoeff K b d * ∑ n ∈ win X, u n / linArcDenominator K ℓ n) = _
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_filter]
    rw [mul_sub, Finset.mul_sum]
    have hsecond : g ℓ * (linArcModelCoeff K b d * ∑ n ∈ win X,
          u n / linArcDenominator K ℓ n) =
        ∑ n ∈ win X, g ℓ * (linArcModelCoeff K b d *
          (u n / linArcDenominator K ℓ n)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsecond]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [P]
    by_cases hp : (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
        (d : ℤ) ∣ K * (n : ℤ) + b
    · simp [hp]
    · simp [hp]
  have hR : ∑ j ∈ range X, u (X + j) * linArcPoint K b X g d (X + j) =
      ∑ ℓ ∈ S, ((∑ n ∈ win X, if P ℓ n then g ℓ * u n else 0) -
        ∑ n ∈ win X, g ℓ * (linArcModelCoeff K b d * (u n / linArcDenominator K ℓ n))) := by
    unfold linArcPoint linArcPrimeIndices
    change ∑ j ∈ range X, u (X + j) *
      (∑ ℓ ∈ S, g ℓ * ((if (X + j) ∈ (win X).filter (P ℓ) then (1 : ℂ) else 0) -
        linArcModelCoeff K b d / linArcDenominator K ℓ (X + j))) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← hwin (fun n => u n * (g ℓ *
      ((if n ∈ (win X).filter (P ℓ) then (1 : ℂ) else 0) -
        linArcModelCoeff K b d / linArcDenominator K ℓ n)))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmem : n ∈ (win X).filter (P ℓ) ↔ P ℓ n := by simp [hn]
    by_cases hp : P ℓ n
    · simp [hp, hmem]; ring
    · simp [hp, hmem]; ring
  rw [hL, hR]

/-- Prefix form of the finite expansion: the partial sum over `j < k` of the linear arc point
reindexes onto the truncated interval `Ico X (X + k)`. -/
private theorem linArc_prefix_expand_z3m9 (K b : ℤ) (X k : ℕ) (hk : k ≤ X)
    (g : ℕ → ℂ) (d : ℕ) :
    ∑ j ∈ range k, linArcPoint K b X g d (X + j) =
      ∑ ℓ ∈ linArcScales K b X d, g ℓ *
        ((∑ _n ∈ (Ico X (X + k)).filter (fun n : ℕ =>
            (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
              (d : ℤ) ∣ K * (n : ℤ) + b), (1 : ℂ)) -
          linArcModelCoeff K b d * ∑ n ∈ Ico X (X + k),
            1 / linArcDenominator K ℓ n) := by
  classical
  let S : Finset ℕ := linArcScales K b X d
  let P : ℕ → ℕ → Prop := fun ℓ n =>
    (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
      (d : ℤ) ∣ K * (n : ℤ) + b
  have hIco (f : ℕ → ℂ) :
      ∑ j ∈ range k, f (X + j) = ∑ n ∈ Ico X (X + k), f n := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show X + k - X = k by omega]
  unfold linArcPoint
  change ∑ j ∈ range k, ∑ ℓ ∈ S, g ℓ *
    ((if (X + j) ∈ linArcPrimeIndices K b X ℓ d then (1 : ℂ) else 0) -
      linArcModelCoeff K b d / linArcDenominator K ℓ (X + j)) =
    ∑ ℓ ∈ S, g ℓ *
      ((∑ n ∈ (Ico X (X + k)).filter (P ℓ), (1 : ℂ)) -
        linArcModelCoeff K b d * ∑ n ∈ Ico X (X + k),
          1 / linArcDenominator K ℓ n)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← Finset.mul_sum]
  have hInd : (∑ j ∈ range k,
        (if (X + j) ∈ linArcPrimeIndices K b X ℓ d then (1 : ℂ) else 0)) =
      ∑ n ∈ (Ico X (X + k)).filter (P ℓ), (1 : ℂ) := by
    rw [hIco (fun n => if n ∈ linArcPrimeIndices K b X ℓ d then (1 : ℂ) else 0)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnI := mem_Ico.mp hn
    have hnwin : n ∈ win X := by
      unfold win
      exact mem_Ico.mpr ⟨hnI.1, by omega⟩
    have hmem : n ∈ linArcPrimeIndices K b X ℓ d ↔ P ℓ n := by
      unfold linArcPrimeIndices
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hnwin, h⟩⟩
    by_cases hp : (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
        (d : ℤ) ∣ K * (n : ℤ) + b
    · have hmem' : n ∈ linArcPrimeIndices K b X ℓ d := hmem.mpr hp
      rw [ite_eq_left hmem', ite_eq_left hp]
    · have hnot : n ∉ linArcPrimeIndices K b X ℓ d := fun h => hp (hmem.mp h)
      rw [ite_eq_right hnot, ite_eq_right hp]
  have hDen : (∑ j ∈ range k,
        linArcModelCoeff K b d / linArcDenominator K ℓ (X + j)) =
      linArcModelCoeff K b d * ∑ n ∈ Ico X (X + k),
        1 / linArcDenominator K ℓ n := by
    have hf : ∀ j : ℕ, linArcModelCoeff K b d / linArcDenominator K ℓ (X + j) =
        linArcModelCoeff K b d * (1 / linArcDenominator K ℓ (X + j)) := by
      intro j; ring
    simp_rw [hf]
    rw [← Finset.mul_sum]
    rw [hIco (fun n => (1 : ℂ) / linArcDenominator K ℓ n)]
  rw [Finset.sum_sub_distrib, hInd, hDen]

/-- Membership bounds for the linear sieve moduli. -/
private theorem linArcModuli_mem_bound_z3m9 {K : ℤ} {X : ℕ} {ρ : ℝ} {d : ℕ}
    (hd : d ∈ linArcModuli K X ρ) :
    d ≤ ⌊(X : ℝ) ^ ρ⌋₊ ∧
      LinSupport ((X : ℝ) ^ ρ) ((X : ℝ) ^ ((1 : ℝ) / 5)) d ∧
      IsCoprime (d : ℤ) K := by
  rw [linArcModuli, mem_filter, mem_range] at hd
  exact ⟨Nat.lt_succ_iff.mp hd.1, hd.2.1, hd.2.2⟩

/-- The number of linear sieve moduli is at most `X^ρ + 1`. -/
private theorem linArcModuli_card_le_z3m9 (K : ℤ) (X : ℕ) (ρ : ℝ) :
    ((linArcModuli K X ρ).card : ℝ) ≤ (X : ℝ) ^ ρ + 1 := by
  have hsub : linArcModuli K X ρ ⊆ range (⌊(X : ℝ) ^ ρ⌋₊ + 1) := by
    intro d hd
    exact (mem_filter.mp hd).1
  have hc : (linArcModuli K X ρ).card ≤ ⌊(X : ℝ) ^ ρ⌋₊ + 1 := by
    simpa using card_le_card hsub
  have hfloor : ((⌊(X : ℝ) ^ ρ⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ ρ :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) ρ)
  have hcR : ((linArcModuli K X ρ).card : ℝ) ≤
      (⌊(X : ℝ) ^ ρ⌋₊ : ℕ) + 1 := by
    exact_mod_cast hc
  linarith

/-- Membership bounds for the eligible convolution scales. -/
private theorem linArcScales_mem_bound_z3m9 {K b : ℤ} {X d ℓ : ℕ}
    (hℓ : ℓ ∈ linArcScales K b X d) :
    1 ≤ ℓ ∧ ℓ ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ ∧
      Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ Nat.Coprime ℓ d := by
  rw [linArcScales, mem_filter, mem_Icc] at hℓ
  exact ⟨hℓ.1.1, hℓ.1.2, hℓ.2.1, hℓ.2.2⟩

/-- Re-index the prime part of display 10.9 in the reduced class of display 10.10.
The logarithmic model and the eligible convolution scales are kept exactly. -/
theorem linear_prefix_reduced_class (K b : ℤ) (hK : 0 < K) {X k : ℕ} (hk : k ≤ X)
    (g : ℕ → ℂ) {ρ : ℝ} {d : ℕ} (hd : d ∈ linArcModuli K X ρ) :
    let δ : ℤ := Int.gcd (b - 1) K
    ∃ c : ℤ, IsCoprime c ((K / δ) * (d : ℤ)) ∧
      (∑ j ∈ range k, linArcPoint K b X g d (X + j)) =
        ∑ ℓ ∈ linArcScales K b X d, g ℓ *
          ((((range ((K * (↑(X + k) : ℤ) + b - 1).toNat + 1)).filter fun p : ℕ =>
              p.Prime ∧ K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
                (ℓ : ℤ) * p < K * (↑(X + k) : ℤ) + b - 1 ∧
                ((ℓ : ℤ) / δ) * p ≡ c [ZMOD (K / δ) * (d : ℤ)]).card : ℂ) -
            linArcModelCoeff K b d * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n) := by
  obtain ⟨c, hc, hres⟩ := linear_major_arc_residue (b := b) hK
    (linArcModuli_mem_bound_z3m9 hd).2.2.symm
  refine ⟨c, hc, ?_⟩
  rw [linArc_prefix_expand_z3m9 K b X k hk]
  refine sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨hpos, _, hgcd, _⟩ := linArcScales_mem_bound_z3m9 hℓ
  have hdiv : (Int.gcd (b - 1) K : ℤ) ∣ (ℓ : ℤ) := by
    rw [← hgcd]
    exact Int.gcd_dvd_left _ _
  have hdivNat : Int.gcd (b - 1) K ∣ ℓ := by exact_mod_cast hdiv
  rw [sum_const, nsmul_eq_mul, mul_one,
    linear_prime_count_of_reduced_class (L := X) (U := X + k) hK hpos hdivNat hres]

/-- LEAF. CONDITIONAL. Published estimate of Section 10.3, displays 10.9 and 10.10 and the reductions on pages
39 to 40. Uniformity in the endpoint is the input to partial summation. The convolution range is
restricted to the X to the nine tenths range of Hypothesis 6.4. -/
theorem leaf_P06_linear_major_prefix (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (hσ : 3 < σ) (hσfour : σ < 4) (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) → ∀ k ≤ X,
        ∑ d ∈ linArcModuli K X ρ, ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖ ≤
          C * X / Real.log X ^ H := by
  sorry

/-- CONDITIONAL on the finite expansion and the unweighted convolution prefix estimate.
Partial summation costs one factor of one plus the phase variation along the dyad. -/
theorem phaseLinMajor_of_prefix
    (hExpand : type_of% @leaf_P06_linear_major_expand)
    (hPrefix : type_of% @leaf_P06_linear_major_prefix) : PhaseLin true := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hεmax Cc
  let ρ : ℝ := 1 / 2 - 10 * ε
  let σ : ℝ := 3 + ε
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρhalf : ρ < 1 / 2 := by dsimp [ρ]; linarith
  have hσ : 3 < σ := by dsimp [σ]; linarith
  have hσfour : σ < 4 := by dsimp [σ]; linarith
  refine ⟨0, ?_⟩
  intro A _ J w _ _
  let B : ℕ := A * (3 * Cc) ^ Cc
  let E : ℕ := 100 * B + 1
  let W := WW J w
  have hW : 0 < W := WW_pos' J w
  obtain ⟨C, hC, X₀, hPrefix⟩ := hPrefix ρ σ hρ hρhalf hσ hσfour (B + 1) (E + 200)
  obtain ⟨N₀, hScale⟩ := phase_scale_bounds B (max X₀ ⌈Real.exp 1⌉₊) W hW
  refine ⟨(1 + 2 * Real.pi) * C, N₀, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  obtain ⟨hX, _, hQN, _, hKlog, hElog⟩ := hScale N Q X hN hQ hQlog hXlo hXhi
  let K := (Q : ℤ) * W
  let c := W * c₀ + b
  let ξ : ℝ := (Q : ℝ) * α
  let S := linArcModuli K X ρ
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hExp : Real.exp 1 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right X₀ ⌈Real.exp 1⌉₊).trans hX)
  have hLog : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hExp
  have hLog0 : 0 < Real.log X := zero_lt_one.trans_le hLog
  obtain ⟨hc, hcK, hAc⟩ := amenable_refined_residue hAmen hb hbW hc₀
  have hShift : c < K := by
    change W * (c₀ : ℤ) + b < (Q : ℤ) * W
    rw [mul_comm (Q : ℤ) W]
    exact hcK
  have hAK : Amenable K c := by
    change Amenable ((Q : ℤ) * W) (W * (c₀ : ℤ) + b)
    rw [mul_comm (Q : ℤ) W]
    exact hAc
  have hKlog' : (K : ℝ) ≤ Real.log X ^ (B + 1) := by
    simpa only [K, Int.cast_mul, Int.cast_natCast] using hKlog
  have hDist : distInt ξ * X ≤ Real.log X ^ E := by
    have hd := adapted_major_dist_mul_le hW hQ hQN hXhi hα
    rw [show -(Q : ℝ) * α = -ξ by dsimp [ξ]; ring, distInt_neg] at hd
    exact hd.trans hElog
  let Δ : ℝ := C * X / Real.log X ^ (E + 200)
  obtain ⟨hgSupport, hgBound⟩ := convType_support_and_bound hg
  have hP (k : ℕ) (hk : k ≤ X) :
      ∑ d ∈ S, ‖∑ j ∈ range k, linArcPoint K c X g d (X + j)‖ ≤ Δ :=
    hPrefix X hX₀ K c hAK hc hShift hKlog' g hg hgSupport hgBound k hk
  have hTwist := display71_sum_norm_twist_of_prefix_bound S (fun _ => 1)
    (fun _ _ => zero_le_one) X (fun d j => linArcPoint K c X g d (X + j)) ξ Δ
    (fun k hk => by simpa only [one_mul] using hP k hk)
  simp only [one_mul] at hTwist
  have hPhase (j : ℕ) :
      eC (-ξ * (X + j : ℕ)) = eC (-(ξ * X)) * eC (-(ξ * j)) := by
    unfold eC
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hD (d : ℕ) :
      ‖discLin K c X (fun m => eC (-ξ * m)) g d‖ =
        ‖∑ j ∈ range X, eC (-(ξ * j)) * linArcPoint K c X g d (X + j)‖ := by
    rw [hExpand]
    simp_rw [hPhase, mul_assoc]
    rw [← mul_sum, norm_mul, eC_norm, one_mul]
  have hFactor : 1 + 2 * Real.pi * distInt ξ * X ≤ (1 + 2 * Real.pi) * Real.log X ^ E := by
    have hPow1 : 1 ≤ Real.log X ^ E := one_le_pow₀ hLog
    have hPi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith only [hPow1, mul_le_mul_of_nonneg_left hDist hPi]
  change ∑ d ∈ S, ‖discLin K c X (fun m => eC (-ξ * m)) g d‖ ≤ _
  simp_rw [hD]
  calc
    _ ≤ (1 + 2 * Real.pi * distInt ξ * X) * Δ := hTwist
    _ ≤ ((1 + 2 * Real.pi) * Real.log X ^ E) * Δ :=
      mul_le_mul_of_nonneg_right hFactor (by dsimp [Δ]; positivity)
    _ = (1 + 2 * Real.pi) * C * X / Real.log X ^ 200 := by
      dsimp only [Δ]
      rw [pow_add (Real.log (X : ℝ)) E 200]
      field_simp [hLog0.ne'] <;> ring

end P06
end LeanLab.Teravainen2016

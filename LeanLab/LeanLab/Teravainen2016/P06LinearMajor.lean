/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, pages 39 to 40.
The unweighted prefix estimate feeds partial summation with the major-arc phase.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.Display71Discrepancy
import LeanLab.Teravainen2016.HalfIntervalRefinement
import LeanLab.Teravainen2016.P06LinearMajorLeaves_t357
import LeanLab.Teravainen2016.LinearMajorArcResidue
import LeanLab.PNTPort.BV.Helpers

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

/-- Helper: `d ≥ 1` for every `d ∈ linArcModuli K X ρ`. -/
private theorem linArcModuli_pos_t357 {K : ℤ} {X : ℕ} {ρ : ℝ} {d : ℕ}
    (hd : d ∈ linArcModuli K X ρ) : 0 < d := by
  obtain ⟨_, ⟨_, ps, hprod, _, hprime, _⟩, _⟩ := linArcModuli_mem_bound_z3m9 hd
  rw [← hprod]
  exact List.prod_pos (fun p hp => (hprime p hp).1.pos)

/-- Helper: rewriting `linArcModelCoeff K b d` using `Nat.totient ((K.natAbs / δ) * d)`. -/
private theorem linArcModelCoeff_eq_t357 {K b : ℤ} {d : ℕ}
    (hK : 0 < K) (hdK : IsCoprime (d : ℤ) K) :
    linArcModelCoeff K b d =
      (K : ℂ) * (((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) := by
  have hdKnat : Nat.Coprime d K.natAbs := by
    have h1 : Int.gcd (d : ℤ) K = 1 := Int.isCoprime_iff_gcd_eq_one.mp hdK
    simpa [Int.gcd] using h1
  have hK'dvd : K.natAbs / Int.gcd (b - 1) K ∣ K.natAbs :=
    Nat.div_dvd_of_dvd (Int.gcd_dvd_right (b - 1) K |> fun h => by
      simpa [Int.gcd] using Int.natCast_dvd.mp h)
  have hcop : Nat.Coprime (K.natAbs / Int.gcd (b - 1) K) d :=
    (hdKnat.symm).of_dvd_left hK'dvd
  have htot : Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) =
      Nat.totient (K.natAbs / Int.gcd (b - 1) K) * Nat.totient d :=
    Nat.totient_mul hcop
  unfold linArcModelCoeff
  rw [htot]
  push_cast
  simp only [one_div, mul_inv]
  ring

/-- Helper: exact bijection between prime indices in `Ico X (X + k)` and primes `p` in the
reduced residue class modulo `(K / δ) * d`. -/
private theorem linArc_prime_count_eq_residue_t357 {K b : ℤ} {X k d ℓ : ℕ}
    (hK : 0 < K) (hb : 0 ≤ b) (hbK : b < K) (hk : k ≤ X)
    (hℓ : ℓ ∈ linArcScales K b X d) {c : ℤ}
    (hc : ∀ z : ℤ,
      ((Int.gcd (b - 1) K : ℤ) * z ≡ -1 [ZMOD (d : ℤ)] ∧
        (Int.gcd (b - 1) K : ℤ) * z ≡ b - 1 [ZMOD K]) ↔
        z ≡ c [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]) :
    ((Ico X (X + k)).filter (fun n : ℕ =>
        (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
          (d : ℤ) ∣ K * (n : ℤ) + b)).card =
      ((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
        p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
          (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
          (((ℓ / Int.gcd (b - 1) K : ℕ) : ℤ) * p ≡ c
            [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]))).card := by
  obtain ⟨hℓ1, _, hℓgcd, _⟩ := linArcScales_mem_bound_z3m9 hℓ
  set δ : ℕ := Int.gcd (b - 1) K
  have hδdvdℓ : δ ∣ ℓ := by
    have h1 : Int.gcd (ℓ : ℤ) K ∣ ℓ := by
      simpa [Int.gcd] using Nat.gcd_dvd_left ℓ K.natAbs
    rwa [hℓgcd] at h1
  have hℓeq : (δ : ℤ) * ((ℓ / δ : ℕ) : ℤ) = (ℓ : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hδdvdℓ
  have hKnat : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  refine Finset.card_bij
    (fun n hn => Classical.choose (mem_filter.mp hn).2.1) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hEx, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hnX, hnXk⟩ := mem_Ico.mp hnI
    set p : ℕ := Classical.choose hEx
    have hpSpec : p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1 :=
      Classical.choose_spec hEx
    have hlo : K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 := by
      rw [← hpSpec.2]
      have : K * (X : ℤ) ≤ K * (n : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnX) hK.le
      linarith
    have hhi : (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b := by
      rw [← hpSpec.2]
      have : K * (n : ℤ) < K * ((X + k : ℕ) : ℤ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hnXk) hK
      linarith
    have hpbound : p < 2 * K.natAbs * X + K.natAbs := by
      have h1 : (p : ℤ) ≤ (ℓ : ℤ) * p := by
        nlinarith [show (1 : ℤ) ≤ (ℓ : ℤ) by exact_mod_cast hℓ1,
          show (0 : ℤ) ≤ (p : ℤ) by positivity]
      have h2 : K * ((X + k : ℕ) : ℤ) + b ≤ K * ((2 * X : ℕ) : ℤ) + K := by
        have hXk : ((X + k : ℕ) : ℤ) ≤ ((2 * X : ℕ) : ℤ) := by exact_mod_cast (by omega : X + k ≤ 2 * X)
        nlinarith
      have h3 : (p : ℤ) < (2 * K.natAbs * X + K.natAbs : ℕ) := by
        push_cast
        rw [hKnat]
        linarith
      exact_mod_cast h3
    have hmodD : (δ : ℤ) * (((ℓ / δ : ℕ) : ℤ) * p) ≡ -1 [ZMOD (d : ℤ)] := by
      rw [← mul_assoc, hℓeq, Int.modEq_iff_dvd]
      have : (-1 : ℤ) - (ℓ : ℤ) * p = -(K * (n : ℤ) + b) := by linarith [hpSpec.2]
      rw [this]
      exact dvd_neg.mpr hdvd
    have hmodK : (δ : ℤ) * (((ℓ / δ : ℕ) : ℤ) * p) ≡ b - 1 [ZMOD K] := by
      rw [← mul_assoc, hℓeq, Int.modEq_iff_dvd]
      exact ⟨-(n : ℤ), by linarith [hpSpec.2]⟩
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hpSpec.1.one_lt.le, hpbound⟩,
      hpSpec.1, hlo, hhi, (hc _).mp ⟨hmodD, hmodK⟩⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have hp₁ := (Classical.choose_spec (mem_filter.mp hn₁).2.1).2
    have hp₂ := (Classical.choose_spec (mem_filter.mp hn₂).2.1).2
    have hEq : K * (n₁ : ℤ) + b = K * (n₂ : ℤ) + b := by
      rw [hp₁, hp₂, heq]
    have hEq' : (n₁ : ℤ) = (n₂ : ℤ) := mul_left_cancel₀ hK.ne' (by linarith)
    exact_mod_cast hEq'
  · intro p hp
    obtain ⟨_, hpPrime, hlo, hhi, hcong⟩ := mem_filter.mp hp
    obtain ⟨hmodD, hmodK⟩ := (hc _).mpr hcong
    rw [← mul_assoc, hℓeq] at hmodD hmodK
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmodK.symm
    have hEq : K * m + b = (ℓ : ℤ) * p + 1 := by linarith
    have hmLo : (X : ℤ) ≤ m := by
      have : K * (X : ℤ) ≤ K * m := by linarith
      exact le_of_mul_le_mul_left this hK
    have hmHi : m < ((X + k : ℕ) : ℤ) := by
      have : K * m < K * ((X + k : ℕ) : ℤ) := by linarith
      exact lt_of_mul_lt_mul_left this hK.le
    have hmNonneg : 0 ≤ m := le_trans (Nat.cast_nonneg X) hmLo
    set n : ℕ := m.toNat
    have hnCast : (n : ℤ) = m := Int.toNat_of_nonneg hmNonneg
    have hnEq : K * (n : ℤ) + b = (ℓ : ℤ) * p + 1 := by rwa [hnCast]
    have hndvd : (d : ℤ) ∣ K * (n : ℤ) + b := by
      rw [hnEq]
      have hd1 : (d : ℤ) ∣ (-1 : ℤ) - (ℓ : ℤ) * p := Int.modEq_iff_dvd.mp hmodD
      have : (ℓ : ℤ) * p + 1 = -((-1 : ℤ) - (ℓ : ℤ) * p) := by ring
      rw [this]
      exact dvd_neg.mpr hd1
    have hnMem : n ∈ (Ico X (X + k)).filter (fun n : ℕ =>
        (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
          (d : ℤ) ∣ K * (n : ℤ) + b) := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ⟨p, hpPrime, hnEq⟩, hndvd⟩
      · exact_mod_cast (hnCast.symm ▸ hmLo)
      · exact_mod_cast (hnCast.symm ▸ hmHi)
    refine ⟨n, hnMem, ?_⟩
    have hch := (Classical.choose_spec (mem_filter.mp hnMem).2.1).2
    have hℓne : (ℓ : ℤ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
    have hpeq : (Classical.choose (mem_filter.mp hnMem).2.1 : ℤ) = (p : ℤ) :=
      mul_left_cancel₀ hℓne (by linarith [hnEq, hch])
    exact_mod_cast hpeq

private theorem choose_three_ge_sq_t357 (e : ℕ) :
    (e + 1) ^ 2 ≤ Nat.choose (e + 3) 3 := by
  cases e with
  | zero => norm_num
  | succ t =>
    have hfac : Nat.choose (t + 1 + 3) 3 =
        (t + 1 + 3) * (t + 1 + 2) * (t + 1 + 1) / 6 := by
      rw [Nat.choose_eq_descFactorial_div_factorial (t + 1 + 3) 3]
      have hdesc : (t + 1 + 3).descFactorial 3 =
          (t + 1 + 3) * (t + 1 + 2) * (t + 1 + 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
        simp only [Nat.descFactorial_zero]
        rw [show (t + 1 + 3) - 2 = t + 1 + 1 by omega,
            show (t + 1 + 3) - 1 = t + 1 + 2 by omega,
            show (t + 1 + 3) - 0 = t + 1 + 3 by omega]
        ring
      rw [hdesc]
      norm_num [Nat.factorial]
    rw [hfac, Nat.le_div_iff_mul_le (by norm_num : 0 < 6)]
    have hnonneg : 0 ≤ (t + 1) * (t + 2) * t := Nat.zero_le _
    nlinarith [hnonneg]

private theorem zeta_sq_eq_sigma_zero_t357 :
    (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2 = ArithmeticFunction.sigma 0 := by
  have h := ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)
  rw [ArithmeticFunction.pow_zero_eq_zeta] at h
  rw [pow_two]
  exact h

private theorem zeta_four_prime_pow_t357 {p e : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) (p ^ e) =
      Nat.choose (e + 3) 3 := by
  have h2 (x : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) (p ^ x) = x + 1 := by
    rw [zeta_sq_eq_sigma_zero_t357]
    exact ArithmeticFunction.sigma_zero_apply_prime_pow hp
  have h3 (x : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) (p ^ x) =
      Nat.choose (x + 2) 2 := by
    have hsplit : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3 =
        ArithmeticFunction.zeta * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) := by
      rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
    rw [hsplit, ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp x, Finset.sum_map]
    calc
      ∑ y ∈ Finset.range (x + 1),
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2) (p ^ y)
          = ∑ y ∈ Finset.range (x + 1), (y + 1).choose 1 := by
            refine Finset.sum_congr rfl fun y _ => by rw [h2 y, Nat.choose_one_right]
      _ = (x + 1 + 1).choose (1 + 1) := Nat.sum_range_add_choose x 1
      _ = Nat.choose (x + 2) 2 := by norm_num
  have hsplit : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4 =
      ArithmeticFunction.zeta * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) := by
    rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add, pow_one]
  rw [hsplit, ArithmeticFunction.zeta_mul_apply, Nat.divisors_prime_pow hp e, Finset.sum_map]
  calc
    ∑ x ∈ Finset.range (e + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) (p ^ x)
        = ∑ x ∈ Finset.range (e + 1), Nat.choose (x + 2) 2 :=
          Finset.sum_congr rfl fun x _ => h3 x
    _ = (e + 1 + 2).choose (2 + 1) := Nat.sum_range_add_choose e 2
    _ = Nat.choose (e + 3) 3 := by norm_num

private theorem card_divisors_sq_le_zeta_four_t357 (n : ℕ) :
    (Nat.divisors n).card ^ 2 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n := by
  by_cases hn : n = 0
  · subst n; simp
  have hmult : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have h4fac : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n =
      ∏ p ∈ n.primeFactors, Nat.choose (n.factorization p + 3) 3 := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmult hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun p hp =>
      zeta_four_prime_pow_t357 (Nat.prime_of_mem_primeFactors hp)
  rw [Nat.card_divisors hn, ← Finset.prod_pow, h4fac]
  exact Finset.prod_le_prod fun p _ => choose_three_ge_sq_t357 (n.factorization p)

private theorem sum_arith_pow_le_t357 (F : ArithmeticFunction ℝ)
    (hFnonneg : ∀ n, 0 ≤ F n) (k Y : ℕ) :
    ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n ≤ (∑ n ∈ Finset.Ioc 0 Y, F n) ^ k := by
  have hpow_nonneg : ∀ m n : ℕ, 0 ≤ (F ^ m) n := by
    intro m
    induction m with
    | zero =>
      intro n
      by_cases h : n = 1
      · subst n; simp
      · simp [h]
    | succ m ih =>
      intro n
      rw [pow_succ, ArithmeticFunction.mul_apply]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (hFnonneg x.2)
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hY : 1 ≤ Y
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb1; simp [hb1]
      · intro hmem; exfalso; apply hmem; simp only [Finset.mem_Ioc]; omega
    · have hempty : Finset.Ioc 0 Y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn; have := Finset.mem_Ioc.mp hn; omega
      rw [hempty]; simp
  | succ k ih =>
    let S : ℝ := ∑ n ∈ Finset.Ioc 0 Y, F n
    have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun n _ => hFnonneg n
    rw [pow_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (F ^ k) F Y]
    have hinner : ∀ n ∈ Finset.Ioc 0 Y, ∑ m ∈ Finset.Ioc 0 (Y / n), F m ≤ S := by
      intro n _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
          (Finset.mem_Ioc.mp hm).2.trans (Nat.div_le_self Y n)⟩)
        (fun m _ _ => hFnonneg m)
    calc
      ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n * ∑ m ∈ Finset.Ioc 0 (Y / n), F m
          ≤ ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n * S :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hinner n hn) (hpow_nonneg k n)
      _ = S * ∑ n ∈ Finset.Ioc 0 Y, (F ^ k) n := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ S * S ^ k := mul_le_mul_of_nonneg_left ih hSnonneg
      _ = S ^ (k + 1) := by rw [pow_succ, mul_comm]

private theorem weightF_pow_zeta_pow_t357 (F : ArithmeticFunction ℝ)
    (hF : ∀ m, m ≠ 0 → F m = 1 / (m : ℝ)) (k : ℕ) :
    ∀ n, 0 < n → (F ^ k) n =
      (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) / (n : ℝ) := by
  induction k with
  | zero =>
    intro n _
    by_cases h1 : n = 1
    · subst n; simp
    · simp [h1]
  | succ k ih =>
    intro n hn
    rw [pow_succ, ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (F ^ k) x.1 * F x.2 =
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 : ℕ) : ℝ) / (n : ℝ) := by
      intro x hx
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := fun h0 => by have : n = 0 := by rw [← hprod, h0, zero_mul]; omega
      have hx2 : x.2 ≠ 0 := fun h0 => by have : n = 0 := by rw [← hprod, h0, mul_zero]; omega
      rw [ih x.1 (Nat.pos_of_ne_zero hx1), hF x.2 hx2]
      have hcast : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
      rw [hcast]
      field_simp [Nat.cast_ne_zero.mpr hx1, Nat.cast_ne_zero.mpr hx2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    have hmul : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k + 1)) n =
        ∑ x ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) x.1 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 := by
      rw [pow_succ, ArithmeticFunction.mul_apply]
    rw [hmul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2 : x.2 ≠ 0 := fun h0 => by have : n = 0 := by rw [← hprod, h0, mul_zero]; omega
    rw [Nat.cast_mul, ArithmeticFunction.zeta_apply_ne hx2, Nat.cast_one, mul_one]

/-- Helper: harmonic weighted sum of a `ConvType` sequence `g`. -/
private theorem sum_g_div_le_t357 {X : ℕ} {σ : ℝ} {g : ℕ → ℂ} (hg : ConvType X σ g)
    (Y : ℕ) :
    ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ) ≤
      (Real.log Y) ^ 2 * (1 + Real.log Y) ^ 8 := by
  obtain ⟨α, β, hα, hβ, hRep⟩ := hg
  have hYlog_nonneg : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  let F : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else 1 / (n : ℝ), by simp⟩
  have hFn (n : ℕ) (hn : n ≠ 0) : F n = 1 / (n : ℝ) := by dsimp [F]; simp [hn]
  have hFnonneg (n : ℕ) : 0 ≤ F n := by
    by_cases hn : n = 0
    · simp [F, hn]
    · rw [hFn n hn]; positivity
  have hharm : ∑ n ∈ Finset.Ioc 0 Y, F n ≤ 1 + Real.log Y := by
    have heq : ∑ n ∈ Finset.Ioc 0 Y, F n = ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) := by
      have hIoc : (Finset.Ioc 0 Y : Finset ℕ) = Finset.Icc 1 Y := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
      exact Finset.sum_congr rfl fun n hn => hFn n (by have := Finset.mem_Icc.mp hn; omega)
    rw [heq]
    have hh := harmonic_le_one_add_log Y
    have hcast : ((harmonic Y : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 Y, (1 : ℝ) / (n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]; ring
    rw [← hcast]; exact hh
  let Sτ : ℝ := ∑ n ∈ Finset.Ioc 0 Y, ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ)
  have hSτ_nonneg : 0 ≤ Sτ := Finset.sum_nonneg fun n _ => by positivity
  have hSτ_le : Sτ ≤ (1 + Real.log Y) ^ 4 := by
    calc Sτ ≤ ∑ n ∈ Finset.Ioc 0 Y, (F ^ 4) n := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [weightF_pow_zeta_pow_t357 F hFn 4 n (Finset.mem_Ioc.mp hn).1]
          have hcast : (((Nat.divisors n).card ^ 2 : ℕ) : ℝ) ≤
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 4) n : ℕ) : ℝ) := by
            exact_mod_cast card_divisors_sq_le_zeta_four_t357 n
          rw [Nat.cast_pow] at hcast
          exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
      _ ≤ (∑ n ∈ Finset.Ioc 0 Y, F n) ^ 4 := sum_arith_pow_le_t357 F hFnonneg 4 Y
      _ ≤ (1 + Real.log Y) ^ 4 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hFnonneg n) hharm 4
  let Fac : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ), by simp⟩
  have hFac (n : ℕ) (hn : n ≠ 0) : Fac n = ((Nat.divisors n).card : ℝ) ^ 2 / (n : ℝ) := by
    dsimp [Fac]; simp [hn]
  have hFac_nonneg (n : ℕ) : 0 ≤ Fac n := by
    by_cases hn : n = 0
    · simp [Fac, hn]
    · rw [hFac n hn]; positivity
  have hsumFac : ∑ n ∈ Finset.Ioc 0 Y, Fac n = Sτ :=
    Finset.sum_congr rfl fun n hn => hFac n (Finset.mem_Ioc.mp hn).1.ne'
  have hFF (n : ℕ) (hn : 0 < n) :
      (Fac * Fac) n = ∑ x ∈ Nat.divisorsAntidiagonal n,
        ((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2 / (n : ℝ) := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := fun h0 => by have : n = 0 := by rw [← hprod, h0, zero_mul]; omega
    have hx2 : x.2 ≠ 0 := fun h0 => by have : n = 0 := by rw [← hprod, h0, mul_zero]; omega
    rw [hFac x.1 hx1, hFac x.2 hx2]
    have hcast : (n : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
    rw [hcast]
    field_simp [Nat.cast_ne_zero.mpr hx1, Nat.cast_ne_zero.mpr hx2]
  have hgle : ∀ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ) ≤ (Real.log Y) ^ 2 * (Fac * Fac) ℓ := by
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := (Finset.mem_Ioc.mp hℓ).1
    have hℓle : ℓ ≤ Y := (Finset.mem_Ioc.mp hℓ).2
    have hlog_le : Real.log (ℓ : ℝ) ≤ Real.log Y :=
      Real.log_le_log (by exact_mod_cast hℓpos) (by exact_mod_cast hℓle)
    have hnorm : ‖g ℓ‖ ≤ ∑ x ∈ Nat.divisorsAntidiagonal ℓ,
        (Real.log Y) ^ 2 * (((Nat.divisors x.1).card : ℝ) ^ 2 *
          ((Nat.divisors x.2).card : ℝ) ^ 2) := by
      rw [hRep]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => norm_nonneg _)).trans ?_
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : 0 < x.1 := by
        by_contra h0; have : x.1 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, zero_mul]; omega
      have hx2 : 0 < x.2 := by
        by_contra h0; have : x.2 = 0 := by omega
        have : ℓ = 0 := by rw [← hprod, this, mul_zero]; omega
      have hle1 : x.1 ≤ ℓ := Nat.le_of_dvd hℓpos ⟨x.2, hprod.symm⟩
      have hle2 : x.2 ≤ ℓ := Nat.le_of_dvd hℓpos ⟨x.1, by rw [mul_comm]; exact hprod.symm⟩
      have hlog1 : Real.log (x.1 : ℝ) ≤ Real.log Y :=
        (Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hle1)).trans hlog_le
      have hlog2 : Real.log (x.2 : ℝ) ≤ Real.log Y :=
        (Real.log_le_log (by exact_mod_cast hx2) (by exact_mod_cast hle2)).trans hlog_le
      have hlog1n : 0 ≤ Real.log (x.1 : ℝ) := Real.log_natCast_nonneg x.1
      have hlog2n : 0 ≤ Real.log (x.2 : ℝ) := Real.log_natCast_nonneg x.2
      calc ‖α x.1 * β x.2‖ = ‖α x.1‖ * ‖β x.2‖ := norm_mul _ _
        _ ≤ (((Nat.divisors x.1).card : ℝ) ^ 2 * Real.log (x.1 : ℝ)) *
              (((Nat.divisors x.2).card : ℝ) ^ 2 * Real.log (x.2 : ℝ)) :=
            mul_le_mul (hα x.1) (hβ x.2) (norm_nonneg _) (by positivity)
        _ = (((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2) *
              (Real.log (x.1 : ℝ) * Real.log (x.2 : ℝ)) := by ring
        _ ≤ (((Nat.divisors x.1).card : ℝ) ^ 2 * ((Nat.divisors x.2).card : ℝ) ^ 2) *
              ((Real.log Y) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [sq]; exact mul_le_mul hlog1 hlog2 hlog2n hYlog_nonneg
        _ = _ := by ring
    calc ‖g ℓ‖ / (ℓ : ℝ)
        ≤ (∑ x ∈ Nat.divisorsAntidiagonal ℓ,
            (Real.log Y) ^ 2 * (((Nat.divisors x.1).card : ℝ) ^ 2 *
              ((Nat.divisors x.2).card : ℝ) ^ 2)) / (ℓ : ℝ) :=
          div_le_div_of_nonneg_right hnorm (Nat.cast_nonneg ℓ)
      _ = (Real.log Y) ^ 2 * (Fac * Fac) ℓ := by
          rw [hFF ℓ hℓpos, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  have hFac_sq : ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ ≤ Sτ ^ 2 := by
    have h := sum_arith_pow_le_t357 Fac hFac_nonneg 2 Y
    rwa [pow_two, hsumFac] at h
  calc ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ Finset.Ioc 0 Y, (Real.log Y) ^ 2 * (Fac * Fac) ℓ := Finset.sum_le_sum hgle
    _ = (Real.log Y) ^ 2 * ∑ ℓ ∈ Finset.Ioc 0 Y, (Fac * Fac) ℓ := by rw [Finset.mul_sum]
    _ ≤ (Real.log Y) ^ 2 * Sτ ^ 2 := mul_le_mul_of_nonneg_left hFac_sq (sq_nonneg _)
    _ ≤ (Real.log Y) ^ 2 * (1 + Real.log Y) ^ 8 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc Sτ ^ 2 ≤ ((1 + Real.log Y) ^ 4) ^ 2 := pow_le_pow_left₀ hSτ_nonneg hSτ_le 2
          _ = (1 + Real.log Y) ^ 8 := by ring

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
  obtain ⟨C₁, hC₁, X₁, hPNT⟩ := leaf_P06_linear_major_pnt_model_t357 B (H + B + 11)
  obtain ⟨C₂, hC₂, X₂, hCop⟩ := leaf_P06_linear_major_coprime_insert_t357 ρ hρ hρhalf B H
  obtain ⟨C₃, hC₃, X₃, hBV⟩ := leaf_P06_linear_major_bv_conv_t357 ρ σ hρ hρhalf hσ hσfour B H
  obtain ⟨Cφ, hCφ, hφsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let C₁' : ℝ := C₁ * Cφ * (2 : ℝ) ^ 9
  refine ⟨C₃ + C₂ + C₁', by positivity, max (max X₁ X₂) (max X₃ 3), ?_⟩
  intro X hX K b _ hb hbK hKlog g hg hgSupp hgBound k hk
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX₃ : X₃ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hK : 0 < K := lt_of_le_of_lt hb hbK
  have hlogX1 : 1 ≤ Real.log (X : ℝ) := by
    have hExp : Real.exp 1 ≤ (X : ℝ) :=
      le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) (by exact_mod_cast hX3)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hExp
  have hlogXpos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hlogX1
  -- Choose the CRT residue c d for each d ∈ linArcModuli K X ρ
  have hcEx : ∀ d ∈ linArcModuli K X ρ,
      ∃ c : ℤ, IsCoprime c ((K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)) ∧
        ∀ z : ℤ, ((Int.gcd (b - 1) K : ℤ) * z ≡ -1 [ZMOD (d : ℤ)] ∧
          (Int.gcd (b - 1) K : ℤ) * z ≡ b - 1 [ZMOD K]) ↔
          z ≡ c [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)] := by
    intro d hd
    have hKd : IsCoprime K (d : ℤ) := (linArcModuli_mem_bound_z3m9 hd).2.2.symm
    exact linear_major_arc_residue hK hKd
  let c : ℕ → ℤ := fun d => if hd : d ∈ linArcModuli K X ρ then Classical.choose (hcEx d hd) else 0
  have hcCop : ∀ d ∈ linArcModuli K X ρ,
      IsCoprime (c d) ((K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)) := by
    intro d hd
    simp only [c, dif_pos hd]
    exact (Classical.choose_spec (hcEx d hd)).1
  have hcIff : ∀ d ∈ linArcModuli K X ρ,
      ∀ z : ℤ, ((Int.gcd (b - 1) K : ℤ) * z ≡ -1 [ZMOD (d : ℤ)] ∧
        (Int.gcd (b - 1) K : ℤ) * z ≡ b - 1 [ZMOD K]) ↔
        z ≡ c d [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)] := by
    intro d hd
    simp only [c, dif_pos hd]
    exact (Classical.choose_spec (hcEx d hd)).2
  -- Define the three terms for each d
  let T_bv (d : ℕ) : ℂ :=
    ∑ ℓ ∈ linArcScales K b X d, g ℓ *
      ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
          p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
            (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
            (((ℓ / Int.gcd (b - 1) K : ℕ) : ℤ) * p ≡ c d
              [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]))).card : ℂ) -
        (((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
          (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
              p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
                Nat.Coprime ((ℓ / Int.gcd (b - 1) K) * p)
                  ((K.natAbs / Int.gcd (b - 1) K) * d))).card : ℂ))
  let T_cop (d : ℕ) : ℂ :=
    ∑ ℓ ∈ linArcScales K b X d, g ℓ *
      ((((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
        ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
            p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
              (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
              Nat.Coprime ((ℓ / Int.gcd (b - 1) K) * p)
                ((K.natAbs / Int.gcd (b - 1) K) * d))).card : ℂ) -
          (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
            p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
              (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ)))
  let T_pnt (d : ℕ) : ℂ :=
    ∑ ℓ ∈ linArcScales K b X d, g ℓ *
      ((((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
        ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
            p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
              (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ) -
          (K : ℂ) * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n))
  have hSplit (d : ℕ) (hd : d ∈ linArcModuli K X ρ) :
      ∑ j ∈ range k, linArcPoint K b X g d (X + j) = T_bv d + T_cop d + T_pnt d := by
    rw [linArc_prefix_expand_z3m9 K b X k hk g d]
    dsimp only [T_bv, T_cop, T_pnt]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hcard := linArc_prime_count_eq_residue_t357 hK hb hbK hk hℓ (hcIff d hd)
    have hcoeff := linArcModelCoeff_eq_t357 (b := b) hK (linArcModuli_mem_bound_z3m9 hd).2.2
    have hsum1 : (∑ _n ∈ (Ico X (X + k)).filter (fun n : ℕ =>
        (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
          (d : ℤ) ∣ K * (n : ℤ) + b), (1 : ℂ)) =
        (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
          p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
            (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
            (((ℓ / Int.gcd (b - 1) K : ℕ) : ℤ) * p ≡ c d
              [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * (d : ℤ)]))).card : ℂ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsum1, hcoeff]
    ring
  -- Bound the PNT term sum over d
  have hBound_pnt : ∑ d ∈ linArcModuli K X ρ, ‖T_pnt d‖ ≤ C₁' * X / Real.log X ^ H := by
    set Y : ℕ := ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊
    set D : ℕ := ⌊(X : ℝ) ^ ρ⌋₊
    have hYX : (Y : ℝ) ≤ (X : ℝ) := by
      have h1 : (Y : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      have h2 : (X : ℝ) ^ ((9 : ℝ) / 10) ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
      simpa using h1.trans h2
    have hDX : (D : ℝ) ≤ (X : ℝ) := by
      have h1 : (D : ℝ) ≤ (X : ℝ) ^ ρ :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      have h2 : (X : ℝ) ^ ρ ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
      simpa using h1.trans h2
    have hlogY : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) := by
      by_cases hY0 : Y = 0
      · simp [hY0, hlogXpos.le]
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hY0) hYX
    have hlogD : Real.log (D : ℝ) ≤ Real.log (X : ℝ) := by
      by_cases hD0 : D = 0
      · simp [hD0, hlogXpos.le]
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD0) hDX
    have hK'pos : 0 < K.natAbs / Int.gcd (b - 1) K := by
      have hgpos : 0 < Int.gcd (b - 1) K := Int.gcd_pos_of_ne_zero_right (b - 1) hK.ne'
      have hgdvd : Int.gcd (b - 1) K ∣ K.natAbs := by
        simpa [Int.gcd] using Int.natCast_dvd.mp (Int.gcd_dvd_right (b - 1) K)
      exact Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hK.ne') hgdvd) hgpos
    have hφK'ge1 : (1 : ℝ) ≤ (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hK'pos
    have hEachD : ∀ d ∈ linArcModuli K X ρ,
        ‖T_pnt d‖ ≤ (1 / (d.totient : ℝ)) *
          ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) *
            ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)) := by
      intro d hd
      have hdpos : 0 < d := linArcModuli_pos_t357 hd
      have hdKnat : Nat.Coprime d K.natAbs := by
        have h1 : Int.gcd (d : ℤ) K = 1 :=
          Int.isCoprime_iff_gcd_eq_one.mp (linArcModuli_mem_bound_z3m9 hd).2.2
        simpa [Int.gcd] using h1
      have hK'dvd : K.natAbs / Int.gcd (b - 1) K ∣ K.natAbs :=
        Nat.div_dvd_of_dvd (by simpa [Int.gcd] using Int.natCast_dvd.mp (Int.gcd_dvd_right (b - 1) K))
      have htot : Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) =
          Nat.totient (K.natAbs / Int.gcd (b - 1) K) * Nat.totient d :=
        Nat.totient_mul ((hdKnat.symm).of_dvd_left hK'dvd)
      have hφinv : (1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) ≤
          (1 : ℝ) / (d.totient : ℝ) := by
        rw [htot, Nat.cast_mul]
        have hdφ : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
        exact one_div_le_one_div_of_le hdφ (le_mul_of_one_le_left hdφ.le hφK'ge1)
      have hSub : linArcScales K b X d ⊆ Finset.Ioc 0 Y := by
        intro ℓ hℓ
        obtain ⟨hℓ1, hℓY, _, _⟩ := linArcScales_mem_bound_z3m9 hℓ
        exact Finset.mem_Ioc.mpr ⟨hℓ1, hℓY⟩
      calc ‖T_pnt d‖
          ≤ ∑ ℓ ∈ linArcScales K b X d,
              ‖g ℓ * ((((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
                ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                    p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                      (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ) -
                  (K : ℂ) * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ℓ ∈ linArcScales K b X d,
              (1 / (d.totient : ℝ)) *
                ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) * (‖g ℓ‖ / (ℓ : ℝ))) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            obtain ⟨hℓ1, hℓY, _, _⟩ := linArcScales_mem_bound_z3m9 hℓ
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            have hDiff : ‖(((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                  p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                    (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ) -
                (K : ℂ) * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n‖ ≤
                C₁ * (K : ℝ) * X / ((ℓ : ℝ) * Real.log X ^ (H + B + 11)) := by
              have hReal : (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                    p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                      (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ) -
                  (K : ℂ) * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n =
                  (((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                    p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                      (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℝ) -
                  (K : ℝ) * ∑ n ∈ Ico X (X + k),
                    1 / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))) : ℂ) := by
                unfold linArcDenominator
                push_cast
                rfl
              rw [hReal, Complex.norm_real, Real.norm_eq_abs]
              exact hPNT X hX₁ K b hK hb hbK hKlog ℓ hℓ1 hℓY k hk
            have h1 := mul_le_mul hφinv hDiff (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (g ℓ))
            refine h2.trans_eq ?_
            simp only [div_eq_mul_inv, mul_inv]
            ring
        _ = (1 / (d.totient : ℝ)) *
              ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) *
                ∑ ℓ ∈ linArcScales K b X d, ‖g ℓ‖ / (ℓ : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 / (d.totient : ℝ)) *
              ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) *
                ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    have hModSub : linArcModuli K X ρ ⊆ Finset.Icc 1 D := by
      intro d hd
      exact Finset.mem_Icc.mpr ⟨linArcModuli_pos_t357 hd, (linArcModuli_mem_bound_z3m9 hd).1⟩
    have hDsum : ∑ d ∈ linArcModuli K X ρ, (1 : ℝ) / (d.totient : ℝ) ≤
        Cφ * (2 * Real.log (X : ℝ)) := by
      calc ∑ d ∈ linArcModuli K X ρ, (1 : ℝ) / (d.totient : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d.totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hModSub (fun _ _ _ => by positivity)
        _ ≤ Cφ * (1 + Real.log (D : ℝ)) := hφsum D
        _ ≤ Cφ * (2 * Real.log (X : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hCφ.le
            linarith
    have hGsum : ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ) ≤
        (2 : ℝ) ^ 8 * Real.log (X : ℝ) ^ 10 := by
      calc ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)
          ≤ (Real.log (Y : ℝ)) ^ 2 * (1 + Real.log (Y : ℝ)) ^ 8 := sum_g_div_le_t357 hg Y
        _ ≤ (Real.log (X : ℝ)) ^ 2 * (2 * Real.log (X : ℝ)) ^ 8 := by
            apply mul_le_mul
            · exact pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hlogY 2
            · exact pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg Y]) (by linarith) 8
            · positivity
            · positivity
        _ = (2 : ℝ) ^ 8 * Real.log (X : ℝ) ^ 10 := by ring
    calc ∑ d ∈ linArcModuli K X ρ, ‖T_pnt d‖
        ≤ ∑ d ∈ linArcModuli K X ρ,
            (1 / (d.totient : ℝ)) *
              ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) *
                ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)) :=
          Finset.sum_le_sum hEachD
      _ = (∑ d ∈ linArcModuli K X ρ, (1 : ℝ) / (d.totient : ℝ)) *
            ((C₁ * (K : ℝ) * X / Real.log X ^ (H + B + 11)) *
              ∑ ℓ ∈ Finset.Ioc 0 Y, ‖g ℓ‖ / (ℓ : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (Cφ * (2 * Real.log (X : ℝ))) *
            ((C₁ * Real.log (X : ℝ) ^ B * X / Real.log (X : ℝ) ^ (H + B + 11)) *
              ((2 : ℝ) ^ 8 * Real.log (X : ℝ) ^ 10)) := by
          apply mul_le_mul hDsum _ (by positivity) (by positivity)
          apply mul_le_mul _ hGsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKlog hC₁) (Nat.cast_nonneg X)
      _ = C₁' * X / Real.log (X : ℝ) ^ H := by
          dsimp only [C₁']
          have hpow : Real.log (X : ℝ) ^ (H + B + 11) =
              Real.log (X : ℝ) ^ H * Real.log (X : ℝ) ^ B * Real.log (X : ℝ) ^ 11 := by
            rw [pow_add, pow_add]
          rw [hpow]
          field_simp [hlogXpos.ne']
          ring
  have hBound_bv : ∑ d ∈ linArcModuli K X ρ, ‖T_bv d‖ ≤ C₃ * X / Real.log X ^ H :=
    hBV X hX₃ K b hK hb hbK hKlog g hg hgSupp hgBound c hcCop k hk
  have hBound_cop : ∑ d ∈ linArcModuli K X ρ, ‖T_cop d‖ ≤ C₂ * X / Real.log X ^ H :=
    hCop X hX₂ K b hK hb hbK hKlog g hgBound k hk
  calc ∑ d ∈ linArcModuli K X ρ, ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖
      ≤ ∑ d ∈ linArcModuli K X ρ, (‖T_bv d‖ + ‖T_cop d‖ + ‖T_pnt d‖) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [hSplit d hd]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = (∑ d ∈ linArcModuli K X ρ, ‖T_bv d‖) +
          (∑ d ∈ linArcModuli K X ρ, ‖T_cop d‖) +
          (∑ d ∈ linArcModuli K X ρ, ‖T_pnt d‖) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ C₃ * X / Real.log X ^ H + C₂ * X / Real.log X ^ H + C₁' * X / Real.log X ^ H :=
        add_le_add (add_le_add hBound_bv hBound_cop) hBound_pnt
    _ = (C₃ + C₂ + C₁') * X / Real.log X ^ H := by ring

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

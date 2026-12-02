/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD Task674
open scoped BigOperators Topology Classical

/-- Liu and Zhan 1997 page 382 after display 13, applied to P0088 page 10
Lemma 3.2. Cauchy in the first variable bounds the short bilinear energy
by the size of its first range times the sum of fixed-divisor energies.
Enlarge the integration support before opening these squares. Each resulting
pair then has the full triangular overlap. -/
theorem type_two_pair_energy (x y M α : ℝ) (hx : 3 ≤ x) (hy : 0 ≤ y)
    (am bk : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ 1) :
    let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
    let S := Finset.range N
    let D := (Finset.range (⌊2 * M⌋₊ + 1)).filter
      (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
    let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then bk (n / m) * phase n else 0
    (∫ t in x..2 * x,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
          (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            am m * bk (n / m)) * phase n‖ ^ 2) ≤
      (D.card : ℝ) * ∑ m ∈ D, ∑ n ∈ S, ∑ k ∈ S,
        max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) *
          (f m n * (starRingEnd ℂ) (f m k)).re := by
  dsimp only
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let S := Finset.range N
  let D := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let f (m n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then bk (n / m) * phase n else 0
  let coeff (n : ℕ) :=
    (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
      am m * bk (n / m)) * phase n
  let W (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  let G (m : ℕ) (t : ℝ) := ‖∑ n ∈ W t, f m n‖ ^ 2
  change (∫ t in x..2 * x, ‖∑ n ∈ W t, coeff n‖ ^ 2) ≤ _
  have hD (m : ℕ) : m ∈ D ↔ M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M := by
    simp only [D, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.right, fun h => ⟨Nat.le_floor h.2.le, h⟩⟩
  have hRegroup (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      (∑ n ∈ W t, coeff n) = ∑ m ∈ D, am m * ∑ n ∈ W t, f m n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hwin := (Finset.mem_filter.mp hn).2
    have hsmall : x < (n : ℝ) ^ 2 := ht.1.trans_lt hwin.1
    have hn0 : n ≠ 0 := by
      rintro rfl
      norm_num at hsmall
      linarith
    simp only [coeff, f, hsmall, and_true, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr
    · ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, hD]
      tauto
    · intro m _
      ring
  have hPt (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      ‖∑ n ∈ W t, coeff n‖ ^ 2 ≤ (D.card : ℝ) * ∑ m ∈ D, G m t := by
    rw [hRegroup t ht]
    calc
      _ ≤ (∑ m ∈ D, ‖am m * ∑ n ∈ W t, f m n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ m ∈ D, ‖∑ n ∈ W t, f m n‖) ^ 2 := by
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun m _ => norm_nonneg _) _ 2
        exact Finset.sum_le_sum fun m _ => by
          rw [norm_mul]
          simpa using mul_le_mul_of_nonneg_right (ha m) (norm_nonneg (∑ n ∈ W t, f m n))
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hxa : x ≤ 2 * x := by linarith
  have hstep₁ : IntervalIntegrable (fun t : ℝ => ‖∑ n ∈ W t, coeff n‖ ^ 2) volume x (2 * x) :=
    short_sum_sq_intervalIntegrable S coeff y x (2 * x)
  have hstep₂ (m : ℕ) (a b : ℝ) : IntervalIntegrable (G m) volume a b :=
    short_sum_sq_intervalIntegrable S (f m) y a b
  have hsum : IntervalIntegrable (fun t : ℝ => ∑ m ∈ D, G m t) volume x (2 * x) := by
    convert IntervalIntegrable.sum D (fun m _ => hstep₂ m x (2 * x)) using 1
    ext t
    simp only [Finset.sum_apply]
  have hN : Real.sqrt (3 * x) < (N : ℝ) := by
    dsimp [N]
    push_cast
    exact Nat.lt_floor_add_one _
  have hR : 2 * x ≤ (N : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg (3 * x)) hN.le 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * x)] at h
    linarith
  have hEach (m : ℕ) : (∫ t in x..2 * x, G m t) ≤
      ∑ n ∈ S, ∑ k ∈ S, max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|) *
        (f m n * (starRingEnd ℂ) (f m k)).re := by
    have hw := short_sum_energy_eq_triangle S (f m) N
      (fun n hn => (Finset.mem_range.mp hn).le) y hy
    refine (intervalIntegral.integral_mono_interval (a := x) (b := 2 * x)
      (by linarith : -y ≤ x) hxa hR ?_ (hstep₂ m (-y) ((N : ℝ) ^ 2))).trans_eq hw
    exact Filter.Eventually.of_forall fun t => sq_nonneg _
  calc
    _ ≤ ∫ t in x..2 * x, (D.card : ℝ) * ∑ m ∈ D, G m t :=
      intervalIntegral.integral_mono_on hxa hstep₁ (hsum.const_mul _) hPt
    _ = (D.card : ℝ) * ∑ m ∈ D, ∫ t in x..2 * x, G m t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun m _ => hstep₂ m x (2 * x))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hEach m) (Nat.cast_nonneg _)

end LeanLab.KumchevLiu2007.BlockSplit628

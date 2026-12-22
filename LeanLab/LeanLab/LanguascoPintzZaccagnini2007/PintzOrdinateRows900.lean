import LeanLab.LanguascoPintzZaccagnini2007.PintzEndpoint869
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith

/-!
Pintz 2018 page 27, display 8.22 and the estimate of its reciprocal ordinate gaps.
The estimate applies to indexed zeros and to zeros weighted by their multiplicities.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory intervalIntegral

/-- A unit-window mass bound controls a reciprocal ordinate-gap row through
the harmonic sum. For a zero set the weights are the analytic multiplicities. -/
theorem pintz_ordinate_row900 {ι : Type*} (S : Finset ι) (t w : ι → ℝ)
    {R p A : ℝ} (hp : |p| ≤ R) (hA : 0 ≤ A) (ht : ∀ i ∈ S, |t i| ≤ R)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hwindow : ∀ c : ℝ, |c| ≤ 3 * R + 1 →
      ∑ i ∈ S.filter (fun i => |t i - c| ≤ 1), w i ≤ A) :
    (∑ i ∈ S, w i / (1 + |t i - p|)) ≤
      2 * A * (1 + Real.log ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ)) := by
  classical
  let N := ⌊2 * R⌋₊ + 1
  let k (i : ι) := ⌊|t i - p|⌋₊ + 1
  let B (d : ℕ) := S.filter (fun i => k i = d)
  have hR : 0 ≤ R := (abs_nonneg p).trans hp
  have hk (i : ι) (hi : i ∈ S) : k i ∈ Icc 1 N := by
    have hd : |t i - p| ≤ 2 * R := by
      have h := abs_sub_le (t i) 0 p
      rw [sub_zero, zero_sub, abs_neg] at h
      linarith [ht i hi]
    exact mem_Icc.mpr ⟨by dsimp [k]; omega, Nat.succ_le_succ (Nat.floor_mono hd)⟩
  have hrange (d : ℕ) (i : ι) (hi : i ∈ B d) :
      (d : ℝ) - 1 ≤ |t i - p| ∧ |t i - p| ≤ (d : ℝ) := by
    have h := (mem_filter.mp hi).2
    dsimp [k] at h
    rw [← h, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [Nat.floor_le (abs_nonneg (t i - p))],
      (Nat.lt_floor_add_one _).le⟩
  have hmass (d : ℕ) (hd : d ∈ Icc 1 N) : (∑ i ∈ B d, w i) ≤ 2 * A := by
    have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hdmax : (d : ℝ) ≤ 2 * R + 1 := by
      have hn : (d : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hd).2
      dsimp [N] at hn
      push_cast at hn
      linarith [Nat.floor_le (by linarith : 0 ≤ 2 * R)]
    have hplus : |p + (d : ℝ)| ≤ 3 * R + 1 := by
      linarith [abs_add_le p (d : ℝ), abs_of_nonneg hd₀]
    have hminus : |p - (d : ℝ)| ≤ 3 * R + 1 := by
      linarith [abs_sub p (d : ℝ), abs_of_nonneg hd₀]
    have hpw : (B d).filter (fun i => p ≤ t i) ⊆
        S.filter (fun i => |t i - (p + (d : ℝ))| ≤ 1) := by
      intro i hi
      obtain ⟨hi, hp'⟩ := mem_filter.mp hi
      have h := hrange d i hi
      rw [abs_of_nonneg (sub_nonneg.mpr hp')] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hmw : (B d).filter (fun i => ¬ p ≤ t i) ⊆
        S.filter (fun i => |t i - (p - (d : ℝ))| ≤ 1) := by
      intro i hi
      obtain ⟨hi, hp'⟩ := mem_filter.mp hi
      have h := hrange d i hi
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hp'))] at h
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hpos (c : ℝ) (i : ι) (hi : i ∈ S.filter (fun i => |t i - c| ≤ 1)) :
        0 ≤ w i := hw i (mem_filter.mp hi).1
    have h1 := (sum_le_sum_of_subset_of_nonneg hpw
      (fun i hi _ => hpos _ i hi)).trans (hwindow _ hplus)
    have h2 := (sum_le_sum_of_subset_of_nonneg hmw
      (fun i hi _ => hpos _ i hi)).trans (hwindow _ hminus)
    have hsplit := sum_filter_add_sum_filter_not (B d) (fun i => p ≤ t i) w
    linarith
  have hrow (d : ℕ) (hd : d ∈ Icc 1 N) :
      (∑ i ∈ B d, w i / (1 + |t i - p|)) ≤ 2 * A * (d : ℝ)⁻¹ := by
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    calc
      _ ≤ ∑ i ∈ B d, w i * (d : ℝ)⁻¹ := by
        refine sum_le_sum fun i hi => ?_
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (hw i (mem_filter.mp hi).1)
        exact inv_anti₀ hd₀ (by linarith [(hrange d i hi).1])
      _ = (∑ i ∈ B d, w i) * (d : ℝ)⁻¹ := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmass d hd) (inv_nonneg.mpr hd₀.le)
  calc
    _ = ∑ d ∈ Icc 1 N, ∑ i ∈ B d, w i / (1 + |t i - p|) :=
      (sum_fiberwise_of_maps_to hk _).symm
    _ ≤ ∑ d ∈ Icc 1 N, 2 * A * (d : ℝ)⁻¹ := sum_le_sum hrow
    _ = 2 * A * (harmonic N : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N)
      (mul_nonneg (by norm_num) hA)

/-- Pintz display 8.22. A unit-window bound for indexed zeros gives the
integrated energy bound with a logarithmic factor from the ordinate row. -/
theorem pintz_zero_energy_of_unit_counts900 {ι : Type*} (S : Finset ι)
    (ρ a : ι → ℂ) {x R A : ℝ} (hx : 0 < x) (hA : 0 ≤ A)
    (hρ : ∀ i ∈ S, 0 ≤ (ρ i).re ∧ (ρ i).re ≤ 1 ∧ |(ρ i).im| ≤ R)
    (hcount : ∀ c : ℝ, |c| ≤ 3 * R + 1 →
      ((S.filter (fun i => |(ρ i).im - c| ≤ 1)).card : ℝ) ≤ A) :
    (∫ u : ℝ in x..3 * x, ‖∑ i ∈ S, a i * (u : ℂ) ^ ρ i‖ ^ 2) ≤
      108 * x * (2 * A * (1 + Real.log ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ))) *
        ∑ i ∈ S, (‖a i‖ * x ^ (ρ i).re) ^ 2 := by
  refine pintz_zero_sum_energy_of_row_bound869 S ρ a hx
    (fun i hi => ⟨(hρ i hi).1, (hρ i hi).2.1⟩) ?_
  intro j hj
  have hh := pintz_ordinate_row900 S (fun i => (ρ i).im) (fun _ => 1)
    (hρ j hj).2.2 hA (fun i hi => (hρ i hi).2.2) (fun _ _ => zero_le_one)
    (fun c hc => by simpa using hcount c hc)
  simpa only [one_div, abs_sub_comm (ρ j).im] using hh

#print axioms pintz_ordinate_row900
#print axioms pintz_zero_energy_of_unit_counts900

end LeanLab.LPZ2007

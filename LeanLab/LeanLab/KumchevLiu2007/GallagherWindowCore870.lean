import LeanLab.KumchevLiu2007.Prep1121DKLMajorCut

/-!
The logarithmic width estimate and the integer window identities for
Kumchev and Liu, pages 4 and 6. AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.KumchevLiu2007.Prep1122KLGallagherCut

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem eventually_big (B : ℝ) :
    ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ X ∧ 1 ≤ Real.log X ∧
      2 * (Real.log X ^ B) ^ (6 : ℕ) < X ^ (7 / 18 : ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (6 * B) (by norm_num : (0 : ℝ) < 7 / 18)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [ht, Filter.eventually_ge_atTop (Real.exp 1)] with X hsmall hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hX
  have hLp : 0 < Real.log X := by linarith
  have hy : 0 < X ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hsmall' : Real.log X ^ (6 * B) ≤ (1 / 4 : ℝ) * X ^ (7 / 18 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp (6 * B)),
      abs_of_pos hy] using hsmall
  refine ⟨le_trans (Real.one_le_exp zero_le_one) hX, hL, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
  rw [show B * ((6 : ℕ) : ℝ) = 6 * B by push_cast; ring]
  linarith

/-- PROVED. On the open unit interval from k - L to k - L + 1 the fixed window sum over
x < n <= x + L is the Gallagher window sum ending at k. -/
theorem window_eq_win (a : ℕ → ℂ) (N L k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo ((k : ℝ) - L) ((k : ℝ) - L + 1)) :
    ∑ n ∈ (Finset.range N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n =
      LeanLab.PNTPort.Gallagher.win a N L k := by
  unfold LeanLab.PNTPort.Gallagher.win
  refine Finset.sum_congr (Finset.filter_congr fun n _ => ?_) fun _ _ => rfl
  obtain ⟨h1, h2⟩ := hx
  constructor
  · rintro ⟨hn1, hn2⟩
    constructor
    · have : (n : ℝ) < k + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · have : (k : ℝ) < n + L := by linarith
      exact_mod_cast this
  · rintro ⟨hn1, hn2⟩
    have hn1' : (n : ℝ) ≤ k := by exact_mod_cast hn1
    have hn2' : k + 1 ≤ n + L := hn2
    have hn2'' : (k : ℝ) + 1 ≤ n + L := by exact_mod_cast hn2'
    constructor <;> linarith

/-- PROVED. The Gallagher window mean square over integer k is the integral over real x
of the squared fixed window sums over x < n <= x + L, the form the Saffari and Vaughan
device of P0088 reference 21 works with. Support for a prover of the LEAF
saffari_vaughan_device; not used by the assembly. -/
theorem win_sum_eq_integral (a : ℕ → ℂ) (N L : ℕ) :
    ∑ k ∈ Finset.range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L k‖ ^ 2 =
      ∫ x in (-(L : ℝ))..(N : ℝ),
        ‖∑ n ∈ (Finset.range N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2 := by
  set f : ℝ → ℝ := fun x =>
    ‖∑ n ∈ (Finset.range N).filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + L), a n‖ ^ 2 with hf
  have hpiece : ∀ k : ℕ, Set.EqOn f (fun _ => ‖LeanLab.PNTPort.Gallagher.win a N L k‖ ^ 2)
      (Set.uIoo ((k : ℝ) - L) (((k + 1 : ℕ) : ℝ) - L)) := by
    intro k x hx
    rw [Set.uIoo_of_le (by push_cast; linarith)] at hx
    have hx' : x ∈ Set.Ioo ((k : ℝ) - L) ((k : ℝ) - L + 1) := by
      push_cast at hx; constructor <;> linarith [hx.1, hx.2]
    simp only [hf, window_eq_win a N L k hx']
  have hint : ∀ k < N + L, IntervalIntegrable f volume ((k : ℝ) - L) (((k + 1 : ℕ) : ℝ) - L) :=
    fun k _ => (intervalIntegrable_const).congr_uIoo (fun x hx => (hpiece k hx).symm)
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) - L) (μ := volume) hint
  simp only [Nat.cast_zero, zero_sub] at hs
  have hN : ((N + L : ℕ) : ℝ) - L = N := by push_cast; ring
  rw [hN] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr_uIoo (hpiece k), intervalIntegral.integral_const]
  push_cast
  simp

end LeanLab.KumchevLiu2007.Prep1122KLGallagherCut

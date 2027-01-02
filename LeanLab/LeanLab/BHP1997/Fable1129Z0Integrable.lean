/-
CLOUD S5, burst fable-20261129, step z0-integrable. PROOF of the LEAF
`DQSub519Principal.leaf_window_integrable_z0` of `DQSub519PrincipalSplit.lean`.
Source: P0069 Baker Harman Pintz 1997, pages 43 to 44 and page 52, display 5.19 at
`z0 = 1/T0^2`. The step is tacit in the paper: the squared Perron error and the squared Perron
integral over `T0 ≤ |t| ≤ Y` are interval integrable in `y` on `[Y/2, 3Y]`.

The proof is pure continuity plus boundedness. `perron_integral_contOn_general` and
`perron_contOn_general` redo `DQLeaf518SplitFeed1122.perron_contOn` with arbitrary integration
limits `lo..hi`, needed for the two tail integrals `(-Y)..(-T0)` and `T0..Y`. The window sum is
measurable and bounded, by `window_measurable` and `window_bound` of the same file.

No new definition. No sorry. AI wrote the Lean code. Binary Goldbach is open; nothing here
changes that.
-/
import LeanLab.BHP1997.DQLowerExceptional520Split
import LeanLab.BHP1997.DQLeaf518SplitFeed1122Lemma29

namespace LeanLab.BHP1997.Fable1129Z0Integrable
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-- P0069 pages 43 to 44, tacit: the Perron integral over any `t` range `lo..hi`, without the
factor `1/(2π)`, is continuous in `y` on `[a, ∞)` for `a > 0`, `z ≥ 0`. General limit form of
`DQLeaf518SplitFeed1122.perron_contOn`. PROVED. -/
theorem perron_integral_contOn_general (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m) (c : ℕ → ℂ)
    (lo hi z a : ℝ) (hz : 0 ≤ z) (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ∫ t in lo..hi,
      (∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) (Set.Ici a) := by
  have hs : Continuous fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by fun_prop
  have hs0 : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hG : Continuous fun t : ℝ => ∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : (m : ℂ) ≠ 0 := by
      have := hS m hm
      exact_mod_cast (by omega : m ≠ 0)
    refine continuous_const.div (hs.const_cpow (Or.inl hm0)) ?_
    intro t
    exact Complex.cpow_ne_zero_iff.2 (Or.inl hm0)
  have hslit : ∀ u : ℝ, 0 < u → ((u : ℂ)) ∈ Complex.slitPlane := by
    intro u hu; exact Complex.ofReal_mem_slitPlane.2 hu
  have hF : Continuous (Function.uncurry fun (y : ℝ) (t : ℝ) =>
      (∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((max y a + max y a * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          ((max y a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    show Continuous fun p : ℝ × ℝ =>
      (∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) *
        ((((max p.1 a + max p.1 a * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I) -
          ((max p.1 a : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) / ((1 / 2 : ℂ) + (p.2 : ℂ) * I)
    have hmax : Continuous fun p : ℝ × ℝ => max p.1 a := by fun_prop
    have hpos : ∀ p : ℝ × ℝ, 0 < max p.1 a := fun p => lt_of_lt_of_le ha (le_max_right _ _)
    refine Continuous.div ((hG.comp continuous_snd).mul (Continuous.sub ?_ ?_))
      (hs.comp continuous_snd) (fun p => hs0 _)
    · refine Continuous.cpow (by fun_prop) (hs.comp continuous_snd) (fun p => hslit _ ?_)
      have := hpos p; positivity
    · exact Continuous.cpow (by fun_prop) (hs.comp continuous_snd) (fun p => hslit _ (hpos p))
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := lo) (μ := volume) hF (continuous_const (y := hi))
  refine hcont.continuousOn.congr (fun y hy => ?_)
  have : max y a = y := max_eq_left hy
  simp only [this]

/-- P0069 pages 43 to 44, tacit: the truncated Perron integral `(1/2π) ∫_{lo}^{hi}` is
continuous in `y` on `[a, ∞)` for `a > 0`, `z ≥ 0`. General limit form of
`DQLeaf518SplitFeed1122.perron_contOn`, which is the case `lo = -T`, `hi = T`. PROVED. -/
theorem perron_contOn_general (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m) (c : ℕ → ℂ)
    (lo hi z a : ℝ) (hz : 0 ≤ z) (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in lo..hi,
      (∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I))) (Set.Ici a) :=
  continuousOn_const.mul (perron_integral_contOn_general S hS c lo hi z a hz ha)

/-- `‖g‖^2` is interval integrable for `g` continuous on `[a, b]`. PROVED. -/
theorem sq_norm_intInt_of_contOn {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun y => ‖g y‖ ^ 2) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  exact hg.norm.pow 2

/-- P0069 Baker Harman Pintz 1997, pages 43 to 44 and 52, tacit integrability step for display
5.19 at `z0 = 1/T0^2`: exactly the statement of `DQSub519Principal.leaf_window_integrable_z0`.
PROVED. -/
theorem leaf_window_integrable_z0_closed (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      IntervalIntegrable (fun y : ℝ =>
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      IntervalIntegrable (fun y : ℝ =>
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  refine ⟨1, fun x hx q hq1 hqQ => ?_⟩
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz : 0 ≤ perronZ0 x := (perronZ0_pos x).le
  have ha : 0 < x ^ (11 / 20 + ε) / 2 := by positivity
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  have hS : ∀ m ∈ rightInterval ε x, 1 ≤ m := by
    intro m hm
    simp only [rightInterval, Finset.mem_Ioc] at hm
    omega
  have hsub : Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ⊆
      Set.Ici (x ^ (11 / 20 + ε) / 2) := fun y hy => hy.1
  have hg1 := (perron_contOn_general (rightInterval ε x) hS
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (-perronT0 x) (perronT0 x) (perronZ0 x) (x ^ (11 / 20 + ε) / 2) hz ha).mono hsub
  have ht1 := (perron_integral_contOn_general (rightInterval ε x) hS
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (-x ^ (11 / 20 + ε)) (-perronT0 x) (perronZ0 x) (x ^ (11 / 20 + ε) / 2) hz ha).mono hsub
  have ht2 := (perron_integral_contOn_general (rightInterval ε x) hS
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q))
    (perronT0 x) (x ^ (11 / 20 + ε)) (perronZ0 x) (x ^ (11 / 20 + ε) / 2) hz ha).mono hsub
  have hg2 := (continuousOn_const (c := (((2 * Real.pi : ℝ) : ℂ)⁻¹))).mul (ht1.add ht2)
  have hW := DQLeaf518SplitFeed1122.window_measurable (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) (perronZ0 x)
  have hWb := DQLeaf518SplitFeed1122.window_bound (rightInterval ε x)
    (fun m => (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) (perronZ0 x)
  refine ⟨?_, sq_norm_intInt_of_contOn hab hg2⟩
  have h1 := DQLeaf518SplitFeed1122.sq_norm_intInt hab hW hWb (hg1.add hg2)
  simp only [sub_sub]
  exact h1

end LeanLab.BHP1997.Fable1129Z0Integrable

namespace LeanLab.BHP1997.DQSub519Principal
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators
open MeasureTheory

/-- pages 43 to 44 and 52, tacit in the paper, class MEDIUM. P0069 Baker Harman Pintz
1997: the squared Perron error and the squared Perron integral over `T0 ≤ |t| ≤ Y` are interval
integrable in `y` on `[Y/2, 3Y]`; the window sum is piecewise constant in `y` and the Perron
integrals are continuous in `y > 0`. -/
theorem leaf_window_integrable_z0 (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      IntervalIntegrable (fun y : ℝ =>
        ‖((∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * perronZ0 x),
          (b x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t in (-perronT0 x)..(perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
      IntervalIntegrable (fun y : ℝ =>
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ((∫ t in (-x ^ (11 / 20 + ε))..(-perronT0 x),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) +
             (∫ t in (perronT0 x)..(x ^ (11 / 20 + ε)),
              (∑ m ∈ rightInterval ε x, (b x m : ℂ) *
                  (1 : DirichletCharacter ℂ q) (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
                ((((y + y * perronZ0 x : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
                  (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ^ 2)
        MeasureTheory.volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) :=
  Fable1129Z0Integrable.leaf_window_integrable_z0_closed b hε hb

example : type_of% @Fable1129Z0Integrable.leaf_window_integrable_z0_closed =
    type_of% @leaf_window_integrable_z0 := rfl

end LeanLab.BHP1997.DQSub519Principal

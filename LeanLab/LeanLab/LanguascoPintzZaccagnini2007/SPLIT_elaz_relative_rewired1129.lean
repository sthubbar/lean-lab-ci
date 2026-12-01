import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129

/-!
# The split of `ElazTheorem10Relative1129`, rewired to the proved pole value

S18 fable-20261129, unit elaz_rewire. AI wrote this Lean code. Binary Goldbach is OPEN; nothing
here proves it.

SPLIT_elaz_relative1129.lean proves `elazTheorem10Relative_split1129` from four cited LEAFs. One
of them, `pintz_sing_pole1129`, Pintz arXiv 1804.05561 version 1 page 19 the Remark, has the
proved twin `pintz_sing_pole1129_closed` in SPLIT_elaz_sing_series1129.lean, same statement, no
open step. Existing files are not edited, so this file holds twins of exactly the two results of
the split whose proofs reach the cited pole value, with the proof text copied and the cited
result swapped for the proved one:

* `pintzSgCut_pole_rewired1129`, twin of `pintzSgCut_pole1129`;
* `elazTheorem10Relative_rewired1129`, twin of `elazTheorem10Relative_split1129`, now
  CONDITIONAL ON three cited LEAFs only: `pintz_sing_bound1129` display 1.20,
  `pintz_sing_decay1129` display 1.21 with 1.22, `pintz_explicit_formula_truncated1129`
  display 2.10 in the truncated form of display 10.27;
* `repaired_mainJ131_of_pintz_leaves1129`, the repaired main statement on J of X, CONDITIONAL ON
  the same three LEAFs and on the hypotheses `JutilaStatement481`, `RealZeroStatement481`,
  `IwaniecStatement481`.

No new definition and no new open step. The last command of the file walks the proof terms and
fails the build if `pintz_sing_pole1129` is reached from either main result.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-- The pole pair of display 10.27 of Pintz, arXiv 1804.05561 version 1: [1, 1] = 1 <= P, and
the coefficient is S(m). Twin of `pintzSgCut_pole1129`, same statement, with the pole value taken
from the proved `pintz_sing_pole1129_closed`, page 19 the Remark. No cited input. -/
theorem pintzSgCut_pole_rewired1129 (P : ℝ) (hP : 1 ≤ P) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSgCut1129 P ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ n = (Sing n : ℂ) := by
  unfold pintzSgCut1129
  have h1 : ((Nat.lcm 1 1 : ℕ) : ℝ) ≤ P := by
    norm_num
    exact hP
  exact (if_pos h1).trans (pintz_sing_pole1129_closed n hev hn)

/-- Pintz, arXiv 1804.05561 version 1, the explicit formula with remainder relative to S(n),
displays 2.10 and 10.27 with displays 1.20, 1.21 and 1.22. Twin of
`elazTheorem10Relative_split1129`, same statement and same proof text, with the pole clause
taken from `pintzSgCut_pole_rewired1129`, so the pole value of page 19 is no longer a cited input.
CONDITIONAL ON the three cited LEAFs `pintz_sing_bound1129`, `pintz_sing_decay1129` and
`pintz_explicit_formula_truncated1129` of SPLIT_elaz_relative1129.lean. -/
theorem elazTheorem10Relative_rewired1129 : ElazTheorem10Relative1129 := by
  classical
  obtain ⟨ε'₀, hε'₀, hL⟩ := pintz_explicit_formula_truncated1129
  obtain ⟨c, B, H₀, T₀, hc, hB, hmain⟩ :=
    hL (min ε'₀ (1 / 100)) (by positivity) (min_le_left _ _)
  obtain ⟨C, U₁, hC, hdec⟩ := pintz_sing_decay1129
  obtain ⟨U₂, hU₂, hdecay⟩ := pintz_log_decay1129 C hC
  have hU₃1 : 1 ≤ max U₁ U₂ := le_trans hU₂ (le_max_right _ _)
  have hU₃0 : 0 < max U₁ U₂ := by linarith
  refine ⟨c, 1 / max U₁ U₂, B + 1, H₀, T₀, hc, by positivity, by linarith,
    fun ε => (⌈ε ^ (-3 : ℤ)⌉₊).factorial, fun ε => Nat.factorial_pos _, ?_⟩
  intro H T hH hT
  obtain ⟨ε₁, B', hε₁, hB', X₀, hX⟩ := hmain H T hH hT
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε₁ / 2)).eventually_ge_atTop
      (B' * Real.exp (c * H)))
  refine ⟨ε₁, hε₁, max X₀ (max ⌈b⌉₊ 1), fun X hXge => ?_⟩
  have hX0 : X₀ ≤ X := by omega
  have hXb : b ≤ X := Nat.ceil_le.mp (by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by linarith
  obtain ⟨P, hP1, hP2, K, z, hz0, hbox, hmult, hrem⟩ := hX X hX0
  have hPadm : AdmissibleP131 X P := by
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_) hP1, hP2⟩
    have h1 : min ε'₀ (1 / 100 : ℝ) ≤ 1 / 100 := min_le_right _ _
    linarith
  have hP1' : (1 : ℝ) ≤ P :=
    le_trans (Real.one_le_rpow hX1 (by norm_num)) hPadm.1
  have hprim : ∀ i, 1 ≤ (z i).1 ∧ (z i).2.1.IsPrimitive := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hz0]
      exact ⟨le_rfl, DirichletCharacter.isPrimitive_one_level_one⟩
    · have h1 := hbox i hi
      exact ⟨h1.1, h1.2.2.1⟩
  refine ⟨P, hPadm, K, z, fun i j n => pintzSgCut1129 P (z i) (z j) n,
    fun i j => (DirichletCharacter.changeLevel (Nat.dvd_lcm_left (z i).1 (z j).1) (z i).2.1 *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right (z i).1 (z j).1) (z j).2.1).conductor,
    by rw [hz0], by rw [hz0], hbox, hmult, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    show pintzSgCut1129 P (z 0) (z 0) n = (Sing n : ℂ)
    rw [hz0]
    exact pintzSgCut_pole_rewired1129 P hP1' n hev hn1
  · intro i j n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    exact pintzSgCut_bound1129 P (z i) (z j) (hprim i) (hprim j) n hev hn1
  · intro ε hε hεε₀ i j n hn hnot
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hεU : max U₁ U₂ ≤ ε ^ (-3 : ℤ) := by
      have h1 : max U₁ U₂ < ε⁻¹ := by
        rw [one_div] at hεε₀
        exact (lt_inv_comm₀ hε hU₃0).mp hεε₀
      have h2 : (1 : ℝ) ≤ ε⁻¹ := by linarith
      rw [pintz_zpow_neg_three1129]
      exact le_trans h1.le (le_self_pow₀ h2 (by norm_num))
    exact pintzSgCut_small1129 hdec hdecay P (z i) (z j) (hprim i) (hprim j) n hev hn1 ε hε
      hεU hnot
  · intro n hn
    obtain ⟨hn1, -, hev⟩ := evenWindow_facts1762 X n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hS1 : 1 ≤ Sing n := sing_ge_one_window1129 hn
    have h := hrem n hn1 hnX hev
    have hE1 : 0 ≤ (X : ℝ) / Real.sqrt T := by positivity
    have hE0 : 0 ≤ (X : ℝ) * Real.exp (-c * H) := by positivity
    have hpow : B' * (X : ℝ) ^ (1 - ε₁ / 2) ≤ X * Real.exp (-c * H) :=
      pintz_power_absorb1129 hXpos (hb X hXb)
    have hSE : 1 * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) ≤
        Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) :=
      mul_le_mul_of_nonneg_right hS1 (by linarith)
    calc ‖elazMajor1762 X n P ε₁ -
          ∑ i, ∑ j, pintzSgCut1129 P (z i) (z j) n * elazSign1762 i * elazSign1762 j *
            gammaPair481 (z i).2.2 (z j).2.2 n‖
        ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            B' * (X : ℝ) ^ (1 - ε₁ / 2) := h
      _ ≤ B * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) +
            Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by linarith
      _ = (B + 1) * Sing n * ((X : ℝ) * Real.exp (-c * H) + X / Real.sqrt T) := by ring

/-- P0045 journal page 776 onward, the repaired main statement on J of X, display 25 with the
corrected coefficient. It is `repaired_mainJ131_of_elaz_relative1129` fed with
`elazTheorem10Relative_rewired1129`. CONDITIONAL ON the three cited LEAFs `pintz_sing_bound1129`,
`pintz_sing_decay1129`, `pintz_explicit_formula_truncated1129` and on the hypotheses
`JutilaStatement481`, `RealZeroStatement481` and `IwaniecStatement481`. -/
theorem repaired_mainJ131_of_pintz_leaves1129 (hjut : JutilaStatement481)
    (hzero : RealZeroStatement481) (hiw : IwaniecStatement481) : RepairedMainJ131 :=
  repaired_mainJ131_of_elaz_relative1129 elazTheorem10Relative_rewired1129 hjut hzero hiw

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintzSgCut_pole_rewired1129
#print axioms LeanLab.LPZ2007.elazTheorem10Relative_rewired1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_of_pintz_leaves1129

/- Reachability check on the proof terms: collect every constant reached from the two main
results, fail if `pintz_sing_pole1129` is among them, and print which results of this folder
that still depend on `sorryAx` directly are reached, the remaining cited list. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : Array Name := #[``LeanLab.LPZ2007.elazTheorem10Relative_rewired1129,
    ``LeanLab.LPZ2007.repaired_mainJ131_of_pintz_leaves1129]
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  let mut direct : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let mut used := ci.type.getUsedConstants
      match ci.value? (allowOpaque := true) with
      | some v => used := used ++ v.getUsedConstants
      | none => pure ()
      if used.contains ``sorryAx then direct := direct.push c
      for u in used do
        if !seen.contains u then todo := todo.push u
  logInfo m!"REACH constants reached: {seen.size}"
  logInfo m!"REACH results using sorryAx directly, the remaining cited list: {direct.qsort Name.lt}"
  logInfo m!"REACH pintz_sing_pole1129 reached: {seen.contains ``LeanLab.LPZ2007.pintz_sing_pole1129}"
  logInfo m!"REACH pintz_sing_pole1129_closed reached: {seen.contains ``LeanLab.LPZ2007.pintz_sing_pole1129_closed}"
  if seen.contains ``LeanLab.LPZ2007.pintz_sing_pole1129 then
    throwError "pintz_sing_pole1129 is still reached"

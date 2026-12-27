import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.ModEq
import LeanLab.KumchevLiu2007.Decomp556a

/-!
A comparison for the prime-prefix input of P0088 page 5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task917

open Filter Task556a
open scoped BigOperators Topology

/-- P0088 page 5 hypothesis A1.2 and page 15. The ordinary Siegel Walfisz
envelope of X times exp of minus a constant times the square root of log X
exceeds any fixed sublinear power of X multiplied by a logarithm power. The comparison
applies to the lab prime-prefix input. -/
theorem siegelWalfisz_envelope_gt_power_scale (θ A c K : ℝ) (hθ : θ < 1) (hK : 0 < K) :
    ∀ᶠ X : ℝ in atTop,
      K * X ^ θ * Real.log X ^ (-A) < X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  let η : ℝ := (1 - θ) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hlog := (isLittleO_log_rpow_rpow_atTop (-A) hη).bound (one_div_pos.mpr hK)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((c / η) ^ 2), hlog] with X hX hlarge hlog
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hL := Real.log_nonneg hX1.le
  have hroot : c / η ≤ Real.sqrt (Real.log X) := Real.le_sqrt_of_sq_le hlarge
  have hcs : c ≤ η * Real.sqrt (Real.log X) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hroot
  have hmul : c * Real.sqrt (Real.log X) ≤ η * Real.log X := by
    simpa only [mul_assoc, Real.mul_self_sqrt hL] using
      mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg (Real.log X))
  have hexp : X ^ (-η) ≤ Real.exp (-c * Real.sqrt (Real.log X)) := by
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    linarith only [hmul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_div, inv_mul_eq_div] at hlog
  have hscale : K * Real.log X ^ (-A) ≤ X ^ η := by
    simpa only [mul_comm] using (le_div_iff₀ hK).mp hlog
  calc
    _ = X ^ θ * (K * Real.log X ^ (-A)) := by ring
    _ ≤ X ^ θ * X ^ η := mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hX0.le _)
    _ = X ^ (θ + η) := (Real.rpow_add hX0 _ _).symm
    _ < X ^ (1 - η) := Real.rpow_lt_rpow_of_exponent_lt hX1 (by dsimp [η]; linarith)
    _ = X * X ^ (-η) := by rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hX0.le

/-- P0088 page 5 hypothesis A1.2. The prime prefix below any real endpoint
differs from its residue-one prefix modulo two by at most one. The same
bound compares their absolute defects against any common main term. -/
theorem prime_prefix_defect_le_odd_defect_add_one (w M : ℝ) :
    |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w} : ℝ) - M| ≤
      |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ (1 : ℤ) [ZMOD 2]} : ℝ) - M| + 1 := by
  let S : Set ℕ := {p | p.Prime ∧ (p : ℝ) < w}
  let T : Set ℕ := {p | p.Prime ∧ (p : ℝ) < w ∧ p ≡ (1 : ℤ) [ZMOD 2]}
  have hS : S.Finite := (Set.finite_lt_nat ⌈w⌉₊).subset
    (fun _ hp => Nat.lt_ceil.mpr hp.2)
  have hTS : T ⊆ S := fun _ hp => ⟨hp.1, hp.2.1⟩
  have hST : S ⊆ insert 2 T := by
    intro p hp
    rcases hp.1.eq_two_or_odd with rfl | hodd
    · exact Set.mem_insert _ _
    · apply Set.mem_insert_of_mem
      have hmod : p ≡ (1 : ℕ) [MOD 2] := by simpa [Nat.ModEq] using hodd
      exact ⟨hp.1, hp.2, Int.natCast_modEq_iff.mpr hmod⟩
  have hle : (T.ncard : ℝ) ≤ S.ncard := by exact_mod_cast Set.ncard_le_ncard hTS hS
  have hle' : (S.ncard : ℝ) ≤ T.ncard + 1 := by
    exact_mod_cast (Set.ncard_le_ncard hST ((hS.subset hTS).insert 2)).trans (Set.ncard_insert_le 2 T)
  have hd : |(S.ncard : ℝ) - T.ncard| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  change |(Nat.card S : ℝ) - M| ≤ |(Nat.card T : ℝ) - M| + 1
  simp only [Nat.card_coe_set_eq]
  calc
    _ ≤ |(S.ncard : ℝ) - T.ncard| + |(T.ncard : ℝ) - M| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- P0088 page 5 hypothesis A1.2 and page 15. CONDITIONAL ON the lab
reciprocal-logarithm prime-prefix estimate in residue one modulo two.
The same estimate for modulus one follows by allowing the prime two. -/
theorem prime_prefix_mod_one_of_odd (A ε : ℝ) (hε : 0 < ε)
    (hOdd : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ w : ℝ, X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ (1 : ℤ) [ZMOD 2]} : ℝ)
          - ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C * windowY X ε * Real.log X ^ (-A)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q b : ℕ), q = 1 → ∀ w : ℝ, X - windowY X ε ≤ w → w ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)|
        ≤ C * windowY X ε * Real.log X ^ (-A) := by
  obtain ⟨C, X0, hC, hOdd⟩ := hOdd
  have hθ : 0 < (7 / 12 + ε / 2 : ℝ) := by linarith
  have hE : ∀ᶠ X : ℝ in atTop, 1 ≤ windowY X ε * Real.log X ^ (-A) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A hθ).bound one_pos,
      eventually_ge_atTop (2 : ℝ)] with X hX h2
    have hX0 : 0 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos (by linarith)
    have hpow : Real.log X ^ A ≤ windowY X ε := by
      simpa only [one_mul, windowY, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] using hX
    calc
      1 = Real.log X ^ A * Real.log X ^ (-A) := by rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL.le _)
  obtain ⟨XE, hXE⟩ := eventually_atTop.mp hE
  refine ⟨C + 1, max X0 XE, by linarith, ?_⟩
  intro X hX q b hq w hwlo hwhi
  subst q
  have hMod (p : ℕ) : p ≡ b [ZMOD (1 : ℕ)] :=
    Int.natCast_modEq_iff.mpr Nat.modEq_one
  let M := ∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)
  have hS : {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ b [ZMOD (1 : ℕ)]} =
      {p : ℕ | p.Prime ∧ (p : ℝ) < w} := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hMod p⟩⟩
  rw [hS, Nat.totient_one, Nat.cast_one, div_one, one_mul]
  change |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w} : ℝ) - M| ≤ _
  calc
    _ ≤ |(Nat.card {p : ℕ | p.Prime ∧ (p : ℝ) < w ∧ p ≡ (1 : ℤ) [ZMOD 2]} : ℝ) - M| + 1 :=
      prime_prefix_defect_le_odd_defect_add_one w M
    _ ≤ C * windowY X ε * Real.log X ^ (-A) + 1 :=
      add_le_add (hOdd X ((le_max_left X0 XE).trans hX) w hwlo hwhi) le_rfl
    _ ≤ C * windowY X ε * Real.log X ^ (-A) + windowY X ε * Real.log X ^ (-A) :=
      add_le_add le_rfl (hXE X ((le_max_right X0 XE).trans hX))
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task917
